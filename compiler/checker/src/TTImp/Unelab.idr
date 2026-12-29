-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module TTImp.Unelab

import Core.Case.CaseTree
import Core.Context.Log
import Core.Env
import Core.Normalise
import Core.Value

import TTImp.TTImp

import Data.String

import Libraries.Data.VarSet

import Libraries.Data.List.SizeOf

%default covering

used : (idx : Nat) -> Term vars -> Bool
used idx (Local _ _ var _) = idx == var
used idx (Bind _ _ b sc) = any (used idx) b || used (1 + idx) sc
used idx (Meta _ _ _ args) = any (used idx) args
used idx (App _ f a) = used idx f || used idx a
used idx (As _ _ _ pat) = used idx pat
used idx (TDelayed _ _ tm) = used idx tm
used idx (TDelay _ _ _ tm) = used idx tm
used idx (TForce _ _ tm) = used idx tm
used idx (Erased _ (Dotted tm)) = used idx tm
used idx _ = False

public export
data UnelabMode
     = Full
     -- Whether to uniqify names, and what to write where a hole is
     | NoSugar Bool (FC -> Ident -> RawImp)
     | ImplicitHoles

holeIn : UnelabMode -> FC -> Ident -> RawImp
holeIn (NoSugar _ hole) = hole
holeIn _ = IHole

||| Keep the scope as written unless quotation must rename a shadowing binder.
binderScope : {auto c : Ref Ctxt Defs} -> UnelabMode -> (vs : Scope) -> (n : Name) ->
              Term (n :: vs) -> Core (k : Name ** Term (k :: vs))
binderScope (NoSugar True _) vs n sc
    = if n `elem` vs then rename n else pure (n ** sc)
    where
      -- A machine name spelled as the name shows: by the name's own
      -- identifier where that is all it shows, and otherwise by the text
      -- it shows, which the session's table makes an identifier.
      next : Name -> Core Name
      next (MN n i) = pure (MN n (i + 1))
      next (UN (Basic n)) = pure (MN n 0)
      next (UN Underscore) = pure (MN (known K_) 0)
      next (NS ns n) = NS ns <$> next n
      next (DN str _) = pure (MN str 0)
      next n = pure (MN !(intern (show n)) 0)

      rename : Name -> Core (k : Name ** Term (k :: vs))
      rename prev = do k <- next prev
                       if k `elem` vs then rename k else pure (k ** compat sc)
binderScope _ _ n sc = pure (n ** sc)

mutual

  ||| Unelaborate a call to a case expression as an inline case.
  ||| This should allow us to eventurally resugar case blocks and if-then-else calls.
  |||
  ||| This is really hard however because all we have access to is the
  ||| clauses of the lifted case expression. So e.g.
  |||      f x = case g x of p -> e
  ||| became
  |||      f x = f-case x (g x)
  |||      f-case x p = e
  ||| and so to display the
  |||      f-case (h y) (g (p o))
  ||| correctly we need to:
  ||| 1. extract p from f-case x p
  ||| 2. replace x with (h y) in e
  |||
  ||| However it can be the case that x has been split because it was forced by a
  ||| pattern in p and so looking at (f-case x p) we may not be able to recover the
  ||| name x.
  |||
  ||| We will try to do our best...
  unelabCase : {vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               Env Term vars ->
               Name ->
               List (Term vars) ->
               Core (Maybe RawImp)
  unelabCase env n args
      = do defs <- get Ctxt
           Just glob <- lookupCtxtExact n (gamma defs)
                | Nothing => pure Nothing
           let PMDef _ pargs body = definition glob
                | _ => pure Nothing
           Just argpos <- walkTree body (\_, ct => pure (findArgPos ct))
                | _ => pure Nothing
           if length args == length pargs
              then do let Just pats = clausesOf body
                        | Nothing => pure Nothing
                      mkCase pats argpos args
              else pure Nothing
    where
      -- Need to find the position of the scrutinee to rebuild original
      -- case correctly. Only the tree's root is read, so the tree is read
      -- as it is held.
      findArgPos : CaseTree' t as -> Maybe Nat
      findArgPos (Case idx p _ _) = Just idx
      findArgPos _ = Nothing

      substVars : List (VarSet vs, Term vs) -> Term vs -> Term vs
      substVars xs tm@(Local fc _ idx prf)
          = case find ((MkVar prf `VarSet.elem`) . fst) xs of
                 Just (_, new) => new
                 Nothing => tm
      substVars xs (Meta fc n i args)
          = Meta fc n i (map (substVars xs) args)
      substVars xs (Bind fc y b scope)
          = Bind fc y (map (substVars xs) b) (substVars (map (bimap (weaken {tm = VarSet}) weaken) xs) scope)
      substVars xs (App fc fn arg)
          = App fc (substVars xs fn) (substVars xs arg)
      substVars xs (As fc s as pat)
          = As fc s as (substVars xs pat)
      substVars xs (TDelayed fc y z)
          = TDelayed fc y (substVars xs z)
      substVars xs (TDelay fc y t z)
          = TDelay fc y (substVars xs t) (substVars xs z)
      substVars xs (TForce fc r y)
          = TForce fc r (substVars xs y)
      substVars xs tm = tm

      substArgs : SizeOf vs -> List (VarSet vs, Term vars) -> Term vs -> Term (vs ++ vars)
      substArgs p substs tm =
        let
          substs' = map (bimap (embed {tm = VarSet} {outer = vars}) (weakenNs p)) substs
          tm' = embed tm
        in
          substVars substs' tm'

      argVars : {0 vs : _} -> VarSet vs -> Term vs -> VarSet vs
      argVars acc (As _ _ as pat) = argVars (argVars acc as) pat
      argVars acc (Local _ _ _ p) = VarSet.insert (MkVar p) acc
      argVars acc _ = acc

      mkClause : FC -> Nat ->
                 List (Term vars) ->
                 (vs ** (Env Term vs, Term vs, Term vs)) ->
                 Core (Maybe ImpClause)
      mkClause fc argpos args (vs ** (clauseEnv, lhs, rhs))
          = do logTerm "unelab.case.clause" 20 "Unelaborating clause" lhs
               let patArgs = snd (getFnArgs lhs)
                   Just pat = getAt argpos patArgs
                     | _ => pure Nothing
                   rhs = substArgs (mkSizeOf vs) (zip (map (argVars (VarSet.empty {vs})) patArgs) args) rhs
               logTerm "unelab.case.clause" 20 "Unelaborating LHS" pat
               lhs' <- unelabTm Full [] clauseEnv pat
               logTerm "unelab.case.clause" 20 "Unelaborating RHS" rhs
               logEnv "unelab.case.clause" 20 "In Env" clauseEnv
               rhs' <- unelabTm Full [] (clauseEnv ++ env) rhs
               pure $ Just $ PatClause fc lhs' rhs'

      ||| mkCase looks up the value passed as the scrutinee of the case-block.
      ||| @ argpos is the index of the case-block's scrutinee in args
      ||| @ args   is the list of arguments at the call site of the case-block
      |||
      ||| Once we have the scrutinee `e`, we can form `case e of` and so focus
      ||| on manufacturing the clauses.
      mkCase : List (vs ** (Env Term vs, Term vs, Term vs)) ->
               (argpos : Nat) -> List (Term vars) -> Core (Maybe RawImp)
      mkCase pats argpos args
          = do unless (null args) $ log "unelab.case.clause" 20 $
                 unwords $ "Ignoring" :: map show args
               let Just scrutinee = getAt argpos args
                     | _ => pure Nothing
                   fc = getLoc scrutinee
               tm <- unelabTm Full [] env scrutinee
               Just pats' <- map sequence $ traverse (mkClause fc argpos args) pats
                 | _ => pure Nothing
               pure $ Just $ ICase fc [] tm (Implicit fc False) pats'

  -- Turn a term back into an unannotated TTImp.
  -- NOTE: There is *no guarantee* that this will elaborate back successfully!
  -- It's only intended for display
  unelabTm : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             (umode : UnelabMode) ->
             (nest : List (Name, Nat)) ->
             Env Term vars -> Term vars ->
             Core RawImp
  unelabTm umode nest env (Local fc _ idx p)
      = do let nm = nameAt p
           log "unelab.case" 20 $ "Found local name: " ++ show nm
           pure (IVar fc nm)
  unelabTm umode nest env (Ref fc _ n) = fst <$> unelabRef umode fc n
  unelabTm umode nest env (Meta fc n i args)
      = do def <- lookupDefExact (Resolved i) (gamma !(get Ctxt))
           case (def, umode) of
                (Nothing, ImplicitHoles) => pure (Implicit fc True)
                (Just (BySearch {}), _) => pure (ISearch fc)
                _ => holeIn umode fc <$> rootIdent n
  unelabTm umode nest env (Bind fc x b sc)
      = do (x' ** body) <- binderScope umode vars x sc
           unelabBinder umode nest fc env x' b body !(unelabTm umode nest (b :: env) body)
  unelabTm umode nest env (App fc fn arg)
      = fst <$> unelabApp umode nest env fc fn arg
  unelabTm umode nest env (As fc s p tm)
      = do tm' <- unelabTm umode nest env tm
           p' <- unelabTm umode nest env p
           case (umode, p') of
                (NoSugar _ _, IVar _ n) => pure (IAs fc (getLoc p) s n tm')
                _ => pure tm'
  unelabTm umode nest env (TDelayed fc r tm) = IDelayed fc r <$> unelabTm umode nest env tm
  unelabTm umode nest env (TDelay fc r _ tm) = IDelay fc <$> unelabTm umode nest env tm
  unelabTm umode nest env (TForce fc r tm) = IForce fc <$> unelabTm umode nest env tm
  unelabTm umode nest env (PrimVal fc c) = pure (IPrimVal fc c)
  unelabTm umode nest env (Erased fc (Dotted t)) = unelabTm umode nest env t
  unelabTm umode nest env (Erased fc _) = pure (Implicit fc True)
  unelabTm umode nest env (TType fc _) = pure (IType fc)

  -- A global's name, and the type it is declared with.
  unelabRef : {auto c : Ref Ctxt Defs} ->
              UnelabMode -> FC -> Name ->
              Core (RawImp, Maybe ClosedTerm)
  unelabRef umode fc n
      = do defs <- get Ctxt
           Just ty <- lookupTyExact n (gamma defs)
               | Nothing => case umode of
                                 ImplicitHoles => pure (Implicit fc True, Nothing)
                                 _ => pure (IVar fc n, Nothing)
           fn <- getFullName n
           n' <- case umode of
                      -- Read back: a full name could find another past `%hide`.
                      ImplicitHoles => toResolvedNames n
                      _ => pure fn
           log "unelab.var" 50 $
             unwords [ "Found name:", show n
                     , " (aka " ++ show fn ++ ")"
                     , "sugared to", show n'
                     ]
           pure (IVar fc n', Just ty)

  -- A term that is applied: with it, how many of the arguments to come are
  -- the parameters of the block it is declared in, which are not written, and
  -- its type, which says how each argument is written. Only here is a type
  -- asked for: an argument's, and a whole term's, says nothing about it.
  unelabFn : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             (umode : UnelabMode) ->
             (nest : List (Name, Nat)) ->
             Env Term vars -> Term vars ->
             Core (RawImp, Nat, NF vars)
  unelabFn umode nest env (Ref fc _ n)
      = do (tm, ty) <- unelabRef umode fc n
           defs <- get Ctxt
           fnty <- maybe (pure (NErased fc Placeholder)) (nfClosed defs env) ty
           case tm of
                IVar _ k => pure (tm, maybe 0 id (lookup k nest), fnty)
                _ => pure (tm, 0, fnty)
  unelabFn umode nest env (App fc fn arg)
      = do (tm, hidden, scope) <- unelabApp umode nest env fc fn arg
           defs <- get Ctxt
           ty <- case scope of
                      Just sc => applyScope defs sc (toClosure defaultOpts env arg)
                      Nothing => pure (NErased fc Placeholder)
           pure (tm, hidden, ty)
  unelabFn umode nest env (Erased _ (Dotted t)) = unelabFn umode nest env t
  -- The type is made from the scope's and the name the binder is written
  -- with, which is the name an implicit argument has to be given by.
  unelabFn umode nest env (Bind fc x b sc)
      = do (x' ** body) <- binderScope umode vars x sc
           (sc', _, scnf) <- unelabFn umode nest (b :: env) body
           tm <- unelabBinder umode nest fc env x' b body sc'
           defs <- get Ctxt
           scty <- quoteType defs (b :: env) scnf
           ty <- case b of
                      Lam fc' rig p ty => nf defs env (Bind fc x' (Pi fc' rig p ty) scty)
                      Let {} => nf defs env (Bind fc x' b scty)
                      _ => pure (NErased fc Placeholder)
           pure (tm, 0, ty)
  unelabFn umode nest env tm
      = do tm' <- unelabTm umode nest env tm
           -- A term shown in an error can name what the context no longer has.
           fnty <- catch (fallbackTy env tm) (\_ => pure (NErased (getLoc tm) Placeholder))
           pure (tm', 0, fnty)
    where
      fallbackTy : {vs : _} -> Env Term vs -> Term vs -> Core (NF vs)
      fallbackTy e (Local _ _ _ p) = getNF (gnfLocal p e)
      fallbackTy e (Meta fc _ i args)
          = do defs <- get Ctxt
               Just mty <- lookupTyExact (Resolved i) (gamma defs)
                 | Nothing => pure (NErased fc Placeholder)
               applyPiArgs fc defs e !(nfClosed defs e mty) args
      fallbackTy e (As _ _ _ p) = fallbackTy e p
      fallbackTy e (TForce _ _ inner)
          = do NDelayed _ _ fty <- fallbackTy e inner
                 | _ => pure (NErased (getLoc inner) Placeholder)
               pure fty
      fallbackTy _ t = pure (NErased (getLoc t) Placeholder)

  -- An application, how many parameters are still to come, and the scope of
  -- the function's type, which its own type is the value of at the argument.
  unelabApp : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              (umode : UnelabMode) ->
              (nest : List (Name, Nat)) ->
              Env Term vars -> FC -> (fn, arg : Term vars) ->
              Core (RawImp, Nat, Maybe (ScopeClosure vars))
  unelabApp umode nest env fc fn arg
      = do Nothing <- caseBlock umode
             | Just tm => pure (tm, 0, Nothing)
           (fn', hidden, fnty) <- unelabFn umode nest env fn
           let scope : Maybe (ScopeClosure vars)
                 = case fnty of
                        NBind _ _ (Pi {}) sc => Just sc
                        _ => Nothing
           case hidden of
                S k => pure (fn', k, scope)
                Z => do arg' <- unelabTm umode nest env arg
                        let tm = case fnty of
                                      NBind _ _ (Pi _ _ Explicit _) _ => IApp fc fn' arg'
                                      NBind _ x (Pi {}) _ => INamedApp fc fn' x arg'
                                      _ => IApp fc fn' arg'
                        pure (tm, 0, scope)
    where
      caseBlock : UnelabMode -> Core (Maybe RawImp)
      caseBlock Full
          = do let (Ref _ _ fnName, args) = getFnArgs (App fc fn arg)
                     | _ => pure Nothing
               fullName@(NS _ (CaseBlock _ _)) <- getFullName fnName
                     | _ => pure Nothing
               unelabCase env fullName args
      caseBlock _ = pure Nothing

  unelabBinder : {vars : _} ->
                 {auto c : Ref Ctxt Defs} ->
                 (umode : UnelabMode) ->
                 (nest : List (Name, Nat)) ->
                 FC -> Env Term vars -> (x : Name) ->
                 Binder (Term vars) -> Term (x :: vars) -> RawImp ->
                 Core RawImp
  unelabBinder umode nest fc env x b sctm sc
      = case b of
             Lam _ rig p ty => pure (ILam fc rig !(PiInfo.traverse written p) (Just x) !(written ty) sc)
             Let _ rig val ty => pure (ILet fc EmptyFC rig x !(written ty) !(written val) sc)
             Pi _ rig p ty => pure (IPi fc rig !(PiInfo.traverse written p) (shown rig p) !(written ty) sc)
             PVar {} => pure sc
             PLet _ rig val ty => pure (ILet fc EmptyFC rig x !(written ty) !(written val) sc)
             PVTy {} => pure sc
    where
      written : Term vars -> Core RawImp
      written = unelabTm umode nest env

      isNoSugar : UnelabMode -> Bool
      isNoSugar (NoSugar _ _) = True
      isNoSugar _ = False

      isDefImp : PiInfo t -> Bool
      isDefImp (DefImplicit _) = True
      isDefImp _ = False

      shown : RigCount -> PiInfo (Term vars) -> Maybe Name
      shown rig p
          = if isNoSugar umode || used 0 sctm
               then Just x
               else if rig /= top || isDefImp p
                       then Just (UN Underscore)
                       else Nothing

||| Quotation must preserve which binder a local refers to, even when a
||| nested binder was given the same name.
export
unelabUniqueBinders : {vars : _} ->
                      {auto c : Ref Ctxt Defs} ->
                      Env Term vars -> Term vars -> Core RawImp
unelabUniqueBinders = unelabTm (NoSugar True IHole) []

export
unelabNoPatvars : {vars : _} ->
                  {auto c : Ref Ctxt Defs} ->
                  Env Term vars -> Term vars -> Core RawImp
unelabNoPatvars = unelabTm ImplicitHoles []

export
unelabNest : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             UnelabMode ->
             List (Name, Nat) ->
             Env Term vars ->
             Term vars -> Core RawImp
unelabNest mode nest env (Meta fc n i args)
    = do mkn <- intern (nameRoot n ++ showScope args)
         pure (holeIn mode fc mkn)
  where
    toName : Term vars -> Maybe Name
    toName (Local _ _ idx p) = Just (nameAt p)
    toName _ = Nothing

    showNScope : List Name -> String
    showNScope [] = "[no locals in scope]"
    showNScope ns = "[locals in scope: " ++ showSep ", " (map show (nub ns)) ++ "]"

    showScope : List (Term vars) -> String
    showScope ts = " " ++ showNScope (mapMaybe toName ts)

unelabNest mode nest env tm = unelabTm mode nest env tm

export
unelab : {vars : _} ->
         {auto c : Ref Ctxt Defs} ->
         Env Term vars ->
         Term vars -> Core RawImp
unelab = unelabNest Full []
