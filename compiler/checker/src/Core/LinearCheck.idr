-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.LinearCheck

import Core.Case.CaseBuilder
import Core.Case.CaseTree
import Core.Context.Log
import Core.Env
import Core.GetType
import Core.Normalise
import Core.Options
import Core.UnifyState
import Core.Value

import Libraries.Data.IntMap
import Libraries.Data.List.SizeOf
import Libraries.Data.SnocList.SizeOf

import Array
import Data.List
import Data.Nat
import Data.Vect
import Linear.Notation

%default covering

-- The uses of the binders in scope, one for each use in a linear context,
-- each naming the binder it uses. A binder's quantity is the sum of its
-- uses in 0/1/ω, which is all a check of it reads.
Usage : Scoped
Usage vars = List (Var vars)

-- Order is unobservable. Interleaving only walks as far as the shorter
-- input, so adding one argument never copies the accumulated spine.
total
weight : (a -> Nat) -> List a -> Nat
weight w [] = Z
weight w (x :: xs) = w x + weight w xs

total
0 conserved : (w : a -> Nat) -> (xs, ys : List a) ->
              weight w (interleave xs ys) = weight w xs + weight w ys
conserved w [] ys = Refl
conserved w (x :: xs) ys =
  trans (cong (w x +) (trans (conserved w ys xs) (plusCommutative (weight w ys) (weight w xs))))
        (plusAssociative (w x) (weight w xs) (weight w ys))

||| The quantity each binder of a scope is used at, by its position.
Uses : Scoped
Uses vars = Array [<length vars] RigCount

||| Closes a binder's scope: the sum of the binder's uses in 0/1/ω, and the
||| uses of the binders outside it, in the scope outside.
closeScope : Usage (n :: vars) -> (RigCount, Usage vars)
closeScope [] = (erased, [])
closeScope (MkVar First :: us) = let (q, outer) = closeScope us in (linear |+| q, outer)
closeScope (MkVar (Later p) :: us) = let (q, outer) = closeScope us in (q, MkVar p :: outer)

||| The binder a use names, as a place in its scope.
binderOf : Var vars -> Index [<length vars]
binderOf (MkVar p) = [<finIdx p]

||| Accumulate directly into the one slot each use names.
usesOf : {vars : _} -> Usage vars -> Uses vars
usesOf us = unrestricted $ LArray.withArray [<length vars] erased $ \slots =>
  LArray.freeze (tally us slots)
  where
    tally : Usage vars -> (1 _ : LArray [<length vars] RigCount) -> LArray [<length vars] RigCount
    tally [] slots = slots
    tally (MkVar p :: rest) slots = tally rest (LArray.modify1 slots (finIdx p) (|+| linear))

||| The number of uses a message about a binder names. A quantity keeps no
||| count past one, so the uses of a binder used many times are counted for
||| the message, once, as it is thrown.
usesNamed : RigCount -> Var vars -> Usage vars -> Nat
usesNamed Rig0 _ _ = 0
usesNamed Rig1 _ _ = 1
usesNamed RigW v us = weight (\u => if u == v then 1 else 0) us

||| The quantity a let's value is read at: once, whatever its binder's
||| quantity, as the let evaluates it once, unless the binder is erased.
evaluatedOnce : RigCount -> RigCount
evaluatedOnce rigc = if isErased rigc then erased else linear

||| The quantity a let binds at: its own, unless its value consumes a
||| linear binder (its uses, read once, name one), when the value can be
||| had once only, and so can the let. Decided from the uses, as data, here,
||| where a case block the value applies has its uses read.
letQuantity : Env Term vars -> RigCount -> Usage vars -> RigCount
letQuantity env rigc vs
    = if not (isErased rigc) && any consumed vs then linear else rigc
  where
    consumed : Var vars -> Bool
    consumed (MkVar p) = isLinear (multiplicityAt p env)

||| Whether a hole a linear variable reaches takes the variable's use: the
||| use found nowhere else, it is left to the hole, at the variable's own
||| quantity; found elsewhere, the hole may not use the variable at all.
data HoleUse = TakesUse | TakesNone

||| The hole use of a variable used as `used` outside its holes.
holeUseOf : RigCount -> HoleUse
holeUseOf used = if isErased used then TakesUse else TakesNone

mutual
  updateHoleUsageArgs : {0 vars : _} ->
                        {auto c : Ref Ctxt Defs} ->
                        {auto u : Ref UST UState} ->
                        (useInHole : HoleUse) ->
                        Var vars -> List (Var vars) ->
                        List (Term vars) -> Core Bool
  updateHoleUsageArgs useInHole var zs [] = pure False
  updateHoleUsageArgs useInHole var zs (a :: as)
      = do h <- updateHoleUsage useInHole var zs a
           h' <- updateHoleUsageArgs useInHole var zs as
           pure (h || h')

  -- The assumption here is that hole types are abstracted over the entire
  -- environment, so that they have the appropriate number of function
  -- arguments and there are no lets
  updateHoleType : {0 vars : _} ->
                   {auto c : Ref Ctxt Defs} ->
                   {auto u : Ref UST UState} ->
                   (useInHole : HoleUse) ->
                   Var vars -> List (Var vars) ->
                   Term vs -> List (Term vars) ->
                   Core (Term vs)
  updateHoleType useInHole var zs (Bind bfc nm (Pi fc' c e ty) sc) (Local _ r v _ :: as)
      -- if the argument to the hole type is the variable of interest,
      -- and the variable should be used in the hole, set it to Rig1,
      -- otherwise set it to Rig0
      = if varIdx var == v
           then do scty <- updateHoleType TakesNone var zs sc as
                   let c' = case useInHole of
                                 TakesUse => c
                                 TakesNone => erased
                   pure (Bind bfc nm (Pi fc' c' e ty) scty)
           else if elem v (map varIdx zs)
                then do scty <- updateHoleType useInHole var zs sc as
                        pure (Bind bfc nm (Pi fc' erased e ty) scty)
                else do scty <- updateHoleType useInHole var zs sc as
                        pure (Bind bfc nm (Pi fc' c e ty) scty)
  updateHoleType useInHole var zs (Bind bfc nm (Pi fc' c e ty) sc) (a :: as)
      = do ignore $ updateHoleUsage TakesNone var zs a
           scty <- updateHoleType useInHole var zs sc as
           pure (Bind bfc nm (Pi fc' c e ty) scty)
  updateHoleType useInHole var zs ty as
      = do ignore $ updateHoleUsageArgs TakesNone var zs as
           pure ty

  updateHoleUsage : {0 vars : _} ->
                    {auto c : Ref Ctxt Defs} ->
                    {auto u : Ref UST UState} ->
                    (useInHole : HoleUse) ->
                    Var vars -> List (Var vars) ->
                    Term vars -> Core Bool
  updateHoleUsage useInHole (MkVar var) zs (Bind _ _ (Let _ _ val _) sc)
      = do h <- updateHoleUsage useInHole (MkVar var) zs val
           h' <- updateHoleUsage useInHole (MkVar (Later var)) (map weaken zs) sc
           pure (h || h')
  updateHoleUsage useInHole (MkVar var) zs (Bind _ n b sc)
      = updateHoleUsage useInHole (MkVar (Later var)) (map weaken zs) sc
  updateHoleUsage useInHole var zs (Meta fc n i args)
      = do defs <- get Ctxt
           Just gdef <- lookupCtxtExact (Resolved i) (gamma defs)
                | Nothing => updateHoleUsageArgs useInHole var zs args
           -- only update for holes with no definition yet
           case definition gdef of
                Hole {} =>
                   do let ty = gdef.type
                      ty' <- updateHoleType useInHole var zs ty args
                      updateTy i ty'
                      logTerm "quantity.hole.update" 5 ("New type of " ++
                                 show (fullname gdef)) ty'
                      logTerm "quantity.hole.update" 5 ("Updated from " ++
                                 show (fullname gdef)) ty
                      pure True
                _ => updateHoleUsageArgs useInHole var zs args
  updateHoleUsage useInHole var zs (As _ _ a p)
      = do h <- updateHoleUsage useInHole var zs a
           h' <- updateHoleUsage useInHole var zs p
           pure (h || h')
  updateHoleUsage useInHole var zs (TDelayed _ _ t)
      = updateHoleUsage useInHole var zs t
  updateHoleUsage useInHole var zs (TDelay _ _ _ t)
      = updateHoleUsage useInHole var zs t
  updateHoleUsage useInHole var zs (TForce _ _ t)
      = updateHoleUsage useInHole var zs t
  updateHoleUsage useInHole var zs tm
      = case getFnArgs tm of
             (Ref _ _ fn, args) =>
                  -- no need to look inside 'fn' for holes since we did that
                  -- when working through lcheckDef recursively
                  updateHoleUsageArgs useInHole var zs args
             (f, []) => pure False
             (f, args) => updateHoleUsageArgs useInHole var zs (f :: args)

-- Update holes even when checking an erased context. A missing use can
-- belong to a hole or to the enclosing case, but neither excuses two. The
-- answer is whether a hole took the use. No open hole, no walk for one.
checkUse : {0 vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
           FC -> Name -> (binderRig, rig, used : RigCount) -> Var vars -> Usage vars ->
           Lazy (Usage vars) -> Term vars -> Lazy Bool -> Core Bool
checkUse fc nm binderRig rig used pos usage zs tm affine = do
  let True = isLinear binderRig | False => pure False
  found <- if IntMap.isEmpty (holes !(get UST)) then pure False
                                                else updateHoleUsage (holeUseOf used) pos (force zs) tm
  when (isLinear rig && not (isLinear used) && not (isErased used && (found || force affine))) $
    throw (LinearUsed fc (usesNamed used pos usage) nm)
  pure (found && isErased used)

-- The variable a case clause has an argument's one use in, which it may
-- leave to the caller unused: of two names, the one that holds the use, and
-- the pattern's where the other was renamed away (`v@_`). A constructor's
-- pattern, named or not, has taken the use from the caller.
heldIn : Term vars -> Maybe (Var vars)
heldIn (Local _ _ _ p) = Just (MkVar p)
heldIn (As _ UseLeft _ pat) = heldIn pat
heldIn (As _ UseRight as pat) = let under = heldIn pat in under *> (heldIn as <|> under)
heldIn _ = Nothing

-- The uses of a scope's binders that holes took.
checkEnvUsage : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                FC -> (held : List (Maybe (Var (done <>> vars)))) -> SizeOf done -> RigCount ->
                Env Term vars -> Usage (done <>> vars) -> Uses (done <>> vars) ->
                Term (done <>> vars) -> Core (Usage (done <>> vars))
checkEnvUsage fc held s rig [] _ _ _ = pure []
checkEnvUsage fc held s rig {vars = nm :: xs} (b :: env) usage uses tm = do
  let pos = mkVarChiply s
  taken <- checkUse fc nm (multiplicity b) rig (uses !! binderOf pos) pos usage [] tm (elem (Just pos) held)
  rest <- checkEnvUsage fc held (s :< nm) rig env usage uses tm
  pure (if taken then pos :: rest else rest)

-- The binder a term's type has where the term has this one: none where the
-- term is itself a type, whose own type is its binder's.
typeBinder : Binder (Term vars) -> Maybe (Binder (Term vars))
typeBinder (Lam fc c x ty) = Just (Pi fc c x ty)
typeBinder (PVar fc c _ ty) = Just (PVTy fc c ty)
typeBinder b@(Let {}) = Just b
typeBinder b@(PLet {}) = Just b
typeBinder (Pi {}) = Nothing
typeBinder (PVTy {}) = Nothing

-- Linearity checking of an already checked term. This serves two purposes:
--  + Checking correct usage of linear bindings
--  + updating hole types to reflect usage counts correctly
-- Returns term, normalised type, and a list of used variables
mutual
  lcheck : {vars : _} ->
           {auto c : Ref Ctxt Defs} ->
           {auto u : Ref UST UState } ->
           RigCount -> Env Term vars -> Term vars ->
           Core (Term vars, Glued vars, Usage vars)
  lcheck {vars} rig env (Local {name} fc x idx prf)
      = do let MkBinderTail same shift b _ = getBinderTail prf env
           rigSafe (multiplicity b) rig
           pure (Local fc x idx prf, GlueTail same shift env (binderType b), used rig)
    where
      rigSafe : RigCount -> RigCount -> Core ()
      rigSafe l r = when (l < r)
                         (throw (LinearMisuse fc (nameAt prf) l r))

      -- count the usage if we're in a linear context. If not, the usage doesn't
      -- matter
      used : RigCount -> Usage vars
      used r = if isLinear r then [MkVar prf] else []

  lcheck rig env (Ref fc nt fn)
      = do Nothing <- unlisted nt fn | Just tm => lcheck rig env (embed tm)
           logC "quantity" 15 $ do pure "lcheck Ref \{show (nt)} \{show !(toFullNames fn)}"
           ty <- lcheckDef fc rig env fn
           pure (Ref fc nt fn, GlueClosed env [] ty, [])

  -- If the meta has a definition, and we're not in Rig0, expand it first
  -- and check the result.
  -- Otherwise, don't count variable usage in holes, so as far as linearity
  -- checking is concerned, its arguments are read at Rig0
  lcheck {vars} rig env (Meta fc n idx args)
      = do defs <- get Ctxt
           Just gdef <- lookupCtxtExact (Resolved idx) (gamma defs)
                | _ => throw (UndefinedName fc n)
           -- A solved metavariable is expanded, at quantity 0 only when its
           -- type is defined elsewhere; one with no solution is checked as
           -- a metavariable. The type is read only where the answer
           -- depends on it.
           solution <- metaSolution (definition gdef)
           let elsewhere = case gdef.type of { Erased {} => solution; _ => Nothing }
           let expand = branchZero elsewhere solution rig
           logC "quantity" 10 $ do
             def <- case definition gdef of
                         PMDef _ margs body =>
                              walkTree body (\leaf, tree => case tree of
                                STerm _ x => do tm <- leafTerm leaf x
                                                tm' <- toFullNames tm
                                                pure (show tm')
                                _ => pure "")
                         _ => pure ""
             pure (show rig ++ ": " ++ show n ++ " " ++ show fc ++ "\n"
                     ++ show def)
           case expand of
              Just fn => lcheck rig env (expandMeta fc fn args)
              Nothing =>
                   if (case definition gdef of { Hole {} => True; _ => isErased rig })
                      then do args' <- traverse (map fst . lcheck erased env) args
                              pure (Meta fc n idx args', GlueClosed env args' gdef.type, [])
                      else lcheckMeta rig env fc n idx args [] !(nfClosed defs env gdef.type)

  lcheck rig_in env (Bind fc nm b sc)
      = do (b', bt, usedb) <- lcheckBinder rig env b
           -- Anything linear can't be used in the scope of a lambda, if we're
           -- checking in general context
           let env' = if rig_in == top
                         then case b of
                              Lam {} => eraseLinear env
                              _ => env
                         else env
           (sc', sct, usedsc) <- lcheck rig (b' :: env') sc

           let (used_in, usedOutside) = closeScope usedsc
           ignore $ checkUse fc nm (multiplicity b') rig used_in first usedsc
                             (map weaken (getErased env')) sc' False
           ty <- maybe (pure bt) (\b => gnf env . Bind fc nm b <$> getTerm sct) (typeBinder b')
           pure (Bind fc nm b' sc', ty, interleave usedb usedOutside)
    where
      rig : RigCount
      rig = case b of
                 Pi {} =>
                      if isErased rig_in
                         then erased
                         else top -- checking as if an inspectable run-time type
                 Let {} => rig_in
                 _ => if isErased rig_in
                         then erased
                         else linear

  lcheck rig env tm@(App fc f a)
      = do let Ref rc nt n = getFn tm | _ => lcheckApp rig env fc f a
           Just fn <- unlisted nt n | _ => lcheckApp rig env fc f a
           lcheck rig env (expandMeta rc fn (getArgs tm))

  lcheck rig env (As fc s as pat)
      = do (as', _, _) <- lcheck rig env as
           (pat', pty, u) <- lcheck rig env pat
           pure (As fc s as' pat', pty, u)
  lcheck rig env (TDelayed fc r ty)
      = do (ty', _, u) <- lcheck rig env ty
           pure (TDelayed fc r ty', gType fc (MN (known Ktop) 0), u)
  lcheck rig env (TDelay fc d ty val)
      = do (ty', _, _) <- lcheck erased env ty
           (val', gty, u) <- lcheck rig env val
           ty <- getTerm gty
           pure (TDelay fc d ty' val', gnf env (TDelayed fc d.reason ty), u)
  lcheck rig env (TForce fc r val)
      = do (val', gty, u) <- lcheck rig env val
           let False = isErased rig | True => pure (TForce fc r val', gErased fc, u)
           tynf <- getNF gty
           case tynf of
                NDelayed _ r narg
                    => do defs <- get Ctxt
                          pure (TForce fc r val', glueBack defs env narg, u)
                _ => throw (GenericMsg fc "Not a delayed type")
  lcheck rig env (PrimVal fc c)
      = pure (PrimVal fc c, gErased fc, [])
  lcheck rig env (Erased fc i)
      = pure (Erased fc i, gErased fc, [])
  lcheck rig env (TType fc u)
      -- Not universe checking here, just use the top of the hierarchy
      = pure (TType fc u, gType fc (MN (known Ktop) 0), [])

  lcheckBinder : {vars : _} ->
                 {auto c : Ref Ctxt Defs} ->
                 {auto u : Ref UST UState} ->
                 RigCount -> Env Term vars ->
                 Binder (Term vars) ->
                 Core (Binder (Term vars), Glued vars, Usage vars)
  lcheckBinder rig env (Lam fc c x ty)
      = do (tyv, tyt, _) <- lcheck erased env ty
           pure (Lam fc c x tyv, tyt, [])
  lcheckBinder rig env (Let fc rigc val ty)
      = do (tyv, tyt, _) <- lcheck erased env ty
           (valv, valt, vs) <- lcheck (rig |*| evaluatedOnce rigc) env val
           pure (Let fc (letQuantity env rigc vs) valv tyv, tyt, vs)
  lcheckBinder rig env (Pi fc c x ty)
      = do (tyv, tyt, _) <- lcheck (rig |*| c) env ty
           pure (Pi fc c x tyv, tyt, [])
  lcheckBinder rig env (PVar fc c p ty)
      = do (tyv, tyt, _) <- lcheck erased env ty
           pure (PVar fc c p tyv, tyt, [])
  lcheckBinder rig env (PLet fc rigc val ty)
      = do (tyv, tyt, _) <- lcheck erased env ty
           (valv, valt, vs) <- lcheck (rig |*| evaluatedOnce rigc) env val
           pure (PLet fc (letQuantity env rigc vs) valv tyv, tyt, vs)
  lcheckBinder rig env (PVTy fc c ty)
      = do (tyv, tyt, _) <- lcheck erased env ty
           pure (PVTy fc c tyv, tyt, [])

  -- Each clause proposes the actual quantities of the case function.
  -- Matching a constructor consumes its linear argument. Only a local
  -- left unused by the entire clause can give that use back to the caller.
  getArgUsage : {auto c : Ref Ctxt Defs} ->
                {auto e : Ref UST UState} ->
                FC -> RigCount -> ClosedTerm ->
                List (vs ** (Env Term vs, Term vs, Term vs)) ->
                Core (List RigCount, List (vs ** (Env Term vs, Term vs, Term vs)), Bool)
  getArgUsage topfc rig ty pats
      = do let (_ ** tel) = telescope ty
           checked <- traverse (getPUsage tel) pats
           let clauses = map (\(_, cl, _) => cl) checked
           let changed = any (\(_, _, ch) => ch) checked
           case map (\(u, _, _) => u) checked of
                [] => pure ([], clauses, changed)
                (u :: us) => do traverse_ (agree u) us
                                pure (map snd (toList u), clauses, changed)
    where
      -- The type's arguments, each with its name and quantity: the one
      -- coordinate every clause's usage is laid along, so the clauses'
      -- usages have one length.
      telescope : Term ns -> (k ** Vect k (Name, RigCount))
      telescope (Bind _ n (Pi _ c _ _) sc)
          = let (_ ** tel) = telescope sc in (_ ** (n, c) :: tel)
      telescope _ = (_ ** [])

      getCaseUsage : Vect k (Name, RigCount) -> List (Maybe (Var vs)) ->
                     Uses vs -> (taken : Usage vs) -> Vect k (Name, RigCount)
      getCaseUsage ((n, rig) :: tel) (arg :: args) uses taken
          = (n, maybe rig quantity arg) :: getCaseUsage tel args uses taken
        where
          quantity : Var vs -> RigCount
          quantity v = if isLinear rig && isErased (uses !! binderOf v) && not (elem v taken)
                          then erased else rig
      getCaseUsage tel _ _ _ = tel

      getPUsage : Vect k (Name, RigCount) -> (vs ** (Env Term vs, Term vs, Term vs)) ->
                  Core (Vect k (Name, RigCount), (vs ** (Env Term vs, Term vs, Term vs)), Bool)
      getPUsage tel (_ ** (penv, lhs, rhs))
          = do logEnv "quantity" 10 "Env" penv
               logTerm "quantity" 10 "LHS" lhs
               logTerm "quantity" 5 "Linear check in case RHS" rhs
               (rhs', _, used) <- lcheck rig penv rhs
               log "quantity" 10 $ "Used: " ++ show used
               let held = map heldIn (getArgs lhs)
               let uses = usesOf used
               taken <- checkEnvUsage (getLoc rhs) held [<] rig penv used uses rhs'
               let ause = getCaseUsage tel held uses taken
               log "quantity" 10 $ "Arg usage: " ++ show ause
               pure (ause, (_ ** (penv, lhs, rhs')), rhs /= rhs')

      agree : Vect k (Name, RigCount) -> Vect k (Name, RigCount) -> Core ()
      agree [] [] = pure ()
      agree ((n, x) :: xs) ((_, y) :: ys) = do
        unless (x == y) $
          throw (GenericMsg topfc ("Inconsistent usage of " ++ show n ++ " in case branches"))
        agree xs ys

  lcheckDef : {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              FC -> RigCount -> Env Term vars -> Name ->
              Core ClosedTerm
  lcheckDef fc rig env n
      = do defs <- get Ctxt
           Just def <- lookupCtxtExact n (gamma defs)
                | Nothing => throw (UndefinedName fc n)
           when (def.multiplicity < rig) $
             do throw (LinearMisuse fc !(getFullName n) def.multiplicity rig)
           -- No use counts at quantity 0, so the clauses would say nothing there.
           if linearChecked def || isErased rig
              then pure def.type
              else case definition def of
                        -- Not checked yet, so defined here: live, and indexed.
                        -- A definition read from a TTC was checked where it
                        -- was defined.
                        PMDef info _ (LiveBody _ cs) =>
                            do let Just idx = getNameID n (gamma defs)
                                     | Nothing => throw (UndefinedName fc n)
                               let ty = def.type
                               (u, checked, changed) <- getArgUsage (getLoc ty) rig ty (map clauseSides cs)
                               body <- if changed then rebuilt def info (zipWith rechecked cs checked)
                                                  else pure def.definition
                               log "quantity" 5 $ "Overall arg usage " ++ show u
                               let ty' = updateUsage u ty
                               ignore $ addDef (Resolved idx)
                                    ({ definition := body, type := ty', linearChecked := True } def)
                               logTerm "quantity" 5 ("New type of " ++
                                          show (fullname def)) ty'
                               logTerm "quantity" 5 ("Updated from " ++
                                          show (fullname def)) ty
                               pure ty'
                        _ => pure def.type
    where
      -- A clause as the check left it, with what it leaves to unification.
      rechecked : Clause -> (vs ** (Env Term vs, Term vs, Term vs)) -> Clause
      rechecked (MkClause _ _ _ un) (_ ** (env, lhs, rhs)) = MkClause env lhs rhs un

      -- A case block's tree is built before the check reads its clauses
      -- (`processDef` of the block, nested in its parent's elaboration), so
      -- the clauses the check changed, a let's quantity among them, are
      -- built into the tree again, which the definition then keeps.
      rebuilt : GlobalDef -> PMDefInfo -> List Clause -> Core Def
      rebuilt def info cs
          = do (args ** (tree, _)) <- definitionTree def.location (multiplicity def) def.fullname def.type cs
               pure (PMDef info args (LiveBody tree cs))

      updateUsage : List RigCount -> Term ns -> Term ns
      updateUsage (u :: us) (Bind bfc n (Pi fc c e ty) sc)
          = Bind bfc n (Pi fc u e ty) (updateUsage us sc)
      updateUsage _ ty = ty


  ||| A solved metavariable applied to its arguments, as the term its
  ||| solution makes of them: each argument the solution abstracts
  ||| substituted, and the rest applied to what that leaves.
  expandMeta : {vars : _} ->
               FC -> ClosedTerm -> List (Term vars) -> Term vars
  expandMeta fc fn args = substMeta (embed fn) args zero Subst.empty
    where
      substMeta : {drop, vs : _} ->
                  Term (drop ++ vs) -> List (Term vs) ->
                  SizeOf drop -> SubstEnv drop vs ->
                  Term vs
      substMeta (Bind bfc n (Lam _ c e ty) sc) (a :: as) drop env
          = substMeta sc as (suc drop) (a :: env)
      substMeta (Bind bfc n (Let _ c val ty) sc) as drop env
          = substMeta (subst val sc) as drop env
      substMeta rhs as drop env = apply fc (substs drop env rhs) as

  -- An application whose head is no such unknown: asked once for a spine.
  lcheckApp : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
              RigCount -> Env Term vars -> FC -> Term vars -> Term vars -> Core (Term vars, Glued vars, Usage vars)
  lcheckApp rig env fc f a
      = do logC "quantity" 15 $ do pure "lcheck App \{show !(toFullNames f)} \{show !(toFullNames a)}"
           (f', gfty, fused) <- case f of
                App gc g b => lcheckApp rig env gc g b
                _ => lcheck rig env f
           -- Zero times any quantity is zero, so no function's type is
           -- computed to read an argument of an erased application.
           let False = isErased rig
                | True => do (a', _) <- lcheck erased env a
                             pure (App fc f' a', gErased fc, [])
           defs <- get Ctxt
           fty <- getNF gfty
           case undot fty of
                NBind _ _ (Pi _ rigf _ ty) scdone =>
                     -- if the argument is borrowed, it's okay to use it in
                     -- unrestricted context, because we'll be out of the
                     -- application without spending it
                   do let checkRig = rigf |*| rig
                      (a', gaty, aused) <- lcheck checkRig env a
                      sc' <- applyScope defs scdone (toClosure defaultOpts env a')
                      pure (App fc f' a', glueBack defs env sc', interleave aused fused)
                NApp _ (NRef _ n) _ =>
                      do Just _ <- lookupCtxtExact n (gamma defs)
                              | _ => throw (UndefinedName fc n)
                         needFunctionType f' gfty
                _ => needFunctionType f' gfty
    where
      needFunctionType : Term vars -> Glued vars -> Core _
      needFunctionType f gfty = do
           tfty <- getTerm gfty
           throw (GenericMsg fc ("Linearity checking failed on " ++ show !(toFullNames f) ++
                 " (" ++ show !(toFullNames tfty) ++ " not a function type)"))

      undot : NF vars -> NF vars
      undot (NErased _ (Dotted tm)) = tm
      undot tm = tm

  lcheckMeta : {vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               RigCount -> Env Term vars ->
               FC -> Name -> Int ->
               (args : List (Term vars)) ->
               (checked : List (Term vars)) ->
               NF vars -> Core (Term vars, Glued vars, Usage vars)
  lcheckMeta rig env fc n idx
             (arg :: args) chk (NBind _ _ (Pi _ rigf _ ty) sc)
      = do let checkRig = rigf |*| rig
           (arg', gargTy, aused) <- lcheck checkRig env arg
           defs <- get Ctxt
           sc' <- applyScope defs sc (toClosure defaultOpts env arg')
           (tm, gty, u) <- lcheckMeta rig env fc n idx args
                                      (arg' :: chk) sc'
           pure (tm, gty, interleave aused u)
  lcheckMeta rig env fc n idx (arg :: args) chk nty
      = do defs <- get Ctxt
           ty <- quoteCleared defs env nty
           throw (GenericMsg fc ("Linearity checking failed on metavar "
                      ++ show !(toFullNames n) ++ " (" ++ show !(toFullNames ty)
                      ++ " not a function type)"))
  lcheckMeta rig env fc n idx [] chk nty
      = do defs <- get Ctxt
           pure (Meta fc n idx (reverse chk), glueBack defs env nty, [])


-- Linearity check an elaborated term.
export
linearCheck : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              FC -> RigCount ->
              Env Term vars -> Term vars ->
              Core (Term vars)
linearCheck fc rig env tm
    = do logTerm "quantity" 5 "Linearity check on " tm
         logEnv "quantity" 5 "In env" env
         (tm', _, used) <- lcheck rig env tm
         log "quantity" 5 $ "Used: " ++ show used
         ignore $ checkEnvUsage fc [] [<] rig env used (usesOf used) tm'
         pure tm'
