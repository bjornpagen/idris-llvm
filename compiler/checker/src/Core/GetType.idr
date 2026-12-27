-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.GetType

import Core.Case.CaseTree
import Core.Context
import Core.Env
import Core.Normalise
import Core.Value

%default covering

-- Get the type of an already typechecked thing.
-- We need this (occasionally) because we don't store types in subterms (e.g. on
-- applications) and we don't keep the type of suterms up to date throughout
-- unification. Perhaps we should? There's a trade off here, and recalculating on
-- the rare occasions it's necessary doesn't seem to cost too much, but keep an
-- eye on it...

||| The term a metavariable is solved with, when it is solved: a
||| definition of no arguments whose tree is a term.
export
metaSolution : {auto c : Ref Ctxt Defs} -> Def -> Core (Maybe ClosedTerm)
metaSolution (PMDef _ [] body)
    = do STerm _ fn <- treeOf body | _ => pure Nothing
         pure (Just fn)
metaSolution _ = pure Nothing

-- A supplied argument belongs to the caller. Only a definition in the
-- solution can expose another binder to consume the remaining arguments.
data MetaSpine : Scope -> Scoped where
  Solved : MetaSpine [] vars
  Supplied : Term vars -> MetaSpine ds vars -> MetaSpine (n :: ds) vars
  SolutionLet : Term ds -> MetaSpine ds vars -> MetaSpine (n :: ds) vars

-- Substitute into each original right-hand side once. Later occurrences
-- share that value instead of copying it through every remaining binder.
bindings : MetaSpine ds vars -> SubstEnv ds vars
bindings Solved = Subst.empty
bindings (Supplied arg rest) = arg :: bindings rest
bindings (SolutionLet val rest) =
  let env = bindings rest in instantiateAll env val :: env

||| Consume a solution's leading lambdas and lets, then apply excess arguments.
export
expandMeta : FC -> ClosedTerm -> List (Term vars) -> Term vars
expandMeta fc fn args = enter Solved fn args
  where
    enter : {0 ds : Scope} -> MetaSpine ds vars -> Term ds -> List (Term vars) -> Term vars
    enter sp (Bind _ _ (Lam {}) sc) (a :: as) = enter (Supplied a sp) sc as
    enter sp (Bind _ _ (Let _ _ val _) sc) as = enter (SolutionLet val sp) sc as
    enter (Supplied a _) (Local _ _ Z First) as = apply fc a as
    enter (SolutionLet val sp) (Local _ _ Z First) as = enter sp val as
    enter (Supplied _ sp) (Local l r (S i) (Later p)) as = enter sp (Local l r i p) as
    enter (SolutionLet _ sp) (Local l r (S i) (Later p)) as = enter sp (Local l r i p) as
    enter sp rhs as = apply fc (instantiateAll (bindings sp) rhs) as

||| What an unknown read from a file stands for, where this context has no
||| entry for it: the file names it and holds no type for it, so a reader of
||| its type reads its solution.
export
unlisted : {auto c : Ref Ctxt Defs} -> NameType -> Name -> Core (Maybe ClosedTerm)
unlisted Func n@(NS _ (MN _ _))
    = do Just gdef <- lookupCtxtExact n (gamma !(get Ctxt)) | _ => pure Nothing
         let Erased {} = gdef.type | _ => pure Nothing
         metaSolution (definition gdef)
unlisted _ _ = pure Nothing

mutual
  chk : {vars : _} ->
        {auto c : Ref Ctxt Defs} ->
        Env Term vars -> Term vars -> Core (Glued vars)
  chk env (Local fc r idx p)
      = pure $ gnfLocal p env
  chk env (Ref fc nt n)
      = do Nothing <- unlisted nt n | Just tm => chk env (embed tm)
           defs <- get Ctxt
           Just ty <- lookupTyExact n (gamma defs)
               | Nothing => throw (UndefinedName fc n)
           pure $ GlueClosed env [] ty
  chk env (Meta fc n i args)
      = do defs <- get Ctxt
           Just mty <- lookupTyExact (Resolved i) (gamma defs)
               | Nothing => throw (UndefinedName fc n)
           chkMeta fc env !(nfClosed defs env mty) args
  chk env (Bind fc nm b sc)
      = do bt <- chkBinder env b
           sct <- chk {vars = nm :: _} (b :: env) sc
           pure $ gnf env (discharge fc nm b !(getTerm bt) !(getTerm sct))
  chk env (App fc f a)
      = do fty <- chk env f
           case !(getNF fty) of
                NBind _ _ (Pi _ _ _ ty) scdone =>
                      do defs <- get Ctxt
                         aty <- chk env a
                         sc' <- applyScope defs scdone (toClosure defaultOpts env a)
                         pure $ glueBack defs env sc'
                _ => do fty' <- getTerm fty
                        throw (NotFunctionType fc env fty')
  chk env (As fc s n p) = chk env p
  chk env (TDelayed fc r tm) = pure (gType fc (MN (known Ktop) 0))
  chk env (TDelay fc d dty tm)
      = do gtm <- chk env tm
           tm' <- getNF gtm
           defs <- get Ctxt
           pure $ glueBack defs env (NDelayed fc d.reason tm')
  chk env (TForce fc r tm)
      = do tm' <- chk env tm
           case !(getNF tm') of
                NDelayed fc _ fty =>
                    do defs <- get Ctxt
                       pure $ glueBack defs env fty
                _ => throw (GenericMsg fc "Not a delayed type")
  chk env (PrimVal fc x)
      = pure $ gnf env (maybe (TType fc (MN (known Ktop) 0)) (PrimVal fc . PrT) (primType x))
  chk env (TType fc u) = pure (gType fc (MN (known Ktop) 0))
  chk env (Erased fc _) = pure (gErased fc)

  chkMeta : {vars : _} ->
            {auto c : Ref Ctxt Defs} ->
            FC -> Env Term vars -> NF vars -> List (Term vars) ->
            Core (Glued vars)
  chkMeta fc env ty []
      = do defs <- get Ctxt
           pure $ glueBack defs env ty
  chkMeta fc env (NBind _ _ (Pi _ _ _ ty) scdone) (a :: args)
      = do defs <- get Ctxt
           aty <- chk env a
           sc' <- applyScope defs scdone (toClosure defaultOpts env a)
           chkMeta fc env sc' args
  chkMeta fc env ty args
      = do defs <- get Ctxt
           throw (NotFunctionType fc env !(quote defs env ty))

  chkBinder : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              Env Term vars -> Binder (Term vars) -> Core (Glued vars)
  chkBinder env b = chk env (binderType b)

  discharge : FC -> (nm : Name) -> Binder (Term vars) ->
              Term vars -> Term (nm :: vars) -> (Term vars)
  discharge fc n (Lam fc' c x ty) bindty scopety
      = Bind fc n (Pi fc' c x ty) scopety
  discharge fc n (Let fc' c val ty) bindty scopety
      = Bind fc n (Let fc' c val ty) scopety
  discharge fc n (Pi {}) bindty scopety
      = bindty
  discharge fc n (PVar fc' c p ty) bindty scopety
      = Bind fc n (PVTy fc' c ty) scopety
  discharge fc n (PLet fc' c val ty) bindty scopety
      = Bind fc n (PLet fc' c val ty) scopety
  discharge fc n (PVTy {}) bindty scopety
      = bindty

export
getType : {vars : _} ->
          {auto c : Ref Ctxt Defs} ->
          Env Term vars -> (term : Term vars) -> Core (Glued vars)
getType env term = chk env term
