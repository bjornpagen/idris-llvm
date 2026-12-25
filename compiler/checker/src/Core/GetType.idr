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
      = pure $ gnf env (binderType (getBinder p env))
  chk env (Ref fc nt n)
      = do Nothing <- unlisted nt n | Just tm => chk env (embed tm)
           defs <- get Ctxt
           Just ty <- lookupTyExact n (gamma defs)
               | Nothing => throw (UndefinedName fc n)
           pure $ gnfClosed env ty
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
  chk env (PrimVal fc x) = pure $ gnf env (chkConstant fc x)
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

  chkConstant : FC -> Constant -> Term vars
  chkConstant fc (I x)    = PrimVal fc $ PrT IntType
  chkConstant fc (I8 x)   = PrimVal fc $ PrT Int8Type
  chkConstant fc (I16 x)  = PrimVal fc $ PrT Int16Type
  chkConstant fc (I32 x)  = PrimVal fc $ PrT Int32Type
  chkConstant fc (I64 x)  = PrimVal fc $ PrT Int64Type
  chkConstant fc (BI x)   = PrimVal fc $ PrT IntegerType
  chkConstant fc (B8 x)   = PrimVal fc $ PrT Bits8Type
  chkConstant fc (B16 x)  = PrimVal fc $ PrT Bits16Type
  chkConstant fc (B32 x)  = PrimVal fc $ PrT Bits32Type
  chkConstant fc (B64 x)  = PrimVal fc $ PrT Bits64Type
  chkConstant fc (Str x)  = PrimVal fc $ PrT StringType
  chkConstant fc (Ch x)   = PrimVal fc $ PrT CharType
  chkConstant fc (Db x)   = PrimVal fc $ PrT DoubleType
  chkConstant fc WorldVal = PrimVal fc $ PrT WorldType
  chkConstant fc _        = TType fc (MN (known Ktop) 0)

export
getType : {vars : _} ->
          {auto c : Ref Ctxt Defs} ->
          Env Term vars -> (term : Term vars) -> Core (Glued vars)
getType env term = chk env term
