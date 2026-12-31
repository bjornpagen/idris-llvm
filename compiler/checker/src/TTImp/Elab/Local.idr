-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module TTImp.Elab.Local

import Core.Env
import Core.Unify

import Idris.Syntax

import TTImp.Elab.Check
import TTImp.TTImp

import Libraries.Data.NameMap
import Libraries.Data.WithDefault

%default covering

export
checkLocal : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto dl : Ref DLY DelayedElabs} ->
             {auto e : Ref EST EState} ->
             {auto s : Ref Syn SyntaxInfo} ->
             RigCount -> ElabInfo ->
             NestedNames vars -> Env Term vars ->
             FC -> List ImpDecl -> (scope : RawImp) ->
             (expTy : Maybe (Glued vars)) ->
             Core (Term vars, Glued vars)
checkLocal {vars} rigc elabinfo nest env _ nestdecls_in scope expty = do
  est <- get EST
  let f = est.defining
  defs <- get Ctxt
  gdef <- lookupCtxtExact (Resolved f) (gamma defs)
  -- If the parent function is public, the nested definitions need to be
  -- public too, and if it is erased, they are erased too
  let vis  = maybe Public (collapseDefault . visibility) gdef
      mult = maybe linear GlobalDef.multiplicity gdef
      nestdeclsVis  = if vis == Public then map setPublic nestdecls_in else nestdecls_in
      nestdeclsMult = if mult == erased then map setErased nestdeclsVis else nestdeclsVis
      defNames = definedInBlock emptyNS nestdeclsMult
  names' <- traverse (applyEnv f) defNames
  let nest' = { names $= (names' ++) } nest
      -- For the local definitions, don't allow access to linear things
      -- unless they're explicitly passed.
      -- This is because, at the moment, we don't have any mechanism of
      -- ensuring the nested definition is used exactly once
      env' = eraseLinear env
  -- We don't want to keep rechecking delayed elaborators in the
  -- locals block, because they're not going to make progress until
  -- we come out again, so save them
  olddelayed <- get DLY
  put DLY (the DelayedElabs [])
  -- store the local hints, so we can reset them after we've elaborated
  -- everything
  oldhints <- localHints <$> get Ctxt
  nestdecls <- traverse (updateName nest') nestdeclsMult
  traverse_ (processDecl [] nest' env') nestdecls
  put DLY olddelayed
  res <- check rigc elabinfo nest' env scope expty
  update Ctxt { localHints := oldhints }
  pure res
  where
    applyEnv : Int -> Name -> Core (Name, (Maybe Name, NestedApp vars))
    applyEnv outer inner = do
      ust <- get UST
      put UST ({ nextName $= (+ 1) } ust)
      nestedName <- inCurrentNS (Nested (outer, nextName ust) inner)
      n' <- addName nestedName
      pure (inner, (Just nestedName, nestedIn $ \fc, nt =>
              applyToFull fc (Ref fc nt (Resolved n')) env))

    -- Update the names in the declarations to the new 'nested' names.
    -- When we encounter the names in elaboration, we'll update to an
    -- application of the nested name.
    updateTyName : NestedNames vars -> ImpTy -> ImpTy
    updateTyName nst ty = { tyName $= map (mapNestedName nst) } ty

    updateDataName : NestedNames vars -> ImpData -> ImpData
    updateDataName nst (MkImpData loc' n tycons dopts dcons) =
      MkImpData loc' (mapNestedName nst n) tycons dopts (map (updateTyName nst) dcons)
    updateDataName nst (MkImpLater loc' n tycons) =
      MkImpLater loc' (mapNestedName nst n) tycons

    updateFieldName : NestedNames vars -> IField -> IField
    updateFieldName nst field = { name $= map (mapNestedName nst) } field

    updateRecordName : NestedNames vars -> ImpRecordData Name -> ImpRecordData Name
    updateRecordName nst (MkImpRecord header body) =
      MkImpRecord ({ name $= map (mapNestedName nst) } header)
                  (map (map (updateFieldName nst)) ({ name $= map (mapNestedName nst) } body))

    -- The namespace a name is spelled as: its own namespace, then its root
    -- as one more part. A nested name's root is text it does not hold, so
    -- the session's table makes that part an identifier.
    nameNS : Name -> Core Namespace
    nameNS (NS outer n) = (outer <.>) <$> nameNS n
    nameNS (UN (Basic i)) = pure (nsOf [i])
    nameNS n = pure (nsOf [!(intern (show n))])

    -- A record's fields are in the namespace its name spells, so a record
    -- this block defines has its fields in the namespace of its nested
    -- name. Only a namespace of one part spells a name defined here.
    updateRecordNS : NestedNames vars -> Maybe Namespace -> Core (Maybe Namespace)
    updateRecordNS _ Nothing = pure Nothing
    updateRecordNS nst (Just ns) = case unsafeUnfoldNamespace ns of
      [r] => Just <$> nameNS (mapNestedName nst (UN (Basic r)))
      _ => pure (Just ns)

    updateName : NestedNames vars -> ImpDecl -> Core ImpDecl
    updateName nst (IClaim claim) = pure (IClaim (map {type $= updateTyName nst} claim))
    updateName nst (IDef loc' n cs) = pure (IDef loc' (mapNestedName nst n) cs)
    updateName nst (IData loc' v mbt d) = pure (IData loc' v mbt (updateDataName nst d))
    updateName nst (IRecord loc' ns v mbt imprecord) =
      pure (IRecord loc' !(updateRecordNS nst ns) v mbt (map (updateRecordName nst) imprecord))
    updateName _ i = pure i

    setPublic : ImpDecl -> ImpDecl
    setPublic (IClaim claim) = IClaim (map {vis := Public} claim)
    setPublic (IData fc _ mbt d) = IData fc (specified Public) mbt d
    setPublic (IRecord fc c _ mbt r) = IRecord fc c (specified Public) mbt r
    setPublic (IParameters fc ps decls) = IParameters fc ps (map setPublic decls)
    setPublic (INamespace fc ps decls) = INamespace fc ps (map setPublic decls)
    setPublic d = d

    setErased : ImpDecl -> ImpDecl
    setErased (IClaim claim) = IClaim (map {rig := erased} claim)
    setErased (IParameters fc ps decls) = IParameters fc ps (map setErased decls)
    setErased (INamespace fc ps decls) = INamespace fc ps (map setErased decls)
    setErased d = d

getLocalTerm : {vars : _} -> FC -> Term vars -> CaseArgs -> Core (Term vars)
getLocalTerm {vars} fc f (Captured names args) = do
  bindings <- resolve names
  pure (apply fc f (map (instantiateAll bindings) args))
  where
    resolve : {0 vs : Scope} -> Subst (\_ => Name) vs [] -> Core (SubstEnv vs vars)
    resolve [] = pure []
    resolve (a :: ns) = case isVar a vars of
      Just v => (localOf fc Nothing v ::) <$> resolve ns
      Nothing => throw (InternalError "Case Local failed")

export
checkCaseLocal : {vars : _} ->
                 {auto c : Ref Ctxt Defs} ->
                 {auto u : Ref UST UState} ->
                 {auto dl : Ref DLY DelayedElabs} ->
                 {auto e : Ref EST EState} ->
                 {auto s : Ref Syn SyntaxInfo} ->
                 RigCount -> ElabInfo ->
                 NestedNames vars -> Env Term vars ->
                 FC -> Name -> Name -> CaseArgs -> RawImp ->
                 (expTy : Maybe (Glued vars)) ->
                 Core (Term vars, Glued vars)
checkCaseLocal rig elabinfo nest env fc uname iname args sc expty = do
  defs <- get Ctxt
  Just def <- lookupCtxtExact iname (gamma defs)
    | Nothing => check rig elabinfo nest env sc expty
  let name = Ref fc (getDefNameType def) iname
  app <- getLocalTerm fc name args
  let nest' = { names $= ((uname, (Just iname, nestedIn (\_, _ => app))) ::) } nest
  check rig elabinfo nest' env sc expty
