-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Idris.Elab.Implementation

import Core.Env
import Core.Unify

import Idris.Elab.Interface
import Idris.REPL.Opts
import Idris.Syntax

import TTImp.BindImplicits
import TTImp.Elab.Check
import TTImp.Elab
import TTImp.ProcessDecls
import TTImp.ProcessType
import TTImp.TTImp
import TTImp.Utils

import Libraries.Data.ANameMap
import Libraries.Data.List.Extra
import Libraries.Data.List.SizeOf
import Libraries.Data.NameMap

%default covering

replaceSep : String -> String
replaceSep = pack . map toForward . unpack
  where
    toForward : Char -> Char
    toForward '\\' = '/'
    toForward x = x

-- An implementation's name is made from its interface's and parameters'
-- text, so its identifiers are new to the session's table.
export
mkImplName : {auto c : Ref Ctxt Defs} -> FC -> Name -> List RawImp -> Core Name
mkImplName fc n ps
    = do display <- intern (show n ++ " implementation at " ++ replaceSep (show fc))
         root <- intern ("__Impl_" ++ show n ++ "_" ++ showSep "_" (map show ps))
         defs <- get Ctxt
         pure (DN display (NS (ownNS defs) (UN $ Basic root)))

bindConstraints : FC -> PiInfo RawImp ->
                  List (Maybe Name, RawImp) -> RawImp -> RawImp
bindConstraints fc p [] ty = ty
bindConstraints fc p ((n, ty) :: rest) sc
    = IPi fc top p n ty (bindConstraints fc p rest sc)

bindImpls : List (WithFCRigName (PiBindData RawImp)) -> RawImp -> RawImp
bindImpls [] ty = ty
bindImpls (binder :: rest) sc
    = IPi binder.fc binder.rig binder.val.info (Just binder.nameVal) binder.val.boundType (bindImpls rest sc)

addDefaults : FC -> Name ->
              (params : List (Name, RawImp)) -> -- parameters have been specialised, use them!
              (allMethods : List Name) ->
              (defaults : List (Name, List ImpClause)) ->
              List ImpDecl ->
              (List ImpDecl, List Name) -- Updated body, list of missing methods
addDefaults fc impName params allms defs body
    = let missing = dropGot allms body in
          extendBody [] missing body
  where
    specialiseMeth : Name -> (Name, RawImp)
    specialiseMeth n = (n, INamedApp fc (IVar fc n) constructorBindName (IVar fc impName))
    -- Given the list of missing names, if any are among the default definitions,
    -- add them to the body
    extendBody : List Name -> List Name -> List ImpDecl ->
                 (List ImpDecl, List Name)
    extendBody ms [] body = (body, ms)
    extendBody ms (n :: ns) body
        = case lookup n defs of
               Nothing => extendBody (n :: ms) ns body
               Just cs =>
                    -- If any method names appear in the clauses, they should
                    -- be applied to the constraint name __con because they
                    -- are going to be referring to the present implementation.
                    -- That is, default method implementations could depend on
                    -- other methods.
                    -- (See test idris2/interface014 for an example!)

                    -- Similarly if any parameters appear in the clauses, they should
                    -- be substituted for the actual parameters because they are going
                    -- to be referring to unbound variables otherwise.
                    -- (See test idris2/interface018 for an example!)
                    let mupdates = params ++ map specialiseMeth allms
                        cs' = map (substNamesClause [] mupdates) cs in
                        extendBody ms ns
                             (IDef fc n (map (substLocClause fc) cs') :: body)

    -- Find which names are missing from the body
    dropGot : List Name -> List ImpDecl -> List Name
    dropGot ms [] = ms
    dropGot ms (IDef _ n _ :: ds)
        = dropGot (filter (/= n) ms) ds
    dropGot ms (_ :: ds) = dropGot ms ds

-- The implicit arguments an implementation's type gives.
ownImplicits : Term vars -> List Name
ownImplicits (Bind _ n (Pi _ _ Implicit _) sc) = n :: ownImplicits sc
ownImplicits (Bind _ n (Pi _ _ (DefImplicit _) _) sc) = n :: ownImplicits sc
ownImplicits _ = []

export
elabImplementation : {vars : _} ->
                     {auto c : Ref Ctxt Defs} ->
                     {auto u : Ref UST UState} ->
                     {auto dl : Ref DLY DelayedElabs} ->
                     {auto s : Ref Syn SyntaxInfo} ->
                     {auto o : Ref ROpts REPLOpts} ->
                     FC -> Visibility -> List FnOpt -> Pass ->
                     Env Term vars -> NestedNames vars ->
                     (implicits : List (WithFCRigName (PiBindData RawImp))) ->
                     (constraints : List (Maybe Name, RawImp)) ->
                     Name ->
                     (ps : List RawImp) ->
                     (namedimpl : Bool) ->
                     (implName : Name) ->
                     (nusing : List Name) ->
                     Maybe (List ImpDecl) ->
                     Core ()
elabImplementation {vars} ifc vis opts_in pass env nest is cons iname ps named impName_in nusing mbody
    = do -- let impName_in = maybe (mkImplName fc iname ps) id impln
         -- If we're in a nested block, update the name
         let impName_nest = mapNestedName nest impName_in
         impName <- inCurrentNS impName_nest
         -- The interface name might be qualified, so check if it's an
         -- alias for something
         syn <- get Syn
         defs <- get Ctxt
         let varsList = toList vars
         inames <- lookupCtxtName iname (gamma defs)
         let [cndata] = concatMap (\n => lookupName n (ifaces syn))
                                  (map fst inames)
             | ns => ambiguousName vfc iname (map fst ns)
         let cn : Name = fst cndata
         let cdata : IFaceInfo = snd cndata

         Just ity <- lookupTyExact cn (gamma defs)
              | Nothing => throw (UndefinedName vfc cn)
         Just conty <- lookupTyExact (iconstructor cdata) (gamma defs)
              | Nothing => throw (UndefinedName vfc (iconstructor cdata))

         logTerm "elab.implementation" 3 ("Found interface " ++ show cn) ity
         log "elab.implementation" 3 $
                 "\n  with params: " ++ show (params cdata)
                 ++ "\n  specialised to: " ++ show ps
                 ++ "\n  and methods: " ++ show (map (.nameVal) (methods cdata)) ++ "\n"
                 ++ "\nConstructor: " ++ show (iconstructor cdata) ++ "\n"
         logTerm "elab.implementation" 3 "Constructor type: " conty
         log "elab.implementation" 5 $ "Making implementation " ++ show impName

         -- 1. Build the type for the implementation
         -- Make the constraints auto implicit arguments, which can be explicitly
         -- given when using named implementations
         --    (cs : Constraints) -> Impl params
         -- Don't make it a hint if it's a named implementation
         let opts = if named
                       then [Inline]
                       else [Inline, Hint True]

         let initTy = bindImpls is $ bindConstraints vfc AutoImplicit cons
                         (apply (IVar vfc iname) ps)
         let paramBinds = if !isUnboundImplicits
                          then findBindableNames True varsList initTy
                          else []
         let impTy = doBind paramBinds initTy

         let impTyDecl
             = IClaim (MkFCVal vfc $ MkIClaimData top vis opts (MkWithFCTyName EmptyFC (NoFC impName) impTy))

         log "elab.implementation" 5 $ "Implementation type: " ++ show impTy

         -- Handle the case where it was already declared with a Nothing mbody
         when (typePass pass) $ do
           gdefm <- lookupCtxtExactI impName (gamma defs)
           case gdefm of
              Nothing => processDecl [] nest env impTyDecl
              -- If impName exists, check that it is a forward declaration of the same type
              Just (tidx,gdef) =>
                do u <- uniVar vfc
                   -- If the definition is filled in, it wasn't a forward declaration
                   let None = definition gdef
                     | _ => throw (AlreadyDefined vfc impName)
                   (ty,_) <- elabTerm tidx InType [] nest env
                                      (IBindHere vfc (PI erased) impTy)
                                      (Just (gType vfc u))
                   let fullty = abstractFullEnvType vfc env ty
                   let declared = gdef.type
                   ok <- convert !(get Ctxt) Env.empty fullty declared
                   unless ok $ do logTermNF "elab.implementation" 1 "Previous" Env.empty declared
                                  logTermNF "elab.implementation" 1 "Now" Env.empty fullty
                                  throw (CantConvert (getFC impTy) (gamma defs) Env.empty fullty declared)
                   -- The body is written with this header's names
                   updateTy tidx fullty

         -- If the body is empty, we're done for now (just declaring that
         -- the implementation exists and define it later)
         when (defPass pass) $
           whenJust mbody $ \body_in => do
               defs <- get Ctxt
               Just impTyc <- (>>= inEnv env) <$> lookupTyExact impName (gamma defs)
                    | Nothing => throw (InternalError ("Can't happen, can't find type of " ++ show impName))
               let imps = ownImplicits impTyc
               log "elab.implementation" 3 $ "Implicits given to each method: " ++ show imps

               -- 1.5. Lookup default definitions and add them to the body
               let (body, missing)
                     = addDefaults vfc impName
                                      (zip (params cdata) ps)
                                      (map (dropNS . (.nameVal)) (methods cdata))
                                      (defaults cdata) body_in

               log "elab.implementation" 5 $ "Added defaults: body is " ++ show body
               log "elab.implementation" 5 $ "Missing methods: " ++ show missing
               when (not (isNil missing)) $
                 throw (GenericMsg ifc ("Missing methods in " ++ show iname ++ ": "
                                        ++ showSep ", " (map show missing)))

               -- Add the 'using' hints
               defs <- get Ctxt
               let hs = openHints defs -- snapshot open hint state
               log "elab.implementation" 10 $ "Open hints: " ++ (show (impName :: nusing))
               traverse_ (\n => do n' <- checkUnambig vfc n
                                   addOpenHint n') nusing

               -- Make sure we don't use this name to solve parent constraints
               -- when elaborating the record, or we'll end up in a cycle!
               setFlag vfc impName BlockedHint

               -- 2. Declare a top level function for each method, at the type
               -- the constructor gives its field, and build the record of them
               -- for the implementation: the constructor applied to a search
               -- for the necessary parent constraints, then the methods
               mtops <- traverse (\m => methName m.nameVal >>= inCurrentNS) (methods cdata)
               idx <- resolveName impName
               let (_ ** (size, given, target)) = openType (writtenArity impTyc) env impTyc
               let args = snd (getFnArgs target)
               defs <- get Ctxt
               let result = resultAt zero [] args (embed conty)
               True <- convert defs given target result
                    | False => throw (CantConvert vfc (gamma defs) given target result)
               fields <- overFields zero [] args
                            (map (implField (methods cdata) idx imps (weakenNs size nest) given) (fieldBinders args conty))
                            (embed conty)
               let ilhs = impsApply (IVar EmptyFC impName)
                                    (map (\x => (x, IBindVar vfc x)) imps)
               let irhs = foldl (\ f, field => field f) (IVar vfc (iconstructor cdata)) fields
               let impFn = IDef vfc impName [PatClause vfc ilhs irhs]
               log "elab.implementation" 5 $ "Implementation record: " ++ show impFn

               -- If it's a named implementation, add it as a global hint while
               -- elaborating the record and bodies
               when named $ addOpenHint impName

               -- Update nested names so we elaborate the body in the right
               -- environment
               names' <- traverse applyEnv (impName :: mtops)
               let nest' = { names $= (names' ++) } nest

               traverse_ (processDecl [] nest' env) [impFn]
               unsetFlag vfc impName BlockedHint

               setFlag vfc impName TCInline
               -- it's the methods we're interested in, not the implementation
               setFlag vfc impName (SetTotal PartialOK)

               -- 4. Elaborate the method bodies
               upds <- traverse methNameUpdate (zip (map (.nameVal) (methods cdata)) mtops)
               body' <- traverse (updateBody upds) body

               log "elab.implementation" 10 $ "Implementation body: " ++ show body'
               traverse_ (processDecl [] nest' env) body'

               -- inline flag has done its job, and outside the interface
               -- it can hurt, so unset it now
               unsetFlag vfc impName TCInline

               -- Reset the open hints (remove the named implementation)
               setOpenHints hs

    where
    vfc : FC
    vfc = virtualiseFC ifc

    -- The function a nested name holds is kept, so it names only what it
    -- needs: `vfc`, a local definition, is applied to everything
    -- elabImplementation binds, its cells among them.
    applyEnv : Name ->
               Core (Name, (Maybe Name, List (Var vars), FC -> NameType -> Term vars))
    applyEnv n
        = do n' <- resolveName n
             pure (Resolved n', (Nothing, reverse (allVars env),
                      \fn, nt => applyToFull (virtualiseFC ifc)
                                     (Ref (virtualiseFC ifc) nt (Resolved n')) env))

    -- The arguments of a method's field, which its function is given
    getArgs : Term vs -> List (Name, RigCount, PiInfo RawImp)
    getArgs (Bind _ x (Pi _ c p _) sc) = (x, c, forgetDef p) :: getArgs sc
    getArgs _ = []

    -- The constructor's arguments that are fields
    fieldBinders : List (Term scope) -> Term vs -> List (Name, RigCount, PiInfo RawImp)
    fieldBinders target (Bind _ x (Pi _ c p _) sc)
        = maybe ((x, c, forgetDef p) ::) (const id) (standsFor sc target) (fieldBinders target sc)
    fieldBinders _ _ = []

    impsApply : RawImp -> List (Name, RawImp) -> RawImp
    impsApply fn [] = fn
    impsApply fn ((n, arg) :: ns)
        = impsApply (INamedApp vfc fn n arg) ns

    mkLam : List (Name, RigCount, PiInfo RawImp) -> RawImp -> RawImp
    mkLam [] tm = tm
    mkLam ((x, c, p) :: xs) tm
        = ILam EmptyFC c p (Just x) (Implicit vfc False) (mkLam xs tm)

    applyTo : RawImp -> List (Name, RigCount, PiInfo RawImp) -> RawImp
    applyTo tm [] = tm
    applyTo tm ((x, c, Explicit) :: xs)
        = applyTo (IApp EmptyFC tm (IVar EmptyFC x)) xs
    applyTo tm ((x, c, AutoImplicit) :: xs)
        = applyTo (INamedApp EmptyFC tm x (IVar EmptyFC x)) xs
    applyTo tm ((x, c, Implicit) :: xs)
        = applyTo (INamedApp EmptyFC tm x (IVar EmptyFC x)) xs
    applyTo tm ((x, c, DefImplicit _) :: xs)
        = applyTo (INamedApp EmptyFC tm x (IVar EmptyFC x)) xs

    methName : Name -> Core Name
    methName (NS _ n) = methName n
    methName n
        = do display <- intern (show n)
             root <- intern (show n ++ "_" ++ show iname ++ "_" ++
                             (if named then show impName_in else "") ++
                             showSep "_" (map show ps))
             defs <- get Ctxt
             pure (DN display (NS (ownNS defs) (UN $ Basic root)))

    -- A method's own arguments, named apart from the implementation's
    -- implicits, since its function is given both by name
    apart : (imps, own : List Name) -> Term vs -> Core (Term vs)
    apart imps own (Bind fc x b@(Pi {}) sc)
        = do x' <- the (Core Name) $ case x of
                        UN (Basic i) =>
                          if x `elem` imps
                             then UN . Basic <$> genUniqueIdent (mapMaybe ident (imps ++ own)) i
                             else pure x
                        _ => pure x
             pure $ Bind fc x' b (compat !(apart imps own sc))
      where
        ident : Name -> Maybe Ident
        ident (UN (Basic i)) = Just i
        ident _ = Nothing
    apart imps own ty = pure ty

    -- What the record gives for a field of the constructor, and the field's
    -- value. A parent is searched for by the record, and by a method's type
    -- where the type mentions it. A method's function is declared at its
    -- field's type, and the record gives the function eta expanded over the
    -- field's arguments, so that implicits get inserted in the right place.
    implField : {scope : _} -> List Method -> Int -> (imps : List Name) ->
                NestedNames scope -> Env Term scope ->
                (Name, RigCount, PiInfo RawImp) -> Term scope ->
                Core (RawImp -> RawImp, Core (Term scope))
    implField _ idx imps nest given (_, _, AutoImplicit) ty
        = pure (\f => IAutoApp vfc f (ISearch vfc),
                checkTerm idx InType [] nest given (ISearch vfc) (gnf given ty))
    implField declared _ imps _ given (meth, rig, _) field
        = do n <- inCurrentNS !(methName meth)
             ty <- apart imps (map fst (getArgs field)) field
             let treq = findBy (\m => m.totReq <* guard (dropNS m.nameVal == meth)) declared
             let opts = if isJust $ findTotality opts_in
                          then opts_in
                          else maybe opts_in (\t => Totality t :: opts_in) treq
             idx <- undefinedEntry vfc n
             declareType vars [] vfc vfc rig vis opts n idx given ty
             let args = getArgs ty
             let arg = mkLam args
                         (impsApply (applyTo (IVar EmptyFC n) args)
                                    (map (\i => (i, IVar vfc i)) imps))
             pure (\f => IApp vfc f arg,
                   pure (applyToFull vfc (Ref vfc Func (Resolved idx)) given))

    -- The mapping from a method's name to the implementation's function for it
    methNameUpdate : (Name, Name) -> Core (Name, Name)
    methNameUpdate (UN mn, fn) = pure (UN mn, fn)
    methNameUpdate (NS _ mn, fn) = methNameUpdate (mn, fn)
    methNameUpdate (mn, fn) = pure (UN (Basic !(rootIdent mn)), fn) -- probably impossible

    findMethName : List (Name, Name) -> FC -> Name -> Core Name
    findMethName ns fc n
        = case lookup n ns of
               Nothing => throw (GenericMsg fc
                                (show n ++ " is not a method of " ++
                                 show iname))
               Just n' => pure n'

    updateApp : List (Name, Name) -> RawImp -> Core RawImp
    updateApp ns (IVar fc n)
        = do n' <- findMethName ns fc n
             pure (IVar fc n')
    updateApp ns (IApp fc f arg)
        = do f' <- updateApp ns f
             pure (IApp fc f' arg)
    updateApp ns (IWithApp fc f arg)
        = do f' <- updateApp ns f
             pure (IWithApp fc f' arg)
    updateApp ns (IAutoApp fc f arg)
        = do f' <- updateApp ns f
             pure (IAutoApp fc f' arg)
    updateApp ns (INamedApp fc f x arg)
        = do f' <- updateApp ns f
             pure (INamedApp fc f' x arg)
    updateApp ns tm
        = throw (GenericMsg (getFC tm) "Invalid method definition")

    updateClause : List (Name, Name) -> ImpClause ->
                   Core ImpClause
    updateClause ns (PatClause fc lhs rhs)
        = do lhs' <- updateApp ns lhs
             pure (PatClause fc lhs' rhs)
    updateClause ns (WithClause fc lhs rig wval prf flags cs)
        = do lhs' <- updateApp ns lhs
             cs' <- traverse (updateClause ns) cs
             pure (WithClause fc lhs' rig wval prf flags cs')
    updateClause ns (ImpossibleClause fc lhs)
        = do lhs' <- updateApp ns lhs
             pure (ImpossibleClause fc lhs')

    updateBody : List (Name, Name) -> ImpDecl -> Core ImpDecl
    updateBody ns (IDef fc n cs)
        = do cs' <- traverse (updateClause ns) cs
             n' <- findMethName ns fc n
             pure (IDef fc n' cs')
    updateBody ns e
        = throw (GenericMsg (getFC e)
                   "Implementation body can only contain definitions")

