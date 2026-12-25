-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Idris.Elab.Interface

import Core.Env
import Core.Unify

import Idris.REPL.Opts
import Idris.Syntax

import TTImp.BindImplicits
import TTImp.ProcessDecls
import TTImp.ProcessType
import TTImp.Elab.Check
import TTImp.TTImp
import TTImp.Utils

import Libraries.Data.ANameMap
import Libraries.Data.List.Extra
import Libraries.Data.List.SizeOf
import Libraries.Data.List.Thin
import Libraries.Data.WithDefault

%default covering

------------------------------------------------------------------------
-- Signature

record Signature where
  constructor MkSignature
  count    : RigCount
  flags    : List FnOpt
  name     : WithFC Name
  isData   : Bool
  type     : RawImp

||| The name an implementation's dictionary is bound by in the types of its
||| methods.
export
constructorBindName : Name
constructorBindName = knownUN K__con

-- Give implicit Pi bindings explicit names, if they don't have one already,
-- because we need them to be consistent everywhere we refer to them
namePis : Int -> RawImp -> RawImp
namePis i (IPi fc r info n ty sc)
    = let (n', i') = if isImplicit info && isUnnamed n
                        then (Just (MN (known Ki_con) i), i + 1)
                        else (n, i)
       in IPi fc r info n' ty (namePis i' sc)
  where
    isUnnamed : Maybe Name -> Bool
    isUnnamed = maybe True isUnderscoreName
namePis i (IBindHere fc m ty) = IBindHere fc m (namePis i ty)
namePis i ty = ty

||| What an interface's body declares: a method's signature (or an
||| abstract type's), or a method's default definition. A declaration of any
||| other kind declares nothing the interface holds, so it is refused where
||| it is written rather than dropped.
data BodyPart : Type where
  Sig : Signature -> BodyPart
  Default : (FC, List FnOpt, Name, List ImpClause) -> BodyPart

bodyPart : ImpDecl -> Core BodyPart
bodyPart (IClaim (MkFCVal _ $ MkIClaimData c _ opts ty))
    = pure $ Sig $ MkSignature { count    = c
                               , flags    = opts
                               , name     = ty.tyName
                               , isData   = False
                               , type     = namePis 0 ty.val
                               }
bodyPart (IData _ _ _ (MkImpLater fc n ty))
    = pure $ Sig $ MkSignature { count    = erased
                               , flags    = [Invertible]
                               , name     = NoFC n
                               , isData   = True
                               , type     = namePis 0 ty
                               }
bodyPart (IDef fc n cs) = pure $ Default (fc, [], n, cs)
bodyPart d
    = throw (GenericMsg (getFC d)
               "An interface body holds only method signatures, abstract types and default definitions")

||| A body's signatures and default definitions, each in the order written.
splitParts : List BodyPart -> (List Signature, List (FC, List FnOpt, Name, List ImpClause))
splitParts [] = ([], [])
splitParts (Sig s :: ps) = mapFst (s ::) (splitParts ps)
splitParts (Default d :: ps) = mapSnd (d ::) (splitParts ps)

------------------------------------------------------------------------


mkDataTy : FC -> List (Name, (RigCount, RawImp)) -> RawImp
mkDataTy fc [] = IType fc
mkDataTy fc ((n, (_, ty)) :: ps)
    = IPi fc top Explicit (Just n) ty (mkDataTy fc ps)

jname : (Name, (RigCount, RawImp)) -> (Maybe Name, RigCount, RawImp)
jname (n, rig, t) = (Just n, rig, t)

mkTy : FC -> PiInfo RawImp ->
       List (Maybe Name, RigCount, RawImp) -> RawImp -> RawImp
mkTy fc imp [] ret = ret
mkTy fc imp ((n, c, argty) :: args) ret
    = IPi fc c imp n argty (mkTy fc imp args ret)

mkIfaceData : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              FC -> WithDefault Visibility Private -> Env Term vars ->
              List (Maybe Name, RigCount, RawImp) ->
              Name -> Name -> List (Name, (RigCount, RawImp)) ->
              Maybe (List1 Name) -> List (Name, RigCount, RawImp) -> Core ImpDecl
mkIfaceData {vars} ifc def_vis env constraints n conName ps dets meths
    = let opts = [NoHints, UniqueSearch] ++
                 maybe [] (singleton . SearchBy) dets
          pNames = map fst ps
          retty = apply (IVar vfc n) (map (IVar EmptyFC) pNames)
          conty = mkTy vfc Implicit (map jname ps) $
                  mkTy vfc AutoImplicit (map bhere constraints) $
                  mkTy vfc Explicit (map bname meths) retty
          con = MkWithFCTyName vfc (NoFC conName) !(bindTypeNames ifc [] (pNames ++ map fst meths ++ toList vars) conty)
          bound = pNames ++ map fst meths ++ toList vars in

          pure $ IData vfc def_vis Nothing {- ?? -}
               $ MkImpData vfc n
                   (Just !(bindTypeNames ifc [] bound (mkDataTy vfc ps)))
                   opts [con]
  where
    vfc : FC
    vfc = virtualiseFC ifc

    bname : (Name, RigCount, RawImp) -> (Maybe Name, RigCount, RawImp)
    bname (n, c, t) = (Just n, c, IBindHere (getFC t) (PI erased) t)

    bhere : (Maybe Name, RigCount, RawImp) -> (Maybe Name, RigCount, RawImp)
    bhere (n, c, t) = (n, c, IBindHere (getFC t) (PI erased) t)

-- Get the implicit arguments for a method declaration or constraint hint
-- to allow us to build the data declaration
getMethDecl : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              Env Term vars -> NestedNames vars ->
              (params : List (Name, (RigCount, RawImp))) ->
              (mnames : List Name) ->
              (RigCount, nm, RawImp) ->
              Core (nm, RigCount, RawImp)
getMethDecl {vars} env nest params mnames (c, nm, ty)
    = do let paramNames = map fst params
         ty_imp <- bindTypeNames EmptyFC [] (paramNames ++ mnames ++ toList vars) ty
         pure (nm, c, stripParams paramNames ty_imp)
  where
    -- We don't want the parameters to explicitly appear in the method
    -- type in the record for the interface (they are parameters of the
    -- interface type), so remove it here
    stripParams : List Name -> RawImp -> RawImp
    stripParams ps (IPi fc r p mn arg ret)
        = if (maybe False (\n => n `elem` ps) mn)
             then stripParams ps ret
             else IPi fc r p mn arg (stripParams ps ret)
    stripParams ps ty = ty

||| The interface's argument a binder of its constructor stands for: the one
||| where the constructor's result has the binder. The result has no field, so
||| for a field there is none. The constructor can bind fewer arguments than the
||| interface, as elaborating a method's type can solve one.
export
standsFor : {0 vars, vs : Scope} -> Term (x :: vs) -> (target : List (Term vars)) -> Maybe (Term vars)
standsFor sc target = go Z sc
  where
    -- An argument whose type starts with implicits is there eta expanded
    isBinder : {0 inner : Scope} -> (lams, i : Nat) -> Term inner -> Bool
    isBinder lams i (Bind _ _ (Lam {}) body) = isBinder (S lams) (S i) body
    isBinder lams i tm
        = case getFnArgs tm of
               (Local _ _ idx _, args) => idx == i && length args == lams
               _ => False

    go : {0 inner : Scope} -> Nat -> Term inner -> Maybe (Term vars)
    go i (Bind _ _ (Pi {}) sc) = go (S i) sc
    go i result = findBy (\ (r, arg) => arg <$ guard (isBinder Z i r))
                         (zip (snd (getFnArgs result)) target)

||| The constructor's result at the interface's arguments `target`.
export
resultAt : SizeOf dropped -> SubstEnv dropped vars -> (target : List (Term vars)) ->
           Term (dropped ++ vars) -> Term vars
resultAt s given target (Bind fc _ (Pi {}) sc)
    = resultAt (suc s) (fromMaybe (Erased fc Placeholder) (standsFor sc target) :: given) target sc
resultAt s given _ result = substs s given result

||| Gives each field of an interface's constructor, its parents and then its
||| methods, to the function that has a use for it, at the interface's
||| arguments `target`. A field's type is read at the values of the fields
||| before it, and its function answers what the caller collects and how to
||| make the field's value, which is made only where a later field's type
||| mentions it.
export
overFields : SizeOf dropped -> SubstEnv dropped vars -> (target : List (Term vars)) ->
             List (Term vars -> Core (a, Core (Term vars))) ->
             Term (dropped ++ vars) -> Core (List a)
overFields s given target fields (Bind _ _ (Pi _ _ _ ty) sc)
    = case (standsFor sc target, fields) of
           (Just arg, _) => overFields (suc s) (arg :: given) target fields sc
           (Nothing, []) => throw (InternalError "An interface's constructor has more fields than its interface")
           (Nothing, field :: fields) =>
             do (got, value) <- field (substs s given ty)
                rest <- case shrink sc (Drop Refl) of
                             Just sc' => overFields s given target fields sc'
                             Nothing => do val <- value
                                           overFields (suc s) (val :: given) target fields sc
                pure (got :: rest)
overFields _ _ _ [] _ = pure []
overFields _ _ _ _ _ = throw (InternalError "An interface's constructor has fewer fields than its interface")

-- Declares the function that reads a field of an implementation, at the type
-- the constructor gives the field, and defines it. Its value is the function
-- at the implementation in scope.
fieldFunction : {vars, scope : _} ->
                {auto c : Ref Ctxt Defs} ->
                {auto u : Ref UST UState} ->
                {auto dl : Ref DLY DelayedElabs} ->
                {auto s : Ref Syn SyntaxInfo} ->
                {auto o : Ref ROpts REPLOpts} ->
                FC -> Env Term vars -> NestedNames vars ->
                RigCount -> Visibility -> List FnOpt ->
                Name -> (lhs, rhs : RawImp) ->
                Env Term scope -> Term scope -> Core ((), Core (Term scope))
fieldFunction fc env nest rig vis opts n lhs rhs given ty
    = do idx <- undefinedEntry fc n
         declareType vars [] fc fc rig vis opts n idx given ty
         processDecl [] nest env (IDef fc n [PatClause fc lhs rhs])
         pure ((), pure (applyToFull fc (Ref fc Func (Resolved idx)) given))

-- Get the top level function for implementing a method
methodFunction : {vars, scope : _} ->
                 {auto c : Ref Ctxt Defs} ->
                 {auto u : Ref UST UState} ->
                 {auto dl : Ref DLY DelayedElabs} ->
                 {auto s : Ref Syn SyntaxInfo} ->
                 {auto o : Ref ROpts REPLOpts} ->
                 Env Term vars -> NestedNames vars -> Visibility ->
                 (cname : Name) -> (bindNames, methNames : List Name) ->
                 (params : List (Name, (RigCount, RawImp))) ->
                 Env Term scope -> (Name, Signature) ->
                 Term scope -> Core ((), Core (Term scope))
methodFunction env nest vis cname bindNames methNames params given (mname, sig) ty
    = do cn <- inCurrentNS sig.name.val
         let conapp = apply (IVar vfc cname) (map (IBindVar EmptyFC) bindNames)
         let lhs = INamedApp vfc
                             (IVar sig.name.fc cn) -- See #3409
                             constructorBindName
                             conapp
         let rhs = IVar EmptyFC mname

         -- EtaExpand implicits on both sides:
         -- First, obtain all the implicit names in the prefix of
         -- See idris-lang/Idris2#3474
         (lhs, rhs) <- etaExpandImplicits vfc (implicits ty) lhs rhs

         warnShadowing vfc !(bindTypeNames EmptyFC [] (methNames ++ toList vars) (bindPs params sig.type))
         fieldFunction vfc env nest sig.count vis
                       (if sig.isData then [Inline, Invertible] else [Inline])
                       cn lhs rhs given ty
  where
    vfc : FC
    vfc = virtualiseFC sig.name.fc

    bindPs : List (Name, (RigCount, RawImp)) -> RawImp -> RawImp
    bindPs [] ty = ty
    bindPs ((n, rig, pty) :: ps) ty
        = IPi (getFC pty) rig Implicit (Just n) pty (bindPs ps ty)

    implicits : Term vs -> List Name
    implicits (Bind _ _ (Pi _ _ Explicit _) _) = []
    implicits (Bind _ n (Pi {}) sc) = n :: implicits sc
    implicits _ = []

-- Get the function for chasing a constraint. This is one of the
-- arguments to the record, appearing before the method arguments.
constraintHint : {vars, scope : _} ->
                 {auto c : Ref Ctxt Defs} ->
                 {auto u : Ref UST UState} ->
                 {auto dl : Ref DLY DelayedElabs} ->
                 {auto s : Ref Syn SyntaxInfo} ->
                 {auto o : Ref ROpts REPLOpts} ->
                 FC -> Env Term vars -> NestedNames vars -> Visibility ->
                 Name -> (cname : Name) ->
                 (constraints : List Name) ->
                 (allmeths : List Name) ->
                 Env Term scope -> (Name, RawImp) ->
                 Term scope -> Core ((), Core (Term scope))
constraintHint fc env nest vis iname cname constraints meths given (cn, con) ty
    = do hintDisplay <- intern ("Constraint " ++ show con)
         hintRoot <- intern ("__" ++ show iname ++ "_" ++ show con)
         hintname <- inCurrentNS (DN hintDisplay (UN (Basic hintRoot)))
         let conapp = apply (impsBind (IVar fc cname) constraints)
                            (map (const (Implicit fc True)) meths)
         hint <- fieldFunction fc env nest top vis [Inline, Hint False] hintname
                               (IApp fc (IVar fc hintname) conapp) (IVar fc cn)
                               given ty
         setFlag fc hintname TCInline
         pure hint
  where
    impsBind : RawImp -> List Name -> RawImp
    impsBind fn [] = fn
    impsBind fn (n :: ns)
        = impsBind (IAutoApp fc fn (IBindVar fc n)) ns

-- The constructor's name is made from the interface's text, so its
-- identifiers are new to the session's table.
mkCon : {auto c : Ref Ctxt Defs} -> FC -> Name -> Core Name
mkCon loc (NS ns (UN n))
   = do let str = displayUserName n
        display <- intern (str ++ " at " ++ show loc)
        root <- intern ("__mk" ++ str)
        pure (NS ns (DN display (UN $ Basic root)))
mkCon loc n
   = do let str = show n
        display <- intern (str ++ " at " ++ show loc)
        root <- intern ("__mk" ++ str)
        pure (DN display (UN $ Basic root))

updateIfaceSyn : {auto c : Ref Ctxt Defs} ->
                 {auto s : Ref Syn SyntaxInfo} ->
                 Name -> Name -> List Name ->
                 List Signature -> List (Name, List ImpClause) ->
                 Core ()
updateIfaceSyn iname cn ps ms ds
    = do let info = MkIFaceInfo cn ps (map method ms) ds
         update Syn { ifaces     $= addName iname info,
                      saveIFaces $= (iname :: ) }
 where
    method : Signature -> Method
    method decl = MkWithNameRigTot decl.name decl.count (findTotality decl.flags) ()

export
elabInterface : {vars : _} ->
                {auto c : Ref Ctxt Defs} ->
                {auto u : Ref UST UState} ->
                {auto dl : Ref DLY DelayedElabs} ->
                {auto s : Ref Syn SyntaxInfo} ->
                {auto o : Ref ROpts REPLOpts} ->
                FC -> WithDefault Visibility Private ->
                Env Term vars -> NestedNames vars ->
                (constraints : List (Maybe Name, RawImp)) ->
                Name ->
                (params : List (Name, (RigCount, RawImp))) ->
                (dets : Maybe (List1 Name)) ->
                (conName : Maybe (WithDocFC Name)) ->
                List ImpDecl ->
                Core ()
elabInterface {vars} ifc def_vis env nest constraints iname params dets mcon body
    = do fullIName <- getFullName iname
         ns_iname <- inCurrentNS fullIName
         conName_in <- maybe (mkCon vfc fullIName) (pure . val) mcon
         -- Machine generated names need to be qualified when looking them up
         conName <- inCurrentNS conName_in
         (meth_sigs, defaults) <- splitParts <$> traverse bodyPart body
         let meth_decls = meth_sigs
         let meth_names = map (val . name) meth_decls

         elabAsData conName meth_names meth_sigs
         elabFields conName meth_names meth_sigs
         ds <- traverse (elabDefault meth_decls) defaults

         ns_meths <- traverse (\mt => do n <- traverse inCurrentNS mt.name
                                         pure ({ name := n } mt)) meth_decls
         updateIfaceSyn ns_iname conName
                        paramNames ns_meths ds
  where
    vfc : FC
    vfc = virtualiseFC ifc

    paramNames : List Name
    paramNames = map fst params

    nameConstraints : List (Maybe Name, RawImp) -> Core (List (Name, RawImp))
    nameConstraints [] = pure []
    nameConstraints ((_, ty) :: rest)
        = pure $ (!(genVarName (known Kconstraint)), ty) :: !(nameConstraints rest)

    -- Elaborate the data declaration part of the interface
    elabAsData : (conName : Name) -> List Name ->
                 List Signature ->
                 Core ()
    elabAsData conName meth_names meth_sigs
        = do -- set up the implicit arguments correctly in the method
             -- signatures and constraint hints
             meths <- traverse (\ meth => getMethDecl env nest params meth_names
                                          (meth.count, meth.name.val, meth.type))
                                meth_sigs
             log "elab.interface" 5 $ "Method declarations: " ++ show meths

             consts <- traverse (getMethDecl env nest params meth_names . (top,)) constraints
             log "elab.interface" 5 $ "Constraints: " ++ show consts

             dt <- mkIfaceData vfc def_vis env consts iname conName params
                                  dets meths
             log "elab.interface" 10 $ "Methods: " ++ show meths
             log "elab.interface" 5 $ "Making interface data type " ++ show dt
             processDecls nest env [dt]

    -- Declare and define the functions that read an implementation's fields.
    -- The constructor's type is the one elaboration of the fields' types.
    elabFields : (conName : Name) -> List Name -> List Signature -> Core ()
    elabFields conName methNames methSigs
        = do hints <- nameConstraints constraints
             bindNames <- for methNames $ \ n => rootIdent n >>= genVarName
             defs <- get Ctxt
             Just conty <- lookupTyExact conName (gamma defs)
                  | Nothing => throw (UndefinedName ifc conName)
             let fields = length hints + length methSigs
             let (own ** (_, ps, fieldTys)) = openType (writtenArity conty `minus` fields) Env.empty conty
             let given : PiInfo (Term (own ++ Scope.empty)) -> Env Term (Interface.constructorBindName :: own ++ Scope.empty)
                 given info = Pi vfc top info (resultAt zero [] [] fieldTys) :: ps
             -- Methods have same visibility as data declaration
             let vis = collapseDefault def_vis
             ignore $ overFields zero [] []
                        (map (constraintHint vfc env nest vis iname conName
                                             (map fst hints) methNames (given Explicit)) hints ++
                         map (methodFunction env nest vis conName bindNames methNames params (given AutoImplicit))
                             (zip bindNames methSigs))
                        (weaken fieldTys)
             traverse_ (\n => do mn <- inCurrentNS n
                                 setFlag vfc mn Inline
                                 setFlag vfc mn TCInline
                                 setFlag vfc mn Overloadable) methNames

    -- Check that a default definition is correct. We just discard it here once
    -- we know it's okay, since we'll need to re-elaborate it for each
    -- instance, to specialise it
    elabDefault : List Signature ->
                  (FC, List FnOpt, Name, List ImpClause) ->
                  Core (Name, List ImpClause)
    elabDefault tydecls (dfc, opts, n, cs)
        = do -- orig <- branch

             dn_in <- (\ i => MN i 0) <$> intern ("Default implementation of " ++ show n)
             dn <- inCurrentNS dn_in

             Just sig <- pure (findBy (\ d => d <$ guard (n == d.name.val)) tydecls)
                  | Nothing => throw (GenericMsg dfc ("No method named " ++ show n ++ " in interface " ++ show iname))
             defs <- get Ctxt
             Just dty <- lookupTyExact !(inCurrentNS n) (gamma defs)
                  | Nothing => throw (UndefinedName dfc n)
             idx <- undefinedEntry vdfc dn
             declareType vars [] vdfc vdfc sig.count (collapseDefault def_vis) [] dn idx Env.empty dty

             cs' <- traverse (changeName dn) cs
             log "elab.interface.default" 5 $ "Default method body " ++ show cs'

             processDecl [] nest env (IDef vdfc dn cs')
             -- Reset the original context, we don't need to keep the definition
             -- Actually we do for the metadata and name map!
--              put Ctxt orig
             pure (n, cs)
      where
        vdfc : FC
        vdfc = virtualiseFC dfc

        changeNameTerm : Name -> RawImp -> Core RawImp
        changeNameTerm dn (IVar fc n')
            = pure (if n /= n' then IVar fc n' else IVar fc dn)
        changeNameTerm dn (IApp fc f arg)
            = IApp fc <$> changeNameTerm dn f <*> pure arg
        changeNameTerm dn (IAutoApp fc f arg)
            = IAutoApp fc <$> changeNameTerm dn f <*> pure arg
        changeNameTerm dn (INamedApp fc f x arg)
            = INamedApp fc <$> changeNameTerm dn f <*> pure x <*> pure arg
        changeNameTerm dn tm = pure tm

        changeName : Name -> ImpClause -> Core ImpClause
        changeName dn (PatClause fc lhs rhs)
            = PatClause fc <$> changeNameTerm dn lhs <*> pure rhs
        changeName dn (WithClause fc lhs rig wval prf flags cs)
            = WithClause fc
                 <$> changeNameTerm dn lhs
                 <*> pure rig
                 <*> pure wval
                 <*> pure prf
                 <*> pure flags
                 <*> traverse (changeName dn) cs
        changeName dn (ImpossibleClause fc lhs)
            = ImpossibleClause fc <$> changeNameTerm dn lhs
