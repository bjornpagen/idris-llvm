-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Idris.Elab.Interface

import Core.Env
import Core.Unify
import Data.SortedMap as SM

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

mkTy : FC -> PiInfo RawImp ->
       List (Maybe Name, RigCount, RawImp) -> RawImp -> RawImp
mkTy fc imp [] ret = ret
mkTy fc imp ((n, c, argty) :: args) ret
    = IPi fc c imp n argty (mkTy fc imp args ret)

-- `bound` holds the names a type in the interface does not bind implicitly:
-- the interface's parameters, its methods and the names in scope
mkIfaceData : {auto c : Ref Ctxt Defs} ->
              FC -> WithDefault Visibility Private -> (bound : List Name) ->
              List (Maybe Name, RigCount, RawImp) ->
              Name -> Name -> List (Name, (RigCount, RawImp)) ->
              Maybe (List1 Name) -> List (Maybe Name, RigCount, RawImp) -> Core ImpDecl
mkIfaceData vfc def_vis bound constraints n conName ps dets meths
    = let opts = [NoHints, UniqueSearch] ++
                 maybe [] (singleton . SearchBy) dets
          retty = apply (IVar vfc n) (map (IVar EmptyFC . fst) ps)
          conty = mkTy vfc Implicit (map (mapFst Just) ps) $
                  mkTy vfc AutoImplicit constraints $
                  mkTy vfc Explicit meths retty
          con = MkWithFCTyName vfc (NoFC conName) !(bindTypeNames vfc [] bound conty) in

          pure $ IData vfc def_vis Nothing
               $ MkImpData vfc n
                   (Just (mkTy vfc Explicit (map (\ (p, _, ty) => (Just p, top, ty)) ps) (IType vfc)))
                   opts [con]

-- A method declaration's or constraint hint's binder in the interface's
-- constructor, which binds its implicit arguments at its own type
getMethDecl : {auto c : Ref Ctxt Defs} ->
              (paramNames, bound : List Name) ->
              (RigCount, Maybe Name, RawImp) ->
              Core (Maybe Name, RigCount, RawImp)
getMethDecl paramNames bound (c, nm, ty)
    = do ty_imp <- bindTypeNames EmptyFC [] bound ty
         let field = stripParams paramNames ty_imp
         pure (nm, c, IBindHere (getFC field) (PI erased) field)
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

-- Only constructor parameters occur in the result. Index by binder position,
-- adjusting under eta expansion. The right fold gives earlier hits precedence.
argumentsAt : Nat -> Term vs -> List (Term vars) -> SM.SortedMap Nat (Term vars)
argumentsAt _ _ [] = SM.empty
argumentsAt n (Bind _ _ (Pi {}) sc) target = argumentsAt (S n) sc target
argumentsAt n tm target = foldr (\ (r, arg), m => maybe m (\i => SM.insert i arg m) (position 0 r))
                                SM.empty (zip (getArgs tm) target)
  where
    position : {0 inner : Scope} -> Nat -> Term inner -> Maybe Nat
    position d (Bind _ _ (Lam {}) body) = position (S d) body
    position d t = case getFnArgs t of
      (Local _ _ i _, args) => minus (d + n) (S i) <$ guard (d <= i && i < d + n && length args == d)
      _ => Nothing

export
data AppliedConstructor : Scope -> Type where
  AppliedTo : Term vars -> SM.SortedMap Nat (Term vars) -> AppliedConstructor vars

export
constructorAt : List (Term vars) -> Term vars -> AppliedConstructor vars
constructorAt target tm = AppliedTo tm (argumentsAt 0 tm target)

export
fieldBinders : AppliedConstructor vars -> List (Name, RigCount, PiInfo RawImp)
fieldBinders (AppliedTo tm args) = go 0 tm
  where
    go : Nat -> Term vs -> List (Name, RigCount, PiInfo RawImp)
    go i (Bind _ x (Pi _ c p _) sc) =
      maybe ((x, c, forgetDef p) ::) (const id) (SM.lookup i args) (go (S i) sc)
    go _ _ = []

export
resultAt : AppliedConstructor vars -> Term vars
resultAt (AppliedTo tm args) = go 0 zero [] tm
  where
    go : Nat -> SizeOf ds -> SubstEnv ds vars -> Term (ds ++ vars) -> Term vars
    go i sz env (Bind fc _ (Pi {}) sc) =
      go (S i) (suc sz) (fromMaybe (Erased fc Placeholder) (SM.lookup i args) :: env) sc
    go _ sz env t = substs sz env t

||| Visit parents then methods. Dropping an unused field preserves the indices
||| of later binders, so both paths advance one original constructor position.
export
overFields : AppliedConstructor vars -> List (Term vars -> Core (a, Core (Term vars))) -> Core (List a)
overFields (AppliedTo tm args) fields = go 0 zero [] fields tm
  where
    go : Nat -> SizeOf ds -> SubstEnv ds vars ->
         List (Term vars -> Core (a, Core (Term vars))) -> Term (ds ++ vars) -> Core (List a)
    go i sz env fs (Bind _ _ (Pi _ _ _ ty) sc) = case (SM.lookup i args, fs) of
      (Just arg, _) => go (S i) (suc sz) (arg :: env) fs sc
      (Nothing, []) => throw (InternalError "An interface's constructor has more fields than its interface")
      (Nothing, field :: rest) => do
        (got, value) <- field (substs sz env ty)
        more <- case shrink sc (Drop Refl) of
          Just sc' => go (S i) sz env rest sc'
          Nothing => do val <- value
                        go (S i) (suc sz) (val :: env) rest sc
        pure (got :: more)
    go _ _ _ [] _ = pure []
    go _ _ _ _ _ = throw (InternalError "An interface's constructor has fewer fields than its interface")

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
                 (cname : Name) -> (bindNames : List Name) ->
                 (params : List (Name, (RigCount, RawImp))) ->
                 Env Term scope -> (Name, Signature) ->
                 Term scope -> Core ((), Core (Term scope))
methodFunction env nest vis cname bindNames params given (mname, sig) ty
    = do cn <- inCurrentNS sig.name.val
         let conapp = apply (IVar vfc cname) (map (IBindVar EmptyFC) bindNames)
         let lhs = INamedApp vfc
                             (IVar sig.name.fc cn)
                             constructorBindName
                             conapp
         let rhs = IVar EmptyFC mname

         -- Eta-expand the method type's leading implicits on both sides
         (lhs, rhs) <- etaExpandImplicits vfc (implicits ty) lhs rhs

         warnShadowing vfc (bindPs params sig.type)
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

updateIfaceSyn : {auto s : Ref Syn SyntaxInfo} ->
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
         let meth_names = map (val . name) meth_sigs

         elabAsData conName meth_names meth_sigs
         elabFields conName meth_names meth_sigs
         ds <- traverse (elabDefault meth_sigs) defaults

         ns_meths <- traverse (\mt => do n <- traverse inCurrentNS mt.name
                                         pure ({ name := n } mt)) meth_sigs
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
             let bound = paramNames ++ meth_names ++ toList vars
             meths <- traverse (\ meth => getMethDecl paramNames bound
                                          (meth.count, Just meth.name.val, meth.type))
                                meth_sigs
             log "elab.interface" 5 $ "Method declarations: " ++ show meths

             consts <- traverse (getMethDecl paramNames bound . (top,)) constraints
             log "elab.interface" 5 $ "Constraints: " ++ show consts

             dt <- mkIfaceData vfc def_vis bound consts iname conName params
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
             let result = resultAt (constructorAt [] fieldTys)
             let given : PiInfo (Term (own ++ Scope.empty)) -> Env Term (Interface.constructorBindName :: own ++ Scope.empty)
                 given info = Pi vfc top info result :: ps
             -- Methods have same visibility as data declaration
             let vis = collapseDefault def_vis
             ignore $ overFields (constructorAt [] (weaken fieldTys))
                        (map (constraintHint vfc env nest vis iname conName
                                             (map fst hints) methNames (given Explicit)) hints ++
                         map (methodFunction env nest vis conName bindNames params (given AutoImplicit))
                             (zip bindNames methSigs))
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
        = do dn_in <- (\ i => MN i 0) <$> intern ("Default implementation of " ++ show n)
             dn <- inCurrentNS dn_in

             Just sig <- pure (findBy (\ d => d <$ guard (n == d.name.val)) tydecls)
                  | Nothing => throw (GenericMsg dfc ("No method named " ++ show n ++ " in interface " ++ show iname))
             defs <- get Ctxt
             Just dty <- lookupTyExact !(inCurrentNS n) (gamma defs)
                  | Nothing => throw (UndefinedName dfc n)
             idx <- undefinedEntry vdfc dn
             declareType vars [] vdfc vdfc sig.count (collapseDefault def_vis) [] dn idx Env.empty dty

             let cs' = map (changeName dn) cs
             log "elab.interface.default" 5 $ "Default method body " ++ show cs'

             processDecl [] nest env (IDef vdfc dn cs')
             pure (n, cs)
      where
        vdfc : FC
        vdfc = virtualiseFC dfc

        changeNameTerm : Name -> RawImp -> RawImp
        changeNameTerm dn (IVar fc n')
            = IVar fc (if n == n' then dn else n')
        changeNameTerm dn (IApp fc f arg)
            = IApp fc (changeNameTerm dn f) arg
        changeNameTerm dn (IWithApp fc f arg)
            = IWithApp fc (changeNameTerm dn f) arg
        changeNameTerm dn (IAutoApp fc f arg)
            = IAutoApp fc (changeNameTerm dn f) arg
        changeNameTerm dn (INamedApp fc f x arg)
            = INamedApp fc (changeNameTerm dn f) x arg
        changeNameTerm dn tm = tm

        changeName : Name -> ImpClause -> ImpClause
        changeName dn (PatClause fc lhs rhs)
            = PatClause fc (changeNameTerm dn lhs) rhs
        changeName dn (WithClause fc lhs rig wval prf flags cs)
            = WithClause fc (changeNameTerm dn lhs) rig wval prf flags
                         (map (changeName dn) cs)
        changeName dn (ImpossibleClause fc lhs)
            = ImpossibleClause fc (changeNameTerm dn lhs)
