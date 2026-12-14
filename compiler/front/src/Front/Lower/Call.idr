-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Call, constructor, primitive, union-coercion, and closure-application lowering.
module Front.Lower.Call

import Algebra
import Core.Context
import Core.Core
import Core.Directory
import Core.FC
import Core.Name
import Core.Name.Ident
import Core.Name.Namespace
import Core.Name.Scoped
import Core.Options
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Term.Subst
import Core.TT.Var
import Data.List
import Data.Maybe
import Data.String
import Front.Builder
import Front.Diag
import Front.Lower.Audit
import Front.Lower.Env
import Front.Lower.FnSig
import Front.Lower.Hooks
import Front.Lower.Hooks.Buffer
import Front.Lower.Hooks.Strings
import Front.Lower.Hooks.Util
import Front.Lower.State
import Front.Lower.SumType
import Front.Lower.Types
import Front.Lower.Unify
import Front.Prims.Arith
import Front.Prims.Hooks
import Front.Prims.Types
import Libraries.Data.IntMap
import Libraries.Utils.Path
import Data.SortedMap
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

-- Specialization can omit leading erased binders. Skipping a stored binder
-- would pair the next argument with the wrong field type.
ctorFields : CtorInfo -> List (Term vars) -> Maybe (List (Term vars, Ty))
ctorFields ci args = go (minus (length ci.erasedPos) (length args)) ci.erasedPos args ci.fieldTys
  where
    go : Nat -> List Bool -> List (Term vars) -> List Ty -> Maybe (List (Term vars, Ty))
    go (S k) (True :: es) as ts = go k es as ts
    go Z (True :: es) (_ :: as) ts = go Z es as ts
    go Z (False :: es) (a :: as) (t :: ts) = map ((a, t) ::) (go Z es as ts)
    go Z [] [] [] = Just []
    go _ _ _ _ = Nothing

||| Inject into or project out of a closed type-function union sum when a
||| statically refined branch meets a generalized type-function boundary.
||| Refuses non-unit, non-union type mismatches instead of silently forwarding
||| an ill-typed SSA value.
public export
coerceUnionVal : FC -> UOpId -> Ty -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
coerceUnionVal fc uid actTy expTy b0 =
  if actTy == expTy then ok (uid, b0)
  else if expTy == TUnit then ok (emitConst CUnit b0)
  else case expTy of
    TSum expSid =>
      bindL (lookupSumInfo expSid) $ \case
        Just es =>
          if es.isUnion
            then case unionMember actTy es of
                   Just ci => pure (emitCon (fcToLoc fc) ci (if actTy == TUnit then [] else [uid]) b0)
                   Nothing => tryProject
            else tryProject
        Nothing => tryProject
    _ => tryProject
  where
    mismatch : Core (Either FrontErr (UOpId, FnBuilder))
    mismatch = failE (refuse RefType fc
      ("type mismatch: value has type " ++ show actTy ++ ", expected " ++ show expTy)
      "ensure expressions have consistent concrete types across calls and branches")

    tryProject : Core (Either FrontErr (UOpId, FnBuilder))
    tryProject = case actTy of
      TSum actSid =>
        bindL (lookupSumInfo actSid) $ \case
          Just as =>
            if as.isUnion
              then case unionMember expTy as of
                     Just ci => pure (emitField (fcToLoc fc) ci 0 uid b0)
                     Nothing => mismatch
              else mismatch
          Nothing => mismatch
      _ => mismatch

public export
lowerRtArgList : LowerCallbacks -> FC -> LocalEnv vars -> List (RtArg vars) -> FnBuilder ->
                 LowerM (List UOpId, FnBuilder)
lowerRtArgList _ _ _ [] b = ok ([], b)
lowerRtArgList cb fc lenv (RtVal u :: rest) b0 =
  bindL (lowerRtArgList cb fc lenv rest b0) $ \(us, b1) => ok (u :: us, b1)
lowerRtArgList cb fc lenv (RtExpr t ty :: rest) b0 =
  bindL (cb.cbLowerExpr fc lenv t ty b0) $ \(u, b1) =>
  bindL (lowerRtArgList cb fc lenv rest b1) $ \(us, b2) => ok (u :: us, b2)

||| Classify and lower a `Let`/`PLet`/beta-reduced `Lam` argument into a `LocalVal`.
public export
bindLocalArg : LowerCallbacks -> FC -> LocalEnv vars -> RigCount -> Term vars -> Term vars ->
               FnBuilder -> LowerM (LocalVal, FnBuilder)
bindLocalArg cb fc lenv rig val ty b0 =
  if isErased rig then ok (VStatic (substStaticEnv lenv val), b0)
  else let closedTy = substStaticEnv lenv ty in
       bindL (isStaticDomain closedTy) $ \stat => do
         prepVal <- if stat then prepareStatic lenv val else pure val
         hasRt <- hasRuntimeArg lenv prepVal
         if stat && not hasRt
           then (\sVal => Right (VStatic sVal, b0)) <$> normaliseTypeTerm (substStaticEnv lenv prepVal)
           else if stat
             then let (cTm, caps) = abstractRuntimeLocals fc lenv prepVal in
                  if isNil caps
                    then (\sVal => Right (VStatic sVal, b0)) <$> normaliseTypeTerm cTm
                    else ok (VStaticCap cTm caps, b0)
             else bindL (lowerTypeTerm fc closedTy) $ \vTy =>
                  bindL (cb.cbLowerExpr fc lenv val vTy b0) $ \(vUid, b1) =>
                  bindL (closMaskFor vTy closedTy) $ \vMask => ok (VRuntime vUid vTy vMask, b1)

closArity : FC -> Ty -> LowerM Nat
closArity fc (TClosure cid) =
  bindL (requireClosHandle fc cid) $ \h => case h.argTys of
    [_] => map S <$> closArity fc h.retTy
    _   => ok 0
closArity _ _ = ok 0

isErasedTerm : LocalEnv vars -> Term vars -> Bool
isErasedTerm _ (Erased _ _)          = True
isErasedTerm _ (TType _ _)           = True
isErasedTerm lenv (Local _ _ idx p)  = case lookupLocal idx lenv p of VErased => True; VStatic _ => True; _ => False
isErasedTerm _ _                     = False

applyOneClos : LowerCallbacks -> FC -> LocalEnv vars -> UOpId -> Nat -> Term vars ->
               FnBuilder -> LowerM (UOpId, Ty, FnBuilder)
applyOneClos cb fc lenv curUid cid a b0 =
  bindL (requireClosHandle fc cid) $ \h => case h.argTys of
    [argTy] =>
      bindL (cb.cbLowerExpr fc lenv a argTy b0) $ \(aUid, b1) =>
      bindL (emitApplyHandleM fc h curUid [aUid] b1) $ \(nextUid, b2) =>
        ok (nextUid, h.retTy, b2)
    _ => failE (refuse RefUnsupported fc "closure signature arity mismatch in application"
                  "ensure higher-order applications are monomorphic")

partitionPolyArgs : FC -> ClosedTerm -> List (Term vars) -> LocalEnv vars ->
                    LowerM (List (Either ClosedTerm Ty), List (Term vars, Ty), ClosedTerm, List (Term vars))
partitionPolyArgs _ rawTy [] _ = ok ([], [], rawTy, [])
partitionPolyArgs fc rawTy (a :: as) lenv = do
  ty <- normaliseHead rawTy
  case ty of
    Bind _ _ (Pi _ rig _ dom) cod =>
      let ph = Erased fc Placeholder in
      if isErased rig
        then do
          sArg <- normaliseTypeTerm (substStaticEnv lenv a)
          bindL (partitionPolyArgs fc (subst sArg cod) as lenv) $ \(sp, rts, ret, ex) =>
            ok (Left sArg :: sp, rts, ret, ex)
        else bindL (isPolyPi dom) $ \dp =>
             bindL (if dp then ok False else isStaticDomain dom) $ \stat => do
               hasRt <- if stat then hasRuntimeArg lenv a else pure True
               if stat && not hasRt
                 then do
                   sArg <- normaliseTypeTerm (substStaticEnv lenv a)
                   bindL (partitionPolyArgs fc (subst sArg cod) as lenv) $ \(sp, rts, ret, ex) =>
                     ok (Left sArg :: sp, rts, ret, ex)
                 else bindL (lowerTypeTerm fc dom) $ \domTy =>
                      bindL (partitionPolyArgs fc (subst ph cod) as lenv) $ \(sp, rts, ret, ex) =>
                        ok (Right domTy :: sp, (a, domTy) :: rts, ret, ex)
    _ => ok ([], [], ty, a :: as)

public export
applyClosureArgs : LowerCallbacks -> FC -> LocalEnv vars -> UOpId -> Ty -> Maybe ClosedTerm ->
                   List (Term vars) -> FnBuilder -> LowerM (UOpId, Ty, FnBuilder)
applyClosureArgs _ _ _ curUid curTy _ [] b = ok (curUid, curTy, b)
applyClosureArgs cb fc lenv curUid curTy@(TSum sid) _ args@(_ :: _) b0 = do
  st <- get LSt
  case lookup (cast sid) st.polyTys of
    Nothing     => ok (curUid, curTy, b0)
    Just polyTy =>
      bindL (partitionPolyArgs fc polyTy args lenv) $ \(argSpecs, rtExprs, remRetTy, extraArgs) =>
      bindL (lowerTypeTerm fc remRetTy) $ \retTy => do
        st1 <- get LSt
        let key = (sid, map (either (Left . termKey) Right) argSpecs, retTy)
        site <- case SortedMap.lookup key st1.polySites of
          Just s  => pure s
          Nothing => do
            let fnIdx = st1.nextFn
                nm    = "__idris_poly_apply_" ++ show sid ++ "__f" ++ show fnIdx
                params = (TSum sid, Owned) :: map (\(_, t) => (t, Owned)) rtExprs
                s     = MkPolyApplySite (MkFnInfo fnIdx nm params retTy) sid fc argSpecs 0
            put LSt ({ nextFn := S fnIdx, polySites $= insert key s } st1)
            pure s
        bindL (lowerExprListH cb fc lenv rtExprs b0) $ \(rtUids, b1) =>
          bindL (pure (emitCall (fcToLoc fc) site.function (curUid :: rtUids) b1)) $ \(resUid, b2) =>
          if isNil extraArgs then ok (resUid, retTy, b2)
          else applyClosureArgs cb fc lenv resUid retTy (Just remRetTy) extraArgs b2
applyClosureArgs cb fc lenv curUid curTy (Just rawRet) (a :: as) b0 = do
  retTy0 <- normaliseHead rawRet
  case retTy0 of
    Bind _ _ (Pi _ rig _ dom) cod =>
      if isErased rig
        then do sArg <- normaliseTypeTerm (substStaticEnv lenv a)
                applyClosureArgs cb fc lenv curUid curTy (Just (subst sArg cod)) as b0
        else bindL (isPolyPi dom) $ \dp =>
             bindL (if dp then ok False else isStaticDomain dom) $ \stat => do
               hasRt <- hasRuntimeArg lenv a
               if stat && not hasRt
                 then do sArg <- normaliseTypeTerm (substStaticEnv lenv a)
                         applyClosureArgs cb fc lenv curUid curTy (Just (subst sArg cod)) as b0
                 else step (Just (subst (Erased fc Placeholder) cod))
    _ => step Nothing
  where
    step : Maybe ClosedTerm -> Core (Either FrontErr (UOpId, Ty, FnBuilder))
    step nextRet = case curTy of
      TClosure cid => bindL (applyOneClos cb fc lenv curUid cid a b0) $ \(nu, rt, b1) =>
                        applyClosureArgs cb fc lenv nu rt nextRet as b1
      _            => applyClosureArgs cb fc lenv curUid curTy nextRet as b0
applyClosureArgs cb fc lenv curUid (TClosure cid) Nothing (a :: as) b0 =
  bindL (closArity fc (TClosure cid)) $ \cAr =>
  bindL (requireClosHandle fc cid) $ \h => case h.argTys of
    [argTy] =>
      if isErasedTerm lenv a && (argTy /= TUnit || length (a :: as) > cAr)
        then applyClosureArgs cb fc lenv curUid (TClosure cid) Nothing as b0
        else bindL (cb.cbLowerExpr fc lenv a argTy b0) $ \(aUid, b1) =>
             bindL (emitApplyHandleM fc h curUid [aUid] b1) $ \(nextUid, b2) =>
               applyClosureArgs cb fc lenv nextUid h.retTy Nothing as b2
    _ => failE (refuse RefUnsupported fc "closure signature arity mismatch in application"
                  "ensure higher-order applications are monomorphic")
applyClosureArgs _ _ _ curUid curTy Nothing (_ :: _) b0 = ok (curUid, curTy, b0)

public export
applyClosureMasked : LowerCallbacks -> FC -> LocalEnv vars -> UOpId -> Ty -> List Bool ->
                     List (Term vars) -> FnBuilder -> LowerM (UOpId, Ty, FnBuilder)
applyClosureMasked _ _ _ curUid curTy _ [] b = ok (curUid, curTy, b)
applyClosureMasked cb fc lenv curUid curTy [] args b = applyClosureArgs cb fc lenv curUid curTy Nothing args b
applyClosureMasked cb fc lenv curUid curTy (True :: ms) (_ :: as) b =
  applyClosureMasked cb fc lenv curUid curTy ms as b
applyClosureMasked cb fc lenv curUid (TClosure cid) (False :: ms) (a :: as) b0 =
  bindL (applyOneClos cb fc lenv curUid cid a b0) $ \(nu, rt, b1) =>
    applyClosureMasked cb fc lenv nu rt ms as b1
applyClosureMasked _ _ _ curUid curTy (False :: _) (_ :: _) b0 = ok (curUid, curTy, b0)

public export
lowerDataCon : LowerCallbacks -> FC -> Name -> Int -> Nat -> List (Term vars) -> LocalEnv vars ->
               Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerDataCon cb fc dconName tag arity args lenv expTy b0 = do
  fullN <- toFullNames dconName
  let emitConstCoerce : ConstVal -> Ty -> Core (Either FrontErr (UOpId, FnBuilder))
      emitConstCoerce cv ty = let (u, b1) = emitConst cv b0 in coerceUnionVal fc u ty expTy b1
      succOf : Term vars -> Core (Either FrontErr (UOpId, FnBuilder))
      succOf nTm = bindL (cb.cbLowerExpr fc lenv nTm TBig b0) $ \(nU, b1) =>
        let (one, b2) = emitConst (CBig 1) b1 in
        bindL (pure (emitBuiltin (fcToLoc fc) SymBigAdd [nU, one] b2)) $ \(res, b3) =>
          coerceUnionVal fc res TBig expTy b3
      partialCtor : Core (Either FrontErr (UOpId, FnBuilder))
      partialCtor = lowerPartialApp cb fc (DataCon tag arity) fullN arity args lenv expTy b0
  case classifyDataCon fullN of
    Just DCMkUnit  => emitConstCoerce CUnit TUnit
    Just DCFalse   => emitConstCoerce (CBool False) TBool
    Just DCTrue    => emitConstCoerce (CBool True) TBool
    Just DCZ       => emitConstCoerce (CBig 0) TBig
    Just DCFZ      => emitConstCoerce (CBig 0) TBig
    Just DCS       => case args of [nTm] => succOf nTm; _ => partialCtor
    Just DCFS      => case args of [_, nTm] => succOf nTm; _ => partialCtor
    Just DCMkIORes => case args of [_, valTm, _] => cb.cbLowerExpr fc lenv valTm expTy b0; _ => partialCtor
    Just DCMkIO    => case args of [_, fnTm] => cb.cbLowerExpr fc lenv fnTm expTy b0; _ => partialCtor
    _ => if length args < arity then partialCtor
         else case expTy of
           TSum sid =>
             bindL (lookupSumInfo sid) $ \case
               Nothing => failE (refuse RefUnsupported fc ("missing sum info for sum#" ++ show sid) "report this issue")
               Just sinfo =>
                 if sinfo.isUnion
                   then do
                     defs <- get Ctxt
                     Just cdef <- lookupCtxtExact fullN defs.gamma
                       | Nothing => failE (refuse RefUnsupported fc ("unknown constructor " ++ show fullN) "check constructor declaration")
                     bindL (partitionCallArgs fc arity cdef.type args lenv) $ \(_, _, result) =>
                       bindL (lowerTypeTerm fc result) $ \innerTy =>
                         case (innerTy, unionMember innerTy sinfo) of
                           (TSum _, Just uci) =>
                             bindL (lowerDataCon cb fc dconName tag arity args lenv innerTy b0) $ \(innerU, b1) =>
                               pure (emitCon (fcToLoc fc) uci [innerU] b1)
                           _ => failE (refuse RefUnsupported fc ("constructor " ++ show fullN ++ " returns " ++ show innerTy ++ " outside union sum#" ++ show sid)
                                        "ensure the constructor has a concrete result type")
                   else case find (\ci => ci.ctorName == fullN && not ci.isImpossible) sinfo.ctors of
                     Just ci => do
                       Just fields <- pure (ctorFields ci args)
                         | Nothing => failE (refuse RefUnsupported fc ("constructor argument mismatch for " ++ show fullN)
                                        "check the constructor arguments and erased parameters")
                       bindL (lowerExprListH cb fc lenv fields b0) $ \(fUids, b1) =>
                         pure (emitCon (fcToLoc fc) ci fUids b1)
                     Nothing => failE (refuse RefUnsupported fc ("constructor " ++ show fullN ++ " unavailable in sum#" ++ show sid)
                                         "check constructor declaration and type arguments")
           TUnit => do
             defs <- get Ctxt
             case !(lookupCtxtExact fullN defs.gamma) of
               Just cdef =>
                 bindL (partitionCallArgs fc arity cdef.type args lenv) $ \(_, rtTerms, _) =>
                 bindL (lowerRtArgList cb fc lenv rtTerms b0) $ \(_, b1) =>
                   ok (emitConst CUnit b1)
               Nothing => ok (emitConst CUnit b0)
           _     => failE (refuse RefUnsupported fc ("constructor " ++ show fullN ++ " has non-sum expected type " ++ show expTy)
                             "ensure constructor applications have concrete algebraic data types")

lowerPrimApp : LowerCallbacks -> FC -> Name -> {arity : Nat} -> PrimFn arity -> List (Term vars) ->
               LocalEnv vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerPrimApp cb fc fullN {arity} pfn args lenv expTy b0 = case pfn of
  BelieveMe => do
    st <- get LSt
    if isUserSite st.userMods st.inUserCode fc
      then failE (refuse RefEscapeHatch fc "prim__believe_me is forbidden in the strict subset" "remove believe_me from the program")
      else if expTy == TUnit then ok (emitConst CUnit b0)
      else case reverse args of
             (v :: _) => cb.cbLowerExpr fc lenv v expTy b0
             [] => failE (refuse RefPrimitive fc "primitive value operand is missing" "supply a runtime value")
  Crash => failE (refuse RefUnsupported fc "prim__crash in non-tail position" "place prim__crash in tail position")
  _ => if length args < arity
         then lowerPartialApp cb fc Func fullN arity args lenv expTy b0
         else bindL (lowerExprListH cb fc lenv (zip args (primArgTys pfn)) b0) $ \(aUids, b1) =>
                bindL (pure (lowerPrimValue fc pfn aUids b1)) $ \(u, b2) =>
                bindL (pure (operandTy (fcToLoc fc) b2 u)) $ \ty =>
                  coerceUnionVal fc u ty expTy b2

-- The checker remembers which TTC actually supplied a module. A package
-- earlier on the search path can declare the same name and telescope.
export total
rustBuildDir : String -> String -> String
rustBuildDir build digest = build </> "rust" </> digest

rustOrigin : {auto c : Ref Ctxt Defs} -> GlobalDef -> RustLeaf -> Core Bool
rustOrigin def leaf = do
  let NS ns (UN (Basic prim)) = def.fullname | _ => pure False
  let MkFC (PhysicalIdrSrc source) _ _ = def.location | _ => pure False
  True <- pure (nsAsModuleIdent ns == source) | False => pure False
  Right (MkCheckedFile (OnDisk _) (InPackage pkg) _) <- nsToPath def.location source
    | _ => pure False
  dirs <- getDirs
  pure (pkg.dir == (rustBuildDir dirs.build_dir leaf.contractDigest </> "ttc") &&
        leaf.primitive == pkg.name ++ ".Internal.Native." ++ prim.text)

-- Int and Int64 share a machine representation. Process services declare
-- Int and generated Rust transports declare Int64, including each extent.
ioType : {auto c : Ref Ctxt Defs} -> PrimType -> Ty -> ClosedTerm -> Core Bool
ioType word expected raw = do
  case !(normaliseHead raw) of
    PrimVal _ (PrT pt) => pure (if expected == ti64 then pt == word
                                else expected /= TUnit && primTypeToTy pt == expected)
    Ref _ (TyCon _) n => do
      let cls = classifyTyConName !(toFullNames n)
      pure ((expected == TBuffer && cls == Just STBuffer) || (expected == TUnit && cls == Just STUnit))
    _ => pure False

ioSignature : {auto c : Ref Ctxt Defs} -> PrimType -> List Ty -> Ty -> ClosedTerm -> Core Bool
ioSignature word tys ret raw = do
  Bind _ _ (Pi _ rig Explicit dom) cod <- normaliseHead raw | _ => pure False
  let Just rest = shrink cod (Drop Refl) | _ => pure False
  case tys of
    t :: ts => if rig == top && !(ioType word t dom)
                 then ioSignature word ts ret rest else pure False
    [] => do
      True <- pure (isLinear rig) | False => pure False
      PrimVal _ (PrT WorldType) <- normaliseHead dom | _ => pure False
      let (Ref _ (TyCon _) io, [inner]) = unwindApp !(normaliseHead rest) | _ => pure False
      if classifyTyConName !(toFullNames io) == Just STIORes then ioType word ret inner else pure False

-- A prefix view can be shorter than the allocation. Pass precisely the
-- witnessed extent after checking the empty range at that offset.
rustArgs : Maybe CtorInfo -> Loc -> List Ty -> List UOpId -> FnBuilder -> Either FrontErr (List UOpId, FnBuilder)
rustArgs (Just ci) loc (TBuffer :: TInt W64 Signed :: ts) (buf :: n :: us) b = do
  let (zero, b1) = emitConst (CBits W64 Signed 0) b
  (raw, checked, b2) <- bufCheckRange ci loc buf n zero b1
  (tail, b3) <- rustArgs (Just ci) loc ts us b2
  Right (raw :: checked :: tail, b3)
rustArgs _ loc (TBuffer :: _) _ _ =
  Left (ErrDiag (MkDiag RefForeign "missing Rust buffer extent" loc "supply a buffer followed by its Int64 length"))
rustArgs buf loc (_ :: ts) (u :: us) b = do
  (tail, b1) <- rustArgs buf loc ts us b
  Right (u :: tail, b1)
rustArgs _ _ [] [] b = Right ([], b)
rustArgs _ loc _ _ _ =
  Left (ErrDiag (MkDiag RefForeign "unexpected Rust operand count" loc "use the declared import arity"))

export
lowerRust : LowerCallbacks -> FC -> GlobalDef -> List (Term vars) -> LocalEnv vars ->
            Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerRust cb fc decl args lenv expTy b = do
  st <- get LSt
  let name = show decl.fullname
  Just leaf <- pure (resolvePrimitive st.rustImports name)
    | Nothing => failE (refuse RefForeign fc ("extern function " ++ name ++ " is forbidden")
                          "use a generated Rust import with --rust-package")
  True <- rustOrigin decl leaf
    | False => failE (refuse RefForeign fc ("Rust binding origin mismatch for " ++ name)
                        "import the generated module from the selected Rust package")
  let types = leaf.operands
      result = leaf.result
      n = length types
      (terms, extra) = splitAt n args
      mismatch = failE (refuse RefForeign fc ("Rust signature mismatch for " ++ name)
                           "use the generated primitive at its declared type and arity")
  let ExternDef arity = decl.definition | _ => mismatch
  True <- pure (arity == S n && length terms == n) | False => mismatch
  True <- ioSignature Int64Type types result decl.type | False => mismatch
  bindL (if elem TBuffer types then map Just <$> ensureBufCtor else ok Nothing) $ \buf =>
    let tys = case buf of
                Just ci => map (\t => if t == TBuffer then TSum ci.ctorSum else t) types
                Nothing => types
        typed = zip terms tys
        loc = crashLoc st fc
        emit = \us, builder => do
          (actual, next) <- rustArgs buf loc types us builder
          emitImport loc st.rustImports leaf actual next
    -- A PrimIO value captures its arguments now and invokes the leaf
    -- inside the action. A supplied World is evaluated last, even though
    -- the calling convention omits its representation.
    in case (extra, expTy) of
         ([], TClosure cid) => bindL (requireClosHandle fc cid) $ \h =>
           if h.argParams == [(TUnit, Owned)] && h.retTy == result
             then lowerWithIOList cb fc lenv typed False expTy emit b
             else mismatch
         ([world], _) => if expTy /= result then mismatch else
           bindL (lowerExprListH cb fc lenv typed b) $ \(us, b1) =>
           bindL (cb.cbLowerExpr fc lenv world TUnit b1) $ \(_, b2) =>
             pure (emit us b2)
         _ => mismatch

-- Only the two declared process services can cross this boundary. A
-- same-named Idris function remains an ordinary definition.
export
lowerForeign : LowerCallbacks -> FC -> Name -> List String -> ClosedTerm -> List (Term vars) ->
               LocalEnv vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerForeign cb fc name conventions decl args lenv expTy b = do
  let Just sym = service name | _ => forbidden
  let abi = builtinExtSym sym
  let tys = map fst abi.params
  if elem ("idris-llvm:" ++ abi.name) conventions && !(ioSignature IntType tys abi.ret decl)
    then lowerExternalHook cb fc (HookDirectRt sym) name args lenv expTy b
    else forbidden
  where
    service : Name -> Maybe BuiltinSym
    service n = do
      ([p,c], leaf) <- splitLeaf n | _ => Nothing
      True <- pure (c.text == "Concurrent" && p.text == "Process") | _ => Nothing
      case leaf.text of
        "prim__grant" => Just SymIoGrant
        "prim__jobs" => Just SymIoJobs
        _ => Nothing

    forbidden : Core (Either FrontErr (UOpId, FnBuilder))
    forbidden = failE (refuse RefForeign fc ("foreign function " ++ show name ++ " is forbidden")
                          "replace %foreign calls with pure Idris or supported runtime primitives")

public export
lowerFuncApp : LowerCallbacks -> FC -> FC -> Name -> List (Term vars) -> LocalEnv vars -> Ty ->
               FnBuilder -> LowerM (UOpId, FnBuilder)
lowerFuncApp cb callFc refFc fnName args lenv expTy b0 = do
  fullN <- toFullNames fnName
  st <- get LSt
  let userLoc = pickCallFc st callFc refFc
      fc      = if refFc == EmptyFC then callFc else refFc
  case classifyKnownFn fullN of
    Just (FnHook hook) => lowerExternalHook cb (if hookUsesRefFc hook then fc else userLoc) hook fullN args lenv expTy b0
    Just (FnDecEq dk)  => bindL (tryLowerNatDecEq cb userLoc dk fullN args lenv expTy b0) $ \case
                            Just r  => ok r
                            Nothing => dispatchRegular fullN userLoc
    _ => dispatchRegular fullN userLoc
  where
    dispatchRegular : Name -> FC -> Core (Either FrontErr (UOpId, FnBuilder))
    dispatchRegular fullN fc = do
      defs <- get Ctxt
      Just gdef <- lookupCtxtExact fullN defs.gamma
        | Nothing => failE (refuse RefUnsupported fc ("undefined symbol " ++ show fullN) "ensure symbol is defined and imported")
      case gdef.definition of
        Builtin pfn    => lowerPrimApp cb fc fullN pfn args lenv expTy b0
        ForeignDef _ cs => lowerForeign cb fc fullN cs gdef.type args lenv expTy b0
        ExternDef _    => lowerRust cb fc gdef args lenv expTy b0
        PMDef _ pmArgs _ =>
          let ar = length pmArgs in
          if length args < ar
            then lowerPartialApp cb fc Func fullN ar args lenv expTy b0
            else
              let (callArgs, extraArgs) = splitAt ar args
                  rwTargetTy : RewriteKind -> ClosedTerm -> ClosedTerm
                  rwTargetTy RwImpl    fallback = case callArgs of (_ :: xTm :: _ :: pTm :: _ :: _ :: _) => App fc (substStaticEnv lenv pTm) (substStaticEnv lenv xTm); _ => fallback
                  rwTargetTy RwReplace fallback = case callArgs of (_ :: _ :: yTm :: pTm :: _ :: _ :: _) => App fc (substStaticEnv lenv pTm) (substStaticEnv lenv yTm); _ => fallback
                  callMono : Maybe RewriteKind -> List StaticArg -> List (RtArg vars) -> ClosedTerm -> Core (Either FrontErr (UOpId, FnBuilder))
                  callMono mUntrustedRw sArgs rtTerms retT =
                    bindL (cb.cbEnsureFn fc fullN sArgs lenv callArgs) $ \fnInfo =>
                    bindL (lowerRtArgList cb fc lenv rtTerms b0) $ \(aUids, raw) => do
                      b1 <- case mUntrustedRw of
                              Just _ => do
                                st <- get LSt
                                pure (if fnInfo.retTy /= TBig && isUserFC st.userMods fc
                                        then rememberResult (Transport (fcToLoc fc)) raw else raw)
                              Nothing => noteTransport gdef callArgs lenv raw
                      Right (resUid, b2) <- pure (emitCall (fcToLoc fc) fnInfo aUids b1) | Left err => failE err
                      let checked = case mUntrustedRw of
                                      Just rwK => emitUntrustedFinCheck fc resUid (rwTargetTy rwK retT) fnInfo.retTy b2
                                      Nothing  => ok (resUid, b2)
                      bindL checked $ \(chkUid, b3) =>
                           if isNil extraArgs then coerceUnionVal fc chkUid fnInfo.retTy expTy b3
                           else bindL (applyClosureArgs cb fc lenv chkUid fnInfo.retTy (Just retT) extraArgs b3) $ \(appUid, appTy, b4) =>
                                  coerceUnionVal fc appUid appTy expTy b4
              in do
                mUntrustedRw <- checkUntrustedPremise fullN gdef callArgs lenv
                bindL (partitionCallArgs {target=if isNil extraArgs then Just gdef else Nothing} fc ar gdef.type callArgs lenv) $ \(sArgs, rtTerms, retT) =>
                  if isNil rtTerms && not (isNil extraArgs)
                    then case !(tryUnfoldStaticApp fc fullN callArgs lenv) of
                           Just unfolded => cb.cbLowerExpr fc lenv (foldl (\acc, a => App fc acc a) (weakenClosed lenv unfolded) extraArgs) expTy b0
                           Nothing       => callMono mUntrustedRw sArgs rtTerms retT
                    else callMono mUntrustedRw sArgs rtTerms retT
        _ => failE (refuse RefUnsupported fc ("cannot invoke definition " ++ show fullN)
                      "ensure callee is a defined function or constructor")
