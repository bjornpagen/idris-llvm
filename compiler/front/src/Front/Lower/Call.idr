-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Call, constructor, primitive, union-coercion, and closure-application lowering.
module Front.Lower.Call

import Algebra
import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.Name.Scoped
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Term.Subst
import Data.List
import Data.Maybe
import Data.SortedMap
import Data.String
import Front.Builder
import Front.Diag
import Front.Lower.Audit
import Front.Lower.Env
import Front.Lower.FnSig
import Front.Lower.Hooks
import Front.Lower.Hooks.Strings
import Front.Lower.State
import Front.Lower.SumType
import Front.Lower.Types
import Front.Prims.Arith
import Front.Prims.Hooks
import Front.Prims.Types
import Libraries.Data.IntMap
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
public export
coerceUnionVal : FC -> UOpId -> Ty -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
coerceUnionVal _ uid actTy expTy b0 =
  if actTy == expTy then ok (uid, b0)
  else if expTy == TUnit then ok (emitConst CUnit b0)
  else case expTy of
    TSum expSid =>
      bindL (lookupSumInfo expSid) $ \case
        Just es =>
          if es.isUnion
            then case unionMember actTy es of
                   Just ci => ok (emitCon expSid ci.ctorId (if actTy == TUnit then [] else [uid]) b0)
                   Nothing => tryProject
            else tryProject
        Nothing => tryProject
    _ => tryProject
  where
    tryProject : Core (Either FrontErr (UOpId, FnBuilder))
    tryProject = case actTy of
      TSum actSid =>
        bindL (lookupSumInfo actSid) $ \case
          Just as =>
            if as.isUnion
              then case unionMember expTy as of
                     Just ci => ok (emitField actSid ci.ctorId 0 expTy uid b0)
                     Nothing => ok (uid, b0)
              else ok (uid, b0)
          Nothing => ok (uid, b0)
      _ => ok (uid, b0)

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
         hasRt <- hasRuntimeArg lenv val
         if stat && not hasRt
           then (\sVal => Right (VStatic sVal, b0)) <$> normaliseTypeTerm (substStaticEnv lenv val)
           else if stat
             then let (cTm, caps) = abstractRuntimeLocals fc lenv val in ok (VStaticCap cTm caps, b0)
             else bindL (lowerTypeTerm fc closedTy) $ \vTy =>
                  bindL (cb.cbLowerExpr fc lenv val vTy b0) $ \(vUid, b1) =>
                  bindL (closMaskFor vTy closedTy) $ \vMask => ok (VRuntime vUid vTy vMask, b1)

closArity : Ty -> LowerM Nat
closArity (TClosure cid) =
  bindL (lookupClosSig cid) $ \case
    Just ([_], resTy) => map S <$> closArity resTy
    _                 => ok 0
closArity _ = ok 0

isErasedTerm : LocalEnv vars -> Term vars -> Bool
isErasedTerm _ (Erased _ _)          = True
isErasedTerm _ (TType _ _)           = True
isErasedTerm lenv (Local _ _ idx p)  = case lookupLocal idx lenv p of VErased => True; VStatic _ => True; _ => False
isErasedTerm _ _                     = False

applyOneClos : LowerCallbacks -> FC -> LocalEnv vars -> UOpId -> Nat -> Term vars ->
               FnBuilder -> LowerM (UOpId, Ty, FnBuilder)
applyOneClos cb fc lenv curUid cid a b0 =
  bindL (lookupClosSig cid) $ \case
    Just ([argTy], resTy) =>
      bindL (cb.cbLowerExpr fc lenv a argTy b0) $ \(aUid, b1) =>
        let (nextUid, b2) = emitApplyStmt curUid [aUid] resTy b1
        in ok (nextUid, resTy, b2)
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
                   List (Term vars) -> FnBuilder -> LowerM (UOpId, FnBuilder)
applyClosureArgs _ _ _ curUid _ _ [] b = ok (curUid, b)
applyClosureArgs cb fc lenv curUid (TSum sid) _ args@(_ :: _) b0 = do
  st <- get LSt
  case lookup (cast sid) st.polyTys of
    Nothing     => ok (curUid, b0)
    Just polyTy =>
      bindL (partitionPolyArgs fc polyTy args lenv) $ \(argSpecs, rtExprs, remRetTy, extraArgs) =>
      bindL (lowerTypeTerm fc remRetTy) $ \retTy => do
        st1 <- get LSt
        let key = show sid ++ "[" ++ joinBy "," (map (either termKey show) argSpecs) ++ "]->" ++ show retTy
        site <- case SortedMap.lookup key st1.polySites of
          Just s  => pure s
          Nothing => do
            let fnIdx = st1.nextFn
                nm    = "__idris_poly_apply_" ++ show sid ++ "__f" ++ show fnIdx
                s     = MkPolyApplySite fnIdx nm sid fc argSpecs retTy 0
            put LSt ({ nextFn := S fnIdx, polySites $= insert key s } st1)
            pure s
        bindL (lowerExprListH cb fc lenv rtExprs b0) $ \(rtUids, b1) =>
          let (resUid, b2) = emitCall site.paFnIdx site.paName retTy (curUid :: rtUids) b1 in
          if isNil extraArgs then ok (resUid, b2)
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
    step : Maybe ClosedTerm -> Core (Either FrontErr (UOpId, FnBuilder))
    step nextRet = case curTy of
      TClosure cid => bindL (applyOneClos cb fc lenv curUid cid a b0) $ \(nu, rt, b1) =>
                        applyClosureArgs cb fc lenv nu rt nextRet as b1
      _            => applyClosureArgs cb fc lenv curUid curTy nextRet as b0
applyClosureArgs cb fc lenv curUid (TClosure cid) Nothing (a :: as) b0 =
  bindL (closArity (TClosure cid)) $ \cAr =>
  bindL (lookupClosSig cid) $ \case
    Just ([argTy], resTy) =>
      if isErasedTerm lenv a && (argTy /= TUnit || length (a :: as) > cAr)
        then applyClosureArgs cb fc lenv curUid (TClosure cid) Nothing as b0
        else bindL (cb.cbLowerExpr fc lenv a argTy b0) $ \(aUid, b1) =>
               let (nextUid, b2) = emitApplyStmt curUid [aUid] resTy b1
               in applyClosureArgs cb fc lenv nextUid resTy Nothing as b2
    _ => failE (refuse RefUnsupported fc "closure signature arity mismatch in application"
                  "ensure higher-order applications are monomorphic")
applyClosureArgs _ _ _ curUid _ Nothing (_ :: _) b0 = ok (curUid, b0)

public export
applyClosureMasked : LowerCallbacks -> FC -> LocalEnv vars -> UOpId -> Ty -> List Bool ->
                     List (Term vars) -> FnBuilder -> LowerM (UOpId, FnBuilder)
applyClosureMasked _ _ _ curUid _ _ [] b = ok (curUid, b)
applyClosureMasked cb fc lenv curUid curTy [] args b = applyClosureArgs cb fc lenv curUid curTy Nothing args b
applyClosureMasked cb fc lenv curUid curTy (True :: ms) (_ :: as) b =
  applyClosureMasked cb fc lenv curUid curTy ms as b
applyClosureMasked cb fc lenv curUid (TClosure cid) (False :: ms) (a :: as) b0 =
  bindL (applyOneClos cb fc lenv curUid cid a b0) $ \(nu, rt, b1) =>
    applyClosureMasked cb fc lenv nu rt ms as b1
applyClosureMasked _ _ _ curUid _ (False :: _) (_ :: _) b0 = ok (curUid, b0)

public export
lowerDataCon : LowerCallbacks -> FC -> Name -> Int -> Nat -> List (Term vars) -> LocalEnv vars ->
               Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerDataCon cb fc dconName tag arity args lenv expTy b0 = do
  fullN <- toFullNames dconName
  let emitConstCoerce : ConstVal -> Ty -> Core (Either FrontErr (UOpId, FnBuilder))
      emitConstCoerce cv ty = let (u, b1) = emitConst cv b0 in coerceUnionVal fc u ty expTy b1
      succOf : Term vars -> Core (Either FrontErr (UOpId, FnBuilder))
      succOf nTm = bindL (cb.cbLowerExpr fc lenv nTm TBig b0) $ \(nU, b1) =>
        let (one, b2) = emitConst (CBig 1) b1; (res, b3) = emitCoreExt symBigAdd [nU, one] b2
        in coerceUnionVal fc res TBig expTy b3
  case classifyDataCon fullN of
    Just DCMkUnit  => emitConstCoerce CUnit TUnit
    Just DCFalse   => emitConstCoerce (CBool False) TBool
    Just DCTrue    => emitConstCoerce (CBool True) TBool
    Just DCZ       => emitConstCoerce (CBig 0) TBig
    Just DCFZ      => emitConstCoerce (CBig 0) TBig
    Just DCS       => case args of [nTm] => succOf nTm; _ => etaLower
    Just DCFS      => case args of [_, nTm] => succOf nTm; _ => etaLower
    Just DCMkIORes => case args of [_, valTm, _] => cb.cbLowerExpr fc lenv valTm expTy b0; _ => etaLower
    Just DCMkIO    => case args of [_, fnTm] => cb.cbLowerExpr fc lenv fnTm expTy b0; _ => etaLower
    _ => if length args < arity then etaLower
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
                               ok (emitCon sid uci.ctorId [innerU] b1)
                           _ => failE (refuse RefUnsupported fc ("constructor " ++ show fullN ++ " returns " ++ show innerTy ++ " outside union sum#" ++ show sid)
                                        "ensure the constructor has a concrete result type")
                   else case find (\ci => ci.ctorName == fullN && not ci.isImpossible) sinfo.ctors of
                     Just ci => do
                       Just fields <- pure (ctorFields ci args)
                         | Nothing => failE (refuse RefUnsupported fc ("constructor argument mismatch for " ++ show fullN)
                                        "check the constructor arguments and erased parameters")
                       bindL (lowerExprListH cb fc lenv fields b0) $ \(fUids, b1) =>
                         ok (emitCon sid ci.ctorId fUids b1)
                     Nothing => failE (refuse RefUnsupported fc ("constructor " ++ show fullN ++ " unavailable in sum#" ++ show sid)
                                         "check constructor declaration and type arguments")
           TUnit => ok (emitConst CUnit b0)
           _     => failE (refuse RefUnsupported fc ("constructor " ++ show fullN ++ " has non-sum expected type " ++ show expTy)
                             "ensure constructor applications have concrete algebraic data types")
  where
    etaLower : Core (Either FrontErr (UOpId, FnBuilder))
    etaLower = do
      defs <- get Ctxt
      fullC <- toFullNames dconName
      rigs <- case !(lookupCtxtExact fullC defs.gamma) of
                Just cdef => peelRemainingRigs (length args) (minus arity (length args)) cdef.type
                Nothing   => pure (replicate (minus arity (length args)) top)
      let applied = foldl (\acc, a => App fc acc a) (Ref fc (DataCon tag arity) dconName) args
      cb.cbLowerExpr fc lenv (etaExpandRigs fc rigs applied) expTy b0

lowerPrimApp : LowerCallbacks -> FC -> Name -> {arity : Nat} -> PrimFn arity -> List (Term vars) ->
               LocalEnv vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerPrimApp cb fc fullN {arity} pfn args lenv expTy b0 = case pfn of
  BelieveMe => do
    st <- get LSt
    if isUserSite st.userMods st.inUserCode fc
      then failE (refuse RefEscapeHatch fc "prim__believe_me is forbidden in the strict subset" "remove believe_me from the program")
      else if expTy == TUnit then ok (emitConst CUnit b0)
      else case reverse args of (v :: _) => cb.cbLowerExpr fc lenv v expTy b0; [] => ok (emitConst CUnit b0)
  Crash => failE (refuse RefUnsupported fc "prim__crash in non-tail position" "place prim__crash in tail position")
  _ => if length args < arity
         then etaHook cb fc fullN arity args lenv expTy b0
         else bindL (lowerExprListH cb fc lenv (zip args (primArgTys pfn)) b0) $ \(aUids, b1) =>
                pure (lowerPrimValue fc pfn aUids b1)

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
        ForeignDef _ _ => failE (refuse RefForeign fc ("foreign function " ++ show fullN ++ " is forbidden")
                                   "replace %foreign calls with pure Idris or supported runtime primitives")
        ExternDef _    => failE (refuse RefForeign fc ("extern function " ++ show fullN ++ " is forbidden")
                                   "replace %extern declarations with pure Idris")
        PMDef _ pmArgs _ =>
          let ar = length pmArgs in
          if length args < ar
            then do
              rigs <- peelRemainingRigs (length args) (minus ar (length args)) gdef.type
              let applied = foldl (\acc, a => App fc acc a) (Ref fc Func fullN) args
              cb.cbLowerExpr fc lenv (etaExpandRigs fc rigs applied) expTy b0
            else
              let (callArgs, extraArgs) = splitAt ar args
                  rwTargetTy : RewriteKind -> ClosedTerm -> ClosedTerm
                  rwTargetTy RwImpl    fallback = case callArgs of (_ :: xTm :: _ :: pTm :: _ :: _ :: _) => App fc (substStaticEnv lenv pTm) (substStaticEnv lenv xTm); _ => fallback
                  rwTargetTy RwReplace fallback = case callArgs of (_ :: _ :: yTm :: pTm :: _ :: _ :: _) => App fc (substStaticEnv lenv pTm) (substStaticEnv lenv yTm); _ => fallback
                  callMono : Maybe RewriteKind -> List StaticArg -> List (RtArg vars) -> ClosedTerm -> Core (Either FrontErr (UOpId, FnBuilder))
                  callMono mUntrustedRw sArgs rtTerms retT =
                    bindL (cb.cbEnsureFn fc fullN sArgs) $ \fnInfo =>
                    bindL (lowerRtArgList cb fc lenv rtTerms b0) $ \(aUids, b1) =>
                      let (resUid, b2) = emitCall fnInfo.fnIdx fnInfo.mangledName fnInfo.retTy aUids b1
                          checked = case mUntrustedRw of
                                      Just rwK => emitUntrustedFinCheck fc resUid (rwTargetTy rwK retT) fnInfo.retTy b2
                                      Nothing  => ok (resUid, b2)
                      in bindL checked $ \(chkUid, b3) =>
                           if isNil extraArgs then coerceUnionVal fc chkUid fnInfo.retTy expTy b3
                           else applyClosureArgs cb fc lenv chkUid fnInfo.retTy (Just retT) extraArgs b3
              in do
                mUntrustedRw <- checkUntrustedPremise fullN fc gdef callArgs lenv
                bindL (partitionCallArgs fc ar gdef.type callArgs lenv) $ \(sArgs, rtTerms, retT) =>
                  if isNil rtTerms && not (isNil extraArgs)
                    then case !(tryUnfoldStaticApp fc fullN callArgs lenv) of
                           Just unfolded => cb.cbLowerExpr fc lenv (foldl (\acc, a => App fc acc a) (weakenClosed lenv unfolded) extraArgs) expTy b0
                           Nothing       => callMono mUntrustedRw sArgs rtTerms retT
                    else callMono mUntrustedRw sArgs rtTerms retT
        _ => failE (refuse RefUnsupported fc ("cannot invoke definition " ++ show fullN)
                      "ensure callee is a defined function or constructor")
