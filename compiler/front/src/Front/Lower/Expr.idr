-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Value-position TT expression lowering (lambdas, thunks, lets, applications).
module Front.Lower.Expr

import Algebra
import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.Name.Scoped
import Core.TT
import Core.TT.Binder
import Core.TT.Term
import Data.DPair
import Data.List
import Data.List.HasLength
import Data.Maybe
import Decidable.Equality
import Front.Builder
import Front.Diag
import Front.Lower.Call
import Front.Lower.Env
import Front.Lower.FnSig
import Front.Lower.Hooks
import Front.Lower.State
import Front.Lower.SumType
import Front.Lower.Types
import Libraries.Data.IntMap
import Libraries.Data.List.SizeOf
import UOp.Arena
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

export
openCaptures : FnBuilder -> Maybe (LocalEnv vars) -> Core (Either FrontErr (LocalEnv vars))
openCaptures b = maybe (failE (ErrInternal (builderFnName b) Misfit)) ok

peelAppRetTys : FC -> Ty -> List (Term vars) -> LowerM (Maybe Ty)
peelAppRetTys _ ty [] = ok (Just ty)
peelAppRetTys fc (TClosure cid) (_ :: as) =
  bindL (requireClosHandle fc cid) $ \h => peelAppRetTys fc h.retTy as
peelAppRetTys _ ty _ = ok (Just ty)

||| Recover the exact lowered `Ty` of an expression in head/force position when
||| statically determinable, avoiding approximate caller `expTy` propagation.
inferAppHeadTy : FC -> LocalEnv vars -> Term vars -> LowerM (Maybe Ty)
inferAppHeadTy fc lenv (Local _ _ idx p) = case lookupLocal idx lenv p of
  VStatic sTm => inferAppHeadTy fc LNil sTm
  VStaticCap capTm capVals =>
    peelCapLams lenv (weakenClosed lenv capTm) capVals [] $ \extEnv, bodyTm, _ =>
      inferAppHeadTy fc extEnv bodyTm
  VRuntime _ ty => ok (Just ty)
  VRefined _ ty _ => ok (Just ty)
  VErased         => ok Nothing
inferAppHeadTy fc lenv (As _ _ _ p) = inferAppHeadTy fc lenv p
inferAppHeadTy fc lenv (TDelay _ _ tyTm _) =
  bindL (lowerTypeTerm fc (substStaticEnv lenv tyTm)) $ \inner => ok (Just (TMemo inner))
inferAppHeadTy fc lenv (TForce _ _ inner) =
  bindL (inferAppHeadTy fc lenv inner) $ \case
    Just (TMemo t) => ok (Just t)
    _              => ok Nothing
inferAppHeadTy fc lenv tm@(App {}) = inferUnwound fc lenv (unwindApp tm)
  where
    inferUnwound : FC -> LocalEnv vars -> (Term vars, List (Term vars)) -> Core (Either FrontErr (Maybe Ty))
    inferUnwound ufc uenv (Ref _ Func fn, hArgs) = do
      defs <- get Ctxt
      fullN <- toFullNames fn
      Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => ok Nothing
      case gdef.definition of
        PMDef _ pmArgs _ =>
          let ar = length pmArgs in
          if length hArgs >= ar
            then let (callArgs, extraArgs) = splitAt ar hArgs in
                 bindL (partitionCallArgs ufc ar gdef callArgs uenv) $ \(params, _) =>
                 bindL (lowerTypeTerm ufc params.result) $ \retTy =>
                   peelAppRetTys ufc retTy extraArgs
            else ok Nothing
        _ => ok Nothing
    inferUnwound ufc uenv (Local _ _ idx p, hArgs) =
      bindL (inferAppHeadTy ufc uenv (Local ufc Nothing idx p)) $ \case
        Just hTy => peelAppRetTys ufc hTy hArgs
        Nothing  => ok Nothing
    inferUnwound _ _ _ = ok Nothing
inferAppHeadTy fc lenv (Ref _ Func fn) = do
  defs <- get Ctxt
  fullN <- toFullNames fn
  Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => ok Nothing
  case gdef.definition of
    PMDef _ [] _ => map Just <$> lowerTypeTerm fc gdef.type
    _            => ok Nothing
inferAppHeadTy _ _ _ = ok Nothing

mutual
  packPolyFn : {0 world : CheckedWorld} -> {x : Name} -> FC -> (sid : Nat) ->
               (lenv : LocalEnv vars) -> (bfc, lfc : FC) -> (rig : RigCount) ->
               (info : PiInfo (Term vars)) -> (domTy : Term vars) -> (sc : Term (x :: vars)) ->
               (b0 : FnBuilder) -> LowerM {world} (UOpId, FnBuilder)
  packPolyFn fc sid lenv bfc lfc rig info domTy sc b0 = do
    let lamTm = Bind bfc x (Lam lfc rig info domTy) sc
    prepLam <- prepareStatic lenv lamTm
    let (capTm0, capVals) = abstractRuntimeLocals fc lenv prepLam
    capTm <- toFullNames capTm0
    let capTys = map snd capVals
        capKey = termKey capTm
    st <- get LSt
    let (cnt, mems) = polyMemberList sid st.polyMems
    case find (\m => m.pmCtor.fieldTys == capTys && m.pmCapKey == capKey) mems of
      Just m  => pure (emitCon (fcToLoc fc) m.pmCtor (map fst capVals) b0)
      Nothing => do
        Just si <- pure (lookupSumInfoReg sid st.sumReg)
          | Nothing => failE (refuse RefType fc ("missing closure layout for sum#" ++ show sid)
                                 "register the polymorphic function family before capturing it")
        cn <- intern ("PolyMem_" ++ show sid ++ "_" ++ show cnt)
        let Just (newCtor, _, reg') = addPolyMemberCtor st.sumReg sid (UN (Basic cn)) capTys
              | Nothing => failE (refuse RefType fc ("sum#" ++ show sid ++ " is not a registered polymorphic function family")
                                    "register the polymorphic function family before capturing it")
            newMem = MkPolyMember newCtor capTm capKey fc
        bindL (pure (emitCon (fcToLoc fc) newCtor (map fst capVals) b0)) $ \out => do
          put LSt (recordPolyMember sid newMem reg' st)
          ok out

  lowerLambda : {0 world : CheckedWorld} -> {x : Name} -> LowerCallbacks world -> FC -> (lenv : LocalEnv vars) ->
                (bfc, lfc : FC) -> (rig : RigCount) -> (info : PiInfo (Term vars)) -> (domTy : Term vars) ->
                (sc : Term (x :: vars)) -> (expTy : Ty) -> (b0 : FnBuilder) ->
                LowerM {world} (UOpId, FnBuilder)
  lowerLambda cb fc lenv bfc lfc rig info domTy sc (TClosure cid) b0 =
    bindL (requireClosHandle fc cid) $ \h => do
      source <- prepareLambdaBody lenv sc
      let (captured, install) = prepareCaptures (freeIndicesSet 1 source) lenv
      bindL (pure (enterLambda (fcToLoc fc) h captured b0)) $ \(pIds, b1) =>
        let body : LocalVal -> List UOpId -> Core (Either FrontErr (UOpId, FnBuilder))
            body arg ids =
              bindL (openCaptures b1 (install ids)) $ \inner =>
              bindL (cb.lowerTailU fc (LCons {x} arg inner) source (TargetReturn h.retTy) b1) $ \(Element term _) =>
                pure (finishBody (fcToLoc fc) term)
        in case (isErased rig, h.closBinder, pIds) of
          (True, ErasedBinder, ids) => body VErased ids
          (False, RuntimeBinder ty _, u :: ids) => body (VRuntime u ty) ids
          _ => failE (refuse RefType fc "lambda multiplicity disagrees with closure signature"
                        "preserve the erased and runtime binders of the declared function type")
  lowerLambda cb fc lenv bfc lfc rig info domTy sc (TSum sid) b0 = do
    st <- get LSt
    bindL (lookupSumInfo sid) $ \case
      Just si => case si.origin of
        Functions _ => packPolyFn fc sid lenv bfc lfc rig info domTy sc b0
        Union _ => case mapMaybe (functionMember st) si.ctors of
          [(uci, fnTy)] =>
            bindL (lowerLambda cb fc lenv bfc lfc rig info domTy sc fnTy b0) $ \(lamU, b1) =>
              pure (emitCon (fcToLoc fc) uci [lamU] b1)
          _ => badExpTy
        _ => badExpTy
      _ => badExpTy
    where
      badExpTy : Core (Either FrontErr (UOpId, FnBuilder))
      badExpTy = failE (refuse RefType fc
        ("lambda expression requires a closure expected type, got " ++ show (TSum sid))
        "provide a concrete monomorphic function type for this lambda")

      functionMember : {0 w : CheckedWorld} -> LowerState w -> CtorInfo -> Maybe (CtorInfo, Ty)
      functionMember st ci = case ci.fieldTys of
        [ty@(TClosure _)] => Just (ci, ty)
        [ty@(TSum s)] => case (.origin) <$> lookupSumInfoReg s st.sumReg of
          Just (Union _)     => Just (ci, ty)
          Just (Functions _) => Just (ci, ty)
          _                  => Nothing
        _ => Nothing
  lowerLambda _ _ _ _ _ _ _ _ _ TUnit b0 = ok (emitConst CUnit b0)
  lowerLambda _ fc _ _ _ _ _ _ _ expTy _ =
    failE (refuse RefType fc
      ("lambda expression requires a closure expected type, got " ++ show expTy)
      "provide a concrete monomorphic function type for this lambda")

  export
  lowerMemoDelay : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> (lenv : LocalEnv vars) ->
                   (tyTm, argTm : Term vars) -> (expTy : Ty) -> (b0 : FnBuilder) ->
                   LowerM {world} (UOpId, FnBuilder)
  lowerMemoDelay cb fc lenv tyTm argTm expTy b0 =
    let resTyAct = case expTy of TMemo inner => ok inner; _ => lowerTypeTerm fc (substStaticEnv lenv tyTm) in
    bindL resTyAct $ \resTy => do
      source <- prepareStatic lenv argTm
      let (captured, install) = prepareCaptures (freeIndicesSet 0 source) lenv
      bindL (pure (enterMemo (fcToLoc fc) resTy captured b0)) $ \(capParamUids, b1) =>
        bindL (openCaptures b1 (install capParamUids)) $ \innerEnv =>
        bindL (cb.lowerTailU fc innerEnv source (TargetReturn resTy) b1) $ \(Element term _) =>
        bindL (pure (finishBody (fcToLoc fc) term)) $ \(mUid, b4) =>
          coerceUnionVal fc mUid (TMemo resTy) expTy b4

  lowerApp : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> (lenv : LocalEnv vars) ->
             (h : Term vars) -> (args : List (Term vars)) -> (expTy : Ty) ->
             (b0 : FnBuilder) -> LowerM {world} (UOpId, FnBuilder)
  lowerApp cb fc lenv (App _ f a) args expTy b0 =
    lowerApp cb fc lenv f (a :: args) expTy b0
  lowerApp cb fc lenv (Bind _ x (Lam _ rig _ domTy) sc) (a :: as) expTy b0 =
    bindL (bindLocalArg cb fc lenv rig a domTy b0) $ \(lv, b1) =>
      lowerApp cb fc (LCons {x} lv lenv) sc (map weaken as) expTy b1
  lowerApp cb fc lenv (Bind bfc x (Let lfc rig val ty) sc) args expTy b0 =
    case (expTy, unwrapDelayedLet sc) of
      (TMemo inner, Just body) => lowerMemoDelay cb fc lenv (Erased fc Placeholder) (Bind bfc x (Let lfc rig val ty) body) (TMemo inner) b0
      _ => bindL (bindLetArg cb fc lenv rig val ty sc b0) $ \(lv, b1) =>
             lowerApp cb fc (LCons {x} lv lenv) sc (map weaken args) expTy b1
  lowerApp cb fc lenv (Bind bfc x (PLet lfc rig val ty) sc) args expTy b0 =
    case (expTy, unwrapDelayedLet sc) of
      (TMemo inner, Just body) => lowerMemoDelay cb fc lenv (Erased fc Placeholder) (Bind bfc x (Let lfc rig val ty) body) (TMemo inner) b0
      _ => bindL (bindLetArg cb fc lenv rig val ty sc b0) $ \(lv, b1) =>
             lowerApp cb fc (LCons {x} lv lenv) sc (map weaken args) expTy b1
  lowerApp cb fc lenv (Local _ _ idx p) args expTy b0 =
    case lookupLocal idx lenv p of
      VRuntime uid ty =>
        bindL (applyClosureArgs cb fc lenv uid ty args b0) $ \(u, t, b1) =>
          coerceUnionVal fc u t expTy b1
      VRefined uid ty _ =>
        bindL (applyClosureArgs cb fc lenv uid ty args b0) $ \(u, t, b1) =>
          coerceUnionVal fc u t expTy b1
      VStatic staticTm =>
        let (sh, shArgs) = unwindApp staticTm
        in lowerApp cb fc lenv (weakenClosed lenv sh) (map (weakenClosed lenv) shArgs ++ args) expTy b0
      VStaticCap capTm capVals =>
        peelCapLams lenv (weakenClosed lenv capTm) capVals args $ \extEnv, bodyTm, wArgs =>
          lowerApp cb fc extEnv bodyTm wArgs expTy b0
      VErased => case expTy of
        TUnit => ok (emitConst CUnit b0)
        _ => failE (refuse RefUnsupported fc "runtime use of erased local variable"
                      "do not inspect quantity-0 arguments at runtime")
  lowerApp cb fc lenv (Ref rfc (DataCon tag ar) dn) args expTy b0 =
    lowerDataCon cb (if rfc == EmptyFC then fc else rfc) dn tag ar args lenv expTy b0
  lowerApp cb fc lenv (Ref rfc (TyCon ar) tn) args expTy b0 = do
    let loc = if rfc == EmptyFC then fc else rfc
    name <- toFullNames tn
    if length args < ar
     then lowerPartialApp cb loc (TyCon ar) name ar args lenv expTy b0
     else do
      defs <- get Ctxt
      Just _ <- lookupCtxtExact name defs.gamma
        | Nothing => failE (refuse RefType loc ("unknown type constructor " ++ show name)
                              "import the declaration of the type")
      True <- pure (length args == ar)
        | False => failE (refuse RefType loc ("too many arguments to " ++ show name) "check the type constructor arity")
      let (u, b1) = emitConst CUnit b0
      coerceUnionVal loc u TUnit expTy b1
  lowerApp cb fc lenv (Ref rfc Func fn) args expTy b0 =
    lowerFuncApp cb fc rfc fn args lenv expTy b0
  lowerApp cb fc lenv (As _ _ _ pat) args expTy b0 =
    lowerApp cb fc lenv pat args expTy b0
  lowerApp cb fc lenv (TForce tfc r inner) args expTy b0 =
    lowerAppForce cb fc lenv tfc r inner args expTy b0
  lowerApp cb fc lenv head [] expTy b0 =
    lowerExprU cb fc lenv head expTy b0
  lowerApp cb fc lenv head (a :: as) expTy b0 =
    bindL (inferAppHeadTy fc lenv head) $ \mHeadTy =>
    bindL (lowerExprU cb fc lenv head (fromMaybe expTy mHeadTy) b0) $ \(fnUid, b1) =>
    bindL (pure (operandTy (fcToLoc fc) b1 fnUid)) $ \fnTy =>
    bindL (applyClosureArgs cb fc lenv fnUid fnTy (a :: as) b1) $ \(u, t, b2) =>
      coerceUnionVal fc u t expTy b2

  lowerAppForce : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> (lenv : LocalEnv vars) ->
                  (tfc : FC) -> (r : LazyReason) -> (inner : Term vars) -> (args : List (Term vars)) ->
                  (expTy : Ty) -> (b0 : FnBuilder) -> LowerM {world} (UOpId, FnBuilder)
  lowerAppForce cb fc lenv tfc r (As _ _ _ p) args expTy b0 =
    lowerAppForce cb fc lenv tfc r p args expTy b0
  lowerAppForce cb fc lenv _ _ (TDelay _ _ _ body) args expTy b0 =
    lowerApp cb fc lenv body args expTy b0
  lowerAppForce cb fc lenv tfc r (Bind bfc x (Let lfc rig val ty) sc) args expTy b0 =
    lowerApp cb fc lenv (Bind bfc x (Let lfc rig val ty) (TForce tfc r sc)) args expTy b0
  lowerAppForce cb fc lenv tfc r (Bind bfc x (PLet lfc rig val ty) sc) args expTy b0 =
    lowerApp cb fc lenv (Bind bfc x (PLet lfc rig val ty) (TForce tfc r sc)) args expTy b0
  lowerAppForce cb fc lenv tfc r (Local lfc lr idx p) args expTy b0 =
    let useFc = if tfc == EmptyFC then fc else tfc in
    case lookupLocal idx lenv p of
      VStatic sTm => lowerApp cb fc lenv (TForce tfc r (weakenClosed lenv sTm)) args expTy b0
      VStaticCap capTm capVals =>
        peelCapLams lenv (weakenClosed lenv capTm) capVals args $ \extEnv, bodyTm, wArgs =>
          lowerApp cb fc extEnv (TForce tfc r bodyTm) wArgs expTy b0
      VRuntime uid (TMemo _) => forceAndApplyLocal useFc uid
      VRefined uid (TMemo _) _ => forceAndApplyLocal useFc uid
      _ => inferForce useFc (Local lfc lr idx p)
    where
      forceAndApplyLocal : FC -> UOpId -> Core (Either FrontErr (UOpId, FnBuilder))
      forceAndApplyLocal ffc tUid = do
        st <- get LSt
        bindL (pure (emitMemoForce (crashLoc st ffc) tUid b0)) $ \(fUid, innerTy, b1) =>
          bindL (applyClosureArgs cb fc lenv fUid innerTy args b1) $ \(u, t, b2) =>
            coerceUnionVal fc u t expTy b2
      inferForce : FC -> Term vars -> Core (Either FrontErr (UOpId, FnBuilder))
      inferForce ffc tm =
        bindL (inferAppHeadTy ffc lenv tm) $ \mMemoTy =>
        bindL (lowerExprU cb ffc lenv tm (fromMaybe (TMemo expTy) mMemoTy) b0) $ \(tUid, b1) =>
          forceAndApplyLocal ffc tUid
  lowerAppForce cb fc lenv tfc _ inner args expTy b0 =
    let ffc = if tfc == EmptyFC then fc else tfc in
    bindL (inferAppHeadTy ffc lenv inner) $ \mMemoTy =>
    bindL (lowerExprU cb ffc lenv inner (fromMaybe (TMemo expTy) mMemoTy) b0) $ \(tUid, b1) => do
      st <- get LSt
      bindL (pure (emitMemoForce (crashLoc st ffc) tUid b1)) $ \(fUid, innerTy, b2) =>
        bindL (applyClosureArgs cb fc lenv fUid innerTy args b2) $ \(u, t, b3) =>
          coerceUnionVal fc u t expTy b3

  ||| Lower a value-position TT expression with an erased `ExprEnd` derivation.
  export
  lowerExprProof : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> (lenv : LocalEnv vars) ->
                   (tm : Term vars) -> (expTy : Ty) -> (b0 : FnBuilder) ->
                   LowerM {world} (Subset (UOpId, FnBuilder) (\p => ExprEnd world lenv tm expTy b0 p))
  lowerExprProof cb fc lenv (Local lfc r idx p) expTy b0 =
    case lookupLocalProof idx lenv p of
      Element (VStatic sTm) looked =>
        bindL (lowerExprProof cb fc LNil sTm expTy b0) $ \(Element out inner) =>
          ok (Element out (ExprLocalStatic looked inner))
      Element (VStaticCap capTm capVals) looked =>
        case peelCapLamsProof lenv (weakenClosed lenv capTm) capVals [] of
          Nothing => failE (ErrInternal (builderFnName b0) Misfit)
          Just (MkPeeled _ extEnv bodyTm [] ** peeled) =>
            bindL (lowerExprProof cb fc extEnv bodyTm expTy b0) $ \(Element out inner) =>
              ok (Element out (ExprLocalStaticCap looked peeled inner))
          Just (_ ** _) => failE (ErrInternal (builderFnName b0) Misfit)
      Element VErased looked => case decEqTy expTy TUnit of
        Yes Refl =>
          case emitConstProof CUnit b0 of
            Element (u, b1) em => ok (Element (u, b1) (ExprLocalErased looked em))
        No _ => failE (refuse RefUnsupported fc ("runtime use of erased variable #" ++ show idx ++ " expecting " ++ show expTy)
                        "do not return erased values in non-unit positions")
      Element (VRuntime uid ty) looked =>
        bindL (coerceUnionValProof fc uid ty expTy b0) $ \(Element out coerced) =>
          ok (Element out (ExprLocalRt (rewrite looked in Refl) coerced))
      Element (VRefined uid ty _) looked =>
        bindL (coerceUnionValProof fc uid ty expTy b0) $ \(Element out coerced) =>
          ok (Element out (ExprLocalRt (rewrite looked in Refl) coerced))
  lowerExprProof cb fc _ (PrimVal _ cst) expTy b0 =
    bindL (lowerConstant fc cst b0) $ \lc => do
      ignore (cb.cbRecordConst lc.constUid cst (constTy lc.constVal) lc.constBuilder)
      bindL (coerceUnionValProof fc lc.constUid (constTy lc.constVal) expTy lc.constBuilder) $ \(Element out coerced) =>
        ok (Element out (ExprConst lc.constLaw lc.constEmitted coerced))
  lowerExprProof cb fc lenv (Bind bfc x (Lam lfc rig info dom) sc) e b =
    bindL (lowerLambda cb fc lenv bfc lfc rig info dom sc e b) $ \out =>
      ok (Element out ExprLam)
  lowerExprProof cb fc lenv (Bind bfc x (Let lfc rig v t) sc) e b =
    case (e, decideMaybe (unwrapDelayedLet sc)) of
      (TMemo inner, IsJust body uw) =>
        bindL (lowerMemoDelay cb fc lenv (Erased fc Placeholder) (Bind bfc x (Let lfc rig v t) body) (TMemo inner) b) $ \out =>
          ok (Element out (ExprDelayedLet uw))
      _ =>
        bindL (bindLetArg cb fc lenv rig v t sc b) $ \(lv, b1) =>
        bindL (lowerExprProof cb fc (LCons {x} lv lenv) sc e b1) $ \(Element out scOk) =>
          ok (Element out (ExprLet scOk))
  lowerExprProof cb fc lenv (Bind bfc x (PLet lfc rig v t) sc) e b =
    case (e, decideMaybe (unwrapDelayedLet sc)) of
      (TMemo inner, IsJust body uw) =>
        bindL (lowerMemoDelay cb fc lenv (Erased fc Placeholder) (Bind bfc x (Let lfc rig v t) body) (TMemo inner) b) $ \out =>
          ok (Element out (ExprDelayedLet uw))
      _ =>
        bindL (bindLetArg cb fc lenv rig v t sc b) $ \(lv, b1) =>
        bindL (lowerExprProof cb fc (LCons {x} lv lenv) sc e b1) $ \(Element out scOk) =>
          ok (Element out (ExprPLet scOk))
  lowerExprProof cb fc lenv (TDelay _ _ tyTm argTm) expTy b0 =
    bindL (lowerMemoDelay cb fc lenv tyTm argTm expTy b0) $ \out =>
      ok (Element out ExprMemo)
  lowerExprProof cb fc lenv (TForce tfc _ inner) expTy b0 =
    let useFc = if tfc == EmptyFC then fc else tfc in
    bindL (inferAppHeadTy useFc lenv inner) $ \mMemoTy =>
      let targetMemoTy = case mMemoTy of
            Just m@(TMemo _) => m
            _                => TMemo expTy in
      bindL (lowerExprProof cb fc lenv inner targetMemoTy b0) $ \(Element (tUid, b1) innerOk) => do
        st <- get LSt
        bindL (pure (checkE (emitMemoForce (crashLoc st useFc) tUid b1))) $ \(Element (fUid, resTy, b2) forceOk) =>
          bindL (coerceUnionValProof fc fUid resTy expTy b2) $ \(Element out coerced) =>
            ok (Element out (ExprForce innerOk forceOk coerced))
  lowerExprProof cb fc lenv (As _ _ _ pat) expTy b0 =
    bindL (lowerExprProof cb fc lenv pat expTy b0) $ \(Element out inner) =>
      ok (Element out (ExprAs inner))
  lowerExprProof _ fc _ (Erased _ Placeholder) expTy b0 = case decEqTy expTy TUnit of
    Yes Refl =>
      case emitConstProof CUnit b0 of
        Element (u, b1) em => ok (Element (u, b1) (ExprPlaceholder em))
    No _ => failE (refuse RefUnsupported fc ("missing runtime value for " ++ show expTy)
                     "retain the binding that supplies this value during specialization")
  lowerExprProof _ fc _ (Erased _ Impossible) _ _ =
    failE (refuse RefUnsupported fc "impossible term in value position" "impossible branches must appear in tail position")
  lowerExprProof _ fc _ (TType tfc uNm) expTy b0 =
    case emitConstProof CUnit b0 of
      Element (u, b1) em =>
        bindL (coerceUnionValProof fc u TUnit expTy b1) $ \(Element out coerced) =>
          ok (Element out (ExprType em coerced))
  lowerExprProof cb fc lenv (App afc f a) expTy b0 =
    let (h, args) = unwindApp (App afc f a) in
    bindL (lowerApp cb fc lenv h args expTy b0) $ \out =>
      ok (Element out ExprApp)
  lowerExprProof cb fc lenv (Ref rfc (DataCon tag ar) dn) e b =
    bindL (lowerDataCon cb (if rfc == EmptyFC then fc else rfc) dn tag ar [] lenv e b) $ \out =>
      ok (Element out ExprRef)
  lowerExprProof cb fc lenv (Ref rfc Func fn) expTy b0 =
    bindL (lowerFuncApp cb fc rfc fn [] lenv expTy b0) $ \out =>
      ok (Element out ExprRef)
  lowerExprProof cb fc lenv (Ref rfc (TyCon ar) tn) expTy b0 =
    bindL (lowerApp cb fc lenv (Ref rfc (TyCon ar) tn) [] expTy b0) $ \out =>
      ok (Element out ExprRef)
  lowerExprProof _ fc lenv tm@(Bind bfc x (Pi pfc rig info dom) sc) expTy b = case decEqTy expTy TUnit of
    Yes Refl =>
      case emitConstProof CUnit b of
        Element (u, b1) em => ok (Element (u, b1) (ExprPi em))
    No _ => failE (refuse RefUnsupported fc ("unsupported expression: " ++ show (substStaticEnv lenv tm))
                     "stay within the strict monomorphic Idris 2 subset")
  lowerExprProof _ fc lenv tm _ _ =
    failE (refuse RefUnsupported fc ("unsupported expression: " ++ show (substStaticEnv lenv tm))
             "stay within the strict monomorphic Idris 2 subset")
