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
import Data.List
import Data.Maybe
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
import Libraries.Data.NatSet
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

prepCaptures : NatSet -> LocalEnv vars ->
               (List (Nat, Nat, UOpId, Ty), List (Ty, OwnershipMode), List UOpId)
prepCaptures freeSet lenv =
  let caps = collectCaptureSlotsSet freeSet lenv
  in (caps, map (\(_, _, _, t) => (t, Owned)) caps, map (\(_, _, u, _) => u) caps)

remapCapsEnv : List (Nat, Nat, UOpId, Ty) -> List UOpId -> LocalEnv vars -> LocalEnv vars
remapCapsEnv caps capParamUids =
  remapEnvCaps (zipWith (\(origIdx, subIdx, _, t), newU => (origIdx, subIdx, newU, t)) caps capParamUids)

||| Unwrap `let`/`plet` chains around an elaborator-inserted `Delay` (`ByElaborator`).
||| Explicit source `Delay` (`InSource`) keeps outer `let` bindings eager.
public export total
unwrapDelayedLet : Term vars -> Maybe (Term vars)
unwrapDelayedLet (TDelay _ (MkDelaying _ ByElaborator) _ a) = Just a
unwrapDelayedLet (Bind bfc x b@(Let {}) sc)  = Bind bfc x b <$> unwrapDelayedLet sc
unwrapDelayedLet (Bind bfc x b@(PLet {}) sc) = Bind bfc x b <$> unwrapDelayedLet sc
unwrapDelayedLet _                           = Nothing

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
  VRuntime _ ty _ => ok (Just ty)
  VRefined _ ty _ => ok (Just ty)
  VErased         => ok Nothing
inferAppHeadTy fc lenv (As _ _ _ p) = inferAppHeadTy fc lenv p
inferAppHeadTy fc lenv (Erased _ (Dotted t)) = inferAppHeadTy fc lenv t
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
                 bindL (partitionCallArgs ufc ar gdef.type callArgs uenv) $ \(_, _, retT) =>
                 bindL (lowerTypeTerm ufc retT) $ \retTy =>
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
  packPolyFn : FC -> Nat -> LocalEnv vars -> Term vars -> FnBuilder -> LowerM (UOpId, FnBuilder)
  packPolyFn fc sid lenv lamTm b0 = do
    prepLam <- prepareStatic lenv lamTm
    let (capTm0, capVals) = abstractRuntimeLocals fc lenv prepLam
    capTm <- toFullNames capTm0
    let capTys = map snd capVals
        capKey = termKey capTm ++ "|" ++ show capTys
    st <- get LSt
    let mems = fromMaybe [] (lookup (cast sid) st.polyMems)
    case find (\m => termKey m.pmCapTm ++ "|" ++ show m.pmCapTys == capKey) mems of
      Just m  => ok (emitCon sid m.pmCtorId (map fst capVals) b0)
      Nothing => do
        let cid = length mems
        cn <- intern ("PolyMem_" ++ show sid ++ "_" ++ show cid)
        let newMem  = MkPolyMember cid capTm capTys fc
            newCtor = MkCtorInfo (UN (Basic cn)) cid (length capTys) (replicate (length capTys) False) capTys False
            sinfo'  = case lookup (cast sid) st.sumInfos of
                        Just si => { ctors $= (++ [newCtor]) } si
                        Nothing => MkSumInfo sid (UN (Basic cn)) [newCtor] False
        put LSt ({ polyMems $= insert (cast sid) (mems ++ [newMem])
                 , sumInfos $= insert (cast sid) sinfo' } st)
        ok (emitCon sid cid (map fst capVals) b0)

  lowerLambda : LowerCallbacks -> FC -> LocalEnv vars -> Term vars -> RigCount -> Term vars -> Term (x :: vars) ->
                Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
  lowerLambda cb fc lenv fullTm rig domTm sc expTy b0 = do
    st <- get LSt
    let isPoly = case expTy of TSum sid => isJust (lookup (cast sid) st.polyTys); _ => False
    case (isPoly, expTy) of
      (True, TSum sid) => packPolyFn fc sid lenv fullTm b0
      _ => if isErased rig
             then lowerExpr cb fc (LCons VErased lenv) sc expTy b0
             else case expTy of
               TClosure cid =>
                 bindL (requireClosHandle fc cid) $ \h => case h.argTys of
                   [argTy] => buildLam h argTy h.retTy
                   _       => failE (refuse RefType fc
                                ("closure family clos#" ++ show cid ++ " has arity " ++ show (length h.argTys) ++ ", expected 1")
                                "ensure higher-order functions have matching monomorphic closure signatures")
               TSum sid =>
                 bindL (lookupSumInfo sid) $ \case
                   Just si =>
                     if si.isUnion
                       then bindL (lowerTypeTerm fc (substStaticEnv lenv domTm)) $ \argTy =>
                            bindL (findUnionClos si.ctors argTy) $ \case
                              Just (uci, h) =>
                                bindL (buildLam h argTy h.retTy) $ \(lamU, b1) =>
                                  ok (emitCon sid uci.ctorId [lamU] b1)
                              Nothing => tryStaticBinder
                       else tryStaticBinder
                   Nothing => tryStaticBinder
               TUnit => ok (emitConst CUnit b0)
               _     => tryStaticBinder
    where
      badExpTy : Core (Either FrontErr (UOpId, FnBuilder))
      badExpTy = failE (refuse RefType fc
        ("lambda expression requires a closure expected type, got " ++ show expTy)
        "provide a concrete monomorphic function type for this lambda")

      tryStaticBinder : Core (Either FrontErr (UOpId, FnBuilder))
      tryStaticBinder =
        let closedDom = substStaticEnv lenv domTm in
        case closedDom of
          Erased _ _ => badExpTy
          _ => bindL (isPolyPi closedDom) $ \domPoly =>
               bindL (if domPoly then ok False else isStaticDomain closedDom) $ \statDom =>
                 if statDom then lowerExpr cb fc (LCons VErased lenv) sc expTy b0 else badExpTy

      findUnionClos : List CtorInfo -> Ty -> Core (Either FrontErr (Maybe (CtorInfo, ClosHandle)))
      findUnionClos [] _ = ok Nothing
      findUnionClos (ci :: rs) argTy = case ci.fieldTys of
        [TClosure cid] =>
          bindL (requireClosHandle fc cid) $ \h =>
            if h.argParams == [(argTy, paramOwnership rig argTy)] then ok (Just (ci, h)) else findUnionClos rs argTy
        _ => findUnionClos rs argTy

      buildLam : ClosHandle -> Ty -> Ty -> Core (Either FrontErr (UOpId, FnBuilder))
      buildLam h argTy retTy =
        let (caps, capSpecs, capUids) = prepCaptures (freeIndicesSet 1 sc) lenv
            (lamR, pIds, b1) = enterSubRegion RgnLambda (h.argParams ++ capSpecs) b0
        in case pIds of
          (argUid :: capParamUids) =>
            bindL (closMaskFor argTy (substStaticEnv lenv domTm)) $ \aMask =>
              let innerEnv = LCons (VRuntime argUid argTy aMask) (remapCapsEnv caps capParamUids lenv) in
              bindL (cb.cbLowerTail fc innerEnv sc (TargetSubReturn retTy) b1) $ \term =>
              bindL (finishSubRegionM term) $ \(_, b3) =>
                ok (emitLambdaHandle h lamR capUids b3)
          [] => failE (refuse RefUnsupported fc "internal lambda parameter allocation failed" "report this issue")

  lowerMemoDelay : LowerCallbacks -> FC -> LocalEnv vars -> Term vars -> Term vars -> Ty ->
                   FnBuilder -> LowerM (UOpId, FnBuilder)
  lowerMemoDelay cb fc lenv tyTm argTm expTy b0 =
    let resTyAct = case expTy of TMemo inner => ok inner; _ => lowerTypeTerm fc (substStaticEnv lenv tyTm) in
    bindL resTyAct $ \resTy =>
      let (caps, capSpecs, capUids) = prepCaptures (freeIndicesSet 0 argTm) lenv
          (memoR, capParamUids, b1) = enterSubRegion RgnMemo capSpecs b0
          innerEnv = remapCapsEnv caps capParamUids lenv
      in bindL (cb.cbLowerTail fc innerEnv argTm (TargetSubReturn resTy) b1) $ \term =>
         bindL (finishSubRegionM term) $ \(_, b3) =>
           let (mUid, b4) = emitMemoDelayStmt resTy (isNil caps) memoR capUids b3
           in coerceUnionVal fc mUid (TMemo resTy) expTy b4

  lowerApp : LowerCallbacks -> FC -> LocalEnv vars -> Term vars -> List (Term vars) -> Ty ->
             FnBuilder -> LowerM (UOpId, FnBuilder)
  lowerApp cb fc lenv (App _ f a) args expTy b0 = lowerApp cb fc lenv f (a :: args) expTy b0
  lowerApp cb fc lenv (Bind _ _ (Lam _ rig _ domTy) sc) (a :: as) expTy b0 =
    bindL (bindLocalArg cb fc lenv rig a domTy b0) $ \(lv, b1) =>
      lowerApp cb fc (LCons lv lenv) sc (map weaken as) expTy b1
  lowerApp cb fc lenv (Bind _ _ (Let _ rig val ty) sc) args expTy b0 =
    bindL (bindLocalArg cb fc lenv rig val ty b0) $ \(lv, b1) =>
      lowerApp cb fc (LCons lv lenv) sc (map weaken args) expTy b1
  lowerApp cb fc lenv (Bind _ _ (PLet _ rig val ty) sc) args expTy b0 =
    bindL (bindLocalArg cb fc lenv rig val ty b0) $ \(lv, b1) =>
      lowerApp cb fc (LCons lv lenv) sc (map weaken args) expTy b1
  lowerApp cb fc lenv (Local _ _ idx p) args expTy b0 = case lookupLocal idx lenv p of
    VRuntime uid ty [] =>
      bindL (applyClosureArgs cb fc lenv uid ty Nothing args b0) $ \(u, t, b1) => coerceUnionVal fc u t expTy b1
    VRuntime uid ty m  =>
      bindL (applyClosureMasked cb fc lenv uid ty m args b0) $ \(u, t, b1) => coerceUnionVal fc u t expTy b1
    VRefined uid ty _  =>
      bindL (applyClosureArgs cb fc lenv uid ty Nothing args b0) $ \(u, t, b1) => coerceUnionVal fc u t expTy b1
    VStatic staticTm   =>
      let (h, hArgs) = unwindApp staticTm
      in lowerApp cb fc lenv (weakenClosed lenv h) (map (weakenClosed lenv) hArgs ++ args) expTy b0
    VStaticCap capTm capVals =>
      peelCapLams lenv (weakenClosed lenv capTm) capVals args $ \extEnv, bodyTm, wArgs =>
        lowerApp cb fc extEnv bodyTm wArgs expTy b0
    VErased =>
      if expTy == TUnit then ok (emitConst CUnit b0)
      else failE (refuse RefUnsupported fc "runtime use of erased local variable"
                    "do not inspect quantity-0 arguments at runtime")
  lowerApp cb fc lenv (Ref rfc (DataCon tag ar) dn) args expTy b0 =
    lowerDataCon cb (if rfc == EmptyFC then fc else rfc) dn tag ar args lenv expTy b0
  lowerApp cb fc lenv (Ref rfc Func fn) args expTy b0 =
    lowerFuncApp cb fc rfc fn args lenv expTy b0
  lowerApp cb fc lenv (As _ _ _ pat) args expTy b0        = lowerApp cb fc lenv pat args expTy b0
  lowerApp cb fc lenv (Erased _ (Dotted t)) args expTy b0 = lowerApp cb fc lenv t args expTy b0
  lowerApp cb fc lenv (TForce tfc r inner) args expTy b0 =
    let useFc = if tfc == EmptyFC then fc else tfc in
    case inner of
      As _ _ _ p             => lowerApp cb fc lenv (TForce tfc r p) args expTy b0
      Erased _ (Dotted t)    => lowerApp cb fc lenv (TForce tfc r t) args expTy b0
      TDelay _ _ _ body      => lowerApp cb fc lenv body args expTy b0
      Bind _ _ (Let _ rig val ty) sc =>
        bindL (bindLocalArg cb fc lenv rig val ty b0) $ \(lv, b1) =>
          lowerApp cb fc (LCons lv lenv) (TForce tfc r sc) (map weaken args) expTy b1
      Bind _ _ (PLet _ rig val ty) sc =>
        bindL (bindLocalArg cb fc lenv rig val ty b0) $ \(lv, b1) =>
          lowerApp cb fc (LCons lv lenv) (TForce tfc r sc) (map weaken args) expTy b1
      Local _ _ idx p => case lookupLocal idx lenv p of
        VStatic sTm => lowerApp cb fc lenv (TForce tfc r (weakenClosed lenv sTm)) args expTy b0
        VStaticCap capTm capVals =>
          peelCapLams lenv (weakenClosed lenv capTm) capVals args $ \extEnv, bodyTm, wArgs =>
            lowerApp cb fc extEnv (TForce tfc r bodyTm) wArgs expTy b0
        VRuntime uid (TMemo innerTy) _ => forceAndApply useFc uid innerTy b0
        VRefined uid (TMemo innerTy) _ => forceAndApply useFc uid innerTy b0
        _ => inferForceAndApply useFc
      _ => inferForceAndApply useFc
    where
      forceAndApply : FC -> UOpId -> Ty -> FnBuilder -> Core (Either FrontErr (UOpId, FnBuilder))
      forceAndApply ffc tUid innerTy bx = do
        st <- get LSt
        let (fUid, b1) = emitMemoForceStmt MemoShared (crashLoc st ffc) innerTy tUid bx
        bindL (applyClosureArgs cb fc lenv fUid innerTy Nothing args b1) $ \(u, t, b2) =>
          coerceUnionVal fc u t expTy b2

      inferForceAndApply : FC -> Core (Either FrontErr (UOpId, FnBuilder))
      inferForceAndApply ffc =
        bindL (inferAppHeadTy ffc lenv inner) $ \mMemoTy =>
          let targetMemoTy = fromMaybe (TMemo expTy) mMemoTy in
          bindL (lowerExpr cb ffc lenv inner targetMemoTy b0) $ \(tUid, b1) =>
            case tyOfNode b1 tUid of
              Just (TMemo innerTy) => forceAndApply ffc tUid innerTy b1
              _ => case targetMemoTy of
                     TMemo innerTy => forceAndApply ffc tUid innerTy b1
                     _ => failE (refuse RefType ffc "forced expression does not have a delayed type"
                                   "ensure forced expressions have Lazy or Inf types")
  lowerApp cb fc lenv head [] expTy b0 = lowerExpr cb fc lenv head expTy b0
  lowerApp cb fc lenv head args expTy b0 =
    bindL (inferAppHeadTy fc lenv head) $ \mHeadTy =>
    bindL (lowerExpr cb fc lenv head (fromMaybe expTy mHeadTy) b0) $ \(fnUid, b1) =>
      let fnTy = fromMaybe (fromMaybe expTy mHeadTy) (tyOfNode b1 fnUid) in
      bindL (applyClosureArgs cb fc lenv fnUid fnTy Nothing args b1) $ \(u, t, b2) =>
        coerceUnionVal fc u t expTy b2

  lowerLet : LowerCallbacks -> FC -> LocalEnv vars -> (x : Name) -> RigCount -> Term vars -> Term vars ->
             Term (x :: vars) -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
  lowerLet cb fc lenv x rig val ty sc expTy b0 =
    case (expTy, unwrapDelayedLet sc) of
      (TMemo _, Just innerSc) =>
        lowerMemoDelay cb fc lenv (Erased fc Placeholder) (Bind fc x (Let fc rig val ty) innerSc) expTy b0
      _ => bindL (bindLocalArg cb fc lenv rig val ty b0) $ \(lv, b1) =>
             lowerExpr cb fc (LCons lv lenv) sc expTy b1

  public export
  lowerExpr : LowerCallbacks -> FC -> LocalEnv vars -> Term vars -> Ty -> FnBuilder ->
              LowerM (UOpId, FnBuilder)
  lowerExpr cb fc lenv (Local _ _ idx p) expTy b0 = case lookupLocal idx lenv p of
    VStatic sTm => lowerExpr cb fc LNil sTm expTy b0
    VStaticCap capTm capVals =>
      peelCapLams lenv (weakenClosed lenv capTm) capVals [] $ \extEnv, bodyTm, _ =>
        lowerExpr cb fc extEnv bodyTm expTy b0
    VErased =>
      if expTy == TUnit then ok (emitConst CUnit b0)
      else failE (refuse RefUnsupported fc ("runtime use of erased variable #" ++ show idx ++ " expecting " ++ show expTy)
                    "do not return erased values in non-unit positions")
    VRuntime uid ty _ => coerceUnionVal fc uid ty expTy b0
    VRefined uid ty _ => coerceUnionVal fc uid ty expTy b0
  lowerExpr _ fc _ (PrimVal _ c) expTy b0 =
    bindL (lowerConstant fc c b0) $ \(u, b1) =>
      coerceUnionVal fc u (fromMaybe expTy (tyOfNode b1 u)) expTy b1
  lowerExpr cb fc lenv tm@(Bind _ _ (Lam _ rig _ dom) sc) e b = lowerLambda cb fc lenv tm rig dom sc e b
  lowerExpr cb fc lenv (Bind _ x (Let _ rig v t) sc) e b   = lowerLet cb fc lenv x rig v t sc e b
  lowerExpr cb fc lenv (Bind _ x (PLet _ rig v t) sc) e b  = lowerLet cb fc lenv x rig v t sc e b
  lowerExpr cb fc lenv (TDelay _ _ tyTm argTm) expTy b0    = lowerMemoDelay cb fc lenv tyTm argTm expTy b0
  lowerExpr cb fc lenv (TForce tfc _ inner) expTy b0 =
    let useFc = if tfc == EmptyFC then fc else tfc in
    bindL (inferAppHeadTy useFc lenv inner) $ \mMemoTy =>
      let targetMemoTy = case mMemoTy of
            Just m@(TMemo _) => m
            _                => TMemo expTy in
      bindL (lowerExpr cb fc lenv inner targetMemoTy b0) $ \(tUid, b1) => do
        st <- get LSt
        let resTy = case tyOfNode b1 tUid of Just (TMemo innerTy) => innerTy; _ => expTy
            (fUid, b2) = emitMemoForceStmt MemoShared (crashLoc st useFc) resTy tUid b1
        coerceUnionVal fc fUid resTy expTy b2
  lowerExpr cb fc lenv (As _ _ _ pat) expTy b0             = lowerExpr cb fc lenv pat expTy b0
  lowerExpr cb fc lenv (Erased _ (Dotted t)) expTy b0      = lowerExpr cb fc lenv t expTy b0
  lowerExpr _ _ _ (Erased _ Placeholder) TUnit b0          = ok (emitConst CUnit b0)
  lowerExpr _ fc _ (Erased _ Placeholder) ty _ =
    failE (refuse RefUnsupported fc ("missing runtime value for " ++ show ty)
             "retain the binding that supplies this value during specialization")
  lowerExpr _ fc _ (Erased _ Impossible) _ _               =
    failE (refuse RefUnsupported fc "impossible term in value position" "impossible branches must appear in tail position")
  lowerExpr _ fc _ (TType {}) expTy b0                     = let (u, b1) = emitConst CUnit b0 in coerceUnionVal fc u TUnit expTy b1
  lowerExpr cb fc lenv tm@(App {}) expTy b0                = let (h, args) = unwindApp tm in lowerApp cb fc lenv h args expTy b0
  lowerExpr cb fc lenv (Ref rfc (DataCon tag ar) dn) e b   = lowerDataCon cb (if rfc == EmptyFC then fc else rfc) dn tag ar [] lenv e b
  lowerExpr cb fc lenv (Ref rfc Func fn) expTy b0          = lowerFuncApp cb fc rfc fn [] lenv expTy b0
  lowerExpr _ fc _ (Ref _ (TyCon _) _) expTy b0            = let (u, b1) = emitConst CUnit b0 in coerceUnionVal fc u TUnit expTy b1
  lowerExpr _ fc lenv tm _ _ =
    failE (refuse RefUnsupported fc ("unsupported expression: " ++ show (substStaticEnv lenv tm))
             "stay within the strict monomorphic Idris 2 subset")
