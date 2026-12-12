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
import Libraries.Data.IntMap
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

prepCaptures : List Nat -> LocalEnv vars ->
               (List (Nat, Nat, UOpId, Ty), List (Ty, OwnershipMode), List UOpId)
prepCaptures freeIdxs lenv =
  let caps = collectCaptureSlots freeIdxs lenv
  in (caps, map (\(_, _, _, t) => (t, Owned)) caps, map (\(_, _, u, _) => u) caps)

remapCapsEnv : List (Nat, Nat, UOpId, Ty) -> List UOpId -> LocalEnv vars -> LocalEnv vars
remapCapsEnv caps capParamUids =
  remapEnvCaps (zipWith (\(origIdx, subIdx, _, t), newU => (origIdx, subIdx, newU, t)) caps capParamUids)

unwrapDelayedLet : Term vars -> Maybe (Term vars)
unwrapDelayedLet (TDelay _ _ _ a)            = Just a
unwrapDelayedLet (Bind bfc x b@(Let {}) sc)  = Bind bfc x b <$> unwrapDelayedLet sc
unwrapDelayedLet (Bind bfc x b@(PLet {}) sc) = Bind bfc x b <$> unwrapDelayedLet sc
unwrapDelayedLet _                           = Nothing

mutual
  packPolyFn : FC -> Nat -> LocalEnv vars -> Term vars -> FnBuilder -> LowerM (UOpId, FnBuilder)
  packPolyFn fc sid lenv lamTm b0 = do
    let (capTm0, capVals) = abstractRuntimeLocals fc lenv lamTm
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
      _ => if isErased rig then lowerExpr cb fc (LCons VErased lenv) sc expTy b0
           else case expTy of
             TClosure cid =>
               bindL (lookupClosSig cid) $ \case
                 Just ([argTy], retTy) => buildLam cid argTy retTy
                 _                     => inferAndBuild
             _ => inferAndBuild
    where
      buildLam : Nat -> Ty -> Ty -> Core (Either FrontErr (UOpId, FnBuilder))
      buildLam cid argTy retTy =
        let (caps, capSpecs, capUids) = prepCaptures (nubNat (freeIndicesTerm 1 sc)) lenv
            (lamR, pIds, b1) = enterSubRegion RgnLambda ((argTy, Owned) :: capSpecs) b0
        in case pIds of
          (argUid :: capParamUids) =>
            bindL (closMaskFor argTy (substStaticEnv lenv domTm)) $ \aMask =>
              let innerEnv = LCons (VRuntime argUid argTy aMask) (remapCapsEnv caps capParamUids lenv) in
              bindL (cb.cbLowerTail fc innerEnv sc (TargetSubReturn retTy) b1) $ \term =>
                let (_, b3) = finishSubRegion term in ok (emitLambdaStmt cid lamR capUids b3)
          [] => failE (refuse RefUnsupported fc "internal lambda parameter allocation failed" "report this issue")

      inferAndBuild : Core (Either FrontErr (UOpId, FnBuilder))
      inferAndBuild =
        bindL (lowerTypeTerm fc (substStaticEnv lenv domTm)) $ \argTy =>
        bindL (ensureClosId [argTy] TUnit) $ \cid => buildLam cid argTy TUnit

  lowerMemoDelay : LowerCallbacks -> FC -> LocalEnv vars -> Term vars -> Term vars -> Ty ->
                   FnBuilder -> LowerM (UOpId, FnBuilder)
  lowerMemoDelay cb fc lenv tyTm argTm expTy b0 =
    let resTyAct = case expTy of TMemo inner => ok inner; _ => lowerTypeTerm fc (substStaticEnv lenv tyTm) in
    bindL resTyAct $ \resTy =>
      let (caps, capSpecs, capUids) = prepCaptures (nubNat (freeIndicesTerm 0 argTm)) lenv
          (memoR, capParamUids, b1) = enterSubRegion RgnMemo capSpecs b0
          innerEnv = remapCapsEnv caps capParamUids lenv
      in bindL (cb.cbLowerTail fc innerEnv argTm (TargetSubReturn resTy) b1) $ \term =>
           let (_, b3) = finishSubRegion term in ok (emitMemoDelayStmt resTy (isNil caps) memoR capUids b3)

  lowerApp : LowerCallbacks -> FC -> LocalEnv vars -> Term vars -> List (Term vars) -> Ty ->
             FnBuilder -> LowerM (UOpId, FnBuilder)
  lowerApp cb fc lenv (App _ f a) args expTy b0 = lowerApp cb fc lenv f (a :: args) expTy b0
  lowerApp cb fc lenv (Bind _ _ (Lam _ rig _ domTy) sc) (a :: as) expTy b0 =
    bindL (bindLocalArg cb fc lenv rig a domTy b0) $ \(lv, b1) =>
      lowerApp cb fc (LCons lv lenv) sc (map weaken as) expTy b1
  lowerApp cb fc lenv (Local _ _ idx p) args expTy b0 = case lookupLocal idx lenv p of
    VRuntime uid ty [] => applyClosureArgs cb fc lenv uid ty Nothing args b0
    VRuntime uid ty m  => applyClosureMasked cb fc lenv uid ty m args b0
    VRefined uid ty _  => applyClosureArgs cb fc lenv uid ty Nothing args b0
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
  lowerApp cb fc lenv (TForce tfc _ inner) args expTy b0 =
    let useFc = if tfc == EmptyFC then fc else tfc
        fallback = bindL (lowerExpr cb useFc lenv (TForce tfc LLazy inner) expTy b0) $ \(fnUid, b1) =>
                     applyClosureArgs cb fc lenv fnUid (fromMaybe expTy (tyOfNode b1 fnUid)) Nothing args b1 in
    case inner of
      Local _ _ idx p => case lookupLocal idx lenv p of
        VStatic sTm => lowerApp cb fc lenv (TForce tfc LLazy (weakenClosed lenv sTm)) args expTy b0
        v => case rtValOf v of
          Just (uid, TMemo innerTy) => do
            st <- get LSt
            let (fUid, b1) = emitMemoForceStmt MemoShared (crashLoc st useFc) innerTy uid b0
            applyClosureArgs cb fc lenv fUid innerTy Nothing args b1
          _ => fallback
      _ => fallback
  lowerApp cb fc lenv head [] expTy b0 = lowerExpr cb fc lenv head expTy b0
  lowerApp cb fc lenv head args expTy b0 =
    bindL (lowerExpr cb fc lenv head expTy b0) $ \(fnUid, b1) =>
      applyClosureArgs cb fc lenv fnUid (fromMaybe expTy (tyOfNode b1 fnUid)) Nothing args b1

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
    v => case rtValOf v of
      Just (uid, ty) => coerceUnionVal fc uid ty expTy b0
      Nothing        => ok (emitConst CUnit b0)
  lowerExpr _ fc _ (PrimVal _ c) _ b0                      = lowerConstant fc c b0
  lowerExpr cb fc lenv tm@(Bind _ _ (Lam _ rig _ dom) sc) e b = lowerLambda cb fc lenv tm rig dom sc e b
  lowerExpr cb fc lenv (Bind _ x (Let _ rig v t) sc) e b   = lowerLet cb fc lenv x rig v t sc e b
  lowerExpr cb fc lenv (Bind _ x (PLet _ rig v t) sc) e b  = lowerLet cb fc lenv x rig v t sc e b
  lowerExpr cb fc lenv (TDelay _ _ tyTm argTm) expTy b0    = lowerMemoDelay cb fc lenv tyTm argTm expTy b0
  lowerExpr cb fc lenv (TForce tfc _ inner) expTy b0 =
    let useFc = if tfc == EmptyFC then fc else tfc in
    bindL (lowerExpr cb fc lenv inner (TMemo expTy) b0) $ \(tUid, b1) => do
      st <- get LSt
      let resTy = case tyOfNode b1 tUid of Just (TMemo innerTy) => innerTy; _ => expTy
      ok (emitMemoForceStmt MemoShared (crashLoc st useFc) resTy tUid b1)
  lowerExpr cb fc lenv (As _ _ _ pat) expTy b0             = lowerExpr cb fc lenv pat expTy b0
  lowerExpr cb fc lenv (Erased _ (Dotted t)) expTy b0      = lowerExpr cb fc lenv t expTy b0
  lowerExpr _ _ _ (Erased _ Placeholder) TUnit b0          = ok (emitConst CUnit b0)
  lowerExpr _ fc _ (Erased _ Placeholder) ty _ =
    failE (refuse RefUnsupported fc ("missing runtime value for " ++ show ty)
             "retain the binding that supplies this value during specialization")
  lowerExpr _ fc _ (Erased _ Impossible) _ _               =
    failE (refuse RefUnsupported fc "impossible term in value position" "impossible branches must appear in tail position")
  lowerExpr _ _ _ (TType {}) _ b0                          = ok (emitConst CUnit b0)
  lowerExpr cb fc lenv tm@(App {}) expTy b0                = let (h, args) = unwindApp tm in lowerApp cb fc lenv h args expTy b0
  lowerExpr cb fc lenv (Ref rfc (DataCon tag ar) dn) e b   = lowerDataCon cb (if rfc == EmptyFC then fc else rfc) dn tag ar [] lenv e b
  lowerExpr cb fc lenv (Ref rfc Func fn) expTy b0          = lowerFuncApp cb fc rfc fn [] lenv expTy b0
  lowerExpr _ _ _ (Ref _ (TyCon _) _) _ b0                 = ok (emitConst CUnit b0)
  lowerExpr _ fc lenv tm _ _ =
    failE (refuse RefUnsupported fc ("unsupported expression: " ++ show (substStaticEnv lenv tm))
             "stay within the strict monomorphic Idris 2 subset")
