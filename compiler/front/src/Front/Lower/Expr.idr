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

public export
prepCaptures : NatSet -> LocalEnv vars ->
               (List (Nat, Nat, UOpId, Ty), List (UOpId, Ty))
prepCaptures freeSet lenv =
  let caps = collectCaptureSlotsSet freeSet lenv
  in (caps, map (\(_, _, u, t) => (u, t)) caps)

public export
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
  VRuntime _ ty => ok (Just ty)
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
        capKey = termKey capTm
    st <- get LSt
    let mems = fromMaybe [] (lookup (cast sid) st.polyMems)
    case find (\m => m.pmCtor.fieldTys == capTys && m.pmCapKey == capKey) mems of
      Just m  => pure (emitCon (fcToLoc fc) m.pmCtor (map fst capVals) b0)
      Nothing => do
        Just si <- pure (lookup (cast sid) st.sumInfos)
          | Nothing => failE (refuse RefType fc ("missing closure layout for sum#" ++ show sid)
                                 "register the polymorphic function family before capturing it")
        let cid = length mems
        cn <- intern ("PolyMem_" ++ show sid ++ "_" ++ show cid)
        let newCtor = MkCtorInfo sid (UN (Basic cn)) cid (length capTys) (replicate (length capTys) False) capTys False
            newMem = MkPolyMember newCtor capTm capKey fc
            sinfo' = { ctors $= (++ [newCtor]) } si
        Right pair <- pure (emitCon (fcToLoc fc) newCtor (map fst capVals) b0) | Left err => failE err
        put LSt ({ polyMems $= insert (cast sid) (mems ++ [newMem])
                 , sumInfos $= insert (cast sid) sinfo' } st)
        ok pair

  lowerLambda : LowerCallbacks -> FC -> LocalEnv vars -> Term vars -> RigCount -> Term vars -> Term (x :: vars) ->
                Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
  lowerLambda cb fc lenv fullTm rig domTm sc expTy b0 = do
    st <- get LSt
    let isPoly = case expTy of TSum sid => isJust (lookup (cast sid) st.polyTys); _ => False
    case (isPoly, expTy) of
      (True, TSum sid) => packPolyFn fc sid lenv fullTm b0
      (_, TClosure cid) => bindL (requireClosHandle fc cid) buildLam
      (_, TSum sid) =>
        bindL (lookupSumInfo sid) $ \case
          Just si =>
            if si.isUnion
              then bindL domain $ \params =>
                   bindL (findUnionClos si.ctors params) $ \case
                     Just (uci, h) =>
                       bindL (buildLam h) $ \(lamU, b1) =>
                         pure (emitCon (fcToLoc fc) uci [lamU] b1)
                     Nothing => badExpTy
              else badExpTy
          Nothing => badExpTy
      (_, TUnit) => ok (emitConst CUnit b0)
      _ => badExpTy
    where
      badExpTy : Core (Either FrontErr (UOpId, FnBuilder))
      badExpTy = failE (refuse RefType fc
        ("lambda expression requires a closure expected type, got " ++ show expTy)
        "provide a concrete monomorphic function type for this lambda")

      domain : Core (Either FrontErr ClosBinder)
      domain = if isErased rig then ok ErasedBinder else
        map (uncurry RuntimeBinder) <$> lowerParameter fc rig (substStaticEnv lenv domTm)

      findUnionClos : List CtorInfo -> ClosBinder -> Core (Either FrontErr (Maybe (CtorInfo, ClosHandle)))
      findUnionClos [] _ = ok Nothing
      findUnionClos (ci :: rs) params = case ci.fieldTys of
        [TClosure cid] =>
          bindL (requireClosHandle fc cid) $ \h =>
            if h.closBinder == params then ok (Just (ci, h)) else findUnionClos rs params
        _ => findUnionClos rs params

      buildLam : ClosHandle -> Core (Either FrontErr (UOpId, FnBuilder))
      buildLam h = do
        source <- prepareLambdaBody lenv sc
        let (caps, captured) = prepCaptures (freeIndicesSet 1 source) lenv
        bindL (pure (enterLambda (fcToLoc fc) h captured b0)) $ \(pIds, b1) =>
          let body : LocalVal -> List UOpId -> Core (Either FrontErr (UOpId, FnBuilder))
              body arg ids =
                let inner = LCons {x} arg (remapCapsEnv caps ids lenv) in
                bindL (cb.cbLowerTail fc inner source (TargetSubReturn h.retTy) b1) $ \term =>
                  pure (finishBody (fcToLoc fc) term)
          in case (isErased rig, h.closBinder, pIds) of
            (True, ErasedBinder, ids) => body VErased ids
            (False, RuntimeBinder ty _, u :: ids) => body (VRuntime u ty) ids
            _ => failE (refuse RefType fc "lambda multiplicity disagrees with closure signature"
                          "preserve the erased and runtime binders of the declared function type")

  lowerMemoDelay : LowerCallbacks -> FC -> LocalEnv vars -> Term vars -> Term vars -> Ty ->
                   FnBuilder -> LowerM (UOpId, FnBuilder)
  lowerMemoDelay cb fc lenv tyTm argTm expTy b0 =
    let resTyAct = case expTy of TMemo inner => ok inner; _ => lowerTypeTerm fc (substStaticEnv lenv tyTm) in
    bindL resTyAct $ \resTy => do
      source <- prepareStatic lenv argTm
      let (caps, captured) = prepCaptures (freeIndicesSet 0 source) lenv
      bindL (pure (enterMemo (fcToLoc fc) resTy captured b0)) $ \(capParamUids, b1) =>
        let innerEnv = remapCapsEnv caps capParamUids lenv
        in bindL (cb.cbLowerTail fc innerEnv source (TargetSubReturn resTy) b1) $ \term =>
           bindL (pure (finishBody (fcToLoc fc) term)) $ \(mUid, b4) =>
             coerceUnionVal fc mUid (TMemo resTy) expTy b4

  lowerApp : LowerCallbacks -> FC -> LocalEnv vars -> Term vars -> List (Term vars) -> Ty ->
             FnBuilder -> LowerM (UOpId, FnBuilder)
  lowerApp cb fc lenv (App _ f a) args expTy b0 = lowerApp cb fc lenv f (a :: args) expTy b0
  lowerApp cb fc lenv (Bind _ _ (Lam _ rig _ domTy) sc) (a :: as) expTy b0 =
    bindL (bindLocalArg cb fc lenv rig a domTy b0) $ \(lv, b1) =>
      lowerApp cb fc (LCons lv lenv) sc (map weaken as) expTy b1
  lowerApp cb fc lenv (Bind _ _ (Let _ rig val ty) sc) args expTy b0 =
    bindL (bindLetArg cb fc lenv rig val ty sc b0) $ \(lv, b1) =>
      lowerApp cb fc (LCons lv lenv) sc (map weaken args) expTy b1
  lowerApp cb fc lenv (Bind _ _ (PLet _ rig val ty) sc) args expTy b0 =
    bindL (bindLetArg cb fc lenv rig val ty sc b0) $ \(lv, b1) =>
      lowerApp cb fc (LCons lv lenv) sc (map weaken args) expTy b1
  lowerApp cb fc lenv (Local _ _ idx p) args expTy b0 = case lookupLocal idx lenv p of
    VRuntime uid ty    =>
      bindL (applyClosureArgs cb fc lenv uid ty args b0) $ \(u, t, b1) => coerceUnionVal fc u t expTy b1
    VRefined uid ty _  =>
      bindL (applyClosureArgs cb fc lenv uid ty args b0) $ \(u, t, b1) => coerceUnionVal fc u t expTy b1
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
  lowerApp cb fc lenv (Ref rfc (TyCon ar) tn) args expTy b0 = do
    let loc = if rfc == EmptyFC then fc else rfc
    name <- toFullNames tn
    if length args < ar
     then lowerPartialApp cb loc (TyCon ar) name ar args lenv expTy b0
     else do
      defs <- get Ctxt
      Just decl <- lookupCtxtExact name defs.gamma
        | Nothing => failE (refuse RefType loc ("unknown type constructor " ++ show name)
                              "import the declaration of the type")
      True <- pure (length args == ar)
        | False => failE (refuse RefType loc ("too many arguments to " ++ show name) "check the type constructor arity")
      bindL (partitionCallArgs loc ar decl.type args lenv) $ \(_, actuals, _) =>
        bindL (lowerRtArgList cb loc actuals b0) $ \(_, b1) =>
          let (u, b2) = emitConst CUnit b1 in coerceUnionVal loc u TUnit expTy b2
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
        bindL (bindLetArg cb fc lenv rig val ty sc b0) $ \(lv, b1) =>
          lowerApp cb fc (LCons lv lenv) (TForce tfc r sc) (map weaken args) expTy b1
      Bind _ _ (PLet _ rig val ty) sc =>
        bindL (bindLetArg cb fc lenv rig val ty sc b0) $ \(lv, b1) =>
          lowerApp cb fc (LCons lv lenv) (TForce tfc r sc) (map weaken args) expTy b1
      Local _ _ idx p => case lookupLocal idx lenv p of
        VStatic sTm => lowerApp cb fc lenv (TForce tfc r (weakenClosed lenv sTm)) args expTy b0
        VStaticCap capTm capVals =>
          peelCapLams lenv (weakenClosed lenv capTm) capVals args $ \extEnv, bodyTm, wArgs =>
            lowerApp cb fc extEnv (TForce tfc r bodyTm) wArgs expTy b0
        VRuntime uid (TMemo _) => forceAndApply useFc uid b0
        VRefined uid (TMemo _) _ => forceAndApply useFc uid b0
        _ => inferForceAndApply useFc
      _ => inferForceAndApply useFc
    where
      forceAndApply : FC -> UOpId -> FnBuilder -> Core (Either FrontErr (UOpId, FnBuilder))
      forceAndApply ffc tUid bx = do
        st <- get LSt
        Right (fUid, innerTy, b1) <- pure (emitMemoForce (crashLoc st ffc) tUid bx) | Left err => failE err
        bindL (applyClosureArgs cb fc lenv fUid innerTy args b1) $ \(u, t, b2) =>
          coerceUnionVal fc u t expTy b2

      inferForceAndApply : FC -> Core (Either FrontErr (UOpId, FnBuilder))
      inferForceAndApply ffc =
        bindL (inferAppHeadTy ffc lenv inner) $ \mMemoTy =>
          let targetMemoTy = fromMaybe (TMemo expTy) mMemoTy in
          bindL (lowerExpr cb ffc lenv inner targetMemoTy b0) $ \(tUid, b1) =>
            forceAndApply ffc tUid b1
  lowerApp cb fc lenv head [] expTy b0 = lowerExpr cb fc lenv head expTy b0
  lowerApp cb fc lenv head args expTy b0 =
    bindL (inferAppHeadTy fc lenv head) $ \mHeadTy =>
    bindL (lowerExpr cb fc lenv head (fromMaybe expTy mHeadTy) b0) $ \(fnUid, b1) =>
      bindL (pure (operandTy (fcToLoc fc) b1 fnUid)) $ \fnTy =>
      bindL (applyClosureArgs cb fc lenv fnUid fnTy args b1) $ \(u, t, b2) =>
        coerceUnionVal fc u t expTy b2

  lowerLet : LowerCallbacks -> FC -> LocalEnv vars -> (x : Name) -> RigCount -> Term vars -> Term vars ->
             Term (x :: vars) -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
  lowerLet cb fc lenv x rig val ty sc expTy b0 =
    case (expTy, unwrapDelayedLet sc) of
      (TMemo _, Just innerSc) =>
        lowerMemoDelay cb fc lenv (Erased fc Placeholder) (Bind fc x (Let fc rig val ty) innerSc) expTy b0
      _ => bindL (bindLetArg cb fc lenv rig val ty sc b0) $ \(lv, b1) =>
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
    VRuntime uid ty => coerceUnionVal fc uid ty expTy b0
    VRefined uid ty _ => coerceUnionVal fc uid ty expTy b0
  lowerExpr cb fc _ (PrimVal _ c) expTy b0 =
    bindL (lowerConstant fc c b0) $ \(u, b1) =>
    bindL (pure (operandTy (fcToLoc fc) b1 u)) $ \ty => do
      ignore (cb.cbRecordConst u c ty b1)
      coerceUnionVal fc u ty expTy b1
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
        Right (fUid, resTy, b2) <- pure (emitMemoForce (crashLoc st useFc) tUid b1) | Left err => failE err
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
  lowerExpr cb fc lenv tm@(Ref _ (TyCon _) _) expTy b0      = lowerApp cb fc lenv tm [] expTy b0
  lowerExpr _ _ _ (Bind _ _ (Pi {}) _) TUnit b             = ok (emitConst CUnit b)
  lowerExpr _ fc lenv tm _ _ =
    failE (refuse RefUnsupported fc ("unsupported expression: " ++ show (substStaticEnv lenv tm))
             "stay within the strict monomorphic Idris 2 subset")
