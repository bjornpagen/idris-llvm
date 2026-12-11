-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Tail-position TT expression lowering (short-circuit booleans, crash, impossible,
||| let-bindings, beta-reductions, and tail calls).
module Front.Lower.Tail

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
import Data.List
import Front.Builder
import Front.Diag
import Front.Lower.Audit
import Front.Lower.Call
import Front.Lower.Env
import Front.Lower.Expr
import Front.Lower.FnSig
import Front.Lower.Hooks
import Front.Lower.Hooks.Strings
import Front.Lower.State
import Front.Lower.SumType
import Front.Prims.Hooks
import Front.Prims.Types
import Core.Normalise
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

isVoidTarget : LowerTarget -> LowerM Bool
isVoidTarget tgt = case targetTy tgt of
  TSum sid => bindL (lookupSumInfo sid) $ \mSi => ok (maybe False (isNil . (.ctors)) mSi)
  _        => ok False

isIOType : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core Bool
isIOType rawTy = do
  ty <- normaliseHead rawTy
  case ty of
    Bind _ _ (Pi _ _ _ dom) _ => do
      d <- normaliseHead dom
      pure $ case d of PrimVal _ (PrT WorldType) => True; _ => False
    _ => case fst (unwindApp ty) of
      Ref _ (TyCon _) tn => pure (classifyTyConName !(toFullNames tn) == Just STIO)
      _                  => pure False

extractIOInnerTy : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core (Maybe ClosedTerm)
extractIOInnerTy rawTy = do
  ty <- normaliseHead rawTy
  case ty of
    Bind _ _ (Pi _ _ _ dom) cod => do
      d <- normaliseHead dom
      case d of
        PrimVal _ (PrT WorldType) => do
          r <- normaliseHead (subst (Erased EmptyFC Placeholder) cod)
          pure $ case snd (unwindApp r) of (a :: _) => Just a; [] => Nothing
        _ => pure Nothing
    _ => pure $ case snd (unwindApp ty) of (a :: _) => Just a; [] => Nothing

bindActArgTy : {auto c : Ref Ctxt Defs} -> Name -> Nat -> List (Term vars) -> LocalEnv vars -> Core (Maybe ClosedTerm)
bindActArgTy fullN skipTys args lenv = do
  defs <- get Ctxt
  Just gd <- lookupCtxtExact fullN defs.gamma | Nothing => pure Nothing
  walk skipTys gd.type args
  where
    walk : Nat -> ClosedTerm -> List (Term vars) -> Core (Maybe ClosedTerm)
    walk Z curTy _ = do
      ty <- normaliseHead curTy
      case ty of
        Bind _ _ (Pi _ _ _ dom) _ => extractIOInnerTy dom
        _                         => pure Nothing
    walk (S k) curTy (a :: as) = do
      ty <- normaliseHead curTy
      case ty of
        Bind _ _ (Pi {}) cod => walk k (subst (substStaticEnv lenv a) cod) as
        _                    => pure Nothing
    walk _ _ [] = pure Nothing

varUseCount : Nat -> Term vars -> Nat
varUseCount k (Local _ _ idx _)            = if idx == k then 1 else 0
varUseCount k (App _ f a)                  = varUseCount k f + varUseCount k a
varUseCount k (Bind _ _ (Lam _ _ _ _) sc)  = varUseCount (S k) sc
varUseCount k (Bind _ _ (Let _ _ v _) sc)  = varUseCount k v + varUseCount (S k) sc
varUseCount k (Bind _ _ (PLet _ _ v _) sc) = varUseCount k v + varUseCount (S k) sc
varUseCount k (TDelay _ _ _ a)             = varUseCount k a
varUseCount k (TForce _ _ a)               = varUseCount k a
varUseCount k (As _ _ _ p)                 = varUseCount k p
varUseCount k (Erased _ (Dotted t))        = varUseCount k t
varUseCount _ _                            = 0

deferBindLet : LowerCallbacks -> FC -> LocalEnv vars -> RigCount -> Term vars -> Term vars ->
               Term (x :: vars) -> FnBuilder -> LowerM (LocalVal, FnBuilder)
deferBindLet cb fc lenv rig val ty sc b0 =
  if isErased rig then ok (VStatic (substStaticEnv lenv val), b0)
  else do
    let isLam = case val of Bind _ _ (Lam {}) _ => True; _ => False
    ioTy <- if isLam then pure True else isIOType (substStaticEnv lenv ty)
    if ioTy && varUseCount 0 sc <= 1
      then let (cTm, caps) = abstractRuntimeLocals fc lenv val
           in ok (if isNil caps then VStatic cTm else VStaticCap cTm caps, b0)
      else bindLocalArg cb fc lenv rig val ty b0

data ExecMode = ExecVal | ExecTail

ExecOut : ExecMode -> Type
ExecOut ExecVal  = (UOpId, FnBuilder)
ExecOut ExecTail = (Op, List UOpId, ArgPayload, FnBuilder)

mutual
  unwrapLazy : FC -> Term vars -> Term vars
  unwrapLazy _ (TDelay _ _ _ inner)            = inner
  unwrapLazy fc (Bind bfc x b@(Let {}) sc)     = Bind bfc x b (unwrapLazy fc sc)
  unwrapLazy fc (Bind bfc x b@(PLet {}) sc)    = Bind bfc x b (unwrapLazy fc sc)
  unwrapLazy fc other                          = TForce fc LLazy other

  finishExec : (m : ExecMode) -> (UOpId, FnBuilder) -> ExecOut m
  finishExec ExecVal  r        = r
  finishExec ExecTail (u, b)   = (OpReturn, [u], ArgNone, b)

  lowerExecFallback : (m : ExecMode) -> LowerCallbacks -> FC -> LocalEnv vars -> Term vars -> Ty -> FnBuilder ->
                      LowerM (ExecOut m)
  lowerExecFallback m cb fc lenv tm innerTy b0 =
    bindL (ensureClosId [TUnit] innerTy) $ \cid =>
    bindL (cb.cbLowerExpr fc lenv tm (TClosure cid) b0) $ \(actU, b1) =>
      let (wU, b2) = emitConst CUnit b1
      in ok (finishExec m (emitApplyStmt actU [wU] innerTy b2))

  lowerExecPure : (m : ExecMode) -> LowerCallbacks -> FC -> Bool -> LocalEnv vars -> Term vars -> Ty -> FnBuilder ->
                  LowerM (ExecOut m)
  lowerExecPure ExecVal  cb fc _       lenv tm ty b0 = cb.cbLowerExpr fc lenv tm ty b0
  lowerExecPure ExecTail cb fc trusted lenv tm ty b0 = lowerTail cb fc trusted lenv tm (TargetReturn ty) b0

  lowerCrashTail : LowerCallbacks -> FC -> LocalEnv vars -> List (Term vars) -> FnBuilder ->
                   LowerM (Op, List UOpId, ArgPayload, FnBuilder)
  lowerCrashTail cb callFc lenv args b0 = case reverse args of
    (msgTm :: _) => bindL (lowerExpr cb callFc lenv msgTm TStr b0) $ \(mUid, b1) =>
                      ok (OpCrash, [mUid], ArgCrash CrashUserMessage (fcToLoc callFc), b1)
    []           => ok (OpCrash, Prelude.Nil, ArgCrash CrashUserMessage (fcToLoc callFc), b0)

  lowerExecMode : (m : ExecMode) -> LowerCallbacks -> FC -> Bool -> LocalEnv vars -> Term vars -> Ty -> FnBuilder ->
                  LowerM (ExecOut m)
  lowerExecMode m cb fc trusted lenv (Bind _ _ (Let _ rig val ty) sc) innerTy b0 =
    bindL (deferBindLet cb fc lenv rig val ty sc b0) $ \(lv, b1) => lowerExecMode m cb fc trusted (LCons lv lenv) sc innerTy b1
  lowerExecMode m cb fc trusted lenv (Bind _ _ (PLet _ rig val ty) sc) innerTy b0 =
    bindL (deferBindLet cb fc lenv rig val ty sc b0) $ \(lv, b1) => lowerExecMode m cb fc trusted (LCons lv lenv) sc innerTy b1
  lowerExecMode m cb fc trusted lenv (Bind _ _ (Lam {}) sc) innerTy b0 =
    let (wU, b1) = emitConst CUnit b0 in lowerExecPure m cb fc trusted (LCons (vRt wU TUnit) lenv) sc innerTy b1
  lowerExecMode m cb fc trusted lenv (TForce _ _ (TDelay _ _ _ inner)) innerTy b0 =
    lowerExecMode m cb fc trusted lenv inner innerTy b0
  lowerExecMode m cb fc trusted lenv (As _ _ _ p) innerTy b0 = lowerExecMode m cb fc trusted lenv p innerTy b0
  lowerExecMode m cb fc trusted lenv (Erased _ (Dotted t)) innerTy b0 = lowerExecMode m cb fc trusted lenv t innerTy b0
  lowerExecMode ExecTail _ fc _ _ (Erased _ Impossible) _ b0 = do
    st <- get LSt; ok (OpCrash, Prelude.Nil, ArgCrash CrashPremiseFalse (crashLoc st fc), b0)
  lowerExecMode m cb fc trusted lenv tm innerTy b0 = case unwindApp tm of
    (Bind _ _ (Lam _ rig _ domTy) sc, a :: as) =>
      let restTm = foldl (\acc, x => App fc acc x) sc (map weaken as) in
      bindL (deferBindLet cb fc lenv rig a domTy restTm b0) $ \(lv, b1) => lowerExecMode m cb fc trusted (LCons lv lenv) restTm innerTy b1
    (Local _ _ idx p, args) => case lookupLocal idx lenv p of
      VStatic sTm =>
        let (h, hArgs) = unwindApp sTm in
        lowerExecMode m cb fc trusted lenv (foldl (\acc, a => App fc acc a) (weakenClosed lenv h) (map (weakenClosed lenv) hArgs ++ args)) innerTy b0
      VStaticCap capTm capVals =>
        peelCapLams lenv (weakenClosed lenv capTm) capVals args $ \extEnv, bodyTm, wArgs =>
          lowerExecMode m cb fc trusted extEnv (foldl (\acc, a => App fc acc a) bodyTm wArgs) innerTy b0
      _ => lowerExecFallback m cb fc lenv tm innerTy b0
    (Ref _ (DataCon _ _) dn, [_, fnTm]) => do
      fullD <- toFullNames dn
      if classifyDataCon fullD == Just DCMkIO then lowerExecMode m cb fc trusted lenv fnTm innerTy b0
        else lowerExecFallback m cb fc lenv tm innerTy b0
    (Ref rfc Func fn, args) => do
      st0 <- get LSt; fullN <- toFullNames fn
      let callFc = pickCallFc st0 fc rfc
      case classifyKnownFn fullN of
        Just (FnControl ctrl) => case (ctrl, args) of
          (CtrlPrimUnwrap, [_, fnTm])   => lowerExecMode m cb callFc trusted lenv fnTm innerTy b0
          (CtrlIOLift, as@(_ :: _))      => case reverse as of (fnTm :: _) => lowerExecMode m cb callFc trusted lenv fnTm innerTy b0; [] => fallback
          (CtrlIOPure, [_, xTm])         => lowerExecPure m cb callFc trusted lenv xTm innerTy b0
          (CtrlIOBind, [t0, t1, act, k]) => doBind callFc fullN [t0, t1] act k
          (CtrlIOSeq, [_, _, _, act, delayK]) =>
            bindL (lowerExecMode ExecVal cb callFc False lenv act TUnit b0) $ \(_, b1) =>
              lowerExecMode m cb callFc trusted lenv (unwrapLazy callFc delayK) innerTy b1
          (CtrlIOMap, [t0, t1, fTm, actTm]) =>
            runActWithArg callFc fullN [t0, t1, fTm] actTm $ \xUid, aTy, aClosed, b1 =>
              bindL (closMaskFor aTy aClosed) $ \aMask =>
                let env' = LCons {x = MN (known Kx) 0} (VRuntime xUid aTy aMask) lenv
                in lowerExecPure m cb callFc trusted env' (App callFc (weaken fTm) (Local callFc Nothing 0 First)) innerTy b1
          (CtrlIOIgnore, [mT, dT, aT, actTm]) =>
            runActWithArg callFc fullN [mT, dT, aT] actTm $ \_, _, _, b1 => ok (finishExec m (emitConst CUnit b1))
          (CtrlIfThenElse, [_, c, t, f]) => execIf callFc c t f
          (CtrlIfThenElse, [c, t, f])    => execIf callFc c t f
          _ => fallback
        Just (FnHook hook) =>
          if isDirectPrimIOHook hook
            then map (finishExec m) <$> lowerExternalHook cb (if hookUsesRefFc hook then rfc else callFc) hook fullN (args ++ [PrimVal callFc WorldVal]) lenv innerTy b0
            else fallback
        Just (FnDecEq _) => fallback
        Nothing => do
          defs <- get Ctxt
          Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => fallback
          case gdef.definition of
            Builtin Crash => case m of ExecTail => lowerCrashTail cb callFc lenv args b0; ExecVal => fallback
            PMDef _ pmArgs _ =>
              let ar = length pmArgs in
              if length args == ar then do
                if isJust !(checkUntrustedPremise fullN callFc gdef args lenv) then fallback
                  else bindL (partitionCallArgs callFc ar gdef.type args lenv) $ \(sArgs, rtTerms, retT) =>
                       if !(isIOType retT)
                         then bindL (cb.cbEnsureFnIO callFc fullN sArgs) $ \fnInfo =>
                              bindL (lowerRtArgList cb callFc lenv rtTerms b0) $ \(aUids, b1) =>
                                case m of
                                  ExecTail =>
                                    if fnInfo.retTy == innerTy
                                      then ok (OpTailCall, aUids, ArgCall fnInfo.fnIdx fnInfo.mangledName, b1)
                                      else let (rUid, b2) = emitCall fnInfo.fnIdx fnInfo.mangledName fnInfo.retTy aUids b1 in
                                           map (finishExec ExecTail) <$> coerceUnionVal callFc rUid fnInfo.retTy innerTy b2
                                  ExecVal =>
                                    let (rUid, b2) = emitCall fnInfo.fnIdx fnInfo.mangledName fnInfo.retTy aUids b1
                                    in coerceUnionVal callFc rUid fnInfo.retTy innerTy b2
                         else fallback
              else if S (length args) == ar then
                lowerExecPure m cb callFc trusted lenv (App callFc tm (PrimVal callFc WorldVal)) innerTy b0
              else if length args > ar then
                let (callArgs, extraArgs) = splitAt ar args in
                bindL (partitionCallArgs callFc ar gdef.type callArgs lenv) $ \(_, rtTerms, _) =>
                  if isNil rtTerms then
                    case !(tryUnfoldStaticApp callFc fullN callArgs lenv) of
                      Just unfolded => lowerExecMode m cb callFc trusted lenv (foldl (\acc, a => App callFc acc a) (weakenClosed lenv unfolded) extraArgs) innerTy b0
                      Nothing       => fallback
                  else fallback
              else fallback
            _ => fallback
    _ => fallback
    where
      fallback : Core (Either FrontErr (ExecOut m))
      fallback = lowerExecFallback m cb fc lenv tm innerTy b0

      execIf : FC -> Term vars -> Term vars -> Term vars -> Core (Either FrontErr (ExecOut m))
      execIf ifc c t f = case m of ExecTail => lowerIfThenElse cb ifc c t f lenv (TargetIOReturn innerTy) b0; ExecVal => fallback

      runActWithArg : FC -> Name -> List (Term vars) -> Term vars ->
                      (UOpId -> Ty -> ClosedTerm -> FnBuilder -> Core (Either FrontErr (ExecOut m))) -> Core (Either FrontErr (ExecOut m))
      runActWithArg bfc fnN preArgs actTm k = do
        Just aClosed <- bindActArgTy fnN (length preArgs) preArgs lenv | Nothing => fallback
        bindL (lowerTypeTerm bfc aClosed) $ \aTy =>
          bindL (lowerExecMode ExecVal cb bfc False lenv actTm aTy b0) $ \(xUid, b1) => k xUid aTy aClosed b1

      doBind : FC -> Name -> List (Term vars) -> Term vars -> Term vars -> Core (Either FrontErr (ExecOut m))
      doBind bfc fnN tyArgs actTm kTm =
        runActWithArg bfc fnN tyArgs actTm $ \xUid, aTy, aClosed, b1 =>
          bindL (closMaskFor aTy aClosed) $ \aMask =>
            let env' = LCons {x = MN (known Kx) 0} (VRuntime xUid aTy aMask) lenv
            in lowerExecMode m cb bfc trusted env' (App bfc (weaken kTm) (Local bfc Nothing 0 First)) innerTy b1

  public export
  lowerExecIO : LowerCallbacks -> FC -> LocalEnv vars -> Term vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
  lowerExecIO cb fc lenv tm innerTy b0 = lowerExecMode ExecVal cb fc False lenv tm innerTy b0

  lowerShortCircuitBool : LowerCallbacks -> FC -> Bool -> Term vars -> Term vars -> LocalEnv vars ->
                          LowerTarget -> FnBuilder -> LowerM (Op, List UOpId, ArgPayload, FnBuilder)
  lowerShortCircuitBool cb fc isAnd lhsTm rhsTm lenv tgt b0 =
    bindL (lowerExpr cb fc lenv lhsTm TBool b0) $ \(lUid, b1) =>
      let (_, _, b2)         = enterSubRegion RgnSwitchArm [] b1
          (shortVal, b3)     = emitConst (CBool (not isAnd)) b2
          (sOp, sSrcs, sArg) = terminateWith tgt shortVal
          (shortArm, b4)     = finishSubRegion sOp sSrcs sArg b3
          (_, _, b5)         = enterSubRegion RgnSwitchArm [] b4
      in bindL (lowerTail cb fc False lenv (unwrapLazy fc rhsTm) tgt b5) $ \(rOp, rSrcs, rArg, b6) =>
           let (rhsArm, b7) = finishSubRegion rOp rSrcs rArg b6
               (tArm, fArm) = if isAnd then (rhsArm, shortArm) else (shortArm, rhsArm)
           in ok (OpSwitch, [lUid], ArgSwitch [(1, tArm)] fArm, b7)

  lowerIfThenElse : LowerCallbacks -> FC -> Term vars -> Term vars -> Term vars -> LocalEnv vars ->
                    LowerTarget -> FnBuilder -> LowerM (Op, List UOpId, ArgPayload, FnBuilder)
  lowerIfThenElse cb fc condTm tTm fTm lenv tgt b0 =
    bindL (lowerExpr cb fc lenv condTm TBool b0) $ \(cUid, b1) =>
      let (_, _, b2) = enterSubRegion RgnSwitchArm [] b1 in
      bindL (lowerTail cb fc False lenv (unwrapLazy fc tTm) tgt b2) $ \(tOp, tS, tA, b3) =>
        let (tArm, b4) = finishSubRegion tOp tS tA b3
            (_, _, b5) = enterSubRegion RgnSwitchArm [] b4
        in bindL (lowerTail cb fc False lenv (unwrapLazy fc fTm) tgt b5) $ \(fOp, fS, fA, b6) =>
             let (fArm, b7) = finishSubRegion fOp fS fA b6
             in ok (OpSwitch, [cUid], ArgSwitch [(1, tArm)] fArm, b7)

  public export
  lowerTail : LowerCallbacks -> FC -> Bool -> LocalEnv vars -> Term vars -> LowerTarget ->
              FnBuilder -> LowerM (Op, List UOpId, ArgPayload, FnBuilder)
  lowerTail cb fc trusted lenv tm (TargetIOReturn innerTy) b0 =
    lowerExecMode ExecTail cb fc trusted lenv tm innerTy b0
  lowerTail cb fc trusted lenv (Bind _ _ (Let _ rig val ty) sc) tgt b0 =
    bindL (bindLocalArg cb fc lenv rig val ty b0) $ \(lv, b1) =>
      lowerTail cb fc trusted (LCons lv lenv) sc tgt b1
  lowerTail cb fc trusted lenv (Bind _ _ (PLet _ rig val ty) sc) tgt b0 =
    bindL (bindLocalArg cb fc lenv rig val ty b0) $ \(lv, b1) =>
      lowerTail cb fc trusted (LCons lv lenv) sc tgt b1
  lowerTail _ fc _ _ (Erased _ Impossible) _ b0 = do
    st <- get LSt
    ok (OpCrash, [], ArgCrash CrashPremiseFalse (crashLoc st fc), b0)
  lowerTail cb fc trusted lenv tm tgt b0 = case unwindApp tm of
    (Bind _ _ (Lam _ rig _ domTy) sc, a :: as) =>
      let restTm = foldl (\acc, x => App fc acc x) sc (map weaken as) in
      bindL (bindLocalArg cb fc lenv rig a domTy b0) $ \(lv, b1) =>
        lowerTail cb fc trusted (LCons lv lenv) restTm tgt b1
    (Local _ _ idx p, args) => case lookupLocal idx lenv p of
      VStaticCap capTm capVals =>
        peelCapLams lenv (weakenClosed lenv capTm) capVals args $ \extEnv, bodyTm, wArgs =>
          lowerTail cb fc trusted extEnv (foldl (\acc, a => App fc acc a) bodyTm wArgs) tgt b0
      _ => fallbackExpr
    (Ref _ (DataCon _ _) dn, [_, valTm, _]) => do
      fullD <- toFullNames dn
      if classifyDataCon fullD == Just DCMkIORes then lowerTail cb fc trusted lenv valTm tgt b0 else fallbackExpr
    (Ref rfc Func fn, args) => do
      st0 <- get LSt; fullN <- toFullNames fn
      let callFc = pickCallFc st0 fc rfc
      case classifyKnownFn fullN of
        Just (FnControl CtrlAnd)        => case args of [a, b]       => lowerShortCircuitBool cb callFc True a b lenv tgt b0; _ => fallbackExpr
        Just (FnControl CtrlOr)         => case args of [a, b]       => lowerShortCircuitBool cb callFc False a b lenv tgt b0; _ => fallbackExpr
        Just (FnControl CtrlIfThenElse) => case args of [_, c, t, f] => lowerIfThenElse cb callFc c t f lenv tgt b0
                                                        [c, t, f]    => lowerIfThenElse cb callFc c t f lenv tgt b0; _ => fallbackExpr
        Just (FnHook HookRefuseEscape)  => checkVoidEscape callFc
        Just (FnHook _)                 => fallbackExpr
        Just (FnDecEq _)                => fallbackExpr
        _ => do
          defs <- get Ctxt
          Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => fallbackExpr
          case gdef.definition of
            Builtin Crash     => lowerCrashTail cb callFc lenv args b0
            Builtin BelieveMe => checkVoidEscape callFc
            PMDef _ pmArgs _  => handlePmDef callFc fullN gdef pmArgs args
            _                 => fallbackExpr
    _ => fallbackExpr
    where
      fallbackExpr : Core (Either FrontErr (Op, List UOpId, ArgPayload, FnBuilder))
      fallbackExpr =
        bindL (lowerExpr cb fc lenv tm (targetTy tgt) b0) $ \(vUid, b1) =>
          let (op, srcs, arg) = terminateWith tgt vUid in ok (op, srcs, arg, b1)

      checkVoidEscape : FC -> Core (Either FrontErr (Op, List UOpId, ArgPayload, FnBuilder))
      checkVoidEscape callFc = do
        st <- get LSt
        if isUserSite st.userMods st.inUserCode callFc
          then fallbackExpr
          else bindL (isVoidTarget tgt) $ \isVoid =>
               if isVoid then ok (OpCrash, [], ArgCrash CrashPremiseFalse (fcToLoc callFc), b0)
               else fallbackExpr

      handlePmDef : FC -> Name -> GlobalDef -> Scope -> List (Term vars) ->
                    Core (Either FrontErr (Op, List UOpId, ArgPayload, FnBuilder))
      handlePmDef callFc fullN gdef pmArgs args =
        let ar = length pmArgs in
        if length args > ar
          then
            let (callArgs, extraArgs) = splitAt ar args in
            bindL (partitionCallArgs callFc ar gdef.type callArgs lenv) $ \(_, rtTerms, _) =>
              if isNil rtTerms
                then case !(tryUnfoldStaticApp callFc fullN callArgs lenv) of
                       Just unfolded => lowerTail cb callFc trusted lenv (foldl (\acc, a => App callFc acc a) (weakenClosed lenv unfolded) extraArgs) tgt b0
                       Nothing       => fallbackExpr
                else fallbackExpr
          else case tgt of
            TargetReturn retTy =>
              if length args == ar
                then do
                  untrustedRw <- isJust <$> checkUntrustedPremise fullN callFc gdef args lenv
                  if untrustedRw
                    then fallbackExpr
                    else
                      bindL (partitionCallArgs callFc ar gdef.type args lenv) $ \(sArgs, rtTerms, _) =>
                        bindL (cb.cbEnsureFn callFc fullN sArgs) $ \fnInfo =>
                        bindL (lowerRtArgList cb callFc lenv rtTerms b0) $ \(aUids, b1) =>
                          if fnInfo.retTy == retTy
                            then ok (OpTailCall, aUids, ArgCall fnInfo.fnIdx fnInfo.mangledName, b1)
                            else let (rUid, b2) = emitCall fnInfo.fnIdx fnInfo.mangledName fnInfo.retTy aUids b1 in
                                 bindL (coerceUnionVal callFc rUid fnInfo.retTy retTy b2) $ \(cUid, b3) =>
                                   let (op, srcs, arg) = terminateWith tgt cUid in ok (op, srcs, arg, b3)
                else fallbackExpr
            _ => fallbackExpr
