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
import Front.Lower.Hooks.Strings
import Front.Lower.State
import Front.Prims.Hooks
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

mutual
  lowerShortCircuitBool : LowerCallbacks -> FC -> Bool -> Term vars -> Term vars -> LocalEnv vars ->
                          LowerTarget -> FnBuilder -> LowerM (Op, List UOpId, ArgPayload, FnBuilder)
  lowerShortCircuitBool cb fc isAnd lhsTm rhsTm lenv tgt b0 =
    bindL (lowerExpr cb fc lenv lhsTm TBool b0) $ \(lUid, b1) =>
      let rhsExpr = case rhsTm of TDelay _ _ _ inner => inner; other => TForce fc LLazy other
          (_, _, b2)         = enterSubRegion RgnSwitchArm [] b1
          (shortVal, b3)     = emitConst (CBool (not isAnd)) b2
          (sOp, sSrcs, sArg) = terminateWith tgt shortVal
          (shortArm, b4)     = finishSubRegion sOp sSrcs sArg b3
          (_, _, b5)         = enterSubRegion RgnSwitchArm [] b4
      in bindL (lowerTail cb fc False lenv rhsExpr tgt b5) $ \(rOp, rSrcs, rArg, b6) =>
           let (rhsArm, b7) = finishSubRegion rOp rSrcs rArg b6
               (tArm, fArm) = if isAnd then (rhsArm, shortArm) else (shortArm, rhsArm)
           in ok (OpSwitch, [lUid], ArgSwitch [(1, tArm)] fArm, b7)

  public export
  lowerTail : LowerCallbacks -> FC -> Bool -> LocalEnv vars -> Term vars -> LowerTarget ->
              FnBuilder -> LowerM (Op, List UOpId, ArgPayload, FnBuilder)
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
    (Ref rfc Func fn, args) => do
      st0 <- get LSt
      let callFc = if rfc == EmptyFC || (isUserFC st0.userMods fc && not (isUserFC st0.userMods rfc)) then fc else rfc
      fullN <- toFullNames fn
      case (show fullN, args) of
        ("Prelude.Basics.&&", [a, b]) => lowerShortCircuitBool cb callFc True a b lenv tgt b0
        ("Prelude.Basics.||", [a, b]) => lowerShortCircuitBool cb callFc False a b lenv tgt b0
        _ => do
          defs <- get Ctxt
          Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => fallbackExpr
          case gdef.definition of
            Builtin Crash => case reverse args of
              (msgTm :: _) => bindL (lowerExpr cb callFc lenv msgTm TStr b0) $ \(mUid, b1) =>
                                ok (OpCrash, [mUid], ArgCrash CrashUserMessage (fcToLoc callFc), b1)
              []           => ok (OpCrash, [], ArgCrash CrashUserMessage (fcToLoc callFc), b0)
            Builtin BelieveMe => checkVoidEscape callFc
            PMDef _ pmArgs _ => case classifyExternalName fullN of
              Just HookRefuseEscape => checkVoidEscape callFc
              Just _                => fallbackExpr
              Nothing               => handlePmDef callFc fullN gdef pmArgs args
            _ => fallbackExpr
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
                then do
                  let staticApp = foldl (\acc, a => App callFc acc (substStaticEnv lenv a)) (Ref callFc Func fullN) callArgs
                  unfolded <- normaliseFullTerm staticApp
                  let progressed = case fst (unwindApp unfolded) of Ref _ Func n' => n' /= fullN; _ => True
                  if progressed
                    then lowerTail cb callFc trusted lenv (foldl (\acc, a => App callFc acc a) (weakenClosed lenv unfolded) extraArgs) tgt b0
                    else fallbackExpr
                else fallbackExpr
          else case tgt of
            TargetReturn retTy =>
              if length args == ar && not (isNatDecEqName fullN)
                then do
                  untrustedRw <- checkUntrustedPremise (show fullN) callFc gdef args lenv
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
