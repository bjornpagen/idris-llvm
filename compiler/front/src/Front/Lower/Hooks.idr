-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| External runtime hook dispatch (refusals, clocks, IOArray, IORef, handles, buffers, strings, Nat).
module Front.Lower.Hooks

import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.TT.Term
import Data.List
import Data.Maybe
import Front.Builder
import Front.Diag
import Front.Lower.Audit
import Front.Lower.Env
import public Front.Lower.Hooks.Util
import Front.Lower.Hooks.Buffer
import Front.Lower.Hooks.Strings
import Front.Lower.State
import Front.Lower.SumType
import Front.Prims.Arith
import Front.Prims.Hooks
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

emitIsNullHandle : UOpId -> FnBuilder -> (UOpId, FnBuilder)
emitIsNullHandle hU b0 =
  let (nh, b1) = emitConst (CBits W64 Signed (-1)) b0
      (eq, b2) = emitAlu AluEq TBool [hU, nh] b1
  in boolToInt64 eq b2

arrCheckedIdx : Loc -> UOpId -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
arrCheckedIdx loc au iu b0 =
  let (lenU, b1) = emitExtCallNamed "idris_rt_ioarray_len" i64Ty [au] b0
  in emitGuard GuardInBounds CrashIndexOutOfBounds loc i64Ty [iu, lenU] b1

lowerRtCall : Bool -> LowerCallbacks -> FC -> Name -> DirectRtHook -> List (Term vars) ->
              LocalEnv vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerRtCall isIO cb fc fullN rt args lenv expTy b0 =
  let n = length rt.argTys in
  if length args < n then etaHook cb fc fullN n args lenv expTy b0
  else if isIO
    then let hasW = case expTy of TClosure _ => False; _ => length args > n in
         lowerWithIO cb fc lenv (zip (take n args) rt.argTys) hasW expTy
           (\us, b => emitExtCallNamed rt.cSymName rt.retTy us b) b0
    else bindL (lowerExprListH cb fc lenv (zip (take n args) rt.argTys) b0) $ \(aUids, b1) =>
           ok (emitExtCallNamed rt.cSymName rt.retTy aUids b1)

public export
lowerExternalHook : LowerCallbacks -> FC -> ExternalHook -> Name -> List (Term vars) ->
                    LocalEnv vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerExternalHook _ fc (HookRefuse k pre suf guid) fullN _ _ _ _ =
  let msg = if suf == "" then pre else pre ++ show fullN ++ suf in
  failE (refuse k fc msg guid)
lowerExternalHook _ fc (HookDeprecated repl) fullN _ _ _ _ =
  failE (refuse RefDeprecated fc (show fullN ++ " is deprecated; use " ++ repl ++ " instead")
           ("replace " ++ show fullN ++ " with " ++ repl))
lowerExternalHook cb fc HookRefuseEscape fullN args lenv expTy b0 = do
  st <- get LSt
  if isUserSite st.userMods st.inUserCode fc || st.curModName == "Decidable.Equality.Core"
    then failE (refuse RefEscapeHatch fc ("escape hatch " ++ show fullN ++ " is forbidden in the strict subset")
           "remove unchecked casts and linearity overrides")
    else if expTy == TUnit then ok (emitConst CUnit b0)
    else case reverse args of (v :: _) => cb.cbLowerExpr fc lenv v expTy b0; [] => ok (emitConst CUnit b0)
lowerExternalHook cb fc HookUnsafePerformIO _ args lenv expTy b0 = do
  st <- get LSt
  if isUserSite st.userMods st.inUserCode fc
    then failE (refuse RefLibrary fc "PrimIO.unsafePerformIO is forbidden in the strict subset"
           "keep IO actions inside IO instead of escaping with unsafePerformIO")
    else case reverse args of
           (actTm :: _) =>
             bindL (ensureClosId [TUnit] expTy) $ \cid =>
             bindL (cb.cbLowerExpr fc lenv actTm (TClosure cid) b0) $ \(actU, b1) =>
               let (wU, b2) = emitConst CUnit b1 in ok (emitApplyStmt actU [wU] expTy b2)
           [] => ok (emitConst CUnit b0)
lowerExternalHook cb fc (HookAssert disp) _ args lenv expTy b0 = do
  st <- get LSt
  if isUserSite st.userMods st.inUserCode fc
    then failE (refuse RefEscapeHatch fc (disp ++ " is forbidden in user code")
           ("prove termination structurally instead of using " ++ disp))
    else case reverse args of (v :: _) => cb.cbLowerExpr fc lenv v expTy b0; [] => ok (emitConst CUnit b0)
lowerExternalHook cb fc (HookDirectRt rt) fullN args lenv expTy b0 = lowerRtCall True cb fc fullN rt args lenv expTy b0
lowerExternalHook cb fc (HookPureRt rt)   fullN args lenv expTy b0 = lowerRtCall False cb fc fullN rt args lenv expTy b0
lowerExternalHook _ _ (HookConstStr s)   _ _ _ _ b0 = ok (emitConst (CStr s) b0)
lowerExternalHook _ _ (HookConstI64 n)   _ _ _ _ b0 = ok (emitConst (CBits W64 Signed n) b0)
lowerExternalHook _ _ (HookConstIOI64 n) _ args _ expTy b0 =
  wrapIOAction [] (not (isNil args)) expTy (\_, b => emitConst (CBits W64 Signed n) b) b0
lowerExternalHook _ _ HookNoOpIO         _ args _ expTy b0 =
  wrapIOAction [] (not (isNil args)) expTy (\_, b => emitConst CUnit b) b0
lowerExternalHook _ _ HookGetChar _ args _ expTy b0 =
  wrapIOAction [] (not (isNil args)) expTy
    (\_, b => let (bUid, b1) = emitExtPair extIoGetByte (TInt W32 Signed) [] b in emitAlu AluToCharS TChar [bUid] b1) b0
lowerExternalHook cb fc HookExit _ (codeTm :: rest) lenv expTy b0 =
  lowerWithIO cb fc lenv [(codeTm, i64Ty)] (not (isNil rest)) expTy
    (\us, b =>
      let (okC, b1) = emitGuard GuardFitsByte CrashExitStatusOutOfRange (fcToLoc fc) i64Ty [fromMaybe 0 (getAt 0 us)] b
          (u8, b2)  = emitCast CastTrunc (TInt W8 Unsigned) okC b1
      in emitCoreExt symExit [u8] b2) b0
lowerExternalHook cb fc HookExitWith fullN args lenv expTy b0 =
  if length args < 4 then etaHook cb fc fullN 4 args lenv expTy b0
  else case drop 3 args of
    (ecTm :: _) => do
      ns <- mkNS ["System"]
      ecId <- intern "ExitCode"
      bindL (ensureSum fc (NS ns (UN (Basic ecId))) []) $ \ecSid =>
        let ecTy = TSum ecSid; loc = fcToLoc fc in
        bindL (cb.cbLowerExpr fc lenv ecTm ecTy b0) $ \(ecU, b1) => case expTy of
          TClosure cid =>
            let (lamR, pIds, b2) = enterSubRegion RgnLambda [(TUnit, Owned), (ecTy, Owned)] b1
                ecP = fromMaybe ecU (getAt 1 pIds)
                (tagU, b3)   = emitTag ecP b2
                (_, _, ba0)  = enterSubRegion RgnSwitchArm [] b3
                (z8, ba1)    = emitConst (CBits W8 Unsigned 0) ba0
                (_, ba2)     = emitCoreExt symExit [z8] ba1
                (arm0, b4)   = finishSubRegion OpUnreachable [] (ArgUnreachable True) ba2
                (_, _, bb0)  = enterSubRegion RgnSwitchArm [] b4
                (codeU, bb1) = emitField ecSid 1 0 i64Ty ecP bb0
                (okC, bb2)   = emitGuard GuardFitsByte CrashExitStatusOutOfRange loc i64Ty [codeU] bb1
                (u8, bb3)    = emitCast CastTrunc (TInt W8 Unsigned) okC bb2
                (_, bb4)     = emitCoreExt symExit [u8] bb3
                (arm1, b5)   = finishSubRegion OpUnreachable [] (ArgUnreachable True) bb4
                (_, _, bd0)  = enterSubRegion RgnSwitchArm [] b5
                (defR, b6)   = finishSubRegion OpCrash [] (ArgCrash CrashNoClauseMatched loc) bd0
                (_, b7)      = finishSubRegion OpSwitch [tagU] (ArgSwitch [(0, arm0), (1, arm1)] defR) b6
            in ok (emitLambdaStmt cid lamR [ecU] b7)
          _ => failE (refuse RefPrimitive fc "System.exitWith requires an IO result type" "call exitWith in IO")
    [] => failE (refuse RefPrimitive fc "System.exitWith expects ExitCode" "pass an ExitCode")
lowerExternalHook cb fc HookOsClockValid _ (clkTm :: rest) lenv expTy b0 =
  lowerWithIO cb fc lenv [(clkTm, i64Ty)] (not (isNil rest)) expTy
    (\us, b => let (z, ba) = emitConst (CBits W64 Signed 0) b
                   (ge, bb) = emitAlu AluSLe TBool [z, fromMaybe 0 (getAt 0 us)] ba
               in boolToInt64 ge bb) b0
lowerExternalHook cb fc (HookOsClockPart op) _ (clkTm :: rest) lenv expTy b0 =
  let resTyAct = case expTy of
                   TClosure cid => bindL (lookupClosSig cid) $ \ms => ok (maybe TBig snd ms)
                   other        => ok other
  in bindL resTyAct $ \resTy =>
     lowerWithIO cb fc lenv [(clkTm, i64Ty)] (not (isNil rest)) expTy
       (\us, b => let (bil, ba) = emitConst (CBits W64 Signed 1000000000) b
                      (v, bb)   = emitAlu op i64Ty [fromMaybe 0 (getAt 0 us), bil] ba
                  in coerceI64ToExp resTy v bb) b0
lowerExternalHook cb fc HookNewArray _ (tyTm :: lenTm :: defTm :: rest) lenv expTy b0 =
  bindL (lowerTypeTerm fc (substStaticEnv lenv tyTm)) $ \elTy =>
  lowerWithIO cb fc lenv [(lenTm, i64Ty), (defTm, elTy)] (not (isNil rest)) expTy
    (\us, b =>
      let l = fromMaybe 0 (getAt 0 us); d = fromMaybe 0 (getAt 1 us)
          (arr, ba)     = emitAllocStmt AllocIOArray l (TIOArray elTy) b
          (rb, rps, bb) = enterSubRegion RgnRangeBody [(i64Ty, Owned)] ba
          (_, bc)       = emitStoreStmt StoreRaw [arr, fromMaybe l (getAt 0 rps), d] bb
          (u, bd)       = emitConst CUnit bc
          (_, be)       = finishSubRegion OpReturn [u] ArgNone bd
          (_, bf)       = emitRangeStmt AxisLoop l rb be
      in (arr, bf)) b0
lowerExternalHook cb fc HookArrayGet _ (tyTm :: arrTm :: idxTm :: rest) lenv expTy b0 = do
  st <- get LSt; let loc = crashLoc st fc
  bindL (lowerTypeTerm fc (substStaticEnv lenv tyTm)) $ \elTy =>
    lowerWithIO cb fc lenv [(arrTm, TIOArray elTy), (idxTm, i64Ty)] (not (isNil rest)) expTy
      (\us, b => let au = fromMaybe 0 (getAt 0 us); (okI, ba) = arrCheckedIdx loc au (fromMaybe 0 (getAt 1 us)) b
                 in emitLoadStmt LoadBorrow elTy [au, okI] ba) b0
lowerExternalHook cb fc HookArraySet _ (tyTm :: arrTm :: idxTm :: valTm :: rest) lenv expTy b0 = do
  st <- get LSt; let loc = crashLoc st fc
  bindL (lowerTypeTerm fc (substStaticEnv lenv tyTm)) $ \elTy =>
    lowerWithIO cb fc lenv [(arrTm, TIOArray elTy), (idxTm, i64Ty), (valTm, elTy)] (not (isNil rest)) expTy
      (\us, b => let au = fromMaybe 0 (getAt 0 us); (okI, ba) = arrCheckedIdx loc au (fromMaybe 0 (getAt 1 us)) b
                 in emitStoreStmt StoreRaw [au, okI, fromMaybe 0 (getAt 2 us)] ba) b0
lowerExternalHook cb fc HookNewIORef _ (tyTm :: valTm :: rest) lenv expTy b0 =
  bindL (lowerTypeTerm fc (substStaticEnv lenv tyTm)) $ \elTy =>
  lowerWithIO cb fc lenv [(valTm, elTy)] (not (isNil rest)) expTy
    (\us, b => let (one, ba) = emitConst (CBits W64 Signed 1) b
                   (ref, bb) = emitAllocStmt AllocIORef one (TIORef elTy) ba
                   (_, bc)   = emitStoreStmt StoreRaw [ref, fromMaybe 0 (getAt 0 us)] bb
               in (ref, bc)) b0
lowerExternalHook cb fc HookReadIORef _ (tyTm :: refTm :: rest) lenv expTy b0 =
  bindL (lowerTypeTerm fc (substStaticEnv lenv tyTm)) $ \elTy =>
  lowerWithIO cb fc lenv [(refTm, TIORef elTy)] (not (isNil rest)) expTy
    (\us, b => emitLoadStmt LoadBorrow elTy us b) b0
lowerExternalHook cb fc HookWriteIORef _ (tyTm :: refTm :: valTm :: rest) lenv expTy b0 =
  bindL (lowerTypeTerm fc (substStaticEnv lenv tyTm)) $ \elTy =>
  lowerWithIO cb fc lenv [(refTm, TIORef elTy), (valTm, elTy)] (not (isNil rest)) expTy
    (\us, b => emitStoreStmt StoreRaw us b) b0
lowerExternalHook cb fc HookHandleNull fullN (hTm :: _) lenv _ b0 =
  bindL (cb.cbLowerExpr fc lenv hTm i64Ty b0) $ \(hU, b1) => ok (emitIsNullHandle hU b1)
lowerExternalHook cb fc HookHandleNull fullN [] lenv expTy b0 = etaHook cb fc fullN 1 [] lenv expTy b0
lowerExternalHook cb fc HookHandleNullTyped fullN args lenv expTy b0 =
  if length args < 2 then etaHook cb fc fullN 2 args lenv expTy b0
  else case reverse args of
    (hTm :: _) => bindL (cb.cbLowerExpr fc lenv hTm i64Ty b0) $ \(hU, b1) => ok (emitIsNullHandle hU b1)
    []         => etaHook cb fc fullN 2 [] lenv expTy b0
lowerExternalHook cb fc HookHandleIdentityTyped fullN args lenv expTy b0 =
  if length args < 2 then etaHook cb fc fullN 2 args lenv expTy b0
  else case reverse args of
    (hTm :: _) => cb.cbLowerExpr fc lenv hTm i64Ty b0
    []         => ok (emitConst (CBits W64 Signed (-1)) b0)
lowerExternalHook cb fc HookHandleGetString fullN (hTm :: _) lenv _ b0 =
  bindL (cb.cbLowerExpr fc lenv hTm i64Ty b0) $ \(hU, b1) => ok (emitExtCallNamed "idris_rt_handle_string" TStr [hU] b1)
lowerExternalHook cb fc HookHandleGetString fullN [] lenv expTy b0 = etaHook cb fc fullN 1 [] lenv expTy b0
lowerExternalHook cb fc HookHandleFree fullN (hTm :: rest) lenv expTy b0 =
  lowerWithIO cb fc lenv [(hTm, i64Ty)] (not (isNil rest)) expTy
    (\us, b => emitExtCallNamed "idris_rt_io_handle_free" TUnit us b) b0
lowerExternalHook cb fc HookHandleFree fullN [] lenv expTy b0 = etaHook cb fc fullN 1 [] lenv expTy b0
lowerExternalHook cb fc (HookBuf BufSize) fullN [] lenv expTy b0 = etaHook cb fc fullN 1 [] lenv expTy b0
lowerExternalHook cb fc (HookBuf bh) _ args lenv expTy b0 = lowerBufHook cb fc bh args lenv expTy b0
lowerExternalHook cb fc (HookStrNat sh) fullN args lenv expTy b0 =
  let ar = strNatArity sh in
  if length args < ar then etaHook cb fc fullN ar args lenv expTy b0
  else lowerStrNatHook cb fc sh args lenv expTy b0
lowerExternalHook cb fc (HookFin fh) fullN args lenv expTy b0 = case fh of
  FinId ar idx =>
    if length args < ar then etaHook cb fc fullN ar args lenv expTy b0
    else case getAt idx args of
           Just xTm => cb.cbLowerExpr fc lenv xTm TBig b0
           Nothing  => failE (refuse RefPrimitive fc (show fullN ++ " missing Fin argument") "check arguments")
  FinShift =>
    if length args < 3 then etaHook cb fc fullN 3 args lenv expTy b0
    else case args of
           (_ :: mTm :: fTm :: _) =>
             bindL (cb.cbLowerExpr fc lenv mTm TBig b0) $ \(mU, b1) =>
             bindL (cb.cbLowerExpr fc lenv fTm TBig b1) $ \(fU, b2) => ok (emitCoreExt symBigAdd [mU, fU] b2)
           _ => failE (refuse RefPrimitive fc "Data.Fin.shift expects Nat and Fin" "check arguments")
  FinFromNat =>
    if length args < 3 then etaHook cb fc fullN 3 args lenv expTy b0
    else do
      defs <- get Ctxt
      whenJust !(lookupCtxtExact fullN defs.gamma) $ \gdef =>
        ignore $ checkUntrustedPremise (show fullN) fc gdef (take 3 args) lenv
      case args of
        (xTm :: _) => cb.cbLowerExpr fc lenv xTm TBig b0
        []         => failE (refuse RefPrimitive fc (show fullN ++ " missing Nat argument") "check arguments")
lowerExternalHook _ fc _ fullN _ _ _ _ =
  failE (refuse RefPrimitive fc (show fullN ++ " received unexpected arity") "check primitive arguments")
