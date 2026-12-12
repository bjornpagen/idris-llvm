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
import Data.Vect
import Front.Builder
import Front.Diag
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
      (eq, b2) = emitAluBin AluEq TBool hU nh b1
  in boolToInt64 eq b2

arrCheckedIdx : Loc -> UOpId -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
arrCheckedIdx loc au iu b0 =
  let (lenU, b1) = emitBuiltin SymIoArrayLen [au] b0
  in emitGuardVal GuardInBounds CrashIndexOutOfBounds loc ti64 iu [lenU] b1

withElemIOVect : {0 n : Nat} -> LowerCallbacks -> FC -> Term vars -> Bool -> LocalEnv vars -> Ty ->
                 (Ty -> Vect n (Term vars, Ty)) -> (Ty -> Vect n UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)) ->
                 FnBuilder -> LowerM (UOpId, FnBuilder)
withElemIOVect cb fc tyTm hasW lenv expTy mkArgs emitBody b0 =
  bindL (lowerTypeTerm fc (substStaticEnv lenv tyTm)) $ \elTy =>
    lowerWithIOVect cb fc lenv (mkArgs elTy) hasW expTy (emitBody elTy) b0

lowerArrayMut : (Ty -> UOpId -> UOpId -> UOpId -> FnBuilder -> (UOpId, FnBuilder)) -> LowerCallbacks -> FC ->
                Term vars -> Term vars -> Term vars -> Term vars -> Bool ->
                LocalEnv vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerArrayMut emitOp cb fc tyTm arrTm idxTm valTm hasW lenv expTy b0 = do
  st <- get LSt; let loc = crashLoc st fc
  withElemIOVect cb fc tyTm hasW lenv expTy (\elTy => [(arrTm, TIOArray elTy), (idxTm, ti64), (valTm, elTy)])
    (\elTy, [au, iu, vu], b =>
      let (okI, ba) = arrCheckedIdx loc au iu b
      in Right (emitOp elTy au okI vu ba)) b0

public export
isDirectPrimIOHook : ExternalHook -> Bool
isDirectPrimIOHook h = case h of
  HookDirectRt _ => True; HookGetChar => True; HookExit => True; HookConstIOI64 _ => True; HookNoOpIO => True; HookDirEntryError => True
  HookOsClockValid => True; HookOsClockPart _ => True; HookNewArray => True; HookArrayGet => True
  HookArraySet => True; HookArrayExchange => True; HookArraySwap => True; HookNewIORef => True
  HookReadIORef => True; HookWriteIORef => True; HookHandleFree => True; HookBuf BufSize => False
  HookBuf _ => True; _ => False

lowerRtCall : Bool -> LowerCallbacks -> FC -> Name -> BuiltinSym -> List (Term vars) ->
              LocalEnv vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerRtCall isIO cb fc fullN bs args lenv expTy b0 =
  let argTys = builtinFrontArgTys bs
      n      = length argTys in
  if length args < n then lowerPartialApp cb fc Func fullN n args lenv expTy b0
  else if isIO
    then lowerWithIOList cb fc lenv (zip (take n args) argTys) (length args > n) expTy (emitBuiltin bs) b0
    else bindL (lowerExprListH cb fc lenv (zip (take n args) argTys) b0) $ \(aUids, b1) =>
           ok (emitBuiltin bs aUids b1)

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
  if isUserSite st.userMods st.inUserCode fc || st.inDecEqCore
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
           (actTm :: _) => cb.cbLowerExecIO fc lenv actTm expTy b0
           []           => ok (emitConst CUnit b0)
lowerExternalHook cb fc (HookAssert disp) _ args lenv expTy b0 = do
  st <- get LSt
  if isUserSite st.userMods st.inUserCode fc
    then failE (refuse RefEscapeHatch fc (disp ++ " is forbidden in user code")
           ("prove termination structurally instead of using " ++ disp))
    else case reverse args of (v :: _) => cb.cbLowerExpr fc lenv v expTy b0; [] => ok (emitConst CUnit b0)
lowerExternalHook cb fc (HookDirectRt bs) fullN args lenv expTy b0 = lowerRtCall True cb fc fullN bs args lenv expTy b0
lowerExternalHook cb fc (HookPureRt bs)   fullN args lenv expTy b0 = lowerRtCall False cb fc fullN bs args lenv expTy b0
lowerExternalHook _ _ (HookConstStr s)   _ _ _ _ b0 = ok (emitConst (CStr s) b0)
lowerExternalHook _ _ (HookConstI64 n)   _ _ _ _ b0 = ok (emitConst (CBits W64 Signed n) b0)
lowerExternalHook _ fc (HookConstIOI64 n) _ args _ expTy b0 =
  wrapIOActionVect fc [] (not (isNil args)) expTy (\_, b => Right (emitConst (CBits W64 Signed n) b)) b0
lowerExternalHook _ fc HookNoOpIO         _ args _ expTy b0 =
  wrapIOActionVect fc [] (not (isNil args)) expTy (\_, b => Right (emitConst CUnit b)) b0
lowerExternalHook cb fc HookDirEntryError fullN args lenv expTy b0 = case args of
  (_ :: rest) => wrapIOActionVect fc [] (not (isNil rest)) expTy (\_, b => Right (emitBuiltin SymIoErrno [] b)) b0
  []          => lowerPartialApp cb fc Func fullN 1 [] lenv expTy b0
lowerExternalHook _ fc HookGetChar _ args _ expTy b0 =
  wrapIOActionVect fc [] (not (isNil args)) expTy
    (\_, b => let (bUid, b1) = emitBuiltin SymIoGetByte [] b in Right (emitIntToChar W32 Signed bUid b1)) b0
lowerExternalHook cb fc HookExit _ (codeTm :: rest) lenv expTy b0 =
  lowerWithIOVect cb fc lenv [(codeTm, ti64)] (not (isNil rest)) expTy
    (\[codeU], b =>
      let (okC, b1) = emitGuardVal GuardFitsByte CrashExitStatusOutOfRange (fcToLoc fc) ti64 codeU [] b
          (u8, b2)  = emitCast CastTrunc (TInt W8 Unsigned) okC b1
      in Right (emitCoreExt symExit [u8] b2)) b0
lowerExternalHook cb fc HookExitWith fullN args lenv expTy b0 =
  if length args < 4 then lowerPartialApp cb fc Func fullN 4 args lenv expTy b0
  else case (drop 3 args, expTy) of
    (ecTm :: _, TClosure cid) =>
      bindL (requireClosHandle fc cid) $ \closH => do
      ns <- mkNS ["System"]; ecId <- intern "ExitCode"
      bindL (ensureSum fc (NS ns (UN (Basic ecId))) []) $ \ecSid =>
        let ecTy = TSum ecSid; loc = fcToLoc fc in
        bindL (cb.cbLowerExpr fc lenv ecTm ecTy b0) $ \(ecU, b1) =>
          let (lamR, pIds, b2) = enterSubRegion RgnLambda [(TUnit, Owned), (ecTy, Owned)] b1 in
          case pIds of
            [_, ecP] => pure $ do
              let (tagU, b3) = emitTag ecP b2
                  (_, _, ba0)  = enterSubRegion RgnSwitchArm [] b3
                  (z8, ba1)    = emitConst (CBits W8 Unsigned 0) ba0; (_, ba2) = emitCoreExt symExit [z8] ba1
              (arm0, b4) <- finishSubE (InstUnreachable True, [], ba2)
              let (_, _, bb0)  = enterSubRegion RgnSwitchArm [] b4
                  (codeU, bb1) = emitField ecSid 1 0 ti64 ecP bb0
                  (okC, bb2)   = emitGuardVal GuardFitsByte CrashExitStatusOutOfRange loc ti64 codeU [] bb1
                  (u8, bb3)    = emitCast CastTrunc (TInt W8 Unsigned) okC bb2; (_, bb4) = emitCoreExt symExit [u8] bb3
              (arm1, b5) <- finishSubE (InstUnreachable True, [], bb4)
              let (_, _, bd0)  = enterSubRegion RgnSwitchArm [] b5
              (defR, b6) <- finishSubE (InstCrash CrashNoClauseMatched loc, [], bd0)
              (_, b7)    <- finishSubE (InstSwitch [(0, arm0), (1, arm1)] defR, [tagU], b6)
              Right (emitLambdaHandle closH lamR [ecU] b7)
            _ => failE (refuse RefUnsupported fc "internal exitWith lambda parameter allocation failed" "report this issue")
    (_ :: _, _) => failE (refuse RefPrimitive fc "System.exitWith requires an IO result type" "call exitWith in IO")
    ([], _)     => failE (refuse RefPrimitive fc "System.exitWith expects ExitCode" "pass an ExitCode")
lowerExternalHook cb fc HookOsClockValid _ (clkTm :: rest) lenv expTy b0 =
  lowerWithIOVect cb fc lenv [(clkTm, ti64)] (not (isNil rest)) expTy
    (\[clkU], b => let (z, ba) = emitConst (CBits W64 Signed 0) b
                       (ge, bb) = emitAluBin AluSLe TBool z clkU ba
                   in Right (boolToInt64 ge bb)) b0
lowerExternalHook cb fc (HookOsClockPart cp) _ (clkTm :: rest) lenv expTy b0 =
  let resTyAct = case expTy of
                   TClosure cid => bindL (requireClosHandle fc cid) $ \h => ok h.retTy
                   other        => ok other
  in bindL resTyAct $ \resTy =>
     lowerWithIOVect cb fc lenv [(clkTm, ti64)] (not (isNil rest)) expTy
       (\[clkU], b => let (bil, ba) = emitConst (CBits W64 Signed 1000000000) b
                          (v, bb)   = emitAluBin (clockPartAluOp cp) ti64 clkU bil ba
                      in coerceI64ToExp fc resTy v bb) b0
lowerExternalHook cb fc HookNewArray _ (tyTm :: lenTm :: defTm :: rest) lenv expTy b0 =
  withElemIOVect cb fc tyTm (not (isNil rest)) lenv expTy (\elTy => [(lenTm, ti64), (defTm, elTy)])
    (\elTy, [l, d], b =>
      let (arr, ba) = emitAllocStmt AllocIOArray l (TIOArray elTy) b
          (rb, rps, bb) = enterSubRegion RgnRangeBody [(ti64, Owned)] ba
      in case rps of
        [idxP] => do
          let (_, bc) = emitStoreIdx StoreRaw arr idxP d bb
              (u, bd) = emitConst CUnit bc
          (_, be) <- finishSubE (InstReturn, [u], bd)
          Right (arr, snd (emitRangeStmt AxisLoop l rb be))
        _ => Left (refuse RefUnsupported fc "internal range body parameter allocation failed" "report this issue")) b0
lowerExternalHook cb fc HookArrayGet _ (tyTm :: arrTm :: idxTm :: rest) lenv expTy b0 = do
  st <- get LSt; let loc = crashLoc st fc
  withElemIOVect cb fc tyTm (not (isNil rest)) lenv expTy (\elTy => [(arrTm, TIOArray elTy), (idxTm, ti64)])
    (\elTy, [au, iu], b => let (okI, ba) = arrCheckedIdx loc au iu b
                           in Right (emitLoadIdx LoadBorrow elTy au okI ba)) b0
lowerExternalHook cb fc HookArraySet _ (tyTm :: arrTm :: idxTm :: valTm :: rest) lenv expTy b0 =
  lowerArrayMut (\_ => emitStoreIdx StoreRaw) cb fc tyTm arrTm idxTm valTm (not (isNil rest)) lenv expTy b0
lowerExternalHook cb fc HookArrayExchange _ (tyTm :: arrTm :: idxTm :: valTm :: rest) lenv expTy b0 =
  lowerArrayMut emitExchangeIdx cb fc tyTm arrTm idxTm valTm (not (isNil rest)) lenv expTy b0
lowerExternalHook cb fc HookArraySwap _ (tyTm :: arrTm :: iTm :: jTm :: rest) lenv expTy b0 = do
  st <- get LSt; let loc = crashLoc st fc
  withElemIOVect cb fc tyTm (not (isNil rest)) lenv expTy (\elTy => [(arrTm, TIOArray elTy), (iTm, ti64), (jTm, ti64)])
    (\elTy, [au, iu, ju], b =>
      let (lenU, ba) = emitBuiltin SymIoArrayLen [au] b
          (okI, bb)  = emitGuardVal GuardInBounds CrashIndexOutOfBounds loc ti64 iu [lenU] ba
          (okJ, bc)  = emitGuardVal GuardInBounds CrashIndexOutOfBounds loc ti64 ju [lenU] bb
          (vi, bd)   = emitLoadIdx LoadBorrow elTy au okI bc
          (vj, be)   = emitLoadIdx LoadBorrow elTy au okJ bd
          (_, bf)    = emitStoreIdx StoreRaw au okI vj be
          (_, bg)    = emitStoreIdx StoreRaw au okJ vi bf
      in Right (au, bg)) b0
lowerExternalHook cb fc HookNewIORef _ (tyTm :: valTm :: rest) lenv expTy b0 =
  withElemIOVect cb fc tyTm (not (isNil rest)) lenv expTy (\elTy => [(valTm, elTy)])
    (\elTy, [vu], b =>
      let (one, ba) = emitConst (CBits W64 Signed 1) b
          (ref, bb) = emitAllocStmt AllocIORef one (TIORef elTy) ba
      in Right (ref, snd (emitStoreRef StoreRaw ref vu bb))) b0
lowerExternalHook cb fc HookReadIORef _ (tyTm :: refTm :: rest) lenv expTy b0 =
  withElemIOVect cb fc tyTm (not (isNil rest)) lenv expTy (\elTy => [(refTm, TIORef elTy)])
    (\elTy, [ru], b => Right (emitLoadRef LoadBorrow elTy ru b)) b0
lowerExternalHook cb fc HookWriteIORef _ (tyTm :: refTm :: valTm :: rest) lenv expTy b0 =
  withElemIOVect cb fc tyTm (not (isNil rest)) lenv expTy (\elTy => [(refTm, TIORef elTy), (valTm, elTy)])
    (\_, [ru, vu], b => Right (emitStoreRef StoreRaw ru vu b)) b0
lowerExternalHook cb fc HookHandleNull fullN args lenv expTy b0 = case args of
  (h :: _) => bindL (cb.cbLowerExpr fc lenv h ti64 b0) $ \(u, b1) => ok (emitIsNullHandle u b1)
  [] => lowerPartialApp cb fc Func fullN 1 [] lenv expTy b0
lowerExternalHook cb fc HookHandleNullTyped fullN args lenv expTy b0 = case (length args >= 2, reverse args) of
  (True, h :: _) => bindL (cb.cbLowerExpr fc lenv h ti64 b0) $ \(u, b1) => ok (emitIsNullHandle u b1)
  _ => lowerPartialApp cb fc Func fullN 2 args lenv expTy b0
lowerExternalHook cb fc HookHandleIdentityTyped fullN args lenv expTy b0 = case (length args >= 2, reverse args) of
  (True, h :: _) => cb.cbLowerExpr fc lenv h ti64 b0; _ => lowerPartialApp cb fc Func fullN 2 args lenv expTy b0
lowerExternalHook cb fc HookHandleGetString fullN args lenv expTy b0 = case args of
  (h :: _) => bindL (cb.cbLowerExpr fc lenv h ti64 b0) $ \(u, b1) => ok (emitBuiltin SymHandleString [u] b1)
  [] => lowerPartialApp cb fc Func fullN 1 [] lenv expTy b0
lowerExternalHook cb fc HookHandleFree fullN args lenv expTy b0 = case args of
  (h :: rest) => lowerWithIOVect cb fc lenv [(h, ti64)] (not (isNil rest)) expTy (\[hu], b => Right (emitBuiltin SymIoHandleFree [hu] b)) b0
  [] => lowerPartialApp cb fc Func fullN 1 [] lenv expTy b0
lowerExternalHook cb fc (HookBuf bh) fullN args lenv expTy b0 =
  let ar = bufHookArity bh in
  if length args < ar then lowerPartialApp cb fc Func fullN ar args lenv expTy b0
  else lowerBufHook cb fc bh args lenv expTy b0
lowerExternalHook cb fc (HookStrNat sh) fullN args lenv expTy b0 =
  let ar = strNatArity sh in
  if length args < ar then lowerPartialApp cb fc Func fullN ar args lenv expTy b0
  else lowerStrNatHook cb fc sh args lenv expTy b0
lowerExternalHook cb fc (HookFin fh) fullN args lenv expTy b0 = case fh of
  FinId ar idx => if length args < ar then lowerPartialApp cb fc Func fullN ar args lenv expTy b0
    else maybe (failE (refuse RefPrimitive fc (show fullN ++ " missing Fin argument") "check arguments"))
               (\xTm => cb.cbLowerExpr fc lenv xTm TBig b0) (getAt idx args)
  FinShift => if length args < 3 then lowerPartialApp cb fc Func fullN 3 args lenv expTy b0
    else case args of
           (_ :: mTm :: fTm :: _) => bindL (cb.cbLowerExpr fc lenv mTm TBig b0) $ \(mU, b1) =>
             bindL (cb.cbLowerExpr fc lenv fTm TBig b1) $ \(fU, b2) => ok (emitCoreExt symBigAdd [mU, fU] b2)
           _ => failE (refuse RefPrimitive fc "Data.Fin.shift expects Nat and Fin" "check arguments")
  FinFromNat => if length args < 3 then lowerPartialApp cb fc Func fullN 3 args lenv expTy b0
    else case args of
      (xTm :: _) => cb.cbLowerExpr fc lenv xTm TBig b0
      [] => failE (refuse RefPrimitive fc (show fullN ++ " missing Nat argument") "check arguments")
lowerExternalHook _ fc _ fullN _ _ _ _ =
  failE (refuse RefPrimitive fc (show fullN ++ " received unexpected arity") "check primitive arguments")
