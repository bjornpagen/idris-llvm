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
import Front.Lower.Audit
import Front.Lower.FnSig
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

emitIsNullHandle : FC -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitIsNullHandle fc hU b0 = do
  let (nh, b1) = emitConst (CBits W64 Signed (-1)) b0
  (eq, b2) <- emitPrimAlu (fcToLoc fc) AluEq TBool [hU, nh] b1
  boolToInt64 (fcToLoc fc) eq b2

withElemIOVect : {0 n : Nat} -> LowerCallbacks -> FC -> Term vars -> List (Term vars) -> LocalEnv vars -> Ty ->
                 (Ty -> Vect n (Term vars, Ty)) -> (Ty -> Vect n UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)) ->
                 FnBuilder -> LowerM (UOpId, FnBuilder)
withElemIOVect cb fc tyTm rest lenv expTy mkArgs emitBody b0 =
  bindL (lowerTypeTerm fc (substStaticEnv lenv tyTm)) $ \elTy =>
    lowerWithIOVect cb fc lenv (mkArgs elTy) rest expTy (emitBody elTy) b0

lowerArrayMut : (UOpId -> ArrayAccess) -> LowerCallbacks -> FC ->
                Term vars -> Term vars -> Term vars -> Term vars -> List (Term vars) ->
                LocalEnv vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerArrayMut op cb fc tyTm arrTm idxTm valTm rest lenv expTy b0 = do
  st <- get LSt; let loc = crashLoc st fc
  withElemIOVect cb fc tyTm rest lenv expTy (\elTy => [(arrTm, TIOArray elTy), (idxTm, ti64), (valTm, elTy)])
    (\_, [au, iu, vu], b => emitArrayAccess loc au iu (op vu) b) b0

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
  let argTys = map fst (builtinExtSym bs).params in
  case supplied argTys args of
    PartialArgs _ => lowerPartialApp cb fc Func fullN (length argTys) args lenv expTy b0
    Saturated xs rest _ _ =>
      if isIO
        then lowerWithIOVect cb fc lenv xs rest expTy
               (emitBuiltin (fcToLoc fc) bs . toList) b0
        else case rest of
          [] => bindL (lowerExprListH cb fc lenv (toList xs) b0) $ \(us, b1) =>
                  pure (emitBuiltin (fcToLoc fc) bs us b1)
          _ => failE (refuse RefType fc ("extra operands for " ++ show fullN)
                        "call the primitive at its declared arity")

exitCall : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
exitCall loc code b = do
  (okC, b1) <- emitGuardVal GuardFitsByte CrashExitStatusOutOfRange loc code [] b
  (u8, b2) <- emitCast loc CastTrunc (TInt W8 Unsigned) okC b1
  emitBuiltin loc SymExit [u8] b2

exitBody : Loc -> UOpId -> FnBuilder -> Either FrontErr RegionEnd
exitBody loc code b = (\(_, ended) => (CrashAt CrashPremiseFalse loc, ended)) <$> exitCall loc code b

total
0 exitContinuation : (loc : Loc) -> (code, value : UOpId) -> (b, ended : FnBuilder) ->
                     (0 ran : exitCall loc code b = Right (value, ended)) ->
                     exitBody loc code b = Right (CrashAt CrashPremiseFalse loc, ended)
exitContinuation loc code value b ended ran = rewrite ran in Refl

-- Only the exit primitive lacks a returning edge. The status is a strict
-- input to action creation. The status check and exit await the World.
exitAction : LowerCallbacks -> FC -> LocalEnv vars -> Term vars -> Nat -> FnBuilder ->
             LowerM (UOpId, FnBuilder)
exitAction cb fc env status cid b = do
  st <- get LSt
  Right h <- requireClosHandle fc cid | Left err => failE err
  let loc = crashLoc st fc
      bad = refuse RefType fc "invalid exit action" "supply an Int and a World"
  True <- pure (h.closBinder == RuntimeBinder TUnit Owned) | False => failE bad
  Right (code, paid) <- cb.cbLowerExpr fc env status ti64 b | Left err => failE err
  pure $ do
    ([_, u], body) <- enterLambda loc h [(code, ti64)] paid | _ => Left bad
    exitBody loc u body >>= finishBody loc

public export
lowerExternalHook : LowerCallbacks -> FC -> ExternalHook -> Name -> List (Term vars) ->
                    LocalEnv vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerExternalHook _ fc (HookRefuse k pre suf guid) fullN _ _ _ _ =
  let msg = if suf == "" then pre else pre ++ show fullN ++ suf in
  failE (refuse k fc msg guid)
lowerExternalHook _ fc (HookDeprecated repl) fullN _ _ _ _ =
  failE (refuse RefDeprecated fc (show fullN ++ " is deprecated; use " ++ repl ++ " instead")
           ("replace " ++ show fullN ++ " with " ++ repl))
lowerExternalHook cb fc (HookDirectRt bs) fullN args lenv expTy b0 = lowerRtCall True cb fc fullN bs args lenv expTy b0
lowerExternalHook cb fc (HookPureRt bs)   fullN args lenv expTy b0 = lowerRtCall False cb fc fullN bs args lenv expTy b0
lowerExternalHook _ _ (HookConstStr s)   _ _ _ _ b0 = ok (emitConst (CStr s) b0)
lowerExternalHook _ _ (HookConstI64 n)   _ _ _ _ b0 = ok (emitConst (CBits W64 Signed n) b0)
lowerExternalHook cb fc (HookConstIOI64 n) _ args lenv expTy b0 =
  lowerWithIOVect cb fc lenv [] args expTy (\_, b => Right (emitConst (CBits W64 Signed n) b)) b0
lowerExternalHook cb fc HookNoOpIO         _ args lenv expTy b0 =
  lowerWithIOVect cb fc lenv [] args expTy (\_, b => Right (emitConst CUnit b)) b0
lowerExternalHook cb fc HookDirEntryError fullN args lenv expTy b0 = case args of
  (dir :: rest) => lowerWithIOVect cb fc lenv [(dir, ti64)] rest expTy (\_ => emitBuiltin (fcToLoc fc) SymIoErrno []) b0
  []          => lowerPartialApp cb fc Func fullN 1 [] lenv expTy b0
lowerExternalHook cb fc HookGetChar _ args lenv expTy b0 =
  lowerWithIOVect cb fc lenv [] args expTy
    (\_, b => emitBuiltin (fcToLoc fc) SymIoGetByte [] b >>= uncurry (emitIntToChar (fcToLoc fc))) b0
-- exitWith belongs to its HasIO implementation. Only the final primitive
-- takes an exit status, and execution still requires its World argument.
lowerExternalHook cb fc HookExit fullN [] lenv expTy b0 =
  lowerPartialApp cb fc Func fullN 1 [] lenv expTy b0
lowerExternalHook cb fc HookExit _ [code] lenv (TClosure cid) b0 =
  exitAction cb fc lenv code cid b0
lowerExternalHook cb fc HookExit _ (codeTm :: rest) lenv expTy b0 = do
  st <- get LSt
  lowerWithIOVect cb fc lenv [(codeTm, ti64)] rest expTy
    (\[codeU] => exitCall (crashLoc st fc) codeU) b0
lowerExternalHook cb fc HookOsClockValid _ (clkTm :: rest) lenv expTy b0 =
  lowerWithIOVect cb fc lenv [(clkTm, ti64)] rest expTy
    (\[clkU], b => do
      let (z, ba) = emitConst (CBits W64 Signed 0) b
      (ge, bb) <- emitPrimAlu (fcToLoc fc) AluSLe TBool [z, clkU] ba
      boolToInt64 (fcToLoc fc) ge bb) b0
lowerExternalHook cb fc (HookOsClockPart cp) _ (clkTm :: rest) lenv expTy b0 =
  let resTyAct = case expTy of
                   TClosure cid => bindL (requireClosHandle fc cid) $ \h => ok h.retTy
                   other        => ok other
  in bindL resTyAct $ \resTy =>
     lowerWithIOVect cb fc lenv [(clkTm, ti64)] rest expTy
       (\[clkU], b => do
         let (bil, ba) = emitConst (CBits W64 Signed 1000000000) b
         (v, bb) <- emitPrimAlu (fcToLoc fc) (clockPartAluOp cp) ti64 [clkU, bil] ba
         coerceI64ToExp fc resTy v bb) b0
lowerExternalHook cb fc HookNewArray _ (tyTm :: lenTm :: defTm :: rest) lenv expTy b0 =
  withElemIOVect cb fc tyTm rest lenv expTy (\elTy => [(lenTm, ti64), (defTm, elTy)])
    (\elTy, [l, d] => emitArrayRepeat (fcToLoc fc) elTy l d) b0
lowerExternalHook cb fc HookArrayGet _ (tyTm :: arrTm :: idxTm :: rest) lenv expTy b0 = do
  st <- get LSt; let loc = crashLoc st fc
  withElemIOVect cb fc tyTm rest lenv expTy (\elTy => [(arrTm, TIOArray elTy), (idxTm, ti64)])
    (\_, [au, iu], b => emitArrayAccess loc au iu ReadSlot b) b0
lowerExternalHook cb fc HookArraySet _ (tyTm :: arrTm :: idxTm :: valTm :: rest) lenv expTy b0 =
  lowerArrayMut WriteSlot cb fc tyTm arrTm idxTm valTm rest lenv expTy b0
lowerExternalHook cb fc HookArrayExchange _ (tyTm :: arrTm :: idxTm :: valTm :: rest) lenv expTy b0 =
  lowerArrayMut ExchangeSlot cb fc tyTm arrTm idxTm valTm rest lenv expTy b0
lowerExternalHook cb fc HookArraySwap _ (tyTm :: arrTm :: iTm :: jTm :: rest) lenv expTy b0 = do
  st <- get LSt; let loc = crashLoc st fc
  withElemIOVect cb fc tyTm rest lenv expTy (\elTy => [(arrTm, TIOArray elTy), (iTm, ti64), (jTm, ti64)])
    (\_, [au, iu, ju], b => emitArrayAccess loc au iu (SwapSlots ju) b) b0
lowerExternalHook cb fc HookNewIORef _ (tyTm :: valTm :: rest) lenv expTy b0 =
  withElemIOVect cb fc tyTm rest lenv expTy (\elTy => [(valTm, elTy)])
    (\elTy, [vu], b => emitAllocStmt (fcToLoc fc) vu (TIORef elTy) b) b0
lowerExternalHook cb fc HookReadIORef _ (tyTm :: refTm :: rest) lenv expTy b0 =
  withElemIOVect cb fc tyTm rest lenv expTy (\elTy => [(refTm, TIORef elTy)])
    (\_, [ru], b => emitLoadRef (fcToLoc fc) ru b) b0
lowerExternalHook cb fc HookWriteIORef _ (tyTm :: refTm :: valTm :: rest) lenv expTy b0 =
  withElemIOVect cb fc tyTm rest lenv expTy (\elTy => [(refTm, TIORef elTy), (valTm, elTy)])
    (\_, [ru, vu], b => emitStoreRef (fcToLoc fc) ru vu b) b0
lowerExternalHook cb fc HookHandleNull fullN args lenv expTy b0 = case args of
  (h :: _) => bindL (cb.cbLowerExpr fc lenv h ti64 b0) $ \(u, b1) => pure (emitIsNullHandle fc u b1)
  [] => lowerPartialApp cb fc Func fullN 1 [] lenv expTy b0
lowerExternalHook cb fc HookHandleNullTyped fullN args lenv expTy b0 = case (length args >= 2, reverse args) of
  (True, h :: _) => bindL (cb.cbLowerExpr fc lenv h ti64 b0) $ \(u, b1) => pure (emitIsNullHandle fc u b1)
  _ => lowerPartialApp cb fc Func fullN 2 args lenv expTy b0
lowerExternalHook cb fc HookHandleIdentityTyped fullN args lenv expTy b0 = case (length args >= 2, reverse args) of
  (True, h :: _) => cb.cbLowerExpr fc lenv h ti64 b0; _ => lowerPartialApp cb fc Func fullN 2 args lenv expTy b0
lowerExternalHook cb fc HookHandleGetString fullN args lenv expTy b0 = case args of
  (h :: _) => bindL (cb.cbLowerExpr fc lenv h ti64 b0) $ \(u, b1) => pure (emitBuiltin (fcToLoc fc) SymHandleString [u] b1)
  [] => lowerPartialApp cb fc Func fullN 1 [] lenv expTy b0
lowerExternalHook cb fc HookHandleFree fullN args lenv expTy b0 = case args of
  (h :: rest) => lowerWithIOVect cb fc lenv [(h, ti64)] rest expTy (\[hu], b => emitBuiltin (fcToLoc fc) SymIoHandleFree [hu] b) b0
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
  FinToBig => if length args < 2 then lowerPartialApp cb fc Func fullN 2 args lenv expTy b0
    else case args of
      (_ :: xTm :: _) =>
        if expTy == TUnit
          then bindL (cb.cbLowerExpr fc lenv xTm TBig b0) $ \(_, b1) => ok (emitConst CUnit b1)
          else cb.cbLowerExpr fc lenv xTm TBig b0
      _ => failE (refuse RefPrimitive fc (show fullN ++ " missing Fin argument") "check arguments")
  FinWeaken ar idx => if length args < ar then lowerPartialApp cb fc Func fullN ar args lenv expTy b0
    else maybe (failE (refuse RefPrimitive fc (show fullN ++ " missing Fin argument") "check arguments"))
               (\xTm => cb.cbLowerExpr fc lenv xTm expTy b0) (getAt idx args)
  FinLast => if length args < 1 then lowerPartialApp cb fc Func fullN 1 args lenv expTy b0
    else case args of
      (nTm :: _) => do
        inertN <- inertValue lenv nTm
        let nCl = substStaticEnv lenv nTm
            lowerLastBig : Core (Either FrontErr (UOpId, FnBuilder))
            lowerLastBig =
              bindL (cb.cbLowerExpr fc lenv nTm TBig b0) $ \(u, b1) =>
                if expTy == TBig
                  then ok (u, b1)
                  else bindL (emitFinCoerce fc True Nothing u TBig expTy b1) $ \case
                    Just res => ok res
                    Nothing  => ok (u, b1)
        case (inertN, expTy, evalClosedNat nCl) of
          (True, TUnit, Just _) => ok (emitConst CUnit b0)
          (True, TFin b, Just k) =>
            if k < cast b
              then ok (emitConst (CFin b (cast k)) b0)
              else lowerLastBig
          (True, TInt w Unsigned, Just k) =>
            if maybe False (k <) (finBoundOfTy (TInt w Unsigned))
              then ok (emitConst (CBits w Unsigned k) b0)
              else lowerLastBig
          _ => lowerLastBig
      _ => failE (refuse RefPrimitive fc "Data.Fin.last missing Nat argument" "check arguments")
  FinShift => if length args < 3 then lowerPartialApp cb fc Func fullN 3 args lenv expTy b0
    else case args of
           (_ :: mTm :: fTm :: _) =>
             bindL (cb.cbLowerExpr fc lenv mTm TBig b0) $ \(mU, b1) =>
             bindL (cb.cbLowerExpr fc lenv fTm TBig b1) $ \(fU, b2) =>
             bindL (pure (emitBuiltin (fcToLoc fc) SymBigAdd [mU, fU] b2)) $ \(sumU, b3) =>
               if expTy == TBig
                 then ok (sumU, b3)
                 else bindL (emitFinCoerce fc True Nothing sumU TBig expTy b3) $ \case
                   Just res => ok res
                   Nothing  => ok (sumU, b3)
           _ => failE (refuse RefPrimitive fc "Data.Fin.shift expects Nat and Fin" "check arguments")
  FinFromNat => if length args < 3 then lowerPartialApp cb fc Func fullN 3 args lenv expTy b0
    else case args of
      (xTm :: nTm :: prf :: _) => do
        st <- get LSt
        let isUser = isUserFC st.userMods fc
        trusted <- if not isUser then pure True else isProofTermTrusted (substStaticEnv lenv prf)
        bound <- closedNatBound (substStaticEnv lenv nTm)
        inertX <- inertValue lenv xTm
        let xCl = substStaticEnv lenv xTm
            lowerFromBig : Bool -> Core (Either FrontErr (UOpId, FnBuilder))
            lowerFromBig markCoord =
              bindL (cb.cbLowerExpr fc lenv xTm TBig b0) $ \(u, b1) =>
                let b2 = if markCoord then remember (Coordinate (fcToLoc fc) bound) u b1 else b1 in
                if expTy == TBig
                  then ok (u, b2)
                  else let cause = if markCoord && isJust bound then CrashIndexOutOfBounds else CrashPremiseFalse in
                       bindL (emitFinCoerce {cause} fc True bound u TBig expTy b2) $ \case
                         Just res => ok res
                         Nothing  => ok (u, b2)
        if trusted && inertX
          then case (expTy, evalClosedNat xCl) of
            (TUnit, Just 0) => ok (emitConst CUnit b0)
            (TFin b, Just k) =>
              if k < cast b
                then ok (emitConst (CFin b (cast k)) b0)
                else lowerFromBig False
            (TInt w Unsigned, Just k) =>
              if maybe False (k <) (finBoundOfTy (TInt w Unsigned))
                then ok (emitConst (CBits w Unsigned k) b0)
                else lowerFromBig False
            _ => lowerFromBig False
          else lowerFromBig (not trusted)
      _ => failE (refuse RefPrimitive fc (show fullN ++ " missing Nat argument") "check arguments")
  FinNatToFin => if length args < 2 then lowerPartialApp cb fc Func fullN 2 args lenv expTy b0
    else case (args, expTy) of
      ([xTm, nTm], TSum maySid) =>
        bindL (lookupSumInfo maySid) $ \case
          Just sinfo => case (sinfo.isUnion, sinfo.ctors) of
            (False, [cNothing, cJust]) => case (cNothing.fieldTys, cJust.fieldTys) of
              ([], [finTy]) => do
                mBnd <- closedNatBound (substStaticEnv lenv nTm)
                inertN <- inertValue lenv nTm
                case mBnd of
                  Just bnd =>
                    bindL (cb.cbLowerExpr fc lenv xTm TBig b0) $ \(xU, b1) =>
                    bindL (if inertN then ok b1 else map snd <$> cb.cbLowerExpr fc lenv nTm TBig b1) $ \b2 =>
                    bindL (ensureNatToFinFn fc maySid finTy (Just bnd)) $ \info =>
                      pure (emitCall (fcToLoc fc) info [xU] b2)
                  Nothing =>
                    bindL (cb.cbLowerExpr fc lenv xTm TBig b0) $ \(xU, b1) =>
                    bindL (cb.cbLowerExpr fc lenv nTm TBig b1) $ \(nU, b2) =>
                    bindL (ensureNatToFinFn fc maySid finTy Nothing) $ \info =>
                      pure (emitCall (fcToLoc fc) info [xU, nU] b2)
              _ => failE (refuse RefPrimitive fc "Data.Fin.natToFin expects Maybe (Fin n)" "check return type")
            _ => failE (refuse RefPrimitive fc "Data.Fin.natToFin expects Maybe (Fin n)" "check return type")
          Nothing => failE (refuse RefPrimitive fc "Data.Fin.natToFin missing Maybe layout" "check return type")
      _ => failE (refuse RefPrimitive fc "Data.Fin.natToFin expects Nat and bound" "check arguments")
  FinStrengthen => if length args < 2 then lowerPartialApp cb fc Func fullN 2 args lenv expTy b0
    else case (args, expTy) of
      ([nTm, xTm], TSum maySid) =>
        bindL (lookupSumInfo maySid) $ \case
          Just sinfo => case (sinfo.isUnion, sinfo.ctors) of
            (False, [cNothing, cJust]) => case (cNothing.fieldTys, cJust.fieldTys) of
              ([], [dstFinTy]) => do
                mBnd <- closedNatBound (substStaticEnv lenv nTm)
                inertN <- inertValue lenv nTm
                case mBnd of
                  Just bnd =>
                    let srcTy = finTyForBound (bnd + 1) in
                    bindL (if inertN then ok b0 else map snd <$> cb.cbLowerExpr fc lenv nTm TBig b0) $ \b1 =>
                    bindL (cb.cbLowerExpr fc lenv xTm srcTy b1) $ \(xU, b2) =>
                    bindL (ensureFinStrengthenFn fc maySid srcTy dstFinTy (Just bnd)) $ \info =>
                      pure (emitCall (fcToLoc fc) info [xU] b2)
                  Nothing =>
                    bindL (cb.cbLowerExpr fc lenv nTm TBig b0) $ \(nU, b1) =>
                    bindL (cb.cbLowerExpr fc lenv xTm TBig b1) $ \(xU, b2) =>
                    bindL (ensureFinStrengthenFn fc maySid TBig dstFinTy Nothing) $ \info =>
                      pure (emitCall (fcToLoc fc) info [nU, xU] b2)
              _ => failE (refuse RefPrimitive fc "Data.Fin.strengthen expects Maybe (Fin n)" "check return type")
            _ => failE (refuse RefPrimitive fc "Data.Fin.strengthen expects Maybe (Fin n)" "check return type")
          Nothing => failE (refuse RefPrimitive fc "Data.Fin.strengthen missing Maybe layout" "check return type")
      _ => failE (refuse RefPrimitive fc "Data.Fin.strengthen expects bound and Fin" "check arguments")
lowerExternalHook _ fc _ fullN _ _ _ _ =
  failE (refuse RefPrimitive fc (show fullN ++ " received unexpected arity") "check primitive arguments")
