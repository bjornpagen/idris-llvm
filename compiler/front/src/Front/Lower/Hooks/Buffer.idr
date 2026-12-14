-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Buffer runtime hook lowering (allocation, bounds-checked scalar/string/file ops).
module Front.Lower.Hooks.Buffer

import Core.FC
import Core.TT.Term
import Data.List
import Data.Vect
import Front.Builder
import Front.Diag
import Front.Lower.Env
import Front.Lower.Hooks.Util
import Front.Lower.State
import Front.Prims.Arith
import Front.Prims.Hooks
import Front.Prims.Types
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

export
bufCheckRange : CtorInfo -> Loc -> UOpId -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, UOpId, FnBuilder)
bufCheckRange ci loc bu off len b0 = do
  (raw, b1) <- emitField loc ci 0 bu b0
  (sz, b2)  <- emitField loc ci 1 bu b1
  (okO, b3) <- emitGuardVal GuardInRange CrashByteRangeOutsideBuffer loc off [len, sz] b2
  Right (raw, okO, b3)

bufCheckFixed : CtorInfo -> Loc -> UOpId -> UOpId -> Integer -> FnBuilder -> Either FrontErr (UOpId, UOpId, FnBuilder)
bufCheckFixed ci loc bu off nBytes b0 =
  let (cnt, b1) = emitConst (CBits W64 Signed nBytes) b0
  in bufCheckRange ci loc bu off cnt b1

public export
lowerBufHook : LowerCallbacks -> FC -> BufHook -> List (Term vars) ->
               LocalEnv vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerBufHook cb fc hook args lenv expTy b0 =
  bindL ensureBufCtor $ \ci => do
    st <- get LSt
    let loc = crashLoc st fc
        bt  = TSum ci.ctorSum
    case (hook, args) of
      (BufSize, bTm :: _) =>
        bindL (cb.cbLowerExpr fc lenv bTm bt b0) $ \(bUid, b1) =>
          pure (emitField loc ci 1 bUid b1)
      (BufNew, szTm :: rest) =>
        lowerWithIOVect cb fc lenv [(szTm, ti64)] (not (isNil rest)) expTy
          (\[s], b => do
            (raw, ba) <- emitAllocStmt loc s TBuffer b
            emitCon loc ci [raw, s] ba) b0
      (BufGet k, bTm :: oTm :: rest) =>
        let rawTy = case k of BSByte => TInt W8 Unsigned; _ => bufScalarTy k in
        lowerWithIOVect cb fc lenv [(bTm, bt), (oTm, ti64)] (not (isNil rest)) expTy
          (\[bu, off], b => do
            (raw, okO, ba) <- bufCheckFixed ci loc bu off (cast (bufScalarBytes k)) b
            (val, bb) <- emitLoadBytes loc rawTy raw okO ba
            case k of BSByte => emitIntConvert loc W64 Signed val bb; _ => Right (val, bb)) b0
      (BufSet k, bTm :: oTm :: vTm :: rest) =>
        lowerWithIOVect cb fc lenv [(bTm, bt), (oTm, ti64), (vTm, bufScalarTy k)] (not (isNil rest)) expTy
          (\[bu, off, vu], b => do
            (raw, okO, ba) <- bufCheckFixed ci loc bu off (cast (bufScalarBytes k)) b
            (stV, bb) <- case k of BSByte => emitIntConvert loc W8 Unsigned vu ba; _ => Right (vu, ba)
            emitStoreBytes loc raw okO stV bb) b0
      (BufCopy, sTm :: soTm :: lenTm :: dTm :: doTm :: rest) =>
        lowerWithIOVect cb fc lenv [(sTm, bt), (soTm, ti64), (lenTm, ti64), (dTm, bt), (doTm, ti64)] (not (isNil rest)) expTy
          (\[su, so, ln, du, dOff], b => do
            (sRaw, okSo, ba) <- bufCheckRange ci loc su so ln b
            (dRaw, okDo, bb) <- bufCheckRange ci loc du dOff ln ba
            emitBuiltin loc SymIoBufferCopy [sRaw, okSo, ln, dRaw, okDo] bb) b0
      (BufSetString, bTm :: oTm :: sTm :: rest) =>
        lowerWithIOVect cb fc lenv [(bTm, bt), (oTm, ti64), (sTm, TStr)] (not (isNil rest)) expTy
          (\[bu, off, su], b => do
            (blen, ba) <- emitBuiltin loc SymStrBytesLength [su] b
            (raw, okO, bb) <- bufCheckRange ci loc bu off blen ba
            emitBuiltin loc SymIoBufferSetString [raw, okO, su] bb) b0
      (BufGetString, bTm :: oTm :: lTm :: rest) =>
        lowerWithIOVect cb fc lenv [(bTm, bt), (oTm, ti64), (lTm, ti64)] (not (isNil rest)) expTy
          (\[bu, off, ln], b => do
            (raw, okO, ba) <- bufCheckRange ci loc bu off ln b
            emitBuiltin loc SymIoBufferGetString [raw, okO, ln] ba) b0
      (BufFileIO sym, hTm :: bTm :: oTm :: mTm :: rest) =>
        lowerWithIOVect cb fc lenv [(hTm, ti64), (bTm, bt), (oTm, ti64), (mTm, ti64)] (not (isNil rest)) expTy
          (\[hu, bu, off, mu], b => do
            (raw, okO, ba) <- bufCheckRange ci loc bu off mu b
            emitBuiltin loc sym [hu, raw, okO, mu] ba) b0
      _ => failE (refuse RefPrimitive fc "buffer primitive received unexpected arity" "use Data.Buffer")
