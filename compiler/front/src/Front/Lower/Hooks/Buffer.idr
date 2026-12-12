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

bufCheckRange : Nat -> Loc -> UOpId -> UOpId -> UOpId -> FnBuilder -> (UOpId, UOpId, FnBuilder)
bufCheckRange bufSid loc bu off len b0 =
  let (raw, b1) = emitField bufSid 0 0 TBuffer bu b0
      (sz, b2)  = emitField bufSid 0 1 ti64 bu b1
      (okO, b3) = emitGuardVal GuardInRange CrashByteRangeOutsideBuffer loc ti64 off [len, sz] b2
  in (raw, okO, b3)

bufCheckFixed : Nat -> Loc -> UOpId -> UOpId -> Integer -> FnBuilder -> (UOpId, UOpId, FnBuilder)
bufCheckFixed bufSid loc bu off nBytes b0 =
  let (cnt, b1) = emitConst (CBits W64 Signed nBytes) b0
  in bufCheckRange bufSid loc bu off cnt b1

public export
lowerBufHook : LowerCallbacks -> FC -> BufHook -> List (Term vars) ->
               LocalEnv vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerBufHook cb fc hook args lenv expTy b0 =
  bindL ensureBufSumId $ \bufSid => do
    st <- get LSt
    let loc = crashLoc st fc
        bt  = TSum bufSid
    case (hook, args) of
      (BufSize, bTm :: _) =>
        bindL (cb.cbLowerExpr fc lenv bTm bt b0) $ \(bUid, b1) =>
          ok (emitField bufSid 0 1 ti64 bUid b1)
      (BufNew, szTm :: rest) =>
        lowerWithIOVect cb fc lenv [(szTm, ti64)] (not (isNil rest)) expTy
          (\[s], b => let (raw, ba) = emitAllocStmt AllocBuffer s TBuffer b in Right (emitCon bufSid 0 [raw, s] ba)) b0
      (BufGet k, bTm :: oTm :: rest) =>
        let rawTy = case k of BSByte => TInt W8 Unsigned; _ => bufScalarTy k in
        lowerWithIOVect cb fc lenv [(bTm, bt), (oTm, ti64)] (not (isNil rest)) expTy
          (\[bu, off], b =>
            let (raw, okO, ba) = bufCheckFixed bufSid loc bu off (cast (bufScalarBytes k)) b
                (val, bb)      = emitLoadIdx LoadUnalignedBytes rawTy raw okO ba
            in Right $ case k of BSByte => emitIntConvert W8 Unsigned W64 Signed val bb; _ => (val, bb)) b0
      (BufSet k, bTm :: oTm :: vTm :: rest) =>
        lowerWithIOVect cb fc lenv [(bTm, bt), (oTm, ti64), (vTm, bufScalarTy k)] (not (isNil rest)) expTy
          (\[bu, off, vu], b =>
            let (raw, okO, ba) = bufCheckFixed bufSid loc bu off (cast (bufScalarBytes k)) b
                (stV, bb) = case k of BSByte => emitIntConvert W64 Signed W8 Unsigned vu ba; _ => (vu, ba)
            in Right (emitStoreIdx StoreUnalignedBytes raw okO stV bb)) b0
      (BufCopy, sTm :: soTm :: lenTm :: dTm :: doTm :: rest) =>
        lowerWithIOVect cb fc lenv [(sTm, bt), (soTm, ti64), (lenTm, ti64), (dTm, bt), (doTm, ti64)] (not (isNil rest)) expTy
          (\[su, so, ln, du, dOff], b =>
            let (sRaw, okSo, ba) = bufCheckRange bufSid loc su so ln b
                (dRaw, okDo, bb) = bufCheckRange bufSid loc du dOff ln ba
            in Right (emitBuiltin SymIoBufferCopy [sRaw, okSo, ln, dRaw, okDo] bb)) b0
      (BufSetString, bTm :: oTm :: sTm :: rest) =>
        lowerWithIOVect cb fc lenv [(bTm, bt), (oTm, ti64), (sTm, TStr)] (not (isNil rest)) expTy
          (\[bu, off, su], b =>
            let (blen, ba)     = emitCoreExt symStrBytesLength [su] b
                (raw, okO, bb) = bufCheckRange bufSid loc bu off blen ba
            in Right (emitBuiltin SymIoBufferSetString [raw, okO, su] bb)) b0
      (BufGetString, bTm :: oTm :: lTm :: rest) =>
        lowerWithIOVect cb fc lenv [(bTm, bt), (oTm, ti64), (lTm, ti64)] (not (isNil rest)) expTy
          (\[bu, off, ln], b =>
            let (raw, okO, ba) = bufCheckRange bufSid loc bu off ln b
            in Right (emitBuiltin SymIoBufferGetString [raw, okO, ln] ba)) b0
      (BufFileIO sym, hTm :: bTm :: oTm :: mTm :: rest) =>
        lowerWithIOVect cb fc lenv [(hTm, ti64), (bTm, bt), (oTm, ti64), (mTm, ti64)] (not (isNil rest)) expTy
          (\[hu, bu, off, mu], b =>
            let (raw, okO, ba) = bufCheckRange bufSid loc bu off mu b
            in Right (emitBuiltin sym [hu, raw, okO, mu] ba)) b0
      _ => failE (refuse RefPrimitive fc "buffer primitive received unexpected arity" "use Data.Buffer")
