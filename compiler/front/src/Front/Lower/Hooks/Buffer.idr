-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Buffer runtime hook lowering (allocation, bounds-checked scalar/string/file ops).
module Front.Lower.Hooks.Buffer

import Core.FC
import Core.TT.Term
import Data.List
import Data.Maybe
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
      (sz, b2)  = emitField bufSid 0 1 i64Ty bu b1
      (okO, b3) = emitGuard GuardInRange CrashByteRangeOutsideBuffer loc i64Ty [off, len, sz] b2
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
        at0 = \us => fromMaybe 0 (getAt 0 us)
        at1 = \us => fromMaybe 0 (getAt 1 us)
        at2 = \us => fromMaybe 0 (getAt 2 us)
        at3 = \us => fromMaybe 0 (getAt 3 us)
        at4 = \us => fromMaybe 0 (getAt 4 us)
    case (hook, args) of
      (BufSize, bTm :: _) =>
        bindL (cb.cbLowerExpr fc lenv bTm bt b0) $ \(bUid, b1) =>
          ok (emitField bufSid 0 1 i64Ty bUid b1)
      (BufNew, szTm :: rest) =>
        lowerWithIO cb fc lenv [(szTm, i64Ty)] (not (isNil rest)) expTy
          (\us, b => let s = at0 us; (raw, ba) = emitAllocStmt AllocBuffer s TBuffer b in emitCon bufSid 0 [raw, s] ba) b0
      (BufGet k, bTm :: oTm :: rest) =>
        let rawTy = case k of BSByte => TInt W8 Unsigned; _ => bufScalarTy k in
        lowerWithIO cb fc lenv [(bTm, bt), (oTm, i64Ty)] (not (isNil rest)) expTy
          (\us, b =>
            let (raw, okO, ba) = bufCheckFixed bufSid loc (at0 us) (at1 us) (cast (bufScalarBytes k)) b
                (val, bb)      = emitLoadStmt LoadUnalignedBytes rawTy [raw, okO] ba
            in case k of BSByte => emitIntConvert W8 Unsigned W64 Signed val bb; _ => (val, bb)) b0
      (BufSet k, bTm :: oTm :: vTm :: rest) =>
        lowerWithIO cb fc lenv [(bTm, bt), (oTm, i64Ty), (vTm, bufScalarTy k)] (not (isNil rest)) expTy
          (\us, b =>
            let (raw, okO, ba) = bufCheckFixed bufSid loc (at0 us) (at1 us) (cast (bufScalarBytes k)) b
                vu = at2 us
                (stV, bb) = case k of BSByte => emitIntConvert W64 Signed W8 Unsigned vu ba; _ => (vu, ba)
            in emitStoreStmt StoreUnalignedBytes [raw, okO, stV] bb) b0
      (BufCopy, sTm :: soTm :: lenTm :: dTm :: doTm :: rest) =>
        lowerWithIO cb fc lenv [(sTm, bt), (soTm, i64Ty), (lenTm, i64Ty), (dTm, bt), (doTm, i64Ty)] (not (isNil rest)) expTy
          (\us, b =>
            let ln = at2 us
                (sRaw, okSo, ba) = bufCheckRange bufSid loc (at0 us) (at1 us) ln b
                (dRaw, okDo, bb) = bufCheckRange bufSid loc (at3 us) (at4 us) ln ba
            in emitExtCallNamed "idris_rt_io_buffer_copy" TUnit [sRaw, okSo, ln, dRaw, okDo] bb) b0
      (BufSetString, bTm :: oTm :: sTm :: rest) =>
        lowerWithIO cb fc lenv [(bTm, bt), (oTm, i64Ty), (sTm, TStr)] (not (isNil rest)) expTy
          (\us, b =>
            let su = at2 us
                (blen, ba)     = emitCoreExt symStrBytesLength [su] b
                (raw, okO, bb) = bufCheckRange bufSid loc (at0 us) (at1 us) blen ba
            in emitExtCallNamed "idris_rt_io_buffer_set_string" TUnit [raw, okO, su] bb) b0
      (BufGetString, bTm :: oTm :: lTm :: rest) =>
        lowerWithIO cb fc lenv [(bTm, bt), (oTm, i64Ty), (lTm, i64Ty)] (not (isNil rest)) expTy
          (\us, b =>
            let ln = at2 us
                (raw, okO, ba) = bufCheckRange bufSid loc (at0 us) (at1 us) ln b
            in emitExtCallNamed "idris_rt_io_buffer_get_string" TStr [raw, okO, ln] ba) b0
      (BufFileIO sym, hTm :: bTm :: oTm :: mTm :: rest) =>
        lowerWithIO cb fc lenv [(hTm, i64Ty), (bTm, bt), (oTm, i64Ty), (mTm, i64Ty)] (not (isNil rest)) expTy
          (\us, b =>
            let mu = at3 us
                (raw, okO, ba) = bufCheckRange bufSid loc (at1 us) (at2 us) mu b
            in emitExtCallNamed sym i64Ty [at0 us, raw, okO, mu] ba) b0
      _ => failE (refuse RefPrimitive fc "buffer primitive received unexpected arity" "use Data.Buffer")
