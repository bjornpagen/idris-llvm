-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exhaustive 45-op `UOp.Wire` (`UIRM\x01`/`UIR\x01`) and `UOp.Codec` bijection
||| generator exercising every opcode group, sub-enum, scalar/vector/quantized
||| type (`TVec 16 (TPacked4 P4E2M1)`, `TF8E4M3`, `TF8E5M2`, `TF16`, `TBF16`,
||| `TF32`), and paired executable `UOp.Eval` parity check.
module FuzzUOp.WireGen

import Data.Bits
import Data.Fin
import Data.List
import Data.Nat
import Data.Vect
import Test.Search
import UOp.Arena
import UOp.Bits
import UOp.Eval
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Wire
import FuzzUOp.Model
import FuzzUOp.Gen

%default total

pickV : {n : Nat} -> Vect (S n) a -> Gen a
pickV {n} xs = map (\i => index i xs) (genFin (S n))

genSmallFloatTy : Gen Ty
genSmallFloatTy = pickV [TF8E4M3, TF8E5M2, TF16, TBF16, TF32, TF64]

genPacked4Kind : Gen Packed4Kind
genPacked4Kind = pickV [P4E2M1, P4S4, P4U4]

genMmaShape : Gen MmaShape
genMmaShape = pickV [Mma8x8x8, Mma16x8x16, Mma16x8x64, Mma32x32, Mma256x256]

genMmaDType : Gen MmaDType
genMmaDType = pickV [MmaF16F32, MmaBF16F32, MmaF32, MmaF8E4M3F32, MmaMxf4F32, MmaS8S32]

genShuffleMode : Gen ShuffleMode
genShuffleMode = pickV [ShflXor, ShflDown, ShflUp, ShflIdx, ShflBroadcast]

genAsyncCopyKind : Gen AsyncCopyKind
genAsyncCopyKind = pickV [CopyGlobalToShared, CopyTma2D, CopyVmemDma, CopyIciSend, CopyPeerStore]

genDropKind : Gen DropKind
genDropKind = pickV [DropFull, DropUniqueDeep, DropUnshare]

genFrameKind : Gen FrameKind
genFrameKind = pickV [FramePush, FrameTop, FramePop, FrameFieldLoad, FrameFieldStore]

genMemScope : Gen MemScope
genMemScope = pickV [ScopeThread, ScopeWarp, ScopeCta, ScopeDevice, ScopeSystem]

genCacheHint : Gen CacheHint
genCacheHint = pickV [CacheDefault, CacheStreaming, CachePersist]

genAxisKind : Gen AxisKind
genAxisKind = pickV [AxisLoop, AxisUnroll, AxisUpcast, AxisThread, AxisGlobal, AxisLocal, AxisWarp, AxisTensor]

genAcOp : Gen AcOp
genAcOp = pickV [AcAdd, AcMul, AcMin, AcMax, AcAnd, AcOr, AcXor]

||| Group 1 + Hardware BitOps + Lop3 + Prmt + Vec/Packed4/FP8 wire function.
genWireHw45Fn : Gen (FnGraph, List WireFeat)
genWireHw45Fn = do
  mmaSh  <- genMmaShape
  mmaDt  <- genMmaDType
  shMode <- genShuffleMode
  cpKind <- genAsyncCopyKind
  p4k    <- genPacked4Kind
  fTy    <- genSmallFloatTy
  imm    <- map cast (pickRange (mkRange 0 255))
  selLo  <- map cast (pickRange (mkRange 0 255))
  selHi  <- map cast (pickRange (mkRange 0 255))
  let selV : Integer = selLo + selHi * 256
  scope  <- genMemScope
  let vecP4 = TVec 16 (TPacked4 p4k)
      vecF8 = TVec 16 fTy
      (r0, b0)   = allocRgn emptyBuilder
      (rRes, b1) = allocRgn b0
      (rCan, b2) = allocRgn b1
      (pA, b3)   = addNode OpParam vecP4 r0 [] (ArgParamSlot 0 Borrow) b2
      (pB, b4)   = addNode OpParam vecP4 r0 [] (ArgParamSlot 1 Borrow) b3
      (pAcc, b5) = addNode OpParam TF32 r0 [] (ArgParamSlot 2 Borrow) b4
      (pScA, b6) = addNode OpParam TF8E4M3 r0 [] (ArgParamSlot 3 Borrow) b5
      (pScB, b7) = addNode OpParam TF8E4M3 r0 [] (ArgParamSlot 4 Borrow) b6
      (pI32, b8) = addNode OpParam i32Ty r0 [] (ArgParamSlot 5 Borrow) b7
      (pF, b9)   = addNode OpParam fTy r0 [] (ArgParamSlot 6 Borrow) b8
      -- Vector splat/extract/insert/zip + Lop3 + Prmt + MulHi + Popcnt/Clz/Ctz/Bswap/Rotl
      (vF, b10)   = addNode OpAlu vecF8 r0 [pF] (ArgAlu AluSplat) b9
      (c0, b11)   = addNode OpConst i32Ty r0 [] (ArgConst (CBits W32 Signed 0)) b10
      (ext, b12)  = addNode OpAlu fTy r0 [vF, c0] (ArgAlu AluExtract) b11
      (ins, b13)  = addNode OpAlu vecF8 r0 [vF, ext, c0] (ArgAlu AluInsert) b12
      (zLo, b14)  = addNode OpAlu vecF8 r0 [vF, ins] (ArgAlu AluZipLo) b13
      (zHi, b15)  = addNode OpAlu vecF8 r0 [zLo, ins] (ArgAlu AluZipHi) b14
      (cSel, b16) = addNode OpConst i32Ty r0 [] (ArgConst (CBits W32 Signed selV)) b15
      (lp3, b17)  = addNode OpAlu i32Ty r0 [pI32, cSel, c0] (ArgAlu (AluLop3 imm)) b16
      (prm, b18)  = addNode OpAlu i32Ty r0 [pI32, lp3, cSel] (ArgAlu AluPrmt) b17
      (mhi, b19)  = addNode OpAlu i32Ty r0 [prm, lp3] (ArgAlu AluMulHi) b18
      (pop, b20)  = addNode OpAlu i32Ty r0 [mhi] (ArgAlu AluPopcnt) b19
      (clz, b21)  = addNode OpAlu i32Ty r0 [pop] (ArgAlu AluClz) b20
      (ctz, b22)  = addNode OpAlu i32Ty r0 [clz] (ArgAlu AluCtz) b21
      (bsw, b23)  = addNode OpAlu i32Ty r0 [ctz] (ArgAlu AluBswap) b22
      (rot, b24)  = addNode OpAlu i32Ty r0 [bsw, cSel] (ArgAlu AluRotl) b23
      (lut, b25)  = addNode OpAlu i32Ty r0 [rot, cSel] (ArgAlu AluLut4) b24
      -- MMA + Shuffle + Barrier + AsyncCopy + Wait
      mmaSrcs     = case mmaDt of
                      MmaMxf4F32 => [pA, pB, pAcc, pScA, pScB]
                      _          => [pA, pB, pAcc]
      (mm, b26)   = addNode OpMma TF32 r0 mmaSrcs (ArgMma mmaSh mmaDt) b25
      (sh, b27)   = addNode OpShuffle TF32 r0 [mm, lut] (ArgShuffle shMode) b26
      (bar, b28)  = addNode OpBarrier TUnit r0 [] (ArgBarrier scope) b27
      (cLen, b29) = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed 128)) b28
      (cp, b30)   = addNode OpAsyncCopy THandle r0 [zHi, pB, cLen] (ArgAsyncCopy cpKind) b29
      (wt, b31)   = addNode OpWait TUnit r0 [cp] (ArgWait rRes rCan) b30
      (pV, b32)   = addNode OpParam TUnit rRes [] (ArgParamSlot 0 Owned) b31
      (rt1, b33)  = addNode OpReturn TUnit rRes [sh] ArgNone b32
      (rt2, b34)  = addNode OpReturn TUnit rCan [pAcc] ArgNone b33
      bDone = addRgn r0 Nothing RgnFnBody [pA, pB, pAcc, pScA, pScB, pI32, pF] [mm, sh, bar, cp] wt
            $ addRgn rRes (Just r0) RgnWaitResume [pV] [] rt1
            $ addRgn rCan (Just r0) RgnWaitCancel [] [] rt2 b34
      fg = finishFn "wire_hw45"
             [ (vecP4, Borrow), (vecP4, Borrow), (TF32, Borrow)
             , (TF8E4M3, Borrow), (TF8E4M3, Borrow), (i32Ty, Borrow), (fTy, Borrow) ]
             TF32 r0 bDone
  pure (fg, [WFGroup1Scalar, WFGroup2Control, WFMmaNode, WFShuffleNode, WFAsyncCopyNode, WFLop3Prmt, WFVecPacked4F8])

||| Group 3 + Group 4 + Group 5 + Group 6 wire coverage function (ADTs, Memo,
||| Arrays, Range/Reduce, Alloc/Load/Store/Exchange/ArrayUpdate, Perceus, Hole, FrameOp, ExtCall).
genWireAllGroupsFn : Gen (FnGraph, List WireFeat)
genWireAllGroupsFn = do
  ax    <- genAxisKind
  acOp  <- genAcOp
  sc    <- genMemScope
  ch    <- genCacheHint
  dk    <- genDropKind
  fk    <- genFrameKind
  let lArrTy = TLArray 1 i64Ty
      (r0, b0)   = allocRgn emptyBuilder
      (rRng, b1) = allocRgn b0
      (rRed, b2) = allocRgn b1
      (rUpd, b3) = allocRgn b2
      (rMem, b4) = allocRgn b3
      (rCr, b5)  = allocRgn b4
      (rUn, b6)  = allocRgn b5
      (pX, b7)   = addNode OpParam i64Ty r0 [] (ArgParamSlot 0 Borrow) b6
      (pCell, b8) = addNode OpParam listTy r0 [] (ArgParamSlot 1 Owned) b7
      (c4, b9)   = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed 4)) b8
      (c0, b10)  = addNode OpConst i64Ty r0 [] (ArgConst (CBits W64 Signed 0)) b9
      -- Alloc + Store + Load + Exchange + ArrayUpdate + Range + Reduce
      (al, b11)  = addNode OpAlloc lArrTy r0 [c4] (ArgAlloc AllocHeapObject) b10
      (st, b12)  = addNode OpStore TUnit r0 [al, c0, pX] (ArgStore StoreRaw) b11
      (ld, b13)  = addNode OpLoad i64Ty r0 [al, c0] (ArgLoad LoadBorrow) b12
      (ex, b14)  = addNode OpExchange i64Ty r0 [al, c0, ld] (ArgAtomic sc ch) b13
      -- RgnUpdateBody (isolated)
      (pu, b15)  = addNode OpParam i64Ty rUpd [] (ArgParamSlot 0 Owned) b14
      (rtU, b16) = addNode OpReturn TUnit rUpd [pu] ArgNone b15
      (au, b17)  = addNode OpArrayUpdate TUnit r0 [al, c0] (ArgArrayUpdate rUpd) b16
      -- RgnRangeBody
      (pr, b18)  = addNode OpParam i64Ty rRng [] (ArgParamSlot 0 Borrow) b17
      (cU1, b19) = addNode OpConst TUnit rRng [] (ArgConst CUnit) b18
      (rtR, b20) = addNode OpReturn TUnit rRng [cU1] ArgNone b19
      (rn, b21)  = addNode OpRange TUnit r0 [c4] (ArgRange ax rRng) b20
      -- RgnReduceBody
      (pd, b22)  = addNode OpParam i64Ty rRed [] (ArgParamSlot 0 Borrow) b21
      (rtD, b23) = addNode OpReturn TUnit rRed [pd] ArgNone b22
      (rd, b24)  = addNode OpReduce i64Ty r0 [c4, c0] (ArgReduce acOp rRed) b23
      -- MemoDelay + MemoForce
      (pm, b25)  = addNode OpParam i64Ty rMem [] (ArgParamSlot 0 Owned) b24
      (rtM, b26) = addNode OpReturn TUnit rMem [pm] ArgNone b25
      (md, b27)  = addNode OpMemoDelay (TMemo i64Ty) r0 [ex] (ArgMemoDelay False rMem) b26
      (mf, b28)  = addNode OpMemoForce i64Ty r0 [md] (ArgMemoForce MemoConsume locFuzz) b27
      -- Perceus + Hole + FrameOp + ExtCall
      (dp, b29)  = addNode OpDup TUnit r0 [pCell] ArgNone b28
      (iu, b30)  = addNode OpIsUnique TBool r0 [pCell] ArgNone b29
      (dr, b31)  = addNode OpDrop TUnit r0 [pCell] (ArgDrop dk) b30
      (rs, b32)  = addNode OpReset TReuseTok r0 [pCell] ArgNone b31
      (cNil, b33) = addNode OpConst listTy r0 [] (ArgConst (CAtom 1 0)) b32
      (ru, b34)  = addNode OpReuse listTy r0 [rs, mf, cNil] (ArgReuse 1 1 0) b33
      (hr, b35)  = addNode OpHole (THolePtr i64Ty) r0 [] (ArgHole HoleRoot) b34
      (hf, b36)  = addNode OpHole TUnit r0 [hr, rd] (ArgHole HoleFill) b35
      (ht, b37)  = addNode OpHole i64Ty r0 [hr] (ArgHole HoleTake) b36
      (fr, b38)  = addNode OpFrameOp TUnit r0 [] (ArgFrame fk 16) b37
      (ext, b39) = addNode OpExtCall TUnit r0 [ht] (extArg SymIoPutS) b38
      (drL, b40) = addNode OpDrop TUnit r0 [ru] (ArgDrop DropFull) b39
      (drA, b41) = addNode OpDrop TUnit r0 [al] (ArgDrop DropFull) b40
      -- Switch covering OpCrash & OpUnreachable arms
      (sw, b42)  = addNode OpSwitch TUnit r0 [iu] (ArgSwitch [(1, rCr)] rUn) b41
      (cr, b43)  = addNode OpCrash TUnit rCr [] (ArgCrash CrashUserMessage locFuzz) b42
      (un, b44)  = addNode OpUnreachable TUnit rUn [] (ArgUnreachable True) b43
      bDone = addRgn r0 Nothing RgnFnBody [pX, pCell]
                [al, st, ld, ex, au, rn, rd, md, mf, dp, iu, dr, rs, ru, hr, hf, ht, fr, ext, drL, drA] sw
            $ addRgn rUpd (Just r0) RgnUpdateBody [pu] [] rtU
            $ addRgn rRng (Just r0) RgnRangeBody [pr] [] rtR
            $ addRgn rRed (Just r0) RgnReduceBody [pd] [] rtD
            $ addRgn rMem (Just r0) RgnMemo [pm] [] rtM
            $ addRgn rCr (Just r0) RgnSwitchArm [] [] cr
            $ addRgn rUn (Just r0) RgnSwitchArm [] [] un b44
      fg = finishFn "wire_all_groups" [(i64Ty, Borrow), (listTy, Owned)] TUnit r0 bDone
  pure (fg, [WFGroup2Control, WFGroup3AdtClos, WFGroup4ArraysMem, WFGroup5PerceusFrame, WFGroup6ExtCall])

||| Generate a full 45-op `WireCase` containing BOTH a randomized executable
||| `FuzzProgram` module AND specialized 45-op wire-coverage functions.
public export
genWireCase : Maybe (Pending WireFeat) -> Gen WireCase
genWireCase _ = withSpan (CustomSpan "wire-case") $ do
  fp <- genFuzzProgram Nothing
  (hwFg, f1) <- genWireHw45Fn
  (agFg, f2) <- genWireAllGroupsFn
  -- Also include a 0-capture + 2-capture lambda & consts (Str, Big, Char, F64, Builder, NullToken)
  cStr <- pickV ["", "hello", "uop-45\n", "x=42"]
  cBig <- pickV [0, 1, -1, 100000000000000000000, -99999999999999999999]
  let (r0, b0)  = allocRgn emptyBuilder
      (kS, b1)  = addNode OpConst TStr r0 [] (ArgConst (CStr cStr)) b0
      (kB, b2)  = addNode OpConst TBig r0 [] (ArgConst (CBig cBig)) b1
      (kC, b3)  = addNode OpConst TChar r0 [] (ArgConst (CChar 'Z')) b2
      (kF, b4)  = addNode OpConst TF64 r0 [] (ArgConst (CF64 0x3FF8000000000000)) b3
      (kE, b5)  = addNode OpConst TBuilder r0 [] (ArgConst CEmptyBuilder) b4
      (kN, b6)  = addNode OpConst TReuseTok r0 [] (ArgConst CNullToken) b5
      (dN, b7)  = addNode OpDrop TUnit r0 [kN] (ArgDrop DropMaybeToken) b6
      (sl, b8)  = addNode OpExtCall i64Ty r0 [kS] (extArg SymStrLength) b7
      (bn, b9)  = addNode OpCast i64Ty r0 [kB] (ArgCast CastNumNarrow) b8
      (bf, b10) = addNode OpCast i64Ty r0 [kF] (ArgCast CastBitcast) b9
      (cu, b11) = addNode OpCast u32Ty r0 [kC] (ArgCast CastBitcast) b10
      (c64, b12) = addNode OpCast i64Ty r0 [cu] (ArgCast CastZExt) b11
      (fr, b13) = addNode OpExtCall TStr r0 [kE] (extArg SymStrFreeze) b12
      (s1, b14) = addNode OpAlu i64Ty r0 [sl, bn] (ArgAlu AluAdd) b13
      (s2, b15) = addNode OpAlu i64Ty r0 [bf, c64] (ArgAlu AluXor) b14
      (s3, b16) = addNode OpAlu i64Ty r0 [s1, s2] (ArgAlu AluAdd) b15
      (rt, b17) = addNode OpReturn TUnit r0 [s3] ArgNone b16
      constFg = finishFn "wire_consts" [] i64Ty r0
                  (addRgn r0 Nothing RgnFnBody [] [dN, sl, fr] rt b17)
  let modAll = MkUIRModule fp.mod.entryName fuzzSums (fp.mod.fns ++ [hwFg, agFg, constFg])
  pure (MkWireCase ("WireCase[" ++ fp.summary ++ "]") modAll (Just ("idris_main", [])) (f1 ++ f2))

public export
wireCaseSpace : Steered WireFeat WireCase
wireCaseSpace = steered genWireCase
