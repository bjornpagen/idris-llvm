-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Specialized NVIDIA Ampere `sm_86` Tensor Core `m16n8k16` dense GEMM:
||| - Schedule-driven CTA tiles (`BN = 64`, `BK = 32`, `BM` divisible by `sgM * 16`
|||   and `threads / 4`, `2..4` `cp.async.cg` pipeline stages, static `.shared` <= 48 KiB)
||| - 16B L1-bypass `cp.async.cg.shared.global` with PTX 7.5+ `.pred` `ignore-src`
|||   zero-fill for out-of-bounds rows and K/N tails
||| - Zero-padding alignment-preserving CuTe XOR swizzle:
|||   `Swizzle<2,4,3>` on 64B A rows and `Swizzle<3,4,3>` on 128B B rows
||| - `ldmatrix.sync.aligned.m8n8.x4.shared.b16` & `.x2.trans.shared.b16`
||| - `mma.sync.aligned.m16n8k16.row.col.f32.{f16|bf16}.{f16|bf16}.f32`, zero `.local` spills.
module UOp.Emit.PTX.Mma

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Emit.GpuCommon
import UOp.Emit.PTX.Types
import UOp.Op
import UOp.Schedule.Spec
import UOp.Types

%default total

||| Static `.shared` memory cap per CTA on `sm_86` (48 KiB without dynamic opt-in).
public export
sm86StaticSharedMaxBytes : Nat
sm86StaticSharedMaxBytes = 49152

public export
emitCountedLoopP : String -> String -> String -> String ->
                   (PtxState -> Either String PtxState) ->
                   PtxState -> Either String PtxState
emitCountedLoopP pfx iv limit step emitBody st0 = do
  let (hdr, s1) = freshLbl (pfx ++ "_hdr") st0
      (end, s2) = freshLbl (pfx ++ "_end") s1
      s3        = brUnless "lt.s64" iv limit end (label hdr s2)
  s4 <- emitBody s3
  Right (label end (insn ("bra " ++ hdr ++ ";") (op3 "add.s64" iv iv step s4)))

-- Closed input element types legal for `mma.sync.aligned.m16n8k16.row.col.f32.*.*.f32`.
data AmpereInputTy = AmpereF16 | AmpereBF16

parseAmpereInputTy : Ty -> Maybe AmpereInputTy
parseAmpereInputTy TF16  = Just AmpereF16
parseAmpereInputTy TBF16 = Just AmpereBF16
parseAmpereInputTy _     = Nothing

amperePtxElem : AmpereInputTy -> String
amperePtxElem AmpereF16  = "f16"
amperePtxElem AmpereBF16 = "bf16"

-- Because `tileN == 64` and `sgN * 8` divides `tileN`, `sgN` is always in `{1, 2, 4, 8}`.
data WarpCols = WarpCols1 | WarpCols2 | WarpCols4 | WarpCols8

parseWarpCols : Nat -> Maybe WarpCols
parseWarpCols 1 = Just WarpCols1
parseWarpCols 2 = Just WarpCols2
parseWarpCols 4 = Just WarpCols4
parseWarpCols 8 = Just WarpCols8
parseWarpCols _ = Nothing

warpColsNat : WarpCols -> Nat
warpColsNat WarpCols1 = 1
warpColsNat WarpCols2 = 2
warpColsNat WarpCols4 = 4
warpColsNat WarpCols8 = 8

-- Validated boundary-parsed Ampere MMA plan: unsupported contraction variants
-- (fused epilogues, strict-order FP contracts, transposed/blocked/indirect
-- operands, narrowed inputs, non-FP32 acc/out, non-tight strides), invalid tile
-- geometry, launch dims, element types, pipeline depth, alignment, or static
-- shared-memory overflow are rejected once here and cannot be constructed downstream.
record AmperePlan where
  constructor MkAmperePlan
  aId           : UOpId
  bId           : UOpId
  cId           : UOpId
  inTy          : AmpereInputTy
  rows          : Nat
  cols          : Nat
  inner         : Nat
  tileM         : Nat
  tileN         : Nat
  tileK         : Nat
  sgM           : Nat
  sgCols        : WarpCols
  warpM         : Nat
  warpN         : Nat
  mTiles        : Nat
  nTiles        : Nat
  kSteps        : Nat
  aRowsPerChunk : Nat
  aChunks       : Nat
  bRowsPerChunk : Nat
  bChunks       : Nat
  stages        : Nat
  waitKeep      : Nat
  stageBA       : Nat
  stageBB       : Nat
  totalBA       : Nat
  totalBB       : Nat

require : Bool -> String -> Either String ()
require True  _   = Right ()
require False msg = Left msg

parseAmperePlan : GpuKernelSpec -> IndexedGraph -> CheckedContraction -> Either String AmperePlan
parseAmperePlan spec ig m = do
  require (m.kind == CkDenseSingle && m.desc.epilogue == CEpiNone) "PTX MMA does not support fused epilogues"
  require (m.desc.fpMode == FpAllowFmaReassoc && fpContractAllowsMma m.desc.fpContract)
          "PTX Ampere MMA requires nfFpContract | nfReduceReassoc"
  require (not m.rhsTrans && not (reprIsTransposed m.desc.lhs.repr)) "PTX MMA does not support transposed operands"
  require (m.desc.lhs.addr == AddrDirect && m.desc.rhs.addr == AddrDirect) "PTX MMA requires direct contiguous operands"
  require (m.desc.accTy == TF32 && m.desc.outTy == TF32) "PTX MMA requires FP32 accumulation and FP32 output"
  require (m.rhsStorage == CheckedRhsStrided False m.cols) "PTX MMA requires unblocked row-major RHS"
  require (m.inputRounding == InputExact) "PTX MMA requires exact input precision"
  require (m.lhsStride == m.inner && m.rhsStride == m.cols && m.outStride == m.cols) "PTX MMA requires tight row strides"
  let sc   = m.sched
      aIdx = m.desc.lhs.bufSlot
      bIdx = m.desc.rhs.bufSlot
      cIdx = m.desc.outBufSlot
  require (sc.tileKind == TileAmpereMma) "PTX MMA schedule is not TileAmpereMma"
  require (sc.stageLhsSmem && sc.stageRhsSmem) "PTX MMA requires staged A and B shared tiles"
  require (sc.useXorSwizzle && sc.smemPadElems == 0) "PTX MMA requires zero-padding CuTe XOR swizzle"
  require (not ig.hasImplicitOut) "PTX MMA expects an explicit read-write output buffer"
  require (cIdx /= aIdx && cIdx /= bIdx) "PTX MMA output aliases an input buffer"
  let Just aid = rootParamIdM ig spec.body.root aIdx | Nothing => Left "missing PTX MMA left input"
  let Just bid = rootParamIdM ig spec.body.root bIdx | Nothing => Left "missing PTX MMA right input"
  let Just cid = rootParamIdM ig spec.body.root cIdx | Nothing => Left "missing PTX MMA output"
  let Just pA  = listNth aIdx spec.params | Nothing => Left "missing PTX MMA left param descriptor"
  let Just pB  = listNth bIdx spec.params | Nothing => Left "missing PTX MMA right param descriptor"
  let Just pC  = listNth cIdx spec.params | Nothing => Left "missing PTX MMA output param descriptor"
  require (isArrayTy pA.ty && isArrayTy pB.ty && isArrayTy pC.ty) "PTX MMA operands must be device arrays"
  require (pC.access == ParamReadWrite) "PTX MMA output parameter must be read_write"
  let aEl = arrayElemTy pA.ty
      bEl = arrayElemTy pB.ty
      cEl = arrayElemTy pC.ty
  require (aEl == bEl) "PTX MMA input element types must match"
  let Just inTy = parseAmpereInputTy aEl | Nothing => Left "PTX MMA requires f16 or bf16 inputs"
  require (cEl == TF32) "PTX MMA requires f32 output for f32 accumulation"
  require (m.rows > 0 && m.cols > 0 && m.inner > 0) "PTX MMA requires positive matrix dimensions"
  require (natMod m.cols 8 == 0 && natMod m.inner 8 == 0) "PTX MMA requires N and K divisible by 8 halfwords (16B)"
  -- Swizzle<2,4,3> assumes 64B A rows (tileK == 32) and Swizzle<3,4,3> assumes 128B B rows (tileN == 64).
  require (sc.tileK == 32 && sc.tileN == 64 && sc.tileM > 0) "PTX MMA supports tileN=64, tileK=32, tileM>0"
  require (sc.sgM > 0) "PTX MMA requires positive warp row count"
  let Just sgCols = parseWarpCols sc.sgN | Nothing => Left "PTX MMA requires sgN in {1, 2, 4, 8}"
  let threads = sc.sgM * warpColsNat sgCols * 32
  require (threads <= 1024) "PTX MMA exceeds 1024 threads/CTA"
  require (sc.threadsX == threads && sc.threadsY == 1) "PTX MMA schedule threads must be 1D (sgM * sgN * 32 x 1)"
  require (spec.blockX == sc.threadsX && spec.blockY == sc.threadsY && spec.blockZ == 1)
          "PTX MMA kernel block dimensions disagree with ContractionSchedule"
  require (spec.gridX == natCeilDiv m.cols sc.tileN && spec.gridY == natCeilDiv m.rows sc.tileM && spec.gridZ == 1)
          "PTX MMA kernel grid dimensions disagree with tile geometry"
  require (natMod sc.tileM (sc.sgM * 16) == 0 && natMod sc.tileN (warpColsNat sgCols * 8) == 0 && natMod sc.tileK 16 == 0)
          "PTX MMA tile dimensions not divisible by warp MMA shape"
  let wm     = natDiv sc.tileM sc.sgM
      wn     = natDiv sc.tileN (warpColsNat sgCols)
      mTiles = natDiv wm 16
      nTiles = natDiv wn 8
      kSteps = natDiv sc.tileK 16
      aRpc   = natDiv threads 4
      bRpc   = natDiv threads 8
  require (mTiles > 0 && nTiles > 0 && kSteps > 0) "PTX MMA requires positive per-warp subtile counts"
  require (aRpc > 0 && natMod sc.tileM aRpc == 0 && bRpc > 0 && natMod sc.tileK bRpc == 0)
          "PTX MMA copy chunks do not evenly partition staged A/B tiles"
  let aChunks = natDiv sc.tileM aRpc
      bChunks = natDiv sc.tileK bRpc
  require (sc.pipelineStages >= 2 && sc.pipelineStages <= 4) "PTX MMA requires 2..4 cp.async pipeline stages"
  let stageBA = sc.tileM * sc.tileK * 2
      stageBB = sc.tileK * sc.tileN * 2
      totalBA = sc.pipelineStages * stageBA
      totalBB = sc.pipelineStages * stageBB
      totalSh = totalBA + totalBB
  require (totalSh == sc.sharedBytes && totalSh == spec.sharedMemBytes)
          "PTX MMA shared memory footprint disagrees with schedule/spec"
  require (totalSh <= sm86StaticSharedMaxBytes)
          "PTX MMA static .shared footprint exceeds sm_86 48 KiB limit"
  require (sc.regsPerThread <= 255 && mTiles * nTiles * 4 + 48 <= 255)
          "PTX MMA fragment register footprint exceeds sm_86 255-register limit"
  Right (MkAmperePlan
    aid bid cid inTy m.rows m.cols m.inner
    sc.tileM sc.tileN sc.tileK sc.sgM sgCols wm wn mTiles nTiles kSteps
    aRpc aChunks bRpc bChunks sc.pipelineStages (minus sc.pipelineStages 2)
    stageBA stageBB totalBA totalBB)

dimRegP : Nat -> PtxState -> (String, PtxState)
dimRegP n st = let (d, next) = r64 st in (d, mov ".u64" d (show n) next)

emitMatAddr : String -> String -> String -> String -> String -> String -> String -> PtxState -> PtxState
emitMatAddr rdT1 base row stride col sh dst =
  op3 "add.u64" dst base rdT1
  . op3 "shl.b64" rdT1 rdT1 sh
  . op3 "add.u64" rdT1 rdT1 col
  . op3 "mul.lo.u64" rdT1 row stride

-- Alignment-preserving CuTe XOR swizzle on 32-bit shared byte offsets:
-- `Swizzle<3,4,3>`: `off ^ ((off & 0x380) >> 3)` (128B B rows, 0 padding)
-- `Swizzle<2,4,3>`: `off ^ ((off & 0x180) >> 3)` (64B A rows, 0 padding)
emitCuteSwizzlePtx : CuteSwizzle -> String -> String -> String -> PtxState -> PtxState
emitCuteSwizzlePtx sw offReg tmpReg dstReg =
  let maskStr = case sw of
                  Swizzle343 => "0x380"
                  Swizzle243 => "0x180"
  in op3 "xor.b32" dstReg offReg tmpReg
     . op3 "shr.u32" tmpReg tmpReg "3"
     . op3 "and.b32" tmpReg offReg maskStr

emitWarpOrigin : WarpCols -> String -> String -> String -> Nat -> Nat -> PtxState -> PtxState
emitWarpOrigin WarpCols1 rWarp rWm rWn wm _  =
  op3 "mul.lo.u32" rWm rWarp (show wm) . mov ".u32" rWn "0"
emitWarpOrigin WarpCols2 rWarp rWm rWn wm wn =
  op3 "mul.lo.u32" rWn rWn (show wn)
  . op3 "and.b32" rWn rWarp "1"
  . op3 "mul.lo.u32" rWm rWm (show wm)
  . op3 "shr.u32" rWm rWarp "1"
emitWarpOrigin WarpCols4 rWarp rWm rWn wm wn =
  op3 "mul.lo.u32" rWn rWn (show wn)
  . op3 "and.b32" rWn rWarp "3"
  . op3 "mul.lo.u32" rWm rWm (show wm)
  . op3 "shr.u32" rWm rWarp "2"
emitWarpOrigin WarpCols8 rWarp rWm rWn wm wn =
  op3 "mul.lo.u32" rWn rWn (show wn)
  . op3 "and.b32" rWn rWarp "7"
  . op3 "mul.lo.u32" rWm rWm (show wm)
  . op3 "shr.u32" rWm rWarp "3"

rangeN : Nat -> List Nat
rangeN Z     = []
rangeN (S k) = rangeN k ++ [k]

allocAccQuad : PtxState -> ((String, String, String, String), PtxState)
allocAccQuad s0 =
  let (c0, s1) = rF32 s0; (c1, s2) = rF32 s1; (c2, s3) = rF32 s2; (c3, s4) = rF32 s3
      s5 = mov ".f32" c3 "0f00000000" $ mov ".f32" c2 "0f00000000"
         $ mov ".f32" c1 "0f00000000" $ mov ".f32" c0 "0f00000000" s4
  in ((c0, c1, c2, c3), s5)

allocTileAccs : List (Nat, Nat) -> PtxState -> (List (Nat, Nat, (String, String, String, String)), PtxState)
allocTileAccs [] st = ([], st)
allocTileAccs ((mi, ni) :: rest) st0 =
  let (q, st1) = allocAccQuad st0
      (rs, st2) = allocTileAccs rest st1
  in ((mi, ni, q) :: rs, st2)

addRowChunk : String -> Nat -> PtxState -> PtxState
addRowChunk _ Z = id
addRowChunk r n = op3 "add.u32" r r (show n)

emitAmperePlan : PtxKernelHeader -> GpuKernelSpec -> IndexedGraph -> AmperePlan -> PtxState -> Either String PtxState
emitAmperePlan hdr spec ig p st0 = do
  let mElem = amperePtxElem p.inTy
      stSh = addSharedDecl ("  // " ++ show (p.sgM * warpColsNat p.sgCols) ++ "-warp "
                              ++ show p.tileM ++ "x" ++ show p.tileN ++ "x" ++ show p.tileK
                              ++ " x " ++ show p.stages ++ "-stage cp.async.cg, CuTe Swizzle<2,4,3>/<3,4,3> (0 padding)")
               (addSharedDecl ("  .shared .align 16 .b8 smem_b[" ++ show p.totalBB ++ "];")
                 (addSharedDecl ("  .shared .align 16 .b8 smem_a[" ++ show p.totalBA ++ "];") st0))
  st1 <- loadValidatedParamsP hdr ig spec.body.root stSh
  rdA <- lookupRegP st1 p.aId
  rdB <- lookupRegP st1 p.bId
  rdC <- lookupRegP st1 p.cId
  let (rdM, s2) = dimRegP p.rows st1
      (rdN, s3) = dimRegP p.cols s2
      (rdK, s4) = dimRegP p.inner s3
      (rCx, s5) = r32 s4; (rCy, s6) = r32 s5; (rTid, s7) = r32 s6
      (rWarp, s8) = r32 s7; (rLane, s9) = r32 s8; (rWm, s10) = r32 s9; (rWn, s11) = r32 s10
      (rdRowB, s12) = r64 s11; (rdColB, s13) = r64 s12
      (rSmA0, s14) = r32 s13; (rSmB0, s15) = r32 s14
      (rStCur, s16) = r32 s15; (rStWr, s17) = r32 s16; (rStAOff, s18) = r32 s17; (rStBOff, s19) = r32 s18
      (rOff, s20) = r32 s19; (rSwzT, s21) = r32 s20; (rSwz, s22) = r32 s21
      (rDstS, s23) = r32 s22; (rTmp, s24) = r32 s23
      (rRowL, s25) = r32 s24; (rColL, s26) = r32 s25
      s27 = mov ".u32" rStWr (show (minus p.stages 1))
          $ mov ".u32" rStCur "0"
          $ mov ".u32" rSmB0 "smem_b"
          $ mov ".u32" rSmA0 "smem_a"
          $ op3 "mul.wide.u32" rdColB rCx (show p.tileN)
          $ op3 "mul.wide.u32" rdRowB rCy (show p.tileM)
          $ emitWarpOrigin p.sgCols rWarp rWm rWn p.warpM p.warpN
          $ op3 "and.b32" rLane rTid "31"
          $ op3 "shr.u32" rWarp rTid "5"
          $ mov ".u32" rTid "%tid.x"
          $ mov ".u32" rCy "%ctaid.y"
          $ mov ".u32" rCx "%ctaid.x" s26
      tilePairs = [(mi, ni) | mi <- rangeN p.mTiles, ni <- rangeN p.nTiles]
      (accs, s28) = allocTileAccs tilePairs s27
      (a0, s29) = rB32 s28; (a1, s30) = rB32 s29; (a2, s31) = rB32 s30; (a3, s32) = rB32 s31
      (b0, s33) = rB32 s32; (b1, s34) = rB32 s33
      (rdKb, s35) = r64 s34; (rdPreKb, s36) = r64 s35; (rdRow, s37) = r64 s36
      (rdCol, s38) = r64 s37; (rdT1, s39) = r64 s38; (rdSrc, s40) = r64 s39
      (pIgnore, s41) = rP s40; (pPastCol, s42) = rP s41; (pHasN, s43) = rP s42; (pWrap, s44) = rP s43
      (rLan15, s45) = r32 s44; (rLanHi, s46) = r32 s45
      s47 = op3 "shl.b32" rLanHi rLanHi "4"
          $ op3 "shr.u32" rLanHi rLane "4"
          $ op3 "and.b32" rLan15 rLane "15" s46
      as = "{" ++ a0 ++ ", " ++ a1 ++ ", " ++ a2 ++ ", " ++ a3 ++ "}"
      bs = "{" ++ b0 ++ ", " ++ b1 ++ "}"
      -- Strides are multiples of 8 halfwords. Out-of-bounds lanes redirect `src`
      -- to the aligned buffer base and let PTX 7.5+ `ignore-src` zero-fill 16B.
      copyVector : String -> String -> String -> PtxState -> PtxState
      copyVector base height stride s =
        let bounds = op3 "or.pred" pIgnore pIgnore pPastCol
                   $ op3 "setp.gt.u64" pPastCol rdT1 stride
                   $ op3 "add.u64" rdT1 rdCol "8"
                   $ op3 "setp.ge.u64" pIgnore rdRow height s
        in insn ("cp.async.cg.shared.global [" ++ rDstS ++ "], [" ++ rdSrc ++ "], 16, " ++ pIgnore ++ ";")
           $ insn ("selp.b64 " ++ rdSrc ++ ", " ++ base ++ ", " ++ rdSrc ++ ", " ++ pIgnore ++ ";")
           $ emitMatAddr rdT1 base rdRow stride rdCol "1" rdSrc bounds
      emitCopyAChunk : String -> String -> Nat -> PtxState -> PtxState
      emitCopyAChunk kbR stAOff chIdx s =
        let sa = op3 "shl.b32" rColL rTmp "3"          -- colHalf = (tid & 3) * 8
               $ op3 "and.b32" rTmp rTid "3"
               $ addRowChunk rRowL (chIdx * p.aRowsPerChunk)
               $ op3 "shr.u32" rRowL rTid "2" s
            sb = op3 "or.b32" rOff rOff rTmp           -- raw byteOff = (rowL << 6) | ((tid & 3) << 4)
               $ op3 "shl.b32" rTmp rTmp "4"
               $ op3 "shl.b32" rOff rRowL "6" sa
            sc = op3 "add.u32" rDstS rDstS rSwz
               $ op3 "add.u32" rDstS rSmA0 stAOff
               $ emitCuteSwizzlePtx Swizzle243 rOff rSwzT rSwz sb
            sd = op2 "cvt.u64.u32" rdCol rColL (op2 "cvt.u64.u32" rdRow rRowL sc)
        in copyVector rdA rdM rdK
           $ op3 "add.u64" rdCol kbR rdCol
           $ op3 "add.u64" rdRow rdRowB rdRow sd
      emitCopyBChunk : String -> String -> Nat -> PtxState -> PtxState
      emitCopyBChunk kbR stBOff chIdx s =
        let sa = op3 "shl.b32" rColL rTmp "3"          -- colHalf = (tid & 7) * 8
               $ op3 "and.b32" rTmp rTid "7"
               $ addRowChunk rRowL (chIdx * p.bRowsPerChunk)
               $ op3 "shr.u32" rRowL rTid "3" s
            sb = op3 "or.b32" rOff rOff rTmp           -- raw byteOff = (rowL << 7) | ((tid & 7) << 4)
               $ op3 "shl.b32" rTmp rTmp "4"
               $ op3 "shl.b32" rOff rRowL "7" sa
            sc = op3 "add.u32" rDstS rDstS rSwz
               $ op3 "add.u32" rDstS rSmB0 stBOff
               $ emitCuteSwizzlePtx Swizzle343 rOff rSwzT rSwz sb
            sd = op2 "cvt.u64.u32" rdCol rColL (op2 "cvt.u64.u32" rdRow rRowL sc)
        in copyVector rdB rdK rdN
           $ op3 "add.u64" rdCol rdColB rdCol
           $ op3 "add.u64" rdRow kbR rdRow sd
      emitAsyncStage : String -> String -> String -> PtxState -> PtxState
      emitAsyncStage kbR stAOff stBOff s0 =
        let sA = foldl (\s, ch => emitCopyAChunk kbR stAOff ch s) s0 (rangeN p.aChunks)
            sB = foldl (\s, ch => emitCopyBChunk kbR stBOff ch s) sA (rangeN p.bChunks)
        in insn "cp.async.commit_group;" sB
      emitPrologueStage : Nat -> PtxState -> PtxState
      emitPrologueStage stIdx s0 =
        let sa = mov ".u64" rdPreKb (show (stIdx * p.tileK))
               $ mov ".u32" rStBOff (show (stIdx * p.stageBB))
               $ mov ".u32" rStAOff (show (stIdx * p.stageBA)) s0
        in emitAsyncStage rdPreKb rStAOff rStBOff sa
      emitMmaKStep : Nat -> PtxState -> PtxState
      emitMmaKStep kStep s0 =
        let kHalf = kStep * 16
            kByte = kStep * 32
            doTile : PtxState -> (Nat, Nat, (String, String, String, String)) -> PtxState
            doTile s (mi, ni, (c0, c1, c2, c3)) =
              let cs = "{" ++ c0 ++ ", " ++ c1 ++ ", " ++ c2 ++ ", " ++ c3 ++ "}"
                  sA = op2 "ldmatrix.sync.aligned.m8n8.x4.shared.b16" as ("[" ++ rDstS ++ "]")
                     $ op3 "add.u32" rDstS rDstS rSwz
                     $ op3 "add.u32" rDstS rSmA0 rStAOff
                     $ emitCuteSwizzlePtx Swizzle243 rOff rSwzT rSwz
                     $ op3 "or.b32" rOff rOff rTmp
                     $ op3 "add.u32" rTmp rLanHi (show kByte)
                     $ op3 "shl.b32" rOff rRowL "6"
                     $ op3 "add.u32" rRowL rRowL rLan15
                     $ op3 "add.u32" rRowL rWm (show (mi * 16)) s
                  sB = op2 "ldmatrix.sync.aligned.m8n8.x2.trans.shared.b16" bs ("[" ++ rDstS ++ "]")
                     $ op3 "add.u32" rDstS rDstS rSwz
                     $ op3 "add.u32" rDstS rSmB0 rStBOff
                     $ emitCuteSwizzlePtx Swizzle343 rOff rSwzT rSwz
                     $ op3 "or.b32" rOff rOff rTmp
                     $ op3 "shl.b32" rTmp rTmp "1"
                     $ op3 "add.u32" rTmp rWn (show (ni * 8))
                     $ op3 "shl.b32" rOff rRowL "7"
                     $ op3 "add.u32" rRowL rLan15 (show kHalf) sA
              in insn ("mma.sync.aligned.m16n8k16.row.col.f32." ++ mElem ++ "." ++ mElem ++ ".f32 "
                       ++ cs ++ ", " ++ as ++ ", " ++ bs ++ ", " ++ cs ++ ";") sB
        in foldl doTile s0 accs
  -- Prologue prefetches `(stages - 1)` tiles into slots `0 .. stages - 2`.
  -- Inside each loop step, `wait_group (stages - 2)` + `bar.sync 0` both makes
  -- `rStCur` visible (RAW) and confirms all warps finished reading `rStWr` from
  -- the previous step (WAR), so the prefetch into `rStWr` overlaps with MMA on `rStCur`.
  let (hdrL, s48) = freshLbl "mma_k_hdr" (mov ".u64" rdKb "0" s47)
      s49 = foldl (\s, si => emitPrologueStage si s) s48 (rangeN (minus p.stages 1))
      s50 = op3 "mul.lo.u32" rStBOff rStCur (show p.stageBB)
          $ op3 "mul.lo.u32" rStAOff rStCur (show p.stageBA)
          $ emitAsyncStage rdPreKb rStAOff rStBOff
          $ op3 "mul.lo.u32" rStBOff rStWr (show p.stageBB)
          $ op3 "mul.lo.u32" rStAOff rStWr (show p.stageBA)
          $ op3 "add.u64" rdPreKb rdKb (show ((minus p.stages 1) * p.tileK))
          $ insn "bar.sync 0;"
          $ insn ("cp.async.wait_group " ++ show p.waitKeep ++ ";")
          $ label hdrL s49
      s51 = foldl (\s, ks => emitMmaKStep ks s) s50 (rangeN p.kSteps)
      s52 = insn "cp.async.wait_group 0;"
          $ insn ("@" ++ pHasN ++ " bra " ++ hdrL ++ ";")
          $ op3 "setp.lt.u64" pHasN rdKb rdK
          $ op3 "add.u64" rdKb rdKb (show p.tileK)
          $ insn ("selp.u32 " ++ rStWr ++ ", 0, " ++ rStWr ++ ", " ++ pWrap ++ ";")
          $ op3 "setp.ge.u32" pWrap rStWr (show p.stages)
          $ op3 "add.u32" rStWr rStWr "1"
          $ insn ("selp.u32 " ++ rStCur ++ ", 0, " ++ rStCur ++ ", " ++ pWrap ++ ";")
          $ op3 "setp.ge.u32" pWrap rStCur (show p.stages)
          $ op3 "add.u32" rStCur rStCur "1" s51
      -- C-fragment lane offsets matching `UOp.Proof.TensorCore.ampereFragC`
      (rGrp, s53) = r32 s52; (rTg, s54) = r32 s53
      (rR0, s55) = r32 s54; (rR1, s56) = r32 s55; (rC0, s57) = r32 s56; (rC1, s58) = r32 s57
      (dR, s59) = r64 s58; (dC, s60) = r64 s59; (dDst, s61) = r64 s60
      (pR, s62) = rP s61; (pC2, s63) = rP s62; (pOk, s64) = rP s63
      s65 = op3 "shl.b32" rTg rTg "1"
          $ op3 "and.b32" rTg rLane "3"
          $ op3 "shr.u32" rGrp rLane "2" s64
      stAcc : String -> String -> String -> PtxState -> PtxState
      stAcc rr rc fv s =
        let (sk, sa) = freshLbl "epi_sk" s
            sb = insn ("@!" ++ pOk ++ " bra " ++ sk ++ ";")
               $ op3 "and.pred" pOk pR pC2
               $ op3 "setp.lt.u64" pC2 dC rdN
               $ op3 "setp.lt.u64" pR dR rdM
               $ op3 "add.u64" dC rdColB dC
               $ op3 "add.u64" dR rdRowB dR
               $ op2 "cvt.u64.u32" dC rc
               $ op2 "cvt.u64.u32" dR rr sa
        in label sk $ emitStoreScalarP (PSFloat PF32) dDst fv False $ emitMatAddr rdT1 rdC dR rdN dC "2" dDst sb
      storeTile : PtxState -> (Nat, Nat, (String, String, String, String)) -> PtxState
      storeTile s (mi, ni, (c0, c1, c2, c3)) =
        let sa = op3 "add.u32" rC1 rC0 "1"
               $ op3 "add.u32" rC0 rC0 rTg
               $ op3 "add.u32" rC0 rWn (show (ni * 8))
               $ op3 "add.u32" rR1 rR0 "8"
               $ op3 "add.u32" rR0 rR0 rGrp
               $ op3 "add.u32" rR0 rWm (show (mi * 16)) s
        in stAcc rR1 rC1 c3 $ stAcc rR1 rC0 c2 $ stAcc rR0 rC1 c1 $ stAcc rR0 rC0 c0 sa
  Right (insn "ret;" (foldl storeTile s65 accs))

public export
tryEmitAmpereTensorMma : PtxKernelHeader -> GpuKernelSpec -> IndexedGraph ->
                         PtxState -> Maybe (Either String PtxState)
tryEmitAmpereTensorMma hdr spec ig st0 =
  case spec.contraction of
    Nothing => Nothing
    Just m  => Just $ do
      plan <- parseAmperePlan spec ig m
      emitAmperePlan hdr spec ig plan st0
