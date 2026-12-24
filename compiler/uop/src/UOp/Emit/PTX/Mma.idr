-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Stage halfword tiles according to the selected matrix engine.
||| The RHS orientation determines both the warp load direction and the XOR swizzle.
module UOp.Emit.PTX.Mma

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Emit.GpuCommon
import UOp.Emit.PTX.Types
import UOp.Op
import UOp.Schedule.Spec
import UOp.Schedule.Legality
import UOp.TargetProofs
import UOp.Types

%default total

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

amperePtxElem : AmpereInputTy -> String
amperePtxElem AmpereF16  = "f16"
amperePtxElem AmpereBF16 = "bf16"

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
  let maskStr = "0x" ++ hexPad 3 (cast (cuteSwizzleMask sw))
  in op3 "xor.b32" dstReg offReg tmpReg
     . op3 "shr.u32" tmpReg tmpReg (show (cuteSwizzleShift sw))
     . op3 "and.b32" tmpReg offReg maskStr

emitWarpOrigin : Nat -> Nat -> String -> String -> String -> Nat -> Nat -> PtxState -> PtxState
emitWarpOrigin 0 _ rWarp rWm rWn wm _ =
  op3 "mul.lo.u32" rWm rWarp (show wm) . mov ".u32" rWn "0"
emitWarpOrigin shift cols rWarp rWm rWn wm wn =
  op3 "mul.lo.u32" rWn rWn (show wn)
  . op3 "and.b32" rWn rWarp (show (minus cols 1))
  . op3 "mul.lo.u32" rWm rWm (show wm)
  . op3 "shr.u32" rWm rWarp (show shift)

rangeN : Nat -> List Nat
rangeN n = go n []
  where
    go : Nat -> List Nat -> List Nat
    go 0 acc = acc
    go (S i) acc = go i (i :: acc)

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

emitWarpPlan : PtxKernelHeader profile -> CheckedContraction profile -> AmperePacking -> PtxState -> Either String PtxState
emitWarpPlan hdr tile p st0 = do
  let RhsStrided tr ldB = tile.rhsStorage | _ => Left "PTX MMA requires strided inputs"
  unless (tile.lhsStride == tile.inner && ldB == (if tr then tile.inner else tile.cols) &&
          tile.outStride == tile.cols && natMod tile.inner 8 == 0 && (tr || natMod tile.cols 8 == 0))
    (Left "warp MMA requires tight strides and complete eight-halfword packets")
  let mElem = amperePtxElem p.inTy
      sc = tile.sched
      stages = sc.pipelineStages
      slot = rootParamIdM (indexKernel hdr.kernel) hdr.kernel.body.root
      Just aid = slot tile.desc.lhsSlot | Nothing => Left "missing PTX MMA left input"
      Just bid = slot tile.desc.rhsSlot | Nothing => Left "missing PTX MMA right input"
      Just cid = slot tile.desc.outBufSlot | Nothing => Left "missing PTX MMA output"
  st1 <- loadValidatedParamsP hdr st0
  rdA <- lookupRegP st1 aid
  rdB <- lookupRegP st1 bid
  rdC <- lookupRegP st1 cid
  let (rdM, s2) = dimRegP tile.rows st1
      (rdN, s3) = dimRegP tile.cols s2
      (rdK, s4) = dimRegP tile.inner s3
      (rCx, s5) = r32 s4; (rCy, s6) = r32 s5; (rTid, s7) = r32 s6
      (rWarp, s8) = r32 s7; (rLane, s9) = r32 s8; (rWm, s10) = r32 s9; (rWn, s11) = r32 s10
      (rdRowB, s12) = r64 s11; (rdColB, s13) = r64 s12
      (rSmA0, s14) = r32 s13; (rSmB0, s15) = r32 s14
      (rStCur, s16) = r32 s15; (rStWr, s17) = r32 s16; (rStAOff, s18) = r32 s17; (rStBOff, s19) = r32 s18
      (rOff, s20) = r32 s19; (rSwzT, s21) = r32 s20; (rSwz, s22) = r32 s21
      (rDstS, s23) = r32 s22; (rTmp, s24) = r32 s23
      (rRowL, s25) = r32 s24; (rColL, s26) = r32 s25
      smem = if hdr.kernel.staticBill.dynamicSharedBytes > 0
               then op3 "add.u32" rSmB0 rSmA0 (show (stages * p.stageBA)) (mov ".u32" rSmA0 "smem_dyn" s26)
               else mov ".u32" rSmB0 (sharedName RightStages) (mov ".u32" rSmA0 (sharedName LeftStages) s26)
      s27 = mov ".u32" rStWr (show (minus stages 1))
          $ mov ".u32" rStCur "0"
          $ op3 "mul.wide.u32" rdColB rCx (show sc.tileN)
          $ op3 "mul.wide.u32" rdRowB rCy (show sc.tileM)
          $ emitWarpOrigin p.columnShift sc.sgN rWarp rWm rWn p.warpM p.warpN
          $ op3 "and.b32" rLane rTid "31"
          $ op3 "shr.u32" rWarp rTid "5"
          $ mov ".u32" rTid "%tid.x"
          $ mov ".u32" rCy "%ctaid.y"
          $ mov ".u32" rCx "%ctaid.x" smem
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
      emitChunk : Bool -> String -> String -> Nat -> PtxState -> PtxState
      emitChunk lhs kbR stage ch s =
        let sw = if lhs || tr then Swizzle243 else Swizzle343
            (packets, bits) = rowPackets sw
            (base, rows) = if lhs then (rSmA0, p.aRowsPerChunk) else (rSmB0, p.bRowsPerChunk)
            sa = op3 "shl.b32" rColL rTmp "3"
               $ op3 "and.b32" rTmp rTid (show (minus packets 1))
               $ addRowChunk rRowL (ch * rows)
               $ op3 "shr.u32" rRowL rTid (show bits) s
            sb = op3 "or.b32" rOff rOff rTmp
               $ op3 "shl.b32" rTmp rTmp "4"
               $ op3 "shl.b32" rOff rRowL (show (bits + 4)) sa
            dst = op3 "add.u32" rDstS rDstS rSwz
                $ op3 "add.u32" rDstS base stage
                $ emitCuteSwizzlePtx sw rOff rSwzT rSwz sb
            sd = op2 "cvt.u64.u32" rdCol rColL (op2 "cvt.u64.u32" rdRow rRowL dst)
        in if lhs then copyVector rdA rdM rdK $ op3 "add.u64" rdCol kbR rdCol $ op3 "add.u64" rdRow rdRowB rdRow sd
           else if tr then copyVector rdB rdN rdK $ op3 "add.u64" rdCol kbR rdCol $ op3 "add.u64" rdRow rdColB rdRow sd
           else copyVector rdB rdK rdN $ op3 "add.u64" rdCol rdColB rdCol $ op3 "add.u64" rdRow kbR rdRow sd
      emitAsyncStage : String -> String -> String -> PtxState -> PtxState
      emitAsyncStage kbR stAOff stBOff s0 =
        let sA = foldl (\s, ch => emitChunk True kbR stAOff ch s) s0 (rangeN p.aChunks)
            sB = foldl (\s, ch => emitChunk False kbR stBOff ch s) sA (rangeN p.bChunks)
        in insn "cp.async.commit_group;" sB
      emitPrologueStage : Nat -> PtxState -> PtxState
      emitPrologueStage stIdx s0 =
        let sa = mov ".u64" rdPreKb (show (stIdx * sc.tileK))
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
                     $ op3 "shl.b32" rOff rRowL (show (snd (rowPackets Swizzle243) + 4))
                     $ op3 "add.u32" rRowL rRowL rLan15
                     $ op3 "add.u32" rRowL rWm (show (mi * 16)) s
                  bRow = if tr
                    then op3 "add.u32" rRowL rRowL rWn
                       $ op3 "add.u32" rRowL rRowL (show (ni * 8))
                       $ op3 "and.b32" rRowL rLane "7"
                       $ op3 "add.u32" rTmp rTmp (show kByte)
                       $ op3 "shl.b32" rTmp rTmp "1"
                       $ op3 "and.b32" rTmp rLane "8" sA
                    else op3 "shl.b32" rTmp rTmp "1"
                       $ op3 "add.u32" rTmp rWn (show (ni * 8))
                       $ op3 "add.u32" rRowL rLan15 (show kHalf) sA
                  sw = if tr then Swizzle243 else Swizzle343
                  bLoad = "ldmatrix.sync.aligned.m8n8.x2" ++ (if tr then "" else ".trans") ++ ".shared.b16"
                  sB = op2 bLoad bs ("[" ++ rDstS ++ "]")
                     $ op3 "add.u32" rDstS rDstS rSwz
                     $ op3 "add.u32" rDstS rSmB0 rStBOff
                     $ emitCuteSwizzlePtx sw rOff rSwzT rSwz
                     $ op3 "or.b32" rOff rOff rTmp
                     $ op3 "shl.b32" rOff rRowL (show (snd (rowPackets sw) + 4)) bRow
              in insn ("mma.sync.aligned.m16n8k16.row.col.f32." ++ mElem ++ "." ++ mElem ++ ".f32 "
                       ++ cs ++ ", " ++ as ++ ", " ++ bs ++ ", " ++ cs ++ ";") sB
        in foldl doTile s0 accs
  -- Prologue prefetches `(stages - 1)` tiles into slots `0 .. stages - 2`.
  -- Inside each loop step, `wait_group (stages - 2)` + `bar.sync 0` both makes
  -- `rStCur` visible (RAW) and confirms all warps finished reading `rStWr` from
  -- the previous step (WAR), so the prefetch into `rStWr` overlaps with MMA on `rStCur`.
  let (hdrL, s48) = freshLbl "mma_k_hdr" (mov ".u64" rdKb "0" s47)
      s49 = foldl (\s, si => emitPrologueStage si s) s48 (rangeN (minus stages 1))
      s50 = op3 "mul.lo.u32" rStBOff rStCur (show p.stageBB)
          $ op3 "mul.lo.u32" rStAOff rStCur (show p.stageBA)
          $ emitAsyncStage rdPreKb rStAOff rStBOff
          $ op3 "mul.lo.u32" rStBOff rStWr (show p.stageBB)
          $ op3 "mul.lo.u32" rStAOff rStWr (show p.stageBA)
          $ op3 "add.u64" rdPreKb rdKb (show ((minus stages 1) * sc.tileK))
          $ insn "bar.sync 0;"
          $ insn ("cp.async.wait_group " ++ show (minus stages 2) ++ ";")
          $ label hdrL s49
      s51 = foldl (\s, ks => emitMmaKStep ks s) s50 (rangeN p.kSteps)
      s52 = insn "cp.async.wait_group 0;"
          $ insn ("@" ++ pHasN ++ " bra " ++ hdrL ++ ";")
          $ op3 "setp.lt.u64" pHasN rdKb rdK
          $ op3 "add.u64" rdKb rdKb (show sc.tileK)
          $ insn ("selp.u32 " ++ rStWr ++ ", 0, " ++ rStWr ++ ", " ++ pWrap ++ ";")
          $ op3 "setp.ge.u32" pWrap rStWr (show stages)
          $ op3 "add.u32" rStWr rStWr "1"
          $ insn ("selp.u32 " ++ rStCur ++ ", 0, " ++ rStCur ++ ", " ++ pWrap ++ ";")
          $ op3 "setp.ge.u32" pWrap rStCur (show stages)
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

emitWarpMma : PtxKernelHeader p -> CheckedContraction p -> AmperePacking -> Either String (PtxLaunchPlan p, PtxState)
emitWarpMma hdr m plan = do
  state <- emitWarpPlan hdr m plan initPtxState
  let stages = m.sched.pipelineStages
      slabs = [Reserve LeftStages (stages * plan.stageBA), Reserve RightStages (stages * plan.stageBB)]
      launch = MkPtxLaunchPlan hdr slabs 16 (RemMmaCpAsyncZeroFill m.sched.tileN m.sched.tileK)
  Right (launch, state)

-- Only a complete session can hand back instructions. Warp 0 allocates
-- and frees the CTA's columns. Lane 0 issues, all four warps await the
-- same epoch, and every lane drains its own row before release.
data TensorPhase = Allocated | Complete | Drained
data Session : TensorPhase -> Type where
  Reserved : PtxState -> Session Allocated
  Finished : PtxState -> Session Complete
  Consumed : PtxState -> Session Drained

writeOps : PtxState -> List String -> PtxState
writeOps = foldl (flip insn)

allocate : AmpereInputTy -> PtxState -> Session Allocated
allocate fmt st = Reserved $ writeOps st
  [ "{", ".reg .u32 %lane, %team, %col, %idx, %off, %tm, %phase, %desc, %addr;"
  , ".reg .u64 %a, %b, %m, %n, %k, %x, %y, %loc, %ptr;"
  , ".reg .pred %leader, %first, %again, %valid, %ready, %acc;"
  , ".reg .b16 %half;", ".reg .b32 %value;"
  , "mov.u32 %lane, %tid.x;", "setp.eq.u32 %leader, %lane, 0;"
  , "setp.lt.u32 %first, %lane, 32;"
  , "@%leader mbarrier.init.shared::cta.b64 [mbar_mma], 1;"
  , "@%first tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [tmem_slot], 64;"
  , "@%first tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;"
  , "fence.proxy.async.shared::cta;", "bar.sync 0;", "ld.shared.u32 %tm, [tmem_slot];"
  , "mov.u32 %idx, %ctaid.y;", "mul.wide.u32 %m, %idx, 128;"
  , "mov.u32 %idx, %ctaid.x;", "mul.wide.u32 %n, %idx, 64;"
  -- No swizzle. K-major 8x8 halfword atoms, with an 8-row stride and
  -- the high half of K immediately after all rows of the low half.
  , "mov.u32 %idx, smem_a;", "shr.u32 %idx, %idx, 4;", "cvt.u64.u32 %a, %idx;"
  , "or.b64 %a, %a, 0x0000400800800000;"
  , "mov.u32 %idx, smem_b;", "shr.u32 %idx, %idx, 4;", "cvt.u64.u32 %b, %idx;"
  , "or.b64 %b, %b, 0x0000400800400000;"
  , "mov.u32 %desc, " ++ (case fmt of AmpereF16 => "0x08100010"; AmpereBF16 => "0x08100490") ++ ";"
  , "mov.u32 %phase, 0;", "mov.u64 %k, 0;", "next_k:"
  ]

-- Each pass covers 128 successive halfwords. The elected engine consumes
-- K-major A and B even when global B has its reduction dimension first.
stageOperand : Bool -> Bool -> Nat -> Nat -> String -> PtxState -> PtxState
stageOperand lhs tr height stride src st =
  let (slab, origin, mask, shift, end) = if lhs then ("smem_a", "%m", "127", "10", "2048")
                                        else ("smem_b", "%n", "63", "9", "1024")
      (row, col) = if lhs || tr then ("%x", "%y") else ("%y", "%x")
      loop = "stage_" ++ slab
  in writeOps st
    [ "mov.u32 %idx, %lane;", loop ++ ":"
    , "shr.u32 %off, %idx, 3;", "and.b32 %off, %off, " ++ mask ++ ";"
    , "cvt.u64.u32 %x, %off;", "add.u64 %x, %x, " ++ origin ++ ";"
    , "and.b32 %off, %idx, 7;", "shr.u32 %col, %idx, " ++ shift ++ ";"
    , "mad.lo.u32 %col, %col, 8, %off;", "cvt.u64.u32 %y, %col;", "add.u64 %y, %y, %k;"
    , "setp.lt.u64 %valid, %x, " ++ show height ++ ";"
    , "mul.lo.u64 %loc, " ++ row ++ ", " ++ show stride ++ ";"
    , "add.u64 %loc, %loc, " ++ col ++ ";", "shl.b64 %loc, %loc, 1;"
    , "add.u64 %ptr, " ++ src ++ ", %loc;", "mov.b16 %half, 0;"
    , "@%valid ld.global.b16 %half, [%ptr];"
    , "mov.u32 %addr, " ++ slab ++ ";", "mad.lo.u32 %addr, %idx, 2, %addr;"
    , "st.shared.b16 [%addr], %half;", "add.u32 %idx, %idx, 128;"
    , "setp.lt.u32 %again, %idx, " ++ end ++ ";", "@%again bra.uni " ++ loop ++ ";"
    ]

multiply : CheckedContraction ProfPtxSm100a -> Bool -> Nat -> String -> String ->
           Session Allocated -> Session Complete
multiply m tr ldB a b (Reserved s) =
  let sa = stageOperand True False m.rows m.lhsStride a s
      sb = stageOperand False tr m.cols ldB b sa
  in Finished $ writeOps sb
    [ "fence.proxy.async.shared::cta;", "bar.sync 0;", "tcgen05.fence::after_thread_sync;"
    , "setp.ne.u64 %acc, %k, 0;"
    , "@%leader tcgen05.mma.cta_group::1.kind::f16 [%tm], %a, %b, %desc, %acc;"
    , "@%leader tcgen05.commit.cta_group::1.mbarrier::arrive::one.b64 [mbar_mma];"
    , "await_mma:", "mbarrier.try_wait.parity.shared::cta.b64 %ready, [mbar_mma], %phase;"
    , "@!%ready bra await_mma;", "tcgen05.fence::after_thread_sync;"
    , "xor.b32 %phase, %phase, 1;", "add.u64 %k, %k, 16;"
    , "setp.lt.u64 %again, %k, " ++ show m.inner ++ ";", "@%again bra.uni next_k;"
    ]

readOutput : CheckedContraction ProfPtxSm100a -> String -> Session Complete -> Session Drained
readOutput m c (Finished st) = Consumed $ writeOps st
  [ "and.b32 %team, %lane, 96;", "shl.b32 %team, %team, 16;", "add.u32 %team, %team, %tm;"
  , "cvt.u64.u32 %x, %lane;", "add.u64 %x, %x, %m;", "setp.lt.u64 %valid, %x, " ++ show m.rows ++ ";"
  , "mul.lo.u64 %x, %x, " ++ show m.outStride ++ ";", "mov.u32 %col, 0;", "next_col:"
  , "add.u32 %addr, %team, %col;", "tcgen05.ld.sync.aligned.32x32b.x1.b32 {%value}, [%addr];"
  , "cvt.u64.u32 %y, %col;", "add.u64 %y, %y, %n;"
  , "setp.lt.and.u64 %ready, %y, " ++ show m.cols ++ ", %valid;"
  , "add.u64 %loc, %x, %y;", "shl.b64 %loc, %loc, 2;", "add.u64 %ptr, " ++ c ++ ", %loc;"
  , "tcgen05.wait::ld.sync.aligned;", "@%ready st.global.b32 [%ptr], %value;"
  , "add.u32 %col, %col, 1;", "setp.lt.u32 %again, %col, 64;", "@%again bra.uni next_col;"
  ]

release : Session Drained -> PtxState
release (Consumed st) = writeOps st
  [ "tcgen05.fence::before_thread_sync;", "bar.sync 0;", "tcgen05.fence::after_thread_sync;"
  , "@%leader mbarrier.inval.shared::cta.b64 [mbar_mma];"
  , "@%first tcgen05.dealloc.cta_group::1.sync.aligned.b32 %tm, 64;", "}", "ret;"
  ]

emitTcGen05 : PtxKernelHeader ProfPtxSm100a -> CheckedContraction ProfPtxSm100a -> TcGen05Packing ->
              Either String (PtxLaunchPlan ProfPtxSm100a, PtxState)
emitTcGen05 hdr m plan = do
  let RhsStrided tr ldB = m.rhsStorage | _ => Left "tcgen05 requires strided inputs"
  unless (natMod m.inner 16 == 0 && m.outStride >= m.cols && plan.tmemCols == 64 &&
          plan.stageBA == 4096 && plan.stageBB == 2048 && plan.kSteps == 1)
     (Left "tcgen05 requires complete K16 panels and a 128x64 CTA with 64 columns")
  st <- loadValidatedParamsP hdr initPtxState
  let param = \slot => do
        let Just id = rootParamIdM (indexKernel hdr.kernel) hdr.kernel.body.root slot
              | Nothing => Left "missing tcgen05 operand"
        lookupRegP st id
  a <- param m.desc.lhsSlot
  b <- param m.desc.rhsSlot
  c <- param m.desc.outBufSlot
  let slabs = [Reserve LeftStages plan.stageBA, Reserve RightStages plan.stageBB, Reserve MbarMma 16, Reserve TmemSlot 16]
      full = multiply m tr ldB a b (allocate plan.inTy st)
  Right (MkPtxLaunchPlan hdr slabs 2 (RemTcGen05Tile 64 16), release (readOutput m c full))

export
emitTensorMma : PtxKernelHeader p -> CheckedContraction p -> Either String (PtxLaunchPlan p, PtxState)
emitTensorMma hdr m = do
  let CkDenseSingle = m.kind | _ => Left "PTX MMA requires a dense product without an epilogue"
  case m.engine of
    AmpereMatrix plan        => emitWarpMma hdr m plan
    BlackwellWarpMatrix plan => emitWarpMma hdr m plan
    TcGen05Matrix plan       => emitTcGen05 hdr m plan
    _ => Left "non-PTX matrix engine"
