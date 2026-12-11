-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Specialized NVIDIA Ampere `sm_86` (RTX 3090) 4-warp Tensor Core `m16n8k16` GEMM:
||| - 4-warp (128-thread, 2x2 warp) `64x64` / `128x64` CTA tiles (`BK = 32`)
||| - 3-to-4-stage software-pipelined 16B L1-bypass `cp.async.cg.shared.global`
|||   (100% `.cg`, zero `.ca`) with `cp.async.wait_group <stages - 2>`
||| - Zero-padding alignment-preserving CuTe XOR swizzle:
|||   `Swizzle<2,4,3>` on 64B A rows (`off ^ ((off & 0x180) >> 3)`) and
|||   `Swizzle<3,4,3>` on 128B B rows (`off ^ ((off & 0x380) >> 3)`)
||| - `ldmatrix.sync.aligned.m8n8.x4.shared.b16` & `.x2.trans.shared.b16`
||| - `mma.sync.aligned.m16n8k16.row.col.f32.{f16|bf16}.{f16|bf16}.f32`
||| - Inline fused epilogues on fragment accumulators, zero `.local` spills.
module UOp.Emit.PTX.Mma

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Emit.GpuCommon
import UOp.Emit.PTX.Types
import UOp.Op
import UOp.Schedule.Legality
import UOp.Schedule.Spec
import UOp.Types

%default total

public export
slotRegP : IndexedGraph -> RegionId -> PtxState -> Nat -> String
slotRegP ig rootR st sl =
  case rootParamIdM ig rootR sl of
    Just pid => regOf st pid
    Nothing  => "%rd0"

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

dimRegP : GpuKernelSpec -> IndexedGraph -> MmaMatch -> Maybe UOpId -> Nat -> Integer ->
          PtxState -> (String, PtxState)
dimRegP spec ig m mNode scIdx fb st0 =
  case mNode of
    Just u =>
      case constInt64M ig u of
        Just c => if c > 0 then let (d, s1) = r64 st0 in (d, mov ".s64" d (show c) s1) else castOrReg u st0
        Nothing => castOrReg u st0
    Nothing =>
      case listNth scIdx m.scalars of
        Just sl =>
          let r = slotRegP ig spec.body.root st0 sl
              is64 = maybe True (\p => (ptxTyInfo p.ty).is64) (listNth sl spec.params)
          in if is64 then (r, st0) else cvt64 r st0
        Nothing => let (d, s1) = r64 st0 in (d, mov ".s64" d (show fb) s1)
  where
    castOrReg : UOpId -> PtxState -> (String, PtxState)
    castOrReg u s =
      let is64 = maybe True (\nd => (ptxTyInfo nd.ty).is64) (findNodeM ig u)
      in if is64 then (regOf s u, s) else cvt64 (regOf s u) s

emitMatAddr : String -> String -> String -> String -> String -> String -> String -> PtxState -> PtxState
emitMatAddr rdT1 base row stride col sh dst =
  op3 "add.u64" dst base rdT1
  . op3 "shl.b64" rdT1 rdT1 sh
  . op3 "add.s64" rdT1 rdT1 col
  . op3 "mul.lo.s64" rdT1 row stride

||| Emit alignment-preserving CuTe XOR swizzle on a 32-bit shared byte offset:
||| `Swizzle<3,4,3>`: `dst = off ^ ((off & 0x380) >> 3)` (128B B rows, 0 padding)
||| `Swizzle<2,4,3>`: `dst = off ^ ((off & 0x180) >> 3)` (64B A rows, 0 padding)
emitCuteSwizzlePtx : CuteSwizzle -> String -> String -> String -> PtxState -> PtxState
emitCuteSwizzlePtx sw offReg tmpReg dstReg =
  let maskStr = case sw of
                  Swizzle343 => "0x380"
                  Swizzle243 => "0x180"
  in op3 "xor.b32" dstReg offReg tmpReg
     . op3 "shr.u32" tmpReg tmpReg "3"
     . op3 "and.b32" tmpReg offReg maskStr

emitEpiNodesP : IndexedGraph -> (UOpNode -> PtxState -> Either String PtxState) ->
                List UOpId -> PtxState -> Either String PtxState
emitEpiNodesP _ _ [] st = Right st
emitEpiNodesP ig emitStmtFn (u :: us) st =
  case findNodeM ig u of
    Nothing => emitEpiNodesP ig emitStmtFn us st
    Just un => do
      st1 <- emitStmtFn un st
      emitEpiNodesP ig emitStmtFn us st1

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

public export
tryEmitAmpereTensorMma : GpuKernelSpec -> IndexedGraph ->
                         (UOpNode -> PtxState -> Either String PtxState) ->
                         PtxState -> Maybe (Either String PtxState)
tryEmitAmpereTensorMma spec ig emitStmtFn st0 =
  case matchMmaKernel spec ig of
    Nothing => Nothing
    Just m  => Just (emitMma m)
  where
    paramAt : Nat -> GpuKernelParam
    paramAt idx =
      fromMaybe (MkGpuKernelParam ("p" ++ show idx) (TArray 1 TF16) ParamReadOnly)
                (listNth idx spec.params)

    emitMma : MmaMatch -> Either String PtxState
    emitMma m =
      let pA       = paramAt m.aIdx
          pB       = paramAt m.bIdx
          pC       = paramAt m.cIdx
          cElemTy  = arrayElemTy pC.ty
          bf16     = arrayElemTy pA.ty == TBF16 || arrayElemTy pB.ty == TBF16
          mElem    = if bf16 then "bf16" else "f16"
          tc       = fromMaybe (tileConfigForPtx Nothing) spec.tileCfg
          bm       : Nat = if tc.tileM >= 128 then 128 else 64
          bn       : Nat = 64
          bk       : Nat = 32
          stages   : Nat = max 3 (min 4 tc.pipelineStages)
          waitKeep : Nat = minus stages 2                       -- 1 for 3-stage, 2 for 4-stage
          wm       : Nat = natDiv bm 2                          -- 32 (64x64) or 64 (128x64)
          mTiles   : Nat = natDiv wm 16                         -- 2 or 4 m16 tiles per warp
          nTiles   : Nat = 4                                    -- 4 n8 tiles = 32 cols per warp
          aChunks  : Nat = natDiv bm 32                         -- 2 (BM=64) or 4 (BM=128) 16B chunks/thread
          stageBA  : Nat = bm * bk * 2                          -- 4096B (64x32) or 8192B (128x32), 0 padding!
          stageBB  : Nat = bk * bn * 2                          -- 4096B (32x64), 0 padding!
          totalBA  : Nat = stages * stageBA
          totalBB  : Nat = stages * stageBB
          st1 = loadRootParamsP spec ig
                  (addSharedDecl ("  // 4-warp " ++ show bm ++ "x" ++ show bn ++ "x" ++ show bk
                                  ++ " x " ++ show stages ++ "-stage cp.async.cg, CuTe Swizzle<2,4,3>/<3,4,3> (0 padding)")
                    (addSharedDecl ("  .shared .align 16 .b8 smem_b[" ++ show totalBB ++ "];")
                      (addSharedDecl ("  .shared .align 16 .b8 smem_a[" ++ show totalBA ++ "];") st0)))
          rdA = slotRegP ig spec.body.root st1 m.aIdx
          rdB = slotRegP ig spec.body.root st1 m.bIdx
          rdC = slotRegP ig spec.body.root st1 m.cIdx
          nSc = if length m.scalars >= 2 then 1 else 0
          kSc = if length m.scalars >= 3 then 2 else 0
          (rdM, s2) = dimRegP spec ig m m.mNode 0   (cast bm) st1
          (rdN, s3) = dimRegP spec ig m m.nNode nSc (cast bn) s2
          (rdK, s4) = dimRegP spec ig m m.kNode kSc (cast bk) s3
          -- Thread / warp / CTA coordinates (4 warps = 128 threads, 2x2 warp grid)
          (rCx, s5) = r32 s4; (rCy, s6) = r32 s5; (rTid, s7) = r32 s6
          (rWarp, s8) = r32 s7; (rLane, s9) = r32 s8; (rWm, s10) = r32 s9; (rWn, s11) = r32 s10
          (rRowB, s12) = r32 s11; (rColB, s13) = r32 s12
          (rSmA0, s14) = r32 s13; (rSmB0, s15) = r32 s14
          (rStCur, s16) = r32 s15; (rStWr, s16b) = r32 s16; (rStAOff, s17) = r32 s16b; (rStBOff, s18) = r32 s17
          (rOff, s19) = r32 s18; (rSwzT, s20) = r32 s19; (rSwz, s21) = r32 s20
          (rDstS, s22) = r32 s21; (rSz, s23) = r32 s22; (rTmp, s24) = r32 s23
          (rRowL, s25) = r32 s24; (rColL, s26) = r32 s25
          bmShift = if bm == 128 then "7" else "6"
          wmShift = if wm == 64  then "6" else "5"
          s27 = mov ".u32" rStWr (show (minus stages 1))
              $ mov ".u32" rStCur "0"
              $ mov ".u32" rSmB0 "smem_b"
              $ mov ".u32" rSmA0 "smem_a"
              $ op3 "shl.b32" rColB rCx "6"
              $ op3 "shl.b32" rRowB rCy bmShift
              $ op3 "shl.b32" rWn rWn "5"
              $ op3 "and.b32" rWn rWarp "1"
              $ op3 "shl.b32" rWm rWm wmShift
              $ op3 "shr.u32" rWm rWarp "1"
              $ op3 "and.b32" rLane rTid "31"
              $ op3 "shr.u32" rWarp rTid "5"
              $ mov ".u32" rTid "%tid.x"
              $ mov ".u32" rCy "%ctaid.y"
              $ mov ".u32" rCx "%ctaid.x" s26
          -- Allocate fragment registers (0 .local spills!)
          tilePairs = [(mi, ni) | mi <- rangeN mTiles, ni <- rangeN nTiles]
          (accs, s28) = allocTileAccs tilePairs s27
          (a0, s29) = rB32 s28; (a1, s30) = rB32 s29; (a2, s31) = rB32 s30; (a3, s32) = rB32 s31
          (b0, s33) = rB32 s32; (b1, s34) = rB32 s33
          (rdRowB, s35) = cvt64 rRowB s34; (rdColB, s36) = cvt64 rColB s35
          (rdKb, s37) = r64 s36; (rdPreKb, s38) = r64 s37; (rdRow, s39) = r64 s38
          (rdCol, s40) = r64 s39; (rdT1, s41) = r64 s40; (rdSrc, s42) = r64 s41
          (pV, s43) = rP s42; (pCok, s44) = rP s43; (pHasN, s45) = rP s44; (pWrap, s46) = rP s45
          (rLan15, s47) = r32 s46; (rLanHi, s48) = r32 s47
          s49 = op3 "shl.b32" rLanHi rLanHi "4"
              $ op3 "shr.u32" rLanHi rLane "4"
              $ op3 "and.b32" rLan15 rLane "15" s48
          as = "{" ++ a0 ++ ", " ++ a1 ++ ", " ++ a2 ++ ", " ++ a3 ++ "}"
          bs = "{" ++ b0 ++ ", " ++ b1 ++ "}"
          -- Stage 16B-aligned A (Swizzle<2,4,3>, 64B rows) & B (Swizzle<3,4,3>, 128B rows)
          -- via 100% L1-bypass `cp.async.cg.shared.global`!
          emitCopyAChunk : String -> String -> Maybe String -> Nat -> PtxState -> PtxState
          emitCopyAChunk kbR stAOff mGate chIdx s =
            let rowAdd = show (chIdx * 32)
                sa = op3 "shl.b32" rColL rTmp "3"          -- colHalf = (tid & 3) * 8
                   $ op3 "and.b32" rTmp rTid "3"
                   $ op3 "add.u32" rRowL rRowL rowAdd
                   $ op3 "shr.u32" rRowL rTid "2" s
                sb = op3 "or.b32" rOff rOff rTmp           -- raw byteOff = (rowL << 6) | ((tid & 3) << 4)
                   $ op3 "shl.b32" rTmp rTmp "4"
                   $ op3 "shl.b32" rOff rRowL "6" sa
                sc = op3 "add.u32" rDstS rDstS rSwz
                   $ op3 "add.u32" rDstS rSmA0 stAOff
                   $ emitCuteSwizzlePtx Swizzle243 rOff rSwzT rSwz sb
                sd = op2 "cvt.s64.s32" rdCol rColL (op2 "cvt.s64.s32" rdRow rRowL sc)
                se = op3 "and.pred" pV pV pCok
                   $ op3 "setp.lt.s64" pCok rdCol rdK
                   $ op3 "add.s64" rdCol kbR rdCol
                   $ op3 "setp.lt.s64" pV rdRow rdM
                   $ op3 "add.s64" rdRow rdRowB rdRow sd
                sf = maybe se (\g => op3 "and.pred" pV pV g se) mGate
                sg = emitMatAddr rdT1 rdA rdRow rdK rdCol "1" rdSrc sf
            in insn ("cp.async.cg.shared.global [" ++ rDstS ++ "], [" ++ rdSrc ++ "], 16, " ++ rSz ++ ";")
               $ insn ("selp.u32 " ++ rSz ++ ", 16, 0, " ++ pV ++ ";") sg
          emitCopyBChunk : String -> String -> Maybe String -> Nat -> PtxState -> PtxState
          emitCopyBChunk kbR stBOff mGate chIdx s =
            let rowAdd = show (chIdx * 16)
                sa = op3 "shl.b32" rColL rTmp "3"          -- colHalf = (tid & 7) * 8
                   $ op3 "and.b32" rTmp rTid "7"
                   $ op3 "add.u32" rRowL rRowL rowAdd
                   $ op3 "shr.u32" rRowL rTid "3" s
                sb = op3 "or.b32" rOff rOff rTmp           -- raw byteOff = (rowL << 7) | ((tid & 7) << 4)
                   $ op3 "shl.b32" rTmp rTmp "4"
                   $ op3 "shl.b32" rOff rRowL "7" sa
                sc = op3 "add.u32" rDstS rDstS rSwz
                   $ op3 "add.u32" rDstS rSmB0 stBOff
                   $ emitCuteSwizzlePtx Swizzle343 rOff rSwzT rSwz sb
                sd = op2 "cvt.s64.s32" rdCol rColL (op2 "cvt.s64.s32" rdRow rRowL sc)
                se = op3 "and.pred" pV pV pCok
                   $ op3 "setp.lt.s64" pCok rdCol rdN
                   $ op3 "add.s64" rdCol rdColB rdCol
                   $ op3 "setp.lt.s64" pV rdRow rdK
                   $ op3 "add.s64" rdRow kbR rdRow sd
                sf = maybe se (\g => op3 "and.pred" pV pV g se) mGate
                sg = emitMatAddr rdT1 rdB rdRow rdN rdCol "1" rdSrc sf
            in insn ("cp.async.cg.shared.global [" ++ rDstS ++ "], [" ++ rdSrc ++ "], 16, " ++ rSz ++ ";")
               $ insn ("selp.u32 " ++ rSz ++ ", 16, 0, " ++ pV ++ ";") sg
          emitAsyncStage : String -> String -> String -> Maybe String -> PtxState -> PtxState
          emitAsyncStage kbR stAOff stBOff mGate s0 =
            let sA = foldl (\s, ch => emitCopyAChunk kbR stAOff mGate ch s) s0 (rangeN aChunks)
                sB = foldl (\s, ch => emitCopyBChunk kbR stBOff mGate ch s) sA [0, 1]
            in insn "cp.async.commit_group;" sB
          emitPrologueStage : Nat -> PtxState -> PtxState
          emitPrologueStage stIdx s0 =
            let kbVal = show (stIdx * bk)
                sa = op3 "setp.lt.s64" pHasN rdPreKb rdK
                   $ mov ".s64" rdPreKb kbVal
                   $ mov ".u32" rStBOff (show (stIdx * stageBB))
                   $ mov ".u32" rStAOff (show (stIdx * stageBA)) s0
            in emitAsyncStage rdPreKb rStAOff rStBOff (Just pHasN) sa
          emitMmaKStep : Nat -> PtxState -> PtxState
          emitMmaKStep kStep s0 =
            let kHalf = kStep * 16
                kByte = kStep * 32
                doTile : PtxState -> (Nat, Nat, (String, String, String, String)) -> PtxState
                doTile s (mi, ni, (c0, c1, c2, c3)) =
                  let cs = "{" ++ c0 ++ ", " ++ c1 ++ ", " ++ c2 ++ ", " ++ c3 ++ "}"
                      -- ldmatrix A (Swizzle<2,4,3> unswizzle on 64B rows)
                      sA = op2 "ldmatrix.sync.aligned.m8n8.x4.shared.b16" as ("[" ++ rDstS ++ "]")
                         $ op3 "add.u32" rDstS rDstS rSwz
                         $ op3 "add.u32" rDstS rSmA0 rStAOff
                         $ emitCuteSwizzlePtx Swizzle243 rOff rSwzT rSwz
                         $ op3 "or.b32" rOff rOff rTmp
                         $ op3 "add.u32" rTmp rLanHi (show kByte)
                         $ op3 "shl.b32" rOff rRowL "6"
                         $ op3 "add.u32" rRowL rRowL rLan15
                         $ op3 "add.u32" rRowL rWm (show (mi * 16)) s
                      -- ldmatrix B (Swizzle<3,4,3> unswizzle on 128B rows)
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
          cSh = if cElemTy == TF16 || cElemTy == TBF16 then "1" else "2"
          stAcc : String -> String -> String -> PtxState -> Either String PtxState
          stAcc rr rc fv s0 = do
            let (dR,   sa) = cvt64 rr s0
                (dC,   sb) = cvt64 rc sa
                (dDst, sc) = r64 sb
                (sk,   sd) = freshLbl "epi_sk" sc
                (pR,   se) = rP sd; (pC2, sf) = rP se; (pOk, sg) = rP sf
                sh = insn ("@!" ++ pOk ++ " bra " ++ sk ++ ";")
                   $ op3 "and.pred" pOk pR pC2
                   $ op3 "setp.lt.s64" pC2 dC rdN
                   $ op3 "setp.lt.s64" pR dR rdM sg
            (outV, si) <- if isNil m.epiNodes then Right (fv, sh)
                          else do
                            let sj  = unmarkEmittedP m.epiNodes sh
                                sk1 = maybe sj  (\rp => bindP rp dR sj)  m.rowParam
                                sl1 = maybe sk1 (\cp => bindP cp dC sk1) m.colParam
                                sm1 = maybe sl1 (\rn => bindP rn fv sl1) m.redNode
                            sn1 <- emitEpiNodesP ig emitStmtFn m.epiNodes sm1
                            Right (maybe fv (regOf sn1) m.storeVal, sn1)
            Right (label sk $ emitStoreVal cElemTy dDst outV False $ emitMatAddr rdT1 rdC dR rdN dC cSh dDst si)
          storeAllTiles : String -> String -> List (Nat, Nat, (String, String, String, String)) ->
                          PtxState -> Either String PtxState
          storeAllTiles _ _ [] s = Right s
          storeAllTiles rGrp rTg ((mi, ni, (c0, c1, c2, c3)) :: rest) s0 = do
            let (rR0, sa) = r32 s0; (rR1, sb) = r32 sa; (rC0, sc) = r32 sb; (rC1, sd) = r32 sc
                se = op3 "add.s32" rC1 rC0 "1"
                   $ op3 "add.s32" rC0 rC0 rTg
                   $ op3 "add.s32" rC0 rC0 (show (ni * 8))
                   $ op3 "add.s32" rC0 rColB rWn
                   $ op3 "add.s32" rR1 rR0 "8"
                   $ op3 "add.s32" rR0 rR0 rGrp
                   $ op3 "add.s32" rR0 rR0 (show (mi * 16))
                   $ op3 "add.s32" rR0 rRowB rWm sd
            sf <- stAcc rR0 rC0 c0 se
            sg <- stAcc rR0 rC1 c1 sf
            sh <- stAcc rR1 rC0 c2 sg
            si <- stAcc rR1 rC1 c3 sh
            storeAllTiles rGrp rTg rest si
      in let (hdrL, s50) = freshLbl "mma_k_hdr" (mov ".s64" rdKb "0" s49)
             (endL, s51) = freshLbl "mma_k_end" s50
             s52 = brUnless "lt.s64" rdKb rdK endL s51
             -- Prologue: prefetch (stages - 1) K-tiles into ring slots 0..(stages-2)
             s53 = foldl (\s, si => emitPrologueStage si s) s52 (rangeN (minus stages 1))
             -- Main software-pipelined K-loop (rStCur reads oldest stage, rStWr prefetches newest stage)
             s54 = label endL
                 $ insn "cp.async.wait_group 0;"
                 $ insn ("@" ++ pHasN ++ " bra " ++ hdrL ++ ";")
                 $ op3 "setp.lt.s64" pHasN rdKb rdK
                 $ op3 "add.s64" rdKb rdKb (show bk)
                 $ insn ("selp.u32 " ++ rStWr ++ ", 0, " ++ rStWr ++ ", " ++ pWrap ++ ";")
                 $ op3 "setp.ge.u32" pWrap rStWr (show stages)
                 $ op3 "add.u32" rStWr rStWr "1"
                 $ insn ("selp.u32 " ++ rStCur ++ ", 0, " ++ rStCur ++ ", " ++ pWrap ++ ";")
                 $ op3 "setp.ge.u32" pWrap rStCur (show stages)
                 $ op3 "add.u32" rStCur rStCur "1"
                 $ emitAsyncStage rdPreKb rStAOff rStBOff (Just pHasN)
                 $ op3 "mul.lo.u32" rStBOff rStWr (show stageBB)
                 $ op3 "mul.lo.u32" rStAOff rStWr (show stageBA)
                 $ op3 "setp.lt.s64" pHasN rdPreKb rdK
                 $ op3 "add.s64" rdPreKb rdKb (show ((minus stages 1) * bk))
                 $ insn "bar.sync 0;"
                 $ emitMmaKStep 1
                 $ emitMmaKStep 0
                 $ insn "bar.sync 0;"
                 $ insn ("cp.async.wait_group " ++ show waitKeep ++ ";")
                 $ op3 "mul.lo.u32" rStBOff rStCur (show stageBB)
                 $ op3 "mul.lo.u32" rStAOff rStCur (show stageBA)
                 $ label hdrL s53
             -- C-fragment lane offsets matching `UOp.Proof.TensorCore.ampereFragC`
             (rGrp, s55) = r32 s54; (rTg, s56) = r32 s55
             s57 = op3 "shl.b32" rTg rTg "1"
                 $ op3 "and.b32" rTg rLane "3"
                 $ op3 "shr.u32" rGrp rLane "2" s56
         in do
           s58 <- storeAllTiles rGrp rTg accs s57
           Right (insn "ret;" s58)
