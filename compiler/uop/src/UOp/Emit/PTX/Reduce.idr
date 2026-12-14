-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Ampere warp and CTA reductions. The shared extractor supplies the full
||| ordered prelude, lane body and single-writer postlude.
module UOp.Emit.PTX.Reduce

import Data.SortedMap as SM
import UOp.Arena
import UOp.Emit.GpuCommon
import UOp.Emit.PTX.Alu
import UOp.Emit.PTX.Types
import UOp.Op
import UOp.Schedule.Spec
import UOp.Types

%default total

-- One warp per output row, or all warps collaborating on one result. The
-- latter needs a barrier between writing and reading the partials.
public export
data PtxReduction
  = RowPerWarp UOpId UOpId
  | SingleCta (Maybe UOpId)

emitCtaReduce : String -> String -> Nat -> AcOp -> PtxScalarTy -> String -> String ->
                PtxState -> Either String PtxState
emitCtaReduce lane warp nw ac ty acc pad st0 = do
  let (sm, s1) = r64 st0
      (skipWrite, s2) = freshLbl "skip_write" s1
      (skipWarp, s3) = freshLbl "skip_warp" s2
      (skipLoad, s4) = freshLbl "skip_load" s3
      sh = ptxScalarShift ty
      s5 = brUnless "eq.u32" lane "0" skipWrite (mov ".u64" sm "smem" s4)
      (dst, s6) = emitOffAddr32 sm warp sh s5
      s7 = insn "bar.sync 0;" (label skipWrite (emitStoreScalarP ty dst acc True s6))
      s8 = brUnless "lt.u32" lane (show nw) skipLoad
             (mov (ptxScalarMoveTy ty) acc pad (brUnless "eq.u32" warp "0" skipWarp s7))
      (src, s9) = emitOffAddr32 sm lane sh s8
      s10 = label skipLoad (emitLoadIntoScalarP ty acc src ".shared" s9)
  s11 <- emitWarpButterflyP ac ty acc s10
  Right (label skipWarp s11)

-- All lanes in a warp take the same row mask. Tail warps leave before
-- reading the input. In single-CTA mode all lanes reach bar.sync.
export
emitWarpButterflyReducePlan : PtxKernelHeader -> GpuKernelSpec -> IndexedGraph ->
                              WarpReduceMatch -> PtxReduction ->
                              (List UOpId -> PtxState -> Either String PtxState) ->
                              (RegionId -> String -> AcOp -> PtxScalarTy -> PtxState -> Either String PtxState) ->
                              PtxState -> Either String (PtxLaunchPlan, PtxState)
emitWarpButterflyReducePlan hdr spec ig planMatch mode span step st0 = do
  let p = planMatch.reduction
  sc <- parsePtxScalarTy p.red.accTy
  let nw = natDiv hdr.blockX sm86Limits.warpSize
      remMode = case mode of
        RowPerWarp _ _ => RemWarpLockstepMask
        SingleCta _ => RemCtaWarpMask nw
      bytes = spec.sharedMemBytes
      plan = MkPtxLaunchPlan hdr DirReqNtid [] bytes 0 (ptxScalarBytes sc) remMode 0 SM.empty
  s1 <- loadValidatedParamsP hdr ig spec.body.root st0
  let (tid, s2) = r32 s1
      (lane, s3) = r32 s2
      (warp, s4) = r32 s3
      (done, s5) = freshLbl "red_done" s4
      s6 = op3 "shr.u32" warp tid "5"
         $ op3 "and.b32" lane tid "31"
         $ mov ".u32" tid "%tid.x" s5
  (first, stride, s7) <- case mode of
    RowPerWarp row rows => do
      root <- demandP spec.body ig [rows] s6
      limit <- lookupRegP root rows
      let (cta, sa) = r32 root
          (index, sb) = r64 sa
          (w, sd) = r64 sb
          se = bindP row index
             $ brUnless "lt.s64" index limit done
             $ op3 "add.u64" index index w
             $ op2 "cvt.u64.u32" w warp
             $ op3 "mul.wide.u32" index cta (show nw)
             $ mov ".u32" cta "%ctaid.x" sd
      Right (lane, sm86Limits.warpSize, se)
    SingleCta _ =>
      Right (tid, hdr.blockX, addSharedDecl ("  .shared .align 16 .b8 smem[" ++ show bytes ++ "];") s6)
  pre <- span planMatch.preS s7
  s8 <- demandP spec.body ig [p.red.extent, p.red.seed] pre
  limit <- lookupRegP s8 p.red.extent
  seed <- lookupRegP s8 p.red.seed
  pad <- case p.padding of
    ByIdentity x => maybe (Left "unsupported PTX reduction padding") Right (ptxIdentityLit x sc)
    BySeed => Right seed
  let (iv, s9) = r64 s8
      (acc, s10) = allocS (ptxScalarRegClass sc) s9
      (loopStart, s11) = freshLbl "red" s10
      (loopEnd, s12) = freshLbl "red_end" s11
      -- An unsigned cursor can cross INT64_MAX on its final step.
      -- Reject nonpositive extents before entering the unsigned loop.
      s13 = bindP p.ivId iv
          $ brUnless "lt.u64" iv limit loopEnd
          $ label loopStart
          $ brUnless "gt.s64" limit "0" loopEnd
          $ op2 "cvt.u64.u32" iv first
          $ mov (ptxScalarMoveTy sc) acc pad s12
  s14 <- step p.red.bodyId acc p.red.combiner sc s13
  let s15 = label loopEnd (insn ("bra " ++ loopStart ++ ";") (op3 "add.u64" iv iv (show stride) s14))
  s16 <- emitWarpButterflyP p.red.combiner sc acc s15
  s17 <- case mode of
    RowPerWarp _ _ => Right s16
    SingleCta _ => emitCtaReduce lane warp nw p.red.combiner sc acc pad s16
  -- Identity padding is not a substitute for an empty reduction's seed.
  -- Keep its bit pattern even for negative zero or a NaN payload.
  let (value, s18) = allocS (ptxScalarRegClass sc) (brUnless "eq.u32" first "0" done s17)
      (finish, s19) = freshLbl "red_finish" s18
      s20 = brUnless "gt.s64" limit "0" finish (mov (ptxScalarMoveTy sc) value seed s19)
  s21 <- emitCombineScalarP p.red.combiner sc value seed acc s20
  s22 <- span planMatch.postS (bindP p.redId value (label finish s21))
  s23 <- case mode of
    SingleCta (Just rv) => do
      ready <- demandP spec.body ig [rv] s22
      ret <- lookupRegP ready rv
      retSc <- parsePtxScalarTy spec.body.retTy
      Right (emitStoreScalarP retSc ready.outBufReg ret False ready)
    _ => Right s22
  Right (plan, insn "ret;" (label done s23))
