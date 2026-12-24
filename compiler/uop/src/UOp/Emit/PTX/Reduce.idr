-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Unified NVIDIA PTX (`sm_86` / `sm_100a` / `sm_120a`) warp and CTA reductions.
||| The shared extractor supplies the full ordered prelude, lane body and single-writer postlude.
module UOp.Emit.PTX.Reduce

import UOp.Arena
import UOp.Emit.GpuCommon
import UOp.Emit.PTX.Alu
import UOp.Emit.PTX.Types
import UOp.Op
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types

%default total

public export
data PtxReduction
  = RowPerWarp UOpId UOpId
  | SingleCta (Maybe UOpId)

emitCtaReduce : String -> String -> Nat -> AcOp -> PtxScalarTy -> String -> String ->
                PtxState -> Either String PtxState
emitCtaReduce lane warp nw ac ty acc pad st0 = do
  let (sm, s1) = r64 st0
      (skipWrite, s2) = freshLbl "skip_write" s1
      (skipWarp, s3)  = freshLbl "skip_warp" s2
      (skipLoad, s4)  = freshLbl "skip_load" s3
      sh = ptxScalarShift ty
      s5 = brUnless "eq.u32" lane "0" skipWrite (mov ".u64" sm (sharedName WarpSums) s4)
      (dst, s6) = emitOffAddr32 sm warp sh s5
      s7 = insn "bar.sync 0;" (label skipWrite (emitStoreScalarP ty dst acc True s6))
      s8 = brUnless "lt.u32" lane (show nw) skipLoad
             (mov (ptxScalarMoveTy ty) acc pad (brUnless "eq.u32" warp "0" skipWarp s7))
      (src, s9) = emitOffAddr32 sm lane sh s8
      s10 = label skipLoad (emitLoadIntoScalarP ty acc src ".shared" s9)
  s11 <- emitWarpButterflyP ac ty acc s10
  Right (label skipWarp s11)

export
emitWarpButterflyReducePlan : {profile : GpuProfileId} ->
                              PtxKernelHeader profile ->
                              WarpReduceMatch -> PtxReduction ->
                              (List UOpId -> PtxState -> Either String PtxState) ->
                              (RegionId -> String -> AcOp -> PtxScalarTy -> PtxState -> Either String PtxState) ->
                              PtxState -> Either String (PtxLaunchPlan profile, PtxState)
emitWarpButterflyReducePlan hdr planMatch mode span step st0 = do
  let ig   = indexKernel hdr.kernel
      warp = (gpuLimits profile).group.subgroupWidth
      p    = planMatch.reduction
  sc <- parsePtxScalarTy p.red.accTy
  let nw = natDiv hdr.kernel.blockX warp
      remMode = case mode of
        RowPerWarp _ _ => RemWarpLockstepMask
        SingleCta _    => RemCtaWarpMask nw
      scratch : List PtxSharedAlloc
      scratch = case mode of
        RowPerWarp _ _ => []
        SingleCta _    => [Reserve WarpSums (nw * ptxScalarBytes sc)]
      plan : PtxLaunchPlan profile
      plan = MkPtxLaunchPlan hdr scratch (ptxScalarBytes sc) remMode
  s1 <- loadValidatedParamsP hdr st0
  let (tid, s2) = r32 s1
      (lane, s3) = r32 s2
      (warpR, s4) = r32 s3
      (done, s5) = freshLbl "red_done" s4
      s6 = op3 "shr.u32" warpR tid "5"
         $ op3 "and.b32" lane tid "31"
         $ mov ".u32" tid "%tid.x" s5
  (first, stride, s7) <- case mode of
    RowPerWarp row rows => do
      root <- demandP hdr.kernel.body ig [rows] s6
      limit <- lookupRegP root rows
      let (cta, sa) = r32 root
          (index, sb) = r64 sa
          (w, sd) = r64 sb
          se = bindP row index
             $ brUnless "lt.s64" index limit done
             $ op3 "add.u64" index index w
             $ op2 "cvt.u64.u32" w warpR
             $ op3 "mul.wide.u32" index cta (show nw)
             $ mov ".u32" cta "%ctaid.x" sd
      Right (lane, warp, se)
    SingleCta _ =>
      Right (tid, hdr.kernel.blockX, s6)
  pre <- span planMatch.preS s7
  s8 <- demandP hdr.kernel.body ig [p.red.extent, p.red.seed] pre
  limit <- lookupRegP s8 p.red.extent
  seed <- lookupRegP s8 p.red.seed
  pad <- case p.padding of
    ByIdentity x => maybe (Left "unsupported PTX reduction padding") Right (ptxIdentityLit x sc)
    BySeed       => Right seed
  let (iv, s9) = r64 s8
      (acc, s10) = allocS (ptxScalarRegClass sc) s9
      (loopStart, s11) = freshLbl "red" s10
      (loopEnd, s12)   = freshLbl "red_end" s11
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
    SingleCta _    => emitCtaReduce lane warpR nw p.red.combiner sc acc pad s16
  let (value, s18) = allocS (ptxScalarRegClass sc) (brUnless "eq.u32" first "0" done s17)
      (finish, s19) = freshLbl "red_finish" s18
      s20 = brUnless "gt.s64" limit "0" finish (mov (ptxScalarMoveTy sc) value seed s19)
  s21 <- emitCombineScalarP p.red.combiner sc value seed acc s20
  s22 <- span planMatch.postS (bindP p.redId value (label finish s21))
  s23 <- case mode of
    SingleCta (Just rv) => do
      ready <- demandP hdr.kernel.body ig [rv] s22
      ret <- lookupRegP ready rv
      retSc <- parsePtxScalarTy hdr.kernel.body.retTy
      Right (emitStoreScalarP retSc ready.outBufReg ret False ready)
    _ => Right s22
  Right (plan, insn "ret;" (label done s23))
