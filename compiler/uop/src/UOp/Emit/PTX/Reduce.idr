-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Sound NVIDIA Ampere `sm_86` `shfl.sync.bfly.b32` warp-butterfly reduction
||| emitter (zero `.local` spills).
|||
||| Floating-point reductions only take this parallel reassociating path when
||| explicitly licensed by `nfReduceReassoc` via `reduceAllowsReassoc` (NEVER
||| implied by `nfFpContract` alone). Every supported element type (`F32`, `F16`,
||| `BF16`, `F64`, `I64`, `U64`, `I32`, `U32`) combines ALL 32 warp lanes (and
||| all CTA warps in single-CTA mode); unsupported type/op combinations or
||| out-of-budget shared memory fail explicitly with `Left` instead of emitting
||| a partial lane-0 result.
module UOp.Emit.PTX.Reduce

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.Emit.PTX.Types
import UOp.Op
import UOp.Schedule.Spec
import UOp.Types

%default total

-- Closed scalar types supporting exact `shfl.sync.bfly.b32` register packing
-- and typed shared-memory warp-partial staging: all PTX floats (`f16`/`bf16`
-- held canonically in `.f32` registers, `f32`, `f64`) plus 32/64-bit integers.
data WarpRedTy
  = WarpRedFloat PtxFloatTy
  | WarpRedInt32 Signedness
  | WarpRedInt64 Signedness

parseWarpRedTy : Ty -> Maybe WarpRedTy
parseWarpRedTy TF16                = Just (WarpRedFloat PF16)
parseWarpRedTy TBF16               = Just (WarpRedFloat PBF16)
parseWarpRedTy TF32                = Just (WarpRedFloat PF32)
parseWarpRedTy TF64                = Just (WarpRedFloat PF64)
parseWarpRedTy (TInt W32 s)        = Just (WarpRedInt32 s)
parseWarpRedTy (TInt W64 s)        = Just (WarpRedInt64 s)
parseWarpRedTy _                   = Nothing

warpRedScalarTy : WarpRedTy -> PtxScalarTy
warpRedScalarTy (WarpRedFloat ft) = PSFloat ft
warpRedScalarTy (WarpRedInt32 s)  = PSInt W32 s
warpRedScalarTy (WarpRedInt64 s)  = PSInt W64 s

warpRedIsFloat : WarpRedTy -> Bool
warpRedIsFloat (WarpRedFloat _) = True
warpRedIsFloat _                = False

acLegalForWarpTy : AcOp -> WarpRedTy -> Bool
acLegalForWarpTy AcAnd t = not (warpRedIsFloat t)
acLegalForWarpTy AcOr  t = not (warpRedIsFloat t)
acLegalForWarpTy AcXor t = not (warpRedIsFloat t)
acLegalForWarpTy _     _ = True

isSignedInt64Ty : Ty -> Bool
isSignedInt64Ty (TInt W64 Signed) = True
isSignedInt64Ty _                 = False

data CtaReduceShape
  = CtaSingleWarp
  | CtaMultiWarp Nat Nat   -- (numWarps in 2..32, smemBytes)

data WarpReduceMode
  = ModeRowPerWarp UOpId UOpId UOpId             -- (outerRangeId, rowParam, rowsNode)
  | ModeSingleCta CtaReduceShape (Maybe UOpId)   -- (ctaShape, implicitOutRetVal)

-- Validated boundary-parsed warp-butterfly reduction plan.
record WarpReducePlan where
  constructor MkWarpReducePlan
  workR  : RegionNode
  bodyR  : RegionNode
  redId  : UOpId
  ac     : AcOp
  redTy  : WarpRedTy
  ivId   : UOpId
  extId  : UOpId
  iniId  : UOpId
  preS   : List UOpId
  postS  : List UOpId
  mode   : WarpReduceMode

isDescOfRgn : IndexedGraph -> Nat -> RegionId -> RegionId -> Bool
isDescOfRgn _  Z     _     _   = False
isDescOfRgn ig (S k) child anc =
  if child == anc then True
  else case findRgnM ig child of
    Nothing => False
    Just rn => case rn.parent of
      Nothing => False
      Just p  => isDescOfRgn ig k p anc

stmtChildRgn : UOpNode -> Maybe RegionId
stmtChildRgn nd =
  case nd.arg of
    ArgRange _ r  => Just r
    ArgReduce _ r => Just r
    ArgRegion r   => Just r
    _             => Nothing

isForbiddenWarpOp : Op -> Bool
isForbiddenWarpOp OpAlloc     = True
isForbiddenWarpOp OpBarrier   = True
isForbiddenWarpOp OpShuffle   = True
isForbiddenWarpOp OpMma       = True
isForbiddenWarpOp OpAsyncCopy = True
isForbiddenWarpOp _           = False

isGpuParallelAxis : AxisKind -> Bool
isGpuParallelAxis AxisGlobal = True
isGpuParallelAxis AxisLocal  = True
isGpuParallelAxis AxisWarp   = True
isGpuParallelAxis _          = False

noDirectJoinOrLoop : IndexedGraph -> List UOpId -> Bool
noDirectJoinOrLoop ig = all ok
  where
    ok : UOpId -> Bool
    ok u = case findNodeM ig u of
             Just n  => n.op /= OpJoin && n.op /= OpLoop
             Nothing => False

emitReduceCountedLoopP : String -> String -> String -> String ->
                         (PtxState -> Either String PtxState) ->
                         PtxState -> Either String PtxState
emitReduceCountedLoopP pfx iv limit step emitBody st0 = do
  let (hdr, s1) = freshLbl (pfx ++ "_hdr") st0
      (end, s2) = freshLbl (pfx ++ "_end") s1
      s3        = brUnless "lt.s64" iv limit end (label hdr s2)
  s4 <- emitBody s3
  Right (label end (insn ("bra " ++ hdr ++ ";") (op3 "add.s64" iv iv step s4)))

data WarpReduceOutcome
  = WarpNotApplicable
  | WarpReject String
  | WarpReady WarpReducePlan

isUnitReturn : IndexedGraph -> UOpNode -> Bool
isUnitReturn ig term =
  term.op == OpReturn &&
  case term.src of
    []  => True
    [v] => case findNodeM ig v of
             Just vn => vn.ty == TUnit
             Nothing => False
    _   => False

parseWarpReduceOutcome : GpuKernelSpec -> IndexedGraph -> WarpReduceOutcome
parseWarpReduceOutcome spec ig =
  case matchWarpReduceKernel spec ig of
    Nothing => WarpNotApplicable
    Just wm =>
      -- Explicit `nfReduceReassoc` check (NEVER `nfFpContract` alone).
      if not (reduceAllowsReassoc wm.redNd) then WarpNotApplicable
      else case wm.redNd.arg of
        ArgReduce ac bodyId =>
          if bodyId /= wm.bodyR.rgnId then WarpNotApplicable
          else case parseWarpRedTy wm.redNd.ty of
            Nothing =>
              if wm.workR.rgnId == spec.body.root then
                WarpReject ("PTX warp-butterfly reduction unsupported for element type " ++ show wm.redNd.ty)
              else WarpNotApplicable
            Just rty =>
              if not (acLegalForWarpTy ac rty) then
                WarpReject ("PTX warp-butterfly reduction op '" ++ acOpName ac
                            ++ "' is illegal for element type " ++ show wm.redNd.ty)
              else checkStructure wm ac rty
        _ => WarpNotApplicable
  where
    checkStructure : WarpReduceMatch -> AcOp -> WarpRedTy -> WarpReduceOutcome
    checkStructure wm ac rty =
      case checkCommon wm ac rty of
        Nothing => WarpNotApplicable
        Just (extId, iniId, ivId, preS, postS, workTerm, numWarps) =>
          let fg = spec.body
              (gxRule, _, _) = launchGridRules spec.launch
          in if wm.workR.rgnId == fg.root then
               checkSingleCta wm ac rty extId iniId ivId preS postS workTerm numWarps gxRule
             else
               checkRowPerWarp wm ac rty extId iniId ivId preS postS workTerm
      where
        checkCommon : WarpReduceMatch -> AcOp -> WarpRedTy ->
                      Maybe (UOpId, UOpId, UOpId, List UOpId, List UOpId, UOpNode, Nat)
        checkCommon wm' _ _ = do
          let fg = spec.body
              (gxRule, gyRule, gzRule) = launchGridRules spec.launch
              gridXOk = case gxRule of
                          AxisConst n      => n >= 1 && spec.gridX == n
                          AxisParamDiv _ d => d >= 1 && spec.gridX <= sm86Limits.maxGridX
                          AxisUnresolved   => spec.gridX >= 1
          [extId, iniId] <- pure wm'.redNd.src | _ => Nothing
          [ivId] <- pure wm'.bodyR.params | _ => Nothing
          extNd <- findNodeM ig extId
          iniNd <- findNodeM ig iniId
          ivNd <- findNodeM ig ivId
          bodyTerm <- findNodeM ig wm'.bodyR.term
          workTerm <- findNodeM ig wm'.workR.term
          [bodyRetId] <- pure bodyTerm.src | _ => Nothing
          bodyRetNd <- findNodeM ig bodyRetId
          guard (isSignedInt64Ty extNd.ty && iniNd.ty == wm'.redNd.ty && isSignedInt64Ty ivNd.ty)
          guard (bodyTerm.op == OpReturn && bodyRetNd.ty == wm'.redNd.ty && workTerm.op == OpReturn)
          guard (spec.blockY == 1 && spec.blockZ == 1)
          guard (spec.blockX >= sm86Limits.warpSize && spec.blockX <= sm86Limits.maxThreadsPerBlock
                 && natMod spec.blockX sm86Limits.warpSize == 0)
          guard (gridXOk && spec.gridY == 1 && spec.gridZ == 1
                 && gyRule == AxisConst 1 && gzRule == AxisConst 1)
          guard (nthList wm'.redPos wm'.workR.stmts == Just wm'.redNd.nodeId)
          guard (not (any (\n => isForbiddenWarpOp n.op) fg.nodes))
          guard (noDirectJoinOrLoop ig wm'.workR.stmts && noDirectJoinOrLoop ig wm'.bodyR.stmts)
          let rLim         = S (length fg.regions)
              numWarps     = natDiv spec.blockX sm86Limits.warpSize
              preS         = take wm'.redPos wm'.workR.stmts
              postS        = drop (S wm'.redPos) wm'.workR.stmts
              preChildRgns = mapMaybe (\u => findNodeM ig u >>= stmtChildRgn) preS
              storeUnsafe : UOpNode -> Bool
              storeUnsafe n =
                n.op == OpStore &&
                (isDescOfRgn ig rLim n.home wm'.bodyR.rgnId
                 || elem n.nodeId preS
                 || any (\pr => isDescOfRgn ig rLim n.home pr) preChildRgns)
          guard (not (any storeUnsafe fg.nodes))
          pure (extId, iniId, ivId, preS, postS, workTerm, numWarps)

        checkSingleCta : WarpReduceMatch -> AcOp -> WarpRedTy -> UOpId -> UOpId -> UOpId ->
                         List UOpId -> List UOpId -> UOpNode -> Nat -> GridAxisRule -> WarpReduceOutcome
        checkSingleCta wm' ac' rty' extId iniId ivId preS postS workTerm numWarps gxRule =
          let fg = spec.body
              hasPar = any (\n => case n.arg of ArgRange ax _ => isGpuParallelAxis ax; _ => False) fg.nodes
          in if not (isNothing wm'.rowParam && isNothing wm'.rowsNode
                     && spec.gridX == 1 && gxRule == AxisConst 1 && not hasPar)
               then WarpNotApplicable
             else
               let ctaE : Either String CtaReduceShape
                   ctaE = if numWarps == 1 then Right CtaSingleWarp
                          else
                            let smBytes = alignUpNat (numWarps * ptxScalarBytes (warpRedScalarTy rty')) sm86Limits.sharedAlignBytes
                            in if smBytes > sm86Limits.maxStaticSharedBytes then
                                 Left ("PTX CTA warp reduction requires " ++ show smBytes
                                       ++ " B static .shared, exceeding sm_86 48 KiB limit")
                               else if smBytes > spec.sharedMemBytes then
                                 Left ("PTX CTA warp reduction requires " ++ show smBytes
                                       ++ " B static .shared, exceeding kernel spec sharedMemBytes="
                                       ++ show spec.sharedMemBytes)
                               else Right (CtaMultiWarp numWarps smBytes)
               in case ctaE of
                    Left err => WarpReject err
                    Right ctaShape =>
                      let impOutM : Maybe (Maybe UOpId)
                          impOutM = if ig.hasImplicitOut then
                                      case workTerm.src of
                                        [rv] => Just (Just rv)
                                        _    => Nothing
                                    else Just Nothing
                      in case impOutM of
                           Nothing => WarpNotApplicable
                           Just impOut =>
                             WarpReady (MkWarpReducePlan wm'.workR wm'.bodyR wm'.redNd.nodeId ac' rty'
                                                         ivId extId iniId preS postS (ModeSingleCta ctaShape impOut))

        checkRowPerWarp : WarpReduceMatch -> AcOp -> WarpRedTy -> UOpId -> UOpId -> UOpId ->
                          List UOpId -> List UOpId -> UOpNode -> WarpReduceOutcome
        checkRowPerWarp wm' ac' rty' extId iniId ivId preS postS workTerm =
          case rowPlan of
            Nothing => WarpNotApplicable
            Just p  => WarpReady p
          where
            rowPlan : Maybe WarpReducePlan
            rowPlan = do
              let fg = spec.body
              rp <- wm'.rowParam
              rNd <- wm'.rowsNode
              rootR <- findRgnM ig fg.root
              [outerRngId] <- pure rootR.stmts | _ => Nothing
              outerRng <- findNodeM ig outerRngId
              rootTerm <- findNodeM ig rootR.term
              rpNd <- findNodeM ig rp
              rNdNode <- findNodeM ig rNd
              guard (outerRng.op == OpRange
                     && outerRng.arg == ArgRange AxisGlobal wm'.workR.rgnId
                     && outerRng.src == [rNd])
              guard (isUnitReturn ig rootTerm && isUnitReturn ig workTerm && not ig.hasImplicitOut)
              guard (wm'.workR.parent == Just fg.root && wm'.workR.params == [rp])
              guard (isSignedInt64Ty rpNd.ty && isSignedInt64Ty rNdNode.ty)
              let extraParallel : UOpNode -> Bool
                  extraParallel n =
                    n.nodeId /= outerRngId &&
                    case n.arg of
                      ArgRange ax _ => isGpuParallelAxis ax
                      _             => False
              guard (not (any extraParallel fg.nodes))
              pure (MkWarpReducePlan wm'.workR wm'.bodyR wm'.redNd.nodeId ac' rty'
                                     ivId extId iniId preS postS (ModeRowPerWarp outerRngId rp rNd))

warpReduceLaunchPlan : PtxKernelHeader -> GpuKernelSpec -> WarpReducePlan -> PtxLaunchPlan
warpReduceLaunchPlan hdr spec p =
  let scTy = warpRedScalarTy p.redTy
      (shBytes, remMode) = case p.mode of
        ModeSingleCta (CtaMultiWarp nw smB) _ => (smB, RemCtaWarpMask nw)
        _                                     => (0,   RemWarpLockstepMask)
  in MkPtxLaunchPlan
       hdr
       DirReqNtid
       []
       shBytes
       0
       (ptxScalarBytes scTy)
       remMode
       (launchGridRules spec.launch)
       0
       SM.empty

lookupRedReg : PtxState -> UOpId -> String -> Either String String
lookupRedReg st u what =
  case lookupRegP st u of
    Right r => Right r
    Left _  => Left ("PTX warp reduction missing emitted register for " ++ what ++ " (v" ++ show u ++ ")")

-- Single-use CTA-wide reduction across `2..32` warps into lane 0 of warp 0.
-- Shared memory is written once per warp and read once by warp 0, making
-- inter-reduction WAR hazards unrepresentable.
emitCtaReduce : String -> String -> Nat -> AcOp -> PtxScalarTy -> String -> String ->
                PtxState -> Either String (String, PtxState)
emitCtaReduce rLane rWarp numWarps ac scTy val rdSm st0 = do
  let mvTy      = ptxScalarMoveTy scTy
      sh        = ptxScalarShift scTy
      (tmp, s1) = allocS (ptxScalarRegClass scTy) st0
      (skS, s2) = freshLbl "tgs" s1
      (skW, s3) = freshLbl "tgw" s2
      (skL, s4) = freshLbl "tgl" s3
  s5 <- emitWarpButterflyP ac scTy tmp (mov mvTy tmp val s4)
  let s6 = brUnless "eq.u32" rLane "0" skS s5
      (stAddr, s7) = emitOffAddr32 rdSm rWarp sh s6
      s8 = insn "bar.sync 0;" (label skS (emitStoreScalarP scTy stAddr tmp True s7))
      s9 = brUnless "lt.u32" rLane (show numWarps) skL
             (emitInitIdentityP ac scTy tmp (brUnless "eq.u32" rWarp "0" skW s8))
      (ldAddr, s10) = emitOffAddr32 rdSm rLane sh s9
      s11 = label skL (emitLoadIntoScalarP scTy tmp ldAddr ".shared" s10)
  s12 <- emitWarpButterflyP ac scTy tmp s11
  Right (tmp, label skW s12)

emitWarpReducePlan : PtxKernelHeader -> GpuKernelSpec -> IndexedGraph -> WarpReducePlan ->
                     (RegionId -> List UOpId -> PtxState -> Either String PtxState) ->
                     (RegionId -> String -> AcOp -> PtxScalarTy -> PtxState -> Either String PtxState) ->
                     PtxState -> Either String PtxState
emitWarpReducePlan hdr spec ig p emitSpanFn emitRedStepFn st0 = do
  let scTy = warpRedScalarTy p.redTy
  s1 <- loadValidatedParamsP hdr ig spec.body.root st0
  case p.mode of
       ModeRowPerWarp _ rp rowsId => do
         -- Flush root pure nodes (constants, views, rows/ext/init) before entering `workR`.
         s2 <- emitSpanFn spec.body.root [] s1
         rdRows <- lookupRedReg s2 rowsId "rows extent"
         let (rCta, s3) = r32 s2; (rNc, s4) = r32 s3; (rNt, s5) = r32 s4
             (rTid, s6) = r32 s5; (rLane, s7) = r32 s6; (rWarp, s8) = r32 s7; (rWpb, s9) = r32 s8
             (rdRow, s10) = r64 s9; (rdRowStep, s11) = r64 s10; (rdWarp64, s12) = r64 s11
             (acc, s13) = allocS (ptxScalarRegClass scTy) s12
             (rdIv, s14) = r64 s13
             s15 = bindP rp rdRow
                 $ op3 "mul.wide.u32" rdRowStep rNc rWpb
                 $ op3 "add.u64" rdRow rdRow rdWarp64
                 $ op2 "cvt.u64.u32" rdWarp64 rWarp
                 $ op3 "mul.wide.u32" rdRow rCta rWpb
                 $ op3 "shr.u32" rWpb rNt "5"
                 $ op3 "shr.u32" rWarp rTid "5"
                 $ op3 "and.b32" rLane rTid "31"
                 $ mov ".u32" rTid "%tid.x"
                 $ mov ".u32" rNt "%ntid.x"
                 $ mov ".u32" rNc "%nctaid.x"
                 $ mov ".u32" rCta "%ctaid.x" s14
         -- Grid-stride loop over rows: every warp handles `row, row + gridWarps, ...`
         -- in warp-uniform lockstep so all 32 lanes always enter `shfl.sync` together.
         s16 <- emitReduceCountedLoopP "wrow" rdRow rdRows rdRowStep (\sl => do
                  sa <- emitSpanFn p.workR.rgnId p.preS sl
                  extReg <- lookupRedReg sa p.extId "reduction extent"
                  iniReg <- lookupRedReg sa p.iniId "reduction init"
                  let sb = bindP p.ivId rdIv
                         $ op2 "cvt.u64.u32" rdIv rLane
                         $ emitInitIdentityP p.ac scTy acc sa
                  sc <- emitReduceCountedLoopP "rred" rdIv extReg "32"
                          (\lp => emitRedStepFn p.bodyR.rgnId acc p.ac scTy lp) sb
                  sd0 <- emitWarpButterflyP p.ac scTy acc sc
                  let (rowContL, sd) = freshLbl "row_cont" sd0
                  se0 <- emitCombineScalarP p.ac scTy acc iniReg acc (brUnless "eq.u32" rLane "0" rowContL sd)
                  sf <- emitSpanFn p.workR.rgnId p.postS (bindP p.redId acc se0)
                  Right (label rowContL sf)) s15
         Right (insn "ret;" s16)
       ModeSingleCta ctaShape impOutVal => do
         let s2 = case ctaShape of
                    CtaSingleWarp => s1
                    CtaMultiWarp _ smBytes =>
                      addSharedDecl ("  .shared .align 16 .b8 smem[" ++ show smBytes ++ "];") s1
         s3 <- emitSpanFn spec.body.root p.preS s2
         extReg <- lookupRedReg s3 p.extId "reduction extent"
         iniReg <- lookupRedReg s3 p.iniId "reduction init"
         let (rNt, s4) = r32 s3; (rTid, s5) = r32 s4
             (rdIdx, s6) = r64 s5; (rdStr, s7) = r64 s6
             (acc, s8) = allocS (ptxScalarRegClass scTy) s7
             (doneL, s9) = freshLbl "red_done" s8
             s10 = bindP p.ivId rdIdx
                 $ emitInitIdentityP p.ac scTy acc
                 $ op2 "cvt.u64.u32" rdStr rNt
                 $ op2 "cvt.u64.u32" rdIdx rTid
                 $ mov ".u32" rTid "%tid.x"
                 $ mov ".u32" rNt "%ntid.x" s9
         s11 <- emitReduceCountedLoopP "red" rdIdx extReg rdStr
                  (\lp => emitRedStepFn p.bodyR.rgnId acc p.ac scTy lp) s10
         (resAcc, s12) <- case ctaShape of
               CtaSingleWarp => map (\s => (acc, s)) (emitWarpButterflyP p.ac scTy acc s11)
               CtaMultiWarp numWarps _ =>
                 let (rLane, sa) = r32 s11; (rWarp, sb) = r32 sa; (rdSm, sc) = r64 sb
                     sd = mov ".u64" rdSm "smem"
                        $ op3 "shr.u32" rWarp rTid "5"
                        $ op3 "and.b32" rLane rTid "31" sc
                 in emitCtaReduce rLane rWarp numWarps p.ac scTy acc rdSm sd
         s13 <- emitCombineScalarP p.ac scTy resAcc iniReg resAcc (brUnless "eq.u32" rTid "0" doneL s12)
         s14 <- emitSpanFn spec.body.root p.postS (bindP p.redId resAcc s13)
         s15 <- case impOutVal of
                  Nothing => Right s14
                  Just rv => do
                    rvReg <- lookupRedReg s14 rv "implicit return value"
                    retSc <- parsePtxScalarTy spec.body.retTy
                    Right (emitStoreScalarP retSc s14.outBufReg rvReg False s14)
         Right (insn "ret;" (label doneL s15))

public export
tryEmitWarpButterflyReducePlan : PtxKernelHeader -> GpuKernelSpec -> IndexedGraph ->
                                 (RegionId -> List UOpId -> PtxState -> Either String PtxState) ->
                                 (RegionId -> String -> AcOp -> PtxScalarTy -> PtxState -> Either String PtxState) ->
                                 PtxState -> Maybe (Either String (PtxLaunchPlan, PtxState))
tryEmitWarpButterflyReducePlan hdr spec ig emitSpanFn emitRedStepFn st0 =
  case parseWarpReduceOutcome spec ig of
    WarpNotApplicable => Nothing
    WarpReject err    => Just (Left err)
    WarpReady plan    => Just $ do
      lPlan <- validatePtxLaunchPlan (warpReduceLaunchPlan hdr spec plan)
      st1   <- emitWarpReducePlan hdr spec ig plan emitSpanFn emitRedStepFn st0
      Right (lPlan, st1)

public export
tryEmitWarpButterflyReduce : PtxKernelHeader -> GpuKernelSpec -> IndexedGraph ->
                             (RegionId -> List UOpId -> PtxState -> Either String PtxState) ->
                             (RegionId -> String -> AcOp -> PtxScalarTy -> PtxState -> Either String PtxState) ->
                             PtxState -> Maybe (Either String PtxState)
tryEmitWarpButterflyReduce hdr spec ig emitSpanFn emitRedStepFn st0 =
  map (map Builtin.snd) (tryEmitWarpButterflyReducePlan hdr spec ig emitSpanFn emitRedStepFn st0)
