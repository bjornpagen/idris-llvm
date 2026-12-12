-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Analytical Roofline + Latency + Occupancy Cost Model for `ValidSchedule`.
|||
||| Uses exact fixed-point `Nat` arithmetic (deterministic across Chez & native LLVM)
||| to model both compute-bound dense GEMM/Attention and memory/launch-bound
||| batch=1 GEMV/Softmax/LayerNorm across Apple M6, AMD Zen 3, Metal M6, and PTX sm_86.
module UOp.Schedule.CostModel

import Data.List
import UOp.Op
import UOp.Schedule.Spec
import UOp.Schedule.Legality
import UOp.Types

%default total

public export
data Bottleneck
  = ComputeBound
  | MemoryBound
  | LaunchBound
  | OccupancyBound

public export
Eq Bottleneck where
  ComputeBound   == ComputeBound   = True
  MemoryBound    == MemoryBound    = True
  LaunchBound    == LaunchBound    = True
  OccupancyBound == OccupancyBound = True
  _              == _              = False

public export
Show Bottleneck where
  show ComputeBound   = "ComputeBound"
  show MemoryBound    = "MemoryBound"
  show LaunchBound    = "LaunchBound"
  show OccupancyBound = "OccupancyBound"

||| Analytical roofline and wall-clock latency breakdown for a verified schedule.
||| `arithmeticIntensityX100` stores FLOPs/byte scaled by 100 (e.g. 3250 = 32.50 FLOP/B).
public export
record CostEstimate where
  constructor MkCostEstimate
  totalFlops              : Nat
  globalBytes             : Nat
  sharedBytes             : Nat
  arithmeticIntensityX100 : Nat
  computeCycles           : Nat
  memCycles               : Nat
  launchOverheadNs        : Nat
  occupancyPct            : Nat
  estimatedNs             : Nat
  achievedGflops          : Nat
  bottleneck              : Bottleneck

public export
Eq CostEstimate where
  a == b = a.totalFlops              == b.totalFlops
        && a.globalBytes             == b.globalBytes
        && a.sharedBytes             == b.sharedBytes
        && a.arithmeticIntensityX100 == b.arithmeticIntensityX100
        && a.computeCycles           == b.computeCycles
        && a.memCycles               == b.memCycles
        && a.launchOverheadNs        == b.launchOverheadNs
        && a.occupancyPct            == b.occupancyPct
        && a.estimatedNs             == b.estimatedNs
        && a.achievedGflops          == b.achievedGflops
        && a.bottleneck              == b.bottleneck

public export
showFixed2 : Nat -> String
showFixed2 x100 =
  let whole = natDiv x100 100
      frac  = natMod x100 100
      fStr  = if frac < 10 then "0" ++ show frac else show frac
  in show whole ++ "." ++ fStr

public export
Show CostEstimate where
  show c = show c.bottleneck
        ++ " | " ++ show c.achievedGflops ++ " GFLOP/s"
        ++ " | " ++ showFixed2 (natDiv c.estimatedNs 10) ++ " us"
        ++ " | AI=" ++ showFixed2 c.arithmeticIntensityX100 ++ " F/B"
        ++ " | occ=" ++ show c.occupancyPct ++ "%"
        ++ " | shmem=" ++ show c.sharedBytes ++ "B"

-- Helper queries over `SchedState`

prodExtents : List AxisState -> Nat
prodExtents = foldl (\acc, a => acc * a.origExtent) 1

prodSpatialExtents : List AxisState -> Nat
prodSpatialExtents = foldl (\acc, a => if a.role == AxisSpatial then acc * a.origExtent else acc) 1

lookupStaged : Nat -> List StagedTile -> Maybe StagedTile
lookupStaged _ [] = Nothing
lookupStaged idx (s :: ss) = if s.operandIdx == idx then Just s else lookupStaged idx ss

axisReuseFor : HwProfile -> Bool -> AxisState -> Nat
axisReuseFor hw isStaged ax =
  let regReuse = max 1 (ax.upcastFactor * ax.unrollFactor)
  in if hw.isGpu then
       if isStaged then
         -- Staged in on-chip shared/threadgroup SRAM: full tile-factor reuse across the CTA
         max regReuse (if ax.tileFactor > 1 then ax.tileFactor else 1)
       else
         -- Unstaged GPU global access: register blocking + modest L2 tile locality
         let l2Reuse = if ax.tileFactor > 1 then min 8 (max 2 (natDiv ax.tileFactor 8)) else 1
         in min ax.origExtent (max (min 4 regReuse) l2Reuse)
     else
       -- CPU L1/L2 cache hierarchy: cache tiling up to L1-friendly tile size + register blocking
       let cacheReuse = if ax.tileFactor > 1 then min 64 ax.tileFactor else 1
       in min ax.origExtent (max cacheReuse regReuse)

otherAxesTrafficMult : HwProfile -> Bool -> Nat -> Nat -> Nat -> List AxisState -> Nat
otherAxesTrafficMult _ _ _ _ _ [] = 1
otherAxesTrafficMult hw isStaged rAx cAx idx (ax :: rest) =
  let tailMult = otherAxesTrafficMult hw isStaged rAx cAx (S idx) rest
  in if idx == rAx || idx == cAx then tailMult
     else
       let reuse = max 1 (axisReuseFor hw isStaged ax)
           trips = natCeilDiv ax.origExtent reuse
       in trips * tailMult

operandGlobalBytes : HwProfile -> SchedState -> Nat -> OperandSpec -> Nat
operandGlobalBytes hw st opIdx op =
  let rExt = case nthList op.rowAxis st.axes of Just a => a.origExtent; Nothing => 1
      cExt = case nthList op.colAxis st.axes of Just a => a.origExtent; Nothing => 1
      uniqueB = rExt * cExt * op.elemBytes
      isStaged = case lookupStaged opIdx st.staged of Just _ => True; Nothing => False
      mult0 = otherAxesTrafficMult hw isStaged op.rowAxis op.colAxis 0 st.axes
      -- On-chip L2/L3/SLC residency absorbs inter-CTA refetches when operand fits in L2
      -- and the kernel is tiled/staged (never invents reuse when mult0 == 1, e.g. GEMV-b1!).
      hasTiling = isStaged || any (\a => a.tileFactor > 1) st.axes
      mult = if hasTiling && mult0 > 1 && uniqueB * 2 <= hw.l2CacheBytes
               then max 2 (natCeilDiv mult0 4)
               else mult0
  in uniqueB * mult

sumOperandBytes : HwProfile -> SchedState -> Nat -> List OperandSpec -> Nat
sumOperandBytes _ _ _ [] = 0
sumOperandBytes hw st idx (op :: ops) =
  operandGlobalBytes hw st idx op + sumOperandBytes hw st (S idx) ops

hasBankConflictRisk : HwProfile -> KernelShape -> SchedState -> Bool
hasBankConflictRisk hw shape st =
  hw.sharedBanks >= 32 && any risky st.staged
  where
    risky : StagedTile -> Bool
    risky tile =
      tile.padElems == 0 &&
      case nthList tile.operandIdx shape.operands of
        Nothing => False
        Just op =>
          let cTile = case nthList op.colAxis st.axes of Just a => activeExtent a; Nothing => 1
              rowStrideBytes = cTile * op.elemBytes
          in rowStrideBytes >= 32 && natMod rowStrideBytes 32 == 0

countGridBlocks : HwProfile -> KernelShape -> SchedState -> Nat
countGridBlocks hw shape st =
  let spatialBlocks = foldl stepSpatial 1 st.axes
      splitKBlocks  = foldl stepSplitK  1 st.axes
  in max 1 (spatialBlocks * splitKBlocks)
  where
    stepSpatial : Nat -> AxisState -> Nat
    stepSpatial acc ax =
      if ax.role == AxisSpatial then
        let blks = if ax.binding == AxisThread && not hw.isGpu
                     then min ax.origExtent hw.smCount
                     else
                       let tileW = if ax.tileFactor > 1 then ax.tileFactor
                                   else if ax.binding == AxisGlobal then 1
                                   else if ax.binding == AxisLocal then min ax.origExtent 32
                                   else ax.origExtent
                       in natCeilDiv ax.origExtent (max 1 tileW)
        in acc * max 1 blks
      else acc

    stepSplitK : Nat -> AxisState -> Nat
    stepSplitK acc ax =
      if ax.role == AxisReduction && ax.tileFactor > 1 &&
         (ax.binding == AxisWarp || shape.kind == KGemvBatch1)
        then acc * min 16 (natCeilDiv ax.origExtent ax.tileFactor)
        else acc

computeOccupancyParts : HwProfile -> KernelShape -> SchedState -> (Nat, Nat, Nat)
computeOccupancyParts hw shape st =
  let blocks = countGridBlocks hw shape st
  in if not hw.isGpu then
       -- Multi-core CPU utilization across available performance cores
       let hasThread = any (\a => a.binding == AxisThread || a.tileFactor > 1) st.axes
           effBlocks = if hasThread then blocks else 1
           gridSat   = max 8 (min 100 (natDiv (effBlocks * 100) (max 1 hw.smCount)))
       in (gridSat, max 15 gridSat, gridSat)
     else
       let warpsPerBlock = max 1 (natCeilDiv st.threadsPerGroup (max 1 hw.warpWidth))
           limByWarps    = max 1 (natDiv hw.maxWarpsPerSm warpsPerBlock)
           limByShared   = if st.sharedBytes == 0 then limByWarps
                           else max 1 (natDiv hw.maxSharedBytes st.sharedBytes)
           -- Register file per SM: 65536 32-bit registers on PTX / 32768 on Metal
           smRegFile : Nat = if hw.hwId == HwPtxSm86 then 65536 else 32768
           regsPerBlock  = max 1 (st.threadsPerGroup * st.regsPerThread)
           limByRegs     = max 1 (natDiv smRegFile regsPerBlock)
           blocksPerSm   = min limByWarps (min limByShared limByRegs)
           activeWarps   = min hw.maxWarpsPerSm (blocksPerSm * warpsPerBlock)
           smOcc         = max 10 (min 100 (natDiv (activeWarps * 100) (max 1 hw.maxWarpsPerSm)))
           -- Grid saturation: launching too few CTAs leaves SMs idle
           gridSat       = max 10 (min 100 (natDiv (blocks * 100) (max 1 hw.smCount)))
           -- Little's Law saturation: cp.async double-buffering hides memory latency at
           -- ~25% warp occupancy (CUTLASS sm_86 regime), vs ~40% without async copy.
           smSatKnee : Nat = if st.pipelineStages >= 2 then 25 else 40
           smEff         = min 100 (natDiv (smOcc * 100) smSatKnee)
           effScale      = max 15 (natDiv (smEff * gridSat) 100)
           rawOcc        = max 5 (natDiv (smOcc * gridSat) 100)
       in (rawOcc, effScale, gridSat)

computePeakAndEff : HwProfile -> KernelShape -> SchedState -> (Nat, Nat)
computePeakAndEff hw shape st =
  let elemB    = tyElemBytes shape.elemTy
      upProd   = foldl (\acc, a => acc * a.upcastFactor) 1 st.axes
      unProd   = foldl (\acc, a => acc * a.unrollFactor) 1 st.axes
      hasTiled = any (\a => a.tileFactor > 1) st.axes
      hasKTile = any (\a => a.role == AxisReduction && a.tileFactor > 1) st.axes
      hasMma   = case st.mmaTile of Just _ => True; Nothing => False
      stagedCnt = length st.staged
  in if hasMma then
       let peak = hw.peakFp16Gflops
           eff : Nat =
             if hw.isGpu then
               let base : Nat = if stagedCnt >= 2 then 72
                                else if stagedCnt == 1 then 52
                                else 28
                   kBon : Nat = if hasKTile then 10 else 0
                   dbBon : Nat = if st.pipelineStages >= 2 then 10 else 0
                   unBon : Nat = if unProd >= 2 then 4 else 0
               in min 96 (base + kBon + dbBon + unBon)
             else
               -- Apple M6 SME2 matrix outer-product engine
               let base : Nat = if hasTiled then 74 else 45
                   kBon : Nat = if hasKTile then 10 else 0
                   unBon : Nat = if unProd >= 2 then 8 else 0
               in min 94 (base + kBon + unBon)
       in (peak, eff)
     else
       let peak = hw.peakFp32Gflops
           eff : Nat =
             if hw.isGpu then
               let hasBind = any (\a => a.binding == AxisGlobal || a.binding == AxisLocal || a.binding == AxisWarp) st.axes
                   base : Nat = if hasBind then 48 else 22
                   vBon : Nat = min 24 (upProd * 6)
                   uBon : Nat = min 14 (unProd * 4)
                   sBon : Nat = if stagedCnt > 0 then 8 else 0
               in min 92 (base + vBon + uBon + sBon)
             else
               let simdLanes = max 1 (natDiv hw.simdWidthBytes (max 1 elemB))
                   vecUtil   = min 100 (natDiv (upProd * 100) simdLanes)
                   base      = max 12 (natDiv (vecUtil * 70) 100)
                   uBon : Nat = min 16 (unProd * 4)
                   tBon : Nat = if hasTiled then 10 else 0
               in min 94 (base + uBon + tBon)
       in (peak, eff)

computeMemEffPct : HwProfile -> KernelShape -> SchedState -> Nat
computeMemEffPct hw shape st =
  let upProd   = foldl (\acc, a => acc * a.upcastFactor) 1 st.axes
      hasWarp  = any (\a => a.binding == AxisWarp) st.axes
      hasGlob  = any (\a => a.binding == AxisGlobal || a.binding == AxisLocal) st.axes
      hasKTile = any (\a => a.role == AxisReduction && a.tileFactor > 1) st.axes
      hasTiled = any (\a => a.tileFactor > 1) st.axes
  in if hw.isGpu then
       let base : Nat = if hasGlob || hasWarp || not (isNil st.staged) then 54 else 30
           -- 128-bit coalesced vector loads (`UpcastAxis`) saturate GDDR6X / Unified Memory
           vecBon : Nat = min 22 (if upProd >= 4 then 22 else if upProd >= 2 then 14 else 0)
           -- Warp reduction / split-K unlocks memory-level parallelism on GEMV/Softmax/LayerNorm
           redBon : Nat = if hasWarp then 12 else 0
           kBon   : Nat = if hasKTile && shape.kind == KGemvBatch1 then 8 else 0
           asyncB : Nat = if st.pipelineStages >= 2 then 6 else 0
       in min 94 (base + vecBon + redBon + kBon + asyncB)
     else
       let base : Nat = 45
           vecBon : Nat = min 28 (if upProd >= 4 then 28 else if upProd >= 2 then 16 else 0)
           tBon   : Nat = if hasTiled || hasKTile then 15 else 0
       in min 92 (base + vecBon + tBon)

||| Evaluate the analytical roofline + latency model on a proof-carrying `ValidSchedule`.
||| Bound strictly to the exact `(hw, shape)` checked by `checkSchedule`.
public export
estimateCost : (hw : HwProfile) -> (shape : KernelShape) ->
               ValidSchedule hw shape -> CostEstimate
estimateCost hw shape vs =
  let st          = vs.state
      elemB       = tyElemBytes shape.elemTy
      iterProd    = prodExtents st.axes
      spatialProd = prodSpatialExtents st.axes
      epiFlops    = length shape.epilogues * spatialProd * 2
      totalFlops  = iterProd * shape.flopsPerIter + epiFlops
      -- Input reads (with tiling/SRAM reuse)
      inBytesBase = sumOperandBytes hw st 0 shape.operands
      -- 2-pass reduction (unfused) reads inputs twice; OnlineReduceFusion reads once!
      passMult : Nat = if shape.reducePair /= PairNone && not st.onlineFused then 2 else 1
      inBytes     = inBytesBase * passMult
      -- Output write
      outBytes    = spatialProd * elemB
      -- Unfused epilogues add an extra global read + write + bias pass per epilogue
      unfusedEpis = minus (length shape.epilogues) (length st.fusedEpilogues)
      epiBytes    = unfusedEpis * (spatialProd * elemB * 2 + 4096)
      -- FlashAttention quadratic N x N HBM score materialization unless SRAM-tiled + online-fused
      sramAttn    = st.onlineFused && (if hw.isGpu then length st.staged >= 2 else any (\a => a.tileFactor > 1) st.axes)
      quadBytes : Nat =
        if shape.hasQuadScoreMat && not sramAttn then
          let nSeq = case nthList 0 st.axes of Just a => a.origExtent; Nothing => 1
          in nSeq * nSeq * elemB * 4
        else 0
      globalBytes = max 1 (inBytes + outBytes + epiBytes + quadBytes)
      aiX100      = natDiv (totalFlops * 100) globalBytes

      -- Occupancy & Little's Law saturation scaling
      (occPct, effOccScale, _) = computeOccupancyParts hw shape st
      (peakG, compEff) = computePeakAndEff hw shape st
      memEff      = computeMemEffPct hw shape st

      bankRisk    = hasBankConflictRisk hw shape st
      rawCompNs   = natCeilDiv (totalFlops * 100) (max 1 (peakG * compEff))
      compBankPen = if bankRisk then natDiv rawCompNs 4 else 0
      compNs      = max 1 (natCeilDiv ((rawCompNs + compBankPen) * 100) effOccScale)

      rawMemNs    = natCeilDiv (globalBytes * 100) (max 1 (hw.memBandwidthGBs * memEff))
      bankPenNs   = if bankRisk then natDiv rawMemNs 4 else 0
      memNs       = max 1 (natCeilDiv ((rawMemNs + bankPenNs) * 100) effOccScale)

      -- Pipeline overlap: cp.async double-buffering hides memory latency behind MMA compute
      domNs       = max compNs memNs
      subNs       = min compNs memNs
      overlapDiv : Nat = if st.pipelineStages >= 2 then 8 else 3
      kernelNs    = domNs + natDiv subNs overlapDiv

      -- Kernel launch overhead (unfused epilogues / 2-pass softmax / unfused attention launch extra kernels!)
      extraLaunches = unfusedEpis
                    + (if shape.reducePair /= PairNone && not st.onlineFused then 1 else 0)
                    + (if shape.hasQuadScoreMat && not sramAttn then 1 else 0)
      launchNs    = hw.launchOverheadNs * (1 + extraLaunches)
      estNs       = max 1 (launchNs + kernelNs)
      gflops      = natDiv totalFlops estNs

      bneck : Bottleneck =
        if launchNs * 2 >= estNs then LaunchBound
        else if occPct < 25 then OccupancyBound
        else if compNs >= memNs then ComputeBound
        else MemoryBound
  in MkCostEstimate
       totalFlops globalBytes st.sharedBytes aiX100
       compNs memNs launchNs occPct estNs gflops bneck

||| Total ordering helper: True iff `a` is strictly preferred over `b`.
public export
costBetter : CostEstimate -> CostEstimate -> Bool
costBetter a b =
  if a.estimatedNs /= b.estimatedNs then a.estimatedNs < b.estimatedNs
  else if a.achievedGflops /= b.achievedGflops then a.achievedGflops > b.achievedGflops
  else a.globalBytes < b.globalBytes

-- 2. Contraction Roofline Cost Model (Actual Bytes, Decodes, Barriers, Occupancy, Small-Group Tails)

data OperandSide = SideLhs | SideRhs

||| Epilogue cost parameters derived once from `ContractionEpilogue`:
||| accumulator/RHS multiplicity, per-output epilogue ALU ops, and Metal address/temp registers.
record EpilogueCost where
  constructor MkEpilogueCost
  accMult        : Nat
  epiFlopsPerOut : Nat
  addrRegs       : Nat

epilogueCost : ContractionEpilogue -> EpilogueCost
epilogueCost CEpiGeGluHalf = MkEpilogueCost 2 24 20
epilogueCost _             = MkEpilogueCost 1 0  16

||| Number of 8x8 MMA subtiles `(tm, tn)` owned by each Metal simdgroup.
simdgroupSubtiles : ContractionSchedule -> (Nat, Nat)
simdgroupSubtiles sched =
  ( max 1 (natDiv sched.tileM (max 1 (sched.sgM * 8)))
  , max 1 (natDiv sched.tileN (max 1 (sched.sgN * 8)))
  )

||| True iff the hardware MMA tile executes native 16-bit inputs at `peakFp16Gflops`
||| (and packs two elements per 32-bit input register on Apple Silicon).
||| Transposed layouts still execute at native 16-bit throughput; BF16 is native
||| on `HwMetalM6` (`simdgroup_bfloat8x8`) and widened to F32 on `HwMetalM2Max`.
public export
isNativeHalfMma : HwProfile -> ContractionDesc -> ContractionTileKind -> Bool
isNativeHalfMma _  _    TileAmpereMma    = True
isNativeHalfMma hw desc TileSimdgroupMma =
  let lEl = reprElemTy desc.lhs.repr
      rEl = reprElemTy desc.rhs.repr
  in (lEl == TF16 && rEl == TF16)
     || (lEl == TBF16 && rEl == TBF16 && hw.hwId == HwMetalM6)
isNativeHalfMma _  _    _                = False

||| Estimated 32-bit register count per thread for a contraction schedule.
||| For `TileSimdgroupMma`, derives live FP32 accumulator registers (`2` regs per 8x8 tile),
||| live input matrix registers (`mA[TM]` + `mB`, `1` reg/mat for native half vs `2` for F32/widened BF16),
||| and epilogue/addressing registers; other tile kinds preserve `sched.regsPerThread`.
public export
estimateContractionRegs : HwProfile -> ContractionDesc -> ContractionSchedule -> Nat
estimateContractionRegs hw desc sched =
  case sched.tileKind of
    TileSimdgroupMma =>
      let (tm, tn) = simdgroupSubtiles sched
          epi      = epilogueCost desc.epilogue
          accRegs  = 2 * epi.accMult * tm * tn
          inRegsPerMat : Nat = if isNativeHalfMma hw desc TileSimdgroupMma then 1 else 2
          liveInRegs = inRegsPerMat * (tm + 1)
      in accRegs + liveInRegs + epi.addrRegs
    _ => sched.regsPerThread

||| Packed rows consume whole 32-bit words and a scale per K group. Round
||| each separately before multiplying by the number of rows and tile visits.
contractionOperandBytes : ContractionDesc -> ContractionSchedule -> OperandSide -> ContractionOperand -> Nat
contractionOperandBytes desc sched side op =
  let m    = max 1 desc.mHint
      n    = max 1 desc.nHint
      k    = max 1 desc.kElemsHint
      rowB = reprRowBytes k op.repr
      epi  = epilogueCost desc.epilogue
      calc : Nat -> Nat -> Nat -> Bool -> Nat -> Nat
      calc rows orth tileO staged opMult =
        -- Staging in shared SRAM or direct-register Metal simdgroup tiling reuses
        -- each tile across the CTA's orthogonal output extent.
        let hasTileReuse = staged || sched.tileKind == TileSimdgroupMma
            -- A CPU block loads each operand once. Cleanup is scalar, so
            -- each remaining column makes one more visit to the LHS.
            trips        = if sched.tileKind == TileCpuRegBlock
                             then natDiv orth tileO + natMod orth tileO
                             else if hasTileReuse then natCeilDiv orth tileO else orth
            idxB : Nat   = case op.addr of
                             AddrDirect               => 0
                             AddrRowIndexed _         => m * 4 * (if hasTileReuse then natCeilDiv n (max 1 sched.tileN) else n)
                             AddrGroupIndexed _ _ _ _ => m * 8
        in rows * rowB * max 1 trips * opMult + idxB
  in case side of
       SideLhs => calc m n (max 1 sched.tileN) sched.stageLhsSmem 1
       SideRhs => calc n m (max 1 sched.tileM) sched.stageRhsSmem epi.accMult

||| Exact E2M1/sub-byte element decode count across the whole contraction:
||| - Untiled two-packed: `2 * M * N * K`
||| - Tiled cooperative two-packed: `(ceil(N/BN)*M + ceil(M/BM)*N) * K` (per tile: `(BM+BN)*K`)
||| - Tiled cooperative right-packed: `ceil(M/BM) * N * K` (per tile: `BN*K`)
public export
contractionDecodeOps : ContractionDesc -> ContractionSchedule -> Nat
contractionDecodeOps desc sched =
  let m    = max 1 desc.mHint
      n    = max 1 desc.nHint
      k    = max 1 desc.kElemsHint
      bm   = max 1 sched.tileM
      bn   = max 1 sched.tileN
      lhsD = if isPackedRepr desc.lhs.repr
               then (if sched.stageLhsSmem then natCeilDiv n bn * m * k else m * n * k)
               else 0
      rhsD = if isPackedRepr desc.rhs.repr
               then (if sched.stageRhsSmem then natCeilDiv m bm * n * k else m * n * k)
               else 0
  in lhsD + rhsD

||| Evaluate a verified `ContractionSchedule` on `(hw, desc)`, returning
||| `(estimatedNs, estDecodeOps, estBytesMoved)` using actual packed/scale traffic,
||| decode ALU cost, small-tile masking waste, barrier cost, and occupancy.
public export
estimateContractionCost : HwProfile -> ContractionDesc -> ContractionSchedule -> (Nat, Nat, Nat)
estimateContractionCost hw desc sched =
  let m       = max 1 desc.mHint
      n       = max 1 desc.nHint
      k       = max 1 desc.kElemsHint
      bm      = max 1 sched.tileM
      bn      = max 1 sched.tileN
      bk      = max 1 sched.tileK
      epi     = epilogueCost desc.epilogue
      staged  = sched.stageLhsSmem || sched.stageRhsSmem
      lhsB    = contractionOperandBytes desc sched SideLhs desc.lhs
      rhsB    = contractionOperandBytes desc sched SideRhs desc.rhs
      outB    = m * n * tyElemBytes desc.outTy
      totB    = max 1 (lhsB + rhsB + outB)
      decOps  = contractionDecodeOps desc sched
      -- Padded tile work accounts for wasted lanes on small/irregular M groups!
      tilesM  = natCeilDiv m bm
      tilesN  = natCeilDiv n bn
      tilesK  = natCeilDiv k bk
      padM    = if sched.tileKind == TileCpuRegBlock then m else tilesM * bm
      padN    = if sched.tileKind == TileCpuRegBlock then n else tilesN * bn
      -- Direct-register Metal WMMA advances in 8-wide K steps plus one tail step;
      -- staged MMA emitters iterate over full K tiles.
      padK : Nat = case sched.tileKind of
                     TileSimdgroupMma => if staged then tilesK * bk else natCeilDiv k 8 * 8
                     TileAmpereMma    => tilesK * bk
                     TileScalarExact  => k
                     TileCpuRegBlock  => k
      padFlops = 2 * epi.accMult * padM * padN * padK + epi.epiFlopsPerOut * padM * padN
      -- Each E2M1 nibble decode costs ~12 bitwise/float ALU ops; scale multiply adds 2 unless factored
      decAluPerElem : Nat = if sched.factorGroupScale then 10 else 13
      decFlops = decOps * decAluPerElem
      -- Each scalar widening consumes an ALU operation per product.
      -- Native half-input MMA already includes conversion in its throughput.
      widenOps = if sched.tileKind == TileScalarExact && desc.accTy == TF32
                    then m * n * k * length (filter needsWiden [desc.lhs.repr, desc.rhs.repr])
                    else 0
      -- Fraction of the modeled peak available to each execution strategy.
      mmaPeak = if isNativeHalfMma hw desc sched.tileKind then hw.peakFp16Gflops else hw.peakFp32Gflops
      peakG : Nat = case sched.tileKind of
                      TileSimdgroupMma =>
                        if staged then max 1 (natDiv (mmaPeak * 75) 100)
                        else
                          -- Direct-register L1 load-to-MMA ratio per 8-wide K step
                          let (tm, tn)    = simdgroupSubtiles sched
                              mmas        = epi.accMult * tm * tn
                              loads       = tm + epi.accMult * tn
                              regReusePct = natDiv (100 * 2 * mmas) (max 1 (2 * mmas + loads))
                          in max 1 (natDiv (mmaPeak * regReusePct) 100)
                      TileAmpereMma       => max 1 (natDiv (mmaPeak * 75) 100)
                      TileScalarExact     => max 1 (natDiv (hw.peakFp32Gflops * 12) 100)
                      TileCpuRegBlock     => max 1 (natDiv (hw.peakFp32Gflops * 65) 100)
      -- Occupancy / CTA saturation
      nThrds  = max 1 (sched.threadsX * sched.threadsY)
      totCtas = tilesM * tilesN
      occPct : Nat =
        if not hw.isGpu then 100
        else
          let warpsCta = max 1 (natCeilDiv nThrds (max 1 hw.warpWidth))
              limW     = max 1 (natDiv hw.maxWarpsPerSm warpsCta)
              limS     = if sched.sharedBytes == 0 then limW
                         else max 1 (natDiv hw.maxSharedBytes sched.sharedBytes)
              smRegs : Nat = if hw.hwId == HwPtxSm86 then 65536 else 32768
              limR     = max 1 (natDiv smRegs (max 1 (nThrds * max 1 sched.regsPerThread)))
              ctasSm   = min limW (min limS limR)
              smOcc    = min 100 (natDiv (ctasSm * warpsCta * 100) (max 1 hw.maxWarpsPerSm))
              gridSat  = min 100 (natDiv (totCtas * 100) (max 1 hw.smCount))
          in max 12 (natDiv (min 100 (smOcc * 2) * gridSat) 100)
      -- Barrier synchronization cost per K-tile when staging in threadgroup SRAM (~15ns/barrier)
      barNs : Nat = if staged
                      then natCeilDiv (totCtas * tilesK * 30) (max 1 hw.smCount)
                      else 0
      compNs  = max 1 (natCeilDiv ((padFlops + decFlops + widenOps) * 100) (max 1 (peakG * occPct)))
      memNs   = max 1 (natCeilDiv (totB * 100) (max 1 (hw.memBandwidthGBs * max 35 (min 85 occPct))))
      estNs   = hw.launchOverheadNs + max compNs memNs + natDiv (min compNs memNs) 4 + barNs
  in (estNs, decOps, totB)
  where
    needsWiden : OperandRepr -> Bool
    needsWiden r = let ty = reprElemTy r in ty == TF16 || ty == TBF16

-- 3. Weight Storage Layout & Amortization Cost Model

||| Price a candidate `WeightStorageLayout` for a contraction schedule and weight
||| lifetime. Models row-major DRAM/TLB row-stride stalls, transposed page-crossing
||| across large vocabulary or wide-K rows, and one-time blocked-N `[padN/bn, K, bn]`
||| packing amortized across `life.reuseCount` plus persistent extra memory when
||| original weights must be retained (e.g., tied input/output embeddings).
public export
priceWeightLayout : HwProfile -> ContractionDesc -> ContractionSchedule ->
                    LayoutLifetime -> WeightStorageLayout -> WeightLayoutChoice
priceWeightLayout hw desc sched life layout =
  let k         = max 1 desc.kElemsHint
      n         = max 1 desc.nHint
      elemB     = tyElemBytes (reprElemTy desc.rhs.repr)
      reuse     = max 1 life.reuseCount
      (baseGemmNs, _, _) = estimateContractionCost hw desc sched
      mkUnpacked : Nat -> WeightLayoutChoice
      mkUnpacked stridePenPct =
        let gemmNs = natDiv (baseGemmNs * stridePenPct) 100
        in MkWeightLayoutChoice layout 0 0 0 0 gemmNs gemmNs reuse
  in case layout of
       WLayoutRowMajor =>
         -- Row-major B[K, N] strides `n * elemB` bytes between consecutive K steps;
         -- wide strides (>32 KiB / >128 KiB) thrash L1/TLB across K tiles.
         let rowBytes = n * elemB
             penPct : Nat =
               if rowBytes <= 32768 then 100
               else if rowBytes <= 131072 then 135
               else 180
         in mkUnpacked penPct
       WLayoutTransposed =>
         -- Transposed B[N, K] is coalesced along K when `k * elemB <= 16384`,
         -- but crosses pages across N rows when `n >= 65536` (huge vocab) or
         -- per-row K bytes exceed a 16 KiB page.
         let penPct : Nat = if n >= 65536 || k * elemB > 16384 then 125 else 100
         in mkUnpacked penPct
       WLayoutBlockedN bn =>
         let effBn      = max 1 bn
             padN       = natCeilDiv n effBn * effBn
             wBytes     = k * padN * elemB
             packBytes  = 2 * wBytes
             -- Bytes divided by GB/s equals nanoseconds directly.
             packEstNs  = natDiv packBytes (max 1 hw.memBandwidthGBs) + hw.launchOverheadNs
             amortNs    = natDiv packEstNs reuse
             extraBytes = if life.isTiedEmbedding || not life.canDropOriginal then wBytes else 0
             gemmNs     = baseGemmNs
             totNs      = gemmNs + amortNs
         in MkWeightLayoutChoice (WLayoutBlockedN effBn) packBytes extraBytes
              packEstNs amortNs gemmNs totNs reuse

||| Strict preference order over priced weight layouts:
||| minimum `totalAmortizedNs`, breaking ties by smaller `persistentExtraBytes`,
||| then smaller `packBytes`.
public export
layoutChoiceBetter : WeightLayoutChoice -> WeightLayoutChoice -> Bool
layoutChoiceBetter a b =
  if a.totalAmortizedNs /= b.totalAmortizedNs then a.totalAmortizedNs < b.totalAmortizedNs
  else if a.persistentExtraBytes /= b.persistentExtraBytes then a.persistentExtraBytes < b.persistentExtraBytes
  else a.packBytes < b.packBytes

||| Select the minimum amortized-cost `WeightLayoutChoice` among row-major,
||| transposed, and N-blocked (`max 64 sched.tileN`) storage layouts.
||| Because ties prefer smaller `persistentExtraBytes` then `packBytes`, packing
||| is never chosen unless its amortized GEMM savings strictly beat packing cost.
public export
selectWeightLayout : HwProfile -> ContractionDesc -> ContractionSchedule ->
                     LayoutLifetime -> WeightLayoutChoice
selectWeightLayout hw desc sched life =
  let cRow   = priceWeightLayout hw desc sched life WLayoutRowMajor
      cTrans = priceWeightLayout hw desc sched life WLayoutTransposed
      cBlk   = priceWeightLayout hw desc sched life (WLayoutBlockedN (max 64 sched.tileN))
      pick : WeightLayoutChoice -> WeightLayoutChoice -> WeightLayoutChoice
      pick best cand = if layoutChoiceBetter cand best then cand else best
  in pick (pick cRow cTrans) cBlk
