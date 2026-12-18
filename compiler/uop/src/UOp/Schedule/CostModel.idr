-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Rank admitted contraction schedules. Cost estimates
||| describe likely traffic and throughput and grant no rewrite permissions.
module UOp.Schedule.CostModel

import UOp.Op
import UOp.Schedule.Spec
import UOp.Schedule.Legality
import UOp.TargetProofs
import UOp.Types

%default total

||| The form determines the number of accumulators, epilogue operations
||| and address registers.
record EpilogueCost where
  constructor MkEpilogueCost
  accMult        : Nat
  epiFlopsPerOut : Nat
  addrRegs       : Nat

epilogueCost : ContractionForm -> EpilogueCost
epilogueCost (FormGateUpGeGlu _) = MkEpilogueCost 2 24 20
epilogueCost _                   = MkEpilogueCost 1 0  16

||| Number of 8x8 MMA subtiles `(tm, tn)` owned by each Metal simdgroup.
simdgroupSubtiles : ContractionSchedule -> (Nat, Nat)
simdgroupSubtiles sched =
  ( max 1 (natDiv sched.tileM (max 1 (sched.sgM * 8)))
  , max 1 (natDiv sched.tileN (max 1 (sched.sgN * 8)))
  )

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
          epi      = epilogueCost desc.form
          accRegs  = 2 * epi.accMult * tm * tn
          inRegsPerMat : Nat = if mmaInputBytes hw desc TileSimdgroupMma == 2 then 1 else 2
          liveInRegs = inRegsPerMat * (tm + 1)
      in accRegs + liveInRegs + epi.addrRegs
    _ => sched.regsPerThread

-- CPU blocks load once per complete tile and once per scalar tail.
-- Staging or direct-register MMA shares each read across a tile.
visits : ContractionTileKind -> Bool -> Nat -> Nat -> Nat
visits TileCpuRegBlock _ orth tile = natDiv orth tile + natMod orth tile
visits kind staged orth tile =
  if staged || kind == TileSimdgroupMma then natCeilDiv orth tile else orth

||| Estimated nanoseconds used only to rank admitted schedules.
export
estimateContractionCost : HwProfile -> ContractionDesc -> ContractionSchedule -> Nat
estimateContractionCost hw desc sched =
  let m       = max 1 desc.mHint
      n       = max 1 desc.nHint
      k       = max 1 desc.kElemsHint
      bm      = max 1 sched.tileM
      bn      = max 1 sched.tileN
      bk      = max 1 sched.tileK
      epi     = epilogueCost desc.form
      staged  = sched.stageLhsSmem || sched.stageRhsSmem
      rowB    = k * tyElemBytes desc.inputTy
      lhsB    = m * rowB * visits sched.tileKind sched.stageLhsSmem n bn
      rhsB    = n * rowB * visits sched.tileKind sched.stageRhsSmem m bm * epi.accMult
      outB    = m * n * tyElemBytes desc.outTy
      totB    = max 1 (lhsB + rhsB + outB)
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
      -- Each operand rounded via half has two widens and a narrowing.
      casts : Nat = if desc.inputRounding == InputViaF16 then 3
                    else if desc.inputTy /= desc.accTy then 1 else 0
      castOps = if sched.tileKind == TileScalarExact
                   then 2 * epi.accMult * m * n * k * casts else 0
      -- Fraction of the modeled peak available to each execution strategy.
      mmaPeak = if mmaInputBytes hw desc sched.tileKind == 2 then hw.peakFp16Gflops else hw.peakFp32Gflops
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
              smBytes  = case hwSharedMemBytes hw.target of
                           Just s  => s
                           Nothing => hw.maxSharedBytes
              limS     = if sched.sharedBytes == 0 then limW
                         else max 1 (natDiv smBytes sched.sharedBytes)
              smRegs : Nat = if hw.hwId == HwPtxSm86 then sm86Limits.regsPerSm else 32768
              limR     = max 1 (natDiv smRegs (max 1 (nThrds * max 1 sched.regsPerThread)))
              ctasSm   = min limW (min limS limR)
              smOcc    = min 100 (natDiv (ctasSm * warpsCta * 100) (max 1 hw.maxWarpsPerSm))
              gridSat  = min 100 (natDiv (totCtas * 100) (max 1 hw.smCount))
          in max 12 (natDiv (min 100 (smOcc * 2) * gridSat) 100)
      -- Barrier synchronization cost per K-tile when staging in threadgroup SRAM (~15ns/barrier)
      barNs : Nat = if staged
                      then natCeilDiv (totCtas * tilesK * 30) (max 1 hw.smCount)
                      else 0
      compNs  = max 1 (natCeilDiv ((padFlops + castOps) * 100) (max 1 (peakG * occPct)))
      memNs   = max 1 (natCeilDiv (totB * 100) (max 1 (hw.memBandwidthGBs * max 35 (min 85 occPct))))
      estNs   = hw.launchOverheadNs + max compNs memNs + natDiv (min compNs memNs) 4 + barNs
  in estNs
