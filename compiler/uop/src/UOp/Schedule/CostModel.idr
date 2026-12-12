-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Rank admitted contraction schedules and weight layouts. Cost estimates
||| describe likely traffic and throughput and grant no rewrite permissions.
module UOp.Schedule.CostModel

import Data.List
import UOp.Op
import UOp.Schedule.Spec
import UOp.Schedule.Legality
import UOp.Types

%default total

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
