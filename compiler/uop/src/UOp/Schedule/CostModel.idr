-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Verified externally-measured schedule winners and non-authoritative work
||| summaries. All speculative heuristic latency/register ranking is deleted.
module UOp.Schedule.CostModel

import Decidable.Equality
import UOp.Op
import UOp.Schedule.Legality
import UOp.Schedule.Spec
import UOp.Types

%default total

||| Complete provenance key binding an externally measured winner to its exact
||| workload, profile, SKU, shapes, strides, address space, numeric contract,
||| shared-memory ceiling, source, compiler, and tool/driver digests.
public export
record MeasuredKey where
  constructor MkMeasuredKey
  workloadId        : String
  profile           : GpuProfileId
  sku               : String
  shapes            : (DimBound, DimBound, DimBound)
  strides           : (DimBound, RhsStorage DimBound, DimBound)
  addressSpace      : String
  numericContract   : NumericContract
  staticSharedLimit : Nat
  sourceDigest      : Bits64
  compilerDigest    : Bits64
  toolDriverDigest  : Bits64

public export
Eq MeasuredKey where
  a == b = a.workloadId == b.workloadId
        && a.profile == b.profile
        && a.sku == b.sku
        && a.shapes == b.shapes
        && a.strides == b.strides
        && a.addressSpace == b.addressSpace
        && a.numericContract == b.numericContract
        && a.staticSharedLimit == b.staticSharedLimit
        && a.sourceDigest == b.sourceDigest
        && a.compilerDigest == b.compilerDigest
        && a.toolDriverDigest == b.toolDriverDigest

public export
record MeasuredWinner where
  constructor MkMeasuredWinner
  key      : MeasuredKey
  schedule : ContractionSchedule
  medianNs : Nat
  samples  : Nat

public export
data WinnerError
  = ErrWinnerWorkload String String
  | ErrWinnerProfile GpuProfileId GpuProfileId
  | ErrWinnerSku String String
  | ErrWinnerShape
  | ErrWinnerStride
  | ErrWinnerAddrSpace String String
  | ErrWinnerNumeric
  | ErrWinnerLimit Nat Nat
  | ErrWinnerZeroDigest String
  | ErrWinnerSourceDigest
  | ErrWinnerCompilerDigest
  | ErrWinnerToolDigest
  | ErrWinnerInvalidMetric
  | ErrWinnerIllegal LegalErr

public export
Eq WinnerError where
  ErrWinnerWorkload a b  == ErrWinnerWorkload c d  = a == c && b == d
  ErrWinnerProfile a b   == ErrWinnerProfile c d   = a == c && b == d
  ErrWinnerSku a b       == ErrWinnerSku c d       = a == c && b == d
  ErrWinnerShape         == ErrWinnerShape         = True
  ErrWinnerStride        == ErrWinnerStride        = True
  ErrWinnerAddrSpace a b == ErrWinnerAddrSpace c d = a == c && b == d
  ErrWinnerNumeric       == ErrWinnerNumeric       = True
  ErrWinnerLimit a b     == ErrWinnerLimit c d     = a == c && b == d
  ErrWinnerZeroDigest a  == ErrWinnerZeroDigest b  = a == b
  ErrWinnerSourceDigest  == ErrWinnerSourceDigest  = True
  ErrWinnerCompilerDigest == ErrWinnerCompilerDigest = True
  ErrWinnerToolDigest    == ErrWinnerToolDigest    = True
  ErrWinnerInvalidMetric == ErrWinnerInvalidMetric = True
  ErrWinnerIllegal a     == ErrWinnerIllegal b     = a == b
  _                      == _                      = False

public export
Show WinnerError where
  show (ErrWinnerWorkload g e)  = "stale winner workload: got " ++ g ++ ", expected " ++ e
  show (ErrWinnerProfile g e)   = "stale winner profile: got " ++ show g ++ ", expected " ++ show e
  show (ErrWinnerSku g e)       = "stale winner SKU: got " ++ g ++ ", expected " ++ e
  show ErrWinnerShape           = "stale winner shape mismatch"
  show ErrWinnerStride          = "stale winner stride mismatch"
  show (ErrWinnerAddrSpace g e) = "stale winner address space: got " ++ g ++ ", expected " ++ e
  show ErrWinnerNumeric         = "stale winner numeric contract mismatch"
  show (ErrWinnerLimit g e)     = "stale winner shared-limit mismatch: got " ++ show g ++ ", expected " ++ show e
  show (ErrWinnerZeroDigest w)  = "unpinned zero digest in winner key: " ++ w
  show ErrWinnerSourceDigest    = "stale winner source digest mismatch"
  show ErrWinnerCompilerDigest  = "stale winner compiler digest mismatch"
  show ErrWinnerToolDigest      = "stale winner tool/driver digest mismatch"
  show ErrWinnerInvalidMetric   = "invalid measured winner metric (medianNs/samples must be > 0)"
  show (ErrWinnerIllegal err)   = "measured winner failed legality: " ++ show err

||| Sealed witness tying a verified `MeasuredWinner` to its exact provenance key
||| and the single `ValidContractionSchedule` legality schema.
export
data VerifiedWinner : (0 p : GpuProfileId) -> (0 desc : ContractionDesc) -> (0 expected : MeasuredKey) -> Type where
  MkVerifiedWinner : (winner : MeasuredWinner) -> (valid : ValidContractionSchedule p desc) ->
                     (0 keyOk : (winner.key == expected) = True) -> VerifiedWinner p desc expected

export
winnerSchedule : VerifiedWinner p desc expected -> ValidContractionSchedule p desc
winnerSchedule (MkVerifiedWinner _ v _) = v

export
verifyMeasuredWinner : (p : GpuProfileId) -> (desc : ContractionDesc) -> (seed : Bits32) ->
                       (expected : MeasuredKey) -> (w : MeasuredWinner) ->
                       Either WinnerError (VerifiedWinner p desc expected)
verifyMeasuredWinner p desc seed exp w = do
  let k = w.key
  when (k.sourceDigest == 0 || exp.sourceDigest == 0) (Left (ErrWinnerZeroDigest "source"))
  when (k.compilerDigest == 0 || exp.compilerDigest == 0) (Left (ErrWinnerZeroDigest "compiler"))
  when (k.toolDriverDigest == 0 || exp.toolDriverDigest == 0) (Left (ErrWinnerZeroDigest "tool/driver"))
  when (w.medianNs == 0 || w.samples == 0) (Left ErrWinnerInvalidMetric)
  when (k.workloadId /= exp.workloadId) (Left (ErrWinnerWorkload k.workloadId exp.workloadId))
  when (k.profile /= exp.profile || k.profile /= p) (Left (ErrWinnerProfile k.profile exp.profile))
  when (k.sku /= exp.sku) (Left (ErrWinnerSku k.sku exp.sku))
  when (k.shapes /= exp.shapes) (Left ErrWinnerShape)
  when (k.strides /= exp.strides) (Left ErrWinnerStride)
  when (k.addressSpace /= exp.addressSpace) (Left (ErrWinnerAddrSpace k.addressSpace exp.addressSpace))
  when (k.numericContract /= exp.numericContract) (Left ErrWinnerNumeric)
  when (k.staticSharedLimit /= exp.staticSharedLimit) (Left (ErrWinnerLimit k.staticSharedLimit exp.staticSharedLimit))
  when (k.sourceDigest /= exp.sourceDigest) (Left ErrWinnerSourceDigest)
  when (k.compilerDigest /= exp.compilerDigest) (Left ErrWinnerCompilerDigest)
  when (k.toolDriverDigest /= exp.toolDriverDigest) (Left ErrWinnerToolDigest)
  let IsTrue eq = decideBool (w.key == exp) | IsFalse _ => Left ErrWinnerNumeric
  case checkContractionSchedule p desc seed w.schedule of
    Left err => Left (ErrWinnerIllegal err)
    Right v  => Right (MkVerifiedWinner w v eq)

||| Non-authoritative structural work diagnostic. Unknown/dynamic extents stay
||| `SymbolicWork` and NEVER coerce to `1`.
||| `ExactWork macs minBytes` or `SymbolicWork`.
public export
data WorkSummary = ExactWork Nat Nat | SymbolicWork

public export
Eq WorkSummary where
  ExactWork m1 b1 == ExactWork m2 b2 = m1 == m2 && b1 == b2
  SymbolicWork    == SymbolicWork    = True
  _               == _               = False

public export
workSummary : (DimBound, DimBound, DimBound) -> ContractionDesc -> WorkSummary
workSummary (DimExact m, DimExact n, DimExact k) d =
  let inB  = tyElemBytes d.inputTy
      outB = tyElemBytes d.outTy
  in ExactWork (m * n * k) ((m * k + k * n) * inB + m * n * outB)
workSummary _ _ = SymbolicWork
