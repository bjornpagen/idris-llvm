-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Check externally measured schedules against an independent request.
module UOp.Schedule.CostModel

import Data.Either
import UOp.Op
import UOp.Schedule.Legality
import UOp.Schedule.Spec
import UOp.Types

%default total

||| The measured tile belongs to the key. It cannot be replaced with
||| another legal implementation while reusing the old key and samples.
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
  schedule          : ContractionSchedule

public export
record MeasuredWinner where
  constructor MkMeasuredWinner
  key      : MeasuredKey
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
  | ErrZeroSourceDigest | ErrZeroCompilerDigest | ErrZeroToolDigest
  | ErrWinnerSourceDigest
  | ErrWinnerCompilerDigest
  | ErrWinnerToolDigest
  | ErrWinnerSchedule
  | ErrWinnerInvalidMetric
  | ErrWinnerIllegal LegalErr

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
  show ErrZeroSourceDigest      = "unpinned source digest in winner key"
  show ErrZeroCompilerDigest    = "unpinned compiler digest in winner key"
  show ErrZeroToolDigest        = "unpinned tool/driver digest in winner key"
  show ErrWinnerSourceDigest    = "stale winner source digest mismatch"
  show ErrWinnerCompilerDigest  = "stale winner compiler digest mismatch"
  show ErrWinnerToolDigest      = "stale winner tool/driver digest mismatch"
  show ErrWinnerSchedule        = "stale winner schedule"
  show ErrWinnerInvalidMetric   = "invalid measured winner metric (medianNs/samples must be > 0)"
  show (ErrWinnerIllegal err)   = "measured winner failed legality: " ++ show err

-- Symbolic keys can compare equal. Only a concrete request can reuse a measurement.
%inline
matchKey : Maybe (GpuProfileId, ContractionDesc, Bits32) -> MeasuredKey -> MeasuredKey -> Either WinnerError ()
matchKey use k exp = do
  when (k.workloadId /= exp.workloadId) (Left (ErrWinnerWorkload k.workloadId exp.workloadId))
  when (k.profile /= exp.profile || any (\(p,_,_) => k.profile /= p) use) (Left (ErrWinnerProfile k.profile exp.profile))
  when (k.sku /= exp.sku) (Left (ErrWinnerSku k.sku exp.sku))
  when (k.shapes /= exp.shapes) (Left ErrWinnerShape)
  when (k.strides /= exp.strides) (Left ErrWinnerStride)
  for_ use $ \_ => do
    let (DimExact _, DimExact _, DimExact _) = k.shapes | _ => Left ErrWinnerShape
    case k.strides of
      (DimExact _, RhsStrided _ (DimExact _), DimExact _) => Right ()
      (DimExact _, RhsBlockedN (S _), DimExact _) => Right ()
      _ => Left ErrWinnerStride
  when (k.addressSpace /= exp.addressSpace) (Left (ErrWinnerAddrSpace k.addressSpace exp.addressSpace))
  when (k.schedule /= exp.schedule) (Left ErrWinnerSchedule)
  when (k.numericContract /= exp.numericContract) (Left ErrWinnerNumeric)
  for_ use $ \(p,d,seed) => do
    when (k.numericContract /= numericContractOf d seed exp.schedule.tileKind) (Left ErrWinnerNumeric)
    let limit = maxStaticSharedOf (gpuLimits p).shared
    when (k.staticSharedLimit /= limit) (Left (ErrWinnerLimit k.staticSharedLimit limit))
  when (k.staticSharedLimit /= exp.staticSharedLimit) (Left (ErrWinnerLimit k.staticSharedLimit exp.staticSharedLimit))
  when (k.sourceDigest /= exp.sourceDigest) (Left ErrWinnerSourceDigest)
  when (k.compilerDigest /= exp.compilerDigest) (Left ErrWinnerCompilerDigest)
  when (k.toolDriverDigest /= exp.toolDriverDigest) (Left ErrWinnerToolDigest)

public export
Eq MeasuredKey where
  a == b = isRight (matchKey Nothing a b)

eligible : GpuProfileId -> ContractionDesc -> Bits32 -> MeasuredKey -> MeasuredWinner -> Either WinnerError ()
eligible p d seed exp (MkMeasuredWinner k median samples) = do
  when (k.sourceDigest == 0 || exp.sourceDigest == 0) (Left ErrZeroSourceDigest)
  when (k.compilerDigest == 0 || exp.compilerDigest == 0) (Left ErrZeroCompilerDigest)
  when (k.toolDriverDigest == 0 || exp.toolDriverDigest == 0) (Left ErrZeroToolDigest)
  when (median == 0 || samples == 0) (Left ErrWinnerInvalidMetric)
  matchKey (Just (p,d,seed)) k exp

||| Sealed witness tying a verified `MeasuredWinner` to its exact provenance key
||| and the single `ValidContractionSchedule` legality schema.
export
data VerifiedWinner : (0 p : GpuProfileId) -> (0 desc : ContractionDesc) -> (0 expected : MeasuredKey) -> Type where
  MkVerifiedWinner : (0 w : MeasuredWinner) -> (0 seed : Bits32) -> (valid : ValidContractionSchedule p desc) ->
                     (0 keyOk : eligible p desc seed expected w = Right ()) -> VerifiedWinner p desc expected

export
winnerSchedule : VerifiedWinner p desc expected -> ValidContractionSchedule p desc
winnerSchedule (MkVerifiedWinner _ _ v _) = v

export
verifyMeasuredWinner : (p : GpuProfileId) -> (desc : ContractionDesc) -> (seed : Bits32) ->
                       (expected : MeasuredKey) -> (w : MeasuredWinner) ->
                       Either WinnerError (VerifiedWinner p desc expected)
verifyMeasuredWinner p desc seed exp w with (eligible p desc seed exp w) proof ok
  _ | Left err = Left err
  _ | Right () = bimap ErrWinnerIllegal (\v => MkVerifiedWinner w seed v ok)
                       (checkContractionSchedule p desc seed w.key.schedule)
