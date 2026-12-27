-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

import Array.Device
import Array.Device.Graph
import Data.DPair
import Data.List
import Data.String
import System
import UOp.Arena
import UOp.Emit.PTX
import UOp.Op
import UOp.Pass.Pipeline
import UOp.Schedule.Contraction
import UOp.Schedule.Legality
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types
import Contracts
import Workloads

%default total

-- Only the checked issuer can supply the source and delivery permission for
-- this exact graph, target, schedule and arithmetic contract.
select : KernelSources -> (p : GpuProfileId) -> KernelSource -> PlanRequest p -> FpContract ->
         Either String (Either PlanFailure (GpuKernelSpec p))
select origins p input req grant = do
  let order = Grid p req grant
  Element src rights <- origins order input
  Element v issued <- mapFst show (verifySource order input src (fst rights) (snd rights))
  pure (map (\(Element spec _) => spec) (planGpuKernel p req v grant (snd issued)))

checkCase : KernelSources -> (tier : PtxTier) -> WorkloadCase -> Either String ()
checkCase origins tier wc = do
  (req,grant) <- request tier wc
  spec <- mapFst show !(select origins (ProfPtx tier) wc.kernel req grant)
  ready <- mapFst show (bindLaunch spec wc.buffers)
  let DispatchRun {} = boundGrid ready | _ => Left "nonempty workload was skipped"
  case wc.expectation of
    DenseMma _ _ => do
      let x :: SliceArg key off (S bytes) capacity align mode t :: rest = wc.buffers
            | _ => Left "matrix workload needs a nonempty RHS"
      Left (PlanStorageError (ShortBuffer (AtSlot 1))) <-
        pure (bindLaunch spec (x :: SliceArg key off bytes capacity align mode t :: rest))
        | _ => Left "matrix RHS accepted with its last byte missing"
      Right ()
    _ => Right ()
  Element image _ <- mapFst show (authorizeLaunch ready)
  Left (PlanLegalityError (ErrUnknownPostCompile _)) <- pure (clearBoundLaunch image unknownPostCompile)
    | _ => Left "missing compile facts did not block execution"
  r <- mapFst show (emitPTX tier [image])
  let binding = singleBinding r
  unless (binding.tier == tier && binding.entryName == spec.name && binding.blockDim == launchBlockDims spec.launch
          && binding.gridRule == launchGridRules spec.launch && binding.staticSharedBytes == spec.staticBill.staticSharedBytes
          && binding.optInDynamicSharedBytes == spec.staticBill.dynamicSharedBytes && binding.tmemCols == spec.staticBill.tmemCols
          && binding.requiresNoFmad == not spec.usesTensorMma) (Left "binding disagrees with selected plan")
  let contract = checkPtxContract tier wc.expectation spec r.ptxSource
  case failedItems contract of
    [] => Right ()
    fs => Left (joinBy ", " (map (\f => f.label ++ " " ++ f.detail) fs))

negative : KernelSources -> PtxTier -> Either String ()
negative origins tier = do
  let p = ProfPtx tier
      product = denseProduct "refuse" (FixedRows 64) 64 32 PrecF16F32
      positive = product RhsNormal relaxed 0
  req <- matrix tier positive
  spec <- mapFst show !(select origins p positive req relaxed)
  -- Cross-profile reuse of the verified kernel requires an impossible Grid
  -- equality. Check that the physical products remain distinguishable too.
  for_ {b = ()} (filter (/= tier) allPtxTiers) $ \other => do
    when (gpuProfileTarget spec.profile == gpuProfileTarget (ProfPtx other))
      (Left ("aliased target " ++ ptxArch other))
  for_ {b = ()} [RhsNormal, RhsTransposed] $ \layout =>
    for_ {b = ()} [fpContractStrict, {allowFma := False} relaxed, {allowReassoc := False} relaxed] $ \fp => do
      Left (PlanLegalityError ErrFpContractRequired) <- select origins p (product layout fp 0) req fp
        | _ => Left "product without both rights authorized contraction"
      Right ()
  Left (PlanLegalityError (ErrSeedForbiddenMma _)) <-
    select origins p (product RhsNormal relaxed 0x3ff0000000000000) req relaxed
    | _ => Left "seeded product authorized contraction"
  Left (PlanStorageError _) <- pure (bindLaunch spec [])
    | _ => Left "missing backing accepted"
  Left (ErrSharedOverflow _ _) <- pure (admitStaticBill p ({staticSharedBytes := 49153} spec.staticBill))
    | _ => Left "static scratch crossed the limit"
  let bytes = maxBlockSharedOf (gpuLimits p).shared
      atCap = {staticSharedBytes := 0, dynamicSharedBytes := bytes} spec.staticBill
  _ <- mapFst show (admitStaticBill p atCap)
  Left (ErrSharedOverflow _ _) <- pure (admitStaticBill p ({dynamicSharedBytes := S bytes} atCap))
    | _ => Left "opt-in scratch crossed the limit"
  Left _ <- pure (admitStaticBill p ({tmemCols := if tier == PtxSm86 then 64 else 63} spec.staticBill))
    | _ => Left "unauthorized TMEM allocation"
  -- A packed word and an index do not describe an E2M1 conversion.
  Left _ <- pure (parsePtxParamTy (TLArray 1 (TPacked4 P4E2M1))) | _ => Left "packed input interpreted as a scalar"
  Left _ <- pure (parsePtxScalarTy TF8E4M3) | _ => Left "raw FP8 interpreted as float"
  let Nothing = decideReduceTyping AcMax TF8E4M3 | _ => Left "FP8 maximum requires explicit decoding"
  let castOrder = Grid p ReqElement fpContractStrict
  Element src rights <- origins castOrder badCast
  Left (GraphPlan (ErrVerifyStage _ (ErrInFunction _ (ErrTypeMismatch _ (TCRUnprovedFinite _ _))))) <-
    pure (verifySource castOrder badCast src (fst rights) (snd rights))
    | _ => Left "missing finite-input refusal for float cast"
  for_ badWarps $ \g => do
    Left (PlanUnsupported WarpForm) <- select origins p g ReqWarpReduce relaxed
      | _ => Left "unlicensed BF16 warp min/max"
    Right ()

runTier : KernelSources -> PtxTier -> Either String ()
runTier origins tier = do
  traverse_ (\wc => mapFst (\e => (sourceGraph wc.kernel).fnName ++ " " ++ e)
                           (checkCase origins tier wc)) cases
  case tier of
    PtxSm86 => checkCase origins tier tail40
    PtxBlackwell _ => do
      req <- matrix tier tail40.kernel
      Left (PlanUnsupported AlignK16) <- select origins (ProfPtx tier) tail40.kernel req relaxed
        | _ => Left "tail40 expected K alignment refusal"
      Right ()
  negative origins tier

export
main : KernelSources -> IO ()
main origins = for_ allPtxTiers $ \tier => case runTier origins tier of
  Left err => die ("FAIL " ++ ptxArch tier ++ " " ++ err)
  Right () => putStrLn ("CONTRACTS AND REFUSALS PASS " ++ ptxArch tier)
