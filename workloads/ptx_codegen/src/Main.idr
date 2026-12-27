-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

import Array.Device.Graph
import Data.Either
import Data.List
import Data.Maybe
import Data.String
import System
import System.File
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

emitCase : (tier : PtxTier) -> WorkloadCase -> Either String String
emitCase tier wc = do
  vk <- mapFst show (verifySource (gpuProfileTarget (ProfPtx tier)) wc.kernel)
  spec <- mapFst show (planGpuKernel (ProfPtx tier) (request wc.expectation) vk)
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
  Left (PlanLegalityError (ErrUnknownPostCompile _)) <- pure (clearBoundLaunch ready unknownPostCompile)
    | _ => Left "missing compile facts did not block execution"
  r <- mapFst show (emitPTX tier [boundSpec ready])
  let [binding] = r.bindingPlans | _ => Left "expected one binding"
  unless (binding.tier == tier && binding.entryName == spec.name && binding.blockDim == launchBlockDims spec.launch
          && binding.gridRule == launchGridRules spec.launch && binding.staticSharedBytes == spec.staticBill.staticSharedBytes
          && binding.optInDynamicSharedBytes == spec.staticBill.dynamicSharedBytes && binding.tmemCols == spec.staticBill.tmemCols
          && binding.requiresNoFmad == not spec.usesTensorMma) (Left "binding disagrees with selected plan")
  let contract = checkPtxContract tier wc.expectation spec r.ptxSource
  case failedItems contract of
    [] => Right r.ptxSource
    fs => Left (joinBy ", " (map (\f => f.label ++ " " ++ f.detail) fs))

negative : PtxTier -> Either String ()
negative tier = do
  let p = ProfPtx tier
      hw = gpuProfileTarget p
      product = denseProduct "refuse" (FixedRows 64) 64 32 PrecF16F32
  vk <- mapFst show (verifySource hw (product RhsNormal relaxed 0))
  for_ {b = ()} (filter (/= tier) allPtxTiers) $ \other => do
    Left (PlanProfileError _) <- pure (planGpuKernel (ProfPtx other) ReqElement vk)
      | _ => Left ("replayed as " ++ ptxArch other)
    Right ()
  for_ {b = ()} [RhsNormal, RhsTransposed] $ \layout =>
    for_ {b = ()} [fpContractStrict, {allowFma := False} relaxed, {allowReassoc := False} relaxed] $ \fp => do
      strict <- mapFst show (verifySource hw (product layout fp 0))
      Left (PlanLegalityError ErrFpContractRequired) <- pure (planGpuKernel p ReqMatrixAuto strict)
        | _ => Left "product without both rights authorized contraction"
      Right ()
  seeded <- mapFst show (verifySource hw (product RhsNormal relaxed 0x3ff0000000000000))
  Left (PlanLegalityError (ErrSeedForbiddenMma _)) <- pure (planGpuKernel p ReqMatrixAuto seeded)
    | _ => Left "seeded product authorized contraction"
  spec <- mapFst show (planGpuKernel p ReqMatrixAuto vk)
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
  Left (GraphPlan (ErrVerifyStage _ (ErrInFunction _ (ErrTypeMismatch _ (TCRUnprovedFinite _ _))))) <-
    pure (verifySource hw badCast) | _ => Left "missing finite-input refusal for float cast"
  for_ badWarps $ \g => do
    verified <- mapFst show (verifySource hw g)
    Left (PlanUnsupported WarpForm) <- pure (planGpuKernel p ReqWarpReduce verified)
      | _ => Left "unlicensed BF16 warp min/max"
    Right ()
  Right ()

runCase : String -> PtxTier -> WorkloadCase -> IO Bool
runCase dir tier wc = do
  let name = ptxArch tier ++ "-" ++ (sourceGraph wc.kernel).fnName
  case emitCase tier wc of
    Left err => do putStrLn ("FAIL " ++ name ++ " " ++ err); pure False
    Right src => do
      Right () <- writeFile (dir ++ "/" ++ name ++ ".ptx") src
        | Left err => do putStrLn ("FAIL write " ++ show err); pure False
      putStrLn ("EMITTED " ++ name)
      pure True

runTier : String -> PtxTier -> IO Bool
runTier dir tier = do
  rs <- traverse (runCase dir tier) cases
  k40 <- case tier of
    PtxSm86 => runCase dir tier tail40
    PtxBlackwell _ => do
      let p = ProfPtx tier
      let Right vk = verifySource (gpuProfileTarget p) tail40.kernel
            | Left e => do putStrLn ("FAIL tail40 " ++ show e); pure False
      let Left (PlanUnsupported AlignK16) = planGpuKernel p ReqMatrixAuto vk
            | _ => do putStrLn "FAIL tail40 expected K alignment refusal"; pure False
      putStrLn ("REFUSED " ++ ptxArch tier ++ "-tail40 " ++ show AlignK16)
      pure True
  case negative tier of
    Left err => do putStrLn ("FAIL " ++ ptxArch tier ++ " " ++ err); pure False
    Right () => do putStrLn ("REFUSALS PASS " ++ ptxArch tier); pure (k40 && all id rs)

main : IO ()
main = do
  [_,dir] <- getArgs | _ => do putStrLn "usage: ptx-codegen OUTPUT_DIRECTORY"; exitFailure
  ok <- traverse (runTier dir) allPtxTiers
  unless (all id ok) exitFailure
