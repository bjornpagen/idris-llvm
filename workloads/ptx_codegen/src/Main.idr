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
  vk <- verifyKernel (gpuProfileTarget (ptxProfile tier)) wc.graph
  spec <- mapFst show (planGpuKernel (ptxProfile tier) (request wc.expectation) vk)
  ready <- mapFst show (bindLaunch spec wc.buffers)
  let DispatchRun {} = boundGrid ready | _ => Left "nonempty workload was skipped"
  Left (PlanLegalityError (ErrUnknownPostCompile _)) <- pure (clearBoundLaunch ready unknownPostCompile)
    | _ => Left "missing compile facts did not block execution"
  r <- emitPTX tier [boundSpec ready]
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
  let p = ptxProfile tier
      hw = gpuProfileTarget p
      graph = denseGraph "refuse" (FixedRows 64) 64 32 PrecF16F32 RhsNormal
      wrong = if tier == PtxSm86 then ProfPtxSm120a else ProfPtxSm86
  vk <- verifyKernel hw (graph relaxed 0)
  Left (PlanProfileError _) <- pure (planGpuKernel wrong ReqElement vk)
    | _ => Left "replayed a different device profile"
  strict <- verifyKernel hw (graph fpContractStrict 0)
  Left (PlanLegalityError ErrFpContractRequired) <- pure (planGpuKernel p ReqMatrixAuto strict)
    | _ => Left "strict product authorized contraction"
  seeded <- verifyKernel hw (graph relaxed 0x3ff0000000000000)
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
  Left _ <- pure (admitStaticBill p ({tmemCols := if tier == PtxSm100a then 63 else 64} spec.staticBill))
    | _ => Left "unauthorized TMEM allocation"
  -- A packed word and an index do not describe an E2M1 conversion.
  Left _ <- pure (parsePtxParamTy (TLArray 1 (TPacked4 P4E2M1))) | _ => Left "packed input interpreted as a scalar"
  Left _ <- pure (parsePtxScalarTy TF8E4M3) | _ => Left "raw FP8 interpreted as float"
  let Nothing = decideReduceTyping AcMax TF8E4M3 | _ => Left "FP8 maximum requires explicit decoding"
  Left detail <- pure (verifyKernel hw badCast) | _ => Left "float cast accepted without finite evidence"
  unless (isInfixOf "unproved finite input" detail) (Left detail)
  for_ badWarps $ \g => do
    verified <- verifyKernel hw g
    Left (PlanUnsupported "graph is not a valid warp reduction") <- pure (planGpuKernel p ReqWarpReduce verified)
      | _ => Left "unlicensed BF16 warp min/max"
    Right ()
  Right ()

runCase : String -> PtxTier -> WorkloadCase -> IO Bool
runCase dir tier wc = do
  let target = targetCpuFlag (TgtPtx tier)
      name = target ++ "-" ++ wc.graph.fnName
  case emitCase tier wc of
    Left err => do putStrLn ("FAIL " ++ name ++ " " ++ err); pure False
    Right src => do
      Right () <- writeFile (dir ++ "/" ++ name ++ ".ptx") src
        | Left err => do putStrLn ("FAIL write " ++ show err); pure False
      putStrLn ("EMITTED " ++ name)
      pure True

runTier : String -> PtxTier -> IO Bool
runTier dir tier = do
  rs <- traverse (runCase dir tier) (cases tier)
  case negative tier of
    Left err => do putStrLn ("FAIL " ++ targetCpuFlag (TgtPtx tier) ++ " " ++ err); pure False
    Right () => do putStrLn ("REFUSALS PASS " ++ targetCpuFlag (TgtPtx tier)); pure (all id rs)

main : IO ()
main = do
  [_,dir] <- getArgs | _ => do putStrLn "usage: ptx-codegen OUTPUT_DIRECTORY"; exitFailure
  ok <- traverse (runTier dir) (the (List PtxTier) [PtxSm86,PtxSm100a,PtxSm120a])
  unless (all id ok) exitFailure
