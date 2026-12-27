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
import UOp.Schedule.Apply
import UOp.Schedule.Contraction
import UOp.Schedule.Legality
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types
import Contracts
import Workloads

%default total

-- Only the checked issuer can supply the source and delivery permission for
-- this exact graph, target, schedule and arithmetic contract. Constructed
-- kernels carry `ConstructedKernel c`; `Incoming` controls stay strictly separate.
translate : ConstructedSources -> IncomingSources -> (o : KernelOrder) -> (k : KernelSource) ->
            IO (Either String (Translation o k))
translate constructed incoming order k = case splitKernelSource k of
  Left (g ** kEq) => do
    Right tr <- incoming order g | Left err => pure (Left err)
    pure (Right (rewrite kEq in tr))
  Right (_ ** (_, Left rej)) => pure (Left (show rej))
  Right (c ** (kEq, Right ck)) => do
    Right tr <- constructed order c ck | Left err => pure (Left err)
    pure (Right (rewrite kEq in tr))

select : ConstructedSources -> IncomingSources -> (p : GpuProfileId) -> KernelSource -> PlanRequest p -> FpContract ->
         IO (Either String (Either PlanFailure (GpuKernelSpec p)))
select constructed incoming p input req grant = do
  let order = Grid p req grant
  Right (Element src rights) <- translate constructed incoming order input | Left err => pure (Left err)
  pure $ do
    Element v issued <- mapFst show (verifySource order input src (fst rights) (snd rights))
    pure (map (\(Element spec _) => spec) (planGpuKernel p req v grant (snd issued)))

checkCase : ConstructedSources -> IncomingSources -> (tier : PtxTier) -> WorkloadCase -> IO (Either String ())
checkCase constructed incoming tier wc = do
  Right (req, grant) <- pure (request tier wc) | Left err => pure (Left err)
  Right planned <- select constructed incoming (ProfPtx tier) wc.kernel req grant | Left err => pure (Left err)
  pure $ do
    spec <- mapFst show planned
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

negative : ConstructedSources -> IncomingSources -> PtxTier -> IO (Either String ())
negative constructed incoming tier = do
  let p = ProfPtx tier
      product = denseProduct "refuse" (FixedRows 64) 64 32 PrecF16F32
      positive = product RhsNormal relaxed 0
  Right req <- pure (matrix tier positive) | Left err => pure (Left err)
  Right planned <- select constructed incoming p positive req relaxed | Left err => pure (Left err)
  Right spec <- pure (mapFst show planned) | Left err => pure (Left err)
  -- Cross-profile reuse of the verified kernel requires an impossible Grid
  -- equality. Check that the physical products remain distinguishable too.
  let crossOk : Either String ()
      crossOk = do
        for_ {b = ()} (filter (/= tier) allPtxTiers) $ \other =>
          when (gpuProfileTarget spec.profile == gpuProfileTarget (ProfPtx other))
            (Left ("aliased target " ++ ptxArch other))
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
        Left _ <- pure (parsePtxParamTy (TLArray 1 (TPacked4 P4E2M1))) | _ => Left "packed input interpreted as a scalar"
        Left _ <- pure (parsePtxScalarTy TF8E4M3) | _ => Left "raw FP8 interpreted as float"
        let Nothing = decideReduceTyping AcMax TF8E4M3 | _ => Left "FP8 maximum requires explicit decoding"
        Right ()
  Right () <- pure crossOk | Left err => pure (Left err)
  let checkFp : RhsLayout -> FpContract -> IO (Either String ())
      checkFp layout fp = do
        Right res <- select constructed incoming p (product layout fp 0) req fp | Left err => pure (Left err)
        pure $ case res of
          Left (PlanLegalityError ErrFpContractRequired) => Right ()
          _ => Left "product without both rights authorized contraction"
  let fpCases : List (RhsLayout, FpContract)
      fpCases = [ (l, f) | l <- [RhsNormal, RhsTransposed], f <- [fpContractStrict, {allowFma := False} relaxed, {allowReassoc := False} relaxed] ]
  Right _ <- sequence <$> traverse (uncurry checkFp) fpCases | Left err => pure (Left err)
  Right seedRes <- select constructed incoming p (product RhsNormal relaxed 0x3ff0000000000000) req relaxed | Left err => pure (Left err)
  Left (PlanLegalityError (ErrSeedForbiddenMma _)) <- pure seedRes
    | _ => pure (Left "seeded product authorized contraction")
  let castOrder = Grid p ReqElement fpContractStrict
  Right (Element src rights) <- translate constructed incoming castOrder badCast | Left err => pure (Left err)
  Left (GraphPlan (ErrVerifyStage _ (ErrInFunction _ (ErrTypeMismatch _ (TCRUnprovedFinite _ _))))) <-
    pure (verifySource castOrder badCast src (fst rights) (snd rights))
    | _ => pure (Left "missing finite-input refusal for float cast")
  let checkBadWarp : KernelSource -> IO (Either String ())
      checkBadWarp g = do
        Right res <- select constructed incoming p g ReqWarpReduce relaxed | Left err => pure (Left err)
        pure $ case res of
          Left (PlanUnsupported WarpForm) => Right ()
          _ => Left "unlicensed BF16 warp min/max"
  Right _ <- sequence <$> traverse checkBadWarp badWarps | Left err => pure (Left err)
  pure (Right ())

runTier : ConstructedSources -> IncomingSources -> PtxTier -> IO (Either String ())
runTier constructed incoming tier = do
  Right _ <- sequence <$> traverse (\wc => mapFst (\e => (sourceGraph wc.kernel).fnName ++ " " ++ e) <$> checkCase constructed incoming tier wc) cases
    | Left err => pure (Left err)
  tailRes <- case tier of
    PtxSm86 => checkCase constructed incoming tier tail40
    PtxBlackwell _ => do
      Right req <- pure (matrix tier tail40.kernel) | Left err => pure (Left err)
      Right res <- select constructed incoming (ProfPtx tier) tail40.kernel req relaxed | Left err => pure (Left err)
      pure $ case res of
        Left (PlanUnsupported AlignK16) => Right ()
        _ => Left "tail40 expected K alignment refusal"
  Right () <- pure tailRes | Left err => pure (Left err)
  negative constructed incoming tier

export
main : ConstructedSources -> IncomingSources -> IO ()
main constructed incoming = for_ allPtxTiers $ \tier => do
  Right () <- runTier constructed incoming tier | Left err => die ("FAIL " ++ ptxArch tier ++ " " ++ err)
  putStrLn ("CONTRACTS AND REFUSALS PASS " ++ ptxArch tier)
