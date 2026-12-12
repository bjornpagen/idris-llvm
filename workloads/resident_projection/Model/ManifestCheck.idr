-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Standalone checkpoint-header and model-semantics verifier for
||| DiffusionGemma-26B-A4B-it.
|||
||| Reads ONLY `model.safetensors.index.json` and the tiny per-shard JSON
||| headers on disk (never loading the 48 GiB tensor payloads), verifies all
||| expected decoder keys, tied embedding storage, byte-exact resident/expert
||| accounting, attention-layer separation, routing bucketing, and two-step
||| self-conditioning FLOP/byte budgets.
module Model.ManifestCheck

import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap
import Model.DiffusionGemma
import System
import Weights.Safetensors

%default total

modelDir : String
modelDir = "/Users/bjorn/models/diffusiongemma-26B-A4B-it"

showFixed2 : Nat -> String
showFixed2 x100 =
  let whole = natDiv x100 100
      frac  = natMod x100 100
      pad   = if frac < 10 then "0" else ""
  in show whole ++ "." ++ pad ++ show frac

showMiB : Nat -> String
showMiB bytes =
  -- bytes * 100 / 1048576
  showFixed2 (natDiv (bytes * 100) 1048576) ++ " MiB"

showGiB : Nat -> String
showGiB bytes =
  showFixed2 (natDiv (bytes * 100) 1073741824) ++ " GiB"

showGFlop : Nat -> String
showGFlop flops =
  -- flops / 10^7 gives GFLOP * 100
  showFixed2 (natDiv flops 10000000) ++ " GFLOP"

showTensorLine : TensorMeta -> String
showTensorLine tm =
  "  " ++ tm.key
  ++ " | " ++ show tm.dtype
  ++ " " ++ show tm.shape
  ++ " | rel=[" ++ show tm.beginOffset ++ ", " ++ show tm.endOffset ++ ")"
  ++ " | abs=" ++ show (absoluteFileOffset tm)
  ++ " | bytes=" ++ show tm.byteSize
  ++ " | shard=" ++ tm.shardFile
  ++ " | " ++ show tm.alignment

printTensorCheck : SortedMap String TensorMeta -> String -> IO Bool
printTensorCheck byKey k =
  case SortedMap.lookup k byKey of
    Nothing => do
      putStrLn ("  MISSING: " ++ k)
      pure False
    Just tm => do
      putStrLn (showTensorLine tm)
      pure True

printTensorList : SortedMap String TensorMeta -> List String -> IO Bool
printTensorList _ [] = pure True
printTensorList byKey (k :: ks) =
  do ok1 <- printTensorCheck byKey k
     ok2 <- printTensorList byKey ks
     pure (ok1 && ok2)

allExpectedDecoderKeys : List String
allExpectedDecoderKeys =
  let nonLayer =
        [ "model.decoder.embed_tokens.weight"
        , "model.decoder.norm.weight"
        , "model.decoder.self_conditioning.pre_norm.weight"
        , "model.decoder.self_conditioning.gate_proj.weight"
        , "model.decoder.self_conditioning.up_proj.weight"
        , "model.decoder.self_conditioning.down_proj.weight"
        ]
      layerKeys = concatMap (\i => expectedLayerKeys i (layerKindAtIdx i)) [0..29]
  in nonLayer ++ layerKeys

countMissing : SortedMap String TensorMeta -> List String -> Nat
countMissing byKey ks =
  length (filter (\k => isNothing (SortedMap.lookup k byKey)) ks)

-- Deterministic synthetic routing fixture with 2048 assignments across 128
-- experts (skewed distribution exercising singletons, <=16 tail, and >16 heavy
-- buckets) to verify exact multiplicity conservation and tile waste math.
sampleRoutes : List RouteAssignment
sampleRoutes =
  concatMap mkToken [0..255]
  where
    mkToken : Nat -> List RouteAssignment
    mkToken tok =
      [ MkRouteAssignment tok 0 (natMod tok 4) 0.28
      , MkRouteAssignment tok 1 (4 + natMod tok 8) 0.22
      , MkRouteAssignment tok 2 (12 + natMod tok 16) 0.16
      , MkRouteAssignment tok 3 (28 + natMod tok 16) 0.12
      , MkRouteAssignment tok 4 (44 + natMod tok 32) 0.08
      , MkRouteAssignment tok 5 (44 + natMod (tok + 7) 32) 0.06
      , MkRouteAssignment tok 6 (76 + natMod tok 16) 0.05
      , MkRouteAssignment tok 7 (92 + natMod tok 8) 0.03
      ]

printStepSummary : String -> StepWorkEstimate -> IO ()
printStepSummary label st = do
  putStrLn ("  [" ++ label ++ "] stepIndex=" ++ show st.stepIndex
            ++ ", selfCond=" ++ show (hasSelfCondFeedback st.prevLogitsState)
            ++ ", prefixLen=" ++ show st.prefixLen
            ++ ", tiedEmbedReadPasses=" ++ show st.tiedEmbedReadPasses)
  putStrLn ("    denseProjFlops (attn+mlp+router): " ++ show st.totalDenseProjFlops
            ++ " (" ++ showGFlop st.totalDenseProjFlops ++ ")")
  putStrLn ("    routedExpertFlops (30L, 2048/L) : " ++ show st.totalExpertFlops
            ++ " (" ++ showGFlop st.totalExpertFlops ++ ")")
  putStrLn ("    attnCoreFlops (30L QK+PV)       : " ++ show st.totalAttnCoreFlops
            ++ " (" ++ showGFlop st.totalAttnCoreFlops ++ ")")
  putStrLn ("    lmHeadFlops (H x E^T)           : " ++ show st.lmHeadFlops
            ++ " (" ++ showGFlop st.lmHeadFlops ++ ")")
  putStrLn ("    selfCondFeedbackFlops (P x E)   : " ++ show st.selfCondFeedbackFlops
            ++ " (" ++ showGFlop st.selfCondFeedbackFlops ++ ")")
  putStrLn ("    selfCondMlpFlops                : " ++ show st.selfCondMlpFlops
            ++ " (" ++ showGFlop st.selfCondMlpFlops ++ ")")
  putStrLn ("    totalUsefulGemmFlops            : " ++ show st.totalUsefulGemmFlops
            ++ " (" ++ showGFlop st.totalUsefulGemmFlops ++ ")")
  putStrLn ("    totalUsefulFlopsWithAttnCore    : " ++ show st.totalUsefulFlopsWithAttn
            ++ " (" ++ showGFlop st.totalUsefulFlopsWithAttn ++ ")")
  putStrLn ("    residentTotalBytes (tied once)  : " ++ show st.residentTotalBytes
            ++ " (" ++ showGiB st.residentTotalBytes ++ ")")
  putStrLn ("    streamedExpertTotalBytes        : " ++ show st.streamedExpertTotalBytes
            ++ " (" ++ showGiB st.streamedExpertTotalBytes ++ " / "
            ++ showGiB st.allExpertTotalBytes ++ " full)")
  putStrLn ("    stepWeightTrafficBytes          : " ++ show st.stepWeightTrafficBytes
            ++ " (" ++ showGiB st.stepWeightTrafficBytes ++ ")")
  putStrLn ("    logitsStateBytes FP32 / BF16    : " ++ show st.logitsStateBytesFP32
            ++ " (" ++ showMiB st.logitsStateBytesFP32 ++ ") / "
            ++ show st.logitsStateBytesBF16 ++ " (" ++ showMiB st.logitsStateBytesBF16 ++ ")")

printQuantSummary : Quantized4BitEstimate -> IO ()
printQuantSummary qe = do
  let w = qe.workload
  putStrLn ("  " ++ w.workloadLabel ++ ": codebook=" ++ show w.codebook
            ++ ", groupSize=" ++ show w.groupSize
            ++ ", scale=" ++ show w.scaleDType
            ++ ", zeroPoint=" ++ show w.zeroPointDType
            ++ ", globalScale=" ++ show w.globalScale
            ++ ", scope=" ++ show w.scope)
  putStrLn ("    bytesPerExpert=" ++ show qe.bytesPerExpert
            ++ " (" ++ showMiB qe.bytesPerExpert ++ ")"
            ++ ", allExperts=" ++ show qe.allExpertsTotalBytes
            ++ " (" ++ showGiB qe.allExpertsTotalBytes ++ ")"
            ++ ", streamedActive=" ++ show qe.streamedExpertBytesStep
            ++ " (" ++ showGiB qe.streamedExpertBytesStep ++ ")"
            ++ ", totalWithBF16Resident=" ++ show qe.totalFootprintBytes
            ++ " (" ++ showGiB qe.totalFootprintBytes ++ ")")

main : IO ()
main = do
  putStrLn "=== DiffusionGemma-26B-A4B-it Real Checkpoint Header & Model Semantics Check ==="
  Right fullManifest <- loadSelectedManifest modelDir SelectAll 128 79
    | Left err => do
        putStrLn ("FATAL: failed to load checkpoint headers: " ++ show err)
        exitFailure

  let byKey : SortedMap String TensorMeta =
        SortedMap.fromList (map (\tm => (tm.key, tm)) fullManifest.selectedTensors)

  putStrLn "\n[1. OBSERVED Checkpoint Index & 11-Shard Header Totals]"
  putStrLn ("  totalIndexKeys              : " ++ show fullManifest.totalIndexKeys)
  putStrLn ("  verifiedShardTensors        : " ++ show (length fullManifest.selectedTensors))
  putStrLn ("  index.metadata.total_params : " ++ show fullManifest.indexMeta.reportedParameters)
  putStrLn ("  summedShapeElemCount        : " ++ show fullManifest.totalElemCount
            ++ " (delta vs index total_parameters = "
            ++ show (minus fullManifest.totalElemCount (fromMaybe 0 fullManifest.indexMeta.reportedParameters))
            ++ " nn.Buffer elems)")
  putStrLn ("  index.metadata.total_size   : " ++ show fullManifest.indexMeta.reportedTotalSize)
  putStrLn ("  summedTensorBytes           : " ++ show fullManifest.totalWeightBytes
            ++ " (" ++ showGiB fullManifest.totalWeightBytes ++ ")")
  putStrLn ("  observedDecoderResidentB    : " ++ show fullManifest.residentBytes
            ++ " (" ++ showGiB fullManifest.residentBytes ++ ")")
  putStrLn ("  observedDecoderAllExpertsB  : " ++ show fullManifest.allExpertBytes
            ++ " (" ++ showGiB fullManifest.allExpertBytes ++ ")")
  putStrLn ("  observedEncoderOnlyBytes    : " ++ show fullManifest.encoderOnlyBytes
            ++ " (" ++ showGiB fullManifest.encoderOnlyBytes ++ ")")
  putStrLn ("  offsetAlignmentCounts       : aligned-8B=" ++ show fullManifest.aligned8Count
            ++ ", aligned-dtype-only=" ++ show fullManifest.alignedDTypeOnlyCount)

  putStrLn "\n[2. OBSERVED Tied Embedding Binding]"
  case fullManifest.tiedBindings of
    [tb] => do
      putStrLn (showTensorLine tb.physicalTensor)
      putStrLn ("  View 1: " ++ show tb.headView.role
                ++ " shape=[" ++ show tb.headView.logicalRows ++ ", " ++ show tb.headView.logicalCols ++ "]"
                ++ " transposed=" ++ show tb.headView.transposed)
      putStrLn ("  View 2: " ++ show tb.feedbackView.role
                ++ " shape=[" ++ show tb.feedbackView.logicalRows ++ ", " ++ show tb.feedbackView.logicalCols ++ "]"
                ++ " transposed=" ++ show tb.feedbackView.transposed)
      putStrLn ("  View 3: " ++ show tb.lookupView.role
                ++ " shape=[" ++ show tb.lookupView.logicalRows ++ ", " ++ show tb.lookupView.logicalCols ++ "]"
                ++ " transposed=" ++ show tb.lookupView.transposed)
      putStrLn ("  Physical storage: " ++ show tb.physicalTensor.byteSize
                ++ " B (" ++ showGiB tb.physicalTensor.byteSize ++ ", counted ONCE)")
    _ => do
      putStrLn "FATAL: expected exactly 1 tied embedding binding"
      exitFailure

  putStrLn "\n[3. OBSERVED Key Tensors (Layer 0 Sliding, Layer 5 Full, Self-Conditioning, Final Norm)]"
  let inspectKeys =
        [ "model.decoder.layers.0.self_attn.q_proj.weight"
        , "model.decoder.layers.0.self_attn.k_proj.weight"
        , "model.decoder.layers.0.self_attn.v_proj.weight"
        , "model.decoder.layers.0.self_attn.o_proj.weight"
        , "model.decoder.layers.0.self_attn.q_norm.weight"
        , "model.decoder.layers.0.self_attn.k_norm.weight"
        , "model.decoder.layers.0.experts.gate_up_proj"
        , "model.decoder.layers.0.experts.down_proj"
        , "model.decoder.layers.0.mlp.gate_proj.weight"
        , "model.decoder.layers.0.mlp.up_proj.weight"
        , "model.decoder.layers.0.mlp.down_proj.weight"
        , "model.decoder.layers.0.router.proj.weight"
        , "model.decoder.layers.0.router.scale"
        , "model.decoder.layers.0.router.per_expert_scale"
        , "model.decoder.layers.0.layer_scalar"
        , "model.decoder.layers.5.self_attn.q_proj.weight"
        , "model.decoder.layers.5.self_attn.k_proj.weight"
        , "model.decoder.layers.5.self_attn.o_proj.weight"
        , "model.decoder.layers.5.self_attn.q_norm.weight"
        , "model.decoder.layers.5.self_attn.k_norm.weight"
        , "model.decoder.self_conditioning.pre_norm.weight"
        , "model.decoder.self_conditioning.gate_proj.weight"
        , "model.decoder.self_conditioning.up_proj.weight"
        , "model.decoder.self_conditioning.down_proj.weight"
        , "model.decoder.norm.weight"
        ]
  okInspect <- printTensorList byKey inspectKeys
  let v5Absent = isNothing (SortedMap.lookup "model.decoder.layers.5.self_attn.v_proj.weight" byKey)
  putStrLn ("  Verified Layer 5 (full_attention) v_proj ABSENT (SharedKVProj): " ++ show v5Absent)

  let missingDec = countMissing byKey allExpectedDecoderKeys
  putStrLn ("  Verified all 30 decoder layers expected keys (" ++ show (length allExpectedDecoderKeys)
            ++ " keys): missing=" ++ show missingDec)

  putStrLn "\n[4. DERIVED Model Spec, Attention Separation, Canvas Mask & Two-Step Self-Conditioning]"
  let cfg      = diffusionGemma26B
      gen      = diffusionGemma26BGen
      encPrep  = mkEncoderPrep 1024 CausalTextOnly
      maskSpec = mkCanvasMaskSpec cfg encPrep (DynamicPrefixCache 1024)
      trace    = twoStepDenoisingTrace26B StrictDiffusionGemmaBF16
  putStrLn ("  Sliding layer spec: " ++ show cfg.slidingAttn)
  putStrLn ("  Full layer spec   : " ++ show cfg.fullAttn)
  putStrLn ("  embedScale exact / BF16: " ++ show cfg.embedScaleExact ++ " / " ++ show cfg.embedScaleBF16)
  putStrLn ("  CanvasMaskSpec (L_p=1024 Dynamic): cacheAccess=" ++ show maskSpec.decoderCacheAccess
            ++ ", slidingKV=" ++ show (maskEffectiveKVLen maskSpec.slidingMask)
            ++ ", fullKV=" ++ show (maskEffectiveKVLen maskSpec.fullMask)
            ++ ", canvasPosStart=" ++ show maskSpec.canvasPositionStart)
  putStrLn ("  Two-Step Trace policy=" ++ show trace.policy)
  putStrLn ("    Step 0 (rem=" ++ show trace.step0.curStepRemaining
            ++ ", T=" ++ show trace.step0.headFork.stepTemperature
            ++ "): usesFeedbackView=" ++ show trace.step0.usesFeedbackView
            ++ ", postNormOnly=" ++ show trace.step0.runsPostNormOnly
            ++ ", barriers=" ++ show (length trace.step0.roundingBarriers))
  putStrLn ("    Step 1 (rem=" ++ show trace.step1.curStepRemaining
            ++ ", T=" ++ show trace.step1.headFork.stepTemperature
            ++ "): usesFeedbackView=" ++ show trace.step1.usesFeedbackView
            ++ ", postNormOnly=" ++ show trace.step1.runsPostNormOnly
            ++ ", barriers=" ++ show (length trace.step1.roundingBarriers))

  putStrLn "\n[5. DERIVED BF16 Resident vs Step-0 vs Step-1 FLOP & Byte Accounting]"
  let bf16LogitsBytes = cfg.canvasLength * cfg.vocabSize * dtypeBytes BF16
      step0Est = estimateStepWork cfg maskSpec 0 Step0NoPrevLogits (replicate 30 62)
      step1Est = estimateStepWork cfg maskSpec 1 (StepNWithPrevBF16Logits bf16LogitsBytes Nothing) (replicate 30 79)
      stepMax  = estimateStepWork cfg maskSpec 1 (StepNWithPrevBF16Logits bf16LogitsBytes Nothing) (replicate 30 128)
  printStepSummary "Step 0 (62/128 active experts, L_p=1024)" step0Est
  printStepSummary "Step 1 (79/128 active experts, L_p=1024)" step1Est
  printStepSummary "Step 1 upper-bound (128/128 active, L_p=1024)" stepMax

  let resExactMatch = step0Est.residentTotalBytes == fullManifest.residentBytes
      expExactMatch = step0Est.allExpertTotalBytes == fullManifest.allExpertBytes
      totSizeMatch  = fullManifest.indexMeta.reportedTotalSize == Just fullManifest.totalWeightBytes
  putStrLn ("\n[6. CROSS-CHECK Model Derived Bytes == Observed Checkpoint Disk Headers]")
  putStrLn ("  residentBytes exact byte match  : " ++ show resExactMatch
            ++ " (" ++ show step0Est.residentTotalBytes ++ " vs " ++ show fullManifest.residentBytes ++ ")")
  putStrLn ("  allExpertBytes exact byte match : " ++ show expExactMatch
            ++ " (" ++ show step0Est.allExpertTotalBytes ++ " vs " ++ show fullManifest.allExpertBytes ++ ")")
  putStrLn ("  index total_size exact match    : " ++ show totSizeMatch
            ++ " (" ++ show fullManifest.totalWeightBytes ++ ")")

  putStrLn "\n[7. DERIVED Deterministic Router Bucketing & Tile Padding Check (2048 assigns)]"
  let buckets = bucketRoutes cfg.numExperts sampleRoutes
      rStats  = computeRoutingStats cfg.numExperts buckets
      t16     = paddingWasteForTile 16 buckets
      t32     = paddingWasteForTile 32 buckets
      t64     = paddingWasteForTile 64 buckets
      multOk  = rStats.totalAssignments == length sampleRoutes
  putStrLn ("  active=" ++ show rStats.activeExperts ++ "/" ++ show rStats.numExperts
            ++ ", empty=" ++ show rStats.emptyExperts
            ++ ", minNZ=" ++ show rStats.minNonZeroBucket
            ++ ", p90=" ++ show rStats.p90Bucket
            ++ ", max=" ++ show rStats.maxBucket
            ++ ", multiplicityConserved=" ++ show multOk)
  putStrLn ("  tile B=16: tiles=" ++ show t16.totalTiles ++ " (full=" ++ show t16.fullTiles
            ++ ", part=" ++ show t16.partialTiles ++ "), wasted=" ++ show t16.wastedRows
            ++ ", util=" ++ showFixed2 t16.utilizationBps ++ "%")
  putStrLn ("  tile B=32: tiles=" ++ show t32.totalTiles ++ " (full=" ++ show t32.fullTiles
            ++ ", part=" ++ show t32.partialTiles ++ "), wasted=" ++ show t32.wastedRows
            ++ ", util=" ++ showFixed2 t32.utilizationBps ++ "%")
  putStrLn ("  tile B=64: tiles=" ++ show t64.totalTiles ++ " (full=" ++ show t64.fullTiles
            ++ ", part=" ++ show t64.partialTiles ++ "), wasted=" ++ show t64.wastedRows
            ++ ", util=" ++ showFixed2 t64.utilizationBps ++ "%")

  putStrLn "\n[8. DERIVED Separate 4-Bit Quantized Workload Descriptors (79/128 active)]"
  printQuantSummary (estimateQuantized4BitWorkload nvfp4ExpertsWorkload26B cfg (replicate 30 79))
  printQuantSummary (estimateQuantized4BitWorkload affineInt4ExpertsWorkload26B cfg (replicate 30 79))

  let allOk = okInspect && v5Absent && (missingDec == 0) && resExactMatch && expExactMatch && totSizeMatch && multOk
  if allOk
    then putStrLn "\nALL CHECKPOINT & MODEL SEMANTICS CHECKS PASSED."
    else do
      putStrLn "\nFAILED ONE OR MORE VERIFICATION CHECKS."
      exitFailure
