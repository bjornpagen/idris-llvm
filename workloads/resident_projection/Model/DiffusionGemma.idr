-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact typed model semantics, attention/mask separation, deterministic MoE
||| router bucketing, rounding-preserving two-step self-conditioning dataflow,
||| and FLOP/byte accounting for DiffusionGemma-26B-A4B-it.
|||
||| All architecture constants are verified directly against
||| `/Users/bjorn/models/diffusiongemma-26B-A4B-it/{config.json,generation_config.json}`
||| and the 11 safetensors shard headers on disk.
module Model.DiffusionGemma

import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.So
import Data.SortedMap
import Weights.Safetensors

%default total

--------------------------------------------------------------------------------
-- 1. Verified RoPE & Distinct Sliding vs Full/Global Layer Attention Semantics
--------------------------------------------------------------------------------

public export
data RoPEType
  = RoPEDefault
  | RoPEProportional

public export
Eq RoPEType where
  RoPEDefault      == RoPEDefault      = True
  RoPEProportional == RoPEProportional = True
  _                == _                = False

public export
Show RoPEType where
  show RoPEDefault      = "default"
  show RoPEProportional = "proportional"

public export
record RoPESpec where
  constructor MkRoPESpec
  ropeType            : RoPEType
  ropeTheta           : Double
  headDim             : Nat
  partialRotaryFactor : Double
  rotaryDim           : Nat
  unrotatedDim        : Nat
  0 validRotarySplit  : So (rotaryDim + unrotatedDim == headDim)

||| Global full-attention layers share K and V projections (`v_proj` is absent
||| from the checkpoint: `V_raw = K_raw`, then `k_norm + RoPE` on K and
||| unscaled `v_norm` on V). Sliding layers have a dedicated `v_proj.weight`.
public export
data KVProjKind
  = SeparateVProj
  | SharedKVProj

public export
Eq KVProjKind where
  SeparateVProj == SeparateVProj = True
  SharedKVProj  == SharedKVProj  = True
  _             == _             = False

public export
Show KVProjKind where
  show SeparateVProj = "separate-v_proj"
  show SharedKVProj  = "shared-k_eq_v(no-v_proj)"

||| Strictly separates the 25 local sliding-window layers from the 5 global
||| full-attention layers (indices 5, 11, 17, 23, 29). Making these distinct
||| constructors prevents flattening sliding and full layers into a single mask
||| or looking up a nonexistent `v_proj.weight` on a full-attention layer.
public export
data LayerAttentionKind : Type where
  SlidingLocalAttention :
    (attnHeads : Nat) ->
    (kvHeads : Nat) ->
    (headDim : Nat) ->
    (slidingWindow : Nat) ->
    (rope : RoPESpec) ->
    LayerAttentionKind
  FullGlobalAttention :
    (attnHeads : Nat) ->
    (kvHeads : Nat) ->
    (headDim : Nat) ->
    (rope : RoPESpec) ->
    LayerAttentionKind

public export
Show LayerAttentionKind where
  show (SlidingLocalAttention ah kvh hd w r) =
    "SlidingLocalAttention(Q=" ++ show ah ++ ", KV=" ++ show kvh
    ++ ", headDim=" ++ show hd ++ ", window=" ++ show w
    ++ ", v_proj=separate, rope=" ++ show r.ropeType
    ++ ", theta=" ++ show r.ropeTheta ++ ", rotaryDim=" ++ show r.rotaryDim ++ ")"
  show (FullGlobalAttention ah kvh hd r) =
    "FullGlobalAttention(Q=" ++ show ah ++ ", KV=" ++ show kvh
    ++ ", headDim=" ++ show hd ++ ", window=global"
    ++ ", v_proj=shared-k_eq_v, rope=" ++ show r.ropeType
    ++ ", theta=" ++ show r.ropeTheta ++ ", rotaryDim=" ++ show r.rotaryDim
    ++ "/" ++ show hd ++ ")"

public export
attnHeadCount : LayerAttentionKind -> Nat
attnHeadCount (SlidingLocalAttention ah _ _ _ _) = ah
attnHeadCount (FullGlobalAttention   ah _ _ _)   = ah

public export
attnKVHeadCount : LayerAttentionKind -> Nat
attnKVHeadCount (SlidingLocalAttention _ kvh _ _ _) = kvh
attnKVHeadCount (FullGlobalAttention   _ kvh _ _)   = kvh

public export
attnHeadDim : LayerAttentionKind -> Nat
attnHeadDim (SlidingLocalAttention _ _ hd _ _) = hd
attnHeadDim (FullGlobalAttention   _ _ hd _)   = hd

public export
attnKVProjKind : LayerAttentionKind -> KVProjKind
attnKVProjKind (SlidingLocalAttention _ _ _ _ _) = SeparateVProj
attnKVProjKind (FullGlobalAttention   _ _ _ _)   = SharedKVProj

public export
attnSlidingWindow : LayerAttentionKind -> Maybe Nat
attnSlidingWindow (SlidingLocalAttention _ _ _ w _) = Just w
attnSlidingWindow (FullGlobalAttention   _ _ _ _)   = Nothing

public export
attnRoPE : LayerAttentionKind -> RoPESpec
attnRoPE (SlidingLocalAttention _ _ _ _ r) = r
attnRoPE (FullGlobalAttention   _ _ _ r)   = r

public export
isFullGlobalLayer : LayerAttentionKind -> Bool
isFullGlobalLayer (FullGlobalAttention _ _ _ _) = True
isFullGlobalLayer (SlidingLocalAttention _ _ _ _ _) = False

public export
slidingRoPE26B : RoPESpec
slidingRoPE26B = MkRoPESpec RoPEDefault 10000.0 256 1.0 256 0 Oh

public export
fullRoPE26B : RoPESpec
fullRoPE26B = MkRoPESpec RoPEProportional 1000000.0 512 0.25 128 384 Oh

public export
slidingAttn26B : LayerAttentionKind
slidingAttn26B = SlidingLocalAttention 16 8 256 1024 slidingRoPE26B

public export
fullAttn26B : LayerAttentionKind
fullAttn26B = FullGlobalAttention 16 2 512 fullRoPE26B

||| Exact 30-layer schedule verified from `text_config.layer_types`:
||| 5 sliding layers followed by 1 full layer, repeated 5 times
||| (full layers at 0-based indices 5, 11, 17, 23, 29).
public export
layerKindAtIdx : Nat -> LayerAttentionKind
layerKindAtIdx idx =
  if natMod idx 6 == 5 then fullAttn26B else slidingAttn26B

public export
layerKindAt : Fin 30 -> LayerAttentionKind
layerKindAt i = layerKindAtIdx (finToNat i)

||| Exact checkpoint tensor keys under `model.decoder.layers.<idx>.*` for a
||| layer of the given attention kind (22 keys for sliding, 21 for full).
public export
expectedLayerKeys : (layerIdx : Nat) -> LayerAttentionKind -> List String
expectedLayerKeys idx kind =
  let p = "model.decoder.layers." ++ show idx ++ "."
      attnKeys = case attnKVProjKind kind of
        SeparateVProj =>
          [ p ++ "self_attn.q_proj.weight"
          , p ++ "self_attn.k_proj.weight"
          , p ++ "self_attn.v_proj.weight"
          , p ++ "self_attn.o_proj.weight"
          , p ++ "self_attn.q_norm.weight"
          , p ++ "self_attn.k_norm.weight"
          ]
        SharedKVProj =>
          [ p ++ "self_attn.q_proj.weight"
          , p ++ "self_attn.k_proj.weight"
          , p ++ "self_attn.o_proj.weight"
          , p ++ "self_attn.q_norm.weight"
          , p ++ "self_attn.k_norm.weight"
          ]
      sharedKeys =
        [ p ++ "mlp.gate_proj.weight"
        , p ++ "mlp.up_proj.weight"
        , p ++ "mlp.down_proj.weight"
        , p ++ "router.proj.weight"
        , p ++ "router.scale"
        , p ++ "router.per_expert_scale"
        , p ++ "experts.gate_up_proj"
        , p ++ "experts.down_proj"
        , p ++ "input_layernorm.weight"
        , p ++ "post_attention_layernorm.weight"
        , p ++ "pre_feedforward_layernorm.weight"
        , p ++ "post_feedforward_layernorm_1.weight"
        , p ++ "pre_feedforward_layernorm_2.weight"
        , p ++ "post_feedforward_layernorm_2.weight"
        , p ++ "post_feedforward_layernorm.weight"
        , p ++ "layer_scalar"
        ]
  in attnKeys ++ sharedKeys

--------------------------------------------------------------------------------
-- 2. Verified DiffusionGemma-26B-A4B-it Architecture & Generation Specs
--------------------------------------------------------------------------------

public export
record DiffusionGemmaConfig where
  constructor MkDiffusionGemmaConfig
  canvasLength          : Nat
  numLayers             : Nat
  numSlidingLayers      : Nat
  numFullLayers         : Nat
  hiddenSize            : Nat
  vocabSize             : Nat
  numExperts            : Nat
  topK                  : Nat
  expertIntermediate    : Nat
  sharedIntermediate    : Nat
  slidingWindow         : Nat
  maxPositionEmbeddings : Nat
  finalLogitSoftcap     : Double
  rmsNormEps            : Double
  attnScale             : Double
  embedScaleExact       : Double
  embedScaleBF16        : Double
  tieWordEmbeddings     : Bool
  hiddenActivation      : String
  bosTokenId            : Nat
  padTokenId            : Nat
  eosTokenIdsConfig     : List Nat
  boiTokenId            : Nat
  imageTokenId          : Nat
  eoiTokenId            : Nat
  slidingAttn           : LayerAttentionKind
  fullAttn              : LayerAttentionKind
  layerSchedule         : List LayerAttentionKind

public export
diffusionGemma26B : DiffusionGemmaConfig
diffusionGemma26B =
  MkDiffusionGemmaConfig
    256                  -- canvas_length
    30                   -- num_hidden_layers
    25                   -- sliding_attention count
    5                    -- full_attention count
    2816                 -- hidden_size
    262144               -- vocab_size
    128                  -- num_experts
    8                    -- top_k_experts
    704                  -- moe_intermediate_size
    2112                 -- intermediate_size (shared MLP & self-conditioning MLP)
    1024                 -- sliding_window
    262144               -- max_position_embeddings
    30.0                 -- final_logit_softcapping
    1.0e-6               -- rms_norm_eps
    1.0                  -- explicit attention scaling (Q/K/V RMSNorm replaces 1/sqrt(d))
    (sqrt 2816.0)        -- exact sqrt(2816) = 53.0659966456864
    53.0                 -- BF16 downcast of sqrt(2816) used by ScaledWordEmbedding
    True                 -- tie_word_embeddings
    "gelu_pytorch_tanh"  -- hidden_activation
    2                    -- bos_token_id
    0                    -- pad_token_id
    [1, 106]             -- top-level config.json eos_token_id (text_config has 1)
    255999               -- boi_token_id
    258880               -- image_token_id
    258882               -- eoi_token_id
    slidingAttn26B
    fullAttn26B
    (map layerKindAtIdx [0..29])

||| Verified generation defaults from `generation_config.json`.
||| Note that `eos_token_id` is `[1, 106, 50]` here (adding token `50` over
||| `config.json`'s `[1, 106]`).
public export
record DiffusionGenerationSpec where
  constructor MkDiffusionGenerationSpec
  maxDenoisingSteps     : Nat
  0 nonZeroSteps        : NonZero maxDenoisingSteps
  invMaxDenoisingSteps  : Double
  maxNewTokens          : Nat
  tMax                  : Double
  tMin                  : Double
  entropyBound          : Double
  stabilityThreshold    : Nat
  confidenceThreshold   : Double
  eosTokenIdsGen        : List Nat
  padTokenId            : Nat

public export
diffusionGemma26BGen : DiffusionGenerationSpec
diffusionGemma26BGen =
  MkDiffusionGenerationSpec
    48
    ItIsSucc
    0.020833333333333332 -- 1 / 48
    256
    0.8
    0.4
    0.1
    1
    0.005
    [1, 106, 50]
    0

||| Linear temperature schedule matching `LinearTemperatureScheduleLogitsProcessor`:
||| `curStepRemaining` counts down from `maxDenoisingSteps` (step 0) to `1`.
public export
temperatureAtStep : DiffusionGenerationSpec -> (curStepRemaining : Nat) -> Double
temperatureAtStep g curStepRemaining =
  g.tMin + (g.tMax - g.tMin) * (cast curStepRemaining * g.invMaxDenoisingSteps)

--------------------------------------------------------------------------------
-- 3. Distinct Encoder Prep, KV Cache Extent, and Decoder Canvas Mask Spec
--------------------------------------------------------------------------------

||| Cache mutation capability indexed into the type: only the encoder writes
||| prefix KV entries, and the decoder holds strictly read-only cache access.
public export
data CacheAccessMode
  = EncoderWriteOnce
  | DecoderReadOnly

public export
Show CacheAccessMode where
  show EncoderWriteOnce = "encoder-write-once"
  show DecoderReadOnly  = "decoder-read-only"

||| Encoder attention over the prompt (`use_bidirectional_attention = "vision"`):
||| causal over text tokens, bidirectional within contiguous vision token spans.
public export
data EncoderBidirectionalMode
  = CausalTextOnly
  | CausalTextWithBidirectionalVision (List (Nat, Nat))

public export
record EncoderPrepSpec where
  constructor MkEncoderPrepSpec
  promptLen         : Nat
  bidirectionalMode : EncoderBidirectionalMode
  cacheAccess       : CacheAccessMode
  0 encoderWrites   : cacheAccess = EncoderWriteOnce

public export
mkEncoderPrep : (promptLen : Nat) -> EncoderBidirectionalMode -> EncoderPrepSpec
mkEncoderPrep pLen mode = MkEncoderPrepSpec pLen mode EncoderWriteOnce Refl

public export
data KVCacheStorageKind : Type where
  DynamicPrefixCache : (promptLen : Nat) -> KVCacheStorageKind
  StaticPrefixCache :
    (promptLen : Nat) ->
    (maxCacheLen : Nat) ->
    (0 fits : So (promptLen <= maxCacheLen)) ->
    KVCacheStorageKind

public export
record PrefixKVCacheExtent where
  constructor MkPrefixKVCacheExtent
  storage                : KVCacheStorageKind
  promptActiveLen        : Nat
  slidingCachedActiveLen : Nat
  slidingCachedAllocLen  : Nat
  fullCachedActiveLen    : Nat
  fullCachedAllocLen     : Nat

public export
mkPrefixKVCacheExtent : DiffusionGemmaConfig -> KVCacheStorageKind -> PrefixKVCacheExtent
mkPrefixKVCacheExtent cfg st@(DynamicPrefixCache pLen) =
  let winCap = minus cfg.slidingWindow 1
      slLen  = min pLen winCap
  in MkPrefixKVCacheExtent st pLen slLen slLen pLen pLen
mkPrefixKVCacheExtent cfg st@(StaticPrefixCache pLen maxLen _) =
  let slAlloc  = min maxLen cfg.slidingWindow
      slActive = min pLen slAlloc
  in MkPrefixKVCacheExtent st pLen slActive slAlloc pLen maxLen

||| Distinct decoder attention mask contracts for sliding vs full layers.
||| In both cases the canvas attends bidirectionally over itself and the valid
||| prefix KV slots while masking out any unused static-cache padding slots.
public export
data LayerMaskContract : Type where
  SlidingCanvasMask :
    (prefixActive : Nat) ->
    (prefixPadded : Nat) ->
    (canvasLen : Nat) ->
    (slidingWindow : Nat) ->
    LayerMaskContract
  FullCanvasMask :
    (prefixActive : Nat) ->
    (prefixPadded : Nat) ->
    (canvasLen : Nat) ->
    LayerMaskContract

public export
maskEffectiveKVLen : LayerMaskContract -> Nat
maskEffectiveKVLen (SlidingCanvasMask pAct _ cLen _) = pAct + cLen
maskEffectiveKVLen (FullCanvasMask    pAct _ cLen)   = pAct + cLen

public export
maskAllocatedKVLen : LayerMaskContract -> Nat
maskAllocatedKVLen (SlidingCanvasMask pAct pPad cLen _) = pAct + pPad + cLen
maskAllocatedKVLen (FullCanvasMask    pAct pPad cLen)   = pAct + pPad + cLen

public export
record CanvasMaskSpec where
  constructor MkCanvasMaskSpec
  encoderPrep         : EncoderPrepSpec
  kvCacheExtent       : PrefixKVCacheExtent
  canvasLen           : Nat
  canvasPositionStart : Nat
  decoderCacheAccess  : CacheAccessMode
  0 decoderIsReadOnly : decoderCacheAccess = DecoderReadOnly
  slidingMask         : LayerMaskContract
  fullMask            : LayerMaskContract

public export
mkCanvasMaskSpec :
  DiffusionGemmaConfig ->
  EncoderPrepSpec ->
  KVCacheStorageKind ->
  CanvasMaskSpec
mkCanvasMaskSpec cfg enc storage =
  let ext   = mkPrefixKVCacheExtent cfg storage
      slPad = minus ext.slidingCachedAllocLen ext.slidingCachedActiveLen
      flPad = minus ext.fullCachedAllocLen ext.fullCachedActiveLen
  in MkCanvasMaskSpec
       enc
       ext
       cfg.canvasLength
       ext.promptActiveLen
       DecoderReadOnly
       Refl
       (SlidingCanvasMask ext.slidingCachedActiveLen slPad cfg.canvasLength cfg.slidingWindow)
       (FullCanvasMask ext.fullCachedActiveLen flPad cfg.canvasLength)

public export
layerMaskFor : CanvasMaskSpec -> LayerAttentionKind -> LayerMaskContract
layerMaskFor spec (SlidingLocalAttention _ _ _ _ _) = spec.slidingMask
layerMaskFor spec (FullGlobalAttention   _ _ _ _)   = spec.fullMask

--------------------------------------------------------------------------------
-- 4. Exact MoE Router Pipeline & Deterministic Expert Bucketing
--------------------------------------------------------------------------------

||| Ordered router stages matching `DiffusionGemmaTextRouter.forward`:
||| unscaled RMSNorm -> `* router.scale * (H^-0.5)` -> `router.proj` ->
||| FP32 softmax -> top-8 selection -> top-8 sum-to-1 renorm ->
||| `* per_expert_scale[top_k_index]`.
public export
data RouterStage : Type where
  RouterUnscaledRMSNorm : (eps : Double) -> RouterStage
  RouterScaleAndRootInv : (hiddenSize : Nat) -> RouterStage
  RouterLinearProj      : (hiddenSize : Nat) -> (numExperts : Nat) -> RouterStage
  RouterSoftmaxFP32     : RouterStage
  RouterTopKSelect      : (topK : Nat) -> RouterStage
  RouterTopKRenormalize : RouterStage
  RouterPerExpertScale  : (numExperts : Nat) -> RouterStage

public export
routerPipeline26B : List RouterStage
routerPipeline26B =
  [ RouterUnscaledRMSNorm 1.0e-6
  , RouterScaleAndRootInv 2816
  , RouterLinearProj 2816 128
  , RouterSoftmaxFP32
  , RouterTopKSelect 8
  , RouterTopKRenormalize
  , RouterPerExpertScale 128
  ]

public export
record RouteAssignment where
  constructor MkRouteAssignment
  tokenIdx : Nat
  slotIdx  : Nat
  expertId : Nat
  weight   : Double

public export
record ExpertBucket where
  constructor MkExpertBucket
  expertId    : Nat
  assignments : List RouteAssignment
  bucketSize  : Nat

compareRouteOrder : RouteAssignment -> RouteAssignment -> Ordering
compareRouteOrder a b =
  case compare a.tokenIdx b.tokenIdx of
    EQ  => compare a.slotIdx b.slotIdx
    ord => ord

insertRouteSorted : RouteAssignment -> List RouteAssignment -> List RouteAssignment
insertRouteSorted x [] = [x]
insertRouteSorted x (y :: ys) =
  case compareRouteOrder x y of
    GT => y :: insertRouteSorted x ys
    _  => x :: y :: ys

||| Deterministically groups router assignments into per-expert buckets `0..E-1`
||| (ascending `expertId`), preserving exact multiplicity and deterministic
||| `(tokenIdx, slotIdx)` scatter-combine order within every bucket.
public export
bucketRoutes : (numExperts : Nat) -> List RouteAssignment -> List ExpertBucket
bucketRoutes numExperts routes =
  let validRoutes = filter (\r => r.expertId < numExperts) routes
      grouped : SortedMap Nat (List RouteAssignment)
      grouped = foldl
                  (\acc, r => SortedMap.insertWith (++) r.expertId [r] acc)
                  SortedMap.empty
                  validRoutes
      mkBucket : Nat -> ExpertBucket
      mkBucket eid =
        let raw    = fromMaybe [] (SortedMap.lookup eid grouped)
            sorted = foldl (\acc, r => insertRouteSorted r acc) [] raw
        in MkExpertBucket eid sorted (length sorted)
  in case numExperts of
       Z   => []
       S k => map mkBucket [0..k]

public export
record TilePaddingStats where
  constructor MkTilePaddingStats
  tileSize         : Nat
  totalAssignments : Nat
  totalTiles       : Nat
  fullTiles        : Nat
  partialTiles     : Nat
  paddedRows       : Nat
  wastedRows       : Nat
  utilizationBps   : Nat
  utilization      : Double

||| Computes exact tile count, full/partial split, and padding row waste for a
||| uniform M-tile size `tileB` across all non-empty expert buckets.
public export
paddingWasteForTile :
  (tileB : Nat) ->
  {auto 0 nz : NonZero tileB} ->
  List ExpertBucket ->
  TilePaddingStats
paddingWasteForTile tileB buckets =
  let step : (Nat, Nat, Nat, Nat) -> ExpertBucket -> (Nat, Nat, Nat, Nat)
      step (assigns, tiles, fulls, parts) b =
        case b.bucketSize of
          Z => (assigns, tiles, fulls, parts)
          c =>
            let t = natCeilDiv c tileB
                f = natDiv c tileB
                p : Nat = if natMod c tileB == 0 then 0 else 1
            in (assigns + c, tiles + t, fulls + f, parts + p)
  in case foldl step (0, 0, 0, 0) buckets of
       (totAssign, totTiles, totFull, totPart) =>
         let padded : Nat = totTiles * tileB
             wasted : Nat = minus padded totAssign
             bps : Nat = case padded of
                           Z   => 10000
                           S k => natDiv (totAssign * 10000) (S k)
             util : Double = cast bps * 0.0001
         in MkTilePaddingStats tileB totAssign totTiles totFull totPart padded wasted bps util

public export
record RoutingStats where
  constructor MkRoutingStats
  numExperts       : Nat
  totalAssignments : Nat
  activeExperts    : Nat
  emptyExperts     : Nat
  minNonZeroBucket : Nat
  maxBucket        : Nat
  p90Bucket        : Nat
  singletonExperts : Nat
  tailExpertsLE16  : Nat
  heavyExpertsGT16 : Nat

insertNatAsc : Nat -> List Nat -> List Nat
insertNatAsc x [] = [x]
insertNatAsc x (y :: ys) = if x <= y then x :: y :: ys else y :: insertNatAsc x ys

sortNatsAsc : List Nat -> List Nat
sortNatsAsc = foldl (\acc, x => insertNatAsc x acc) []

nthOrZero : Nat -> List Nat -> Nat
nthOrZero _ []        = 0
nthOrZero Z (x :: _)  = x
nthOrZero (S k) (_ :: xs) = nthOrZero k xs

||| Exact routing sparsity and skew summary over `bucketRoutes` output.
public export
computeRoutingStats : (numExperts : Nat) -> List ExpertBucket -> RoutingStats
computeRoutingStats numExperts buckets =
  let sizes    = map (.bucketSize) buckets
      totA     = foldl (+) 0 sizes
      nonZeros = sortNatsAsc (filter (> 0) sizes)
      active   = length nonZeros
      empty    = minus numExperts active
      minNZ    = fromMaybe 0 (head' nonZeros)
      maxB     = foldl max 0 nonZeros
      p90Idx   = case active of
                   Z   => 0
                   S k => natDiv (9 * k) 10
      p90B     = nthOrZero p90Idx nonZeros
      singles  = length (filter (== 1) nonZeros)
      tails    = length (filter (<= 16) nonZeros)
      heavies  = length (filter (> 16) nonZeros)
  in MkRoutingStats numExperts totA active empty minNZ maxB p90B singles tails heavies

--------------------------------------------------------------------------------
-- 5. Exact Two-Step Denoising & Self-Conditioning Dataflow (Rounding Barriers)
--------------------------------------------------------------------------------

||| Precision contract governing self-conditioning vocabulary contractions.
||| Default `StrictDiffusionGemmaBF16` preserves every HuggingFace cast boundary.
public export
data PrecisionPolicy : Type where
  StrictDiffusionGemmaBF16 : PrecisionPolicy
  RelaxedSelfCondF32Online : (justification : String) -> PrecisionPolicy

public export
Show PrecisionPolicy where
  show StrictDiffusionGemmaBF16        = "StrictDiffusionGemmaBF16"
  show (RelaxedSelfCondF32Online why)  = "RelaxedSelfCondF32Online(" ++ why ++ ")"

||| Every explicit precision-narrowing barrier in the denoising loop.
public export
data SelfCondRoundingPoint
  = RoundProcessedLogitsToEmbedDType
  | RoundSoftmaxProbsToEmbedDType
  | RoundEmbedScaleToEmbedDType

public export
Show SelfCondRoundingPoint where
  show RoundProcessedLogitsToEmbedDType =
    "RoundProcessedLogitsToEmbedDType: FP32 [256,262144] (256 MiB) -> BF16 [256,262144] (128 MiB)"
  show RoundSoftmaxProbsToEmbedDType =
    "RoundSoftmaxProbsToEmbedDType: softmax_f32(prev_bf16) -> cast BF16 -> tied P_bf16 x E"
  show RoundEmbedScaleToEmbedDType =
    "RoundEmbedScaleToEmbedDType: sqrt(2816)=53.066 -> BF16 53.0"

||| Evidence required before any optimizer pass may collapse
||| `FP32 softmax -> cast BF16 -> P_bf16 x E` into a single FP32 online weighted sum.
||| Uninhabited for `StrictDiffusionGemmaBF16`, making unauthorized fusion a
||| compile-time type error.
public export
data SelfCondCollapseProof : PrecisionPolicy -> Type where
  AllowOnlineF32Collapse :
    (why : String) ->
    SelfCondCollapseProof (RelaxedSelfCondF32Online why)

public export
Uninhabited (SelfCondCollapseProof StrictDiffusionGemmaBF16) where
  uninhabited (AllowOnlineF32Collapse _) impossible

public export
record SelfCondBatchMask where
  constructor MkSelfCondBatchMask
  batchSize         : Nat
  activeExampleMask : List Bool

||| Exact state carried into the decoder's self-conditioning entry block.
||| - Step 0 (`Step0NoPrevLogits`): skips `P_bf16 x E` (0 feedback FLOPs) and
|||   skips the bias-free SC gated MLP (`pre_norm(0) = 0`), while still running
|||   unscaled `self_conditioning.post_norm(inputs_embeds)`.
||| - Step >= 1 (`StepNWithPrevBF16Logits`): consumes the previous step's
|||   BF16-rounded processed logits (128 MiB for 256x262144 BF16), runs FP32
|||   softmax -> explicit `RoundSoftmaxProbsToEmbedDType` -> tied `FeedbackView`
|||   multiply `P_bf16 x E` -> `* embedScaleBF16` -> optional batch mask ->
|||   gated conditioning MLP (`pre_norm`, `gate_proj`, `up_proj`, `down_proj`,
|||   residual add, `post_norm`).
public export
data PrevStepLogitsState : Type where
  Step0NoPrevLogits : PrevStepLogitsState
  StepNWithPrevBF16Logits :
    (prevLogitsBytes : Nat) ->
    (batchMask : Maybe SelfCondBatchMask) ->
    PrevStepLogitsState

public export
hasSelfCondFeedback : PrevStepLogitsState -> Bool
hasSelfCondFeedback Step0NoPrevLogits             = False
hasSelfCondFeedback (StepNWithPrevBF16Logits _ _) = True

public export
record SamplerConsumerSpec where
  constructor MkSamplerConsumerSpec
  observedLogitsDType       : StDType
  0 observesFP32            : observedLogitsDType = F32
  samplerProbDType          : StDType
  0 probsFP32               : samplerProbDType = F32
  entropyBound              : Double
  computesSampleAndArgmax   : Bool
  preservesFinishedExamples : Bool
  stabilityThreshold        : Nat
  confidenceThreshold       : Double

public export
record NextStepStateSpec where
  constructor MkNextStepStateSpec
  roundingBarrier   : SelfCondRoundingPoint
  0 roundsToEmbed   : roundingBarrier = RoundProcessedLogitsToEmbedDType
  storedLogitsDType : StDType
  0 storesBF16      : storedLogitsDType = BF16
  storedLogitsBytes : Nat

||| Explicitly models the post-head fan-out into TWO distinct consumers:
|||   1. Sampler & stopping criteria observe FP32 processed logits (256 MiB).
|||   2. Next-step self-conditioning state rounds processed logits to BF16 (128 MiB).
public export
record HeadOutputFork where
  constructor MkHeadOutputFork
  canvasLen         : Nat
  vocabSize         : Nat
  headView          : TiedViewRole
  softcap           : Double
  curStepRemaining  : Nat
  stepTemperature   : Double
  rawLogitsFP32Bytes : Nat
  samplerConsumer   : SamplerConsumerSpec
  nextStateProducer : NextStepStateSpec

public export
record DenoisingStepSpec where
  constructor MkDenoisingStepSpec
  stepIndex         : Nat
  curStepRemaining  : Nat
  prevLogitsState   : PrevStepLogitsState
  runsPostNormOnly  : Bool
  usesFeedbackView  : Bool
  usesHeadView      : Bool
  headFork          : HeadOutputFork
  roundingBarriers  : List SelfCondRoundingPoint

public export
record TwoStepDenoisingTrace where
  constructor MkTwoStepDenoisingTrace
  policy : PrecisionPolicy
  step0  : DenoisingStepSpec
  step1  : DenoisingStepSpec

public export
mkHeadOutputFork :
  DiffusionGemmaConfig ->
  DiffusionGenerationSpec ->
  (curStepRemaining : Nat) ->
  HeadOutputFork
mkHeadOutputFork cfg gen curRem =
  let elems    = cfg.canvasLength * cfg.vocabSize
      fp32B    = elems * dtypeBytes F32
      bf16B    = elems * dtypeBytes BF16
      sampler  = MkSamplerConsumerSpec
                   F32 Refl F32 Refl
                   gen.entropyBound True True
                   gen.stabilityThreshold gen.confidenceThreshold
      nextSt   = MkNextStepStateSpec
                   RoundProcessedLogitsToEmbedDType Refl
                   BF16 Refl bf16B
  in MkHeadOutputFork
       cfg.canvasLength
       cfg.vocabSize
       HeadView
       cfg.finalLogitSoftcap
       curRem
       (temperatureAtStep gen curRem)
       fp32B
       sampler
       nextSt

public export
twoStepDenoisingTrace26B : PrecisionPolicy -> TwoStepDenoisingTrace
twoStepDenoisingTrace26B policy =
  let cfg   = diffusionGemma26B
      gen   = diffusionGemma26BGen
      bf16B = cfg.canvasLength * cfg.vocabSize * dtypeBytes BF16 -- 134,217,728 B = 128 MiB
      s0    = MkDenoisingStepSpec
                0
                gen.maxDenoisingSteps
                Step0NoPrevLogits
                True
                False
                True
                (mkHeadOutputFork cfg gen gen.maxDenoisingSteps)
                [ RoundEmbedScaleToEmbedDType
                , RoundProcessedLogitsToEmbedDType
                ]
      s1    = MkDenoisingStepSpec
                1
                (minus gen.maxDenoisingSteps 1)
                (StepNWithPrevBF16Logits bf16B Nothing)
                False
                True
                True
                (mkHeadOutputFork cfg gen (minus gen.maxDenoisingSteps 1))
                [ RoundSoftmaxProbsToEmbedDType
                , RoundEmbedScaleToEmbedDType
                , RoundProcessedLogitsToEmbedDType
                ]
  in MkTwoStepDenoisingTrace policy s0 s1

--------------------------------------------------------------------------------
-- 6. Exact BF16 FLOP & Weight-Traffic Accounting (Parameterized by Active Experts)
--------------------------------------------------------------------------------

public export
usefulGemmFlops : (m, n, k : Nat) -> Nat
usefulGemmFlops m n k = 2 * m * n * k

||| Exact BF16 bytes for a single routed expert (gate_up [2*D_e, H] + down [H, D_e]).
public export
bf16BytesPerExpert : DiffusionGemmaConfig -> Nat
bf16BytesPerExpert cfg =
  (2 * cfg.expertIntermediate * cfg.hiddenSize + cfg.hiddenSize * cfg.expertIntermediate) * dtypeBytes BF16

||| Exact BF16 bytes for the tied vocabulary embedding matrix `[V, H]`
||| (`1,476,395,008` bytes = `1.375 GiB`), counted ONCE in resident storage.
public export
bf16TiedEmbedBytes : DiffusionGemmaConfig -> Nat
bf16TiedEmbedBytes cfg = cfg.vocabSize * cfg.hiddenSize * dtypeBytes BF16

||| Exact BF16 bytes for `model.decoder.self_conditioning.*`
||| (`pre_norm` + `gate_proj` + `up_proj` + `down_proj` = `35,689,984` bytes).
public export
bf16SelfCondBytes : DiffusionGemmaConfig -> Nat
bf16SelfCondBytes cfg =
  (3 * cfg.sharedIntermediate * cfg.hiddenSize + cfg.hiddenSize) * dtypeBytes BF16

||| Exact BF16 bytes for `model.decoder.norm.weight` (`5,632` bytes).
public export
bf16FinalNormBytes : DiffusionGemmaConfig -> Nat
bf16FinalNormBytes cfg = cfg.hiddenSize * dtypeBytes BF16

||| Exact BF16 attention projection + Q/K norm bytes for one decoder layer.
||| Accounts for `SeparateVProj` on sliding layers vs `SharedKVProj` (no `v_proj`)
||| on full layers.
public export
bf16LayerAttnBytes : DiffusionGemmaConfig -> LayerAttentionKind -> Nat
bf16LayerAttnBytes cfg kind =
  let h    = cfg.hiddenSize
      hd   = attnHeadDim kind
      qDim = attnHeadCount kind * hd
      kvDim = attnKVHeadCount kind * hd
      qBytes = qDim * h * dtypeBytes BF16
      kBytes = kvDim * h * dtypeBytes BF16
      vBytes = case attnKVProjKind kind of
                 SeparateVProj => kvDim * h * dtypeBytes BF16
                 SharedKVProj  => 0
      oBytes = h * qDim * dtypeBytes BF16
      normB  = 2 * hd * dtypeBytes BF16 -- q_norm + k_norm (v_norm is unscaled)
  in qBytes + kBytes + vBytes + oBytes + normB

||| Exact BF16 bytes for one layer's resident weights (attention + shared MLP +
||| router + 7 RMSNorms + 1-element `layer_scalar`).
public export
bf16LayerResidentBytes : DiffusionGemmaConfig -> LayerAttentionKind -> Nat
bf16LayerResidentBytes cfg kind =
  let h       = cfg.hiddenSize
      attnB   = bf16LayerAttnBytes cfg kind
      mlpB    = 3 * cfg.sharedIntermediate * h * dtypeBytes BF16
      routerB = (cfg.numExperts * h + h + cfg.numExperts) * dtypeBytes BF16
      normsB  = (7 * h + 1) * dtypeBytes BF16 -- 7 layernorms + 1 BF16 layer_scalar
  in attnB + mlpB + routerB + normsB

public export
record LayerWorkEstimate where
  constructor MkLayerWorkEstimate
  layerIdx              : Nat
  attnKind              : LayerAttentionKind
  activeExperts         : Nat
  effectiveKVLen        : Nat
  attnProjFlops         : Nat
  attnCoreFlops         : Nat
  sharedMlpFlops        : Nat
  routerFlops           : Nat
  routedExpertFlops     : Nat
  totalLayerGemmFlops   : Nat
  totalLayerFlops       : Nat
  residentWeightBytes   : Nat
  streamedExpertBytes   : Nat
  allExpertBytes        : Nat

public export
estimateLayerWork :
  DiffusionGemmaConfig ->
  CanvasMaskSpec ->
  (layerIdx : Nat) ->
  (activeExperts : Nat) ->
  LayerWorkEstimate
estimateLayerWork cfg maskSpec idx rawActive =
  let kind    = layerKindAtIdx idx
      active  = min rawActive cfg.numExperts
      s       = cfg.canvasLength
      h       = cfg.hiddenSize
      hd      = attnHeadDim kind
      qDim    = attnHeadCount kind * hd
      kvDim   = attnKVHeadCount kind * hd
      vFlops  = case attnKVProjKind kind of
                  SeparateVProj => usefulGemmFlops s kvDim h
                  SharedKVProj  => 0
      attnPF  = usefulGemmFlops s qDim h
              + usefulGemmFlops s kvDim h
              + vFlops
              + usefulGemmFlops s h qDim
      kvLen   = maskEffectiveKVLen (layerMaskFor maskSpec kind)
      -- Q@K^T + P@V across all query heads: 2 * (2 * numHeads * S * kvLen * hd)
      attnCF  = 4 * attnHeadCount kind * s * kvLen * hd
      mlpF    = 3 * usefulGemmFlops s cfg.sharedIntermediate h
      routerF = usefulGemmFlops s cfg.numExperts h
      -- Fixed S * topK assignments regardless of how many distinct experts are hit.
      assigns = s * cfg.topK
      expF    = usefulGemmFlops assigns (2 * cfg.expertIntermediate) h
              + usefulGemmFlops assigns h cfg.expertIntermediate
      gemmF   = attnPF + mlpF + routerF + expF
      resB    = bf16LayerResidentBytes cfg kind
      expOne  = bf16BytesPerExpert cfg
      strB    = active * expOne
      allB    = cfg.numExperts * expOne
  in MkLayerWorkEstimate
       idx kind active kvLen
       attnPF attnCF mlpF routerF expF
       gemmF (gemmF + attnCF)
       resB strB allB

public export
record StepWorkEstimate where
  constructor MkStepWorkEstimate
  stepIndex                : Nat
  prevLogitsState          : PrevStepLogitsState
  prefixLen                : Nat
  activeExpertsPerLayer    : List Nat
  layerEstimates           : List LayerWorkEstimate
  lmHeadFlops              : Nat
  selfCondFeedbackFlops    : Nat
  selfCondMlpFlops         : Nat
  totalDenseProjFlops      : Nat
  totalExpertFlops         : Nat
  totalAttnCoreFlops       : Nat
  totalUsefulGemmFlops     : Nat
  totalUsefulFlopsWithAttn : Nat
  residentTotalBytes       : Nat
  allExpertTotalBytes      : Nat
  streamedExpertTotalBytes : Nat
  tiedEmbedReadPasses      : Nat
  stepWeightTrafficBytes   : Nat
  logitsStateBytesFP32     : Nat
  logitsStateBytesBF16     : Nat

zipWithIdx : Nat -> List a -> List (Nat, a)
zipWithIdx _ []        = []
zipWithIdx i (x :: xs) = (i, x) :: zipWithIdx (S i) xs

||| Exact BF16 FLOP and weight-traffic accounting for a single denoising step,
||| parameterized by the exact per-layer active expert counts (never assuming
||| all 128 experts are read) and the `PrevStepLogitsState` (Step 0 bills 0
||| self-conditioning feedback FLOPs and 0 SC MLP FLOPs).
public export
estimateStepWork :
  DiffusionGemmaConfig ->
  CanvasMaskSpec ->
  (stepIndex : Nat) ->
  PrevStepLogitsState ->
  (activeExpertsPerLayer : List Nat) ->
  StepWorkEstimate
estimateStepWork cfg maskSpec stepIdx prevState activeList =
  let paddedActive = take cfg.numLayers (activeList ++ replicate cfg.numLayers cfg.numExperts)
      layers       = map (\(i, a) => estimateLayerWork cfg maskSpec i a) (zipWithIdx 0 paddedActive)
      s            = cfg.canvasLength
      h            = cfg.hiddenSize
      v            = cfg.vocabSize
      lmHeadF      = usefulGemmFlops s v h
      scFeedbackF  = if hasSelfCondFeedback prevState then usefulGemmFlops s h v else 0
      scMlpF       = if hasSelfCondFeedback prevState then 3 * usefulGemmFlops s cfg.sharedIntermediate h else 0
      denseProjF   = foldl (\acc, l => acc + l.attnProjFlops + l.sharedMlpFlops + l.routerFlops) 0 layers
      expertF      = foldl (\acc, l => acc + l.routedExpertFlops) 0 layers
      attnCoreF    = foldl (\acc, l => acc + l.attnCoreFlops) 0 layers
      totGemmF     = denseProjF + expertF + lmHeadF + scFeedbackF + scMlpF
      embedB       = bf16TiedEmbedBytes cfg
      scB          = bf16SelfCondBytes cfg
      normB        = bf16FinalNormBytes cfg
      layersResB   = foldl (\acc, l => acc + l.residentWeightBytes) 0 layers
      -- Resident total counts tied `embed_tokens` ONCE.
      resTotB      = embedB + scB + normB + layersResB
      allExpB      = foldl (\acc, l => acc + l.allExpertBytes) 0 layers
      strExpB      = foldl (\acc, l => acc + l.streamedExpertBytes) 0 layers
      embedPasses : Nat = if hasSelfCondFeedback prevState then 2 else 1
      scReadB : Nat     = if hasSelfCondFeedback prevState then scB else 0
      trafficB : Nat    = layersResB + normB + scReadB + embedPasses * embedB + strExpB
      fp32LogB     = s * v * dtypeBytes F32
      bf16LogB     = s * v * dtypeBytes BF16
  in MkStepWorkEstimate
       stepIdx
       prevState
       maskSpec.kvCacheExtent.promptActiveLen
       paddedActive
       layers
       lmHeadF
       scFeedbackF
       scMlpF
       denseProjF
       expertF
       attnCoreF
       totGemmF
       (totGemmF + attnCoreF)
       resTotB
       allExpB
       strExpB
       embedPasses
       trafficB
       fp32LogB
       bf16LogB

--------------------------------------------------------------------------------
-- 7. Separate 4-Bit Quantized Workload Descriptor (Never Conflated with BF16)
--------------------------------------------------------------------------------

public export
data QuantCodebook
  = Q4FP4E2M1
  | Q4NF4
  | Q4Int4Affine
  | Q4Int4Symmetric

public export
Show QuantCodebook where
  show Q4FP4E2M1       = "FP4-E2M1"
  show Q4NF4           = "NF4"
  show Q4Int4Affine    = "Int4-Affine"
  show Q4Int4Symmetric = "Int4-Symmetric"

public export
data QuantScaleDType
  = QScaleF8E4M3
  | QScaleBF16
  | QScaleF16
  | QScaleF32

public export
Show QuantScaleDType where
  show QScaleF8E4M3 = "F8E4M3"
  show QScaleBF16   = "BF16"
  show QScaleF16    = "F16"
  show QScaleF32    = "F32"

public export
quantScaleBytes : QuantScaleDType -> Nat
quantScaleBytes QScaleF8E4M3 = 1
quantScaleBytes QScaleBF16   = 2
quantScaleBytes QScaleF16    = 2
quantScaleBytes QScaleF32    = 4

public export
data QuantGlobalScale
  = NoGlobalScale
  | PerTensorF32Scale
  | PerMatrixF32Scale

public export
Show QuantGlobalScale where
  show NoGlobalScale     = "none"
  show PerTensorF32Scale = "per-tensor-F32"
  show PerMatrixF32Scale = "per-matrix-F32"

public export
data QuantTargetScope
  = QuantExpertsOnly
  | QuantExpertsAndDense

public export
Show QuantTargetScope where
  show QuantExpertsOnly     = "experts-only (dense & tied embed stay BF16)"
  show QuantExpertsAndDense = "experts-and-dense (norms & tied embed stay BF16)"

||| Separate 4-bit quantized workload contract with explicit codebook, group
||| size, group scale dtype, optional affine zero-point dtype, and global scale
||| metadata. Kept strictly disjoint from BF16 `StepWorkEstimate`.
public export
record Quantized4BitWorkload where
  constructor MkQuantized4BitWorkload
  workloadLabel   : String
  codebook        : QuantCodebook
  groupSize       : Nat
  0 nonZeroGroup  : NonZero groupSize
  scaleDType      : QuantScaleDType
  zeroPointDType  : Maybe QuantScaleDType
  globalScale     : QuantGlobalScale
  scope           : QuantTargetScope

public export
nvfp4ExpertsWorkload26B : Quantized4BitWorkload
nvfp4ExpertsWorkload26B =
  MkQuantized4BitWorkload
    "diffusiongemma-26B-nvfp4-experts-g16"
    Q4FP4E2M1
    16
    ItIsSucc
    QScaleF8E4M3
    Nothing
    PerMatrixF32Scale
    QuantExpertsOnly

public export
affineInt4ExpertsWorkload26B : Quantized4BitWorkload
affineInt4ExpertsWorkload26B =
  MkQuantized4BitWorkload
    "diffusiongemma-26B-int4-affine-experts-g64"
    Q4Int4Affine
    64
    ItIsSucc
    QScaleBF16
    (Just QScaleBF16)
    NoGlobalScale
    QuantExpertsOnly

||| Exact quantized byte footprint of one routed expert (`gate_up` + `down`):
||| 4-bit packed nibbles + per-group scales + optional per-group zero points +
||| optional per-matrix F32 global scales (2 matrices per expert).
public export
quantizedBytesPerExpert : Quantized4BitWorkload -> DiffusionGemmaConfig -> Nat
quantizedBytesPerExpert q cfg =
  let elemsGU    = 2 * cfg.expertIntermediate * cfg.hiddenSize
      elemsDn    = cfg.hiddenSize * cfg.expertIntermediate
      totElems   = elemsGU + elemsDn
      packedB    = natCeilDiv totElems 2
      numGroups  = natCeilDiv totElems q.groupSize
      scaleB     = numGroups * quantScaleBytes q.scaleDType
      zpB        = case q.zeroPointDType of
                     Nothing => 0
                     Just dt => numGroups * quantScaleBytes dt
      globB : Nat = case q.globalScale of
                      NoGlobalScale     => 0
                      PerTensorF32Scale => 4
                      PerMatrixF32Scale => 8 -- gate_up + down
  in packedB + scaleB + zpB + globB

public export
record Quantized4BitEstimate where
  constructor MkQuantized4BitEstimate
  workload                : Quantized4BitWorkload
  bytesPerExpert          : Nat
  allExpertsTotalBytes    : Nat
  streamedExpertBytesStep : Nat
  residentBF16Bytes       : Nat
  totalFootprintBytes     : Nat

public export
estimateQuantized4BitWorkload :
  Quantized4BitWorkload ->
  DiffusionGemmaConfig ->
  (activeExpertsPerLayer : List Nat) ->
  Quantized4BitEstimate
estimateQuantized4BitWorkload q cfg activeList =
  let paddedActive = take cfg.numLayers (activeList ++ replicate cfg.numLayers cfg.numExperts)
      oneExpB      = quantizedBytesPerExpert q cfg
      allExpB      = cfg.numLayers * cfg.numExperts * oneExpB
      activeSum    = foldl (\acc, a => acc + min a cfg.numExperts) 0 paddedActive
      strB         = activeSum * oneExpB
      layersResB   = foldl (\acc, k => acc + bf16LayerResidentBytes cfg k) 0 cfg.layerSchedule
      resBF16B     = bf16TiedEmbedBytes cfg + bf16SelfCondBytes cfg + bf16FinalNormBytes cfg + layersResB
  in MkQuantized4BitEstimate q oneExpB allExpB strB resBF16B (resBF16B + allExpB)
