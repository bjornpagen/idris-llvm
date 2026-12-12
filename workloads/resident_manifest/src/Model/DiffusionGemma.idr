-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Derive the BF16 decoder's expected tensor shapes from the checkpoint config.
module Model.DiffusionGemma

import Data.List
import Data.SortedMap
import Data.String
import Weights.Safetensors

%default total

-- Sliding layers store a V projection. Full layers use their K projection for V.
data Attention = Sliding | Full

record Dimensions where
  constructor MkDims
  hidden, vocab, shared, expert, experts : Nat
  heads, localKV, globalKV, localDim, globalDim : Nat

record Decoder where
  constructor MkDecoder
  dims : Dimensions
  layers : List Attention

parseConfig : List (String, JsonVal) -> Either SafetensorsError Decoder
parseConfig root = do
  JStr "diffusion_gemma" <- field "model_type" root
    | _ => Left (StSchemaError "model_type" "expected diffusion_gemma")
  fs <- field "text_config" root >>= expectObj "text_config"
  JStr "bfloat16" <- field "dtype" fs
    | _ => Left (StSchemaError "text_config.dtype" "expected bfloat16")
  JBool True <- field "tie_word_embeddings" fs
    | _ => Left (StSchemaError "tie_word_embeddings" "expected tied embeddings")
  let dim = dimension fs
  ds <- MkDims <$> dim "hidden_size" <*> dim "vocab_size" <*> dim "intermediate_size"
               <*> dim "moe_intermediate_size" <*> dim "num_experts"
               <*> dim "num_attention_heads" <*> dim "num_key_value_heads"
               <*> dim "num_global_key_value_heads" <*> dim "head_dim" <*> dim "global_head_dim"
  count <- dim "num_hidden_layers"
  JArr raw <- field "layer_types" fs
    | _ => Left (StSchemaError "layer_types" "expected an array")
  schedule <- traverse attention raw
  if count == length schedule then Right (MkDecoder ds schedule)
    else Left (StSchemaError "layer_types" "length disagrees with num_hidden_layers")
  where
    dimension : List (String, JsonVal) -> String -> Either SafetensorsError Nat
    dimension fields k = do
      S n <- field k fields >>= expectNat k
        | Z => Left (StSchemaError k "expected a positive dimension")
      Right (S n)

    attention : JsonVal -> Either SafetensorsError Attention
    attention (JStr "sliding_attention") = Right Sliding
    attention (JStr "full_attention") = Right Full
    attention _ = Left (StSchemaError "layer_types" "unsupported attention kind")

data Storage = Resident | Experts

record Weight where
  constructor W
  storage : Storage
  name : String
  shape : List Nat

mlp : String -> Dimensions -> List Weight
mlp path d =
  [ W Resident (path ++ "gate_proj.weight") [d.shared, d.hidden]
  , W Resident (path ++ "up_proj.weight") [d.shared, d.hidden]
  , W Resident (path ++ "down_proj.weight") [d.hidden, d.shared] ]

layerWeights : Dimensions -> Nat -> Attention -> List Weight
layerWeights d i kind =
  let path = "model.decoder.layers." ++ show i ++ "."
      (width, kv, values) = case kind of
        Sliding => (d.localDim, d.localKV,
                    [W Resident "self_attn.v_proj.weight" [d.localKV * d.localDim, d.hidden]])
        Full => (d.globalDim, d.globalKV, [])
      q = d.heads * width
      weights =
        [ W Resident "self_attn.q_proj.weight" [q, d.hidden]
        , W Resident "self_attn.k_proj.weight" [kv * width, d.hidden]
        , W Resident "self_attn.o_proj.weight" [d.hidden, q]
        , W Resident "self_attn.q_norm.weight" [width]
        , W Resident "self_attn.k_norm.weight" [width]
        , W Resident "router.proj.weight" [d.experts, d.hidden]
        , W Resident "router.scale" [d.hidden]
        , W Resident "router.per_expert_scale" [d.experts]
        , W Experts "experts.gate_up_proj" [d.experts, 2 * d.expert, d.hidden]
        , W Experts "experts.down_proj" [d.experts, d.hidden, d.expert]
        , W Resident "layer_scalar" [1] ]
      norms = map (\n => W Resident (n ++ ".weight") [d.hidden])
        [ "input_layernorm", "post_attention_layernorm", "pre_feedforward_layernorm"
        , "post_feedforward_layernorm_1", "pre_feedforward_layernorm_2"
        , "post_feedforward_layernorm_2", "post_feedforward_layernorm" ]
  in map (\w => {name := path ++ w.name} w) (values ++ weights ++ norms ++ mlp "mlp." d)

expected : Decoder -> List Weight
expected (MkDecoder d layers) =
  [ W Resident "model.decoder.embed_tokens.weight" [d.vocab, d.hidden]
  , W Resident "model.decoder.norm.weight" [d.hidden]
  , W Resident "model.decoder.self_conditioning.pre_norm.weight" [d.hidden] ]
  ++ mlp "model.decoder.self_conditioning." d
  ++ concat (zipWith (layerWeights d) [0 .. minus (length layers) 1] layers)

public export
record DecoderSummary where
  constructor MkSummary
  numLayers, numExperts, numTensors : Nat
  residentBytes, expertBytes : Nat

export
inspectDecoder : List (String, JsonVal) -> Manifest -> Either SafetensorsError DecoderSummary
inspectDecoder config manifest = do
  decoder <- parseConfig config
  let actual = filter (isPrefixOf "model.decoder." . (.key)) manifest.tensors
      byName = SortedMap.fromList (map (\tm => (tm.key, tm)) actual)
      schema = expected decoder
  (resident, experts) <- tally byName schema 0 0
  if length schema == length actual
    then Right (MkSummary (length decoder.layers) decoder.dims.experts (length actual) resident experts)
    else Left (StSchemaError "decoder" "unexpected tensors beyond configured layers")
  where
    tally : SortedMap String TensorMeta -> List Weight -> Nat -> Nat ->
            Either SafetensorsError (Nat, Nat)
    tally _ [] r e = Right (r, e)
    tally byName (w :: ws) r e = do
      Just tm <- pure (SortedMap.lookup w.name byName)
        | Nothing => Left (StSchemaError w.name "missing tensor")
      if tm.dtype /= BF16 || tm.shape /= w.shape
        then Left (StSchemaError w.name ("expected BF16 " ++ show w.shape))
        else case w.storage of
          Resident => tally byName ws (r + byteSize tm) e
          Experts => tally byName ws r (e + byteSize tm)
