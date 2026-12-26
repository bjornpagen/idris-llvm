-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Derive the BF16 decoder's expected tensor shapes from the checkpoint config.
module Model.DiffusionGemma

import Data.List
import Data.SortedMap
import Weights.Safetensors

%default total

-- Sliding layers store a V projection. Full layers use their K projection for V.
data Attention = Sliding | Full

record Dimensions where
  constructor MkDims
  hidden, vocab, shared, expert, experts : Nat
  heads, localKV, globalKV, localDim, globalDim : Nat

parseConfig : List (String, JsonVal) -> Either SafetensorsError (Dimensions, List Attention)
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
  if count == length schedule then Right (ds, schedule)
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

data Weight = W Storage String (List Nat)

mlp : String -> Dimensions -> List Weight
mlp path d =
  [ W Resident (path ++ "gate_proj.weight") [d.shared, d.hidden]
  , W Resident (path ++ "up_proj.weight") [d.shared, d.hidden]
  , W Resident (path ++ "down_proj.weight") [d.hidden, d.shared] ]

layerWeights : Dimensions -> Attention -> List Weight
layerWeights d kind =
  let (width, kv, values) = case kind of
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
  in values ++ weights ++ norms ++ mlp "mlp." d

globals : Dimensions -> List Weight
globals d =
  [ W Resident "embed_tokens.weight" [d.vocab, d.hidden]
  , W Resident "norm.weight" [d.hidden]
  , W Resident "self_conditioning.pre_norm.weight" [d.hidden] ]
  ++ mlp "self_conditioning." d

public export
record DecoderSummary where
  constructor MkSummary
  numLayers, numExperts, numTensors : Nat
  residentBytes, expertBytes : Nat

export
inspectDecoder : List (String, JsonVal) -> Manifest -> Either SafetensorsError DecoderSummary
inspectDecoder config manifest = do
  (d, layers) <- parseConfig config
  -- Only decoder tensors count. Index relative names so tree comparisons skip the common root.
  let root = "model.decoder."
      skip = length root
      (actual, byName) = foldl (\acc@(n, m), tm =>
        if substr 0 skip tm.key == root
          then (S n, SortedMap.insert (substr skip (length tm.key) tm.key) tm m) else acc)
        (Z, SortedMap.empty) manifest.tensors
      sliding = layerWeights d Sliding
      full = layerWeights d Full
  let tally : String -> Nat -> Nat -> Nat -> Nat -> List Weight -> Either SafetensorsError DecoderSummary
      tally _ i n r e [] = Right (MkSummary i d.experts n r e)
      tally path i n r e (W storage name shape :: ws) =
        let key = path ++ name in case SortedMap.lookup key byName of
          Nothing => Left (StSchemaError (root ++ key) "missing tensor")
          Just tm => if tm.dtype /= BF16 || tm.shape /= shape
            then Left (StSchemaError tm.key ("expected BF16 " ++ show shape))
            else case storage of
              Resident => tally path i (S n) (r + byteSize tm) e ws
              Experts => tally path i (S n) r (e + byteSize tm) ws
  start <- tally "" 0 0 0 0 (globals d)
  result <- foldlM (\(MkSummary i _ n r e), kind =>
    tally ("layers." ++ show i ++ ".") (S i) n r e (case kind of Sliding => sliding; Full => full)) start layers
  if result.numTensors == actual then Right result
    else Left (StSchemaError "decoder" "unexpected tensors beyond configured layers")
