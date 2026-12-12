-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Model.ManifestCheck

import Model.DiffusionGemma
import System
import Weights.Safetensors

%default total

main : IO ()
main = do
  [_, dir] <- getArgs
    | _ => die "usage: resident-manifest CHECKPOINT_DIRECTORY"
  Right config <- readObject dir "config.json"
    | Left err => die (show err)
  Right manifest <- loadManifest dir
    | Left err => die (show err)
  Right info <- pure (inspectDecoder config manifest)
    | Left err => die (show err)
  putStrLn ("Checkpoint headers  shards=" ++ show manifest.shardCount
          ++ " tensors=" ++ show (length manifest.tensors) ++ " bytes=" ++ show manifest.totalBytes)
  putStrLn ("DiffusionGemma BF16 decoder  layers=" ++ show info.numLayers
          ++ " experts/layer=" ++ show info.numExperts ++ " tensors=" ++ show info.numTensors)
  putStrLn ("Decoder weights  resident_bytes=" ++ show info.residentBytes
          ++ " expert_bytes=" ++ show info.expertBytes)
