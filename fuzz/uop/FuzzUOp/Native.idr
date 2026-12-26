-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The graph the middle end hands to the emitter predicts what the compiler's
||| own programs print, optimized, in four units and unoptimized.
module FuzzUOp.Native

import Data.List
import System
import System.File
import Test.Search
import Test.Search.Native
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Pass.Layout
import UOp.Pass.Pipeline
import UOp.Request
import UOp.TargetProofs
import UOp.Wire
import FuzzUOp.Gen
import FuzzUOp.Model
import FuzzUOp.Oracle

%default covering

-- The compiler reads its host from this file, and refuses a request for another.
hostTarget : IO HwTarget
hostTarget = do
  Just dir <- getEnv "IDRIS_LLVM_RUNTIME_DIR" | Nothing => die "missing IDRIS_LLVM_RUNTIME_DIR"
  Right text <- readFile (dir ++ "/rust-target") | Left err => die (dir ++ "/rust-target: " ++ show err)
  maybe (die ("unknown host " ++ text)) (pure . targetHardware) (parseRuntimeHostTarget text)

-- The request and what its final graph prints.
request : HwTarget -> UIRModule -> Either String (List Bits8, String)
request hw raw = do
  m <- context "number" (numbered raw)
  src <- admitted m
  expected <- observe "input" Nothing m
  (layouts, _, frames, _) <- physical hw src
  final <- observe "frames" (Just layouts) frames
  unless (final == expected) (Left (show final ++ " expected " ++ show expected))
  let bytes = encodeRequestHeader hw src.origin m ++ encodeListElems (encodeFnBody (moduleBodies m)) m.fns
  replayed <- context "request" (decodeRequest hw bytes)
  unless (replayed == (src.origin, m)) (Left "request changed the graph")
  Right (bytes, final.stdout)

compare : Challenge -> NativeCase -> Either String ()
compare challenge nc = unsafePerformIO $ do
  hw <- hostTarget
  case request hw nc.nMod of
    Left err => case challenge of
      Original => pure (Left err)
      _ => die ("invalid mutation control: " ++ err)
    Right (bytes, model) => compareNative challenge model (FromRequest bytes)

pairs : List (NativeFeat, NativeFeat)
pairs = [(NFDivConstScalar, NFAdtReuseDrop), (NFTrmcAndLoops, NFArrayFuseRange)]

||| A case costs three links, so a failure is shrunk over few candidates.
export
nativeProperty : NamedProperty
nativeProperty = named "uop-native-4way-diff" $ explore $ MkExploreSpec (steered genNativeCase)
  (map Single (allFiniteList NativeFeat) ++ [Pair a b | (a,b) <- pairs])
  (\nc => do
    compare Original nc
    Right (map Single nc.nFeats ++ [Pair a b | (a,b) <- pairs, elem a nc.nFeats, elem b nc.nFeats]))
  show []
  [MkKill "native-cgu4-stdout-corrupt" "Corrupt what the program of four units prints" (compare CorruptFourth)]
  (MkBudget 4 12 (Just 10) (Bounded 60))
