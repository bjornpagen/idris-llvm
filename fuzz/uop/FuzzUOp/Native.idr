-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The physical graph agrees with its numbered input across the wire codec,
||| and unframed module bytes are always refused as standalone requests.
module FuzzUOp.Native

import Data.List
import Test.Search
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

%default total

flipHead : List Bits8 -> List Bits8
flipHead [] = [1]
flipHead (b :: bs) = (b + 1) :: bs

checkWire : (List Bits8 -> List Bits8) -> NativeCase -> Either String ()
checkWire mutate nc = do
  m <- context "number" (numbered nc.nMod)
  src <- admitted m
  expected <- observe "input" Nothing m
  (layouts, _, frames, _) <- physical targetAppleM6 src
  final <- observe "frames" (Just layouts) frames
  unless (final == expected) (Left (show final ++ " expected " ++ show expected))
  let bytes = encodeModule m
  unless (decodeRequestEnvelope bytes == Left (ErrRequestWire (ErrBadMagic ContainerRequest)))
    (Left "raw module bytes were accepted as a request envelope")
  replayed <- context "wire" (decodeModule (mutate bytes))
  unless (replayed == m) (Left "wire changed the numbered graph")

pairs : List (NativeFeat, NativeFeat)
pairs = [(NFDivConstScalar, NFAdtReuseDrop), (NFTrmcAndLoops, NFArrayFuseRange)]

||| Check physical middle-end agreement, wire round-trip, and request-envelope
||| refusal for raw module bytes without accepting standalone saved requests.
export
nativeProperty : NamedProperty
nativeProperty = named "uop-native-wire-refusal" $ explore $ MkExploreSpec (steered genNativeCase)
  (map Single (allFiniteList NativeFeat) ++ [Pair a b | (a,b) <- pairs])
  (\nc => do
    checkWire id nc
    Right (map Single nc.nFeats ++ [Pair a b | (a,b) <- pairs, elem a nc.nFeats, elem b nc.nFeats]))
  show []
  [MkKill "native-wire-corrupt" "Flip the first byte of the encoded module" (checkWire flipHead)]
  (MkBudget 4 12 (Just 10) (Bounded 60))
