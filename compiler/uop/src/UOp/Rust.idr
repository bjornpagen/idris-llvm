-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Rust

import Data.List
import Data.List1
import Data.String
import UOp.Bits
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%default total

public export
record RustLeaf where
  constructor MkRustLeaf
  primitive : String
  symbol    : String
  callKey   : String
  result    : Ty
  operands  : List Ty
  frameBytes : Nat

public export
record RustPackage where
  constructor MkRustPackage
  sourceRoot : String
  rootModule : String
  digest     : String
  archive    : String
  leaves     : List RustLeaf
  usesReactor : Bool
  helpers    : List (String, Nat)

scalar : Bits8 -> Maybe Ty
scalar 1 = Just (TInt W8 Unsigned)
scalar 2 = Just (TInt W64 Signed)
scalar 3 = Just (TInt W64 Unsigned)
scalar 5 = Just (TInt W32 Signed)
scalar 6 = Just (TInt W32 Unsigned)
scalar 7 = Just (TInt W8 Signed)
scalar 8 = Just (TInt W16 Signed)
scalar 9 = Just (TInt W16 Unsigned)
scalar 10 = Just TF64
scalar _ = Nothing

-- The extent follows its buffer. Neither a raw pointer nor a retained
-- loan can be returned by a leaf.
validArgs : List Ty -> Bool
validArgs [] = True
validArgs (TBuffer :: TInt W64 Signed :: xs) = validArgs xs
validArgs (TBuffer :: _) = False
validArgs (_ :: xs) = validArgs xs

ident : Char -> Bool
ident c = (ord c < 128 && isAlphaNum c) || c == '_'

readFrame : String -> List Bits8 -> Either String (Nat, List Bits8)
readFrame name bs = do
  (fixed, flags :: rest) <- decodeNat bs | _ => Left "missing Rust frame observation"
  unless (elem flags [0, 2, 4, 6]) $ Left ("opaque or unknown Rust frame for " ++ name)
  Right (fixed, rest)

readHelper : List Bits8 -> Either String ((String, Nat), List Bits8)
readHelper bs = do
  (name, a) <- decodeString bs
  (fixed, rest) <- readFrame name a
  Right ((name, fixed), rest)

readLeaf : String -> String -> List Bits8 -> Either String (RustLeaf, List Bits8)
readLeaf root digest bytes = do
  (name, a) <- decodeString bytes
  (sym, b) <- decodeString a
  (ret, c) <- decodeTag "Rust result" (\t => if t == 0 then Just TUnit else scalar t) b
  (args, d) <- decodeList (decodeTag "Rust operand" (\t => if t == 4 then Just TBuffer else scalar t)) c
  (fixed, rest) <- readFrame name d
  unless (isPrefixOf (root ++ ".Internal.Native.prim__") name &&
          isPrefixOf "r2i_" sym && all ident (unpack sym) && validArgs args) $
    Left ("invalid Rust leaf " ++ name)
  Right (MkRustLeaf name sym (sym ++ "/" ++ digest) ret args fixed, rest)

-- Rustc reports the unversioned Darwin triple in its target specification.
matches : HwTarget -> String -> Bool
matches hw t = hw.backend == BackendLLVM && hw.triple /= targetWasm64.triple &&
  (t == hw.triple || (hw.triple == targetAppleHost.triple && t == "arm64-apple-macosx"))

export
decodeRustPackage : HwTarget -> String -> List Bits8 -> Either String RustPackage
decodeRustPackage hw dir (0x52 :: 0x32 :: 0x49 :: 1 :: bytes) = do
  (target, a) <- decodeString bytes
  unless (matches hw target) $ Left ("Rust target " ++ target ++ " does not match " ++ hw.triple)
  (digest, b) <- decodeString a
  unless (length digest == 64 && all isHexDigit (unpack digest)) $ Left "invalid Rust contract digest"
  (lib, c) <- decodeString b
  unless (isPrefixOf "lib" lib && isSuffixOf ".a" lib && all (\x => ident x || x == '.' || x == '-') (unpack lib)) $
    Left "invalid Rust archive basename"
  (root, d) <- decodeString c
  unless (all (\part => part /= "" && all ident (unpack part)) (split (== '.') root)) $
    Left "invalid Rust module name"
  (ops, e) <- decodeList (readLeaf root digest) d
  when (isNil ops) $ Left "empty Rust package"
  (reactor, f) <- decodeBool e
  (helpers, []) <- decodeList readHelper f | _ => Left "trailing Rust descriptor data"
  Right (MkRustPackage (dir ++ "/native/src") root digest (dir ++ "/native/" ++ lib) ops reactor helpers)
decodeRustPackage _ _ _ = Left "expected Rust2Idris binary descriptor v1"

export
rustLeaves : List RustPackage -> Either String (List RustLeaf)
rustLeaves packages =
  let ops = concatMap (.leaves) packages
      unique : List String -> Bool
      unique xs = length (nub xs) == length xs
  in if unique (map (.primitive) ops) && unique (map (.symbol) ops)
       then Right ops else Left "ambiguous Rust primitive or symbol"
