-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Rust

import Data.List
import Data.List1
import Data.String
import UOp.Bits
import public UOp.ExtSym
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%default total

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

scalar : Bits8 -> Maybe RustScalar
scalar 1 = Just (RustInt W8 Unsigned)
scalar 2 = Just (RustInt W64 Signed)
scalar 3 = Just (RustInt W64 Unsigned)
scalar 5 = Just (RustInt W32 Signed)
scalar 6 = Just (RustInt W32 Unsigned)
scalar 7 = Just (RustInt W8 Signed)
scalar 8 = Just (RustInt W16 Signed)
scalar 9 = Just (RustInt W16 Unsigned)
scalar 10 = Just RustDouble
scalar 12 = Just (RustExt8 Unsigned)
scalar 13 = Just (RustExt8 Signed)
scalar 14 = Just (RustExt16 Unsigned)
scalar 15 = Just (RustExt16 Signed)
scalar 16 = Just (RustExt32 Unsigned)
scalar 17 = Just (RustExt32 Signed)
scalar _ = Nothing

input : Bits8 -> Maybe RustInput
input 4 = Just RustSlice
input tag = RustValue <$> scalar tag

-- The key is always a plain u64. The receipt is a single logical
-- output and never a general input, even when its Idris type is Buffer.
readSignature : Bits8 -> Bits8 -> List Bits8 -> Maybe RustSignature
readSignature 0 3 [] = Just RustDigest
readSignature 1 result args =
  RustDirect <$> traverse input args <*> (if result == 0 then Just Nothing else map Just (scalar result))
readSignature 2 3 args = RustStart <$> traverse input args
readSignature 3 3 [3,11] = Just (RustCollect RustPoll)
readSignature 4 3 [3,11] = Just (RustCollect RustWait)
readSignature 5 3 [3,11] = Just (RustCollect RustRequest)
readSignature 6 3 [3,11] = Just (RustCollect RustCancel)
readSignature 7 3 [3] = Just RustClose
readSignature _ _ _ = Nothing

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
  (entry :: ret :: c) <- pure a | _ => Left ("truncated Rust signature for " ++ name)
  (args, d) <- decodeList decodeByte c
  Just sig <- pure (readSignature entry ret args) | Nothing => Left ("invalid Rust signature for " ++ name)
  (fixed, rest) <- readFrame name d
  unless (not (null name) && all ident (unpack name) &&
          ((entry == 0) == (name == "contractDigestPrefix"))) $
    Left ("invalid Rust leaf " ++ name)
  Right (MkRustLeaf root name digest sig fixed, rest)

-- Rustc reports the unversioned Darwin triple in its target specification.
matches : HwTarget -> String -> Bool
matches hw t = hw.backend == BackendLLVM && hw.triple /= targetWasm64.triple &&
  (t == hw.triple || (hw.triple == targetAppleHost.triple && t == "arm64-apple-macosx"))

export
decodeRustPackage : HwTarget -> String -> List Bits8 -> Either String RustPackage
decodeRustPackage hw dir (0x52 :: 0x32 :: 0x49 :: 5 :: bytes) = do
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
  (first :: _ :: _) <- pure ops | _ => Left "missing Rust digest or operation"
  RustDigest <- pure first.signature | _ => Left "expected Rust digest before operations"
  (reactor, f) <- decodeBool e
  (helpers, []) <- decodeList readHelper f | _ => Left "trailing Rust descriptor data"
  Right (MkRustPackage (dir ++ "/native/src") root digest (dir ++ "/native/" ++ lib) ops reactor helpers)
decodeRustPackage _ _ _ = Left "expected Rust2Idris binary descriptor v5"

export
rustLeaves : List RustPackage -> Either String RustRegistry
rustLeaves = indexImports . concatMap (.leaves)
