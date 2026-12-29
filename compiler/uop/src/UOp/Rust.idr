-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Rust

import Data.List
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
  sourceRoot  : String
  rootModule  : String
  digest      : String
  archive     : String
  leaves      : List RustLeaf
  usesReactor : Bool
  helpers     : List (String, Nat)

||| Closed error algebra for decoding `Rust2Idris` binary package descriptors.
public export
data RustDecodeError
  = ErrRustWire WireError
  | ErrRustLeaf ExtSymError
  | ErrRustBadMagic
  | ErrRustTargetMismatch String ConcreteTarget
  | ErrRustInvalidArchive String
  | ErrRustTruncatedSig String
  | ErrRustInvalidSig String
  | ErrRustMissingFrame String
  | ErrRustInvalidFrameFlags String Bits8
  | ErrRustFrameOverflow String Nat
  | ErrRustMissingOperations
  | ErrRustMissingDigestFirst
  | ErrRustTrailingData

public export
Eq RustDecodeError where
  ErrRustWire a                  == ErrRustWire b                  = a == b
  ErrRustLeaf a                  == ErrRustLeaf b                  = a == b
  ErrRustBadMagic                == ErrRustBadMagic                = True
  ErrRustTargetMismatch s1 t1    == ErrRustTargetMismatch s2 t2    = s1 == s2 && t1 == t2
  ErrRustInvalidArchive a        == ErrRustInvalidArchive b        = a == b
  ErrRustTruncatedSig a          == ErrRustTruncatedSig b          = a == b
  ErrRustInvalidSig a            == ErrRustInvalidSig b            = a == b
  ErrRustMissingFrame a          == ErrRustMissingFrame b          = a == b
  ErrRustInvalidFrameFlags n1 f1 == ErrRustInvalidFrameFlags n2 f2 = n1 == n2 && f1 == f2
  ErrRustFrameOverflow n1 b1     == ErrRustFrameOverflow n2 b2     = n1 == n2 && b1 == b2
  ErrRustMissingOperations       == ErrRustMissingOperations       = True
  ErrRustMissingDigestFirst      == ErrRustMissingDigestFirst      = True
  ErrRustTrailingData            == ErrRustTrailingData            = True
  _                              == _                              = False

public export
Show RustDecodeError where
  show (ErrRustWire e)                = show e
  show (ErrRustLeaf e)                = show e
  show ErrRustBadMagic                = "expected Rust2Idris binary descriptor v5"
  show (ErrRustTargetMismatch got tid) = "Rust target " ++ got ++ " does not match " ++ targetTriple tid
  show (ErrRustInvalidArchive lib)    = "invalid Rust archive basename " ++ lib
  show (ErrRustTruncatedSig name)     = "truncated Rust signature for " ++ name
  show (ErrRustInvalidSig name)       = "invalid Rust signature for " ++ name
  show (ErrRustMissingFrame name)     = "missing Rust frame observation for " ++ name
  show (ErrRustInvalidFrameFlags name _) = "opaque or unknown Rust frame for " ++ name
  show (ErrRustFrameOverflow name n)  = "Rust frame size exceeds 64-bit range for " ++ name ++ ": " ++ show n
  show ErrRustMissingOperations       = "missing Rust digest or operation"
  show ErrRustMissingDigestFirst      = "expected Rust digest before operations"
  show ErrRustTrailingData            = "trailing Rust descriptor data"

scalar : Bits8 -> Maybe RustScalar
scalar 1  = Just (RustInt W8 Unsigned)
scalar 2  = Just (RustInt W64 Signed)
scalar 3  = Just (RustInt W64 Unsigned)
scalar 5  = Just (RustInt W32 Signed)
scalar 6  = Just (RustInt W32 Unsigned)
scalar 7  = Just (RustInt W8 Signed)
scalar 8  = Just (RustInt W16 Signed)
scalar 9  = Just (RustInt W16 Unsigned)
scalar 10 = Just RustDouble
scalar 12 = Just (RustExt8 Unsigned)
scalar 13 = Just (RustExt8 Signed)
scalar 14 = Just (RustExt16 Unsigned)
scalar 15 = Just (RustExt16 Signed)
scalar 16 = Just (RustExt32 Unsigned)
scalar 17 = Just (RustExt32 Signed)
scalar _  = Nothing

input : Bits8 -> Maybe RustInput
input 4   = Just RustSlice
input tag = RustValue <$> scalar tag

-- The key is always a plain u64. The receipt is a single logical
-- output and never a general input, even when its Idris type is Buffer.
readSignature : Bits8 -> Bits8 -> List Bits8 -> Maybe RustSignature
readSignature 0 3 [] = Just RustDigest
readSignature 1 result args =
  RustDirect <$> traverse input args <*> (if result == 0 then Just Nothing else map Just (scalar result))
readSignature 2 3 args = RustStart <$> traverse input args
readSignature 3 3 [3, 11] = Just (RustCollect RustPoll)
readSignature 4 3 [3, 11] = Just (RustCollect RustWait)
readSignature 5 3 [3, 11] = Just (RustCollect RustRequest)
readSignature 6 3 [3, 11] = Just (RustCollect RustCancel)
readSignature 7 3 [3]     = Just RustClose
readSignature _ _ _       = Nothing

mapWire : Either WireError a -> Either RustDecodeError a
mapWire = either (Left . ErrRustWire) Right

decodeRustList : (List Bits8 -> Either RustDecodeError (a, List Bits8)) ->
                 List Bits8 -> Either RustDecodeError (List a, List Bits8)
decodeRustList f bs = do
  (n, rest) <- mapWire (decodeNat bs)
  decodeListElems f n rest

readFrame : String -> List Bits8 -> Either RustDecodeError (Nat, List Bits8)
readFrame name bs = do
  (fixed, flags :: rest) <- mapWire (decodeNat bs)
    | _ => Left (ErrRustMissingFrame name)
  unless (elem flags [0, 2, 4, 6]) $
    Left (ErrRustInvalidFrameFlags name flags)
  unless (cast {to = Integer} fixed < 18446744073709551616) $
    Left (ErrRustFrameOverflow name fixed)
  Right (fixed, rest)

readHelper : List Bits8 -> Either RustDecodeError ((String, Nat), List Bits8)
readHelper bs = do
  (name, a) <- mapWire (decodeString bs)
  (fixed, rest) <- readFrame name a
  Right ((name, fixed), rest)

readLeaf : String -> String -> List Bits8 -> Either RustDecodeError (RustLeaf, List Bits8)
readLeaf root digest bytes = do
  (name, a) <- mapWire (decodeString bytes)
  (entry :: ret :: c) <- pure a | _ => Left (ErrRustTruncatedSig name)
  (args, d) <- mapWire (decodeList decodeByte c)
  Just sig <- pure (readSignature entry ret args) | Nothing => Left (ErrRustInvalidSig name)
  (fixed, rest) <- readFrame name d
  Right leaf <- pure (mkRustLeaf root name digest sig (cast fixed))
    | Left err => Left (ErrRustLeaf err)
  Right (leaf, rest)

validArchiveChar : Char -> Bool
validArchiveChar c = isRustIdentChar c || c == '.' || c == '-'

-- Rustc reports the unversioned Darwin triple in its target specification.
matches : HwTarget -> String -> Bool
matches hw t =
  let tid = hwTargetId hw
  in hwBackend hw == BackendCpu &&
     (t == targetTriple tid || (isMacTarget tid && t == "arm64-apple-macosx"))

export
decodeRustPackage : HwTarget -> String -> List Bits8 -> Either RustDecodeError RustPackage
decodeRustPackage hw dir (0x52 :: 0x32 :: 0x49 :: 5 :: bytes) = do
  (target, a) <- mapWire (decodeString bytes)
  unless (matches hw target) $
    Left (ErrRustTargetMismatch target (hwTargetId hw))
  (digest, b) <- mapWire (decodeString a)
  (lib, c) <- mapWire (decodeString b)
  unless (isPrefixOf "lib" lib && isSuffixOf ".a" lib && all validArchiveChar (unpack lib)) $
    Left (ErrRustInvalidArchive lib)
  (root, d) <- mapWire (decodeString c)
  (ops, e) <- decodeRustList (readLeaf root digest) d
  (first :: _ :: _) <- pure ops | _ => Left ErrRustMissingOperations
  RustDigest <- pure first.signature | _ => Left ErrRustMissingDigestFirst
  (reactor, f) <- mapWire (decodeBool e)
  (helpers, []) <- decodeRustList readHelper f | _ => Left ErrRustTrailingData
  Right (MkRustPackage (dir ++ "/native/src") root digest (dir ++ "/native/" ++ lib) ops reactor helpers)
decodeRustPackage _ _ _ = Left ErrRustBadMagic

checkUniqueHelpers : List String -> List RustPackage -> Either ExtSymError ()
checkUniqueHelpers _ [] = Right ()
checkUniqueHelpers seen (pkg :: rest) = go seen pkg.helpers >>= \seen' => checkUniqueHelpers seen' rest
  where
    go : List String -> List (String, Nat) -> Either ExtSymError (List String)
    go acc [] = Right acc
    go acc ((nm, _) :: hs) =
      if elem nm acc
        then Left (ErrRustName AmbiguousRustSymbol nm)
        else go (nm :: acc) hs

export
rustLeaves : List RustPackage -> Either ExtSymError RustRegistry
rustLeaves pkgs = do
  let leaves = concatMap (.leaves) pkgs
  checkUniqueHelpers (map (.symbol) leaves) pkgs
  indexImports leaves
