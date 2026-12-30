-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Fail-closed R2I v6 binary descriptor decoder (native + wasm64-unknown-unknown).
module UOp.Rust

import Data.List
import Data.String
import UOp.Bits
import UOp.Effects
import public UOp.ExtSym
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%default total

public export
record RustPackage where
  constructor MkRustPackage
  pkgKind                                : RustPkgKind
  sourceRoot, rootModule, digest, archive : String
  leaves                                 : List RustLeaf
  usesReactor                            : Bool
  helpers                                : List (String, Nat)

||| Closed error algebra for decoding `Rust2Idris` binary package descriptors (v6).
public export
data RustDecodeError
  = ErrRustWire WireError | ErrRustLeaf ExtSymError | ErrRustBadMagic
  | ErrRustInvalidPkgKind Bits8
  | ErrRustTargetMismatch String ConcreteTarget | ErrRustInvalidArchive String
  | ErrRustTruncatedSig String | ErrRustInvalidSig String
  | ErrRustInvalidMode String Bits8 | ErrRustInvalidEffects String Bits8
  | ErrRustInvalidMemEffect String Bits8 | ErrRustInvalidAllocFlag String Bits8
  | ErrRustMissingFrame String | ErrRustInvalidFrameFlags String Bits8
  | ErrRustFrameOverflow String Nat
  | ErrRustMissingOperations | ErrRustMissingDigestFirst | ErrRustTrailingData

public export
Eq RustDecodeError where
  ErrRustWire a                  == ErrRustWire b                  = a == b
  ErrRustLeaf a                  == ErrRustLeaf b                  = a == b
  ErrRustBadMagic                == ErrRustBadMagic                = True
  ErrRustInvalidPkgKind a        == ErrRustInvalidPkgKind b        = a == b
  ErrRustTargetMismatch s1 t1    == ErrRustTargetMismatch s2 t2    = s1 == s2 && t1 == t2
  ErrRustInvalidArchive a        == ErrRustInvalidArchive b        = a == b
  ErrRustTruncatedSig a          == ErrRustTruncatedSig b          = a == b
  ErrRustInvalidSig a            == ErrRustInvalidSig b            = a == b
  ErrRustInvalidMode n1 b1       == ErrRustInvalidMode n2 b2       = n1 == n2 && b1 == b2
  ErrRustInvalidEffects n1 b1    == ErrRustInvalidEffects n2 b2    = n1 == n2 && b1 == b2
  ErrRustInvalidMemEffect n1 b1  == ErrRustInvalidMemEffect n2 b2  = n1 == n2 && b1 == b2
  ErrRustInvalidAllocFlag n1 b1  == ErrRustInvalidAllocFlag n2 b2  = n1 == n2 && b1 == b2
  ErrRustMissingFrame a          == ErrRustMissingFrame b          = a == b
  ErrRustInvalidFrameFlags n1 f1 == ErrRustInvalidFrameFlags n2 f2 = n1 == n2 && f1 == f2
  ErrRustFrameOverflow n1 b1     == ErrRustFrameOverflow n2 b2     = n1 == n2 && b1 == b2
  ErrRustMissingOperations       == ErrRustMissingOperations       = True
  ErrRustMissingDigestFirst      == ErrRustMissingDigestFirst      = True
  ErrRustTrailingData            == ErrRustTrailingData            = True
  _                              == _                              = False

public export
Show RustDecodeError where
  show (ErrRustWire e)                   = show e
  show (ErrRustLeaf e)                   = show e
  show ErrRustBadMagic                   = "expected Rust2Idris binary descriptor v6"
  show (ErrRustInvalidPkgKind b)         = "invalid Rust package kind " ++ show b
  show (ErrRustTargetMismatch got tid)   = "Rust target " ++ got ++ " does not match " ++ targetTriple tid
  show (ErrRustInvalidArchive lib)       = "invalid Rust artifact basename " ++ lib
  show (ErrRustTruncatedSig name)        = "truncated Rust signature for " ++ name
  show (ErrRustInvalidSig name)          = "invalid Rust signature for " ++ name
  show (ErrRustInvalidMode name b)       = "invalid Rust ownership mode " ++ show b ++ " for " ++ name
  show (ErrRustInvalidEffects name b)    = "invalid Rust effects mask " ++ show b ++ " for " ++ name
  show (ErrRustInvalidMemEffect name b)  = "invalid Rust memory effect " ++ show b ++ " for " ++ name
  show (ErrRustInvalidAllocFlag name b)  = "invalid Rust allocates flag " ++ show b ++ " for " ++ name
  show (ErrRustMissingFrame name)        = "missing Rust frame observation for " ++ name
  show (ErrRustInvalidFrameFlags name _) = "opaque or unknown Rust frame for " ++ name
  show (ErrRustFrameOverflow name n)     = "Rust frame size exceeds 64-bit range for " ++ name ++ ": " ++ show n
  show ErrRustMissingOperations          = "missing Rust digest or operation"
  show ErrRustMissingDigestFirst         = "expected Rust digest before operations"
  show ErrRustTrailingData               = "trailing Rust descriptor data"

pkgKindFromCode : Bits8 -> Maybe RustPkgKind
pkgKindFromCode 0 = Just GeneratedCrate
pkgKindFromCode 1 = Just SealedRuntime
pkgKindFromCode 2 = Just DirectImport
pkgKindFromCode _ = Nothing

scalar : Bits8 -> Maybe RustScalar
scalar tag = lookup tag
  [ (1, RustInt W8 Unsigned),  (2, RustInt W64 Signed),    (3, RustInt W64 Unsigned)
  , (5, RustInt W32 Signed),   (6, RustInt W32 Unsigned),  (7, RustInt W8 Signed)
  , (8, RustInt W16 Signed),   (9, RustInt W16 Unsigned),  (10, RustDouble)
  , (12, RustExt8 Unsigned),   (13, RustExt8 Signed),      (14, RustExt16 Unsigned)
  , (15, RustExt16 Signed),    (16, RustExt32 Unsigned),   (17, RustExt32 Signed)
  , (18, RustBool),            (19, RustChar),             (20, RustStr)
  , (21, RustBuffer),          (22, RustBig),              (23, RustPtrHandle) ]

inputWithMode : Bits8 -> OwnershipMode -> Maybe (RustInput, OwnershipMode)
inputWithMode 4  m = Just (RustSlice, m)
inputWithMode 11 Borrow = Just (RustReceipt, Borrow)
inputWithMode 11 _      = Nothing
inputWithMode tag m = case scalar tag of
  Nothing => Nothing
  Just sc =>
    let modeOk = case sc of
          RustStr       => True
          RustBuffer    => True
          RustBig       => True
          RustPtrHandle => True
          _             => m == Borrow
    in if modeOk then Just (RustValue sc, m) else Nothing

readSignature : Bits8 -> Bits8 -> List (Bits8, OwnershipMode) -> Maybe RustSignature
readSignature 0 3 [] = Just RustDigest
readSignature 1 r args =
  [| RustDirect (traverse (uncurry inputWithMode) args) (if r == 0 then Just Nothing else map Just (scalar r)) |]
readSignature 8 r args =
  [| RustDirectPure (traverse (uncurry inputWithMode) args) (if r == 0 then Just Nothing else map Just (scalar r)) |]
readSignature 2 3 args = RustStart <$> traverse (uncurry inputWithMode) args
readSignature 3 3 [(3, Borrow), (11, Borrow)] = Just (RustCollect RustPoll)
readSignature 4 3 [(3, Borrow), (11, Borrow)] = Just (RustCollect RustWait)
readSignature 5 3 [(3, Borrow), (11, Borrow)] = Just (RustCollect RustRequest)
readSignature 6 3 [(3, Borrow), (11, Borrow)] = Just (RustCollect RustCancel)
readSignature 7 3 [(3, Borrow)] = Just RustClose
readSignature _ _ _ = Nothing

mapWire : Either WireError a -> Either RustDecodeError a
mapWire = either (Left . ErrRustWire) Right

decodeRustList : (List Bits8 -> Either RustDecodeError (a, List Bits8)) -> List Bits8 -> Either RustDecodeError (List a, List Bits8)
decodeRustList f bs = mapWire (decodeNat bs) >>= \(n, rest) => decodeListElems f n rest

readOperands : String -> Nat -> List Bits8 -> Either RustDecodeError (List (Bits8, OwnershipMode), List Bits8)
readOperands _ Z bs = Right ([], bs)
readOperands name (S k) (tag :: mByte :: rest) = do
  Just mode <- pure (ownershipFromCode mByte) | Nothing => Left (ErrRustInvalidMode name mByte)
  (more, tail) <- readOperands name k rest
  Right ((tag, mode) :: more, tail)
readOperands name (S _) _ = Left (ErrRustTruncatedSig name)

readFrame : String -> List Bits8 -> Either RustDecodeError (Nat, List Bits8)
readFrame name bs = do
  (fixed, flags :: rest) <- mapWire (decodeNat bs) | _ => Left (ErrRustMissingFrame name)
  unless (elem flags [0, 2, 4, 6]) $ Left (ErrRustInvalidFrameFlags name flags)
  unless (cast {to = Integer} fixed < 18446744073709551616) $ Left (ErrRustFrameOverflow name fixed)
  Right (fixed, rest)

readHelper : List Bits8 -> Either RustDecodeError ((String, Nat), List Bits8)
readHelper bs = do
  (name, a) <- mapWire (decodeString bs)
  (fixed, rest) <- readFrame name a
  Right ((name, fixed), rest)

readLeaf : RustPkgKind -> String -> String -> List Bits8 -> Either RustDecodeError (RustLeaf, List Bits8)
readLeaf kind root digest bytes = do
  (name, a) <- mapWire (decodeString bytes)
  (explicitSym, b) <- case kind of
    GeneratedCrate => Right (DerivedSymbol, a)
    _              => map (\(s, rest) => (ExplicitSymbol s, rest)) (mapWire (decodeString a))
  (entry :: ret :: c) <- pure b | _ => Left (ErrRustTruncatedSig name)
  (opCount, d) <- mapWire (decodeNat c)
  (ops, effByte :: memByte :: allocByte :: e) <- readOperands name opCount d
    | _ => Left (ErrRustTruncatedSig name)
  Just sig <- pure (readSignature entry ret ops) | Nothing => Left (ErrRustInvalidSig name)
  Just eff <- pure (effectsFromCode effByte) | Nothing => Left (ErrRustInvalidEffects name effByte)
  Just mem <- pure (memEffectFromCode memByte) | Nothing => Left (ErrRustInvalidMemEffect name memByte)
  alloc <- case allocByte of
    0 => Right False
    1 => Right True
    _ => Left (ErrRustInvalidAllocFlag name allocByte)
  (fixed, rest) <- readFrame name e
  Right leaf <- pure (mkRustLeaf kind root name digest explicitSym sig eff mem alloc (cast fixed))
    | Left err => Left (ErrRustLeaf err)
  Right (leaf, rest)

validArtifactName : String -> Bool
validArtifactName lib =
  let cs = unpack lib
      baseOk = not (null cs) && all (\ch => isRustIdentChar ch || ch == '.' || ch == '-') cs
               && not (isInfixOf ".." lib)
      extOk = (isPrefixOf "lib" lib && isSuffixOf ".a" lib)
              || isSuffixOf ".thin.o" lib
              || isSuffixOf ".bc" lib
              || isSuffixOf ".o" lib
  in baseOk && extOk

matches : HwTarget -> String -> Bool
matches hw t =
  let tid = hwTargetId hw
  in case hwBackend hw of
       BackendWasm64 => t == "wasm64-unknown-unknown"
       BackendCpu    => t == targetTriple tid || (isMacTarget tid && t == "arm64-apple-macosx")
       _             => False

public export
data RustTargetCheck = MatchExactTarget | MatchCpuProfile

targetMatches : RustTargetCheck -> RustPkgKind -> HwTarget -> String -> Bool
targetMatches MatchCpuProfile SealedRuntime hw t =
  hwBackend hw == BackendCpu && t /= "" && t /= "wasm64-unknown-unknown"
targetMatches _ _ hw t = matches hw t

export
decodeRustPackageFor : RustTargetCheck -> HwTarget -> String -> List Bits8 -> Either RustDecodeError RustPackage
decodeRustPackageFor check hw dir (0x52 :: 0x32 :: 0x49 :: 6 :: pkByte :: bytes) = do
  Just kind <- pure (pkgKindFromCode pkByte) | Nothing => Left (ErrRustInvalidPkgKind pkByte)
  (target, a) <- mapWire (decodeString bytes)
  unless (targetMatches check kind hw target) $ Left (ErrRustTargetMismatch target (hwTargetId hw))
  (digest, b) <- mapWire (decodeString a)
  (lib, c) <- mapWire (decodeString b)
  unless (validArtifactName lib) $ Left (ErrRustInvalidArchive lib)
  (root, d) <- mapWire (decodeString c)
  (ops, e) <- decodeRustList (readLeaf kind root digest) d
  case kind of
    GeneratedCrate => do
      (first :: _ :: _) <- pure ops | _ => Left ErrRustMissingOperations
      RustDigest <- pure first.signature | _ => Left ErrRustMissingDigestFirst
      pure ()
    _ => case ops of
      [] => Left ErrRustMissingOperations
      _  => pure ()
  (reactor, f) <- mapWire (decodeBool e)
  (helpers, []) <- decodeRustList readHelper f | _ => Left ErrRustTrailingData
  let (srcDir, artPath) = case kind of
        GeneratedCrate => (dir ++ "/native/src", dir ++ "/native/" ++ lib)
        _              => (dir, dir ++ "/" ++ lib)
  Right (MkRustPackage kind srcDir root digest artPath ops reactor helpers)
decodeRustPackageFor _ _ _ _ = Left ErrRustBadMagic

export
decodeRustPackage : HwTarget -> String -> List Bits8 -> Either RustDecodeError RustPackage
decodeRustPackage = decodeRustPackageFor MatchExactTarget

checkUniqueHelpers : List String -> List RustPackage -> Either ExtSymError ()
checkUniqueHelpers _ [] = Right ()
checkUniqueHelpers seen (pkg :: rest) = go seen pkg.helpers >>= \seen' => checkUniqueHelpers seen' rest
  where
    go : List String -> List (String, Nat) -> Either ExtSymError (List String)
    go acc [] = Right acc
    go acc ((nm, _) :: hs) = if elem nm acc then Left (ErrRustName AmbiguousRustSymbol nm) else go (nm :: acc) hs

export
rustLeaves : List RustPackage -> Either ExtSymError RustRegistry
rustLeaves pkgs = let leaves = concatMap (.leaves) pkgs in checkUniqueHelpers (map (.symbol) leaves) pkgs >> indexImports leaves
