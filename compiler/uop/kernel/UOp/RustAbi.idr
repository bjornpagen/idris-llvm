-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| R2I v6 Rust import ABI descriptors, ownership modes, memory effects, and
||| validated symbol/primitive registry (separated from the 14-symbol core
||| `UOp.ExtSym.BuiltinSym` table).
module UOp.RustAbi

import Data.Bits
import Data.List
import Data.SortedMap as SM
import Data.SortedSet as SS
import Decidable.Decidable
import Decidable.Equality
import UOp.Bits
import UOp.Effects
import UOp.Types

%default total

||| Per-argument ownership convention at call and region boundaries.
public export
data OwnershipMode = Borrow | Owned | Unique

public export
DecEq OwnershipMode where
  decEq Owned  Owned  = Yes Refl
  decEq Borrow Borrow = Yes Refl
  decEq Unique Unique = Yes Refl
  decEq Borrow Unique = No (\Refl impossible)
  decEq Borrow Owned  = No (\Refl impossible)
  decEq Owned  Borrow = No (\Refl impossible)
  decEq Owned  Unique = No (\Refl impossible)
  decEq Unique Borrow = No (\Refl impossible)
  decEq Unique Owned  = No (\Refl impossible)

public export
Eq OwnershipMode where
  a == b = isYes (decEq a b)

public export
Show OwnershipMode where
  show Borrow = "borrow"
  show Owned  = "own"
  show Unique = "uniq"

public export
ownershipCode : OwnershipMode -> Bits8
ownershipCode Borrow = 0
ownershipCode Owned  = 1
ownershipCode Unique = 2

public export
ownershipModes : List OwnershipMode
ownershipModes = [Borrow, Owned, Unique]

public export
ownershipFromCode : Bits8 -> Maybe OwnershipMode
ownershipFromCode = decodeCodeTable ownershipCode ownershipModes

||| LLVM memory effect summary for external symbols.
public export
data MemEffect = MemNone | MemRead | MemArgMemRead | MemWrite

public export
Eq MemEffect where
  MemNone       == MemNone       = True
  MemRead       == MemRead       = True
  MemArgMemRead == MemArgMemRead = True
  MemWrite      == MemWrite      = True
  _             == _             = False

public export
memEffectCode : MemEffect -> Bits8
memEffectCode MemNone       = 0
memEffectCode MemRead       = 1
memEffectCode MemArgMemRead = 2
memEffectCode MemWrite      = 3

public export
memEffectFromCode : Bits8 -> Maybe MemEffect
memEffectFromCode 0 = Just MemNone
memEffectFromCode 1 = Just MemRead
memEffectFromCode 2 = Just MemArgMemRead
memEffectFromCode 3 = Just MemWrite
memEffectFromCode _ = Nothing

public export
effectsCode : Effects -> Bits8
effectsCode e =
     (if e.io      then 1  else 0)
  .|. (if e.crash   then 2  else 0)
  .|. (if e.diverge then 4  else 0)
  .|. (if e.exit    then 8  else 0)
  .|. (if e.wait    then 16 else 0)

public export
effectsFromCode : Bits8 -> Maybe Effects
effectsFromCode b =
  if b > 0x1F then Nothing
  else Just (MkEffects
    ((b .&. 1)  /= 0)
    ((b .&. 2)  /= 0)
    ((b .&. 4)  /= 0)
    ((b .&. 8)  /= 0)
    ((b .&. 16) /= 0))

-- R2I v6 package kinds, extensions, scalars, inputs, and signatures.

public export
data RustPkgKind = GeneratedCrate | SealedRuntime | DirectImport

public export
Eq RustPkgKind where
  GeneratedCrate == GeneratedCrate = True
  SealedRuntime  == SealedRuntime  = True
  DirectImport   == DirectImport   = True
  _              == _              = False

public export
data RustExtension = RustPlain | RustZeroExt | RustSignExt | RustRawSlice | RustBufferCell

public export
Eq RustExtension where
  RustPlain      == RustPlain      = True
  RustZeroExt    == RustZeroExt    = True
  RustSignExt    == RustSignExt    = True
  RustRawSlice   == RustRawSlice   = True
  RustBufferCell == RustBufferCell = True
  _              == _              = False

public export
data RustScalar
  = RustInt Width Signedness
  | RustExt8 Signedness | RustExt16 Signedness | RustExt32 Signedness
  | RustDouble
  | RustBool | RustChar | RustStr | RustBuffer | RustBig | RustPtrHandle

public export
Eq RustScalar where
  RustInt w1 s1 == RustInt w2 s2 = w1 == w2 && s1 == s2
  RustExt8 s1   == RustExt8 s2   = s1 == s2
  RustExt16 s1  == RustExt16 s2  = s1 == s2
  RustExt32 s1  == RustExt32 s2  = s1 == s2
  RustDouble    == RustDouble    = True
  RustBool      == RustBool      = True
  RustChar      == RustChar      = True
  RustStr       == RustStr       = True
  RustBuffer    == RustBuffer    = True
  RustBig       == RustBig       = True
  RustPtrHandle == RustPtrHandle = True
  _             == _             = False

public export
data RustInput = RustValue RustScalar | RustSlice | RustReceipt

public export
Eq RustInput where
  RustValue a == RustValue b = a == b
  RustSlice   == RustSlice   = True
  RustReceipt == RustReceipt = True
  _           == _           = False

public export
data RustStep = RustPoll | RustWait | RustRequest | RustCancel

public export
Eq RustStep where
  RustPoll    == RustPoll    = True
  RustWait    == RustWait    = True
  RustRequest == RustRequest = True
  RustCancel  == RustCancel  = True
  _           == _           = False

public export
data RustSignature
  = RustDigest
  | RustDirect     (List (RustInput, OwnershipMode)) (Maybe RustScalar)
  | RustDirectPure (List (RustInput, OwnershipMode)) (Maybe RustScalar)
  | RustStart      (List (RustInput, OwnershipMode))
  | RustCollect    RustStep
  | RustClose

public export
Eq RustSignature where
  RustDigest           == RustDigest           = True
  RustDirect a1 r1     == RustDirect a2 r2     = a1 == a2 && r1 == r2
  RustDirectPure a1 r1 == RustDirectPure a2 r2 = a1 == a2 && r1 == r2
  RustStart a1         == RustStart a2         = a1 == a2
  RustCollect s1       == RustCollect s2       = s1 == s2
  RustClose            == RustClose            = True
  _                    == _                    = False

||| Whether a Rust import uses the digest-derived `r2i_<digest>_<binding>` link
||| symbol (`GeneratedCrate`) or an explicit validated link symbol.
public export
data RustSymbol = DerivedSymbol | ExplicitSymbol String

public export
Eq RustSymbol where
  DerivedSymbol    == DerivedSymbol    = True
  ExplicitSymbol a == ExplicitSymbol b = a == b
  _                == _                = False

||| Sealed Rust import descriptor carrying exact R2I v6 package kind, link
||| symbol mode, 5-bit effect mask, memory effect, and allocation flag.
export
record RustLeaf where
  constructor MkRustLeaf
  rlPkgKind                     : RustPkgKind
  rlModule, rlBinding, rlDigest : String
  rlExplicitSym                 : RustSymbol
  rlSignature                   : RustSignature
  rlEffects                     : Effects
  rlMem                         : MemEffect
  rlAllocates                   : Bool
  rlFrameBytes                  : Bits64

public export
Eq RustLeaf where
  a == b = a.rlPkgKind == b.rlPkgKind
        && a.rlModule == b.rlModule
        && a.rlBinding == b.rlBinding
        && a.rlDigest == b.rlDigest
        && a.rlExplicitSym == b.rlExplicitSym
        && a.rlSignature == b.rlSignature
        && a.rlEffects == b.rlEffects
        && a.rlMem == b.rlMem
        && a.rlAllocates == b.rlAllocates
        && a.rlFrameBytes == b.rlFrameBytes

export (.pkgKind) : RustLeaf -> RustPkgKind; (.pkgKind) = (.rlPkgKind)
export (.contractDigest) : RustLeaf -> String; (.contractDigest) = (.rlDigest)
public export (.signature) : RustLeaf -> RustSignature; (.signature) (MkRustLeaf _ _ _ _ _ sig _ _ _ _) = sig
namespace RustLeaf
  export (.effects) : RustLeaf -> Effects; (.effects) = (.rlEffects)
  export (.mem) : RustLeaf -> MemEffect; (.mem) = (.rlMem)
  export (.allocates) : RustLeaf -> Bool; (.allocates) = (.rlAllocates)
export (.frameBytes) : RustLeaf -> Nat; (.frameBytes) l = cast l.rlFrameBytes

public export ti32 : Ty; ti32 = TInt W32 Signed
public export ti64 : Ty; ti64 = TInt W64 Signed
public export tu64 : Ty; tu64 = TInt W64 Unsigned
public export tu8  : Ty; tu8  = TInt W8 Unsigned

abiScalar : RustScalar -> (Ty, RustExtension)
abiScalar (RustInt w s) = (TInt w s, RustPlain)
abiScalar (RustExt8 s)  = (TInt W8 s, if s == Signed then RustSignExt else RustZeroExt)
abiScalar (RustExt16 s) = (TInt W16 s, if s == Signed then RustSignExt else RustZeroExt)
abiScalar (RustExt32 s) = (TInt W32 s, if s == Signed then RustSignExt else RustZeroExt)
abiScalar RustDouble    = (TF64, RustPlain)
abiScalar RustBool      = (TBool, RustZeroExt)
abiScalar RustChar      = (TChar, RustPlain)
abiScalar RustStr       = (TStr, RustPlain)
abiScalar RustBuffer    = (TBuffer, RustBufferCell)
abiScalar RustBig       = (TBig, RustPlain)
abiScalar RustPtrHandle = (ti64, RustPlain)

public export
rustParamModes : RustLeaf -> List (Ty, OwnershipMode)
rustParamModes leaf = case leaf.signature of
  RustDigest          => []
  RustDirect args _   => concatMap flatten args
  RustDirectPure as _ => concatMap flatten as
  RustStart args      => concatMap flatten args
  RustCollect _       => [(tu64, Borrow), (TBuffer, Borrow), (ti64, Borrow)]
  RustClose           => [(tu64, Borrow)]
  where
    flatten : (RustInput, OwnershipMode) -> List (Ty, OwnershipMode)
    flatten (RustSlice, m)     = [(TBuffer, m), (ti64, Borrow)]
    flatten (RustReceipt, m)   = [(TBuffer, m), (ti64, Borrow)]
    flatten (RustValue s, m)   = [(fst (abiScalar s), m)]

public export
rustParams : RustLeaf -> List (Ty, RustExtension)
rustParams leaf = case leaf.signature of
  RustDigest          => []
  RustDirect args _   => concatMap flatten args
  RustDirectPure as _ => concatMap flatten as
  RustStart args      => concatMap flatten args
  RustCollect _       => (tu64, RustPlain) :: rawSlice
  RustClose           => [(tu64, RustPlain)]
  where
    rawSlice : List (Ty, RustExtension)
    rawSlice = [(TBuffer, RustRawSlice), (ti64, RustPlain)]
    flatten : (RustInput, OwnershipMode) -> List (Ty, RustExtension)
    flatten (RustSlice, _)   = rawSlice
    flatten (RustReceipt, _) = rawSlice
    flatten (RustValue s, _) = [abiScalar s]

public export
rustReturn : RustLeaf -> (Ty, RustExtension)
rustReturn leaf = case leaf.signature of
  RustDirect _ ret     => maybe (TUnit, RustPlain) abiScalar ret
  RustDirectPure _ ret => maybe (TUnit, RustPlain) abiScalar ret
  _                    => (tu64, RustPlain)

public export (.result) : RustLeaf -> Ty; (.result) = fst . rustReturn
public export (.operands) : RustLeaf -> List Ty; (.operands) = map fst . rustParams

public export
(.primitive) : RustLeaf -> String
(.primitive) (MkRustLeaf GeneratedCrate m b _ _ _ _ _ _ _) = m ++ ".Internal.Native.prim__" ++ b
(.primitive) (MkRustLeaf SealedRuntime  _ b _ _ _ _ _ _ _) = b
(.primitive) (MkRustLeaf DirectImport   m b _ _ _ _ _ _ _) = m ++ "." ++ b

public export
(.symbol) : RustLeaf -> String
(.symbol) (MkRustLeaf _ _ _ _ (ExplicitSymbol s) _ _ _ _ _) = s
(.symbol) (MkRustLeaf _ _ b d DerivedSymbol      _ _ _ _ _) = "r2i_" ++ d ++ "_" ++ b

public export
data RustNameIssue
  = InvalidRustModule | InvalidRustBinding | InvalidRustDigest
  | InvalidRustSymbol | AmbiguousRustPrim | AmbiguousRustSymbol | MissingRustDescriptor

public export
Eq RustNameIssue where
  InvalidRustModule     == InvalidRustModule     = True
  InvalidRustBinding    == InvalidRustBinding    = True
  InvalidRustDigest     == InvalidRustDigest     = True
  InvalidRustSymbol     == InvalidRustSymbol     = True
  AmbiguousRustPrim     == AmbiguousRustPrim     = True
  AmbiguousRustSymbol   == AmbiguousRustSymbol   = True
  MissingRustDescriptor == MissingRustDescriptor = True
  _                     == _                     = False

public export
isRustIdentChar : Char -> Bool
isRustIdentChar c = (ord c < 128 && isAlphaNum c) || c == '_'

validIdentChars : List Char -> Bool
validIdentChars [] = False
validIdentChars cs = all isRustIdentChar cs

validModuleChars : List Char -> Bool
validModuleChars = go False
  where
    go : Bool -> List Char -> Bool
    go segOk []            = segOk
    go segOk ('.' :: rest) = segOk && go False rest
    go _     (c :: rest)   = isRustIdentChar c && go True rest

validDigestChars : List Char -> Bool
validDigestChars cs = length cs == 64 && all isHexDigit cs

export
mkRustLeafRaw : RustPkgKind -> (modName, bindName, digest : String) -> RustSymbol ->
                RustSignature -> Effects -> MemEffect -> Bool -> Bits64 ->
                Either (RustNameIssue, String) RustLeaf
mkRustLeafRaw kind modName bindName digest explicitSym sig eff mem alloc frameBytes = do
  unless (validModuleChars (unpack modName)) $
    Left (InvalidRustModule, modName)
  unless (validDigestChars (unpack digest)) $
    Left (InvalidRustDigest, digest)
  let nameOk = case kind of
        SealedRuntime  => validModuleChars (unpack bindName)
        GeneratedCrate => validIdentChars (unpack bindName) && ((sig == RustDigest) == (bindName == "contractDigestPrefix"))
        DirectImport   => validIdentChars (unpack bindName)
  unless nameOk $ Left (InvalidRustBinding, bindName)
  symOk <- case (kind, explicitSym) of
    (GeneratedCrate, DerivedSymbol)   => Right True
    (SealedRuntime, ExplicitSymbol s) =>
      let cs = unpack s in Right (validIdentChars cs && isPrefixOf (unpack "idris_rt_") cs)
    (DirectImport, ExplicitSymbol s)  =>
      let cs = unpack s in Right (validIdentChars cs && not (isPrefixOf (unpack "idris_rt_") cs))
    _                                 => Right False
  unless symOk $ Left (InvalidRustSymbol, case explicitSym of DerivedSymbol => ""; ExplicitSymbol s => s)
  Right (MkRustLeaf kind modName bindName digest explicitSym sig eff mem alloc frameBytes)

data ImportSpace = PrimitiveName | LinkSymbol
data ImportKey : ImportSpace -> Type where
  Spelling : String -> ImportKey space

Eq (ImportKey space) where Spelling x == Spelling y = x == y
Ord (ImportKey space) where compare (Spelling x) (Spelling y) = compare x y

export
data RustRegistry = Registry (SM.SortedMap (ImportKey LinkSymbol) RustLeaf)

export emptyRegistry : RustRegistry; emptyRegistry = Registry SM.empty

export
indexImportsRaw : List RustLeaf -> Either (RustNameIssue, String) RustRegistry
indexImportsRaw = go SS.empty emptyRegistry
  where
    go : SS.SortedSet (ImportKey PrimitiveName) -> RustRegistry -> List RustLeaf ->
         Either (RustNameIssue, String) RustRegistry
    go _ registry [] = Right registry
    go names (Registry keys) (leaf :: rest) = do
      let prim = leaf.primitive
      when (SS.contains (Spelling prim) names) $ Left (AmbiguousRustPrim, prim)
      let sym = leaf.symbol
      Nothing <- pure (SM.lookup (Spelling sym) keys)
        | Just _ => Left (AmbiguousRustSymbol, sym)
      go (SS.insert (Spelling prim) names) (Registry (SM.insert (Spelling sym) leaf keys)) rest

export
resolveImport : RustRegistry -> String -> Maybe RustLeaf
resolveImport (Registry keys) key = SM.lookup (Spelling key) keys
