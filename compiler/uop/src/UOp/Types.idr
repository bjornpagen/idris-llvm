-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Plain monomorphic types, niche sum layouts, decidable type equality, and
||| reachability over recursive storage types.
|||
||| Mutable optimization facts such as borrowing, uniqueness, or static
||| placement are deliberately absent from `Ty` so optimizations never trigger
||| type-repair cascades.
module UOp.Types

import Data.List
import Data.Maybe
import Decidable.Equality
import UOp.Bits

%default total

||| Keep the decision at runtime and erase the equation it establishes.
public export
data BoolDec : Bool -> Type where
  IsTrue  : (0 prf : b = True)  -> BoolDec b
  IsFalse : (0 prf : b = False) -> BoolDec b

public export
decideBool : (b : Bool) -> BoolDec b
decideBool True  = IsTrue Refl
decideBool False = IsFalse Refl

||| Finite five-class numeral storage classification derived from family height.
public export
data ByteClass = BCWord Width | BCBig

public export
Eq ByteClass where
  BCWord a == BCWord b = a == b
  BCBig    == BCBig    = True
  _        == _        = False

||| Map an exclusive upper bound on numeral values to its exact byte class.
||| Uses `Integer` so 2^64 bounds stay O(1) at compile time.
public export
byteClassForBound : Integer -> ByteClass
byteClassForBound n =
  if n <= 256 then BCWord W8
  else if n <= 65536 then BCWord W16
  else if n <= 4294967296 then BCWord W32
  else if n <= 18446744073709551616 then BCWord W64
  else BCBig

public export
pow2Width : Width -> Integer
pow2Width = widthMod

||| Exact byte-class width for a strict sub-word `Fin` upper bound (`2 <= b < 2^64`).
public export
finBoundWidth : Bits64 -> Width
finBoundWidth n =
  if n <= 256 then W8
  else if n <= 65536 then W16
  else if n <= 4294967296 then W32
  else W64

-- Single-source wire-code table decoding and universal converse canonicality

public export
decodeCodeTable : (a -> Bits8) -> List a -> Bits8 -> Maybe a
decodeCodeTable _    []        _ = Nothing
decodeCodeTable code (x :: xs) b =
  case decEq (code x) b of
    Yes _ => Just x
    No  _ => decodeCodeTable code xs b

public export
0 decodeCodeTableCanon : (code : a -> Bits8) -> (xs : List a) -> (b : Bits8) -> (x : a) ->
                         decodeCodeTable code xs b = Just x -> code x = b
decodeCodeTableCanon _    []        _ _ prf = absurd prf
decodeCodeTableCanon code (y :: ys) b x prf with (decEq (code y) b)
  _ | Yes eq = case prf of Refl => eq
  _ | No  _  = decodeCodeTableCanon code ys b x prf

||| Packed 4-bit nibble pairs (1 byte = 2 packed 4-bit elements, unmanaged scalar).
public export
data Packed4Kind = P4E2M1 | P4S4 | P4U4

public export
packed4Code : Packed4Kind -> Bits8
packed4Code P4E2M1 = 0
packed4Code P4S4   = 1
packed4Code P4U4   = 2

public export
allPacked4Kinds : List Packed4Kind
allPacked4Kinds = [P4E2M1, P4S4, P4U4]

public export
packed4FromCode : Bits8 -> Maybe Packed4Kind
packed4FromCode = decodeCodeTable packed4Code allPacked4Kinds

public export
0 packed4Canon : (b : Bits8) -> (k : Packed4Kind) ->
                 packed4FromCode b = Just k -> packed4Code k = b
packed4Canon = decodeCodeTableCanon packed4Code allPacked4Kinds

public export
decEqPacked4Kind : (a, b : Packed4Kind) -> Dec (a = b)
decEqPacked4Kind P4E2M1 P4E2M1 = Yes Refl
decEqPacked4Kind P4S4   P4S4   = Yes Refl
decEqPacked4Kind P4U4   P4U4   = Yes Refl
decEqPacked4Kind P4E2M1 P4S4   = No (\case Refl impossible)
decEqPacked4Kind P4E2M1 P4U4   = No (\case Refl impossible)
decEqPacked4Kind P4S4   P4E2M1 = No (\case Refl impossible)
decEqPacked4Kind P4S4   P4U4   = No (\case Refl impossible)
decEqPacked4Kind P4U4   P4E2M1 = No (\case Refl impossible)
decEqPacked4Kind P4U4   P4S4   = No (\case Refl impossible)

public export
Eq Packed4Kind where
  a == b = packed4Code a == packed4Code b

public export
packed4Name : Packed4Kind -> String
packed4Name P4E2M1 = "e2m1"
packed4Name P4S4   = "s4"
packed4Name P4U4   = "u4"

public export
Show Packed4Kind where
  show = packed4Name

||| Plain monomorphic IR types.
public export
data Ty : Type where
  TUnit     : Ty
  TBool     : Ty
  TInt      : Width -> Signedness -> Ty
  TF64      : Ty
  TChar     : Ty
  TBig      : Ty
  TStr      : Ty
  TBuilder  : Ty
  TSum      : (sumId : Nat) -> Ty
  TProd     : List Ty -> Ty
  TArray    : (rank : Nat) -> Ty -> Ty
  TLArray   : (rank : Nat) -> Ty -> Ty
  TBuffer   : Ty
  TIORef    : Ty -> Ty
  TIOArray  : Ty -> Ty
  TClosure  : (closId : Nat) -> Ty
  TMemo     : Ty -> Ty
  THolePtr  : Ty -> Ty
  TReuseTok : Ty
  TF32      : Ty
  TF16      : Ty
  TBF16     : Ty
  TF8E4M3   : Ty
  TF8E5M2   : Ty
  TPacked4  : Packed4Kind -> Ty
  TVec      : (lanes : Nat) -> Ty -> Ty
  TFin      : (bound : Bits64) -> Ty

||| Canonical UOp representation for a closed `Fin n` bound.
||| - `n <= 1`: `TUnit` (0 bytes; `Fin 0` uninhabited, `Fin 1` singleton 0)
||| - full byte-class power of two (`256`, `65536`, `2^32`, `2^64`): `TInt w Unsigned`
||| - strict sub-word bound (`2 <= n < 2^w`): `TFin (cast n)` (LLVM `range` + layout niches)
||| - `n > 2^64`: `TBig`
public export
finTyForBound : Integer -> Ty
finTyForBound n =
  if n <= 1 then TUnit
  else case byteClassForBound n of
    BCWord w => if n == pow2Width w then TInt w Unsigned else TFin (cast n)
    BCBig    => TBig

||| A `TFin b` is canonical iff `2 <= b < 2^(finBoundWidth b)`.
||| Bounds 0 and 1 lower to `TUnit`; full byte-class powers of two
||| (`256`, `65536`, `2^32`, `2^64`) lower to `TInt w Unsigned`.
public export
isValidFinBound : Bits64 -> Bool
isValidFinBound b = b >= 2 && cast b < pow2Width (finBoundWidth b)

||| Exclusive upper bound of a closed finite-domain scalar representation.
||| Returns `Nothing` for non-canonical `TFin b` (`0`, `1`, `256`, ...).
public export
tyFinBound : Ty -> Maybe Integer
tyFinBound TUnit             = Just 1
tyFinBound (TFin b)          = if isValidFinBound b then Just (cast b) else Nothing
tyFinBound (TInt w Unsigned) = Just (pow2Width w)
tyFinBound _                 = Nothing

||| Erased witness that `b` is a valid strict sub-word `TFin` bound.
public export
0 ValidFinBound : Bits64 -> Type
ValidFinBound b = isValidFinBound b = True

||| Erased witness that every value of `Fin src` fits inside `Fin dst` (`src <= dst`).
public export
0 FinSubset : Bits64 -> Bits64 -> Type
FinSubset src dst = (isValidFinBound src = True, isValidFinBound dst = True, (src <= dst) = True)

||| Erased witness that raw unsigned value `v` is strictly below valid bound `b`.
public export
0 FinValueBelow : Bits64 -> Bits64 -> Type
FinValueBelow v b = (isValidFinBound b = True, (v < b) = True)

public export
tyTag : Ty -> Nat
tyTag TUnit        = 0
tyTag TBool        = 1
tyTag (TInt _ _)   = 2
tyTag TF64         = 3
tyTag TChar        = 4
tyTag TBig         = 5
tyTag TStr         = 6
tyTag TBuilder     = 7
tyTag (TSum _)     = 9
tyTag (TProd _)    = 10
tyTag (TArray _ _) = 11
tyTag (TLArray _ _) = 12
tyTag TBuffer      = 13
tyTag (TIORef _)   = 14
tyTag (TIOArray _) = 15
tyTag (TClosure _) = 16
tyTag (TMemo _)    = 17
tyTag (THolePtr _) = 18
tyTag TReuseTok    = 19
tyTag TF32         = 21
tyTag TF16         = 22
tyTag TBF16        = 23
tyTag TF8E4M3      = 24
tyTag TF8E5M2      = 25
tyTag (TPacked4 _) = 26
tyTag (TVec _ _)   = 27
tyTag (TFin _)     = 28

-- A type identifier can be large. Compare the natural numbers once and
-- keep the induction connecting that comparison to equality erased.
public export
0 equalNatSound : (m, n : Nat) -> (m == n) = True -> m = n
equalNatSound Z     Z     _ = Refl
equalNatSound Z     (S _) eq = absurd eq
equalNatSound (S _) Z     eq = absurd eq
equalNatSound (S m) (S n) eq = cong S (equalNatSound m n eq)

public export
0 equalNatSelf : (n : Nat) -> (n == n) = True
equalNatSelf Z = Refl
equalNatSelf (S n) = equalNatSelf n

public export
decNat : (m, n : Nat) -> Dec (m = n)
decNat m n with (m == n) proof eq
  _ | True  = Yes (irrelevantEq (equalNatSound m n eq))
  _ | False = No (\Refl => void (absurd (trans (sym eq) (equalNatSelf m))))

public export
dec1 : {0 x, y : a} -> {0 f : a -> b} -> (inj : f x = f y -> x = y) ->
       Dec (x = y) -> Dec (f x = f y)
dec1 _   (Yes Refl) = Yes Refl
dec1 inj (No neq)   = No (\eq => neq (inj eq))

public export
dec2 : {0 x1, x2 : a} -> {0 y1, y2 : b} -> {0 f : a -> b -> c} ->
       (inj : f x1 y1 = f x2 y2 -> (x1 = x2, y1 = y2)) ->
       Dec (x1 = x2) -> Dec (y1 = y2) -> Dec (f x1 y1 = f x2 y2)
dec2 _   (Yes Refl) (Yes Refl) = Yes Refl
dec2 inj (No neq)   _          = No (\eq => neq (fst (inj eq)))
dec2 inj _          (No neq)   = No (\eq => neq (snd (inj eq)))

public export
decEqTy : (a, b : Ty) -> Dec (a = b)
public export
decEqTyList : (xs, ys : List Ty) -> Dec (xs = ys)

decEqTy a b with (decNat (tyTag a) (tyTag b))
  decEqTy a b | No neq = No (\eq => neq (cong tyTag eq))
  decEqTy TUnit TUnit | Yes _ = Yes Refl
  decEqTy TBool TBool | Yes _ = Yes Refl
  decEqTy (TInt w1 s1) (TInt w2 s2) | Yes _ =
    dec2 {f = TInt} (\case Refl => (Refl, Refl)) (decEqWidth w1 w2) (decEqSignedness s1 s2)
  decEqTy TF64 TF64 | Yes _ = Yes Refl
  decEqTy TChar TChar | Yes _ = Yes Refl
  decEqTy TBig TBig | Yes _ = Yes Refl
  decEqTy TStr TStr | Yes _ = Yes Refl
  decEqTy TBuilder TBuilder | Yes _ = Yes Refl
  decEqTy (TSum a) (TSum b) | Yes _ = dec1 {f = TSum} (\case Refl => Refl) (decNat a b)
  decEqTy (TProd xs) (TProd ys) | Yes _ = dec1 {f = TProd} (\case Refl => Refl) (decEqTyList xs ys)
  decEqTy (TArray r1 a) (TArray r2 b) | Yes _ =
    dec2 {f = TArray} (\case Refl => (Refl, Refl)) (decNat r1 r2) (decEqTy a b)
  decEqTy (TLArray r1 a) (TLArray r2 b) | Yes _ =
    dec2 {f = TLArray} (\case Refl => (Refl, Refl)) (decNat r1 r2) (decEqTy a b)
  decEqTy TBuffer TBuffer | Yes _ = Yes Refl
  decEqTy (TIORef a) (TIORef b) | Yes _ = dec1 {f = TIORef} (\case Refl => Refl) (decEqTy a b)
  decEqTy (TIOArray a) (TIOArray b) | Yes _ = dec1 {f = TIOArray} (\case Refl => Refl) (decEqTy a b)
  decEqTy (TClosure a) (TClosure b) | Yes _ = dec1 {f = TClosure} (\case Refl => Refl) (decNat a b)
  decEqTy (TMemo a) (TMemo b) | Yes _ = dec1 {f = TMemo} (\case Refl => Refl) (decEqTy a b)
  decEqTy (THolePtr a) (THolePtr b) | Yes _ = dec1 {f = THolePtr} (\case Refl => Refl) (decEqTy a b)
  decEqTy TReuseTok TReuseTok | Yes _ = Yes Refl
  decEqTy TF32 TF32 | Yes _ = Yes Refl
  decEqTy TF16 TF16 | Yes _ = Yes Refl
  decEqTy TBF16 TBF16 | Yes _ = Yes Refl
  decEqTy TF8E4M3 TF8E4M3 | Yes _ = Yes Refl
  decEqTy TF8E5M2 TF8E5M2 | Yes _ = Yes Refl
  decEqTy (TPacked4 a) (TPacked4 b) | Yes _ = dec1 {f = TPacked4} (\case Refl => Refl) (decEqPacked4Kind a b)
  decEqTy (TVec n1 a) (TVec n2 b) | Yes _ =
    dec2 {f = TVec} (\case Refl => (Refl, Refl)) (decNat n1 n2) (decEqTy a b)
  decEqTy (TFin a) (TFin b) | Yes _ = dec1 {f = TFin} (\case Refl => Refl) (decEq a b)

decEqTyList [] [] = Yes Refl
decEqTyList (x :: xs) (y :: ys) =
  dec2 {f = (::)} (\case Refl => (Refl, Refl)) (decEqTy x y) (decEqTyList xs ys)
decEqTyList [] (_ :: _) = No (\case Refl impossible)
decEqTyList (_ :: _) [] = No (\case Refl impossible)

public export
eqTy : Ty -> Ty -> Bool
eqTy a b = case decEqTy a b of
  Yes _ => True
  No  _ => False

public export
Eq Ty where
  (==) = eqTy

public export
showTy : Ty -> String
showTyList : List Ty -> String

showTy TUnit = "unit"
showTy TBool = "bool"
showTy (TInt w s) = show s ++ show w
showTy TF64 = "f64"
showTy TChar = "char"
showTy TBig = "big"
showTy TStr = "str"
showTy TBuilder = "builder"
showTy (TSum k) = "sum#" ++ show k
showTy (TProd xs) = "prod(" ++ showTyList xs ++ ")"
showTy (TArray r a) = "arr<" ++ show r ++ "," ++ showTy a ++ ">"
showTy (TLArray r a) = "larr<" ++ show r ++ "," ++ showTy a ++ ">"
showTy TBuffer = "buf"
showTy (TIORef a) = "ioref<" ++ showTy a ++ ">"
showTy (TIOArray a) = "ioarr<" ++ showTy a ++ ">"
showTy (TClosure k) = "clos#" ++ show k
showTy (TMemo a) = "memo<" ++ showTy a ++ ">"
showTy (THolePtr a) = "hole<" ++ showTy a ++ ">"
showTy TReuseTok = "reuse_tok"
showTy TF32 = "f32"
showTy TF16 = "f16"
showTy TBF16 = "bf16"
showTy TF8E4M3 = "f8e4m3"
showTy TF8E5M2 = "f8e5m2"
showTy (TPacked4 k) = "p4_" ++ packed4Name k
showTy (TVec n a) = "vec<" ++ show n ++ "," ++ showTy a ++ ">"
showTy (TFin b) = "fin<" ++ show b ++ ">"

showTyList [] = ""
showTyList [x] = showTy x
showTyList (x :: xs) = showTy x ++ "," ++ showTyList xs

public export
Show Ty where
  show = showTy

-- Type classification predicates for airtight op typing

||| Valid switch scrutinee types (machine integers, booleans, or Unicode chars).
public export
data IsScrutTy : Ty -> Type where
  ScrutBool : IsScrutTy TBool
  ScrutInt  : IsScrutTy (TInt w s)
  ScrutChar : IsScrutTy TChar
  ScrutFin  : {auto 0 valid : ValidFinBound b} -> IsScrutTy (TFin b)

public export
isScrutTyBool : Ty -> Bool
isScrutTyBool TBool      = True
isScrutTyBool (TInt _ _) = True
isScrutTyBool TChar      = True
isScrutTyBool (TFin b)   = isValidFinBound b
isScrutTyBool _          = False

public export
isFloatTy : Ty -> Bool
isFloatTy TF64    = True
isFloatTy TF32    = True
isFloatTy TF16    = True
isFloatTy TBF16   = True
isFloatTy TF8E4M3 = True
isFloatTy TF8E5M2 = True
isFloatTy _       = False

public export
floatRank : Ty -> Nat
floatRank TF8E4M3 = 1
floatRank TF8E5M2 = 1
floatRank TF16    = 2
floatRank TBF16   = 2
floatRank TF32    = 3
floatRank TF64    = 4
floatRank _       = 0

||| Bitcastable raw scalar pairs of equal bit width.
||| Capability and heap types (`TReuseTok`, `THolePtr`, `TSum`, `TLArray`, ...)
||| are intentionally excluded so casts can NEVER forge capabilities.
public export
data CanBitcast : Ty -> Ty -> Type where
  BitcastIntSign    : CanBitcast (TInt w s1) (TInt w s2)
  BitcastI64F64     : CanBitcast (TInt W64 s) TF64
  BitcastF64I64     : CanBitcast TF64 (TInt W64 s)
  BitcastI32F32     : CanBitcast (TInt W32 s) TF32
  BitcastF32I32     : CanBitcast TF32 (TInt W32 s)
  BitcastI16F16     : CanBitcast (TInt W16 s) TF16
  BitcastF16I16     : CanBitcast TF16 (TInt W16 s)
  BitcastI16BF16    : CanBitcast (TInt W16 s) TBF16
  BitcastBF16I16    : CanBitcast TBF16 (TInt W16 s)
  BitcastI8F8E4M3   : CanBitcast (TInt W8 s) TF8E4M3
  BitcastF8E4M3I8   : CanBitcast TF8E4M3 (TInt W8 s)
  BitcastI8F8E5M2   : CanBitcast (TInt W8 s) TF8E5M2
  BitcastF8E5M2I8   : CanBitcast TF8E5M2 (TInt W8 s)
  BitcastI8Packed4  : CanBitcast (TInt W8 s) (TPacked4 k)
  BitcastPacked4I8  : CanBitcast (TPacked4 k) (TInt W8 s)
  BitcastCharU32    : CanBitcast TChar (TInt W32 Unsigned)
  BitcastFinUInt    : {auto 0 valid : ValidFinBound b} ->
                      CanBitcast (TFin b) (TInt (finBoundWidth b) Unsigned)

mutual
  ||| Whether values of a type require Perceus RC ownership tracking (heap-counted
  ||| or linear resource values that cannot be silently dropped or duplicated).
  public export
  isManagedTy : Ty -> Bool
  isManagedTy TUnit        = False
  isManagedTy TBool        = False
  isManagedTy (TInt _ _)   = False
  isManagedTy TF64         = False
  isManagedTy TF32         = False
  isManagedTy TF16         = False
  isManagedTy TBF16        = False
  isManagedTy TF8E4M3      = False
  isManagedTy TF8E5M2      = False
  isManagedTy (TPacked4 _) = False
  isManagedTy (TVec _ a)   = isManagedTy a
  isManagedTy TChar        = False
  isManagedTy (TFin _)     = False
  isManagedTy (TProd ts)   = isManagedTyList ts
  isManagedTy _            = True

  public export
  isManagedTyList : List Ty -> Bool
  isManagedTyList []          = False
  isManagedTyList (t :: rest) = isManagedTy t || isManagedTyList rest

||| An unboxed word can still carry a single-use ownership obligation.
public export
isUnboxedScalar : Ty -> Bool
isUnboxedScalar (TVec _ a)   = isUnboxedScalar a
isUnboxedScalar (THolePtr _) = True
isUnboxedScalar TReuseTok    = True
isUnboxedScalar (TProd _)    = False
isUnboxedScalar t            = not (isManagedTy t)

mutual
  public export
  isStrictlyLinearTy : Ty -> Bool
  isStrictlyLinearTy TReuseTok    = True
  isStrictlyLinearTy (THolePtr _) = True
  isStrictlyLinearTy TBuilder     = True
  isStrictlyLinearTy (TVec _ a)   = isStrictlyLinearTy a
  -- Copying an inline product copies each field. Copying a counted address
  -- only retains the owner of its contents.
  isStrictlyLinearTy (TProd ts)   = isStrictlyLinearTyList ts
  isStrictlyLinearTy _            = False

  public export
  isStrictlyLinearTyList : List Ty -> Bool
  isStrictlyLinearTyList []          = False
  isStrictlyLinearTyList (t :: rest) = isStrictlyLinearTy t || isStrictlyLinearTyList rest

public export
isReuseTokTy : Ty -> Bool
isReuseTokTy TReuseTok = True
isReuseTokTy _         = False

public export
isShareableManagedTy : Ty -> Bool
isShareableManagedTy t = isManagedTy t && not (isStrictlyLinearTy t)

-- Niche decoding

-- A constructor with no payload uses its tag as the word. When the
-- payload is last, its tag is already the exclusive bound on atoms.
public export
atomLimit : (payload, atoms : Nat) -> Nat
atomLimit payload atoms = if payload == atoms then atoms else S atoms

public export
decodeNicheWord : (payload, atoms, word : Nat) -> Nat
decodeNicheWord payload atoms word =
  if word < atomLimit payload atoms then word else payload

-- Only language storage has a type here. Rust releases are explicit
-- calls, so the last reference to a cell cannot invoke user code.

public export
record SumMeta where
  constructor MkSumMeta
  sumId             : Nat
  ctors             : List (List Ty)
  hasInPlacePromise : Bool

public export
Eq SumMeta where
  a == b = a.sumId == b.sumId && a.ctors == b.ctors && a.hasInPlacePromise == b.hasInPlacePromise

public export
record TypeEnv where
  constructor MkTypeEnv
  sums     : List SumMeta

public export
emptyTypeEnv : TypeEnv
emptyTypeEnv = MkTypeEnv []

public export
lookupSum : Nat -> List SumMeta -> Maybe SumMeta
lookupSum _ [] = Nothing
lookupSum k (s :: ss) = if s.sumId == k then Just s else lookupSum k ss

public export
listNth : Nat -> List a -> Maybe a
listNth _ [] = Nothing
listNth Z (x :: _) = Just x
listNth (S k) (_ :: xs) = listNth k xs

||| Lookup the field type list of constructor `cid` of sum `sid`.
public export
lookupCtorFields : TypeEnv -> (sid : Nat) -> (cid : Nat) -> Maybe (List Ty)
lookupCtorFields env sid cid = lookupSum sid env.sums >>= \sm => listNth cid sm.ctors

||| Lookup the type of field `fidx` of constructor `cid` of sum `sid`.
public export
lookupFieldTy : TypeEnv -> (sid : Nat) -> (cid : Nat) -> (fidx : Nat) -> Maybe Ty
lookupFieldTy env sid cid fidx = lookupCtorFields env sid cid >>= listNth fidx

-- A rewrite may inspect an array's elements. Sharing a call result
-- would also share the container and therefore needs a stronger law.
public export
data FirstOrderUse = RewriteData | SharedCall
public export
data Reachability = Undeclared (Nat -> Bool) | LocalOnly | PromisedCell | FirstOrder FirstOrderUse | ImmutableResult

public export
inspectTy : Reachability -> (Nat -> a -> Maybe a) -> Ty -> a -> Maybe a
public export
inspectFields : Reachability -> (Nat -> a -> Maybe a) -> List Ty -> a -> Maybe a

inspectTy _ visit (TSum sid) acc = visit sid acc
inspectTy k visit (TProd xs) acc = inspectFields k visit xs acc
inspectTy (FirstOrder SharedCall) _ (TArray _ _) _ = Nothing
inspectTy (FirstOrder SharedCall) _ (TLArray _ _) _ = Nothing
inspectTy ImmutableResult _ (TArray _ _) _ = Nothing
inspectTy ImmutableResult _ (TLArray _ _) _ = Nothing
inspectTy k visit (TArray _ t) acc = inspectTy k visit t acc
inspectTy PromisedCell _ (TLArray _ _) _ = Nothing
inspectTy k visit (TLArray _ t) acc = inspectTy k visit t acc
inspectTy PromisedCell    visit (TVec lanes t) acc = if lanes > 0 then inspectTy PromisedCell visit t acc else Nothing
inspectTy ImmutableResult visit (TVec lanes t) acc = if lanes > 0 then inspectTy ImmutableResult visit t acc else Nothing
inspectTy k visit (TVec _ t) acc = inspectTy k visit t acc
inspectTy (FirstOrder _) _ TBig acc = Just acc
inspectTy (FirstOrder _) _ TStr acc = Just acc
inspectTy (FirstOrder _) _ t acc = if isManagedTy t then Nothing else Just acc
inspectTy PromisedCell _ (TMemo _) _ = Nothing
inspectTy k visit (TMemo t) acc = inspectTy k visit t acc
inspectTy PromisedCell    _ (TFin b) acc = if isValidFinBound b then Just acc else Nothing
inspectTy ImmutableResult _ (TFin b) acc = if isValidFinBound b then Just acc else Nothing
inspectTy (Undeclared known) visit (TIORef t) acc = inspectTy (Undeclared known) visit t acc
inspectTy (Undeclared known) visit (TIOArray t) acc = inspectTy (Undeclared known) visit t acc
inspectTy (Undeclared known) visit (THolePtr t) acc = inspectTy (Undeclared known) visit t acc
inspectTy (Undeclared known) _ (TClosure cid) acc = if known cid then Just acc else Nothing
inspectTy (Undeclared known) visit (TVec lanes t) acc =
  if lanes > 0 then inspectTy (Undeclared known) visit t acc else Nothing
inspectTy (Undeclared _) _ _ acc = Just acc
inspectTy _ _ (TClosure _) _ = Nothing
inspectTy _ _ TBuilder _ = Nothing
inspectTy _ _ TBuffer _ = Nothing
inspectTy _ _ (TIORef _) _ = Nothing
inspectTy _ _ (TIOArray _) _ = Nothing
inspectTy _ _ (THolePtr _) _ = Nothing
inspectTy _ _ TReuseTok _ = Nothing
inspectTy _ _ _ acc = Just acc

inspectFields _ _ [] acc = Just acc
inspectFields k visit (x :: xs) acc = inspectTy k visit x acc >>= inspectFields k visit xs

public export
inspectCtors : Reachability -> (Nat -> a -> Maybe a) -> List (List Ty) -> a -> Maybe a
inspectCtors _ _ [] acc = Just acc
inspectCtors k visit (xs :: rest) acc = inspectFields k visit xs acc >>= inspectCtors k visit rest

public export
inspectSum : Reachability -> (Nat -> a -> Maybe a) -> SumMeta -> a -> Maybe a
inspectSum PromisedCell visit sm acc =
  if sm.hasInPlacePromise then Nothing else inspectCtors PromisedCell visit sm.ctors acc
inspectSum k visit sm acc = inspectCtors k visit sm.ctors acc

-- A fresh descent consumes one declaration. Other paths that re-enter
-- the same sum can reuse the visit even in a mutually recursive family.
public export
visitSum : Reachability -> TypeEnv -> List SumMeta -> Nat -> List Nat -> Maybe (List Nat)
visitSum _ _ [] sid seen = if elem sid seen then Just seen else Nothing
visitSum k e (_ :: rest) sid seen =
  if elem sid seen then Just seen
  else lookupSum sid e.sums >>= \sm => inspectSum k (visitSum k e rest) sm (sid :: seen)

public export
isSendTy : TypeEnv -> Ty -> Bool
isSendTy e t = isJust (inspectTy LocalOnly (visitSum LocalOnly e e.sums) t [])

||| Fuel-safe immutable result closure over `TypeEnv`: traverses `TProd` and
||| `TMemo` structurally and consumes sum-table budget strictly once per newly
||| visited `TSum`, so unrelated sums in `TypeEnv` never affect the answer.
public export
isImmutableResultTy : TypeEnv -> Ty -> Bool
isImmutableResultTy e t = isJust (inspectTy ImmutableResult (visitSum ImmutableResult e e.sums) t [])

||| Dependencies on other sums for static cell promotion. A direct
||| promise or a linear array forbids promotion before any graph walk.
public export
promotionDependencies : SumMeta -> Maybe (List Nat)
promotionDependencies sm = inspectSum PromisedCell (\sid, ids => Just (sid :: ids)) sm []
