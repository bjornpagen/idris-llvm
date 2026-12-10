-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Plain monomorphic types, byte-class numerals, niche sum layouts, decidable
||| type equality, capability unforgeability predicates, and fuel-free
||| Knaster-Tarski fixpoints over finite type DAGs.
|||
||| Mutable optimization facts such as borrowing, uniqueness, or static
||| placement are deliberately absent from `Ty` so optimizations never trigger
||| type-repair cascades.
module UOp.Types

import Data.List
import Decidable.Equality
import UOp.Bits

%default total

||| Finite five-class numeral storage classification derived from family height.
public export
data ByteClass = BCWord Width | BCBig

public export
Eq ByteClass where
  BCWord a == BCWord b = a == b
  BCBig    == BCBig    = True
  _        == _        = False

public export
Show ByteClass where
  show (BCWord w) = "u" ++ show w
  show BCBig      = "big"

||| Map an exclusive upper bound on numeral values to its exact byte class.
||| Uses `Integer` rather than unary `Nat` so 2^64 stays O(1) at compile time.
public export
byteClassForBound : Integer -> ByteClass
byteClassForBound n =
  if n <= 256 then BCWord W8
  else if n <= 65536 then BCWord W16
  else if n <= 4294967296 then BCWord W32
  else if n <= 18446744073709551616 then BCWord W64
  else BCBig

public export
data ValidByteClass : ByteClass -> Type where
  VBC8   : ValidByteClass (BCWord W8)
  VBC16  : ValidByteClass (BCWord W16)
  VBC32  : ValidByteClass (BCWord W32)
  VBC64  : ValidByteClass (BCWord W64)
  VBCBig : ValidByteClass BCBig

public export
byteClassAlwaysValid : (n : Integer) -> ValidByteClass (byteClassForBound n)
byteClassAlwaysValid n with (n <= 256)
  byteClassAlwaysValid n | True  = VBC8
  byteClassAlwaysValid n | False with (n <= 65536)
    byteClassAlwaysValid n | False | True  = VBC16
    byteClassAlwaysValid n | False | False with (n <= 4294967296)
      byteClassAlwaysValid n | False | False | True  = VBC32
      byteClassAlwaysValid n | False | False | False with (n <= 18446744073709551616)
        byteClassAlwaysValid n | False | False | False | True  = VBC64
        byteClassAlwaysValid n | False | False | False | False = VBCBig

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
  THandle   : Ty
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
  TForeign  : (foreignId : Nat) -> Ty
  TF32      : Ty
  TF16      : Ty
  TBF16     : Ty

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
tyTag THandle      = 8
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
tyTag (TForeign _) = 20
tyTag TF32         = 21
tyTag TF16         = 22
tyTag TBF16        = 23

public export
decEqTy : (a, b : Ty) -> Dec (a = b)
public export
decEqTyList : (xs, ys : List Ty) -> Dec (xs = ys)

decEqTy a b with (decEq (tyTag a) (tyTag b))
  decEqTy a b | No neq = No (\eq => neq (cong tyTag eq))
  decEqTy TUnit TUnit | Yes _ = Yes Refl
  decEqTy TBool TBool | Yes _ = Yes Refl
  decEqTy (TInt w1 s1) (TInt w2 s2) | Yes _ =
    case (decEqWidth w1 w2, decEqSignedness s1 s2) of
      (Yes Refl, Yes Refl) => Yes Refl
      (No neq, _) => No (\case Refl => neq Refl)
      (_, No neq) => No (\case Refl => neq Refl)
  decEqTy TF64 TF64 | Yes _ = Yes Refl
  decEqTy TChar TChar | Yes _ = Yes Refl
  decEqTy TBig TBig | Yes _ = Yes Refl
  decEqTy TStr TStr | Yes _ = Yes Refl
  decEqTy TBuilder TBuilder | Yes _ = Yes Refl
  decEqTy THandle THandle | Yes _ = Yes Refl
  decEqTy (TSum a) (TSum b) | Yes _ =
    case decEq a b of
      Yes Refl => Yes Refl
      No neq   => No (\case Refl => neq Refl)
  decEqTy (TProd xs) (TProd ys) | Yes _ =
    case decEqTyList xs ys of
      Yes Refl => Yes Refl
      No neq   => No (\case Refl => neq Refl)
  decEqTy (TArray r1 a) (TArray r2 b) | Yes _ =
    case (decEq r1 r2, decEqTy a b) of
      (Yes Refl, Yes Refl) => Yes Refl
      (No neq, _) => No (\case Refl => neq Refl)
      (_, No neq) => No (\case Refl => neq Refl)
  decEqTy (TLArray r1 a) (TLArray r2 b) | Yes _ =
    case (decEq r1 r2, decEqTy a b) of
      (Yes Refl, Yes Refl) => Yes Refl
      (No neq, _) => No (\case Refl => neq Refl)
      (_, No neq) => No (\case Refl => neq Refl)
  decEqTy TBuffer TBuffer | Yes _ = Yes Refl
  decEqTy (TIORef a) (TIORef b) | Yes _ =
    case decEqTy a b of
      Yes Refl => Yes Refl
      No neq   => No (\case Refl => neq Refl)
  decEqTy (TIOArray a) (TIOArray b) | Yes _ =
    case decEqTy a b of
      Yes Refl => Yes Refl
      No neq   => No (\case Refl => neq Refl)
  decEqTy (TClosure a) (TClosure b) | Yes _ =
    case decEq a b of
      Yes Refl => Yes Refl
      No neq   => No (\case Refl => neq Refl)
  decEqTy (TMemo a) (TMemo b) | Yes _ =
    case decEqTy a b of
      Yes Refl => Yes Refl
      No neq   => No (\case Refl => neq Refl)
  decEqTy (THolePtr a) (THolePtr b) | Yes _ =
    case decEqTy a b of
      Yes Refl => Yes Refl
      No neq   => No (\case Refl => neq Refl)
  decEqTy TReuseTok TReuseTok | Yes _ = Yes Refl
  decEqTy (TForeign a) (TForeign b) | Yes _ =
    case decEq a b of
      Yes Refl => Yes Refl
      No neq   => No (\case Refl => neq Refl)
  decEqTy TF32 TF32 | Yes _ = Yes Refl
  decEqTy TF16 TF16 | Yes _ = Yes Refl
  decEqTy TBF16 TBF16 | Yes _ = Yes Refl

decEqTyList [] [] = Yes Refl
decEqTyList (x :: xs) (y :: ys) =
  case (decEqTy x y, decEqTyList xs ys) of
    (Yes Refl, Yes Refl) => Yes Refl
    (No neq, _) => No (\case Refl => neq Refl)
    (_, No neq) => No (\case Refl => neq Refl)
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
showTy THandle = "handle"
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
showTy (TForeign k) = "foreign#" ++ show k
showTy TF32 = "f32"
showTy TF16 = "f16"
showTy TBF16 = "bf16"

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

public export
isScrutTyBool : Ty -> Bool
isScrutTyBool TBool      = True
isScrutTyBool (TInt _ _) = True
isScrutTyBool TChar      = True
isScrutTyBool _          = False

||| Bitcastable raw scalar pairs of equal bit width.
||| Capability and heap types (`TReuseTok`, `THolePtr`, `TSum`, `TLArray`, ...)
||| are intentionally excluded so casts can NEVER forge capabilities.
public export
isFloatTy : Ty -> Bool
isFloatTy TF64  = True
isFloatTy TF32  = True
isFloatTy TF16  = True
isFloatTy TBF16 = True
isFloatTy _     = False

public export
floatRank : Ty -> Nat
floatRank TF16  = 1
floatRank TBF16 = 1
floatRank TF32  = 2
floatRank TF64  = 3
floatRank _     = 0

public export
data CanBitcast : Ty -> Ty -> Type where
  BitcastIntSign : CanBitcast (TInt w s1) (TInt w s2)
  BitcastI64F64  : CanBitcast (TInt W64 s) TF64
  BitcastF64I64  : CanBitcast TF64 (TInt W64 s)
  BitcastI32F32  : CanBitcast (TInt W32 s) TF32
  BitcastF32I32  : CanBitcast TF32 (TInt W32 s)
  BitcastI16F16  : CanBitcast (TInt W16 s) TF16
  BitcastF16I16  : CanBitcast TF16 (TInt W16 s)
  BitcastI16BF16 : CanBitcast (TInt W16 s) TBF16
  BitcastBF16I16 : CanBitcast TBF16 (TInt W16 s)
  BitcastU32Char : CanBitcast (TInt W32 Unsigned) TChar
  BitcastCharU32 : CanBitcast TChar (TInt W32 Unsigned)

public export
canBitcastBool : Ty -> Ty -> Bool
canBitcastBool (TInt w1 _) (TInt w2 _) = w1 == w2
canBitcastBool (TInt W64 _) TF64 = True
canBitcastBool TF64 (TInt W64 _) = True
canBitcastBool (TInt W32 _) TF32 = True
canBitcastBool TF32 (TInt W32 _) = True
canBitcastBool (TInt W16 _) TF16 = True
canBitcastBool TF16 (TInt W16 _) = True
canBitcastBool (TInt W16 _) TBF16 = True
canBitcastBool TBF16 (TInt W16 _) = True
canBitcastBool (TInt W32 Unsigned) TChar = True
canBitcastBool TChar (TInt W32 Unsigned) = True
canBitcastBool _ _ = False

||| Whether values of a type carry no runtime heap count (unboxed scalars/atoms).
public export
isUnboxedScalar : Ty -> Bool
isUnboxedScalar TUnit        = True
isUnboxedScalar TBool        = True
isUnboxedScalar (TInt _ _)   = True
isUnboxedScalar TF64         = True
isUnboxedScalar TF32         = True
isUnboxedScalar TF16         = True
isUnboxedScalar TBF16        = True
isUnboxedScalar TChar        = True
isUnboxedScalar THandle      = True
isUnboxedScalar (THolePtr _) = True
isUnboxedScalar TReuseTok    = True
isUnboxedScalar _            = False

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
isManagedTy TChar        = False
isManagedTy THandle      = False
isManagedTy _            = True

||| Orthogonal physical representation wrapper kept separate from logical ADTs.
public export
data Repr = RScalar | RCell | RColumnar | RPacked

public export
Eq Repr where
  RScalar   == RScalar   = True
  RCell     == RCell     = True
  RColumnar == RColumnar = True
  RPacked   == RPacked   = True
  _         == _         = False

-- Niche sum layouts & count-free sentinel model

public export
record Niche where
  constructor MkNiche
  first : Nat
  count : Nat

public export
cellPointerNiche : Niche
cellPointerNiche = MkNiche 0 2

public export
bigWordNiche : Niche
bigWordNiche = MkNiche 0 1

public export
data SumLayout : Type where
  Single : SumLayout
  Tagged : Width -> SumLayout
  Niched : (slot : Nat) -> (untaggedCtor : Nat) -> (firstNiche : Nat) -> (nicheCount : Nat) -> SumLayout

public export
Eq SumLayout where
  Single == Single = True
  Tagged w1 == Tagged w2 = w1 == w2
  Niched s1 u1 f1 c1 == Niched s2 u2 f2 c2 =
    s1 == s2 && u1 == u2 && f1 == f2 && c1 == c2
  _ == _ = False

||| Encode a constructor index into its runtime niche word.
||| Returns `Nothing` for the untagged payload constructor and `Just (firstNiche + off)`
||| for every atom constructor.
public export
encodeNicheTag : (untaggedCtor : Nat) -> (firstNiche : Nat) -> (ctor : Nat) -> Maybe Nat
encodeNicheTag untagged firstNiche ctor =
  if ctor == untagged then Nothing
  else if ctor < untagged then Just (firstNiche + ctor)
  else Just (firstNiche + minus ctor 1)

||| Decode a raw word back to its constructor index.
public export
decodeNicheWord : (untaggedCtor : Nat) -> (firstNiche : Nat) -> (nicheCount : Nat) ->
                  (word : Nat) -> Nat
decodeNicheWord untagged firstNiche nicheCount word =
  if word >= firstNiche && word < firstNiche + nicheCount then
    let off = minus word firstNiche
    in if off < untagged then off else S off
  else untagged

public export
isEvenNat : Nat -> Bool
isEvenNat Z         = True
isEvenNat (S Z)     = False
isEvenNat (S (S k)) = isEvenNat k

||| Count-free word predicate matching the runtime RC model:
||| `0`, `1`, and odd words (`2k + 1`, small 63-bit Big/Nat) are never counted heap cells.
public export
wordHoldsHeapCell : (word : Nat) -> Bool
wordHoldsHeapCell Z     = False
wordHoldsHeapCell (S Z) = False
wordHoldsHeapCell w     = isEvenNat w

||| Saturated (`rc >= sat`) and static (`rc == 0`) headers are never mutated or freed.
public export
headerIsCounted : (rc : Nat) -> (saturated : Nat) -> Bool
headerIsCounted rc sat = rc > 0 && rc < sat

-- Finite Type Environment & Fuel-Free Knaster-Tarski Fixpoints

public export
record ForeignMeta where
  constructor MkForeignMeta
  foreignId     : Nat
  hasDrop       : Bool
  isSendForeign : Bool

public export
Eq ForeignMeta where
  a == b = a.foreignId == b.foreignId && a.hasDrop == b.hasDrop && a.isSendForeign == b.isSendForeign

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
  foreigns : List ForeignMeta

public export
emptyTypeEnv : TypeEnv
emptyTypeEnv = MkTypeEnv [] []

public export
lookupSum : Nat -> List SumMeta -> Maybe SumMeta
lookupSum _ [] = Nothing
lookupSum k (s :: ss) = if s.sumId == k then Just s else lookupSum k ss

public export
lookupForeign : Nat -> List ForeignMeta -> Maybe ForeignMeta
lookupForeign _ [] = Nothing
lookupForeign k (f :: fs) = if f.foreignId == k then Just f else lookupForeign k fs

public export
listNth : Nat -> List a -> Maybe a
listNth _ [] = Nothing
listNth Z (x :: _) = Just x
listNth (S k) (_ :: xs) = listNth k xs

||| Lookup the field type list of constructor `cid` of sum `sid`.
public export
lookupCtorFields : TypeEnv -> (sid : Nat) -> (cid : Nat) -> Maybe (List Ty)
lookupCtorFields env sid cid =
  case lookupSum sid env.sums of
    Nothing => Nothing
    Just sm => listNth cid sm.ctors

||| Lookup the type of field `fidx` of constructor `cid` of sum `sid`.
public export
lookupFieldTy : TypeEnv -> (sid : Nat) -> (cid : Nat) -> (fidx : Nat) -> Maybe Ty
lookupFieldTy env sid cid fidx =
  case lookupCtorFields env sid cid of
    Nothing => Nothing
    Just fs => listNth fidx fs

-- Knaster-Tarski finite-lattice fixpoint iteration over `env.sums`.
-- On a finite set of N declared sum types, any monotone operator on `Bool^N`
-- converges in at most N iterations (height of the lattice = N). Zero fuel!

public export
lookupVal : Bool -> Nat -> List (Nat, Bool) -> Bool
lookupVal def _ [] = def
lookupVal def k ((k', v) :: rest) = if k == k' then v else lookupVal def k rest

public export
iterateSums : List SumMeta -> (List (Nat, Bool) -> List (Nat, Bool)) ->
              List (Nat, Bool) -> List (Nat, Bool)
iterateSums [] _ vals = vals
iterateSums (_ :: rest) step vals = iterateSums rest step (step vals)

-- 1. `hasEffectfulDrop`: least fixpoint (starts from all False; cycle without drop = False)

public export
dropStepTy : TypeEnv -> List (Nat, Bool) -> Ty -> Bool
public export
dropStepList : TypeEnv -> List (Nat, Bool) -> List Ty -> Bool

dropStepTy env _ (TForeign fid) =
  case lookupForeign fid env.foreigns of
    Nothing => True
    Just m  => m.hasDrop
dropStepTy _ vals (TSum sid) = lookupVal True sid vals
dropStepTy env vals (TProd xs) = dropStepList env vals xs
dropStepTy env vals (TArray _ a) = dropStepTy env vals a
dropStepTy env vals (TLArray _ a) = dropStepTy env vals a
dropStepTy env vals (TIORef a) = dropStepTy env vals a
dropStepTy env vals (TIOArray a) = dropStepTy env vals a
dropStepTy env vals (TMemo a) = dropStepTy env vals a
dropStepTy _ _ _ = False

dropStepList _ _ [] = False
dropStepList env vals (x :: xs) = dropStepTy env vals x || dropStepList env vals xs

public export
dropFixpoint : TypeEnv -> List (Nat, Bool)
dropFixpoint env =
  let init = map (\sm => (sm.sumId, False)) env.sums
      step : List (Nat, Bool) -> List (Nat, Bool)
      step vals = map (\sm => (sm.sumId, any (dropStepList env vals) sm.ctors)) env.sums
  in iterateSums env.sums step init

||| Exact fuel-free least fixpoint: True iff dropping a value of `ty` can run
||| a foreign destructor.
public export
hasEffectfulDrop : TypeEnv -> Ty -> Bool
hasEffectfulDrop env ty = dropStepTy env (dropFixpoint env) ty

-- 2. `isSendTy`: greatest fixpoint (starts from all True; cycle without !Send = True)

public export
sendStepTy : TypeEnv -> List (Nat, Bool) -> Ty -> Bool
public export
sendStepList : TypeEnv -> List (Nat, Bool) -> List Ty -> Bool

sendStepTy _ _ TBuffer = False
sendStepTy _ _ (TIORef _) = False
sendStepTy _ _ (TIOArray _) = False
sendStepTy _ _ (THolePtr _) = False
sendStepTy _ _ TReuseTok = False
sendStepTy _ _ THandle = False
sendStepTy env _ (TForeign fid) =
  case lookupForeign fid env.foreigns of
    Nothing => False
    Just m  => m.isSendForeign
sendStepTy _ vals (TSum sid) = lookupVal False sid vals
sendStepTy env vals (TProd xs) = sendStepList env vals xs
sendStepTy env vals (TArray _ a) = sendStepTy env vals a
sendStepTy env vals (TLArray _ a) = sendStepTy env vals a
sendStepTy env vals (TMemo a) = sendStepTy env vals a
sendStepTy _ _ _ = True

sendStepList _ _ [] = True
sendStepList env vals (x :: xs) = sendStepTy env vals x && sendStepList env vals xs

public export
sendFixpoint : TypeEnv -> List (Nat, Bool)
sendFixpoint env =
  let init = map (\sm => (sm.sumId, True)) env.sums
      step : List (Nat, Bool) -> List (Nat, Bool)
      step vals = map (\sm => (sm.sumId, all (sendStepList env vals) sm.ctors)) env.sums
  in iterateSums env.sums step init

||| Exact fuel-free greatest fixpoint: True iff `ty` cannot transitively reach
||| shard-local mutable handles or `!Send` foreign types.
||| Undeclared `TSum` IDs default conservatively to `False`.
public export
isSendTy : TypeEnv -> Ty -> Bool
isSendTy env ty = sendStepTy env (sendFixpoint env) ty

-- 3. `coveredPromise`: least fixpoint (starts from all False)

public export
promiseStepTy : TypeEnv -> List (Nat, Bool) -> Ty -> Bool
public export
promiseStepList : TypeEnv -> List (Nat, Bool) -> List Ty -> Bool

promiseStepTy _ vals (TSum sid) = lookupVal True sid vals
promiseStepTy env vals (TProd xs) = promiseStepList env vals xs
promiseStepTy env vals (TArray _ a) = promiseStepTy env vals a
promiseStepTy _ _ (TLArray _ _) = True
promiseStepTy env vals (TMemo a) = promiseStepTy env vals a
promiseStepTy _ _ _ = False

promiseStepList _ _ [] = False
promiseStepList env vals (x :: xs) = promiseStepTy env vals x || promiseStepList env vals xs

public export
promiseFixpoint : TypeEnv -> List (Nat, Bool)
promiseFixpoint env =
  let init = map (\sm => (sm.sumId, False)) env.sums
      step : List (Nat, Bool) -> List (Nat, Bool)
      step vals = map (\sm => (sm.sumId, sm.hasInPlacePromise || any (promiseStepList env vals) sm.ctors)) env.sums
  in iterateSums env.sums step init

||| Exact fuel-free least fixpoint: True iff `ty` or any reachable field carries
||| an in-place uniqueness promise (forbidding `.rodata` static promotion).
||| Undeclared `TSum` IDs default conservatively to `True`.
public export
coveredPromise : TypeEnv -> Ty -> Bool
coveredPromise env ty = promiseStepTy env (promiseFixpoint env) ty
