-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scalar operand classes and the typed guards that refine them.
module UOp.Op.Scalar

import Data.Maybe
import UOp.Control
import UOp.Types

%default total

||| Floating-point types that support hardware scalar arithmetic and IEEE/LLVM
||| float conversions (`half`, `bfloat`, `float`, `double`). Packed 8-bit FP8
||| encodings (`TF8E4M3`, `TF8E5M2`) lower as `i8`/`uchar` storage bits and
||| enter arithmetic via `CastBitcast` or scheduled hardware contractions.
public export
data IsArithFloat : Ty -> Type where
  AFF16  : IsArithFloat TF16
  AFBF16 : IsArithFloat TBF16
  AFF32  : IsArithFloat TF32
  AFF64  : IsArithFloat TF64

public export
decideArithFloat : (t : Ty) -> Maybe (IsArithFloat t)
decideArithFloat TF64  = Just AFF64
decideArithFloat TF32  = Just AFF32
decideArithFloat TF16  = Just AFF16
decideArithFloat TBF16 = Just AFBF16
decideArithFloat _     = Nothing

public export
isArithFloatTy : Ty -> Bool
isArithFloatTy t = isJust (decideArithFloat t)

public export
decBoolTrue : (b : Bool) -> Maybe (b = True)
decBoolTrue True  = Just Refl
decBoolTrue False = Nothing

public export
decBoolFalse : (b : Bool) -> Maybe (b = False)
decBoolFalse False = Just Refl
decBoolFalse True  = Nothing

||| Primitive numeric or boolean scalar elements eligible for SIMD vector ALU
||| (`AluSplat`, `AluExtract`, `AluInsert`, `AluZipLo`, `AluZipHi`) and raw
||| `TBuffer` byte-buffer loads/stores. Excludes linear capabilities (`TReuseTok`,
||| `THolePtr`), nested `TVec`, `TUnit`, `TChar`, and heap types.
public export
data IsPrimScalar : Ty -> Type where
  PSInt   : IsPrimScalar (TInt w s)
  PSFloat : IsArithFloat t -> IsPrimScalar t
  PSBool  : IsPrimScalar TBool

public export
decidePrimScalar : (t : Ty) -> Maybe (IsPrimScalar t)
decidePrimScalar TBool      = Just PSBool
decidePrimScalar (TInt _ _) = Just PSInt
decidePrimScalar TF64       = Just (PSFloat AFF64)
decidePrimScalar TF32       = Just (PSFloat AFF32)
decidePrimScalar TF16       = Just (PSFloat AFF16)
decidePrimScalar TBF16      = Just (PSFloat AFBF16)
decidePrimScalar _          = Nothing

public export
isPrimScalarTy : Ty -> Bool
isPrimScalarTy t = isJust (decidePrimScalar t)

||| Strictly typed guard relation (single source of truth for `Typed` and `Arena.verifyFn`).
||| `GuardFinite` admits every `IsArithFloat` (`TF16`, `TBF16`, `TF32`, `TF64`).
public export
data GuardTyping : GuardKind -> CrashCause -> List Ty -> Ty -> Type where
  GTNonZero  : {auto 0 cOk : GuardCauseOk cause (TInt w s)} ->
               GuardTyping GuardNonZero  cause [TInt w s] (TInt w s)
  GTNonZeroBig : {auto 0 cOk : GuardCauseOk cause TBig} -> GuardTyping GuardNonZero cause [TBig] TBig
  GTInBounds : {auto 0 cOk : GuardCauseOk cause (TInt W64 Signed)} ->
               GuardTyping GuardInBounds cause [TInt W64 Signed, TInt W64 Signed] (TInt W64 Signed)
  GTInRange  : {auto 0 cOk : GuardCauseOk cause (TInt W64 Signed)} ->
               GuardTyping GuardInRange  cause [TInt W64 Signed, TInt W64 Signed, TInt W64 Signed] (TInt W64 Signed)
  GTNonEmpty : {auto 0 cOk : GuardCauseOk cause TStr} ->
               GuardTyping GuardNonEmpty cause [TStr] TStr
  GTFinite   : {auto 0 flt : IsArithFloat t} -> {auto 0 cOk : GuardCauseOk cause t} ->
               GuardTyping GuardFinite   cause [t] t
  GTFitsByte : {auto 0 cOk : GuardCauseOk cause (TInt W64 Signed)} ->
               GuardTyping GuardFitsByte cause [TInt W64 Signed] (TInt W64 Signed)
  GTTag      : {auto 0 cOk : GuardCauseOk cause (TInt W32 Unsigned)} ->
               GuardTyping GuardTag      cause [TInt W32 Unsigned, TInt W32 Unsigned] (TInt W32 Unsigned)

public export
0 guardTypingArity : GuardTyping k cause ts res -> guardArity k = length ts
guardTypingArity GTNonZero  = Refl
guardTypingArity GTNonZeroBig = Refl
guardTypingArity GTInBounds = Refl
guardTypingArity GTInRange  = Refl
guardTypingArity GTNonEmpty = Refl
guardTypingArity GTFinite   = Refl
guardTypingArity GTFitsByte = Refl
guardTypingArity GTTag      = Refl

public export
decideGuardTyping : (k : GuardKind) -> (cause : CrashCause) -> (ts : List Ty) -> (res : Ty) ->
                    Maybe (GuardTyping k cause ts res)
decideGuardTyping GuardNonZero cause [TInt w s] (TInt w' s') =
  case (decEqWidth w w', decEqSignedness s s', decideGuardCauseOk cause (TInt w s)) of
    (Yes Refl, Yes Refl, Just cOk) => Just (GTNonZero {cOk})
    _ => Nothing
decideGuardTyping GuardNonZero cause [TBig] TBig = map (\cOk => GTNonZeroBig {cOk}) (decideGuardCauseOk cause TBig)
decideGuardTyping GuardInBounds cause [TInt W64 Signed, TInt W64 Signed] (TInt W64 Signed) =
  map (\cOk => GTInBounds {cOk}) (decideGuardCauseOk cause (TInt W64 Signed))
decideGuardTyping GuardInRange cause [TInt W64 Signed, TInt W64 Signed, TInt W64 Signed] (TInt W64 Signed) =
  map (\cOk => GTInRange {cOk}) (decideGuardCauseOk cause (TInt W64 Signed))
decideGuardTyping GuardNonEmpty cause [TStr] TStr =
  map (\cOk => GTNonEmpty {cOk}) (decideGuardCauseOk cause TStr)
decideGuardTyping GuardFinite cause [t] res =
  case (decideArithFloat t, decEqTy t res, decideGuardCauseOk cause t) of
    (Just flt, Yes Refl, Just cOk) => Just (GTFinite {flt} {cOk})
    _ => Nothing
decideGuardTyping GuardFitsByte cause [TInt W64 Signed] (TInt W64 Signed) =
  map (\cOk => GTFitsByte {cOk}) (decideGuardCauseOk cause (TInt W64 Signed))
decideGuardTyping GuardTag cause [TInt W32 Unsigned, TInt W32 Unsigned] (TInt W32 Unsigned) =
  map (\cOk => GTTag {cOk}) (decideGuardCauseOk cause (TInt W32 Unsigned))
decideGuardTyping _ _ _ _ = Nothing

public export
guardTyping : (k : GuardKind) -> CrashCause -> (ts : List Ty) -> Ty -> Maybe (GuardView Ty k ts)
guardTyping k cause ts res = do
  _ <- decideGuardTyping k cause ts res
  guardCondition k ts

public export
guardTypesOk : GuardKind -> CrashCause -> List Ty -> Ty -> Bool
guardTypesOk g cause ts t = isJust (decideGuardTyping g cause ts t)
