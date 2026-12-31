-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact instruction literals and source locations shared by both IRs.
module UOp.Literal

import Data.Bits
import UOp.Bits
import UOp.Types

%default total

||| Source location metadata carried on guards and crash sites.
public export
record Loc where
  constructor MkLoc
  file : String
  line : Nat
  col  : Nat

public export
Eq Loc where
  a == b = a.file == b.file && a.line == b.line && a.col == b.col

||| A place somebody can look up, unlike line 0 of a file with no name.
export
knownLoc : Loc -> Maybe Loc
knownLoc l = if l.file /= "" && l.line > 0 then Just l else Nothing

public export
Show Loc where
  show l = l.file ++ ":" ++ show l.line ++ ":" ++ show l.col

||| Exact literal constant payloads for `OpConst`.
||| Floats are stored as raw IEEE-754 `Bits64` so `-0.0` and `+0.0` never alias
||| under hash-consing and `NaN` equality is reflexive. No `CHole` exists here.
public export
data ConstVal : Type where
  CUnit         : ConstVal
  CBool         : Bool -> ConstVal
  CBits         : Width -> Signedness -> Integer -> ConstVal
  CF64          : Bits64 -> ConstVal
  CChar         : Char -> ConstVal
  CBig          : Integer -> ConstVal
  CStr          : String -> ConstVal
  CAtom         : (sumId : Nat) -> (ctorTag : Nat) -> ConstVal
  CFin          : (bound : Bits64) -> (val : Bits64) -> ConstVal

||| Dispatch observes the represented value, including the sign bit.
public export
switchKey : ConstVal -> Maybe Integer
switchKey (CBits w s raw) = Just (interpBits w s raw)
switchKey (CBool b) = Just (if b then 1 else 0)
switchKey (CChar c) = Just (cast (ord c))
switchKey (CFin b v) = if isValidFinBound b && v < b then Just (cast v) else Nothing
switchKey _ = Nothing

public export
nonZeroLiteral : ConstVal -> Bool
nonZeroLiteral (CBits w _ n) = maskBits w n /= 0
nonZeroLiteral _ = False

public export
constTy : ConstVal -> Ty
constTy CUnit           = TUnit
constTy (CBool _)       = TBool
constTy (CBits w s _)   = TInt w s
constTy (CF64 _)        = TF64
constTy (CChar _)       = TChar
constTy (CBig _)        = TBig
constTy (CStr _)        = TStr
constTy (CAtom sid _)   = TSum sid
constTy (CFin b _)      = TFin b

public export
constValid : TypeEnv -> ConstVal -> Bool
constValid tenv (CAtom sid cid) = lookupCtorFields tenv sid cid == Just []
constValid _    (CFin b v)      = isValidFinBound b && v < b
constValid _    _               = True

-- Recipe interning and call reuse must agree even on noncanonical
-- integers and IEEE payloads. A new literal needs an explicit comparison.
compareConst : ConstVal -> ConstVal -> Ordering
compareConst CUnit CUnit = EQ
compareConst CUnit _ = LT
compareConst _ CUnit = GT
compareConst (CBool a) (CBool b) = compare a b
compareConst (CBool _) _ = LT
compareConst _ (CBool _) = GT
compareConst (CBits w s a) (CBits v t b) =
  compare (widthCode w) (widthCode v) <+> compare (signedCode s) (signedCode t)
    <+> compare (maskBits w a) (maskBits v b)
compareConst (CBits {}) _ = LT
compareConst _ (CBits {}) = GT
compareConst (CF64 a) (CF64 b) = compare a b
compareConst (CF64 _) _ = LT
compareConst _ (CF64 _) = GT
compareConst (CChar a) (CChar b) = compare a b
compareConst (CChar _) _ = LT
compareConst _ (CChar _) = GT
compareConst (CBig a) (CBig b) = compare a b
compareConst (CBig _) _ = LT
compareConst _ (CBig _) = GT
compareConst (CStr a) (CStr b) = compare a b
compareConst (CStr _) _ = LT
compareConst _ (CStr _) = GT
compareConst (CAtom s i) (CAtom t j) = compare s t <+> compare i j
compareConst (CAtom {}) _ = LT
compareConst _ (CAtom {}) = GT
compareConst (CFin m a) (CFin n b) = compare m n <+> compare a b

public export
Eq ConstVal where
  a == b = compareConst a b == EQ

public export
Ord ConstVal where
  compare = compareConst

public export
canonicalBits : Width -> Signedness -> Integer -> ConstVal
canonicalBits w s raw = CBits w s (interpBits w s raw)
