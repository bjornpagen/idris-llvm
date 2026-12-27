-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.TT.Primitive

import Core.Name
import public Core.Primitives.Names

import Data.String

import Idris.Pretty.Annotations

import Libraries.Text.PrettyPrint.Prettyprinter

%default total

public export
data Constant
    = I   Int
    | I8  Int8
    | I16 Int16
    | I32 Int32
    | I64 Int64
    | BI  Integer
    | B8  Bits8
    | B16 Bits16
    | B32 Bits32
    | B64 Bits64
    | Str String
    | Ch  Char
    | Db  Double
    | PrT PrimType
    | WorldVal

%name Constant cst

-- Return the primitive type of a constant.
-- For PrT, return Nothing.
export
primType : Constant -> Maybe PrimType
primType (I {})   = Just IntType
primType (I8 {})  = Just Int8Type
primType (I16 {}) = Just Int16Type
primType (I32 {}) = Just Int32Type
primType (I64 {}) = Just Int64Type
primType (BI {})  = Just IntegerType
primType (B8 {})  = Just Bits8Type
primType (B16 {}) = Just Bits16Type
primType (B32 {}) = Just Bits32Type
primType (B64 {}) = Just Bits64Type
primType (Str {}) = Just StringType
primType (Ch {})  = Just CharType
primType (Db {})  = Just DoubleType
primType (PrT {}) = Nothing
primType WorldVal = Just WorldType

||| The primitive type a name in no namespace names: `primTypeKnown`, read
||| back.
export
isConstantType : Name -> Maybe PrimType
isConstantType n = case knownRoot n of
  Just KInt          => Just IntType
  Just KInt8         => Just Int8Type
  Just KInt16        => Just Int16Type
  Just KInt32        => Just Int32Type
  Just KInt64        => Just Int64Type
  Just KInteger      => Just IntegerType
  Just KBits8        => Just Bits8Type
  Just KBits16       => Just Bits16Type
  Just KBits32       => Just Bits32Type
  Just KBits64       => Just Bits64Type
  Just KString       => Just StringType
  Just KChar         => Just CharType
  Just KDouble       => Just DoubleType
  Just KPercentWorld => Just WorldType
  _ => Nothing

export
Show PrimType where
  show t = spelling (primTypeKnown t)

export
Show Constant where
  show (I x) = show x
  show (I8 x) = show x
  show (I16 x) = show x
  show (I32 x) = show x
  show (I64 x) = show x
  show (BI x) = show x
  show (B8 x) = show x
  show (B16 x) = show x
  show (B32 x) = show x
  show (B64 x) = show x
  show (Str x) = show x
  show (Ch x) = show x
  show (Db x) = show x
  show (PrT x) = show x
  show WorldVal = "%MkWorld"

Pretty IdrisSyntax PrimType where
  pretty c = annotate (TCon Nothing) $ pretty0 $ show c

export
Pretty IdrisSyntax Constant where
  pretty (PrT x) = pretty x
  pretty v = annotate (DCon Nothing) $ pretty0 $ show v


-- Whether two constants are one constant: the one comparison a match,
-- definitional equality, coverage and a stored term make of them. It is
-- each type's own `==`, which is its value's identity, but for a double:
-- two doubles are one when they are the same IEEE 754 binary64 bits, which
-- is when they are equal by `==` and so are their reciprocals. Binary64 has
-- one encoding for each number but zero, so two numbers `==` finds equal
-- are one encoding, but for the two zeros, whose reciprocals, by IEEE 754
-- the infinity of each zero's sign, it does not. A match that took -0.0 for
-- 0.0 would prove them equal. A NaN, unequal to itself here, is no constant
-- (`Core.Primitives.number`), and no number's reciprocal is one. Public, so
-- that a proof reads off the comparison.
public export
Eq Constant where
  (I x) == (I y) = x == y
  (I8 x) == (I8 y) = x == y
  (I16 x) == (I16 y) = x == y
  (I32 x) == (I32 y) = x == y
  (I64 x) == (I64 y) = x == y
  (BI x) == (BI y) = x == y
  (B8 x) == (B8 y) = x == y
  (B16 x) == (B16 y) = x == y
  (B32 x) == (B32 y) = x == y
  (B64 x) == (B64 y) = x == y
  (Str x) == (Str y) = x == y
  (Ch x) == (Ch y) = x == y
  (Db x) == (Db y) = x == y && 1.0 / x == 1.0 / y
  (PrT x) == (PrT y) = x == y
  WorldVal == WorldVal = True
  _ == _ = False

export
Ord Constant where
    I x `compare` I y = compare x y
    I8 x `compare` I8 y = compare x y
    I16 x `compare` I16 y = compare x y
    I32 x `compare` I32 y = compare x y
    I64 x `compare` I64 y = compare x y
    BI x `compare` BI y = compare x y
    B8 x `compare` B8 y = compare x y
    B16 x `compare` B16 y = compare x y
    B32 x `compare` B32 y = compare x y
    B64 x `compare` B64 y = compare x y
    Str x `compare` Str y = compare x y
    Ch x `compare` Ch y = compare x y
    Db x `compare` Db y = if x == y then compare (1.0 / x) (1.0 / y) else compare x y
    PrT x `compare` PrT y = compare x y
    compare x y = compare (tag x) (tag y)
      where
        tag : Constant -> Int
        tag (I _) = 0
        tag (I8 _) = 1
        tag (I16 _) = 2
        tag (I32 _) = 3
        tag (I64 _) = 4
        tag (BI _) = 5
        tag (B8 _) = 6
        tag (B16 _) = 7
        tag (B32 _) = 8
        tag (B64 _) = 9
        tag (Str _) = 10
        tag (Ch _) = 11
        tag (Db _) = 12
        tag (PrT _) = 13
        tag WorldVal = 14

||| Precision of integral types.
public export
data Precision = P Int | Unlimited

%name Precision prec

export
Eq Precision where
  (P m) == (P n)         = m == n
  Unlimited == Unlimited = True
  _         == _         = False

export
Ord Precision where
  compare (P m) (P n)         = compare m n
  compare Unlimited Unlimited = EQ
  compare Unlimited _         = GT
  compare _         Unlimited = LT

primOpName : Bool -> PrimFn arity -> String
primOpName s (Add ty)       = if s then "+" else "+" ++ show ty
primOpName s (Sub ty)       = if s then "-" else "-" ++ show ty
primOpName s (Mul ty)       = if s then "*" else "*" ++ show ty
primOpName s (Div ty)       = if s then "div" else "/" ++ show ty
primOpName s (Mod ty)       = if s then "mod" else "%" ++ show ty
primOpName s (Neg ty)       = if s then "-" else "neg " ++ show ty
primOpName s (ShiftL ty)    = if s then "shiftl" else "shl " ++ show ty
primOpName s (ShiftR ty)    = if s then "shiftr" else "shr " ++ show ty
primOpName s (BAnd ty)      = if s then "&&" else "and " ++ show ty
primOpName s (BOr ty)       = if s then "||" else "or " ++ show ty
primOpName s (BXOr ty)      = if s then "xor" else "xor " ++ show ty
primOpName s (LT ty)        = if s then "<" else "<" ++ show ty
primOpName s (LTE ty)       = if s then "<=" else "<=" ++ show ty
primOpName s (EQ ty)        = if s then "==" else "==" ++ show ty
primOpName s (GTE ty)       = if s then ">=" else ">=" ++ show ty
primOpName s (GT ty)        = if s then ">" else ">" ++ show ty
primOpName s StrLength      = if s then "length" else "op_strlen"
primOpName s StrHead        = if s then "head" else "op_strhead"
primOpName s StrTail        = if s then "tail" else "op_strtail"
primOpName _ StrIndex       = "op_strindex"
primOpName s StrCons        = if s then "::" else "op_strcons"
primOpName _ StrAppend      = "++"
primOpName s StrReverse     = if s then "reverse" else "op_strrev"
primOpName _ StrSubstr      = "op_strsubstr"
primOpName s DoubleExp      = if s then "exp" else "op_doubleExp"
primOpName s DoubleLog      = if s then "log" else "op_doubleLog"
primOpName s DoublePow      = if s then "pow" else "op_doublePow"
primOpName s DoubleSin      = if s then "sin" else "op_doubleSin"
primOpName s DoubleCos      = if s then "cos" else "op_doubleCos"
primOpName s DoubleTan      = if s then "tan" else "op_doubleTan"
primOpName s DoubleASin     = if s then "asin" else "op_doubleASin"
primOpName s DoubleACos     = if s then "acos" else "op_doubleACos"
primOpName s DoubleATan     = if s then "atan" else "op_doubleATan"
primOpName s DoubleSqrt     = if s then "sqrt" else "op_doubleSqrt"
primOpName s DoubleFloor    = if s then "floor" else "op_doubleFloor"
primOpName s DoubleCeiling  = if s then "ceiling" else "op_doubleCeiling"
primOpName _ (Cast x y)     = "cast-" ++ show x ++ "-" ++ show y
primOpName _ BelieveMe      = "believe_me"
primOpName _ Crash          = "crash"

export
Show (PrimFn arity) where
  show = primOpName False

export
[Sugared] Show (PrimFn arity) where
  show = primOpName True
