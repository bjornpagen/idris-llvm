-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
||| The primitives' vocabulary, which needs nothing but the names: the
||| primitive types, the operations (`PrimFn`, by arity), and the table of
||| every primitive Idris has, each operation at each type it has paired
||| with its name, the one place the two are paired. The evaluator
||| (Core.Primitives) gives each its type and its meaning; the tests'
||| runner reads the names (harness/Prims.idr), and so does any reader of a
||| primitive that has no use for the rest of the checker.
module Core.Primitives.Names

import public Core.Name.Known

import Decidable.Equality

%default total

public export
data PrimType
    = IntType
    | Int8Type
    | Int16Type
    | Int32Type
    | Int64Type
    | IntegerType
    | Bits8Type
    | Bits16Type
    | Bits32Type
    | Bits64Type
    | StringType
    | CharType
    | DoubleType
    | WorldType

%name PrimType pty

export
primTypeEq : (x, y : PrimType) -> Maybe (x = y)
primTypeEq IntType IntType = Just Refl
primTypeEq Int8Type Int8Type = Just Refl
primTypeEq Int16Type Int16Type = Just Refl
primTypeEq Int32Type Int32Type = Just Refl
primTypeEq Int64Type Int64Type = Just Refl
primTypeEq IntegerType IntegerType = Just Refl
primTypeEq StringType StringType = Just Refl
primTypeEq CharType CharType = Just Refl
primTypeEq DoubleType DoubleType = Just Refl
primTypeEq WorldType WorldType = Just Refl
primTypeEq _ _ = Nothing

||| The identifier a primitive type is named by (`isConstantType` reads it
||| back), whose spelling is the type's printed form.
export
primTypeKnown : PrimType -> Known
primTypeKnown IntType = KInt
primTypeKnown Int8Type = KInt8
primTypeKnown Int16Type = KInt16
primTypeKnown Int32Type = KInt32
primTypeKnown Int64Type = KInt64
primTypeKnown IntegerType = KInteger
primTypeKnown Bits8Type = KBits8
primTypeKnown Bits16Type = KBits16
primTypeKnown Bits32Type = KBits32
primTypeKnown Bits64Type = KBits64
primTypeKnown StringType = KString
primTypeKnown CharType = KChar
primTypeKnown DoubleType = KDouble
primTypeKnown WorldType = KPercentWorld

public export
Eq PrimType where
  IntType == IntType = True
  Int8Type == Int8Type = True
  Int16Type == Int16Type = True
  Int32Type == Int32Type = True
  Int64Type == Int64Type = True
  IntegerType == IntegerType = True
  Bits8Type == Bits8Type = True
  Bits16Type == Bits16Type = True
  Bits32Type == Bits32Type = True
  Bits64Type == Bits64Type = True
  StringType == StringType = True
  CharType == CharType = True
  DoubleType == DoubleType = True
  WorldType == WorldType = True
  _ == _ = False

export
Ord PrimType where
  compare = compare `on` tag
    where
      tag : PrimType -> Int
      tag IntType     = 1
      tag Int8Type    = 2
      tag Int16Type   = 3
      tag Int32Type   = 4
      tag Int64Type   = 5
      tag IntegerType = 6
      tag Bits8Type   = 7
      tag Bits16Type  = 8
      tag Bits32Type  = 9
      tag Bits64Type  = 10
      tag StringType  = 11
      tag CharType    = 12
      tag DoubleType  = 13
      tag WorldType   = 14

-- All the internal operators, parameterised by their arity
public export
data PrimFn : Nat -> Type where
     Add : (ty : PrimType) -> PrimFn 2
     Sub : (ty : PrimType) -> PrimFn 2
     Mul : (ty : PrimType) -> PrimFn 2
     Div : (ty : PrimType) -> PrimFn 2
     Mod : (ty : PrimType) -> PrimFn 2
     Neg : (ty : PrimType) -> PrimFn 1
     ShiftL : (ty : PrimType) -> PrimFn 2
     ShiftR : (ty : PrimType) -> PrimFn 2

     BAnd : (ty : PrimType) -> PrimFn 2
     BOr : (ty : PrimType) -> PrimFn 2
     BXOr : (ty : PrimType) -> PrimFn 2

     LT  : (ty : PrimType) -> PrimFn 2
     LTE : (ty : PrimType) -> PrimFn 2
     EQ  : (ty : PrimType) -> PrimFn 2
     GTE : (ty : PrimType) -> PrimFn 2
     GT  : (ty : PrimType) -> PrimFn 2

     StrLength : PrimFn 1
     StrHead : PrimFn 1
     StrTail : PrimFn 1
     StrIndex : PrimFn 2
     StrCons : PrimFn 2
     StrAppend : PrimFn 2
     StrReverse : PrimFn 1
     StrSubstr : PrimFn 3

     DoubleExp : PrimFn 1
     DoubleLog : PrimFn 1
     DoublePow : PrimFn 2
     DoubleSin : PrimFn 1
     DoubleCos : PrimFn 1
     DoubleTan : PrimFn 1
     DoubleASin : PrimFn 1
     DoubleACos : PrimFn 1
     DoubleATan : PrimFn 1
     DoubleSqrt : PrimFn 1
     DoubleFloor : PrimFn 1
     DoubleCeiling : PrimFn 1

     Cast : PrimType -> PrimType -> PrimFn 1
     BelieveMe : PrimFn 3
     Crash : PrimFn 2

%name PrimFn f

||| Two operations of one arity are one: the same operation at the same
||| types.
public export
Eq (PrimFn arity) where
  Add a == Add b = a == b
  Sub a == Sub b = a == b
  Mul a == Mul b = a == b
  Div a == Div b = a == b
  Mod a == Mod b = a == b
  Neg a == Neg b = a == b
  ShiftL a == ShiftL b = a == b
  ShiftR a == ShiftR b = a == b
  BAnd a == BAnd b = a == b
  BOr a == BOr b = a == b
  BXOr a == BXOr b = a == b
  LT a == LT b = a == b
  LTE a == LTE b = a == b
  EQ a == EQ b = a == b
  GTE a == GTE b = a == b
  GT a == GT b = a == b
  StrLength == StrLength = True
  StrHead == StrHead = True
  StrTail == StrTail = True
  StrIndex == StrIndex = True
  StrCons == StrCons = True
  StrAppend == StrAppend = True
  StrReverse == StrReverse = True
  StrSubstr == StrSubstr = True
  DoubleExp == DoubleExp = True
  DoubleLog == DoubleLog = True
  DoublePow == DoublePow = True
  DoubleSin == DoubleSin = True
  DoubleCos == DoubleCos = True
  DoubleTan == DoubleTan = True
  DoubleASin == DoubleASin = True
  DoubleACos == DoubleACos = True
  DoubleATan == DoubleATan = True
  DoubleSqrt == DoubleSqrt = True
  DoubleFloor == DoubleFloor = True
  DoubleCeiling == DoubleCeiling = True
  Cast a b == Cast c d = a == c && b == d
  BelieveMe == BelieveMe = True
  Crash == Crash = True
  _ == _ = False

||| A primitive Idris has: its operation, of its arity, and its name.
public export
record NamedPrim where
  constructor MkNamedPrim
  {arity : Nat}
  fn : PrimFn arity
  called : Known

-- The primitives of one operation, one at each type it has, each with its
-- name.
typed : {arity : Nat} -> (PrimType -> PrimFn arity) -> List (PrimType, Known) -> List NamedPrim
typed op = map (\(t, k) => MkNamedPrim (op t) k)

-- The casts, each from one type to another, with its name.
casts : List (PrimType, PrimType, Known) -> List NamedPrim
casts = map (\(from, to, k) => MkNamedPrim (Cast from to) k)

||| Every primitive, each once, with its name, in the order the context is
||| given them (Core.InitPrimitives). Which operation is at which type is
||| irregular (no `mod`, shift or bitwise operation at `Double`, no
||| arithmetic at `String` or `Char`, no cast from a type to itself, from
||| `String` or `Double` to `Char`, or from `Char` to `Double`), so the
||| primitives are a table, and a name is known only for a primitive in it.
export
primitiveNames : List NamedPrim
primitiveNames =
    typed Add
      [ (IntType, Kprim__add_Int)
      , (Int8Type, Kprim__add_Int8)
      , (Int16Type, Kprim__add_Int16)
      , (Int32Type, Kprim__add_Int32)
      , (Int64Type, Kprim__add_Int64)
      , (IntegerType, Kprim__add_Integer)
      , (Bits8Type, Kprim__add_Bits8)
      , (Bits16Type, Kprim__add_Bits16)
      , (Bits32Type, Kprim__add_Bits32)
      , (Bits64Type, Kprim__add_Bits64)
      , (DoubleType, Kprim__add_Double)
      ] ++

    typed Sub
      [ (IntType, Kprim__sub_Int)
      , (Int8Type, Kprim__sub_Int8)
      , (Int16Type, Kprim__sub_Int16)
      , (Int32Type, Kprim__sub_Int32)
      , (Int64Type, Kprim__sub_Int64)
      , (IntegerType, Kprim__sub_Integer)
      , (Bits8Type, Kprim__sub_Bits8)
      , (Bits16Type, Kprim__sub_Bits16)
      , (Bits32Type, Kprim__sub_Bits32)
      , (Bits64Type, Kprim__sub_Bits64)
      , (DoubleType, Kprim__sub_Double)
      ] ++

    typed Mul
      [ (IntType, Kprim__mul_Int)
      , (Int8Type, Kprim__mul_Int8)
      , (Int16Type, Kprim__mul_Int16)
      , (Int32Type, Kprim__mul_Int32)
      , (Int64Type, Kprim__mul_Int64)
      , (IntegerType, Kprim__mul_Integer)
      , (Bits8Type, Kprim__mul_Bits8)
      , (Bits16Type, Kprim__mul_Bits16)
      , (Bits32Type, Kprim__mul_Bits32)
      , (Bits64Type, Kprim__mul_Bits64)
      , (DoubleType, Kprim__mul_Double)
      ] ++

    typed Neg
      [ (IntType, Kprim__negate_Int)
      , (Int8Type, Kprim__negate_Int8)
      , (Int16Type, Kprim__negate_Int16)
      , (Int32Type, Kprim__negate_Int32)
      , (Int64Type, Kprim__negate_Int64)
      , (IntegerType, Kprim__negate_Integer)
      , (Bits8Type, Kprim__negate_Bits8)
      , (Bits16Type, Kprim__negate_Bits16)
      , (Bits32Type, Kprim__negate_Bits32)
      , (Bits64Type, Kprim__negate_Bits64)
      , (DoubleType, Kprim__negate_Double)
      ] ++

    typed Div
      [ (IntType, Kprim__div_Int)
      , (Int8Type, Kprim__div_Int8)
      , (Int16Type, Kprim__div_Int16)
      , (Int32Type, Kprim__div_Int32)
      , (Int64Type, Kprim__div_Int64)
      , (IntegerType, Kprim__div_Integer)
      , (Bits8Type, Kprim__div_Bits8)
      , (Bits16Type, Kprim__div_Bits16)
      , (Bits32Type, Kprim__div_Bits32)
      , (Bits64Type, Kprim__div_Bits64)
      , (DoubleType, Kprim__div_Double)
      ] ++

    typed Mod
      [ (IntType, Kprim__mod_Int)
      , (Int8Type, Kprim__mod_Int8)
      , (Int16Type, Kprim__mod_Int16)
      , (Int32Type, Kprim__mod_Int32)
      , (Int64Type, Kprim__mod_Int64)
      , (IntegerType, Kprim__mod_Integer)
      , (Bits8Type, Kprim__mod_Bits8)
      , (Bits16Type, Kprim__mod_Bits16)
      , (Bits32Type, Kprim__mod_Bits32)
      , (Bits64Type, Kprim__mod_Bits64)
      ] ++

    typed ShiftL
      [ (IntType, Kprim__shl_Int)
      , (Int8Type, Kprim__shl_Int8)
      , (Int16Type, Kprim__shl_Int16)
      , (Int32Type, Kprim__shl_Int32)
      , (Int64Type, Kprim__shl_Int64)
      , (IntegerType, Kprim__shl_Integer)
      , (Bits8Type, Kprim__shl_Bits8)
      , (Bits16Type, Kprim__shl_Bits16)
      , (Bits32Type, Kprim__shl_Bits32)
      , (Bits64Type, Kprim__shl_Bits64)
      ] ++

    typed ShiftR
      [ (IntType, Kprim__shr_Int)
      , (Int8Type, Kprim__shr_Int8)
      , (Int16Type, Kprim__shr_Int16)
      , (Int32Type, Kprim__shr_Int32)
      , (Int64Type, Kprim__shr_Int64)
      , (IntegerType, Kprim__shr_Integer)
      , (Bits8Type, Kprim__shr_Bits8)
      , (Bits16Type, Kprim__shr_Bits16)
      , (Bits32Type, Kprim__shr_Bits32)
      , (Bits64Type, Kprim__shr_Bits64)
      ] ++

    typed BAnd
      [ (IntType, Kprim__and_Int)
      , (Int8Type, Kprim__and_Int8)
      , (Int16Type, Kprim__and_Int16)
      , (Int32Type, Kprim__and_Int32)
      , (Int64Type, Kprim__and_Int64)
      , (IntegerType, Kprim__and_Integer)
      , (Bits8Type, Kprim__and_Bits8)
      , (Bits16Type, Kprim__and_Bits16)
      , (Bits32Type, Kprim__and_Bits32)
      , (Bits64Type, Kprim__and_Bits64)
      ] ++

    typed BOr
      [ (IntType, Kprim__or_Int)
      , (Int8Type, Kprim__or_Int8)
      , (Int16Type, Kprim__or_Int16)
      , (Int32Type, Kprim__or_Int32)
      , (Int64Type, Kprim__or_Int64)
      , (IntegerType, Kprim__or_Integer)
      , (Bits8Type, Kprim__or_Bits8)
      , (Bits16Type, Kprim__or_Bits16)
      , (Bits32Type, Kprim__or_Bits32)
      , (Bits64Type, Kprim__or_Bits64)
      ] ++

    typed BXOr
      [ (IntType, Kprim__xor_Int)
      , (Int8Type, Kprim__xor_Int8)
      , (Int16Type, Kprim__xor_Int16)
      , (Int32Type, Kprim__xor_Int32)
      , (Int64Type, Kprim__xor_Int64)
      , (IntegerType, Kprim__xor_Integer)
      , (Bits8Type, Kprim__xor_Bits8)
      , (Bits16Type, Kprim__xor_Bits16)
      , (Bits32Type, Kprim__xor_Bits32)
      , (Bits64Type, Kprim__xor_Bits64)
      ] ++

    typed LT
      [ (IntType, Kprim__lt_Int)
      , (Int8Type, Kprim__lt_Int8)
      , (Int16Type, Kprim__lt_Int16)
      , (Int32Type, Kprim__lt_Int32)
      , (Int64Type, Kprim__lt_Int64)
      , (IntegerType, Kprim__lt_Integer)
      , (Bits8Type, Kprim__lt_Bits8)
      , (Bits16Type, Kprim__lt_Bits16)
      , (Bits32Type, Kprim__lt_Bits32)
      , (Bits64Type, Kprim__lt_Bits64)
      , (DoubleType, Kprim__lt_Double)
      , (StringType, Kprim__lt_String)
      , (CharType, Kprim__lt_Char)
      ] ++

    typed LTE
      [ (IntType, Kprim__lte_Int)
      , (Int8Type, Kprim__lte_Int8)
      , (Int16Type, Kprim__lte_Int16)
      , (Int32Type, Kprim__lte_Int32)
      , (Int64Type, Kprim__lte_Int64)
      , (IntegerType, Kprim__lte_Integer)
      , (Bits8Type, Kprim__lte_Bits8)
      , (Bits16Type, Kprim__lte_Bits16)
      , (Bits32Type, Kprim__lte_Bits32)
      , (Bits64Type, Kprim__lte_Bits64)
      , (DoubleType, Kprim__lte_Double)
      , (StringType, Kprim__lte_String)
      , (CharType, Kprim__lte_Char)
      ] ++

    typed EQ
      [ (IntType, Kprim__eq_Int)
      , (Int8Type, Kprim__eq_Int8)
      , (Int16Type, Kprim__eq_Int16)
      , (Int32Type, Kprim__eq_Int32)
      , (Int64Type, Kprim__eq_Int64)
      , (IntegerType, Kprim__eq_Integer)
      , (Bits8Type, Kprim__eq_Bits8)
      , (Bits16Type, Kprim__eq_Bits16)
      , (Bits32Type, Kprim__eq_Bits32)
      , (Bits64Type, Kprim__eq_Bits64)
      , (DoubleType, Kprim__eq_Double)
      , (StringType, Kprim__eq_String)
      , (CharType, Kprim__eq_Char)
      ] ++

    typed GTE
      [ (IntType, Kprim__gte_Int)
      , (Int8Type, Kprim__gte_Int8)
      , (Int16Type, Kprim__gte_Int16)
      , (Int32Type, Kprim__gte_Int32)
      , (Int64Type, Kprim__gte_Int64)
      , (IntegerType, Kprim__gte_Integer)
      , (Bits8Type, Kprim__gte_Bits8)
      , (Bits16Type, Kprim__gte_Bits16)
      , (Bits32Type, Kprim__gte_Bits32)
      , (Bits64Type, Kprim__gte_Bits64)
      , (DoubleType, Kprim__gte_Double)
      , (StringType, Kprim__gte_String)
      , (CharType, Kprim__gte_Char)
      ] ++

    typed GT
      [ (IntType, Kprim__gt_Int)
      , (Int8Type, Kprim__gt_Int8)
      , (Int16Type, Kprim__gt_Int16)
      , (Int32Type, Kprim__gt_Int32)
      , (Int64Type, Kprim__gt_Int64)
      , (IntegerType, Kprim__gt_Integer)
      , (Bits8Type, Kprim__gt_Bits8)
      , (Bits16Type, Kprim__gt_Bits16)
      , (Bits32Type, Kprim__gt_Bits32)
      , (Bits64Type, Kprim__gt_Bits64)
      , (DoubleType, Kprim__gt_Double)
      , (StringType, Kprim__gt_String)
      , (CharType, Kprim__gt_Char)
      ] ++

    [ MkNamedPrim StrLength Kprim__strLength
    , MkNamedPrim StrHead Kprim__strHead
    , MkNamedPrim StrTail Kprim__strTail
    , MkNamedPrim StrIndex Kprim__strIndex
    , MkNamedPrim StrCons Kprim__strCons
    , MkNamedPrim StrAppend Kprim__strAppend
    , MkNamedPrim StrReverse Kprim__strReverse
    , MkNamedPrim StrSubstr Kprim__strSubstr
    , MkNamedPrim BelieveMe Kprim__believe_me
    , MkNamedPrim Crash Kprim__crash
    , MkNamedPrim DoubleExp Kprim__doubleExp
    , MkNamedPrim DoubleLog Kprim__doubleLog
    , MkNamedPrim DoublePow Kprim__doublePow
    , MkNamedPrim DoubleSin Kprim__doubleSin
    , MkNamedPrim DoubleCos Kprim__doubleCos
    , MkNamedPrim DoubleTan Kprim__doubleTan
    , MkNamedPrim DoubleASin Kprim__doubleASin
    , MkNamedPrim DoubleACos Kprim__doubleACos
    , MkNamedPrim DoubleATan Kprim__doubleATan
    , MkNamedPrim DoubleSqrt Kprim__doubleSqrt
    , MkNamedPrim DoubleFloor Kprim__doubleFloor
    , MkNamedPrim DoubleCeiling Kprim__doubleCeiling
    ] ++

    casts
      [ (IntType, Int8Type, Kprim__cast_IntInt8)
      , (IntType, Int16Type, Kprim__cast_IntInt16)
      , (IntType, Int32Type, Kprim__cast_IntInt32)
      , (IntType, Int64Type, Kprim__cast_IntInt64)
      , (IntType, IntegerType, Kprim__cast_IntInteger)
      , (IntType, Bits8Type, Kprim__cast_IntBits8)
      , (IntType, Bits16Type, Kprim__cast_IntBits16)
      , (IntType, Bits32Type, Kprim__cast_IntBits32)
      , (IntType, Bits64Type, Kprim__cast_IntBits64)
      , (IntType, DoubleType, Kprim__cast_IntDouble)
      , (IntType, StringType, Kprim__cast_IntString)
      , (IntType, CharType, Kprim__cast_IntChar)
      , (Int8Type, IntType, Kprim__cast_Int8Int)
      , (Int8Type, Int16Type, Kprim__cast_Int8Int16)
      , (Int8Type, Int32Type, Kprim__cast_Int8Int32)
      , (Int8Type, Int64Type, Kprim__cast_Int8Int64)
      , (Int8Type, IntegerType, Kprim__cast_Int8Integer)
      , (Int8Type, Bits8Type, Kprim__cast_Int8Bits8)
      , (Int8Type, Bits16Type, Kprim__cast_Int8Bits16)
      , (Int8Type, Bits32Type, Kprim__cast_Int8Bits32)
      , (Int8Type, Bits64Type, Kprim__cast_Int8Bits64)
      , (Int8Type, DoubleType, Kprim__cast_Int8Double)
      , (Int8Type, StringType, Kprim__cast_Int8String)
      , (Int8Type, CharType, Kprim__cast_Int8Char)
      , (Int16Type, IntType, Kprim__cast_Int16Int)
      , (Int16Type, Int8Type, Kprim__cast_Int16Int8)
      , (Int16Type, Int32Type, Kprim__cast_Int16Int32)
      , (Int16Type, Int64Type, Kprim__cast_Int16Int64)
      , (Int16Type, IntegerType, Kprim__cast_Int16Integer)
      , (Int16Type, Bits8Type, Kprim__cast_Int16Bits8)
      , (Int16Type, Bits16Type, Kprim__cast_Int16Bits16)
      , (Int16Type, Bits32Type, Kprim__cast_Int16Bits32)
      , (Int16Type, Bits64Type, Kprim__cast_Int16Bits64)
      , (Int16Type, DoubleType, Kprim__cast_Int16Double)
      , (Int16Type, StringType, Kprim__cast_Int16String)
      , (Int16Type, CharType, Kprim__cast_Int16Char)
      , (Int32Type, IntType, Kprim__cast_Int32Int)
      , (Int32Type, Int8Type, Kprim__cast_Int32Int8)
      , (Int32Type, Int16Type, Kprim__cast_Int32Int16)
      , (Int32Type, Int64Type, Kprim__cast_Int32Int64)
      , (Int32Type, IntegerType, Kprim__cast_Int32Integer)
      , (Int32Type, Bits8Type, Kprim__cast_Int32Bits8)
      , (Int32Type, Bits16Type, Kprim__cast_Int32Bits16)
      , (Int32Type, Bits32Type, Kprim__cast_Int32Bits32)
      , (Int32Type, Bits64Type, Kprim__cast_Int32Bits64)
      , (Int32Type, DoubleType, Kprim__cast_Int32Double)
      , (Int32Type, StringType, Kprim__cast_Int32String)
      , (Int32Type, CharType, Kprim__cast_Int32Char)
      , (Int64Type, IntType, Kprim__cast_Int64Int)
      , (Int64Type, Int8Type, Kprim__cast_Int64Int8)
      , (Int64Type, Int16Type, Kprim__cast_Int64Int16)
      , (Int64Type, Int32Type, Kprim__cast_Int64Int32)
      , (Int64Type, IntegerType, Kprim__cast_Int64Integer)
      , (Int64Type, Bits8Type, Kprim__cast_Int64Bits8)
      , (Int64Type, Bits16Type, Kprim__cast_Int64Bits16)
      , (Int64Type, Bits32Type, Kprim__cast_Int64Bits32)
      , (Int64Type, Bits64Type, Kprim__cast_Int64Bits64)
      , (Int64Type, DoubleType, Kprim__cast_Int64Double)
      , (Int64Type, StringType, Kprim__cast_Int64String)
      , (Int64Type, CharType, Kprim__cast_Int64Char)
      , (IntegerType, IntType, Kprim__cast_IntegerInt)
      , (IntegerType, Int8Type, Kprim__cast_IntegerInt8)
      , (IntegerType, Int16Type, Kprim__cast_IntegerInt16)
      , (IntegerType, Int32Type, Kprim__cast_IntegerInt32)
      , (IntegerType, Int64Type, Kprim__cast_IntegerInt64)
      , (IntegerType, Bits8Type, Kprim__cast_IntegerBits8)
      , (IntegerType, Bits16Type, Kprim__cast_IntegerBits16)
      , (IntegerType, Bits32Type, Kprim__cast_IntegerBits32)
      , (IntegerType, Bits64Type, Kprim__cast_IntegerBits64)
      , (IntegerType, DoubleType, Kprim__cast_IntegerDouble)
      , (IntegerType, StringType, Kprim__cast_IntegerString)
      , (IntegerType, CharType, Kprim__cast_IntegerChar)
      , (Bits8Type, IntType, Kprim__cast_Bits8Int)
      , (Bits8Type, Int8Type, Kprim__cast_Bits8Int8)
      , (Bits8Type, Int16Type, Kprim__cast_Bits8Int16)
      , (Bits8Type, Int32Type, Kprim__cast_Bits8Int32)
      , (Bits8Type, Int64Type, Kprim__cast_Bits8Int64)
      , (Bits8Type, IntegerType, Kprim__cast_Bits8Integer)
      , (Bits8Type, Bits16Type, Kprim__cast_Bits8Bits16)
      , (Bits8Type, Bits32Type, Kprim__cast_Bits8Bits32)
      , (Bits8Type, Bits64Type, Kprim__cast_Bits8Bits64)
      , (Bits8Type, DoubleType, Kprim__cast_Bits8Double)
      , (Bits8Type, StringType, Kprim__cast_Bits8String)
      , (Bits8Type, CharType, Kprim__cast_Bits8Char)
      , (Bits16Type, IntType, Kprim__cast_Bits16Int)
      , (Bits16Type, Int8Type, Kprim__cast_Bits16Int8)
      , (Bits16Type, Int16Type, Kprim__cast_Bits16Int16)
      , (Bits16Type, Int32Type, Kprim__cast_Bits16Int32)
      , (Bits16Type, Int64Type, Kprim__cast_Bits16Int64)
      , (Bits16Type, IntegerType, Kprim__cast_Bits16Integer)
      , (Bits16Type, Bits8Type, Kprim__cast_Bits16Bits8)
      , (Bits16Type, Bits32Type, Kprim__cast_Bits16Bits32)
      , (Bits16Type, Bits64Type, Kprim__cast_Bits16Bits64)
      , (Bits16Type, DoubleType, Kprim__cast_Bits16Double)
      , (Bits16Type, StringType, Kprim__cast_Bits16String)
      , (Bits16Type, CharType, Kprim__cast_Bits16Char)
      , (Bits32Type, IntType, Kprim__cast_Bits32Int)
      , (Bits32Type, Int8Type, Kprim__cast_Bits32Int8)
      , (Bits32Type, Int16Type, Kprim__cast_Bits32Int16)
      , (Bits32Type, Int32Type, Kprim__cast_Bits32Int32)
      , (Bits32Type, Int64Type, Kprim__cast_Bits32Int64)
      , (Bits32Type, IntegerType, Kprim__cast_Bits32Integer)
      , (Bits32Type, Bits8Type, Kprim__cast_Bits32Bits8)
      , (Bits32Type, Bits16Type, Kprim__cast_Bits32Bits16)
      , (Bits32Type, Bits64Type, Kprim__cast_Bits32Bits64)
      , (Bits32Type, DoubleType, Kprim__cast_Bits32Double)
      , (Bits32Type, StringType, Kprim__cast_Bits32String)
      , (Bits32Type, CharType, Kprim__cast_Bits32Char)
      , (Bits64Type, IntType, Kprim__cast_Bits64Int)
      , (Bits64Type, Int8Type, Kprim__cast_Bits64Int8)
      , (Bits64Type, Int16Type, Kprim__cast_Bits64Int16)
      , (Bits64Type, Int32Type, Kprim__cast_Bits64Int32)
      , (Bits64Type, Int64Type, Kprim__cast_Bits64Int64)
      , (Bits64Type, IntegerType, Kprim__cast_Bits64Integer)
      , (Bits64Type, Bits8Type, Kprim__cast_Bits64Bits8)
      , (Bits64Type, Bits16Type, Kprim__cast_Bits64Bits16)
      , (Bits64Type, Bits32Type, Kprim__cast_Bits64Bits32)
      , (Bits64Type, DoubleType, Kprim__cast_Bits64Double)
      , (Bits64Type, StringType, Kprim__cast_Bits64String)
      , (Bits64Type, CharType, Kprim__cast_Bits64Char)
      , (DoubleType, IntType, Kprim__cast_DoubleInt)
      , (DoubleType, Int8Type, Kprim__cast_DoubleInt8)
      , (DoubleType, Int16Type, Kprim__cast_DoubleInt16)
      , (DoubleType, Int32Type, Kprim__cast_DoubleInt32)
      , (DoubleType, Int64Type, Kprim__cast_DoubleInt64)
      , (DoubleType, IntegerType, Kprim__cast_DoubleInteger)
      , (DoubleType, Bits8Type, Kprim__cast_DoubleBits8)
      , (DoubleType, Bits16Type, Kprim__cast_DoubleBits16)
      , (DoubleType, Bits32Type, Kprim__cast_DoubleBits32)
      , (DoubleType, Bits64Type, Kprim__cast_DoubleBits64)
      , (DoubleType, StringType, Kprim__cast_DoubleString)
      , (StringType, IntType, Kprim__cast_StringInt)
      , (StringType, Int8Type, Kprim__cast_StringInt8)
      , (StringType, Int16Type, Kprim__cast_StringInt16)
      , (StringType, Int32Type, Kprim__cast_StringInt32)
      , (StringType, Int64Type, Kprim__cast_StringInt64)
      , (StringType, IntegerType, Kprim__cast_StringInteger)
      , (StringType, Bits8Type, Kprim__cast_StringBits8)
      , (StringType, Bits16Type, Kprim__cast_StringBits16)
      , (StringType, Bits32Type, Kprim__cast_StringBits32)
      , (StringType, Bits64Type, Kprim__cast_StringBits64)
      , (StringType, DoubleType, Kprim__cast_StringDouble)
      , (CharType, IntType, Kprim__cast_CharInt)
      , (CharType, Int8Type, Kprim__cast_CharInt8)
      , (CharType, Int16Type, Kprim__cast_CharInt16)
      , (CharType, Int32Type, Kprim__cast_CharInt32)
      , (CharType, Int64Type, Kprim__cast_CharInt64)
      , (CharType, IntegerType, Kprim__cast_CharInteger)
      , (CharType, Bits8Type, Kprim__cast_CharBits8)
      , (CharType, Bits16Type, Kprim__cast_CharBits16)
      , (CharType, Bits32Type, Kprim__cast_CharBits32)
      , (CharType, Bits64Type, Kprim__cast_CharBits64)
      , (CharType, StringType, Kprim__cast_CharString)
      ]

||| The name of an operation, if Idris has it: its entry in the table.
export
primName : {arity : Nat} -> PrimFn arity -> Maybe Known
primName f = go primitiveNames
  where
    go : List NamedPrim -> Maybe Known
    go [] = Nothing
    go (MkNamedPrim {arity = a} g k :: rest) = case decEq arity a of
      Yes Refl => if f == g then Just k else go rest
      No _ => go rest
