-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Primitives

import Core.Primitives.Host
import Core.TT
import Core.Value

import Data.Vect

%default total

||| A primitive: its name, its operation, its type, its totality, and whether
||| it is an escape hatch (e.g. `believe_me`, `crash`).
public export
record Prim where
  constructor MkPrim
  {arity : Nat}
  called : String
  fn : PrimFn arity
  type : ClosedTerm
  totality : Totality
  escapeHatch : Bool

binOp : (Constant -> Constant -> Maybe Constant) ->
        Vect 2 (NF vars) -> Maybe (NF vars)
binOp fn [NPrimVal fc x, NPrimVal _ y] = NPrimVal fc <$> fn x y
binOp _ _ = Nothing

unaryOp : (Constant -> Maybe Constant) ->
          Vect 1 (NF vars) -> Maybe (NF vars)
unaryOp fn [NPrimVal fc x] = NPrimVal fc <$> fn x
unaryOp _ _ = Nothing

finite : Double -> Maybe Double
finite x = if negate infinity < x && x < infinity then Just x else Nothing
  where
    infinity : Double
    infinity = 1.0 / 0.0

-- NaN has target-dependent sign/payload, so only non-NaN Doubles fold.
number : Double -> Maybe Constant
number x = if x == x then Just (Db x) else Nothing

-- Extract exact integer value from any integer constant.
intOf : Constant -> Maybe Integer
intOf (I i)   = Just (prim__cast_IntInteger i)
intOf (I8 i)  = Just (prim__cast_Int8Integer i)
intOf (I16 i) = Just (prim__cast_Int16Integer i)
intOf (I32 i) = Just (prim__cast_Int32Integer i)
intOf (I64 i) = Just (prim__cast_Int64Integer i)
intOf (BI i)  = Just i
intOf (B8 i)  = Just (prim__cast_Bits8Integer i)
intOf (B16 i) = Just (prim__cast_Bits16Integer i)
intOf (B32 i) = Just (prim__cast_Bits32Integer i)
intOf (B64 i) = Just (prim__cast_Bits64Integer i)
intOf _       = Nothing

-- Wrap an exact integer back to the target integer/bits/char/double type.
ofInt : PrimType -> Integer -> Maybe Constant
ofInt IntType     i = Just (I   (prim__cast_IntegerInt i))
ofInt Int8Type    i = Just (I8  (prim__cast_IntegerInt8 i))
ofInt Int16Type   i = Just (I16 (prim__cast_IntegerInt16 i))
ofInt Int32Type   i = Just (I32 (prim__cast_IntegerInt32 i))
ofInt Int64Type   i = Just (I64 (prim__cast_IntegerInt64 i))
ofInt IntegerType i = Just (BI  i)
ofInt Bits8Type   i = Just (B8  (prim__cast_IntegerBits8 i))
ofInt Bits16Type  i = Just (B16 (prim__cast_IntegerBits16 i))
ofInt Bits32Type  i = Just (B32 (prim__cast_IntegerBits32 i))
ofInt Bits64Type  i = Just (B64 (prim__cast_IntegerBits64 i))
ofInt DoubleType  i = Just (Db  (prim__cast_IntegerDouble i))
ofInt CharType    i = Just (Ch  (prim__cast_IntegerChar i))
ofInt StringType  i = Just (Str (prim__cast_IntegerString i))
ofInt WorldType   _ = Nothing

castTo : PrimType -> Vect 1 (NF vars) -> Maybe (NF vars)
castTo StringType  [NPrimVal fc (Ch c)] = Just (NPrimVal fc (Str (prim__cast_CharString c)))
castTo IntegerType [NPrimVal fc (Ch c)] = Just (NPrimVal fc (BI  (prim__cast_CharInteger c)))
castTo IntegerType [NPrimVal fc (Db d)] = NPrimVal fc . BI . prim__cast_DoubleInteger <$> finite d
castTo IntType     [NPrimVal fc (Ch c)] = Just (NPrimVal fc (I   (prim__cast_CharInt c)))
castTo IntType     [NPrimVal fc (Db d)] = NPrimVal fc . I  . prim__cast_DoubleInt <$> finite d
castTo target      [NPrimVal fc x]      = NPrimVal fc <$> (intOf x >>= ofInt target)
castTo _           _                    = Nothing

intTypeOf : Constant -> Maybe (PrimType, Integer)
intTypeOf (I i)   = Just (IntType,     prim__cast_IntInteger i)
intTypeOf (I8 i)  = Just (Int8Type,    prim__cast_Int8Integer i)
intTypeOf (I16 i) = Just (Int16Type,   prim__cast_Int16Integer i)
intTypeOf (I32 i) = Just (Int32Type,   prim__cast_Int32Integer i)
intTypeOf (I64 i) = Just (Int64Type,   prim__cast_Int64Integer i)
intTypeOf (BI i)  = Just (IntegerType, i)
intTypeOf (B8 i)  = Just (Bits8Type,   prim__cast_Bits8Integer i)
intTypeOf (B16 i) = Just (Bits16Type,  prim__cast_Bits16Integer i)
intTypeOf (B32 i) = Just (Bits32Type,  prim__cast_Bits32Integer i)
intTypeOf (B64 i) = Just (Bits64Type,  prim__cast_Bits64Integer i)
intTypeOf _       = Nothing

sameIntBin : (Integer -> Integer -> Integer) -> Constant -> Constant -> Maybe Constant
sameIntBin f a b = do
  (ta, x) <- intTypeOf a
  (tb, y) <- intTypeOf b
  if ta == tb then ofInt ta (f x y) else Nothing

widthOf : PrimType -> Maybe Integer
widthOf IntType    = Just 64
widthOf Int8Type   = Just 8
widthOf Int16Type  = Just 16
widthOf Int32Type  = Just 32
widthOf Int64Type  = Just 64
widthOf Bits8Type  = Just 8
widthOf Bits16Type = Just 16
widthOf Bits32Type = Just 32
widthOf Bits64Type = Just 64
widthOf _          = Nothing

-- Shifts fold only when shift amount is in `[0, width)` for fixed-width types.
shiftOp : (Integer -> Integer -> Integer) -> Constant -> Constant -> Maybe Constant
shiftOp f a b = do
  (ta, x) <- intTypeOf a
  (tb, y) <- intTypeOf b
  if ta /= tb then Nothing
    else case widthOf ta of
    Nothing => ofInt ta (f x y)
    Just w  => if 0 <= y && y < w then ofInt ta (f x y) else Nothing

arithBin : (Integer -> Integer -> Integer) -> (Double -> Double -> Double) ->
           Constant -> Constant -> Maybe Constant
arithBin _  fd (Db x) (Db y) = number (fd x y)
arithBin fi _  x      y      = sameIntBin fi x y

div : Constant -> Constant -> Maybe Constant
div (Db x) (Db y) = number (x / y)
div x y = do
  (tx, a) <- intTypeOf x
  (ty, b) <- intTypeOf y
  if tx /= ty then Nothing else quotient a b >>= ofInt tx

mod : Constant -> Constant -> Maybe Constant
mod x y = do
  (tx, a) <- intTypeOf x
  (ty, b) <- intTypeOf y
  if tx /= ty then Nothing else remainder a b >>= ofInt tx

-- Fixed-width negation stays applied (backend-dependent wrapping).
neg : Constant -> Maybe Constant
neg (BI x) = Just (BI (prim__negate_Integer x))
neg (Db x) = number (prim__negate_Double x)
neg _      = Nothing

ordering : Constant -> Constant -> Maybe Ordering
ordering (I x)   (I y)   = Just (compare x y)
ordering (I8 x)  (I8 y)  = Just (compare x y)
ordering (I16 x) (I16 y) = Just (compare x y)
ordering (I32 x) (I32 y) = Just (compare x y)
ordering (I64 x) (I64 y) = Just (compare x y)
ordering (BI x)  (BI y)  = Just (compare x y)
ordering (B8 x)  (B8 y)  = Just (compare x y)
ordering (B16 x) (B16 y) = Just (compare x y)
ordering (B32 x) (B32 y) = Just (compare x y)
ordering (B64 x) (B64 y) = Just (compare x y)
ordering (Str x) (Str y) = Just (compare x y)
ordering (Ch x)  (Ch y)  = Just (compare x y)
ordering (Db x)  (Db y)  = Just (compare x y)
ordering _       _       = Nothing

cmpOp : (Ordering -> Bool) -> Constant -> Constant -> Maybe Constant
cmpOp p x y = (\o => I (if p o then 1 else 0)) <$> ordering x y

doubleOp : (Double -> Double) -> Vect 1 (NF vars) -> Maybe (NF vars)
doubleOp f [NPrimVal fc (Db x)] = NPrimVal fc <$> number (f x)
doubleOp _ _ = Nothing

strLength : Vect 1 (NF vars) -> Maybe (NF vars)
strLength [NPrimVal fc (Str s)] = Just (NPrimVal fc (I (prim__strLength s)))
strLength _ = Nothing

strHead : Vect 1 (NF vars) -> Maybe (NF vars)
strHead [NPrimVal fc (Str s)] = NPrimVal fc . Ch <$> stringHead s
strHead _ = Nothing

strTail : Vect 1 (NF vars) -> Maybe (NF vars)
strTail [NPrimVal fc (Str s)] = NPrimVal fc . Str <$> stringTail s
strTail _ = Nothing

strIndex : Vect 2 (NF vars) -> Maybe (NF vars)
strIndex [NPrimVal fc (Str s), NPrimVal _ (I i)] = NPrimVal fc . Ch <$> stringIndex s i
strIndex _ = Nothing

strCons : Vect 2 (NF vars) -> Maybe (NF vars)
strCons [NPrimVal fc (Ch x), NPrimVal _ (Str y)] = Just (NPrimVal fc (Str (prim__strCons x y)))
strCons _ = Nothing

strAppend : Vect 2 (NF vars) -> Maybe (NF vars)
strAppend [NPrimVal fc (Str x), NPrimVal _ (Str y)] = Just (NPrimVal fc (Str (prim__strAppend x y)))
strAppend _ = Nothing

strReverse : Vect 1 (NF vars) -> Maybe (NF vars)
strReverse [NPrimVal fc (Str x)] = Just (NPrimVal fc (Str (prim__strReverse x)))
strReverse _ = Nothing

strSubstr : Vect 3 (NF vars) -> Maybe (NF vars)
strSubstr [NPrimVal fc (I start), NPrimVal _ (I len), NPrimVal _ (Str s)] =
  Just (NPrimVal fc (Str (prim__strSubstr start len s)))
strSubstr _ = Nothing

believeMe : Vect 3 (NF vars) -> Maybe (NF vars)
believeMe [_, _, val@(NDCon {})]    = Just val
believeMe [_, _, val@(NTCon {})]    = Just val
believeMe [_, _, val@(NPrimVal {})] = Just val
believeMe [_, _, NType fc u]        = Just (NType fc u)
believeMe [_, _, _]                 = Nothing

exactDouble : Vect 1 (NF vars) -> Maybe (NF vars)
exactDouble [NPrimVal fc (BI i)] =
  if abs i <= 9007199254740992
    then Just (NPrimVal fc (Db (prim__cast_IntegerDouble i)))
    else Nothing
exactDouble _ = Nothing

export
getOp : {0 arity : Nat} -> PrimFn arity ->
        {0 vars : Scope} -> Vect arity (NF vars) -> Maybe (NF vars)
getOp (Add _)       = binOp (arithBin prim__add_Integer prim__add_Double)
getOp (Sub _)       = binOp (arithBin prim__sub_Integer prim__sub_Double)
getOp (Mul _)       = binOp (arithBin prim__mul_Integer prim__mul_Double)
getOp (Div _)       = binOp div
getOp (Mod _)       = binOp mod
getOp (Neg _)       = unaryOp neg
getOp (ShiftL _)    = binOp (shiftOp prim__shl_Integer)
getOp (ShiftR _)    = binOp (shiftOp prim__shr_Integer)
getOp (BAnd _)      = binOp (sameIntBin prim__and_Integer)
getOp (BOr _)       = binOp (sameIntBin prim__or_Integer)
getOp (BXOr _)      = binOp (sameIntBin prim__xor_Integer)
getOp (LT _)        = binOp (cmpOp (== LT))
getOp (LTE _)       = binOp (cmpOp (/= GT))
getOp (EQ _)        = binOp (cmpOp (== EQ))
getOp (GTE _)       = binOp (cmpOp (/= LT))
getOp (GT _)        = binOp (cmpOp (== GT))
getOp StrLength     = strLength
getOp StrHead       = strHead
getOp StrTail       = strTail
getOp StrIndex      = strIndex
getOp StrCons       = strCons
getOp StrAppend     = strAppend
getOp StrReverse    = strReverse
getOp StrSubstr     = strSubstr
getOp DoubleSqrt    = doubleOp prim__doubleSqrt
getOp DoubleFloor   = doubleOp prim__doubleFloor
getOp DoubleCeiling = doubleOp prim__doubleCeiling
getOp (Cast _ y)    = castTo y
getOp BelieveMe     = believeMe
getOp _             = const Nothing

export
coercionOp : {0 arity : Nat} -> PrimFn arity ->
             {0 vars : Scope} -> Vect arity (NF vars) -> Maybe (NF vars)
coercionOp BelieveMe = believeMe
coercionOp _         = const Nothing

export
sharedOp : {0 arity : Nat} -> PrimFn arity ->
           {0 vars : Scope} -> Vect arity (NF vars) -> Maybe (NF vars)
sharedOp op@(Add IntegerType)           = getOp op
sharedOp op@(Sub IntegerType)           = getOp op
sharedOp op@(Mul IntegerType)           = getOp op
sharedOp op@(Div IntegerType)           = getOp op
sharedOp op@(Mod IntegerType)           = getOp op
sharedOp op@(Neg IntegerType)           = getOp op
sharedOp op@(LT IntegerType)            = getOp op
sharedOp op@(LTE IntegerType)           = getOp op
sharedOp op@(EQ IntegerType)            = getOp op
sharedOp op@(GTE IntegerType)           = getOp op
sharedOp op@(GT IntegerType)            = getOp op
sharedOp (Cast IntegerType DoubleType)  = exactDouble
sharedOp op@(Cast IntegerType target)   =
  case target of
    IntType     => castTo target
    Int8Type    => castTo target
    Int16Type   => castTo target
    Int32Type   => castTo target
    Int64Type   => castTo target
    Bits8Type   => castTo target
    Bits16Type  => castTo target
    Bits32Type  => castTo target
    Bits64Type  => castTo target
    _           => coercionOp op
sharedOp op                             = coercionOp op

arrows : List PrimType -> PrimType -> ClosedTerm
arrows args result = foldr (fnType emptyFC . PrimVal emptyFC . PrT) (PrimVal emptyFC (PrT result)) args

pi : (x : Known) -> RigCount -> PiInfo (Term xs) -> Term xs ->
     Term (knownUN x :: xs) -> Term xs
pi x rig plic ty sc = Bind emptyFC (knownUN x) (Pi emptyFC rig plic ty) sc

believeMeTy : ClosedTerm
believeMeTy =
  pi Ka erased Explicit (TType emptyFC (MN (known Ktop) 0)) $
  pi Kb erased Explicit (TType emptyFC (MN (known Ktop) 0)) $
  pi Kx linear Explicit (Local emptyFC Nothing _ (Later First)) $
  Local emptyFC Nothing _ (Later First)

crashTy : ClosedTerm
crashTy =
  pi Ka erased Explicit (TType emptyFC (MN (known Ktop) 0)) $
  pi Kmsg top Explicit (PrimVal emptyFC $ PrT StringType) $
  Local emptyFC Nothing _ (Later First)

at : {arity : Nat} -> List PrimType -> String -> (PrimType -> PrimFn arity) ->
     (PrimType -> ClosedTerm) -> Totality -> List Prim
at types op fn type tot = map (\t => MkPrim "prim__\{op}_\{show t}" (fn t) (type t) tot False) types

wholes : List PrimType
wholes = [ IntType, Int8Type, Int16Type, Int32Type, Int64Type, IntegerType
         , Bits8Type, Bits16Type, Bits32Type, Bits64Type ]

numbers : List PrimType
numbers = wholes ++ [DoubleType]

ordered : List PrimType
ordered = numbers ++ [StringType, CharType]

castsFrom : PrimType -> List Prim
castsFrom from =
  map (\to => MkPrim "prim__cast_\{show from}\{show to}" (Cast from to) (arrows [from] to) (castTot to) False)
      (filter (/= from) (wholes ++ others from))
  where
    castTot : PrimType -> Totality
    castTot to = case from of
      DoubleType => if to `elem` wholes then notCovering else unchecked
      _          => unchecked

    others : PrimType -> List PrimType
    others DoubleType = [StringType]
    others StringType = [DoubleType]
    others CharType   = [StringType]
    others _          = [DoubleType, StringType, CharType]

export
allPrimitives : List Prim
allPrimitives =
  at numbers "add"    Add    arith unchecked ++
  at numbers "sub"    Sub    arith unchecked ++
  at numbers "mul"    Mul    arith unchecked ++
  at numbers "negate" Neg    (\t => arrows [t] t) unchecked ++
  at numbers "div"    Div    arith notCovering ++
  at wholes  "mod"    Mod    arith notCovering ++
  at wholes  "shl"    ShiftL arith unchecked ++
  at wholes  "shr"    ShiftR arith unchecked ++
  at wholes  "and"    BAnd   arith unchecked ++
  at wholes  "or"     BOr    arith unchecked ++
  at wholes  "xor"    BXOr   arith unchecked ++
  at ordered "lt"     LT     comparison unchecked ++
  at ordered "lte"    LTE    comparison unchecked ++
  at ordered "eq"     EQ     comparison unchecked ++
  at ordered "gte"    GTE    comparison unchecked ++
  at ordered "gt"     GT     comparison unchecked ++
  [ MkPrim "prim__strLength"     StrLength     (arrows [StringType] IntType) unchecked False
  , MkPrim "prim__strHead"       StrHead       (arrows [StringType] CharType) notCovering False
  , MkPrim "prim__strTail"       StrTail       (arrows [StringType] StringType) notCovering False
  , MkPrim "prim__strIndex"      StrIndex      (arrows [StringType, IntType] CharType) notCovering False
  , MkPrim "prim__strCons"       StrCons       (arrows [CharType, StringType] StringType) unchecked False
  , MkPrim "prim__strAppend"     StrAppend     (arith StringType) unchecked False
  , MkPrim "prim__strReverse"    StrReverse    (arrows [StringType] StringType) unchecked False
  , MkPrim "prim__strSubstr"     StrSubstr     (arrows [IntType, IntType, StringType] StringType) unchecked False
  , MkPrim "prim__believe_me"    BelieveMe     believeMeTy notCovering True
  , MkPrim "prim__crash"         Crash         crashTy notCovering True
  , MkPrim "prim__doubleExp"     DoubleExp     double unchecked False
  , MkPrim "prim__doubleLog"     DoubleLog     double unchecked False
  , MkPrim "prim__doublePow"     DoublePow     (arith DoubleType) unchecked False
  , MkPrim "prim__doubleSin"     DoubleSin     double unchecked False
  , MkPrim "prim__doubleCos"     DoubleCos     double unchecked False
  , MkPrim "prim__doubleTan"     DoubleTan     double unchecked False
  , MkPrim "prim__doubleASin"    DoubleASin    double unchecked False
  , MkPrim "prim__doubleACos"    DoubleACos    double unchecked False
  , MkPrim "prim__doubleATan"    DoubleATan    double unchecked False
  , MkPrim "prim__doubleSqrt"    DoubleSqrt    double unchecked False
  , MkPrim "prim__doubleFloor"   DoubleFloor   double unchecked False
  , MkPrim "prim__doubleCeiling" DoubleCeiling double unchecked False
  ] ++
  concatMap castsFrom ordered
  where
    arith, comparison : PrimType -> ClosedTerm
    arith t      = arrows [t, t] t
    comparison t = arrows [t, t] IntType
    double : ClosedTerm
    double       = arrows [DoubleType] DoubleType
