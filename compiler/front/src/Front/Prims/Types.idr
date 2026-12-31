-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Primitive type, buffer scalar, and zero-`show` structured name classification.
module Front.Prims.Types

import Core.Name
import Core.Name.Ident
import Core.Name.Naturals
import Core.Name.Namespace
import Core.TT.Primitive
import Data.List
import Libraries.Data.NatSet
import UOp.Bits
import UOp.Types

%default total

||| Classification of `PrimType` into uniform numeric/value families.
public export
data PrimClass = PCInt Width Signedness | PCBig | PCF64 | PCChar | PCStr | PCWorld

public export
classifyPrim : PrimType -> PrimClass
classifyPrim IntType     = PCInt W64 Signed;   classifyPrim Int8Type    = PCInt W8 Signed
classifyPrim Int16Type   = PCInt W16 Signed;   classifyPrim Int32Type   = PCInt W32 Signed
classifyPrim Int64Type   = PCInt W64 Signed;   classifyPrim Bits8Type   = PCInt W8 Unsigned
classifyPrim Bits16Type  = PCInt W16 Unsigned; classifyPrim Bits32Type  = PCInt W32 Unsigned
classifyPrim Bits64Type  = PCInt W64 Unsigned; classifyPrim IntegerType = PCBig
classifyPrim DoubleType  = PCF64;              classifyPrim CharType    = PCChar
classifyPrim StringType  = PCStr;              classifyPrim WorldType   = PCWorld

public export
primTypeToTy : PrimType -> Ty
primTypeToTy pt = case classifyPrim pt of
  PCInt w s => TInt w s; PCBig => TBig; PCF64 => TF64
  PCChar => TChar; PCStr => TStr; PCWorld => TUnit

||| Uniform descriptor for a little-endian `Data.Buffer` scalar access.
public export
data BufScalarKind = BSByte | BSBits Width | BSInt Width | BSIntNative | BSDouble

widthBytes : Width -> Nat
widthBytes W8 = 1; widthBytes W16 = 2; widthBytes W32 = 4; widthBytes W64 = 8

public export
bufScalarBytes : BufScalarKind -> Nat
bufScalarBytes BSByte      = 1;            bufScalarBytes (BSBits w) = widthBytes w
bufScalarBytes (BSInt w)   = widthBytes w; bufScalarBytes BSIntNative = 8
bufScalarBytes BSDouble    = 8

public export
bufScalarTy : BufScalarKind -> Ty
bufScalarTy BSByte      = TInt W64 Signed; bufScalarTy (BSBits w) = TInt w Unsigned
bufScalarTy (BSInt w)   = TInt w Signed;   bufScalarTy BSIntNative = TInt W64 Signed
bufScalarTy BSDouble    = TF64

||| Extract innermost-first namespace segments of any `Name` without formatting.
public export
nameNS : Name -> List Ident
nameNS (NS ns inner) = nameNS inner ++ unsafeUnfoldNamespace ns
nameNS (DN _ inner) = nameNS inner
nameNS _ = []

||| Only an ordinary declaration can select a primitive. A generated
||| implementation can display the method name in any namespace.
public export
splitLeaf : Name -> Maybe (List Ident, Ident)
splitLeaf n = case splitNS n of
  (ns, UN (Basic i)) => Just (unsafeUnfoldNamespace ns, i)
  _ => Nothing

||| True iff innermost-first namespace segments have outermost prefix `p1.p2`.
public export
hasNsPrefix2 : String -> String -> List Ident -> Bool
hasNsPrefix2 p1 p2 [b, a]      = a.text == p1 && b.text == p2
hasNsPrefix2 p1 p2 (_ :: rest) = hasNsPrefix2 p1 p2 rest
hasNsPrefix2 _  _  _           = False

||| Built-in type names with special representations or refusals.
public export
data SpecialTyCon
  = STUnit | STBool | STNat | STFin | STLTE | STIO | STIORes | STArrayData | STMut
  | STBuffer | STOSClock | STHandle | STRefuseFinalizer | STRefuseThread

public export
Eq SpecialTyCon where
  STUnit == STUnit = True; STBool == STBool = True; STNat == STNat = True; STFin == STFin = True
  STLTE == STLTE = True
  STIO == STIO = True; STIORes == STIORes = True; STArrayData == STArrayData = True; STMut == STMut = True
  STBuffer == STBuffer = True; STOSClock == STOSClock = True; STHandle == STHandle = True
  STRefuseFinalizer == STRefuseFinalizer = True; STRefuseThread == STRefuseThread = True
  _ == _ = False

public export
classifyTyConName : Name -> Maybe SpecialTyCon
classifyTyConName n = case splitLeaf n of
  Just ([a], leaf) =>
    if a == known KBuiltin then if leaf == known KUnit then Just STUnit else Nothing
    else if a == known KPrimIO then case leaf.text of
      "IO" => Just STIO; "IORes" => Just STIORes; "Ptr" => Just STHandle; "AnyPtr" => Just STHandle
      "GCPtr" => Just STRefuseFinalizer; "GCAnyPtr" => Just STRefuseFinalizer; "ThreadID" => Just STRefuseThread
      _ => Nothing
    else Nothing
  Just ([b, a], leaf) => case (a.text, b.text, leaf.text) of
    ("Prelude", "Basics", "Bool") => Just STBool; ("Prelude", "Types", "Nat") => Just STNat
    ("Data", "Fin", "Fin") => Just STFin; ("Data", "Nat", "LTE") => Just STLTE; ("Data", "IORef", "Mut") => Just STMut
    ("Data", "Buffer", "Buffer") => Just STBuffer; ("System", "Clock", "OSClock") => Just STOSClock
    ("System", "Concurrency", _) => Just STRefuseThread
    _ => Nothing
  Just (ns@[c, b, a], leaf) =>
    if a == known KData && b.text == "IOArray" && c.text == "Prims" && leaf.text == "ArrayData" then Just STArrayData
    else if hasNsPrefix2 "System" "Concurrency" ns then Just STRefuseThread else Nothing
  _ => if hasNsPrefix2 "System" "Concurrency" (nameNS n) then Just STRefuseThread else Nothing

||| Relevant parameter positions for each built-in special type constructor.
public export
specialTyConRelPos : SpecialTyCon -> NatSet
specialTyConRelPos s = case s of
  STIORes => NatSet.insert 0 NatSet.empty; STIO => NatSet.insert 0 NatSet.empty
  STArrayData => NatSet.insert 0 NatSet.empty; STMut => NatSet.insert 0 NatSet.empty
  _ => NatSet.empty

||| Built-in data constructors with special lowered representations or shape roles.
public export
data KnownDataCon
  = DCMkUnit | DCFalse | DCTrue | DCZ | DCS | DCFZ | DCFS | DCLTEZero | DCLTESucc
  | DCMkIORes | DCMkIO | DCSnoc | DCLin

public export
Eq KnownDataCon where
  DCMkUnit == DCMkUnit = True; DCFalse == DCFalse = True; DCTrue == DCTrue = True
  DCZ == DCZ = True; DCS == DCS = True; DCFZ == DCFZ = True; DCFS == DCFS = True
  DCLTEZero == DCLTEZero = True; DCLTESucc == DCLTESucc = True
  DCMkIORes == DCMkIORes = True; DCMkIO == DCMkIO = True; DCSnoc == DCSnoc = True; DCLin == DCLin = True
  _ == _ = False

public export
classifyDataCon : Name -> Maybe KnownDataCon
classifyDataCon n = case splitLeaf n of
  Just ([a], leaf) =>
    if a == known KBuiltin then if leaf == known KMkUnit then Just DCMkUnit else Nothing
    else if a == known KPrimIO then case leaf.text of "MkIORes" => Just DCMkIORes; "MkIO" => Just DCMkIO; _ => Nothing
    else Nothing
  Just ([b, a], leaf) =>
    if a == known KPrelude then
      if b == known KBasics then case knownOf leaf of
        Just KFalse => Just DCFalse; Just KTrue => Just DCTrue; Just KSnoc => Just DCSnoc; Just KLin => Just DCLin; _ => Nothing
      else if b == known KTypes then
        let NaturalOf z s = writtenConstructors ValuedNatural
        in if n == z then Just DCZ else if n == s then Just DCS else Nothing
      else Nothing
    else if a == known KData then case (b.text, leaf.text) of
      ("Fin", "FZ") => Just DCFZ; ("Fin", "FS") => Just DCFS
      ("Nat", "LTEZero") => Just DCLTEZero; ("Nat", "LTESucc") => Just DCLTESucc; _ => Nothing
    else Nothing
  _ => Nothing

||| The two constructors of a type stored as its number of successors: `Nat`,
||| `Fin` and `LTE`, whose proof of `m <= n` holds one `LTESucc` per unit of m.
public export
countsZero, countsSucc : Maybe KnownDataCon -> Bool
countsZero dc = dc == Just DCZ || dc == Just DCFZ || dc == Just DCLTEZero
countsSucc dc = dc == Just DCS || dc == Just DCFS || dc == Just DCLTESucc

isNS2 : String -> String -> String -> Name -> Bool
isNS2 p1 p2 lf n = case splitLeaf n of Just ([b, a], l) => a.text == p1 && b.text == p2 && l.text == lf; _ => False

public export
isBuiltinPair, isBuiltinFst, isBuiltinSnd, isBuiltinEq, isBasicsCompose, isBasicsConst, isSnocListTyCon, isArrayCoreTyCon, isLNatTyCon : Name -> Bool
isBuiltinPair n    = case splitLeaf n of Just ([a], l) => a == known KBuiltin && l == known KPair; _ => False
isBuiltinFst n     = case splitLeaf n of Just ([a], l) => a == known KBuiltin && l.text == "fst"; _ => False
isBuiltinSnd n     = case splitLeaf n of Just ([a], l) => a == known KBuiltin && l.text == "snd"; _ => False
isBuiltinEq n      = case splitLeaf n of Just ([a], l) => a == known KBuiltin && (l == known KHomoEq || l == known KHeteroEq); _ => False
isBasicsCompose n  = case splitLeaf n of Just ([b, a], l) => a == known KPrelude && b == known KBasics && l == known KDot; _ => False
isBasicsConst      = isNS2 "Prelude" "Basics" "const"
isSnocListTyCon    = isNS2 "Prelude" "Basics" "SnocList"
isArrayCoreTyCon n = case splitLeaf n of Just ([b, a], l) => a.text == "Array" && b.text == "Core" && (l.text == "Array" || l.text == "LArray"); _ => False
isLNatTyCon        = isNS2 "Linear" "Nat" "LNat"

isSafeCastPrim : PrimType -> PrimType -> Bool
isSafeCastPrim WorldType  _          = False
isSafeCastPrim _          WorldType  = False
isSafeCastPrim StringType t          = t == StringType
isSafeCastPrim DoubleType t          = t == DoubleType || t == StringType
isSafeCastPrim _          _          = True

||| Exhaustive purity and totality classification over every `PrimFn`.
||| Zero wildcard-true fallbacks: every crashing or partial primitive is `False`.
public export
primIsPureTotal : PrimFn ar -> Bool
primIsPureTotal (Add _)       = True
primIsPureTotal (Sub _)       = True
primIsPureTotal (Mul _)       = True
primIsPureTotal (Div _)       = False
primIsPureTotal (Mod _)       = False
primIsPureTotal (Neg _)       = True
primIsPureTotal (ShiftL _)    = True
primIsPureTotal (ShiftR _)    = True
primIsPureTotal (BAnd _)      = True
primIsPureTotal (BOr _)       = True
primIsPureTotal (BXOr _)      = True
primIsPureTotal (LT _)        = True
primIsPureTotal (LTE _)       = True
primIsPureTotal (EQ _)        = True
primIsPureTotal (GTE _)       = True
primIsPureTotal (GT _)        = True
primIsPureTotal StrLength     = True
primIsPureTotal StrHead       = False
primIsPureTotal StrTail       = False
primIsPureTotal StrIndex      = False
primIsPureTotal StrCons       = True
primIsPureTotal StrAppend     = True
primIsPureTotal StrReverse    = True
primIsPureTotal StrSubstr     = True
primIsPureTotal DoubleExp     = True
primIsPureTotal DoubleLog     = True
primIsPureTotal DoublePow     = True
primIsPureTotal DoubleSin     = True
primIsPureTotal DoubleCos     = True
primIsPureTotal DoubleTan     = True
primIsPureTotal DoubleASin    = True
primIsPureTotal DoubleACos    = True
primIsPureTotal DoubleATan    = True
primIsPureTotal DoubleSqrt    = True
primIsPureTotal DoubleFloor   = True
primIsPureTotal DoubleCeiling = True
primIsPureTotal (Cast a b)    = isSafeCastPrim a b
primIsPureTotal BelieveMe     = False
primIsPureTotal Crash         = False
