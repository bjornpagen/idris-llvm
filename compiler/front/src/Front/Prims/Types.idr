-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Primitive type, buffer scalar, and special type-constructor classification.
module Front.Prims.Types

import Core.Name
import Core.TT.Primitive
import Data.List
import Data.String
import Libraries.Data.NatSet
import UOp.Bits
import UOp.Types

%default total

||| Classification of `PrimType` into uniform numeric/value families.
public export
data PrimClass = PCInt Width Signedness | PCBig | PCF64 | PCChar | PCStr | PCWorld

public export
classifyPrim : PrimType -> PrimClass
classifyPrim IntType     = PCInt W64 Signed
classifyPrim Int8Type    = PCInt W8 Signed
classifyPrim Int16Type   = PCInt W16 Signed
classifyPrim Int32Type   = PCInt W32 Signed
classifyPrim Int64Type   = PCInt W64 Signed
classifyPrim Bits8Type   = PCInt W8 Unsigned
classifyPrim Bits16Type  = PCInt W16 Unsigned
classifyPrim Bits32Type  = PCInt W32 Unsigned
classifyPrim Bits64Type  = PCInt W64 Unsigned
classifyPrim IntegerType = PCBig
classifyPrim DoubleType  = PCF64
classifyPrim CharType    = PCChar
classifyPrim StringType  = PCStr
classifyPrim WorldType   = PCWorld

public export
primTypeToTy : PrimType -> Ty
primTypeToTy pt = case classifyPrim pt of
  PCInt w s => TInt w s
  PCBig     => TBig
  PCF64     => TF64
  PCChar    => TChar
  PCStr     => TStr
  PCWorld   => TUnit

||| Uniform descriptor for a little-endian `Data.Buffer` scalar access.
public export
data BufScalarKind = BSByte | BSBits Width | BSInt Width | BSIntNative | BSDouble

widthBytes : Width -> Nat
widthBytes W8  = 1
widthBytes W16 = 2
widthBytes W32 = 4
widthBytes W64 = 8

public export
bufScalarBytes : BufScalarKind -> Nat
bufScalarBytes BSByte      = 1
bufScalarBytes (BSBits w)  = widthBytes w
bufScalarBytes (BSInt w)   = widthBytes w
bufScalarBytes BSIntNative = 8
bufScalarBytes BSDouble    = 8

public export
bufScalarTy : BufScalarKind -> Ty
bufScalarTy BSByte      = TInt W64 Signed
bufScalarTy (BSBits w)  = TInt w Unsigned
bufScalarTy (BSInt w)   = TInt w Signed
bufScalarTy BSIntNative = TInt W64 Signed
bufScalarTy BSDouble    = TF64

||| Built-in type names with special representations or refusals.
public export
data SpecialTyCon
  = STUnit | STBool | STNat | STFin | STIO | STIORes | STArrayData | STMut
  | STBuffer | STOSClock | STHandle | STRefuseFinalizer | STRefuseThread

specialTyConTable : List (String, SpecialTyCon)
specialTyConTable =
  [ ("Builtin.Unit",               STUnit)
  , ("Prelude.Basics.Bool",        STBool)
  , ("Prelude.Types.Nat",          STNat)
  , ("Data.Fin.Fin",               STFin)
  , ("PrimIO.IO",                  STIO)
  , ("PrimIO.IORes",               STIORes)
  , ("Data.IOArray.Prims.ArrayData", STArrayData)
  , ("Data.IORef.Mut",             STMut)
  , ("Data.Buffer.Buffer",         STBuffer)
  , ("System.Clock.OSClock",       STOSClock)
  , ("PrimIO.Ptr",                 STHandle)
  , ("PrimIO.AnyPtr",              STHandle)
  , ("PrimIO.GCPtr",               STRefuseFinalizer)
  , ("PrimIO.GCAnyPtr",            STRefuseFinalizer)
  , ("PrimIO.ThreadID",            STRefuseThread)
  ]

public export
classifyTyConName : Name -> Maybe SpecialTyCon
classifyTyConName n =
  let full = show n in
  case lookup full specialTyConTable of
    Just stc => Just stc
    Nothing  => if isPrefixOf "System.Concurrency." full then Just STRefuseThread else Nothing

||| Relevant parameter positions for each built-in special type constructor.
public export
specialTyConRelPos : SpecialTyCon -> NatSet
specialTyConRelPos STIORes     = NatSet.insert 0 NatSet.empty
specialTyConRelPos STIO        = NatSet.insert 0 NatSet.empty
specialTyConRelPos STArrayData = NatSet.insert 0 NatSet.empty
specialTyConRelPos STMut       = NatSet.insert 0 NatSet.empty
specialTyConRelPos _           = NatSet.empty
