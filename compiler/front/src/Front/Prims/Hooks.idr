-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Single-source zero-`show` structured classifier for known control forms,
||| polymorphic UOp memory/array/ref/Fin/DecEq/FastFold hooks, and strict-subset refusals.
||| All OS/POSIX/File/Dir/Env/Term/Clock/Pipe/Handle/Info/KT128/Buffer-IO/String-search
||| runtime bindings live directly in sealed `idris_rt.r2i` (R2I v6).
module Front.Prims.Hooks

import Core.Name
import Core.Name.Ident
import Data.List
import Data.String
import Front.Builder
import Front.Diag
import Front.Prims.Types
import UOp.Bits
import UOp.ExtSym
import UOp.Literal
import UOp.Op
import UOp.Types

%default total

public export
data StrNatHook
  = StrFastConcat | StrFastPack | StrFastUnpack | StrUnlines | StrJoinBy | NatCmp

public export
strNatArity : StrNatHook -> Nat
strNatArity StrJoinBy = 2
strNatArity NatCmp    = 2
strNatArity _         = 1

public export
data FinHook = FinToBig | FinWeaken Nat | FinCoerce | FinLast | FinShift | FinFromNat | FinNatToFin | FinStrengthen

||| Element-type-parameterized mutable array/ref hooks (lowered via `Builder.HookOp`).
public export
data ElemHook
  = ElemNewArray | ElemArrayRead | ElemArrayMut ArrayMutKind | ElemArraySwap
  | ElemNewIORef | ElemReadIORef | ElemWriteIORef

||| Control-flow and zero-closure IO combinators dispatched directly in tail/IO mode.
public export
data KnownControl
  = CtrlAnd | CtrlOr | CtrlIfThenElse | CtrlEither | CtrlMaybe
  | CtrlFromPrim | CtrlToPrim | CtrlIOPure | CtrlIOBind | CtrlIOMap

||| Fast-path overrides (`DecEq` on Nat/Fin, `isLTE` and 1D `Array.Core` ops) with fallback to regular lowering.
public export
data DecEqKind = DecEqCore | DecEqStd | DecEqFin | DecLTE | FastArrIdx1D

||| Dictionary-verified fast-path overrides for `Prelude.Interfaces.{concat,concatMap,foldMap}`.
public export
data FastFoldKind = FastConcat | FastConcatMap | FastFoldMap

||| Recognized compiler-core hooks vs trust-gated and refused names.
public export
data ExternalHook
  = HookSimple HookOp (List Ty) Bool Bool
  | HookElemIO ElemHook
  | HookExit | HookStrNat StrNatHook | HookFin FinHook
  | HookHandleTyped Bool
  | HookRefuse RefusalKind String String String | HookDeprecated String

||| Closed boundary classification of any recognized Idris function `Name`.
public export
data KnownFn = FnControl KnownControl | FnDecEq DecEqKind | FnFastFold FastFoldKind | FnHook ExternalHook
             | FnCoercion | FnAssertion | FnUnsafePerformIO

refuseFin, refuseRaw, refuseThr, refuseProc, refuseSig : ExternalHook
refuseFin  = HookRefuse RefFinalizer "GC finalizer " " is forbidden in counted memory"
               "remove finalizer registration; resources are released deterministically by reference counting"
refuseRaw  = HookRefuse RefRawPointer "raw pointer primitive " " is forbidden in the strict subset"
               "replace raw C memory allocation with typed Idris values or buffers"
refuseThr  = HookRefuse RefThreads "thread primitive " " is not supported" "remove System.Concurrency thread calls"
refuseProc = HookRefuse RefProcess "process primitive " " is not supported" "remove subprocess spawning calls"
refuseSig  = HookRefuse RefSignal "signal primitive " " is not supported" "remove POSIX signal handling calls"

hk : ExternalHook -> Maybe KnownFn
hk = Just . FnHook

ctrl : KnownControl -> Maybe KnownFn
ctrl = Just . FnControl

simple : HookOp -> List Ty -> Bool -> Bool -> Maybe KnownFn
simple op tys isIO useCrash = hk (HookSimple op tys isIO useCrash)

bufIO : HookOp -> List Ty -> Maybe KnownFn
bufIO op tys = simple op tys True True

pureOp : HookOp -> List Ty -> Maybe KnownFn
pureOp op tys = simple op tys False False

bufScalarOf : String -> Maybe BufScalarKind
bufScalarOf "Byte"   = Just BSByte;       bufScalarOf "Bits8"  = Just (BSBits W8)
bufScalarOf "Bits16" = Just (BSBits W16); bufScalarOf "Bits32" = Just (BSBits W32)
bufScalarOf "Bits64" = Just (BSBits W64); bufScalarOf "Int8"   = Just (BSInt W8)
bufScalarOf "Int16"  = Just (BSInt W16);  bufScalarOf "Int32"  = Just (BSInt W32)
bufScalarOf "Int64"  = Just (BSInt W64);  bufScalarOf "Int"    = Just BSIntNative
bufScalarOf "Double" = Just BSDouble;     bufScalarOf _        = Nothing

classifyBufLeaf : String -> Maybe KnownFn
classifyBufLeaf "prim__bufferSize" = simple OpExtent [TBuffer] False True
classifyBufLeaf "prim__newBuffer"  = bufIO OpBufNew [ti64]
classifyBufLeaf "getByte"          = hk (HookDeprecated "getBits8")
classifyBufLeaf "setByte"          = hk (HookDeprecated "setBits8")
classifyBufLeaf s =
  if isPrefixOf "prim__get" s then
    bufScalarOf (substr 9 (length s) s) >>= \k => bufIO (OpBufGet k) [TBuffer, ti64]
  else if isPrefixOf "prim__set" s then
    bufScalarOf (substr 9 (length s) s) >>= \k => bufIO (OpBufSet k) [TBuffer, ti64, bufScalarTy k]
  else Nothing

classifyExact : List Ident -> Ident -> Maybe KnownFn
classifyExact [] leaf = if leaf.text == "prim__believe_me" then Just FnCoercion else Nothing
classifyExact [a] leaf =
  if a == known KBuiltin then case leaf.text of
    "assert_total" => Just FnAssertion; "assert_smaller" => Just FnAssertion
    "assert_linear" => Just FnCoercion; "believe_me" => Just FnCoercion; _ => Nothing
  else if a == known KPrimIO then case leaf.text of
    "fromPrim" => ctrl CtrlFromPrim; "toPrim" => ctrl CtrlToPrim
    "io_pure" => ctrl CtrlIOPure; "prim__io_pure" => ctrl CtrlIOPure
    "io_bind" => ctrl CtrlIOBind; "prim__io_bind" => ctrl CtrlIOBind
    "prim__getNullAnyPtr" => pureOp (OpConst (CBits W64 Signed (-1))) []
    "prim__nullAnyPtr" => pureOp OpIsNullHandle [ti64]
    "prim__nullPtr" => hk (HookHandleTyped True)
    "prim__forgetPtr" => hk (HookHandleTyped False); "prim__castPtr" => hk (HookHandleTyped False)
    "unsafePerformIO" => Just FnUnsafePerformIO
    "unsafeCreateWorld"  => hk (HookRefuse RefLibrary "PrimIO.unsafeCreateWorld is forbidden in the strict subset" "" "do not forge %World tokens")
    "unsafeDestroyWorld" => hk (HookRefuse RefLibrary "PrimIO.unsafeDestroyWorld is forbidden in the strict subset" "" "do not discard %World tokens")
    _ => Nothing
  else if a.text == "System" then case leaf.text of
    "prim__exit" => hk HookExit; "prim__system" => hk refuseProc; "system" => hk refuseProc; _ => Nothing
  else Nothing
classifyExact [b, a] leaf = case a.text of
  "Prelude" => case b.text of
    "Basics" => case leaf.text of
      "&&" => ctrl CtrlAnd; "||" => ctrl CtrlOr; "ifThenElse" => ctrl CtrlIfThenElse; _ => Nothing
    "IO" => case leaf.text of
      "pure" => ctrl CtrlIOPure; ">>=" => ctrl CtrlIOBind; "map" => ctrl CtrlIOMap
      "prim__onCollectAny" => hk refuseFin; "prim__onCollect" => hk refuseFin
      "onCollectAny" => hk refuseFin; "onCollect" => hk refuseFin
      "prim__fork" => hk refuseThr; "fork" => hk refuseThr
      "prim__threadWait" => hk refuseThr; "threadWait" => hk refuseThr; _ => Nothing
    "Interfaces" => case leaf.text of
      "concat" => Just (FnFastFold FastConcat)
      "concatMap" => Just (FnFastFold FastConcatMap)
      "foldMap" => Just (FnFastFold FastFoldMap)
      _ => Nothing
    "Types" => case leaf.text of
      "either" => ctrl CtrlEither; "maybe" => ctrl CtrlMaybe
      "fastConcat" => hk (HookStrNat StrFastConcat)
      "fastPack" => hk (HookStrNat StrFastPack); "pack" => hk (HookStrNat StrFastPack)
      "fastUnpack" => hk (HookStrNat StrFastUnpack); "unpack" => hk (HookStrNat StrFastUnpack)
      "integerToNat" => pureOp (OpRuntime "idris_rt_nat_from_big") [TBig]
      "prim__integerToNat" => pureOp (OpRuntime "idris_rt_nat_from_big") [TBig]
      "natToInteger" => pureOp OpIdentity [TBig]
      "plus" => pureOp (OpRuntime "idris_rt_big_add") [TBig, TBig]
      "minus" => pureOp OpNatMinus [TBig, TBig]
      "mult" => pureOp (OpRuntime "idris_rt_big_mul") [TBig, TBig]
      "equalNat" => pureOp (OpNatCmpZero AluEq) [TBig, TBig]
      "compareNat" => hk (HookStrNat NatCmp); _ => Nothing
    _ => Nothing
  "Array" => if b.text == "Core" then case leaf.text of
               "exchangeRaw" => hk (HookElemIO (ElemArrayMut MutExchange))
               "swapSlots" => hk (HookElemIO ElemArraySwap)
               "!!" => Just (FnDecEq FastArrIdx1D); _ => Nothing
             else Nothing
  "Data" => case b.text of
    "String" => case leaf.text of
      "unlines"     => hk (HookStrNat StrUnlines)
      "fastUnlines" => hk (HookStrNat StrUnlines)
      "joinBy"      => hk (HookStrNat StrJoinBy)
      _             => Nothing
    "Nat" => case leaf.text of
      "lte" => pureOp (OpNatCmpZero AluSLe) [TBig, TBig]
      "isLTE" => Just (FnDecEq DecLTE)
      "minimum" => pureOp (OpNatMinMax True) [TBig, TBig]
      "maximum" => pureOp (OpNatMinMax False) [TBig, TBig]
      "divNatNZ" => simple (OpNatDivMod "idris_rt_big_div") [TBig, TBig] False True
      "modNatNZ" => simple (OpNatDivMod "idris_rt_big_mod") [TBig, TBig] False True; _ => Nothing
    "Buffer" => classifyBufLeaf leaf.text
    "IORef"  => case leaf.text of
      "prim__newIORef" => hk (HookElemIO ElemNewIORef)
      "prim__readIORef" => hk (HookElemIO ElemReadIORef)
      "prim__writeIORef" => hk (HookElemIO ElemWriteIORef); _ => Nothing
    "Fin" => case leaf.text of
      "finToNat" => hk (HookFin FinToBig); "finToInteger" => hk (HookFin FinToBig)
      "weaken" => hk (HookFin (FinWeaken 1)); "weakenN" => hk (HookFin (FinWeaken 2))
      "coerce" => hk (HookFin FinCoerce)
      "last" => hk (HookFin FinLast); "shift" => hk (HookFin FinShift)
      "natToFinLT" => hk (HookFin FinFromNat); "natToFinLt" => hk (HookFin FinFromNat)
      "natToFin" => hk (HookFin FinNatToFin); "strengthen" => hk (HookFin FinStrengthen)
      "decEq" => Just (FnDecEq DecEqFin); _ => Nothing
    _ => Nothing
  "Decidable" => if b.text == "Equality" && leaf.text == "decEq" then Just (FnDecEq DecEqStd) else Nothing
  "System" => case b.text of
    "Clock" => case leaf.text of
      "prim__clockTimeGcCpu"  => simple (OpConst (CBits W64 Signed (-1))) [] True False
      "prim__clockTimeGcReal" => simple (OpConst (CBits W64 Signed (-1))) [] True False
      _ => Nothing
    "FFI" => case leaf.text of
      "malloc" => hk refuseRaw; "prim__malloc" => hk refuseRaw
      "prim__getField" => hk refuseRaw; "prim__setField" => hk refuseRaw; _ => Nothing
    "Concurrency" => hk refuseThr; "Signal" => hk refuseSig; _ => Nothing
  _ => Nothing
classifyExact [c, b, a] leaf = case a.text of
  "System" => if b.text == "File" then case (c.text, leaf.text) of
                ("Process", "prim__popen2") => hk refuseProc
                ("Virtual", "prim__stdin")  => pureOp (OpConst (CBits W64 Signed 0)) []
                ("Virtual", "prim__stdout") => pureOp (OpConst (CBits W64 Signed 1)) []
                ("Virtual", "prim__stderr") => pureOp (OpConst (CBits W64 Signed 2)) []
                _ => Nothing
              else Nothing
  "Data" => if b.text == "IOArray" && c.text == "Prims" then case leaf.text of
              "prim__newArray" => hk (HookElemIO ElemNewArray)
              "prim__arrayGet" => hk (HookElemIO ElemArrayRead)
              "prim__arraySet" => hk (HookElemIO (ElemArrayMut MutWrite)); _ => Nothing
            else Nothing
  "Linear" => if b.text == "String" && c.text == "Iterator" && leaf.text == "cursorEnd"
              then pureOp (OpBuiltin SymStrBytesLength) [TStr] else Nothing
  "Decidable" => if b.text == "Equality" && c.text == "Core" && leaf.text == "decEq" then Just (FnDecEq DecEqCore) else Nothing
  _ => Nothing
classifyExact _ _ = Nothing

refuseSysNs : List Ident -> Maybe KnownFn
refuseSysNs ns =
  if hasNsPrefix2 "System" "Concurrency" ns then hk refuseThr
  else if hasNsPrefix2 "System" "Signal" ns then hk refuseSig else Nothing

public export
hookPolicy : KnownFn -> HookPolicy
hookPolicy FnCoercion                   = RefusalHook
hookPolicy FnAssertion                  = RefusalHook
hookPolicy FnUnsafePerformIO            = RefusalHook
hookPolicy (FnHook (HookRefuse {}))     = RefusalHook
hookPolicy (FnHook (HookDeprecated {})) = RefusalHook
hookPolicy _                            = TrustedStdlibHook

||| Parse any Idris `Name` ONCE at the boundary into a closed `KnownFn` without `show`.
public export
classifyKnownFn : Name -> Maybe KnownFn
classifyKnownFn n = case splitLeaf n of
  Just (ns, leaf) => classifyExact ns leaf <|> refuseSysNs ns
  Nothing         => refuseSysNs (nameNS n)
