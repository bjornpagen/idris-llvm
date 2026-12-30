-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Single-source zero-`show` structured classifier for known control forms,
||| DecEq fast paths, external runtime hooks, and strict-subset refusals.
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
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

public export
data StrNatHook
  = StrFastConcat | StrFastPack | StrFastUnpack
  | StrIsPrefixOf | StrIsSuffixOf | StrUnlines | StrJoinBy | StrCharAt | NatCmp

public export
strNatArity : StrNatHook -> Nat
strNatArity StrIsPrefixOf = 2; strNatArity StrIsSuffixOf = 2; strNatArity StrJoinBy = 2
strNatArity StrCharAt = 2; strNatArity NatCmp = 2; strNatArity _ = 1

public export
data FinHook = FinToBig | FinWeaken Nat | FinLast | FinShift | FinFromNat | FinNatToFin | FinStrengthen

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

||| Fast-path overrides (`DecEq` on Nat/Fin and 1D `Array.Core` ops) with fallback to regular lowering.
public export
data DecEqKind = DecEqCore | DecEqStd | DecEqFin | FastArrIdx1D

||| Dictionary-verified fast-path overrides for `Prelude.Interfaces.{concat,concatMap,foldMap}`.
public export
data FastFoldKind = FastConcat | FastConcatMap | FastFoldMap

||| Recognized runtime external primitives vs trust-gated and refused names.
||| Simple fixed-arity hooks carry their `Front.Builder.HookOp` directly.
public export
data ExternalHook
  = HookDirectRt PlainSym | HookPureRt PlainSym
  | HookSimple HookOp (List Ty) Bool Bool
  | HookElemIO ElemHook
  | HookExit | HookStrNat StrNatHook | HookFin FinHook
  | HookHandleNull | HookHandleNullTyped | HookHandleIdentityTyped | HookHandleGetString | HookHandleFree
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
rt : (bs : BuiltinSym) -> {auto 0 nonService : isServiceSym bs = False} -> Maybe KnownFn
rt bs {nonService} = hk (HookDirectRt (MkPlainSym bs nonService))
pureRt : (bs : BuiltinSym) -> {auto 0 nonService : isServiceSym bs = False} -> Maybe KnownFn
pureRt bs {nonService} = hk (HookPureRt (MkPlainSym bs nonService))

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
classifyBufLeaf "stringByteLength" = pureOp (OpBuiltin (plainSym SymStrBytesLength)) [TStr]
classifyBufLeaf "prim__bufferSize" = simple OpExtent [TBuffer] False True
classifyBufLeaf "prim__newBuffer"  = bufIO OpBufNew [ti64]
classifyBufLeaf "prim__copyData"   = bufIO OpBufCopy [TBuffer, ti64, ti64, TBuffer, ti64]
classifyBufLeaf "prim__setString"  = bufIO OpBufSetString [TBuffer, ti64, TStr]
classifyBufLeaf "prim__getString"  = bufIO OpBufGetString [TBuffer, ti64, ti64]
classifyBufLeaf "getByte"          = hk (HookDeprecated "getBits8")
classifyBufLeaf "setByte"          = hk (HookDeprecated "setBits8")
classifyBufLeaf s =
  if isPrefixOf "prim__get" s then
    bufScalarOf (substr 9 (length s) s) >>= \k => bufIO (OpBufGet k) [TBuffer, ti64]
  else if isPrefixOf "prim__set" s then
    bufScalarOf (substr 9 (length s) s) >>= \k => bufIO (OpBufSet k) [TBuffer, ti64, bufScalarTy k]
  else Nothing

classifySysFile : String -> String -> Maybe KnownFn
classifySysFile "Handle"      s = case s of "prim__open" => rt SymIoFileOpen; "prim__close" => rt SymIoFileClose; _ => Nothing
classifySysFile "Error"       s = case s of "prim__error" => rt SymIoFileError; "prim__fileErrno" => rt SymIoFileErrno; _ => Nothing
classifySysFile "Permissions" s = if s == "prim__chmod" then rt SymIoFileChmod else Nothing
classifySysFile "Process"     s = case s of
  "prim__flush" => rt SymIoFileFlush
  "prim__popen" => rt SymIoPipeOpen
  "prim__pclose" => rt SymIoPipeClose
  "prim__popen2" => hk refuseProc
  _ => Nothing
classifySysFile "Virtual"     s = case s of
  "prim__stdin"  => pureOp (OpConst (CBits W64 Signed 0)) []
  "prim__stdout" => pureOp (OpConst (CBits W64 Signed 1)) []
  "prim__stderr" => pureOp (OpConst (CBits W64 Signed 2)) []
  _ => Nothing
classifySysFile "Buffer"      s = case s of
  "prim__readBufferData"  => bufIO (OpBufFileIO (plainSym SymIoReadBytes)) [ti64, TBuffer, ti64, ti64]
  "prim__writeBufferData" => bufIO (OpBufFileIO (plainSym SymIoWriteBytes)) [ti64, TBuffer, ti64, ti64]
  _ => Nothing
classifySysFile "ReadWrite"   s = case s of
  "prim__readLine"   => rt SymIoFileReadLine;  "prim__readChars" => rt SymIoFileReadChars
  "prim__readChar"   => rt SymIoFileReadChar;  "prim__writeLine" => rt SymIoFileWriteLine
  "prim__eof"        => rt SymIoEof;           "prim__seekLine"  => rt SymIoFileSeekLine
  "prim__removeFile" => rt SymIoFileRemove;    _ => Nothing
classifySysFile "Meta"        s = case s of
  "prim__fileSize"  => rt SymIoFileSize;  "prim__fPoll"    => rt SymIoFilePoll
  "prim__fileIsTTY" => rt SymIoFileIsTty; "prim__fileTime" => rt SymIoFileTime
  "prim__filetimeAccessTimeSec"   => rt SymHandleFileTimeAtimeSec; "prim__filetimeAccessTimeNsec"   => rt SymHandleFileTimeAtimeNsec
  "prim__filetimeModifiedTimeSec" => rt SymHandleFileTimeMtimeSec; "prim__filetimeModifiedTimeNsec" => rt SymHandleFileTimeMtimeNsec
  "prim__filetimeStatusTimeSec"   => rt SymHandleFileTimeCtimeSec; "prim__filetimeStatusTimeNsec"   => rt SymHandleFileTimeCtimeNsec
  _ => Nothing
classifySysFile _ _ = Nothing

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
    "prim__getNullAnyPtr" => pureOp (OpConst (CBits W64 Signed (-1))) []; "prim__nullAnyPtr" => hk HookHandleNull
    "prim__nullPtr" => hk HookHandleNullTyped; "prim__forgetPtr" => hk HookHandleIdentityTyped
    "prim__castPtr" => hk HookHandleIdentityTyped; "unsafePerformIO" => Just FnUnsafePerformIO
    "unsafeCreateWorld"  => hk (HookRefuse RefLibrary "PrimIO.unsafeCreateWorld is forbidden in the strict subset" "" "do not forge %World tokens")
    "unsafeDestroyWorld" => hk (HookRefuse RefLibrary "PrimIO.unsafeDestroyWorld is forbidden in the strict subset" "" "do not discard %World tokens")
    _ => Nothing
  else if a.text == "System" then case leaf.text of
    "prim__getArgCount"   => rt SymIoArgCount; "prim__getArg"        => rt SymIoArg
    "prim__getEnv"        => rt SymIoEnvGet;   "prim__getEnvPair"    => rt SymIoEnvPair
    "prim__setEnv"        => rt SymIoEnvSet;   "prim__unsetEnv"      => rt SymIoEnvUnset
    "prim__sleep"         => rt SymIoSleep;    "prim__usleep"        => rt SymIoUsleep
    "prim__time"          => rt SymIoTime;     "prim__getPID"        => rt SymIoPid
    "prim__enableRawMode" => rt SymIoTermRaw;  "prim__resetRawMode"  => rt SymIoTermReset
    "prim__exit" => hk HookExit
    "prim__system" => hk refuseProc; "system" => hk refuseProc; _ => Nothing
  else Nothing
classifyExact [b, a] leaf = case a.text of
  "Prelude" => case b.text of
    "Basics" => case leaf.text of
      "&&" => ctrl CtrlAnd; "||" => ctrl CtrlOr; "ifThenElse" => ctrl CtrlIfThenElse; _ => Nothing
    "IO" => case leaf.text of
      "pure" => ctrl CtrlIOPure; ">>=" => ctrl CtrlIOBind; "map" => ctrl CtrlIOMap
      "prim__putStr" => rt SymIoPutStr; "prim__putChar" => rt SymIoPutChar
      "prim__getStr" => rt SymIoGetLine; "prim__getChar" => simple OpGetChar [] True False
      "prim__onCollectAny" => hk refuseFin; "prim__onCollect" => hk refuseFin
      "onCollectAny" => hk refuseFin; "onCollect" => hk refuseFin
      "prim__getString" => hk HookHandleGetString; "prim__fork" => hk refuseThr; "fork" => hk refuseThr
      "prim__threadWait" => hk refuseThr; "threadWait" => hk refuseThr; _ => Nothing
    "Interfaces" => case leaf.text of
      "concat" => Just (FnFastFold FastConcat)
      "concatMap" => Just (FnFastFold FastConcatMap)
      "foldMap" => Just (FnFastFold FastFoldMap)
      _ => Nothing
    "Types" => case leaf.text of
      "either" => ctrl CtrlEither; "maybe" => ctrl CtrlMaybe
      "fastConcat" => hk (HookStrNat StrFastConcat); "fastPack" => hk (HookStrNat StrFastPack); "pack" => hk (HookStrNat StrFastPack)
      "fastUnpack" => hk (HookStrNat StrFastUnpack); "unpack" => hk (HookStrNat StrFastUnpack)
      "integerToNat" => pureOp (OpBuiltin (plainSym SymNatFromBig)) [TBig]
      "prim__integerToNat" => pureOp (OpBuiltin (plainSym SymNatFromBig)) [TBig]
      "natToInteger" => pureOp OpIdentity [TBig]
      "plus" => pureOp (OpBuiltin (plainSym SymBigAdd)) [TBig, TBig]
      "minus" => pureOp OpNatMinus [TBig, TBig]
      "mult" => pureOp (OpBuiltin (plainSym SymBigMul)) [TBig, TBig]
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
      "isPrefixOf"  => hk (HookStrNat StrIsPrefixOf)
      "isSuffixOf"  => hk (HookStrNat StrIsSuffixOf)
      "unlines"     => hk (HookStrNat StrUnlines)
      "fastUnlines" => hk (HookStrNat StrUnlines)
      "joinBy"      => hk (HookStrNat StrJoinBy)
      _             => Nothing
    "Nat" => case leaf.text of
      "lte" => pureOp (OpNatCmpZero AluSLe) [TBig, TBig]
      "minimum" => pureOp (OpNatMinMax True) [TBig, TBig]
      "maximum" => pureOp (OpNatMinMax False) [TBig, TBig]
      "divNatNZ" => simple (OpNatDivMod (plainSym SymBigDiv)) [TBig, TBig] False True
      "modNatNZ" => simple (OpNatDivMod (plainSym SymBigMod)) [TBig, TBig] False True; _ => Nothing
    "Buffer" => classifyBufLeaf leaf.text
    "IORef"  => case leaf.text of
      "prim__newIORef" => hk (HookElemIO ElemNewIORef)
      "prim__readIORef" => hk (HookElemIO ElemReadIORef)
      "prim__writeIORef" => hk (HookElemIO ElemWriteIORef); _ => Nothing
    "Fin" => case leaf.text of
      "finToNat" => hk (HookFin FinToBig); "finToInteger" => hk (HookFin FinToBig)
      "weaken" => hk (HookFin (FinWeaken 1)); "weakenN" => hk (HookFin (FinWeaken 2))
      "last" => hk (HookFin FinLast); "shift" => hk (HookFin FinShift)
      "natToFinLT" => hk (HookFin FinFromNat); "natToFinLt" => hk (HookFin FinFromNat)
      "natToFin" => hk (HookFin FinNatToFin); "strengthen" => hk (HookFin FinStrengthen)
      "decEq" => Just (FnDecEq DecEqFin); _ => Nothing
    _ => Nothing
  "Decidable" => if b.text == "Equality" && leaf.text == "decEq" then Just (FnDecEq DecEqStd) else Nothing
  "System" => case b.text of
    "Directory" => case leaf.text of
      "prim__currentDir" => rt SymIoDirCurrent; "prim__changeDir" => rt SymIoDirChange
      "prim__createDir"  => rt SymIoDirCreate;  "prim__removeDir" => rt SymIoDirRemove
      "prim__openDir"    => rt SymIoDirOpen;    "prim__closeDir"  => rt SymIoDirClose
      "prim__dirEntry"   => rt SymIoDirEntry;   "prim__dirEntryError" => simple OpDirEntryError [ti64] True False; _ => Nothing
    "Term"  => case leaf.text of
      "prim__getTermCols" => rt SymIoTermCols; "prim__getTermLines" => rt SymIoTermLines
      "prim__setupTerm" => simple (OpConst CUnit) [] True False; _ => Nothing
    "Errno" => case leaf.text of
      "prim__getErrno" => rt SymIoErrno; "prim__strerror" => rt SymIoStrerror; _ => Nothing
    "Clock" => case leaf.text of
      "prim__clockTimeMonotonic" => rt SymIoClockMonotonic; "prim__clockTimeUtc"    => rt SymIoClockUtc
      "prim__clockTimeProcess"   => rt SymIoClockProcess;   "prim__clockTimeThread" => rt SymIoClockThread
      "prim__clockTimeGcCpu" => simple (OpConst (CBits W64 Signed (-1))) [] True False
      "prim__clockTimeGcReal" => simple (OpConst (CBits W64 Signed (-1))) [] True False
      "prim__osClockValid" => simple OpOsClockValid [ti64] True False
      "prim__osClockSecond" => simple (OpOsClockPart AluEuclidDiv) [ti64] True False
      "prim__osClockNanosecond" => simple (OpOsClockPart AluEuclidMod) [ti64] True False; _ => Nothing
    "Info" => case leaf.text of
      "prim__getNProcessors" => rt SymIoNProcessors
      "prim__os" => pureOp (OpConst (CStr "darwin")) []
      "prim__codegen" => pureOp (OpConst (CStr "idris-llvm")) []; _ => Nothing
    "FFI" => case leaf.text of
      "prim__free" => hk HookHandleFree; "malloc" => hk refuseRaw; "prim__malloc" => hk refuseRaw
      "prim__getField" => hk refuseRaw; "prim__setField" => hk refuseRaw; _ => Nothing
    "Concurrency" => hk refuseThr; "Signal" => hk refuseSig; _ => Nothing
  _ => Nothing
classifyExact [c, b, a] leaf = case a.text of
  "System"    => if b.text == "File" then classifySysFile c.text leaf.text else Nothing
  "Data"      => if b.text == "IOArray" && c.text == "Prims" then case leaf.text of
                   "prim__newArray" => hk (HookElemIO ElemNewArray)
                   "prim__arrayGet" => hk (HookElemIO ElemArrayRead)
                   "prim__arraySet" => hk (HookElemIO (ElemArrayMut MutWrite)); _ => Nothing
                 else Nothing
  "Linear"    => if b.text == "String" && c.text == "Iterator" then case leaf.text of
                   "cursorAt"        => pureRt SymStrScalarAt
                   "cursorRest"      => pureRt SymStrDropBytes
                   "cursorEnd"       => pureRt SymStrBytesLength
                   "cursorWidth"     => pureRt SymStrScalarBytes
                   "strCharAt"       => hk (HookStrNat StrCharAt)
                   _                 => Nothing
                 else Nothing
  "Decidable" => if b.text == "Equality" && c.text == "Core" && leaf.text == "decEq" then Just (FnDecEq DecEqCore) else Nothing
  _           => Nothing
classifyExact _ _ = Nothing

refuseSysNs : List Ident -> Maybe KnownFn
refuseSysNs ns =
  if hasNsPrefix2 "System" "Concurrency" ns then hk refuseThr
  else if hasNsPrefix2 "System" "Signal" ns then hk refuseSig else Nothing

public export
Eq StrNatHook where
  StrFastConcat == StrFastConcat = True; StrFastPack == StrFastPack = True
  StrFastUnpack == StrFastUnpack = True; StrIsPrefixOf == StrIsPrefixOf = True
  StrIsSuffixOf == StrIsSuffixOf = True; StrUnlines == StrUnlines = True
  StrJoinBy == StrJoinBy = True; StrCharAt == StrCharAt = True
  NatCmp == NatCmp = True; _ == _ = False

public export
Eq FinHook where
  FinToBig == FinToBig = True; FinWeaken a == FinWeaken b = a == b; FinLast == FinLast = True
  FinShift == FinShift = True; FinFromNat == FinFromNat = True; FinNatToFin == FinNatToFin = True
  FinStrengthen == FinStrengthen = True; _ == _ = False

public export
Eq ElemHook where
  ElemNewArray == ElemNewArray = True; ElemArrayRead == ElemArrayRead = True
  ElemArrayMut a == ElemArrayMut b = a == b; ElemArraySwap == ElemArraySwap = True
  ElemNewIORef == ElemNewIORef = True; ElemReadIORef == ElemReadIORef = True
  ElemWriteIORef == ElemWriteIORef = True; _ == _ = False

public export
Eq KnownControl where
  CtrlAnd == CtrlAnd = True; CtrlOr == CtrlOr = True; CtrlIfThenElse == CtrlIfThenElse = True
  CtrlEither == CtrlEither = True; CtrlMaybe == CtrlMaybe = True; CtrlFromPrim == CtrlFromPrim = True
  CtrlToPrim == CtrlToPrim = True; CtrlIOPure == CtrlIOPure = True; CtrlIOBind == CtrlIOBind = True
  CtrlIOMap == CtrlIOMap = True; _ == _ = False

public export
Eq DecEqKind where
  DecEqCore == DecEqCore = True; DecEqStd == DecEqStd = True; DecEqFin == DecEqFin = True
  FastArrIdx1D == FastArrIdx1D = True; _ == _ = False

public export
Eq FastFoldKind where
  FastConcat == FastConcat = True; FastConcatMap == FastConcatMap = True
  FastFoldMap == FastFoldMap = True; _ == _ = False

public export
Eq ExternalHook where
  HookDirectRt a == HookDirectRt b = a == b; HookPureRt a == HookPureRt b = a == b
  HookSimple o1 t1 i1 c1 == HookSimple o2 t2 i2 c2 = o1 == o2 && t1 == t2 && i1 == i2 && c1 == c2
  HookElemIO a == HookElemIO b = a == b; HookExit == HookExit = True
  HookStrNat a == HookStrNat b = a == b; HookFin a == HookFin b = a == b
  HookHandleNull == HookHandleNull = True; HookHandleNullTyped == HookHandleNullTyped = True
  HookHandleIdentityTyped == HookHandleIdentityTyped = True; HookHandleGetString == HookHandleGetString = True
  HookHandleFree == HookHandleFree = True; HookDeprecated a == HookDeprecated b = a == b
  HookRefuse k1 p1 s1 g1 == HookRefuse k2 p2 s2 g2 =
    refusalKindName k1 == refusalKindName k2 && p1 == p2 && s1 == s2 && g1 == g2
  _ == _ = False

public export
Eq KnownFn where
  FnControl a == FnControl b = a == b; FnDecEq a == FnDecEq b = a == b
  FnFastFold a == FnFastFold b = a == b; FnHook a == FnHook b = a == b
  FnCoercion == FnCoercion = True; FnAssertion == FnAssertion = True; FnUnsafePerformIO == FnUnsafePerformIO = True
  _ == _ = False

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
