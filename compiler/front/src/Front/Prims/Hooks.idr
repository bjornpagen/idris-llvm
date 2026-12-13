-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Single-source zero-`show` structured classifier for known control forms,
||| DecEq fast paths, external runtime hooks, and strict-subset refusals.
module Front.Prims.Hooks

import Core.Name
import Core.Name.Ident
import Data.List
import Data.String
import Front.Diag
import Front.Prims.Types
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Types

%default total

||| Frontend argument types for any canonical `BuiltinSym`, lowering `THandle`
||| parameters to signed 64-bit integers (`ti64`).
public export
builtinFrontArgTys : BuiltinSym -> List Ty
builtinFrontArgTys bs = map ((\t => case t of THandle => ti64; other => other) . fst) (builtinExtSym bs).params

public export
data BufHook
  = BufSize | BufNew | BufGet BufScalarKind | BufSet BufScalarKind
  | BufCopy | BufSetString | BufGetString | BufFileIO BuiltinSym

public export
bufHookArity : BufHook -> Nat
bufHookArity BufSize       = 1; bufHookArity BufNew       = 1
bufHookArity (BufGet _)    = 2; bufHookArity (BufSet _)   = 3
bufHookArity BufCopy       = 5; bufHookArity BufSetString = 3
bufHookArity BufGetString  = 3; bufHookArity (BufFileIO _)= 4

public export
data StrNatHook
  = StrByteLen | StrFastConcat | StrFastPack | StrFastUnpack
  | NatFromBig | NatToBig | NatPlus | NatMinus | NatMult | NatEq | NatCmp | NatLte | NatDivMod BuiltinSym

public export
strNatArity : StrNatHook -> Nat
strNatArity NatPlus       = 2; strNatArity NatMinus = 2; strNatArity NatMult = 2
strNatArity NatEq         = 2; strNatArity NatCmp   = 2; strNatArity NatLte  = 2
strNatArity (NatDivMod _) = 2; strNatArity _        = 1

public export
data FinHook = FinId Nat Nat | FinShift | FinFromNat

||| Closed selector for OSClock decomposition into seconds vs nanoseconds.
public export
data ClockPart = ClockSecond | ClockNanosecond

public export
clockPartAluOp : ClockPart -> AluOp
clockPartAluOp ClockSecond     = AluEuclidDiv
clockPartAluOp ClockNanosecond = AluEuclidMod

||| Control-flow and zero-closure IO combinators dispatched directly in tail/IO mode.
public export
data KnownControl
  = CtrlAnd | CtrlOr | CtrlIfThenElse
  | CtrlPrimUnwrap | CtrlIOLift | CtrlIOPure | CtrlIOBind | CtrlIOSeq | CtrlIOMap | CtrlIOIgnore

||| Fast-path overrides (`DecEq` on Nat/Fin and 1D `Array.Core` ops) with fallback to regular lowering.
public export
data DecEqKind = DecEqCore | DecEqStd | DecEqFin | FastArrTab1D | FastArrIdx1D

||| Recognized runtime external primitives vs trust-gated and refused names.
public export
data ExternalHook
  = HookDirectRt BuiltinSym | HookPureRt BuiltinSym | HookConstStr String
  | HookGetChar | HookExit | HookExitWith | HookConstI64 Integer | HookConstIOI64 Integer | HookNoOpIO | HookDirEntryError
  | HookOsClockValid | HookOsClockPart ClockPart
  | HookNewArray | HookArrayGet | HookArraySet | HookArrayExchange | HookArraySwap
  | HookNewIORef | HookReadIORef | HookWriteIORef
  | HookBuf BufHook | HookStrNat StrNatHook | HookFin FinHook
  | HookHandleNull | HookHandleNullTyped | HookHandleIdentityTyped | HookHandleGetString | HookHandleFree
  | HookUnsafePerformIO | HookAssert String | HookRefuseEscape
  | HookRefuse RefusalKind String String String | HookDeprecated String

||| Closed boundary classification of any recognized Idris function `Name`.
public export
data KnownFn = FnControl KnownControl | FnDecEq DecEqKind | FnHook ExternalHook

public export
hookUsesRefFc : ExternalHook -> Bool
hookUsesRefFc HookRefuseEscape = True; hookUsesRefFc HookUnsafePerformIO = True
hookUsesRefFc (HookAssert _) = True;   hookUsesRefFc _ = False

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
rt : BuiltinSym -> Maybe KnownFn
rt = hk . HookDirectRt
pureRt : BuiltinSym -> Maybe KnownFn
pureRt = hk . HookPureRt

bufScalarOf : String -> Maybe BufScalarKind
bufScalarOf "Byte"   = Just BSByte;       bufScalarOf "Bits8"  = Just (BSBits W8)
bufScalarOf "Bits16" = Just (BSBits W16); bufScalarOf "Bits32" = Just (BSBits W32)
bufScalarOf "Bits64" = Just (BSBits W64); bufScalarOf "Int8"   = Just (BSInt W8)
bufScalarOf "Int16"  = Just (BSInt W16);  bufScalarOf "Int32"  = Just (BSInt W32)
bufScalarOf "Int64"  = Just (BSInt W64);  bufScalarOf "Int"    = Just BSIntNative
bufScalarOf "Double" = Just BSDouble;     bufScalarOf _        = Nothing

classifyBufLeaf : String -> Maybe KnownFn
classifyBufLeaf "stringByteLength" = hk (HookStrNat StrByteLen); classifyBufLeaf "prim__bufferSize" = hk (HookBuf BufSize)
classifyBufLeaf "prim__newBuffer"  = hk (HookBuf BufNew);        classifyBufLeaf "prim__copyData"   = hk (HookBuf BufCopy)
classifyBufLeaf "prim__setString"  = hk (HookBuf BufSetString);  classifyBufLeaf "prim__getString"  = hk (HookBuf BufGetString)
classifyBufLeaf "getByte"          = hk (HookDeprecated "getBits8"); classifyBufLeaf "setByte" = hk (HookDeprecated "setBits8")
classifyBufLeaf s =
  if isPrefixOf "prim__get" s then FnHook . HookBuf . BufGet <$> bufScalarOf (substr 9 (length s) s)
  else if isPrefixOf "prim__set" s then FnHook . HookBuf . BufSet <$> bufScalarOf (substr 9 (length s) s)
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
classifySysFile "Virtual"     s = case s of "prim__stdin" => hk (HookConstI64 0); "prim__stdout" => hk (HookConstI64 1); "prim__stderr" => hk (HookConstI64 2); _ => Nothing
classifySysFile "Buffer"      s = case s of
  "prim__readBufferData" => hk (HookBuf (BufFileIO SymIoReadBytes)); "prim__writeBufferData" => hk (HookBuf (BufFileIO SymIoWriteBytes)); _ => Nothing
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
classifyExact [a] leaf =
  if a == known KBuiltin then case leaf.text of
    "assert_total" => hk (HookAssert "Builtin.assert_total"); "assert_smaller" => hk (HookAssert "Builtin.assert_smaller")
    "assert_linear" => hk HookRefuseEscape; "believe_me" => hk HookRefuseEscape; _ => Nothing
  else if a == known KPrimIO then case leaf.text of
    "fromPrim" => ctrl CtrlPrimUnwrap; "toPrim" => ctrl CtrlPrimUnwrap
    "io_pure" => ctrl CtrlIOPure; "prim__io_pure" => ctrl CtrlIOPure
    "io_bind" => ctrl CtrlIOBind; "prim__io_bind" => ctrl CtrlIOBind
    "prim__getNullAnyPtr" => hk (HookConstI64 (-1)); "prim__nullAnyPtr" => hk HookHandleNull
    "prim__nullPtr" => hk HookHandleNullTyped; "prim__forgetPtr" => hk HookHandleIdentityTyped
    "prim__castPtr" => hk HookHandleIdentityTyped; "unsafePerformIO" => hk HookUnsafePerformIO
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
    "exitWith" => hk HookExitWith; "prim__system" => hk refuseProc; "system" => hk refuseProc; _ => Nothing
  else Nothing
classifyExact [b, a] leaf = case a.text of
  "Prelude" => case b.text of
    "Basics" => case leaf.text of
      "&&" => ctrl CtrlAnd; "||" => ctrl CtrlOr; "ifThenElse" => ctrl CtrlIfThenElse; _ => Nothing
    "IO" => case leaf.text of
      "liftIO" => ctrl CtrlIOLift; "liftIO1" => ctrl CtrlIOLift; "primIO" => ctrl CtrlIOLift; "primIO1" => ctrl CtrlIOLift
      "pure" => ctrl CtrlIOPure; ">>=" => ctrl CtrlIOBind; "map" => ctrl CtrlIOMap
      "prim__getString" => hk HookHandleGetString; "prim__fork" => hk refuseThr; "fork" => hk refuseThr
      "prim__threadWait" => hk refuseThr; "threadWait" => hk refuseThr; _ => Nothing
    "Interfaces" => case leaf.text of ">>" => ctrl CtrlIOSeq; "ignore" => ctrl CtrlIOIgnore; _ => Nothing
    "Types" => case leaf.text of
      "fastConcat" => hk (HookStrNat StrFastConcat); "fastPack" => hk (HookStrNat StrFastPack); "pack" => hk (HookStrNat StrFastPack)
      "fastUnpack" => hk (HookStrNat StrFastUnpack); "unpack" => hk (HookStrNat StrFastUnpack)
      "integerToNat" => hk (HookStrNat NatFromBig); "prim__integerToNat" => hk (HookStrNat NatFromBig)
      "natToInteger" => hk (HookStrNat NatToBig); "plus" => hk (HookStrNat NatPlus); "minus" => hk (HookStrNat NatMinus)
      "mult" => hk (HookStrNat NatMult); "equalNat" => hk (HookStrNat NatEq); "compareNat" => hk (HookStrNat NatCmp); _ => Nothing
    _ => Nothing
  "Array" => if b.text == "Core" then case leaf.text of
               "exchangeRaw" => hk HookArrayExchange; "swapSlots" => hk HookArraySwap
               "tabulate" => Just (FnDecEq FastArrTab1D); "!!" => Just (FnDecEq FastArrIdx1D); _ => Nothing
             else Nothing
  "Data" => case b.text of
    "Nat" => case leaf.text of
      "lte" => hk (HookStrNat NatLte); "divNatNZ" => hk (HookStrNat (NatDivMod SymBigDiv))
      "modNatNZ" => hk (HookStrNat (NatDivMod SymBigMod)); _ => Nothing
    "Buffer" => classifyBufLeaf leaf.text
    "IORef"  => case leaf.text of
      "prim__newIORef" => hk HookNewIORef; "prim__readIORef" => hk HookReadIORef; "prim__writeIORef" => hk HookWriteIORef; _ => Nothing
    "Fin" => case leaf.text of
      "finToNat" => hk (HookFin (FinId 2 1)); "finToInteger" => hk (HookFin (FinId 2 1)); "weaken" => hk (HookFin (FinId 2 1))
      "weakenN" => hk (HookFin (FinId 3 2)); "last" => hk (HookFin (FinId 1 0)); "shift" => hk (HookFin FinShift)
      "natToFinLT" => hk (HookFin FinFromNat); "natToFinLt" => hk (HookFin FinFromNat); "decEq" => Just (FnDecEq DecEqFin); _ => Nothing
    _ => Nothing
  "Decidable" => if b.text == "Equality" && leaf.text == "decEq" then Just (FnDecEq DecEqStd) else Nothing
  "System" => case b.text of
    "Directory" => case leaf.text of
      "prim__currentDir" => rt SymIoDirCurrent; "prim__changeDir" => rt SymIoDirChange
      "prim__createDir"  => rt SymIoDirCreate;  "prim__removeDir" => rt SymIoDirRemove
      "prim__openDir"    => rt SymIoDirOpen;    "prim__closeDir"  => rt SymIoDirClose
      "prim__dirEntry"   => rt SymIoDirEntry;   "prim__dirEntryError" => hk HookDirEntryError; _ => Nothing
    "Term"  => case leaf.text of
      "prim__getTermCols" => rt SymIoTermCols; "prim__getTermLines" => rt SymIoTermLines
      "prim__setupTerm" => hk HookNoOpIO; _ => Nothing
    "Errno" => case leaf.text of
      "prim__getErrno" => rt SymIoErrno; "prim__strerror" => rt SymIoStrerror; _ => Nothing
    "Clock" => case leaf.text of
      "prim__clockTimeMonotonic" => rt SymIoClockMonotonic; "prim__clockTimeUtc"    => rt SymIoClockUtc
      "prim__clockTimeProcess"   => rt SymIoClockProcess;   "prim__clockTimeThread" => rt SymIoClockThread
      "prim__clockTimeGcCpu" => hk (HookConstIOI64 (-1)); "prim__clockTimeGcReal" => hk (HookConstIOI64 (-1))
      "prim__osClockValid" => hk HookOsClockValid; "prim__osClockSecond" => hk (HookOsClockPart ClockSecond)
      "prim__osClockNanosecond" => hk (HookOsClockPart ClockNanosecond); _ => Nothing
    "Info" => case leaf.text of
      "prim__getNProcessors" => rt SymIoNProcessors
      "prim__os" => hk (HookConstStr "darwin"); "prim__codegen" => hk (HookConstStr "idris-llvm"); _ => Nothing
    "FFI" => case leaf.text of
      "prim__free" => hk HookHandleFree; "malloc" => hk refuseRaw; "prim__malloc" => hk refuseRaw
      "prim__getField" => hk refuseRaw; "prim__setField" => hk refuseRaw; _ => Nothing
    "Concurrency" => hk refuseThr; "Signal" => hk refuseSig; _ => Nothing
  _ => Nothing
classifyExact [c, b, a] leaf = case a.text of
  "System"    => if b.text == "File" then classifySysFile c.text leaf.text else Nothing
  "Data"      => if b.text == "IOArray" && c.text == "Prims" then case leaf.text of
                   "prim__newArray" => hk HookNewArray; "prim__arrayGet" => hk HookArrayGet; "prim__arraySet" => hk HookArraySet; _ => Nothing
                 else Nothing
  "Linear"    => if b.text == "String" && c.text == "Iterator" then case leaf.text of
                   "prim__scalarAt"  => pureRt SymStrScalarAt
                   "prim__dropBytes" => pureRt SymStrDropBytes
                   "scalarBytes"     => pureRt SymStrScalarBytes
                   _                 => Nothing
                 else Nothing
  "Decidable" => if b.text == "Equality" && c.text == "Core" && leaf.text == "decEq" then Just (FnDecEq DecEqCore) else Nothing
  _           => Nothing
classifyExact _ _ = Nothing

classifyBaseLeaf : String -> Maybe KnownFn
classifyBaseLeaf s = case s of
  "prim__believe_me" => hk HookRefuseEscape; "prim__onCollectAny" => hk refuseFin; "prim__onCollect" => hk refuseFin
  "onCollectAny" => hk refuseFin; "onCollect" => hk refuseFin
  "prim__putStr" => rt SymIoPutStr; "prim__putChar" => rt SymIoPutChar
  "prim__getStr" => rt SymIoGetLine; "prim__getChar" => hk HookGetChar
  "prim__exit" => hk HookExit; _ => Nothing

refuseSysNs : List Ident -> Maybe KnownFn
refuseSysNs ns =
  if hasNsPrefix2 "System" "Concurrency" ns then hk refuseThr
  else if hasNsPrefix2 "System" "Signal" ns then hk refuseSig else Nothing

||| Parse any Idris `Name` ONCE at the boundary into a closed `KnownFn` without `show`.
public export
classifyKnownFn : Name -> Maybe KnownFn
classifyKnownFn n = case splitLeaf n of
  Just (ns, leaf) => classifyExact ns leaf <|> classifyBaseLeaf leaf.text <|> refuseSysNs ns
  Nothing         => refuseSysNs (nameNS n)
