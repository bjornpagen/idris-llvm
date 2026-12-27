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
import UOp.Types

%default total

public export
data BufHook
  = BufSize | BufNew | BufGet BufScalarKind | BufSet BufScalarKind
  | BufCopy | BufSetString | BufGetString | BufFileIO PlainSym

public export
bufHookArity : BufHook -> Nat
bufHookArity BufSize       = 1; bufHookArity BufNew       = 1
bufHookArity (BufGet _)    = 2; bufHookArity (BufSet _)   = 3
bufHookArity BufCopy       = 5; bufHookArity BufSetString = 3
bufHookArity BufGetString  = 3; bufHookArity (BufFileIO _)= 4

public export
data StrNatHook
  = StrByteLen | StrFastConcat | StrFastPack | StrFastUnpack | StrIsPrefixOf | StrCharAt
  | NatFromBig | NatToBig | NatPlus | NatMinus | NatMult | NatEq | NatCmp | NatLte | NatDivMod PlainSym

public export
strNatArity : StrNatHook -> Nat
strNatArity StrIsPrefixOf = 2; strNatArity StrCharAt = 2
strNatArity NatPlus       = 2; strNatArity NatMinus = 2; strNatArity NatMult = 2
strNatArity NatEq         = 2; strNatArity NatCmp   = 2; strNatArity NatLte  = 2
strNatArity (NatDivMod _) = 2; strNatArity _        = 1

public export
data FinHook = FinToBig | FinWeaken Nat | FinLast | FinShift | FinFromNat | FinNatToFin | FinStrengthen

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
  = CtrlAnd | CtrlOr | CtrlIfThenElse | CtrlEither | CtrlMaybe
  | CtrlFromPrim | CtrlToPrim | CtrlIOPure | CtrlIOBind | CtrlIOMap

||| Fast-path overrides (`DecEq` on Nat/Fin and 1D `Array.Core` ops) with fallback to regular lowering.
public export
data DecEqKind = DecEqCore | DecEqStd | DecEqFin | FastArrIdx1D

||| Recognized runtime external primitives vs trust-gated and refused names.
public export
data ExternalHook
  = HookDirectRt PlainSym | HookPureRt PlainSym | HookConstStr String
  | HookGetChar | HookExit | HookConstI64 Integer | HookConstIOI64 Integer | HookNoOpIO | HookDirEntryError
  | HookOsClockValid | HookOsClockPart ClockPart
  | HookNewArray | HookArrayGet | HookArraySet | HookArrayExchange | HookArraySwap
  | HookNewIORef | HookReadIORef | HookWriteIORef
  | HookBuf BufHook | HookStrNat StrNatHook | HookFin FinHook
  | HookHandleNull | HookHandleNullTyped | HookHandleIdentityTyped | HookHandleGetString | HookHandleFree
  | HookRefuse RefusalKind String String String | HookDeprecated String

||| Closed boundary classification of any recognized Idris function `Name`.
public export
data KnownFn = FnControl KnownControl | FnDecEq DecEqKind | FnHook ExternalHook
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
  "prim__readBufferData" => hk (HookBuf (BufFileIO (plainSym SymIoReadBytes))); "prim__writeBufferData" => hk (HookBuf (BufFileIO (plainSym SymIoWriteBytes))); _ => Nothing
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
    "prim__getNullAnyPtr" => hk (HookConstI64 (-1)); "prim__nullAnyPtr" => hk HookHandleNull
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
      "prim__getStr" => rt SymIoGetLine; "prim__getChar" => hk HookGetChar
      "prim__onCollectAny" => hk refuseFin; "prim__onCollect" => hk refuseFin
      "onCollectAny" => hk refuseFin; "onCollect" => hk refuseFin
      "prim__getString" => hk HookHandleGetString; "prim__fork" => hk refuseThr; "fork" => hk refuseThr
      "prim__threadWait" => hk refuseThr; "threadWait" => hk refuseThr; _ => Nothing
    "Types" => case leaf.text of
      "either" => ctrl CtrlEither; "maybe" => ctrl CtrlMaybe
      "fastConcat" => hk (HookStrNat StrFastConcat); "fastPack" => hk (HookStrNat StrFastPack); "pack" => hk (HookStrNat StrFastPack)
      "fastUnpack" => hk (HookStrNat StrFastUnpack); "unpack" => hk (HookStrNat StrFastUnpack)
      "integerToNat" => hk (HookStrNat NatFromBig); "prim__integerToNat" => hk (HookStrNat NatFromBig)
      "natToInteger" => hk (HookStrNat NatToBig); "plus" => hk (HookStrNat NatPlus); "minus" => hk (HookStrNat NatMinus)
      "mult" => hk (HookStrNat NatMult); "equalNat" => hk (HookStrNat NatEq); "compareNat" => hk (HookStrNat NatCmp); _ => Nothing
    _ => Nothing
  "Array" => if b.text == "Core" then case leaf.text of
               "exchangeRaw" => hk HookArrayExchange; "swapSlots" => hk HookArraySwap
               "!!" => Just (FnDecEq FastArrIdx1D); _ => Nothing
             else Nothing
  "Data" => case b.text of
    "String" => if leaf.text == "isPrefixOf" then hk (HookStrNat StrIsPrefixOf) else Nothing
    "Nat" => case leaf.text of
      "lte" => hk (HookStrNat NatLte); "divNatNZ" => hk (HookStrNat (NatDivMod (plainSym SymBigDiv)))
      "modNatNZ" => hk (HookStrNat (NatDivMod (plainSym SymBigMod))); _ => Nothing
    "Buffer" => classifyBufLeaf leaf.text
    "IORef"  => case leaf.text of
      "prim__newIORef" => hk HookNewIORef; "prim__readIORef" => hk HookReadIORef; "prim__writeIORef" => hk HookWriteIORef; _ => Nothing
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

eqBufScalar : BufScalarKind -> BufScalarKind -> Bool
eqBufScalar BSByte BSByte = True; eqBufScalar BSIntNative BSIntNative = True; eqBufScalar BSDouble BSDouble = True
eqBufScalar (BSBits a) (BSBits b) = a == b; eqBufScalar (BSInt a) (BSInt b) = a == b
eqBufScalar _ _ = False

bufKey : BufHook -> (Nat, Maybe BufScalarKind, Maybe PlainSym)
bufKey BufSize         = (0, Nothing, Nothing); bufKey BufNew          = (1, Nothing, Nothing)
bufKey BufCopy         = (2, Nothing, Nothing); bufKey BufSetString    = (3, Nothing, Nothing)
bufKey BufGetString    = (4, Nothing, Nothing); bufKey (BufGet a)      = (5, Just a, Nothing)
bufKey (BufSet a)      = (6, Just a, Nothing);  bufKey (BufFileIO a)   = (7, Nothing, Just a)

public export
Eq BufHook where
  a == b = let (ta, ka, sa) = bufKey a; (tb, kb, sb) = bufKey b in
    ta == tb && sa == sb && case (ka, kb) of (Nothing, Nothing) => True; (Just x, Just y) => eqBufScalar x y; _ => False

strNatTag : StrNatHook -> (Nat, Maybe PlainSym)
strNatTag StrByteLen    = (0, Nothing); strNatTag StrFastConcat = (1, Nothing); strNatTag StrFastPack   = (2, Nothing)
strNatTag StrFastUnpack = (3, Nothing); strNatTag StrIsPrefixOf = (4, Nothing); strNatTag StrCharAt     = (5, Nothing)
strNatTag NatFromBig    = (6, Nothing); strNatTag NatToBig      = (7, Nothing); strNatTag NatPlus       = (8, Nothing)
strNatTag NatMinus      = (9, Nothing); strNatTag NatMult       = (10, Nothing); strNatTag NatEq        = (11, Nothing)
strNatTag NatCmp        = (12, Nothing); strNatTag NatLte       = (13, Nothing); strNatTag (NatDivMod a) = (14, Just a)

public export
Eq StrNatHook where
  a == b = strNatTag a == strNatTag b

finTag : FinHook -> (Nat, Nat)
finTag FinToBig = (0, 0); finTag (FinWeaken a) = (1, a); finTag FinLast = (2, 0)
finTag FinShift = (3, 0); finTag FinFromNat = (4, 0); finTag FinNatToFin = (5, 0); finTag FinStrengthen = (6, 0)

public export
Eq FinHook where
  a == b = finTag a == finTag b

public export
Eq ClockPart where
  ClockSecond == ClockSecond = True; ClockNanosecond == ClockNanosecond = True; _ == _ = False

ctrlTag : KnownControl -> Nat
ctrlTag CtrlAnd = 0; ctrlTag CtrlOr = 1; ctrlTag CtrlIfThenElse = 2; ctrlTag CtrlEither = 3; ctrlTag CtrlMaybe = 4
ctrlTag CtrlFromPrim = 5; ctrlTag CtrlToPrim = 6; ctrlTag CtrlIOPure = 7; ctrlTag CtrlIOBind = 8; ctrlTag CtrlIOMap = 9

public export
Eq KnownControl where
  a == b = ctrlTag a == ctrlTag b

decEqTag : DecEqKind -> Nat
decEqTag DecEqCore = 0; decEqTag DecEqStd = 1; decEqTag DecEqFin = 2; decEqTag FastArrIdx1D = 3

public export
Eq DecEqKind where
  a == b = decEqTag a == decEqTag b

public export
Eq ExternalHook where
  HookDirectRt a == HookDirectRt b = a == b; HookPureRt a == HookPureRt b = a == b
  HookConstStr a == HookConstStr b = a == b; HookGetChar == HookGetChar = True
  HookExit == HookExit = True; HookConstI64 a == HookConstI64 b = a == b
  HookConstIOI64 a == HookConstIOI64 b = a == b; HookNoOpIO == HookNoOpIO = True
  HookDirEntryError == HookDirEntryError = True; HookOsClockValid == HookOsClockValid = True
  HookOsClockPart a == HookOsClockPart b = a == b; HookNewArray == HookNewArray = True
  HookArrayGet == HookArrayGet = True; HookArraySet == HookArraySet = True
  HookArrayExchange == HookArrayExchange = True; HookArraySwap == HookArraySwap = True
  HookNewIORef == HookNewIORef = True; HookReadIORef == HookReadIORef = True
  HookWriteIORef == HookWriteIORef = True; HookBuf a == HookBuf b = a == b
  HookStrNat a == HookStrNat b = a == b; HookFin a == HookFin b = a == b
  HookHandleNull == HookHandleNull = True; HookHandleNullTyped == HookHandleNullTyped = True
  HookHandleIdentityTyped == HookHandleIdentityTyped = True
  HookHandleGetString == HookHandleGetString = True; HookHandleFree == HookHandleFree = True
  HookRefuse k1 p1 s1 g1 == HookRefuse k2 p2 s2 g2 =
    refusalKindName k1 == refusalKindName k2 && p1 == p2 && s1 == s2 && g1 == g2
  HookDeprecated a == HookDeprecated b = a == b; _ == _ = False

public export
Eq KnownFn where
  FnControl a == FnControl b = a == b; FnDecEq a == FnDecEq b = a == b
  FnHook a == FnHook b = a == b; FnCoercion == FnCoercion = True
  FnAssertion == FnAssertion = True; FnUnsafePerformIO == FnUnsafePerformIO = True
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
