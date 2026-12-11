-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Single-source external runtime hook registry and refusal classifier.
module Front.Prims.Hooks

import Core.Name
import Data.List
import Data.String
import Front.Diag
import Front.Prims.Types
import UOp.Bits
import UOp.Op
import UOp.Types

%default total

||| Uniform descriptor for a direct `PrimIO` or pure external C runtime call.
public export
record DirectRtHook where
  constructor MkRtHook
  cSymName : String
  argTys   : List Ty
  retTy    : Ty

public export
data BufHook
  = BufSize | BufNew | BufGet BufScalarKind | BufSet BufScalarKind
  | BufCopy | BufSetString | BufGetString | BufFileIO String

public export
data StrNatHook
  = StrByteLen | StrFastConcat | StrFastPack | StrFastUnpack
  | NatFromBig | NatToBig | NatPlus | NatMinus | NatMult | NatEq | NatCmp | NatLte

public export
strNatArity : StrNatHook -> Nat
strNatArity NatPlus  = 2
strNatArity NatMinus = 2
strNatArity NatMult  = 2
strNatArity NatEq    = 2
strNatArity NatCmp   = 2
strNatArity NatLte   = 2
strNatArity _        = 1

public export
data FinHook = FinId Nat Nat | FinShift | FinFromNat

||| Recognized runtime external primitives vs trust-gated and refused names.
public export
data ExternalHook
  = HookDirectRt DirectRtHook
  | HookPureRt DirectRtHook
  | HookConstStr String
  | HookGetChar
  | HookExit
  | HookExitWith
  | HookConstI64 Integer
  | HookConstIOI64 Integer
  | HookNoOpIO
  | HookOsClockValid
  | HookOsClockPart AluOp
  | HookNewArray | HookArrayGet | HookArraySet
  | HookNewIORef | HookReadIORef | HookWriteIORef
  | HookBuf BufHook
  | HookStrNat StrNatHook
  | HookFin FinHook
  | HookHandleNull | HookHandleNullTyped | HookHandleIdentityTyped | HookHandleGetString | HookHandleFree
  | HookUnsafePerformIO
  | HookAssert String
  | HookRefuseEscape
  | HookRefuse RefusalKind String String String
  | HookDeprecated String

public export
hookUsesRefFc : ExternalHook -> Bool
hookUsesRefFc HookRefuseEscape    = True
hookUsesRefFc HookUnsafePerformIO = True
hookUsesRefFc (HookAssert _)      = True
hookUsesRefFc _                   = False

i64 : Ty
i64 = TInt W64 Signed

pref : String -> List (String, a) -> List (String, a)
pref p = map (\(k, v) => (p ++ k, v))

refuseFin, refuseRaw, refuseThr, refuseProc, refuseSig : ExternalHook
refuseFin  = HookRefuse RefFinalizer "GC finalizer " " is forbidden in counted memory"
               "remove finalizer registration; resources are released deterministically by reference counting"
refuseRaw  = HookRefuse RefRawPointer "raw pointer primitive " " is forbidden in the strict subset"
               "replace raw C memory allocation with typed Idris values or buffers"
refuseThr  = HookRefuse RefThreads "thread primitive " " is not supported" "remove System.Concurrency thread calls"
refuseProc = HookRefuse RefProcess "process primitive " " is not supported" "remove subprocess spawning calls"
refuseSig  = HookRefuse RefSignal "signal primitive " " is not supported" "remove POSIX signal handling calls"

directRtTable : List (String, DirectRtHook)
directRtTable =
  let rt = \c, as, r => MkRtHook c as r in
  pref "Prelude.IO.prim__"
    [ ("putStr", rt "idris_rt_io_put_str" [TStr] TUnit), ("putChar", rt "idris_rt_io_put_char" [TChar] TUnit)
    , ("getStr", rt "idris_rt_io_get_line" [] TStr) ]
  ++ pref "System.File."
    [ ("Handle.prim__open",        rt "idris_rt_io_file_open" [TStr, TStr] i64)
    , ("Handle.prim__close",       rt "idris_rt_io_file_close" [i64] TUnit)
    , ("Error.prim__error",        rt "idris_rt_io_file_error" [i64] i64)
    , ("Error.prim__fileErrno",    rt "idris_rt_io_file_errno" [] i64)
    , ("ReadWrite.prim__readLine",   rt "idris_rt_io_file_read_line" [i64] i64)
    , ("ReadWrite.prim__readChars",  rt "idris_rt_io_file_read_chars" [i64, i64] i64)
    , ("ReadWrite.prim__readChar",   rt "idris_rt_io_file_read_char" [i64] i64)
    , ("ReadWrite.prim__writeLine",  rt "idris_rt_io_file_write_line" [i64, TStr] i64)
    , ("ReadWrite.prim__eof",        rt "idris_rt_io_eof" [i64] i64)
    , ("ReadWrite.prim__seekLine",   rt "idris_rt_io_file_seek_line" [i64] i64)
    , ("ReadWrite.prim__removeFile", rt "idris_rt_io_file_remove" [TStr] i64)
    , ("Process.prim__flush",        rt "idris_rt_io_file_flush" [i64] i64)
    , ("Meta.prim__fileSize",        rt "idris_rt_io_file_size" [i64] i64)
    , ("Meta.prim__fPoll",           rt "idris_rt_io_file_poll" [i64] i64)
    , ("Meta.prim__fileIsTTY",       rt "idris_rt_io_file_is_tty" [i64] i64)
    , ("Meta.prim__fileTime",        rt "idris_rt_io_file_time" [i64] i64)
    , ("Meta.prim__filetimeAccessTimeSec",    rt "idris_rt_handle_file_time_atime_sec" [i64] i64)
    , ("Meta.prim__filetimeAccessTimeNsec",   rt "idris_rt_handle_file_time_atime_nsec" [i64] i64)
    , ("Meta.prim__filetimeModifiedTimeSec",  rt "idris_rt_handle_file_time_mtime_sec" [i64] i64)
    , ("Meta.prim__filetimeModifiedTimeNsec", rt "idris_rt_handle_file_time_mtime_nsec" [i64] i64)
    , ("Meta.prim__filetimeStatusTimeSec",    rt "idris_rt_handle_file_time_ctime_sec" [i64] i64)
    , ("Meta.prim__filetimeStatusTimeNsec",   rt "idris_rt_handle_file_time_ctime_nsec" [i64] i64)
    , ("Permissions.prim__chmod",    rt "idris_rt_io_file_chmod" [TStr, i64] i64) ]
  ++ pref "System.Directory.prim__"
    [ ("currentDir", rt "idris_rt_io_dir_current" [] i64), ("changeDir", rt "idris_rt_io_dir_change" [TStr] i64)
    , ("createDir",  rt "idris_rt_io_dir_create" [TStr] i64), ("removeDir", rt "idris_rt_io_dir_remove" [TStr] TUnit)
    , ("openDir",    rt "idris_rt_io_dir_open" [TStr] i64), ("closeDir", rt "idris_rt_io_dir_close" [i64] TUnit)
    , ("dirEntry",   rt "idris_rt_io_dir_entry" [i64] i64), ("dirEntryError", rt "idris_rt_io_errno" [] i64) ]
  ++ pref "System.prim__"
    [ ("getArgCount", rt "idris_rt_io_arg_count" [] i64), ("getArg", rt "idris_rt_io_arg" [i64] TStr)
    , ("getEnv", rt "idris_rt_io_env_get" [TStr] i64), ("getEnvPair", rt "idris_rt_io_env_pair" [i64] i64)
    , ("setEnv", rt "idris_rt_io_env_set" [TStr, TStr, i64] i64), ("unsetEnv", rt "idris_rt_io_env_unset" [TStr] i64)
    , ("sleep", rt "idris_rt_io_sleep" [i64] TUnit), ("usleep", rt "idris_rt_io_usleep" [i64] TUnit)
    , ("time", rt "idris_rt_io_time" [] i64), ("getPID", rt "idris_rt_io_pid" [] i64)
    , ("enableRawMode", rt "idris_rt_io_term_raw" [] i64), ("resetRawMode", rt "idris_rt_io_term_reset" [] TUnit) ]
  ++ [ ("System.Term.prim__getTermCols",         rt "idris_rt_io_term_cols" [] i64)
     , ("System.Term.prim__getTermLines",        rt "idris_rt_io_term_lines" [] i64)
     , ("System.Errno.prim__getErrno",           rt "idris_rt_io_errno" [] i64)
     , ("System.Errno.prim__strerror",           rt "idris_rt_io_strerror" [i64] TStr)
     , ("System.Clock.prim__clockTimeMonotonic", rt "idris_rt_io_clock_monotonic" [] i64)
     , ("System.Clock.prim__clockTimeUtc",       rt "idris_rt_io_clock_utc" [] i64)
     , ("System.Clock.prim__clockTimeProcess",   rt "idris_rt_io_clock_process" [] i64)
     , ("System.Clock.prim__clockTimeThread",    rt "idris_rt_io_clock_thread" [] i64)
     , ("System.Info.prim__getNProcessors",      rt "idris_rt_io_n_processors" [] i64) ]

bufScalarHooks : List (String, ExternalHook)
bufScalarHooks = concatMap (\(nm, k) =>
  [ ("Data.Buffer.prim__get" ++ nm, HookBuf (BufGet k))
  , ("Data.Buffer.prim__set" ++ nm, HookBuf (BufSet k)) ])
  [ ("Byte", BSByte), ("Bits8", BSBits W8), ("Bits16", BSBits W16), ("Bits32", BSBits W32)
  , ("Bits64", BSBits W64), ("Int8", BSInt W8), ("Int16", BSInt W16), ("Int32", BSInt W32)
  , ("Int64", BSInt W64), ("Int", BSIntNative), ("Double", BSDouble) ]

exactHookTable : List (String, ExternalHook)
exactHookTable =
  [ ("Prelude.IO.prim__getChar",               HookGetChar)
  , ("System.Info.prim__os",                   HookConstStr "darwin")
  , ("System.Info.prim__codegen",              HookConstStr "idris-llvm")
  , ("Linear.String.Iterator.prim__scalarAt",  HookPureRt (MkRtHook "idris_rt_str_scalar_at" [TStr, i64] TChar))
  , ("Linear.String.Iterator.prim__dropBytes", HookPureRt (MkRtHook "idris_rt_str_drop_bytes" [TStr, i64] TStr))
  , ("Linear.String.Iterator.scalarBytes",     HookPureRt (MkRtHook "idris_rt_str_scalar_bytes" [TChar] i64))
  , ("System.prim__exit", HookExit), ("System.exitWith", HookExitWith)
  , ("System.File.Virtual.prim__stdin",  HookConstI64 0)
  , ("System.File.Virtual.prim__stdout", HookConstI64 1)
  , ("System.File.Virtual.prim__stderr", HookConstI64 2)
  , ("PrimIO.prim__getNullAnyPtr",       HookConstI64 (-1))
  , ("System.Clock.prim__clockTimeGcCpu",    HookConstIOI64 (-1))
  , ("System.Clock.prim__clockTimeGcReal",   HookConstIOI64 (-1))
  , ("System.Term.prim__setupTerm",          HookNoOpIO)
  , ("System.Clock.prim__osClockValid",      HookOsClockValid)
  , ("System.Clock.prim__osClockSecond",     HookOsClockPart AluEuclidDiv)
  , ("System.Clock.prim__osClockNanosecond", HookOsClockPart AluEuclidMod)
  , ("Data.IOArray.Prims.prim__newArray", HookNewArray)
  , ("Data.IOArray.Prims.prim__arrayGet", HookArrayGet)
  , ("Data.IOArray.Prims.prim__arraySet", HookArraySet)
  , ("Data.IORef.prim__newIORef",   HookNewIORef)
  , ("Data.IORef.prim__readIORef",  HookReadIORef)
  , ("Data.IORef.prim__writeIORef", HookWriteIORef)
  , ("Data.Buffer.stringByteLength", HookStrNat StrByteLen)
  , ("Data.Buffer.prim__bufferSize", HookBuf BufSize)
  , ("Data.Buffer.prim__newBuffer",  HookBuf BufNew)
  , ("Data.Buffer.prim__copyData",   HookBuf BufCopy)
  , ("Data.Buffer.prim__setString",  HookBuf BufSetString)
  , ("Data.Buffer.prim__getString",  HookBuf BufGetString)
  , ("System.File.Buffer.prim__readBufferData",  HookBuf (BufFileIO "idris_rt_io_read_bytes"))
  , ("System.File.Buffer.prim__writeBufferData", HookBuf (BufFileIO "idris_rt_io_write_bytes"))
  ] ++ bufScalarHooks ++
  pref "Prelude.Types."
    [ ("fastConcat", HookStrNat StrFastConcat), ("fastPack", HookStrNat StrFastPack)
    , ("pack", HookStrNat StrFastPack), ("fastUnpack", HookStrNat StrFastUnpack)
    , ("unpack", HookStrNat StrFastUnpack), ("integerToNat", HookStrNat NatFromBig)
    , ("prim__integerToNat", HookStrNat NatFromBig), ("natToInteger", HookStrNat NatToBig)
    , ("plus", HookStrNat NatPlus), ("minus", HookStrNat NatMinus), ("mult", HookStrNat NatMult)
    , ("equalNat", HookStrNat NatEq), ("compareNat", HookStrNat NatCmp) ] ++
  [ ("Data.Nat.lte", HookStrNat NatLte) ] ++
  pref "Data.Fin."
    [ ("finToNat", HookFin (FinId 2 1)), ("finToInteger", HookFin (FinId 2 1))
    , ("weaken", HookFin (FinId 2 1)), ("weakenN", HookFin (FinId 3 2))
    , ("last", HookFin (FinId 1 0)), ("shift", HookFin FinShift)
    , ("natToFinLT", HookFin FinFromNat), ("natToFinLt", HookFin FinFromNat) ] ++
  [ ("PrimIO.prim__nullAnyPtr", HookHandleNull), ("PrimIO.prim__nullPtr", HookHandleNullTyped)
  , ("PrimIO.prim__forgetPtr", HookHandleIdentityTyped), ("PrimIO.prim__castPtr", HookHandleIdentityTyped)
  , ("Prelude.IO.prim__getString", HookHandleGetString), ("System.FFI.prim__free", HookHandleFree)
  , ("PrimIO.unsafePerformIO", HookUnsafePerformIO)
  , ("PrimIO.unsafeCreateWorld",  HookRefuse RefLibrary "PrimIO.unsafeCreateWorld is forbidden in the strict subset" "" "do not forge %World tokens")
  , ("PrimIO.unsafeDestroyWorld", HookRefuse RefLibrary "PrimIO.unsafeDestroyWorld is forbidden in the strict subset" "" "do not discard %World tokens")
  , ("Builtin.assert_total", HookAssert "Builtin.assert_total")
  , ("Builtin.assert_smaller", HookAssert "Builtin.assert_smaller")
  , ("Builtin.assert_linear", HookRefuseEscape), ("Builtin.believe_me", HookRefuseEscape)
  , ("System.FFI.malloc", refuseRaw), ("System.FFI.prim__malloc", refuseRaw)
  , ("System.FFI.prim__getField", refuseRaw), ("System.FFI.prim__setField", refuseRaw)
  , ("Prelude.IO.onCollectAny", refuseFin), ("Prelude.IO.onCollect", refuseFin)
  , ("Prelude.IO.prim__onCollectAny", refuseFin), ("Prelude.IO.prim__onCollect", refuseFin)
  , ("Prelude.IO.prim__fork", refuseThr), ("Prelude.IO.fork", refuseThr)
  , ("Prelude.IO.prim__threadWait", refuseThr), ("Prelude.IO.threadWait", refuseThr)
  , ("System.prim__system", refuseProc), ("System.system", refuseProc)
  , ("System.File.Process.prim__popen", refuseProc), ("System.File.Process.prim__pclose", refuseProc)
  , ("System.File.Process.prim__popen2", refuseProc)
  , ("Data.Buffer.getByte", HookDeprecated "getBits8"), ("Data.Buffer.setByte", HookDeprecated "setBits8") ]

baseHookTable : List (String, ExternalHook)
baseHookTable =
  [ ("prim__believe_me", HookRefuseEscape)
  , ("prim__onCollectAny", refuseFin), ("prim__onCollect", refuseFin)
  , ("onCollectAny", refuseFin), ("onCollect", refuseFin)
  , ("prim__putStr",  HookDirectRt (MkRtHook "idris_rt_io_put_str" [TStr] TUnit))
  , ("prim__putChar", HookDirectRt (MkRtHook "idris_rt_io_put_char" [TChar] TUnit))
  , ("prim__getStr",  HookDirectRt (MkRtHook "idris_rt_io_get_line" [] TStr))
  , ("prim__getChar", HookGetChar), ("prim__exit", HookExit) ]

||| Parse a full Idris `Name` once at the boundary into a closed `ExternalHook`.
public export
classifyExternalName : Name -> Maybe ExternalHook
classifyExternalName n =
  let full = show n in
  map HookDirectRt (lookup full directRtTable)
    <|> lookup full exactHookTable
    <|> lookup (nameRoot n) baseHookTable
    <|> (if isPrefixOf "System.Concurrency." full then Just refuseThr
         else if isPrefixOf "System.Signal." full then Just refuseSig
         else Nothing)
