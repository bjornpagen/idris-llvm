-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Closed runtime symbols with a checked wire-code bijection and ABI metadata.
module UOp.ExtSym

import Data.DPair
import Data.List
import Data.SortedMap as SM
import Data.SortedSet as SS
import Decidable.Decidable
import Decidable.Equality
import UOp.Bits
import UOp.Effects
import UOp.Types

%default total

||| Per-argument ownership convention at call and region boundaries.
public export
data OwnershipMode = Borrow | Owned | Unique

public export
DecEq OwnershipMode where
  decEq Owned  Owned  = Yes Refl
  decEq Borrow Borrow = Yes Refl
  decEq Unique Unique = Yes Refl
  decEq Borrow Unique = No (\Refl impossible)
  decEq Borrow Owned  = No (\Refl impossible)
  decEq Owned  Borrow = No (\Refl impossible)
  decEq Owned  Unique = No (\Refl impossible)
  decEq Unique Borrow = No (\Refl impossible)
  decEq Unique Owned  = No (\Refl impossible)

public export
Eq OwnershipMode where
  a == b = isYes (decEq a b)

public export
Show OwnershipMode where
  show Borrow = "borrow"
  show Owned  = "own"
  show Unique = "uniq"

public export
ownershipCode : OwnershipMode -> Bits8
ownershipCode Borrow = 0
ownershipCode Owned  = 1
ownershipCode Unique = 2

public export
ownershipModes : List OwnershipMode
ownershipModes = [Borrow, Owned, Unique]

public export
ownershipFromCode : Bits8 -> Maybe OwnershipMode
ownershipFromCode = decodeCodeTable ownershipCode ownershipModes

||| LLVM memory effect summary for external symbols.
public export
data MemEffect = MemNone | MemRead | MemArgMemRead | MemWrite

public export
Eq MemEffect where
  MemNone       == MemNone       = True
  MemRead       == MemRead       = True
  MemArgMemRead == MemArgMemRead = True
  MemWrite      == MemWrite      = True
  _             == _             = False

||| Parameter schema for a closed runtime builtin: either a fixed parameter list
||| or a homogeneous variadic operand list (used by `SymStrConcat`).
public export
data BuiltinParams
  = FixedParams (List (Ty, OwnershipMode))
  | VariadicParam Ty OwnershipMode

public export
Eq BuiltinParams where
  FixedParams xs    == FixedParams ys    = xs == ys
  VariadicParam t m == VariadicParam u n = t == u && m == n
  _                 == _                 = False

||| Closed runtime ABI.
||| Compiler passes pattern-match `BuiltinSym` directly with zero string comparisons.
public export
data BuiltinSym
  -- 0..11: Core IO, String, BigInt
  = SymIoPutStr | SymIoPutChar | SymIoPutS | SymExit
  | SymStrLength | SymStrBytesLength | SymStrScalarBytes | SymStrFreeze
  | SymBigAdd | SymBigCmp | SymNatFromBig | SymToInt
  -- 16..28: BigInt arithmetic, bitwise & conversions
  | SymBigSub | SymBigMul | SymBigDiv | SymBigMod
  | SymBigNeg | SymBigAnd | SymBigOr | SymBigXor
  | SymBigShl | SymBigShr | SymBigFromDouble | SymBigToDouble | SymBigFromStr
  -- 29..36: String operations & parsing
  | SymStrHead | SymStrTail | SymStrIndex | SymStrReverse
  | SymStrSubstr | SymStrCmp | SymStrToInt | SymStrToDouble
  -- 37..41: Console IO
  | SymIoGetLine | SymIoGetByte | SymIoPutU | SymIoPutF64 | SymIoPutBig
  -- 42..51: Fast BigInt/Word/String/Arg helpers
  | SymBigFromIntS | SymBigFromIntU | SymBigToInt | SymIoArgCount
  | SymIoArg | SymBigPred | SymSmallWord | SymStrScalarAt
  | SymStrDropBytes | SymIoStrerror
  -- 52..57: Buffer & byte IO
  | SymIoBufferCopy | SymIoBufferSetString | SymIoBufferGetString
  | SymIoReadBytes | SymIoWriteBytes | SymIoEof
  -- 58..79: File handle IO & metadata
  | SymIoFileOpen | SymIoFileClose | SymIoFileError | SymIoFileErrno
  | SymIoFileReadLine | SymIoFileReadChars | SymIoFileReadChar | SymIoFileWriteLine
  | SymIoFileFlush | SymIoFileSeekLine | SymIoFileRemove | SymIoFileSize
  | SymIoFilePoll | SymIoFileIsTty | SymIoFileTime
  | SymHandleFileTimeAtimeSec | SymHandleFileTimeAtimeNsec
  | SymHandleFileTimeMtimeSec | SymHandleFileTimeMtimeNsec
  | SymHandleFileTimeCtimeSec | SymHandleFileTimeCtimeNsec
  | SymIoFileChmod
  -- 80..90: Directory & environment IO
  | SymIoDirCurrent | SymIoDirChange | SymIoDirCreate | SymIoDirRemove
  | SymIoDirOpen | SymIoDirClose | SymIoDirEntry
  | SymIoEnvGet | SymIoEnvPair | SymIoEnvSet | SymIoEnvUnset
  -- 91..107: Time, process, terminal, clocks, handles
  | SymIoSleep | SymIoUsleep | SymIoTime | SymIoPid
  | SymIoTermRaw | SymIoTermReset | SymIoTermCols | SymIoTermLines | SymIoErrno
  | SymIoClockMonotonic | SymIoClockUtc | SymIoClockProcess | SymIoClockThread
  | SymHandleString | SymIoHandleFree | SymHandleHoldsString | SymIoNProcessors
  -- 109..119: String concatenation, typed builder append, pipes & jobs
  | SymStrConcat
  | SymStrPutS | SymStrPutC | SymStrPutI | SymStrPutU | SymStrPutD | SymStrPutB
  | SymIoPipeOpen | SymIoPipeClose
  | SymIoGrant | SymIoJobs
  -- 120..123: Native RFC 9861 KT128 (KangarooTwelve)
  | SymKt128Init | SymKt128Update | SymKt128Finalize | SymKt128Oneshot
  | SymPhysicalLink | SymPhysicalInput | SymPhysicalReply

||| Sealed builtin ABI descriptor. Constructible only inside `UOp.ExtSym`
||| via `builtinExtSym`, preventing forged effect or memory summaries.
export
record ExtSym where
  constructor MkExtSym
  esCode      : Bits8
  esName      : String
  esParamSpec : BuiltinParams
  esRet       : Ty
  esEffects   : Effects
  esMem       : MemEffect
  esAllocates : Bool

public export
(.code) : ExtSym -> Bits8
(.code) (MkExtSym c _ _ _ _ _ _) = c

public export
(.name) : ExtSym -> String
(.name) (MkExtSym _ n _ _ _ _ _) = n

public export
(.paramSpec) : ExtSym -> BuiltinParams
(.paramSpec) (MkExtSym _ _ ps _ _ _ _) = ps

public export
(.params) : ExtSym -> List (Ty, OwnershipMode)
(.params) (MkExtSym _ _ (FixedParams ps) _ _ _ _) = ps
(.params) (MkExtSym _ _ (VariadicParam _ _) _ _ _ _) = []

public export
(.ret) : ExtSym -> Ty
(.ret) (MkExtSym _ _ _ r _ _ _) = r

public export
(.effects) : ExtSym -> Effects
(.effects) (MkExtSym _ _ _ _ e _ _) = e

public export
(.mem) : ExtSym -> MemEffect
(.mem) (MkExtSym _ _ _ _ _ m _) = m

public export
(.allocates) : ExtSym -> Bool
(.allocates) (MkExtSym _ _ _ _ _ _ a) = a

||| An ordered builtin can be redundant after its operands are evaluated.
||| This never licenses a floating recipe at construction.
public export
extCanHashCons : ExtSym -> Bool
extCanHashCons s =
     canEliminate s.effects
  && s.mem == MemNone
  && not s.allocates

||| An external write invalidates earlier field, tag and array index reads
||| cached by the statement rewriter. This is independent of observable
||| effects and the eligibility of the call result for value numbering.
public export
extSymInvalidatesHeapReads : ExtSym -> Bool
extSymInvalidatesHeapReads s = s.mem == MemWrite

-- Compact ABI descriptor builders for canonical runtime symbols

public export
ti32 : Ty
ti32 = TInt W32 Signed

public export
ti64 : Ty
ti64 = TInt W64 Signed

public export
tu64 : Ty
tu64 = TInt W64 Unsigned

public export
tu8 : Ty
tu8 = TInt W8 Unsigned

public export
br : Ty -> (Ty, OwnershipMode)
br t = (t, Borrow)

public export
ow : Ty -> (Ty, OwnershipMode)
ow t = (t, Owned)

||| ABI, effect and memory metadata for every builtin.
public export
builtinExtSym : BuiltinSym -> ExtSym
builtinExtSym SymIoPutStr                = MkExtSym 0 "idris_rt_io_put_str" (FixedParams [br TStr]) TUnit effIO MemWrite False
builtinExtSym SymIoPutChar               = MkExtSym 1 "idris_rt_io_put_char" (FixedParams [br TChar]) TUnit effIO MemWrite False
builtinExtSym SymIoPutS                  = MkExtSym 2 "idris_rt_io_put_s" (FixedParams [br ti64]) TUnit effIO MemWrite False
builtinExtSym SymExit                    = MkExtSym 3 "idris_rt_exit" (FixedParams [br tu8]) TUnit effExit MemWrite False
builtinExtSym SymStrLength               = MkExtSym 4 "idris_rt_str_length" (FixedParams [br TStr]) ti64 pureEff MemArgMemRead False
builtinExtSym SymStrBytesLength          = MkExtSym 5 "idris_rt_str_bytes_length" (FixedParams [br TStr]) ti64 pureEff MemArgMemRead False
builtinExtSym SymStrScalarBytes          = MkExtSym 6 "idris_rt_str_scalar_bytes" (FixedParams [br TChar]) ti64 pureEff MemNone False
builtinExtSym SymStrFreeze               = MkExtSym 7 "idris_rt_str_freeze" (FixedParams [ow TBuilder]) TStr pureEff MemWrite False
builtinExtSym SymBigAdd                  = MkExtSym 8 "idris_rt_big_add" (FixedParams [br TBig, br TBig]) TBig pureEff MemWrite True
builtinExtSym SymBigCmp                  = MkExtSym 9 "idris_rt_big_cmp" (FixedParams [br TBig, br TBig]) ti32 pureEff MemRead False
builtinExtSym SymNatFromBig              = MkExtSym 10 "idris_rt_nat_from_big" (FixedParams [br TBig]) TBig pureEff MemWrite False
builtinExtSym SymToInt                   = MkExtSym 11 "idris_rt_to_int" (FixedParams [br TF64]) ti64 pureEff MemNone False
builtinExtSym SymBigSub                  = MkExtSym 16 "idris_rt_big_sub" (FixedParams [br TBig, br TBig]) TBig pureEff MemWrite True
builtinExtSym SymBigMul                  = MkExtSym 17 "idris_rt_big_mul" (FixedParams [br TBig, br TBig]) TBig pureEff MemWrite True
builtinExtSym SymBigDiv                  = MkExtSym 18 "idris_rt_big_div" (FixedParams [br TBig, br TBig]) TBig effCrash MemWrite True
builtinExtSym SymBigMod                  = MkExtSym 19 "idris_rt_big_mod" (FixedParams [br TBig, br TBig]) TBig effCrash MemWrite True
builtinExtSym SymBigNeg                  = MkExtSym 20 "idris_rt_big_neg" (FixedParams [br TBig]) TBig pureEff MemWrite True
builtinExtSym SymBigAnd                  = MkExtSym 21 "idris_rt_big_and" (FixedParams [br TBig, br TBig]) TBig pureEff MemWrite True
builtinExtSym SymBigOr                   = MkExtSym 22 "idris_rt_big_or" (FixedParams [br TBig, br TBig]) TBig pureEff MemWrite True
builtinExtSym SymBigXor                  = MkExtSym 23 "idris_rt_big_xor" (FixedParams [br TBig, br TBig]) TBig pureEff MemWrite True
builtinExtSym SymBigShl                  = MkExtSym 24 "idris_rt_big_shl" (FixedParams [br TBig, br TBig]) TBig pureEff MemWrite True
builtinExtSym SymBigShr                  = MkExtSym 25 "idris_rt_big_shr" (FixedParams [br TBig, br TBig]) TBig pureEff MemWrite True
builtinExtSym SymBigFromDouble           = MkExtSym 26 "idris_rt_big_from_double" (FixedParams [br TF64]) TBig pureEff MemWrite True
builtinExtSym SymBigToDouble             = MkExtSym 27 "idris_rt_big_to_double" (FixedParams [br TBig]) TF64 pureEff MemRead False
builtinExtSym SymBigFromStr              = MkExtSym 28 "idris_rt_big_from_str" (FixedParams [br TStr]) TBig pureEff MemWrite True
builtinExtSym SymStrHead                 = MkExtSym 29 "idris_rt_str_head" (FixedParams [br TStr]) TChar pureEff MemArgMemRead False
builtinExtSym SymStrTail                 = MkExtSym 30 "idris_rt_str_tail" (FixedParams [br TStr]) TStr pureEff MemWrite True
builtinExtSym SymStrIndex                = MkExtSym 31 "idris_rt_str_index" (FixedParams [br TStr, br ti64]) TChar pureEff MemArgMemRead False
builtinExtSym SymStrReverse              = MkExtSym 32 "idris_rt_str_reverse" (FixedParams [br TStr]) TStr pureEff MemWrite True
builtinExtSym SymStrSubstr               = MkExtSym 33 "idris_rt_str_substr" (FixedParams [br TStr, br ti64, br ti64]) TStr pureEff MemWrite True
builtinExtSym SymStrCmp                  = MkExtSym 34 "idris_rt_str_cmp" (FixedParams [br TStr, br TStr]) ti32 pureEff MemRead False
builtinExtSym SymStrToInt                = MkExtSym 35 "idris_rt_str_to_int" (FixedParams [br TStr]) ti64 pureEff MemRead False
builtinExtSym SymStrToDouble             = MkExtSym 36 "idris_rt_str_to_double" (FixedParams [br TStr]) TF64 pureEff MemRead False
builtinExtSym SymIoGetLine               = MkExtSym 37 "idris_rt_io_get_line" (FixedParams []) TStr effIO MemWrite True
builtinExtSym SymIoGetByte               = MkExtSym 38 "idris_rt_io_get_byte" (FixedParams []) ti32 effIO MemWrite False
builtinExtSym SymIoPutU                  = MkExtSym 39 "idris_rt_io_put_u" (FixedParams [br tu64]) TUnit effIO MemWrite False
builtinExtSym SymIoPutF64                = MkExtSym 40 "idris_rt_io_put_f64" (FixedParams [br TF64]) TUnit effIO MemWrite False
builtinExtSym SymIoPutBig                = MkExtSym 41 "idris_rt_io_put_big" (FixedParams [br TBig]) TUnit effIO MemWrite False
builtinExtSym SymBigFromIntS             = MkExtSym 42 "idris_rt_big_from_int_s" (FixedParams [br ti64]) TBig pureEff MemWrite True
builtinExtSym SymBigFromIntU             = MkExtSym 43 "idris_rt_big_from_int_u" (FixedParams [br tu64]) TBig pureEff MemWrite True
builtinExtSym SymBigToInt                = MkExtSym 44 "idris_rt_big_to_int" (FixedParams [br TBig]) ti64 pureEff MemRead False
builtinExtSym SymIoArgCount              = MkExtSym 45 "idris_rt_io_arg_count" (FixedParams []) ti64 pureEff MemRead False
builtinExtSym SymIoArg                   = MkExtSym 46 "idris_rt_io_arg" (FixedParams [br ti64]) TStr pureEff MemWrite True
builtinExtSym SymBigPred                 = MkExtSym 47 "idris_rt_big_pred" (FixedParams [br TBig]) TBig pureEff MemWrite True
builtinExtSym SymSmallWord               = MkExtSym 48 "idris_rt_small_word" (FixedParams [br ti64]) TBig pureEff MemNone False
builtinExtSym SymStrScalarAt             = MkExtSym 49 "idris_rt_str_scalar_at" (FixedParams [br TStr, br ti64]) TChar pureEff MemArgMemRead False
builtinExtSym SymStrDropBytes            = MkExtSym 50 "idris_rt_str_drop_bytes" (FixedParams [br TStr, br ti64]) TStr pureEff MemWrite True
builtinExtSym SymIoStrerror              = MkExtSym 51 "idris_rt_io_strerror" (FixedParams [br ti64]) TStr pureEff MemWrite True
builtinExtSym SymIoBufferCopy            = MkExtSym 52 "idris_rt_io_buffer_copy" (FixedParams [br TBuffer, br ti64, br ti64, br TBuffer, br ti64]) TUnit effIO MemWrite False
builtinExtSym SymIoBufferSetString       = MkExtSym 53 "idris_rt_io_buffer_set_string" (FixedParams [br TBuffer, br ti64, br TStr]) TUnit effIO MemWrite False
builtinExtSym SymIoBufferGetString       = MkExtSym 54 "idris_rt_io_buffer_get_string" (FixedParams [br TBuffer, br ti64, br ti64]) TStr effIO MemWrite True
builtinExtSym SymIoReadBytes             = MkExtSym 55 "idris_rt_io_read_bytes" (FixedParams [br ti64, br TBuffer, br ti64, br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoWriteBytes            = MkExtSym 56 "idris_rt_io_write_bytes" (FixedParams [br ti64, br TBuffer, br ti64, br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoEof                   = MkExtSym 57 "idris_rt_io_eof" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoFileOpen              = MkExtSym 58 "idris_rt_io_file_open" (FixedParams [br TStr, br TStr]) ti64 effIO MemWrite False
-- A File can hold a child process. Both ways of closing it can wait.
builtinExtSym SymIoFileClose             = MkExtSym 59 "idris_rt_io_file_close" (FixedParams [br ti64]) TUnit (joinEff effIO effWait) MemWrite False
builtinExtSym SymIoPipeOpen              = MkExtSym 116 "idris_rt_io_pipe_open" (FixedParams [br TStr, br TStr]) ti64 effIO MemWrite False
builtinExtSym SymIoPipeClose             = MkExtSym 117 "idris_rt_io_pipe_close" (FixedParams [br ti64]) ti64 (joinEff effIO effWait) MemWrite False
builtinExtSym SymIoGrant                 = MkExtSym 118 "idris_rt_io_grant" (FixedParams []) ti64 effIO MemWrite False
builtinExtSym SymIoJobs                  = MkExtSym 119 "idris_rt_io_jobs" (FixedParams [br TStr]) TStr (joinEff effIO effWait) MemWrite True
builtinExtSym SymPhysicalLink            = MkExtSym 124 "idris_physical_link" (FixedParams []) ti64 effIO MemWrite False
builtinExtSym SymPhysicalInput           = MkExtSym 125 "idris_physical_input" (FixedParams [br tu64]) tu64 effIO MemWrite False
builtinExtSym SymPhysicalReply           = MkExtSym 126 "idris_physical_reply" (FixedParams [br ti64, br ti64, br tu64, br tu64, br TBuffer]) ti64 (joinEff effIO effWait) MemWrite False
builtinExtSym SymIoFileError             = MkExtSym 60 "idris_rt_io_file_error" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoFileErrno             = MkExtSym 61 "idris_rt_io_file_errno" (FixedParams []) ti64 effIO MemRead False
builtinExtSym SymIoFileReadLine          = MkExtSym 62 "idris_rt_io_file_read_line" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoFileReadChars         = MkExtSym 63 "idris_rt_io_file_read_chars" (FixedParams [br ti64, br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoFileReadChar          = MkExtSym 64 "idris_rt_io_file_read_char" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoFileWriteLine         = MkExtSym 65 "idris_rt_io_file_write_line" (FixedParams [br ti64, br TStr]) ti64 effIO MemWrite False
builtinExtSym SymIoFileFlush             = MkExtSym 66 "idris_rt_io_file_flush" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoFileSeekLine          = MkExtSym 67 "idris_rt_io_file_seek_line" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoFileRemove            = MkExtSym 68 "idris_rt_io_file_remove" (FixedParams [br TStr]) ti64 effIO MemWrite False
builtinExtSym SymIoFileSize              = MkExtSym 69 "idris_rt_io_file_size" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoFilePoll              = MkExtSym 70 "idris_rt_io_file_poll" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoFileIsTty             = MkExtSym 71 "idris_rt_io_file_is_tty" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoFileTime              = MkExtSym 72 "idris_rt_io_file_time" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymHandleFileTimeAtimeSec  = MkExtSym 73 "idris_rt_handle_file_time_atime_sec" (FixedParams [br ti64]) ti64 effIO MemRead False
builtinExtSym SymHandleFileTimeAtimeNsec = MkExtSym 74 "idris_rt_handle_file_time_atime_nsec" (FixedParams [br ti64]) ti64 effIO MemRead False
builtinExtSym SymHandleFileTimeMtimeSec  = MkExtSym 75 "idris_rt_handle_file_time_mtime_sec" (FixedParams [br ti64]) ti64 effIO MemRead False
builtinExtSym SymHandleFileTimeMtimeNsec = MkExtSym 76 "idris_rt_handle_file_time_mtime_nsec" (FixedParams [br ti64]) ti64 effIO MemRead False
builtinExtSym SymHandleFileTimeCtimeSec  = MkExtSym 77 "idris_rt_handle_file_time_ctime_sec" (FixedParams [br ti64]) ti64 effIO MemRead False
builtinExtSym SymHandleFileTimeCtimeNsec = MkExtSym 78 "idris_rt_handle_file_time_ctime_nsec" (FixedParams [br ti64]) ti64 effIO MemRead False
builtinExtSym SymIoFileChmod             = MkExtSym 79 "idris_rt_io_file_chmod" (FixedParams [br TStr, br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoDirCurrent            = MkExtSym 80 "idris_rt_io_dir_current" (FixedParams []) ti64 effIO MemWrite False
builtinExtSym SymIoDirChange             = MkExtSym 81 "idris_rt_io_dir_change" (FixedParams [br TStr]) ti64 effIO MemWrite False
builtinExtSym SymIoDirCreate             = MkExtSym 82 "idris_rt_io_dir_create" (FixedParams [br TStr]) ti64 effIO MemWrite False
builtinExtSym SymIoDirRemove             = MkExtSym 83 "idris_rt_io_dir_remove" (FixedParams [br TStr]) TUnit effIO MemWrite False
builtinExtSym SymIoDirOpen               = MkExtSym 84 "idris_rt_io_dir_open" (FixedParams [br TStr]) ti64 effIO MemWrite False
builtinExtSym SymIoDirClose              = MkExtSym 85 "idris_rt_io_dir_close" (FixedParams [br ti64]) TUnit effIO MemWrite False
builtinExtSym SymIoDirEntry              = MkExtSym 86 "idris_rt_io_dir_entry" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoEnvGet                = MkExtSym 87 "idris_rt_io_env_get" (FixedParams [br TStr]) ti64 effIO MemWrite False
builtinExtSym SymIoEnvPair               = MkExtSym 88 "idris_rt_io_env_pair" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoEnvSet                = MkExtSym 89 "idris_rt_io_env_set" (FixedParams [br TStr, br TStr, br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoEnvUnset              = MkExtSym 90 "idris_rt_io_env_unset" (FixedParams [br TStr]) ti64 effIO MemWrite False
builtinExtSym SymIoSleep                 = MkExtSym 91 "idris_rt_io_sleep" (FixedParams [br ti64]) TUnit effIO MemWrite False
builtinExtSym SymIoUsleep                = MkExtSym 92 "idris_rt_io_usleep" (FixedParams [br ti64]) TUnit effIO MemWrite False
builtinExtSym SymIoTime                  = MkExtSym 93 "idris_rt_io_time" (FixedParams []) ti64 effIO MemWrite False
builtinExtSym SymIoPid                   = MkExtSym 94 "idris_rt_io_pid" (FixedParams []) ti64 effIO MemRead False
builtinExtSym SymIoTermRaw               = MkExtSym 95 "idris_rt_io_term_raw" (FixedParams []) ti64 effIO MemWrite False
builtinExtSym SymIoTermReset             = MkExtSym 96 "idris_rt_io_term_reset" (FixedParams []) TUnit effIO MemWrite False
builtinExtSym SymIoTermCols              = MkExtSym 97 "idris_rt_io_term_cols" (FixedParams []) ti64 effIO MemWrite False
builtinExtSym SymIoTermLines             = MkExtSym 98 "idris_rt_io_term_lines" (FixedParams []) ti64 effIO MemWrite False
builtinExtSym SymIoErrno                 = MkExtSym 99 "idris_rt_io_errno" (FixedParams []) ti64 effIO MemRead False
builtinExtSym SymIoClockMonotonic        = MkExtSym 100 "idris_rt_io_clock_monotonic" (FixedParams []) ti64 effIO MemWrite False
builtinExtSym SymIoClockUtc              = MkExtSym 101 "idris_rt_io_clock_utc" (FixedParams []) ti64 effIO MemWrite False
builtinExtSym SymIoClockProcess          = MkExtSym 102 "idris_rt_io_clock_process" (FixedParams []) ti64 effIO MemWrite False
builtinExtSym SymIoClockThread           = MkExtSym 103 "idris_rt_io_clock_thread" (FixedParams []) ti64 effIO MemWrite False
builtinExtSym SymHandleString            = MkExtSym 104 "idris_rt_handle_string" (FixedParams [br ti64]) TStr effIO MemWrite False
builtinExtSym SymIoHandleFree            = MkExtSym 105 "idris_rt_io_handle_free" (FixedParams [br ti64]) TUnit effIO MemWrite False
builtinExtSym SymHandleHoldsString       = MkExtSym 106 "idris_rt_handle_holds_string" (FixedParams [br ti64]) TBool effIO MemRead False
builtinExtSym SymIoNProcessors           = MkExtSym 107 "idris_rt_io_n_processors" (FixedParams []) ti64 effIO MemRead False
builtinExtSym SymStrConcat               = MkExtSym 109 "idris_rt_str_concat" (VariadicParam TStr Borrow) TStr pureEff MemNone True
builtinExtSym SymStrPutS                 = MkExtSym 110 "idris_rt_str_put_s_bld" (FixedParams [ow TBuilder, br TStr]) TBuilder pureEff MemWrite True
builtinExtSym SymStrPutC                 = MkExtSym 111 "idris_rt_str_put_c_bld" (FixedParams [ow TBuilder, br TChar]) TBuilder pureEff MemWrite True
builtinExtSym SymStrPutI                 = MkExtSym 112 "idris_rt_str_put_i_bld" (FixedParams [ow TBuilder, br ti64]) TBuilder pureEff MemWrite True
builtinExtSym SymStrPutU                 = MkExtSym 113 "idris_rt_str_put_u_bld" (FixedParams [ow TBuilder, br tu64]) TBuilder pureEff MemWrite True
builtinExtSym SymStrPutD                 = MkExtSym 114 "idris_rt_str_put_d_bld" (FixedParams [ow TBuilder, br TF64]) TBuilder pureEff MemWrite True
builtinExtSym SymStrPutB                 = MkExtSym 115 "idris_rt_str_put_b_bld" (FixedParams [ow TBuilder, br TBig]) TBuilder pureEff MemWrite True
builtinExtSym SymKt128Init               = MkExtSym 120 "idris_rt_kt128_init" (FixedParams [br TBuffer, br ti64]) TUnit effIO MemWrite False
builtinExtSym SymKt128Update             = MkExtSym 121 "idris_rt_kt128_update" (FixedParams [br TBuffer, br TBuffer, br ti64, br ti64]) TUnit effIO MemWrite False
builtinExtSym SymKt128Finalize           = MkExtSym 122 "idris_rt_kt128_finalize" (FixedParams [br TBuffer, br TBuffer]) TUnit effIO MemWrite False
builtinExtSym SymKt128Oneshot            = MkExtSym 123 "idris_rt_kt128_oneshot" (FixedParams [br TBuffer, br ti64, br ti64, br TBuffer, br ti64, br ti64, br TBuffer]) TUnit effIO MemWrite False

||| Canonical 1-byte wire tag projected from the single `builtinExtSym` table.
public export
symCode : BuiltinSym -> Bits8
symCode s = (builtinExtSym s).code

public export
allBuiltinSyms : List BuiltinSym
allBuiltinSyms =
  [
    SymIoPutStr, SymIoPutChar, SymIoPutS, SymExit, SymStrLength, SymStrBytesLength
  , SymStrScalarBytes, SymStrFreeze, SymBigAdd, SymBigCmp, SymNatFromBig, SymToInt
  , SymBigSub, SymBigMul, SymBigDiv, SymBigMod, SymBigNeg, SymBigAnd
  , SymBigOr, SymBigXor, SymBigShl, SymBigShr, SymBigFromDouble, SymBigToDouble
  , SymBigFromStr, SymStrHead, SymStrTail, SymStrIndex, SymStrReverse, SymStrSubstr
  , SymStrCmp, SymStrToInt, SymStrToDouble, SymIoGetLine, SymIoGetByte, SymIoPutU
  , SymIoPutF64, SymIoPutBig, SymBigFromIntS, SymBigFromIntU, SymBigToInt, SymIoArgCount
  , SymIoArg, SymBigPred, SymSmallWord, SymStrScalarAt, SymStrDropBytes, SymIoStrerror
  , SymIoBufferCopy, SymIoBufferSetString, SymIoBufferGetString, SymIoReadBytes, SymIoWriteBytes, SymIoEof
  , SymIoFileOpen, SymIoFileClose, SymIoFileError, SymIoFileErrno, SymIoFileReadLine, SymIoFileReadChars
  , SymIoFileReadChar, SymIoFileWriteLine, SymIoFileFlush, SymIoFileSeekLine, SymIoFileRemove, SymIoFileSize
  , SymIoFilePoll, SymIoFileIsTty, SymIoFileTime, SymHandleFileTimeAtimeSec, SymHandleFileTimeAtimeNsec, SymHandleFileTimeMtimeSec
  , SymHandleFileTimeMtimeNsec, SymHandleFileTimeCtimeSec, SymHandleFileTimeCtimeNsec, SymIoFileChmod, SymIoDirCurrent, SymIoDirChange
  , SymIoDirCreate, SymIoDirRemove, SymIoDirOpen, SymIoDirClose, SymIoDirEntry, SymIoEnvGet
  , SymIoEnvPair, SymIoEnvSet, SymIoEnvUnset, SymIoSleep, SymIoUsleep, SymIoTime
  , SymIoPid, SymIoTermRaw, SymIoTermReset, SymIoTermCols, SymIoTermLines, SymIoErrno
  , SymIoClockMonotonic, SymIoClockUtc, SymIoClockProcess, SymIoClockThread, SymHandleString, SymIoHandleFree
  , SymHandleHoldsString, SymIoNProcessors, SymStrConcat, SymStrPutS, SymStrPutC, SymStrPutI
  , SymStrPutU, SymStrPutD, SymStrPutB, SymIoPipeOpen, SymIoPipeClose, SymIoGrant
  , SymIoJobs, SymKt128Init, SymKt128Update, SymKt128Finalize, SymKt128Oneshot
  , SymPhysicalLink, SymPhysicalInput, SymPhysicalReply
  ]

||| Decode a canonical 1-byte wire tag via `UOp.Types.decodeCodeTable`.
public export
symFromCode : Bits8 -> Maybe BuiltinSym
symFromCode = decodeCodeTable symCode allBuiltinSyms

||| Every accepted wire byte re-encodes to itself verbatim.
public export
0 symFromCodeCanon : (b : Bits8) -> (s : BuiltinSym) -> symFromCode b = Just s -> symCode s = b
symFromCodeCanon = decodeCodeTableCanon symCode allBuiltinSyms

||| Every builtin roundtrips through its canonical `Bits8` wire tag.
public export
0 symCodeRoundtrip : (s : BuiltinSym) -> symFromCode (symCode s) = Just s
symCodeRoundtrip SymIoPutStr = Refl
symCodeRoundtrip SymIoPutChar = Refl
symCodeRoundtrip SymIoPutS = Refl
symCodeRoundtrip SymExit = Refl
symCodeRoundtrip SymStrLength = Refl
symCodeRoundtrip SymStrBytesLength = Refl
symCodeRoundtrip SymStrScalarBytes = Refl
symCodeRoundtrip SymStrFreeze = Refl
symCodeRoundtrip SymBigAdd = Refl
symCodeRoundtrip SymBigCmp = Refl
symCodeRoundtrip SymNatFromBig = Refl
symCodeRoundtrip SymToInt = Refl
symCodeRoundtrip SymBigSub = Refl
symCodeRoundtrip SymBigMul = Refl
symCodeRoundtrip SymBigDiv = Refl
symCodeRoundtrip SymBigMod = Refl
symCodeRoundtrip SymBigNeg = Refl
symCodeRoundtrip SymBigAnd = Refl
symCodeRoundtrip SymBigOr = Refl
symCodeRoundtrip SymBigXor = Refl
symCodeRoundtrip SymBigShl = Refl
symCodeRoundtrip SymBigShr = Refl
symCodeRoundtrip SymBigFromDouble = Refl
symCodeRoundtrip SymBigToDouble = Refl
symCodeRoundtrip SymBigFromStr = Refl
symCodeRoundtrip SymStrHead = Refl
symCodeRoundtrip SymStrTail = Refl
symCodeRoundtrip SymStrIndex = Refl
symCodeRoundtrip SymStrReverse = Refl
symCodeRoundtrip SymStrSubstr = Refl
symCodeRoundtrip SymStrCmp = Refl
symCodeRoundtrip SymStrToInt = Refl
symCodeRoundtrip SymStrToDouble = Refl
symCodeRoundtrip SymIoGetLine = Refl
symCodeRoundtrip SymIoGetByte = Refl
symCodeRoundtrip SymIoPutU = Refl
symCodeRoundtrip SymIoPutF64 = Refl
symCodeRoundtrip SymIoPutBig = Refl
symCodeRoundtrip SymBigFromIntS = Refl
symCodeRoundtrip SymBigFromIntU = Refl
symCodeRoundtrip SymBigToInt = Refl
symCodeRoundtrip SymIoArgCount = Refl
symCodeRoundtrip SymIoArg = Refl
symCodeRoundtrip SymBigPred = Refl
symCodeRoundtrip SymSmallWord = Refl
symCodeRoundtrip SymStrScalarAt = Refl
symCodeRoundtrip SymStrDropBytes = Refl
symCodeRoundtrip SymIoStrerror = Refl
symCodeRoundtrip SymIoBufferCopy = Refl
symCodeRoundtrip SymIoBufferSetString = Refl
symCodeRoundtrip SymIoBufferGetString = Refl
symCodeRoundtrip SymIoReadBytes = Refl
symCodeRoundtrip SymIoWriteBytes = Refl
symCodeRoundtrip SymIoEof = Refl
symCodeRoundtrip SymIoFileOpen = Refl
symCodeRoundtrip SymIoFileClose = Refl
symCodeRoundtrip SymIoFileError = Refl
symCodeRoundtrip SymIoFileErrno = Refl
symCodeRoundtrip SymIoFileReadLine = Refl
symCodeRoundtrip SymIoFileReadChars = Refl
symCodeRoundtrip SymIoFileReadChar = Refl
symCodeRoundtrip SymIoFileWriteLine = Refl
symCodeRoundtrip SymIoFileFlush = Refl
symCodeRoundtrip SymIoFileSeekLine = Refl
symCodeRoundtrip SymIoFileRemove = Refl
symCodeRoundtrip SymIoFileSize = Refl
symCodeRoundtrip SymIoFilePoll = Refl
symCodeRoundtrip SymIoFileIsTty = Refl
symCodeRoundtrip SymIoFileTime = Refl
symCodeRoundtrip SymHandleFileTimeAtimeSec = Refl
symCodeRoundtrip SymHandleFileTimeAtimeNsec = Refl
symCodeRoundtrip SymHandleFileTimeMtimeSec = Refl
symCodeRoundtrip SymHandleFileTimeMtimeNsec = Refl
symCodeRoundtrip SymHandleFileTimeCtimeSec = Refl
symCodeRoundtrip SymHandleFileTimeCtimeNsec = Refl
symCodeRoundtrip SymIoFileChmod = Refl
symCodeRoundtrip SymIoDirCurrent = Refl
symCodeRoundtrip SymIoDirChange = Refl
symCodeRoundtrip SymIoDirCreate = Refl
symCodeRoundtrip SymIoDirRemove = Refl
symCodeRoundtrip SymIoDirOpen = Refl
symCodeRoundtrip SymIoDirClose = Refl
symCodeRoundtrip SymIoDirEntry = Refl
symCodeRoundtrip SymIoEnvGet = Refl
symCodeRoundtrip SymIoEnvPair = Refl
symCodeRoundtrip SymIoEnvSet = Refl
symCodeRoundtrip SymIoEnvUnset = Refl
symCodeRoundtrip SymIoSleep = Refl
symCodeRoundtrip SymIoUsleep = Refl
symCodeRoundtrip SymIoTime = Refl
symCodeRoundtrip SymIoPid = Refl
symCodeRoundtrip SymIoTermRaw = Refl
symCodeRoundtrip SymIoTermReset = Refl
symCodeRoundtrip SymIoTermCols = Refl
symCodeRoundtrip SymIoTermLines = Refl
symCodeRoundtrip SymIoErrno = Refl
symCodeRoundtrip SymIoClockMonotonic = Refl
symCodeRoundtrip SymIoClockUtc = Refl
symCodeRoundtrip SymIoClockProcess = Refl
symCodeRoundtrip SymIoClockThread = Refl
symCodeRoundtrip SymHandleString = Refl
symCodeRoundtrip SymIoHandleFree = Refl
symCodeRoundtrip SymHandleHoldsString = Refl
symCodeRoundtrip SymIoNProcessors = Refl
symCodeRoundtrip SymStrConcat = Refl
symCodeRoundtrip SymStrPutS = Refl
symCodeRoundtrip SymStrPutC = Refl
symCodeRoundtrip SymStrPutI = Refl
symCodeRoundtrip SymStrPutU = Refl
symCodeRoundtrip SymStrPutD = Refl
symCodeRoundtrip SymStrPutB = Refl
symCodeRoundtrip SymIoPipeOpen = Refl
symCodeRoundtrip SymIoPipeClose = Refl
symCodeRoundtrip SymIoGrant = Refl
symCodeRoundtrip SymIoJobs = Refl
symCodeRoundtrip SymPhysicalLink = Refl
symCodeRoundtrip SymPhysicalInput = Refl
symCodeRoundtrip SymPhysicalReply = Refl
symCodeRoundtrip SymKt128Init = Refl
symCodeRoundtrip SymKt128Update = Refl
symCodeRoundtrip SymKt128Finalize = Refl
symCodeRoundtrip SymKt128Oneshot = Refl

public export
Eq BuiltinSym where
  a == b = symCode a == symCode b

public export
symName : BuiltinSym -> String
symName s = (builtinExtSym s).name

public export
Show BuiltinSym where
  show = symName

||| Single-source parameter (type, ownership) list for any builtin call of arity `arity`.
||| Dispatches uniformly on `BuiltinParams` across verification, borrow inference,
||| Perceus liveness, and reuse analysis.
public export
extCallParamSpecs : BuiltinSym -> (arity : Nat) -> List (Ty, OwnershipMode)
extCallParamSpecs s arity = case (builtinExtSym s).paramSpec of
  FixedParams ps    => ps
  VariadicParam t m => replicate arity (t, m)

-- These are the measured ABI decisions. A shared slice and a writable
-- receipt both occupy two C operands, but only a driver operation can
-- name a receipt. Retain the distinction until the final call.
public export
data RustExtension = RustPlain | RustZeroExt | RustSignExt

public export
Eq RustExtension where
  RustPlain   == RustPlain   = True
  RustZeroExt == RustZeroExt = True
  RustSignExt == RustSignExt = True
  _           == _           = False

public export
data RustScalar
  = RustInt Width Signedness
  | RustExt8 Signedness
  | RustExt16 Signedness
  | RustExt32 Signedness
  | RustDouble

public export
Eq RustScalar where
  RustInt w1 s1 == RustInt w2 s2 = w1 == w2 && s1 == s2
  RustExt8 s1   == RustExt8 s2   = s1 == s2
  RustExt16 s1  == RustExt16 s2  = s1 == s2
  RustExt32 s1  == RustExt32 s2  = s1 == s2
  RustDouble    == RustDouble    = True
  _             == _             = False

public export
data RustInput = RustValue RustScalar | RustSlice

public export
Eq RustInput where
  RustValue a == RustValue b = a == b
  RustSlice   == RustSlice   = True
  _           == _           = False

public export
data RustStep = RustPoll | RustWait | RustRequest | RustCancel

public export
Eq RustStep where
  RustPoll    == RustPoll    = True
  RustWait    == RustWait    = True
  RustRequest == RustRequest = True
  RustCancel  == RustCancel  = True
  _           == _           = False

public export
data RustSignature
  = RustDigest
  | RustDirect (List RustInput) (Maybe RustScalar)
  | RustStart (List RustInput)
  | RustCollect RustStep
  | RustClose

public export
Eq RustSignature where
  RustDigest       == RustDigest       = True
  RustDirect a1 r1 == RustDirect a2 r2 = a1 == a2 && r1 == r2
  RustStart a1     == RustStart a2     = a1 == a2
  RustCollect s1   == RustCollect s2   = s1 == s2
  RustClose        == RustClose        = True
  _                == _                = False

||| Sealed Rust import descriptor. Constructible only via `mkRustLeaf`, which
||| enforces ASCII module/binding identifiers, a 64-hex contract digest, and
||| digest-signature binding consistency at the boundary.
export
record RustLeaf where
  constructor MkRustLeaf
  rlModule, rlBinding, rlDigest : String
  rlSignature                   : RustSignature
  rlFrameBytes                  : Bits64

public export
Eq RustLeaf where
  a == b = a.rlModule == b.rlModule
        && a.rlBinding == b.rlBinding
        && a.rlDigest == b.rlDigest
        && a.rlSignature == b.rlSignature
        && a.rlFrameBytes == b.rlFrameBytes

export
(.contractDigest) : RustLeaf -> String
(.contractDigest) leaf = leaf.rlDigest

public export
(.signature) : RustLeaf -> RustSignature
(.signature) (MkRustLeaf _ _ _ sig _) = sig

export
(.frameBytes) : RustLeaf -> Nat
(.frameBytes) leaf = cast leaf.rlFrameBytes

abiScalar : RustScalar -> (Ty, RustExtension)
abiScalar (RustInt w s) = (TInt w s, RustPlain)
abiScalar (RustExt8 s)  = (TInt W8 s, if s == Signed then RustSignExt else RustZeroExt)
abiScalar (RustExt16 s) = (TInt W16 s, if s == Signed then RustSignExt else RustZeroExt)
abiScalar (RustExt32 s) = (TInt W32 s, if s == Signed then RustSignExt else RustZeroExt)
abiScalar RustDouble    = (TF64, RustPlain)

public export
rustParams : RustLeaf -> List (Ty, RustExtension)
rustParams leaf = case leaf.signature of
  RustDigest        => []
  RustDirect args _ => concatMap flatten args
  RustStart args    => concatMap flatten args
  RustCollect _     => key :: buffer
  RustClose         => [key]
  where
    key : (Ty, RustExtension)
    key = (TInt W64 Unsigned, RustPlain)

    buffer : List (Ty, RustExtension)
    buffer = [(TBuffer, RustPlain), (TInt W64 Signed, RustPlain)]

    flatten : RustInput -> List (Ty, RustExtension)
    flatten RustSlice     = buffer
    flatten (RustValue s) = [abiScalar s]

public export
rustReturn : RustLeaf -> (Ty, RustExtension)
rustReturn leaf = case leaf.signature of
  RustDirect _ ret => maybe (TUnit, RustPlain) abiScalar ret
  _                => (TInt W64 Unsigned, RustPlain)

public export
(.result) : RustLeaf -> Ty
(.result) = fst . rustReturn

public export
(.operands) : RustLeaf -> List Ty
(.operands) = map fst . rustParams

public export
(.primitive) : RustLeaf -> String
(.primitive) (MkRustLeaf m b _ _ _) = m ++ ".Internal.Native.prim__" ++ b

-- The linker identity is also the key in the executable graph. Changing
-- any part of a sealed contract requires relinking its own operations.
public export
(.symbol) : RustLeaf -> String
(.symbol) (MkRustLeaf _ b d _ _) = "r2i_" ++ d ++ "_" ++ b

public export
data RustNameIssue
  = InvalidRustModule
  | InvalidRustBinding
  | InvalidRustDigest
  | AmbiguousRustPrim
  | AmbiguousRustSymbol
  | MissingRustDescriptor

public export
Eq RustNameIssue where
  InvalidRustModule     == InvalidRustModule     = True
  InvalidRustBinding    == InvalidRustBinding    = True
  InvalidRustDigest     == InvalidRustDigest     = True
  AmbiguousRustPrim     == AmbiguousRustPrim     = True
  AmbiguousRustSymbol   == AmbiguousRustSymbol   = True
  MissingRustDescriptor == MissingRustDescriptor = True
  _                     == _                     = False

||| Closed error algebra for Rust leaf construction, import indexing, and
||| external call resolution/typechecking.
public export
data ExtSymError
  = ErrRustName RustNameIssue String
  | ErrRustSigMismatch RustLeaf (List Ty) Ty
  | ErrBuiltinSigMismatch BuiltinSym (List Ty) Ty

public export
Eq ExtSymError where
  ErrRustName k1 s1              == ErrRustName k2 s2              = k1 == k2 && s1 == s2
  ErrRustSigMismatch l1 a1 r1    == ErrRustSigMismatch l2 a2 r2    = l1 == l2 && a1 == a2 && r1 == r2
  ErrBuiltinSigMismatch s1 a1 r1 == ErrBuiltinSigMismatch s2 a2 r2 = s1 == s2 && a1 == a2 && r1 == r2
  _                              == _                              = False

public export
Show ExtSymError where
  show (ErrRustName InvalidRustModule s)     = "invalid Rust module name " ++ s
  show (ErrRustName InvalidRustBinding s)    = "invalid Rust leaf " ++ s
  show (ErrRustName InvalidRustDigest s)     = "invalid Rust contract digest " ++ s
  show (ErrRustName AmbiguousRustPrim s)     = "ambiguous Rust primitive " ++ s
  show (ErrRustName AmbiguousRustSymbol s)   = "ambiguous Rust symbol " ++ s
  show (ErrRustName MissingRustDescriptor s) = "missing Rust descriptor for " ++ s
  show (ErrRustSigMismatch leaf _ _)         = "Rust signature mismatch for " ++ leaf.primitive
  show (ErrBuiltinSigMismatch sym _ _)       = "ext_call @" ++ symName sym ++ " signature mismatch"

||| ASCII identifier character accepted in Rust module paths and binding names.
public export
isRustIdentChar : Char -> Bool
isRustIdentChar c = (ord c < 128 && isAlphaNum c) || c == '_'

validIdentChars : List Char -> Bool
validIdentChars [] = False
validIdentChars cs = all isRustIdentChar cs

validModuleChars : List Char -> Bool
validModuleChars = go False
  where
    go : Bool -> List Char -> Bool
    go segOk []            = segOk
    go segOk ('.' :: rest) = segOk && go False rest
    go _     (c :: rest)   = isRustIdentChar c && go True rest

validDigestChars : List Char -> Bool
validDigestChars cs = length cs == 64 && all isHexDigit cs

||| Validated boundary constructor for `RustLeaf`.
export
mkRustLeaf : (modName, bindName, digest : String) -> RustSignature -> Bits64 ->
             Either ExtSymError RustLeaf
mkRustLeaf modName bindName digest sig frameBytes = do
  unless (validModuleChars (unpack modName)) $
    Left (ErrRustName InvalidRustModule modName)
  unless (validDigestChars (unpack digest)) $
    Left (ErrRustName InvalidRustDigest digest)
  unless (validIdentChars (unpack bindName) && ((sig == RustDigest) == (bindName == "contractDigestPrefix"))) $
    Left (ErrRustName InvalidRustBinding bindName)
  Right (MkRustLeaf modName bindName digest sig frameBytes)

data ImportSpace = PrimitiveName | LinkSymbol
data ImportKey : ImportSpace -> Type where
  Spelling : String -> ImportKey space

Eq (ImportKey space) where
  Spelling x == Spelling y = x == y

Ord (ImportKey space) where
  compare (Spelling x) (Spelling y) = compare x y

-- Only digest-qualified symbols remain addressable after installation.
export
data RustRegistry = Registry (SM.SortedMap (ImportKey LinkSymbol) RustLeaf)

export
noImports : RustRegistry
noImports = Registry SM.empty

export
indexImports : List RustLeaf -> Either ExtSymError RustRegistry
indexImports = go SS.empty noImports
  where
    go : SS.SortedSet (ImportKey PrimitiveName) -> RustRegistry -> List RustLeaf ->
         Either ExtSymError RustRegistry
    go _ registry [] = Right registry
    go names (Registry keys) (leaf :: rest) = do
      let prim = leaf.primitive
      when (SS.contains (Spelling prim) names) $ Left (ErrRustName AmbiguousRustPrim prim)
      let sym = leaf.symbol
      Nothing <- pure (SM.lookup (Spelling sym) keys)
        | Just _ => Left (ErrRustName AmbiguousRustSymbol sym)
      go (SS.insert (Spelling prim) names) (Registry (SM.insert (Spelling sym) leaf keys)) rest

export
resolveImport : RustRegistry -> String -> Maybe RustLeaf
resolveImport (Registry keys) key = SM.lookup (Spelling key) keys

-- A builtin carries exactly its closed opcode. Imported calls carry
-- only a digest-qualified symbol, checked in this module's registry.
public export
data External = BuiltinCall BuiltinSym | RustCall String

public export
Eq External where
  BuiltinCall x == BuiltinCall y = x == y
  RustCall x    == RustCall y    = x == y
  _             == _             = False

public export
externalName : External -> String
externalName (BuiltinCall s) = symName s
externalName (RustCall name) = name

||| Resolved external call target after signature and registry verification.
public export
data CheckedExtCall
  = CheckedBuiltin BuiltinSym
  | CheckedRust RustLeaf

||| Parse and typecheck a Rust import call, returning the resolved `RustLeaf`.
export
parseRustCall : RustRegistry -> String -> List Ty -> Ty -> Either ExtSymError RustLeaf
parseRustCall reg name args res = do
  Just leaf <- pure (resolveImport reg name)
    | Nothing => Left (ErrRustName MissingRustDescriptor name)
  unless (args == leaf.operands && res == leaf.result) $
    Left (ErrRustSigMismatch leaf args res)
  Right leaf

-- Match the logical argument types, including each buffer and its extent.
-- ABI widths alone do not establish the domain of a character or an index.
export
parseExternalCall : (reg : RustRegistry) -> External -> (args : List Ty) -> (res : Ty) ->
                    Either ExtSymError CheckedExtCall
parseExternalCall reg (RustCall name) args res =
  CheckedRust <$> parseRustCall reg name args res
parseExternalCall _ (BuiltinCall s) args res =
  if res == (builtinExtSym s).ret && matches args (extCallParamSpecs s (length args))
    then Right (CheckedBuiltin s)
    else Left (ErrBuiltinSigMismatch s args res)
  where
    matches : List Ty -> List (Ty, OwnershipMode) -> Bool
    matches []        []               = True
    matches (x :: xs) ((y, _) :: ys)   = x == y && matches xs ys
    matches _         _                = False

export
checkExternal : RustRegistry -> External -> List Ty -> Ty -> Either ExtSymError ()
checkExternal reg target args res = () <$ parseExternalCall reg target args res
