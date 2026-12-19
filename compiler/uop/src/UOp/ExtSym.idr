-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Closed runtime symbols with a checked wire-code bijection and ABI metadata.
module UOp.ExtSym

import Concurrent.Parallel
import Data.DPair
import Data.List
import Data.SortedMap as SM
import UOp.Bits
import UOp.Effects
import UOp.Types

%default total

||| Per-argument ownership convention at call and region boundaries.
public export
data OwnershipMode = Borrow | Owned | Unique

public export
sameOwnership : (x, y : OwnershipMode) -> ErasedDec (x = y)
sameOwnership Owned  Owned  = EYes Refl
sameOwnership Borrow Borrow = EYes Refl
sameOwnership Unique Unique = EYes Refl
sameOwnership Borrow Unique = ENo (\Refl impossible)
sameOwnership Borrow Owned  = ENo (\Refl impossible)
sameOwnership Owned  Borrow = ENo (\Refl impossible)
sameOwnership Owned  Unique = ENo (\Refl impossible)
sameOwnership Unique Borrow = ENo (\Refl impossible)
sameOwnership Unique Owned  = ENo (\Refl impossible)

public export
Eq OwnershipMode where
  a == b = bit (sameOwnership a b)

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
ownershipFromCode : Bits8 -> Maybe OwnershipMode
ownershipFromCode 0 = Just Borrow
ownershipFromCode 1 = Just Owned
ownershipFromCode 2 = Just Unique
ownershipFromCode _ = Nothing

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

||| Canonical 1-byte wire tag for every builtin symbol (`0..123`).
public export
symCode : BuiltinSym -> Bits8
symCode SymIoPutStr                = 0
symCode SymIoPutChar               = 1
symCode SymIoPutS                  = 2
symCode SymExit                    = 3
symCode SymStrLength               = 4
symCode SymStrBytesLength          = 5
symCode SymStrScalarBytes          = 6
symCode SymStrFreeze               = 7
symCode SymBigAdd                  = 8
symCode SymBigCmp                  = 9
symCode SymNatFromBig              = 10
symCode SymToInt                   = 11
symCode SymBigSub                  = 16
symCode SymBigMul                  = 17
symCode SymBigDiv                  = 18
symCode SymBigMod                  = 19
symCode SymBigNeg                  = 20
symCode SymBigAnd                  = 21
symCode SymBigOr                   = 22
symCode SymBigXor                  = 23
symCode SymBigShl                  = 24
symCode SymBigShr                  = 25
symCode SymBigFromDouble           = 26
symCode SymBigToDouble             = 27
symCode SymBigFromStr              = 28
symCode SymStrHead                 = 29
symCode SymStrTail                 = 30
symCode SymStrIndex                = 31
symCode SymStrReverse              = 32
symCode SymStrSubstr               = 33
symCode SymStrCmp                  = 34
symCode SymStrToInt                = 35
symCode SymStrToDouble             = 36
symCode SymIoGetLine               = 37
symCode SymIoGetByte               = 38
symCode SymIoPutU                  = 39
symCode SymIoPutF64                = 40
symCode SymIoPutBig                = 41
symCode SymBigFromIntS             = 42
symCode SymBigFromIntU             = 43
symCode SymBigToInt                = 44
symCode SymIoArgCount              = 45
symCode SymIoArg                   = 46
symCode SymBigPred                 = 47
symCode SymSmallWord               = 48
symCode SymStrScalarAt             = 49
symCode SymStrDropBytes            = 50
symCode SymIoStrerror              = 51
symCode SymIoBufferCopy            = 52
symCode SymIoBufferSetString       = 53
symCode SymIoBufferGetString       = 54
symCode SymIoReadBytes             = 55
symCode SymIoWriteBytes            = 56
symCode SymIoEof                   = 57
symCode SymIoFileOpen              = 58
symCode SymIoFileClose             = 59
symCode SymIoFileError             = 60
symCode SymIoFileErrno             = 61
symCode SymIoFileReadLine          = 62
symCode SymIoFileReadChars         = 63
symCode SymIoFileReadChar          = 64
symCode SymIoFileWriteLine         = 65
symCode SymIoFileFlush             = 66
symCode SymIoFileSeekLine          = 67
symCode SymIoFileRemove            = 68
symCode SymIoFileSize              = 69
symCode SymIoFilePoll              = 70
symCode SymIoFileIsTty             = 71
symCode SymIoFileTime              = 72
symCode SymHandleFileTimeAtimeSec  = 73
symCode SymHandleFileTimeAtimeNsec = 74
symCode SymHandleFileTimeMtimeSec  = 75
symCode SymHandleFileTimeMtimeNsec = 76
symCode SymHandleFileTimeCtimeSec  = 77
symCode SymHandleFileTimeCtimeNsec = 78
symCode SymIoFileChmod             = 79
symCode SymIoDirCurrent            = 80
symCode SymIoDirChange             = 81
symCode SymIoDirCreate             = 82
symCode SymIoDirRemove             = 83
symCode SymIoDirOpen               = 84
symCode SymIoDirClose              = 85
symCode SymIoDirEntry              = 86
symCode SymIoEnvGet                = 87
symCode SymIoEnvPair               = 88
symCode SymIoEnvSet                = 89
symCode SymIoEnvUnset              = 90
symCode SymIoSleep                 = 91
symCode SymIoUsleep                = 92
symCode SymIoTime                  = 93
symCode SymIoPid                   = 94
symCode SymIoTermRaw               = 95
symCode SymIoTermReset             = 96
symCode SymIoTermCols              = 97
symCode SymIoTermLines             = 98
symCode SymIoErrno                 = 99
symCode SymIoClockMonotonic        = 100
symCode SymIoClockUtc              = 101
symCode SymIoClockProcess          = 102
symCode SymIoClockThread           = 103
symCode SymHandleString            = 104
symCode SymIoHandleFree            = 105
symCode SymHandleHoldsString       = 106
symCode SymIoNProcessors           = 107
symCode SymStrConcat               = 109
symCode SymStrPutS                 = 110
symCode SymStrPutC                 = 111
symCode SymStrPutI                 = 112
symCode SymStrPutU                 = 113
symCode SymStrPutD                 = 114
symCode SymStrPutB                 = 115
symCode SymIoPipeOpen              = 116
symCode SymIoPipeClose             = 117
symCode SymIoGrant                 = 118
symCode SymIoJobs                  = 119
symCode SymKt128Init               = 120
symCode SymKt128Update             = 121
symCode SymKt128Finalize           = 122
symCode SymKt128Oneshot            = 123

||| Proof-carrying wire-code decoder ensuring every accepted byte re-encodes to itself.
public export
decodeSym : (b : Bits8) -> Maybe (Subset BuiltinSym (\s => symCode s = b))
decodeSym 0   = Just (Element SymIoPutStr Refl)
decodeSym 1   = Just (Element SymIoPutChar Refl)
decodeSym 2   = Just (Element SymIoPutS Refl)
decodeSym 3   = Just (Element SymExit Refl)
decodeSym 4   = Just (Element SymStrLength Refl)
decodeSym 5   = Just (Element SymStrBytesLength Refl)
decodeSym 6   = Just (Element SymStrScalarBytes Refl)
decodeSym 7   = Just (Element SymStrFreeze Refl)
decodeSym 8   = Just (Element SymBigAdd Refl)
decodeSym 9   = Just (Element SymBigCmp Refl)
decodeSym 10  = Just (Element SymNatFromBig Refl)
decodeSym 11  = Just (Element SymToInt Refl)
decodeSym 16  = Just (Element SymBigSub Refl)
decodeSym 17  = Just (Element SymBigMul Refl)
decodeSym 18  = Just (Element SymBigDiv Refl)
decodeSym 19  = Just (Element SymBigMod Refl)
decodeSym 20  = Just (Element SymBigNeg Refl)
decodeSym 21  = Just (Element SymBigAnd Refl)
decodeSym 22  = Just (Element SymBigOr Refl)
decodeSym 23  = Just (Element SymBigXor Refl)
decodeSym 24  = Just (Element SymBigShl Refl)
decodeSym 25  = Just (Element SymBigShr Refl)
decodeSym 26  = Just (Element SymBigFromDouble Refl)
decodeSym 27  = Just (Element SymBigToDouble Refl)
decodeSym 28  = Just (Element SymBigFromStr Refl)
decodeSym 29  = Just (Element SymStrHead Refl)
decodeSym 30  = Just (Element SymStrTail Refl)
decodeSym 31  = Just (Element SymStrIndex Refl)
decodeSym 32  = Just (Element SymStrReverse Refl)
decodeSym 33  = Just (Element SymStrSubstr Refl)
decodeSym 34  = Just (Element SymStrCmp Refl)
decodeSym 35  = Just (Element SymStrToInt Refl)
decodeSym 36  = Just (Element SymStrToDouble Refl)
decodeSym 37  = Just (Element SymIoGetLine Refl)
decodeSym 38  = Just (Element SymIoGetByte Refl)
decodeSym 39  = Just (Element SymIoPutU Refl)
decodeSym 40  = Just (Element SymIoPutF64 Refl)
decodeSym 41  = Just (Element SymIoPutBig Refl)
decodeSym 42  = Just (Element SymBigFromIntS Refl)
decodeSym 43  = Just (Element SymBigFromIntU Refl)
decodeSym 44  = Just (Element SymBigToInt Refl)
decodeSym 45  = Just (Element SymIoArgCount Refl)
decodeSym 46  = Just (Element SymIoArg Refl)
decodeSym 47  = Just (Element SymBigPred Refl)
decodeSym 48  = Just (Element SymSmallWord Refl)
decodeSym 49  = Just (Element SymStrScalarAt Refl)
decodeSym 50  = Just (Element SymStrDropBytes Refl)
decodeSym 51  = Just (Element SymIoStrerror Refl)
decodeSym 52  = Just (Element SymIoBufferCopy Refl)
decodeSym 53  = Just (Element SymIoBufferSetString Refl)
decodeSym 54  = Just (Element SymIoBufferGetString Refl)
decodeSym 55  = Just (Element SymIoReadBytes Refl)
decodeSym 56  = Just (Element SymIoWriteBytes Refl)
decodeSym 57  = Just (Element SymIoEof Refl)
decodeSym 58  = Just (Element SymIoFileOpen Refl)
decodeSym 59  = Just (Element SymIoFileClose Refl)
decodeSym 60  = Just (Element SymIoFileError Refl)
decodeSym 61  = Just (Element SymIoFileErrno Refl)
decodeSym 62  = Just (Element SymIoFileReadLine Refl)
decodeSym 63  = Just (Element SymIoFileReadChars Refl)
decodeSym 64  = Just (Element SymIoFileReadChar Refl)
decodeSym 65  = Just (Element SymIoFileWriteLine Refl)
decodeSym 66  = Just (Element SymIoFileFlush Refl)
decodeSym 67  = Just (Element SymIoFileSeekLine Refl)
decodeSym 68  = Just (Element SymIoFileRemove Refl)
decodeSym 69  = Just (Element SymIoFileSize Refl)
decodeSym 70  = Just (Element SymIoFilePoll Refl)
decodeSym 71  = Just (Element SymIoFileIsTty Refl)
decodeSym 72  = Just (Element SymIoFileTime Refl)
decodeSym 73  = Just (Element SymHandleFileTimeAtimeSec Refl)
decodeSym 74  = Just (Element SymHandleFileTimeAtimeNsec Refl)
decodeSym 75  = Just (Element SymHandleFileTimeMtimeSec Refl)
decodeSym 76  = Just (Element SymHandleFileTimeMtimeNsec Refl)
decodeSym 77  = Just (Element SymHandleFileTimeCtimeSec Refl)
decodeSym 78  = Just (Element SymHandleFileTimeCtimeNsec Refl)
decodeSym 79  = Just (Element SymIoFileChmod Refl)
decodeSym 80  = Just (Element SymIoDirCurrent Refl)
decodeSym 81  = Just (Element SymIoDirChange Refl)
decodeSym 82  = Just (Element SymIoDirCreate Refl)
decodeSym 83  = Just (Element SymIoDirRemove Refl)
decodeSym 84  = Just (Element SymIoDirOpen Refl)
decodeSym 85  = Just (Element SymIoDirClose Refl)
decodeSym 86  = Just (Element SymIoDirEntry Refl)
decodeSym 87  = Just (Element SymIoEnvGet Refl)
decodeSym 88  = Just (Element SymIoEnvPair Refl)
decodeSym 89  = Just (Element SymIoEnvSet Refl)
decodeSym 90  = Just (Element SymIoEnvUnset Refl)
decodeSym 91  = Just (Element SymIoSleep Refl)
decodeSym 92  = Just (Element SymIoUsleep Refl)
decodeSym 93  = Just (Element SymIoTime Refl)
decodeSym 94  = Just (Element SymIoPid Refl)
decodeSym 95  = Just (Element SymIoTermRaw Refl)
decodeSym 96  = Just (Element SymIoTermReset Refl)
decodeSym 97  = Just (Element SymIoTermCols Refl)
decodeSym 98  = Just (Element SymIoTermLines Refl)
decodeSym 99  = Just (Element SymIoErrno Refl)
decodeSym 100 = Just (Element SymIoClockMonotonic Refl)
decodeSym 101 = Just (Element SymIoClockUtc Refl)
decodeSym 102 = Just (Element SymIoClockProcess Refl)
decodeSym 103 = Just (Element SymIoClockThread Refl)
decodeSym 104 = Just (Element SymHandleString Refl)
decodeSym 105 = Just (Element SymIoHandleFree Refl)
decodeSym 106 = Just (Element SymHandleHoldsString Refl)
decodeSym 107 = Just (Element SymIoNProcessors Refl)
decodeSym 109 = Just (Element SymStrConcat Refl)
decodeSym 110 = Just (Element SymStrPutS Refl)
decodeSym 111 = Just (Element SymStrPutC Refl)
decodeSym 112 = Just (Element SymStrPutI Refl)
decodeSym 113 = Just (Element SymStrPutU Refl)
decodeSym 114 = Just (Element SymStrPutD Refl)
decodeSym 115 = Just (Element SymStrPutB Refl)
decodeSym 116 = Just (Element SymIoPipeOpen Refl)
decodeSym 117 = Just (Element SymIoPipeClose Refl)
decodeSym 118 = Just (Element SymIoGrant Refl)
decodeSym 119 = Just (Element SymIoJobs Refl)
decodeSym 120 = Just (Element SymKt128Init Refl)
decodeSym 121 = Just (Element SymKt128Update Refl)
decodeSym 122 = Just (Element SymKt128Finalize Refl)
decodeSym 123 = Just (Element SymKt128Oneshot Refl)
decodeSym _   = Nothing

||| Decode a canonical 1-byte wire tag.
public export
symFromCode : Bits8 -> Maybe BuiltinSym
symFromCode b with (decodeSym b)
  _ | Just (Element s _) = Just s
  _ | Nothing            = Nothing

||| Every builtin roundtrips through its canonical `Bits8` wire tag.
public export
0 symCodeRoundtrip : (s : BuiltinSym) -> symFromCode (symCode s) = Just s
symCodeRoundtrip SymIoPutStr                = Refl
symCodeRoundtrip SymIoPutChar               = Refl
symCodeRoundtrip SymIoPutS                  = Refl
symCodeRoundtrip SymExit                    = Refl
symCodeRoundtrip SymStrLength               = Refl
symCodeRoundtrip SymStrBytesLength          = Refl
symCodeRoundtrip SymStrScalarBytes          = Refl
symCodeRoundtrip SymStrFreeze               = Refl
symCodeRoundtrip SymBigAdd                  = Refl
symCodeRoundtrip SymBigCmp                  = Refl
symCodeRoundtrip SymNatFromBig              = Refl
symCodeRoundtrip SymToInt                   = Refl
symCodeRoundtrip SymBigSub                  = Refl
symCodeRoundtrip SymBigMul                  = Refl
symCodeRoundtrip SymBigDiv                  = Refl
symCodeRoundtrip SymBigMod                  = Refl
symCodeRoundtrip SymBigNeg                  = Refl
symCodeRoundtrip SymBigAnd                  = Refl
symCodeRoundtrip SymBigOr                   = Refl
symCodeRoundtrip SymBigXor                  = Refl
symCodeRoundtrip SymBigShl                  = Refl
symCodeRoundtrip SymBigShr                  = Refl
symCodeRoundtrip SymBigFromDouble           = Refl
symCodeRoundtrip SymBigToDouble             = Refl
symCodeRoundtrip SymBigFromStr              = Refl
symCodeRoundtrip SymStrHead                 = Refl
symCodeRoundtrip SymStrTail                 = Refl
symCodeRoundtrip SymStrIndex                = Refl
symCodeRoundtrip SymStrReverse              = Refl
symCodeRoundtrip SymStrSubstr               = Refl
symCodeRoundtrip SymStrCmp                  = Refl
symCodeRoundtrip SymStrToInt                = Refl
symCodeRoundtrip SymStrToDouble             = Refl
symCodeRoundtrip SymIoGetLine               = Refl
symCodeRoundtrip SymIoGetByte               = Refl
symCodeRoundtrip SymIoPutU                  = Refl
symCodeRoundtrip SymIoPutF64                = Refl
symCodeRoundtrip SymIoPutBig                = Refl
symCodeRoundtrip SymBigFromIntS             = Refl
symCodeRoundtrip SymBigFromIntU             = Refl
symCodeRoundtrip SymBigToInt                = Refl
symCodeRoundtrip SymIoArgCount              = Refl
symCodeRoundtrip SymIoArg                   = Refl
symCodeRoundtrip SymBigPred                 = Refl
symCodeRoundtrip SymSmallWord               = Refl
symCodeRoundtrip SymStrScalarAt             = Refl
symCodeRoundtrip SymStrDropBytes            = Refl
symCodeRoundtrip SymIoStrerror              = Refl
symCodeRoundtrip SymIoBufferCopy            = Refl
symCodeRoundtrip SymIoBufferSetString       = Refl
symCodeRoundtrip SymIoBufferGetString       = Refl
symCodeRoundtrip SymIoReadBytes             = Refl
symCodeRoundtrip SymIoWriteBytes            = Refl
symCodeRoundtrip SymIoEof                   = Refl
symCodeRoundtrip SymIoFileOpen              = Refl
symCodeRoundtrip SymIoFileClose             = Refl
symCodeRoundtrip SymIoFileError             = Refl
symCodeRoundtrip SymIoFileErrno             = Refl
symCodeRoundtrip SymIoFileReadLine          = Refl
symCodeRoundtrip SymIoFileReadChars         = Refl
symCodeRoundtrip SymIoFileReadChar          = Refl
symCodeRoundtrip SymIoFileWriteLine         = Refl
symCodeRoundtrip SymIoFileFlush             = Refl
symCodeRoundtrip SymIoFileSeekLine          = Refl
symCodeRoundtrip SymIoFileRemove            = Refl
symCodeRoundtrip SymIoFileSize              = Refl
symCodeRoundtrip SymIoFilePoll              = Refl
symCodeRoundtrip SymIoFileIsTty             = Refl
symCodeRoundtrip SymIoFileTime              = Refl
symCodeRoundtrip SymHandleFileTimeAtimeSec  = Refl
symCodeRoundtrip SymHandleFileTimeAtimeNsec = Refl
symCodeRoundtrip SymHandleFileTimeMtimeSec  = Refl
symCodeRoundtrip SymHandleFileTimeMtimeNsec = Refl
symCodeRoundtrip SymHandleFileTimeCtimeSec  = Refl
symCodeRoundtrip SymHandleFileTimeCtimeNsec = Refl
symCodeRoundtrip SymIoFileChmod             = Refl
symCodeRoundtrip SymIoDirCurrent            = Refl
symCodeRoundtrip SymIoDirChange             = Refl
symCodeRoundtrip SymIoDirCreate             = Refl
symCodeRoundtrip SymIoDirRemove             = Refl
symCodeRoundtrip SymIoDirOpen               = Refl
symCodeRoundtrip SymIoDirClose              = Refl
symCodeRoundtrip SymIoDirEntry              = Refl
symCodeRoundtrip SymIoEnvGet                = Refl
symCodeRoundtrip SymIoEnvPair               = Refl
symCodeRoundtrip SymIoEnvSet                = Refl
symCodeRoundtrip SymIoEnvUnset              = Refl
symCodeRoundtrip SymIoSleep                 = Refl
symCodeRoundtrip SymIoUsleep                = Refl
symCodeRoundtrip SymIoTime                  = Refl
symCodeRoundtrip SymIoPid                   = Refl
symCodeRoundtrip SymIoTermRaw               = Refl
symCodeRoundtrip SymIoTermReset             = Refl
symCodeRoundtrip SymIoTermCols              = Refl
symCodeRoundtrip SymIoTermLines             = Refl
symCodeRoundtrip SymIoErrno                 = Refl
symCodeRoundtrip SymIoClockMonotonic        = Refl
symCodeRoundtrip SymIoClockUtc              = Refl
symCodeRoundtrip SymIoClockProcess          = Refl
symCodeRoundtrip SymIoClockThread           = Refl
symCodeRoundtrip SymHandleString            = Refl
symCodeRoundtrip SymIoHandleFree            = Refl
symCodeRoundtrip SymHandleHoldsString       = Refl
symCodeRoundtrip SymIoNProcessors           = Refl
symCodeRoundtrip SymStrConcat               = Refl
symCodeRoundtrip SymStrPutS                 = Refl
symCodeRoundtrip SymStrPutC                 = Refl
symCodeRoundtrip SymStrPutI                 = Refl
symCodeRoundtrip SymStrPutU                 = Refl
symCodeRoundtrip SymStrPutD                 = Refl
symCodeRoundtrip SymStrPutB                 = Refl
symCodeRoundtrip SymIoPipeOpen              = Refl
symCodeRoundtrip SymIoPipeClose             = Refl
symCodeRoundtrip SymIoGrant                 = Refl
symCodeRoundtrip SymIoJobs                  = Refl
symCodeRoundtrip SymKt128Init               = Refl
symCodeRoundtrip SymKt128Update             = Refl
symCodeRoundtrip SymKt128Finalize           = Refl
symCodeRoundtrip SymKt128Oneshot            = Refl

||| Every accepted wire byte re-encodes to itself verbatim.
public export
0 symFromCodeCanon : (b : Bits8) -> (s : BuiltinSym) -> symFromCode b = Just s -> symCode s = b
symFromCodeCanon b s prf with (decodeSym b)
  symFromCodeCanon b s Refl | Just (Element s ok) = ok
  symFromCodeCanon b _ Refl | Nothing impossible

||| A symbol has exactly one encoding, and the decoder must recognize it.
public export
symbolTag : (s : BuiltinSym) -> Subset Bits8 (\b => symFromCode b = Just s)
symbolTag s = Element (symCode s) (symCodeRoundtrip s)

public export
Eq BuiltinSym where
  a == b = symCode a == symCode b

||| Sealed builtin ABI descriptor. Constructible only inside `UOp.ExtSym`
||| via `builtinExtSym`, preventing forged effect or memory summaries.
export
record ExtSym where
  constructor MkExtSym
  esName      : String
  esParamSpec : BuiltinParams
  esRet       : Ty
  esEffects   : Effects
  esMem       : MemEffect
  esAllocates : Bool

public export
(.name) : ExtSym -> String
(.name) (MkExtSym n _ _ _ _ _) = n

public export
(.paramSpec) : ExtSym -> BuiltinParams
(.paramSpec) (MkExtSym _ ps _ _ _ _) = ps

public export
(.params) : ExtSym -> List (Ty, OwnershipMode)
(.params) (MkExtSym _ (FixedParams ps) _ _ _ _) = ps
(.params) (MkExtSym _ (VariadicParam _ _) _ _ _ _) = []

public export
(.ret) : ExtSym -> Ty
(.ret) (MkExtSym _ _ r _ _ _) = r

public export
(.effects) : ExtSym -> Effects
(.effects) (MkExtSym _ _ _ e _ _) = e

public export
(.mem) : ExtSym -> MemEffect
(.mem) (MkExtSym _ _ _ _ m _) = m

public export
(.allocates) : ExtSym -> Bool
(.allocates) (MkExtSym _ _ _ _ _ a) = a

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
builtinExtSym SymIoPutStr                = MkExtSym "idris_rt_io_put_str" (FixedParams [br TStr]) TUnit effIO MemWrite False
builtinExtSym SymIoPutChar               = MkExtSym "idris_rt_io_put_char" (FixedParams [br TChar]) TUnit effIO MemWrite False
builtinExtSym SymIoPutS                  = MkExtSym "idris_rt_io_put_s" (FixedParams [br ti64]) TUnit effIO MemWrite False
builtinExtSym SymExit                    = MkExtSym "idris_rt_exit" (FixedParams [br tu8]) TUnit effExit MemWrite False
builtinExtSym SymStrLength               = MkExtSym "idris_rt_str_length" (FixedParams [br TStr]) ti64 pureEff MemArgMemRead False
builtinExtSym SymStrBytesLength          = MkExtSym "idris_rt_str_bytes_length" (FixedParams [br TStr]) ti64 pureEff MemArgMemRead False
builtinExtSym SymStrScalarBytes          = MkExtSym "idris_rt_str_scalar_bytes" (FixedParams [br TChar]) ti64 pureEff MemNone False
builtinExtSym SymStrFreeze               = MkExtSym "idris_rt_str_freeze" (FixedParams [ow TBuilder]) TStr pureEff MemWrite False
builtinExtSym SymBigAdd                  = MkExtSym "idris_rt_big_add" (FixedParams [br TBig, br TBig]) TBig pureEff MemWrite True
builtinExtSym SymBigCmp                  = MkExtSym "idris_rt_big_cmp" (FixedParams [br TBig, br TBig]) ti32 pureEff MemRead False
builtinExtSym SymNatFromBig              = MkExtSym "idris_rt_nat_from_big" (FixedParams [br TBig]) TBig pureEff MemWrite False
builtinExtSym SymToInt                   = MkExtSym "idris_rt_to_int" (FixedParams [br TF64]) ti64 pureEff MemNone False
builtinExtSym SymBigSub                  = MkExtSym "idris_rt_big_sub" (FixedParams [br TBig, br TBig]) TBig pureEff MemWrite True
builtinExtSym SymBigMul                  = MkExtSym "idris_rt_big_mul" (FixedParams [br TBig, br TBig]) TBig pureEff MemWrite True
builtinExtSym SymBigDiv                  = MkExtSym "idris_rt_big_div" (FixedParams [br TBig, br TBig]) TBig pureEff MemWrite True
builtinExtSym SymBigMod                  = MkExtSym "idris_rt_big_mod" (FixedParams [br TBig, br TBig]) TBig pureEff MemWrite True
builtinExtSym SymBigNeg                  = MkExtSym "idris_rt_big_neg" (FixedParams [br TBig]) TBig pureEff MemWrite True
builtinExtSym SymBigAnd                  = MkExtSym "idris_rt_big_and" (FixedParams [br TBig, br TBig]) TBig pureEff MemWrite True
builtinExtSym SymBigOr                   = MkExtSym "idris_rt_big_or" (FixedParams [br TBig, br TBig]) TBig pureEff MemWrite True
builtinExtSym SymBigXor                  = MkExtSym "idris_rt_big_xor" (FixedParams [br TBig, br TBig]) TBig pureEff MemWrite True
builtinExtSym SymBigShl                  = MkExtSym "idris_rt_big_shl" (FixedParams [br TBig, br TBig]) TBig pureEff MemWrite True
builtinExtSym SymBigShr                  = MkExtSym "idris_rt_big_shr" (FixedParams [br TBig, br TBig]) TBig pureEff MemWrite True
builtinExtSym SymBigFromDouble           = MkExtSym "idris_rt_big_from_double" (FixedParams [br TF64]) TBig pureEff MemWrite True
builtinExtSym SymBigToDouble             = MkExtSym "idris_rt_big_to_double" (FixedParams [br TBig]) TF64 pureEff MemRead False
builtinExtSym SymBigFromStr              = MkExtSym "idris_rt_big_from_str" (FixedParams [br TStr]) TBig pureEff MemWrite True
builtinExtSym SymStrHead                 = MkExtSym "idris_rt_str_head" (FixedParams [br TStr]) TChar pureEff MemArgMemRead False
builtinExtSym SymStrTail                 = MkExtSym "idris_rt_str_tail" (FixedParams [br TStr]) TStr pureEff MemWrite True
builtinExtSym SymStrIndex                = MkExtSym "idris_rt_str_index" (FixedParams [br TStr, br ti64]) TChar pureEff MemArgMemRead False
builtinExtSym SymStrReverse              = MkExtSym "idris_rt_str_reverse" (FixedParams [br TStr]) TStr pureEff MemWrite True
builtinExtSym SymStrSubstr               = MkExtSym "idris_rt_str_substr" (FixedParams [br TStr, br ti64, br ti64]) TStr pureEff MemWrite True
builtinExtSym SymStrCmp                  = MkExtSym "idris_rt_str_cmp" (FixedParams [br TStr, br TStr]) ti32 pureEff MemRead False
builtinExtSym SymStrToInt                = MkExtSym "idris_rt_str_to_int" (FixedParams [br TStr]) ti64 pureEff MemRead False
builtinExtSym SymStrToDouble             = MkExtSym "idris_rt_str_to_double" (FixedParams [br TStr]) TF64 pureEff MemRead False
builtinExtSym SymIoGetLine               = MkExtSym "idris_rt_io_get_line" (FixedParams []) TStr effIO MemWrite True
builtinExtSym SymIoGetByte               = MkExtSym "idris_rt_io_get_byte" (FixedParams []) ti32 effIO MemWrite False
builtinExtSym SymIoPutU                  = MkExtSym "idris_rt_io_put_u" (FixedParams [br tu64]) TUnit effIO MemWrite False
builtinExtSym SymIoPutF64                = MkExtSym "idris_rt_io_put_f64" (FixedParams [br TF64]) TUnit effIO MemWrite False
builtinExtSym SymIoPutBig                = MkExtSym "idris_rt_io_put_big" (FixedParams [br TBig]) TUnit effIO MemWrite False
builtinExtSym SymBigFromIntS             = MkExtSym "idris_rt_big_from_int_s" (FixedParams [br ti64]) TBig pureEff MemWrite True
builtinExtSym SymBigFromIntU             = MkExtSym "idris_rt_big_from_int_u" (FixedParams [br tu64]) TBig pureEff MemWrite True
builtinExtSym SymBigToInt                = MkExtSym "idris_rt_big_to_int" (FixedParams [br TBig]) ti64 pureEff MemRead False
builtinExtSym SymIoArgCount              = MkExtSym "idris_rt_io_arg_count" (FixedParams []) ti64 pureEff MemRead False
builtinExtSym SymIoArg                   = MkExtSym "idris_rt_io_arg" (FixedParams [br ti64]) TStr pureEff MemWrite True
builtinExtSym SymBigPred                 = MkExtSym "idris_rt_big_pred" (FixedParams [br TBig]) TBig pureEff MemWrite True
builtinExtSym SymSmallWord               = MkExtSym "idris_rt_small_word" (FixedParams [br ti64]) TBig pureEff MemNone False
builtinExtSym SymStrScalarAt             = MkExtSym "idris_rt_str_scalar_at" (FixedParams [br TStr, br ti64]) TChar pureEff MemArgMemRead False
builtinExtSym SymStrDropBytes            = MkExtSym "idris_rt_str_drop_bytes" (FixedParams [br TStr, br ti64]) TStr pureEff MemWrite True
builtinExtSym SymIoStrerror              = MkExtSym "idris_rt_io_strerror" (FixedParams [br ti64]) TStr pureEff MemWrite True
builtinExtSym SymIoBufferCopy            = MkExtSym "idris_rt_io_buffer_copy" (FixedParams [br TBuffer, br ti64, br ti64, br TBuffer, br ti64]) TUnit effIO MemWrite False
builtinExtSym SymIoBufferSetString       = MkExtSym "idris_rt_io_buffer_set_string" (FixedParams [br TBuffer, br ti64, br TStr]) TUnit effIO MemWrite False
builtinExtSym SymIoBufferGetString       = MkExtSym "idris_rt_io_buffer_get_string" (FixedParams [br TBuffer, br ti64, br ti64]) TStr effIO MemWrite True
builtinExtSym SymIoReadBytes             = MkExtSym "idris_rt_io_read_bytes" (FixedParams [br ti64, br TBuffer, br ti64, br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoWriteBytes            = MkExtSym "idris_rt_io_write_bytes" (FixedParams [br ti64, br TBuffer, br ti64, br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoEof                   = MkExtSym "idris_rt_io_eof" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoFileOpen              = MkExtSym "idris_rt_io_file_open" (FixedParams [br TStr, br TStr]) ti64 effIO MemWrite False
-- A File can hold a child process. Both ways of closing it can wait.
builtinExtSym SymIoFileClose             = MkExtSym "idris_rt_io_file_close" (FixedParams [br ti64]) TUnit (joinEff effIO effWait) MemWrite False
builtinExtSym SymIoPipeOpen              = MkExtSym "idris_rt_io_pipe_open" (FixedParams [br TStr, br TStr]) ti64 effIO MemWrite False
builtinExtSym SymIoPipeClose             = MkExtSym "idris_rt_io_pipe_close" (FixedParams [br ti64]) ti64 (joinEff effIO effWait) MemWrite False
builtinExtSym SymIoGrant                 = MkExtSym "idris_rt_io_grant" (FixedParams []) ti64 effIO MemWrite False
builtinExtSym SymIoJobs                  = MkExtSym "idris_rt_io_jobs" (FixedParams [br TStr]) TStr (joinEff effIO effWait) MemWrite True
builtinExtSym SymIoFileError             = MkExtSym "idris_rt_io_file_error" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoFileErrno             = MkExtSym "idris_rt_io_file_errno" (FixedParams []) ti64 effIO MemRead False
builtinExtSym SymIoFileReadLine          = MkExtSym "idris_rt_io_file_read_line" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoFileReadChars         = MkExtSym "idris_rt_io_file_read_chars" (FixedParams [br ti64, br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoFileReadChar          = MkExtSym "idris_rt_io_file_read_char" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoFileWriteLine         = MkExtSym "idris_rt_io_file_write_line" (FixedParams [br ti64, br TStr]) ti64 effIO MemWrite False
builtinExtSym SymIoFileFlush             = MkExtSym "idris_rt_io_file_flush" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoFileSeekLine          = MkExtSym "idris_rt_io_file_seek_line" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoFileRemove            = MkExtSym "idris_rt_io_file_remove" (FixedParams [br TStr]) ti64 effIO MemWrite False
builtinExtSym SymIoFileSize              = MkExtSym "idris_rt_io_file_size" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoFilePoll              = MkExtSym "idris_rt_io_file_poll" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoFileIsTty             = MkExtSym "idris_rt_io_file_is_tty" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoFileTime              = MkExtSym "idris_rt_io_file_time" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymHandleFileTimeAtimeSec  = MkExtSym "idris_rt_handle_file_time_atime_sec" (FixedParams [br ti64]) ti64 pureEff MemRead False
builtinExtSym SymHandleFileTimeAtimeNsec = MkExtSym "idris_rt_handle_file_time_atime_nsec" (FixedParams [br ti64]) ti64 pureEff MemRead False
builtinExtSym SymHandleFileTimeMtimeSec  = MkExtSym "idris_rt_handle_file_time_mtime_sec" (FixedParams [br ti64]) ti64 pureEff MemRead False
builtinExtSym SymHandleFileTimeMtimeNsec = MkExtSym "idris_rt_handle_file_time_mtime_nsec" (FixedParams [br ti64]) ti64 pureEff MemRead False
builtinExtSym SymHandleFileTimeCtimeSec  = MkExtSym "idris_rt_handle_file_time_ctime_sec" (FixedParams [br ti64]) ti64 pureEff MemRead False
builtinExtSym SymHandleFileTimeCtimeNsec = MkExtSym "idris_rt_handle_file_time_ctime_nsec" (FixedParams [br ti64]) ti64 pureEff MemRead False
builtinExtSym SymIoFileChmod             = MkExtSym "idris_rt_io_file_chmod" (FixedParams [br TStr, br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoDirCurrent            = MkExtSym "idris_rt_io_dir_current" (FixedParams []) ti64 effIO MemWrite False
builtinExtSym SymIoDirChange             = MkExtSym "idris_rt_io_dir_change" (FixedParams [br TStr]) ti64 effIO MemWrite False
builtinExtSym SymIoDirCreate             = MkExtSym "idris_rt_io_dir_create" (FixedParams [br TStr]) ti64 effIO MemWrite False
builtinExtSym SymIoDirRemove             = MkExtSym "idris_rt_io_dir_remove" (FixedParams [br TStr]) TUnit effIO MemWrite False
builtinExtSym SymIoDirOpen               = MkExtSym "idris_rt_io_dir_open" (FixedParams [br TStr]) ti64 effIO MemWrite False
builtinExtSym SymIoDirClose              = MkExtSym "idris_rt_io_dir_close" (FixedParams [br ti64]) TUnit effIO MemWrite False
builtinExtSym SymIoDirEntry              = MkExtSym "idris_rt_io_dir_entry" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoEnvGet                = MkExtSym "idris_rt_io_env_get" (FixedParams [br TStr]) ti64 effIO MemWrite False
builtinExtSym SymIoEnvPair               = MkExtSym "idris_rt_io_env_pair" (FixedParams [br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoEnvSet                = MkExtSym "idris_rt_io_env_set" (FixedParams [br TStr, br TStr, br ti64]) ti64 effIO MemWrite False
builtinExtSym SymIoEnvUnset              = MkExtSym "idris_rt_io_env_unset" (FixedParams [br TStr]) ti64 effIO MemWrite False
builtinExtSym SymIoSleep                 = MkExtSym "idris_rt_io_sleep" (FixedParams [br ti64]) TUnit effIO MemWrite False
builtinExtSym SymIoUsleep                = MkExtSym "idris_rt_io_usleep" (FixedParams [br ti64]) TUnit effIO MemWrite False
builtinExtSym SymIoTime                  = MkExtSym "idris_rt_io_time" (FixedParams []) ti64 effIO MemWrite False
builtinExtSym SymIoPid                   = MkExtSym "idris_rt_io_pid" (FixedParams []) ti64 effIO MemRead False
builtinExtSym SymIoTermRaw               = MkExtSym "idris_rt_io_term_raw" (FixedParams []) ti64 effIO MemWrite False
builtinExtSym SymIoTermReset             = MkExtSym "idris_rt_io_term_reset" (FixedParams []) TUnit effIO MemWrite False
builtinExtSym SymIoTermCols              = MkExtSym "idris_rt_io_term_cols" (FixedParams []) ti64 effIO MemWrite False
builtinExtSym SymIoTermLines             = MkExtSym "idris_rt_io_term_lines" (FixedParams []) ti64 effIO MemWrite False
builtinExtSym SymIoErrno                 = MkExtSym "idris_rt_io_errno" (FixedParams []) ti64 effIO MemRead False
builtinExtSym SymIoClockMonotonic        = MkExtSym "idris_rt_io_clock_monotonic" (FixedParams []) ti64 effIO MemWrite False
builtinExtSym SymIoClockUtc              = MkExtSym "idris_rt_io_clock_utc" (FixedParams []) ti64 effIO MemWrite False
builtinExtSym SymIoClockProcess          = MkExtSym "idris_rt_io_clock_process" (FixedParams []) ti64 effIO MemWrite False
builtinExtSym SymIoClockThread           = MkExtSym "idris_rt_io_clock_thread" (FixedParams []) ti64 effIO MemWrite False
builtinExtSym SymHandleString            = MkExtSym "idris_rt_handle_string" (FixedParams [br ti64]) TStr effIO MemWrite False
builtinExtSym SymIoHandleFree            = MkExtSym "idris_rt_io_handle_free" (FixedParams [br ti64]) TUnit effIO MemWrite False
builtinExtSym SymHandleHoldsString       = MkExtSym "idris_rt_handle_holds_string" (FixedParams [br ti64]) TBool pureEff MemRead False
builtinExtSym SymIoNProcessors           = MkExtSym "idris_rt_io_n_processors" (FixedParams []) ti64 effIO MemRead False
builtinExtSym SymStrConcat               = MkExtSym "idris_rt_str_concat" (VariadicParam TStr Borrow) TStr pureEff MemNone True
builtinExtSym SymStrPutS                 = MkExtSym "idris_rt_str_put_s_bld" (FixedParams [ow TBuilder, br TStr]) TBuilder pureEff MemWrite True
builtinExtSym SymStrPutC                 = MkExtSym "idris_rt_str_put_c_bld" (FixedParams [ow TBuilder, br TChar]) TBuilder pureEff MemWrite True
builtinExtSym SymStrPutI                 = MkExtSym "idris_rt_str_put_i_bld" (FixedParams [ow TBuilder, br ti64]) TBuilder pureEff MemWrite True
builtinExtSym SymStrPutU                 = MkExtSym "idris_rt_str_put_u_bld" (FixedParams [ow TBuilder, br tu64]) TBuilder pureEff MemWrite True
builtinExtSym SymStrPutD                 = MkExtSym "idris_rt_str_put_d_bld" (FixedParams [ow TBuilder, br TF64]) TBuilder pureEff MemWrite True
builtinExtSym SymStrPutB                 = MkExtSym "idris_rt_str_put_b_bld" (FixedParams [ow TBuilder, br TBig]) TBuilder pureEff MemWrite True
builtinExtSym SymKt128Init               = MkExtSym "idris_rt_kt128_init" (FixedParams [br TBuffer, br ti64]) TUnit effIO MemWrite False
builtinExtSym SymKt128Update             = MkExtSym "idris_rt_kt128_update" (FixedParams [br TBuffer, br TBuffer, br ti64, br ti64]) TUnit effIO MemWrite False
builtinExtSym SymKt128Finalize           = MkExtSym "idris_rt_kt128_finalize" (FixedParams [br TBuffer, br TBuffer]) TUnit effIO MemWrite False
builtinExtSym SymKt128Oneshot            = MkExtSym "idris_rt_kt128_oneshot" (FixedParams [br TBuffer, br ti64, br ti64, br TBuffer, br ti64, br ti64, br TBuffer]) TUnit effIO MemWrite False

public export
symName : BuiltinSym -> String
symName s = (builtinExtSym s).name

public export
Show BuiltinSym where
  show = symName

public export
builtinEffects : BuiltinSym -> Effects
builtinEffects bs = (builtinExtSym bs).effects

public export
builtinMem : BuiltinSym -> MemEffect
builtinMem bs = (builtinExtSym bs).mem

public export
builtinAllocates : BuiltinSym -> Bool
builtinAllocates bs = (builtinExtSym bs).allocates

public export
builtinCanHashCons : BuiltinSym -> Bool
builtinCanHashCons bs = extCanHashCons (builtinExtSym bs)

public export
builtinInvalidatesHeapReads : BuiltinSym -> Bool
builtinInvalidatesHeapReads bs = extSymInvalidatesHeapReads (builtinExtSym bs)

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

data RustKeyKind = RustKeyPrimitive | RustKeySymbol

data RustKey : RustKeyKind -> Type where
  MkRustKey : String -> RustKey k

Eq (RustKey k) where
  MkRustKey a == MkRustKey b = a == b

Ord (RustKey k) where
  compare (MkRustKey a) (MkRustKey b) = compare a b

export
data RustRegistry =
  Registry (SM.SortedMap (RustKey RustKeyPrimitive) RustLeaf)
           (SM.SortedMap (RustKey RustKeySymbol) RustLeaf)

export
noImports : RustRegistry
noImports = Registry SM.empty SM.empty

export
indexImports : List RustLeaf -> Either ExtSymError RustRegistry
indexImports = foldlM register noImports
  where
    register : RustRegistry -> RustLeaf -> Either ExtSymError RustRegistry
    register (Registry names keys) leaf = do
      let pname = leaf.primitive
          sym   = leaf.symbol
          pk    = MkRustKey {k = RustKeyPrimitive} pname
          sk    = MkRustKey {k = RustKeySymbol} sym
      Nothing <- pure (SM.lookup pk names)
        | Just _ => Left (ErrRustName AmbiguousRustPrim pname)
      Nothing <- pure (SM.lookup sk keys)
        | Just _ => Left (ErrRustName AmbiguousRustSymbol sym)
      Right (Registry (SM.insert pk leaf names) (SM.insert sk leaf keys))

export
resolvePrimitive : RustRegistry -> String -> Maybe RustLeaf
resolvePrimitive (Registry names _) name = SM.lookup (MkRustKey name) names

export
resolveImport : RustRegistry -> String -> Maybe RustLeaf
resolveImport (Registry _ keys) key = SM.lookup (MkRustKey key) keys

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
