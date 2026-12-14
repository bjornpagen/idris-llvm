-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Closed runtime symbols with a checked wire-ID bijection and ABI metadata.
module UOp.ExtSym

import Data.List
import Data.SortedMap as SM
import UOp.Bits
import UOp.Effects
import UOp.Types

%default total

-- These are the measured ABI decisions. A shared slice and a writable
-- receipt both occupy two C operands, but only a driver operation can
-- name a receipt. Retain the distinction until the final call.
public export
data RustExtension = RustPlain | RustZeroExt | RustSignExt

public export
data RustScalar
  = RustInt Width Signedness
  | RustExt8 Signedness
  | RustExt16 Signedness
  | RustExt32 Signedness
  | RustDouble

public export
data RustInput = RustValue RustScalar | RustSlice

public export
data RustStep = RustPoll | RustWait | RustRequest | RustCancel

public export
data RustSignature
  = RustDigest
  | RustDirect (List RustInput) (Maybe RustScalar)
  | RustStart (List RustInput)
  | RustCollect RustStep
  | RustClose

public export
record RustLeaf where
  constructor MkRustLeaf
  leafModule : String
  binding : String
  contractDigest : String
  signature : RustSignature
  frameBytes : Nat

abiScalar : RustScalar -> (Ty, RustExtension)
abiScalar (RustInt w s) = (TInt w s, RustPlain)
abiScalar (RustExt8 s) = (TInt W8 s, if s == Signed then RustSignExt else RustZeroExt)
abiScalar (RustExt16 s) = (TInt W16 s, if s == Signed then RustSignExt else RustZeroExt)
abiScalar (RustExt32 s) = (TInt W32 s, if s == Signed then RustSignExt else RustZeroExt)
abiScalar RustDouble = (TF64, RustPlain)

public export
rustParams : RustLeaf -> List (Ty, RustExtension)
rustParams leaf = case leaf.signature of
  RustDigest => []
  RustDirect args _ => concatMap flatten args
  RustStart args => concatMap flatten args
  RustCollect _ => key :: buffer
  RustClose => [key]
  where
    key : (Ty, RustExtension)
    key = (TInt W64 Unsigned, RustPlain)

    buffer : List (Ty, RustExtension)
    buffer = [(TBuffer, RustPlain), (TInt W64 Signed, RustPlain)]

    flatten : RustInput -> List (Ty, RustExtension)
    flatten RustSlice = buffer
    flatten (RustValue s) = [abiScalar s]

public export
rustReturn : RustLeaf -> (Ty, RustExtension)
rustReturn leaf = case leaf.signature of
  RustDirect _ ret => maybe (TUnit, RustPlain) abiScalar ret
  _ => (TInt W64 Unsigned, RustPlain)

public export
(.result) : RustLeaf -> Ty
(.result) = fst . rustReturn

public export
(.operands) : RustLeaf -> List Ty
(.operands) = map fst . rustParams

public export
(.primitive) : RustLeaf -> String
(.primitive) leaf = leaf.leafModule ++ ".Internal.Native.prim__" ++ leaf.binding

-- The linker identity is also the key in the executable graph. Changing
-- any part of a sealed contract requires relinking its own operations.
public export
(.symbol) : RustLeaf -> String
(.symbol) leaf = "r2i_" ++ leaf.contractDigest ++ "_" ++ leaf.binding

export
data RustRegistry = Registry (SM.SortedMap String RustLeaf) (SM.SortedMap String RustLeaf)

export
noImports : RustRegistry
noImports = Registry SM.empty SM.empty

export
indexImports : List RustLeaf -> Either String RustRegistry
indexImports = foldlM register noImports
  where
    register : RustRegistry -> RustLeaf -> Either String RustRegistry
    register (Registry names keys) leaf = do
      let pname = leaf.primitive
          symbol = leaf.symbol
      Nothing <- pure (SM.lookup pname names)
        | Just _ => Left ("ambiguous Rust primitive " ++ pname)
      Nothing <- pure (SM.lookup symbol keys)
        | Just _ => Left ("ambiguous Rust symbol " ++ symbol)
      Right (Registry (SM.insert pname leaf names) (SM.insert symbol leaf keys))

export
resolvePrimitive : RustRegistry -> String -> Maybe RustLeaf
resolvePrimitive (Registry names _) name = SM.lookup name names

export
resolveImport : RustRegistry -> String -> Maybe RustLeaf
resolveImport (Registry _ keys) key = SM.lookup key keys

||| Per-argument ownership convention at call and region boundaries.
public export
data OwnershipMode = Borrow | Owned | Unique

public export
Eq OwnershipMode where
  Borrow == Borrow = True
  Owned  == Owned  = True
  Unique == Unique = True
  _      == _      = False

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

public export
record ExtSym where
  constructor MkExtSym
  name      : String
  params    : List (Ty, OwnershipMode)
  ret       : Ty
  effects   : Effects
  mem       : MemEffect
  allocates : Bool

||| An ordered builtin can be redundant after its operands are evaluated.
||| This never licenses a floating recipe at construction.
public export
extCanHashCons : ExtSym -> Bool
extCanHashCons s =
     canEliminate s.effects
  && s.mem == MemNone
  && not s.allocates

||| Single-source heap-read invalidation predicate for external calls:
||| true iff calling `s` may write heap memory or mutate reference counts,
||| requiring cached heap-read hash-consing (`FIELD`/`TAG`/`ARRAY_INDEX`)
||| to be evicted. Distinct from observable `s.effects` (DCE/motion) and
||| `extCanHashCons s` (pure value numbering).
public export
extSymInvalidatesHeapReads : ExtSym -> Bool
extSymInvalidatesHeapReads s = s.mem == MemWrite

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
  -- 109..115: String concatenation & typed builder append primitives
  | SymStrConcat
  | SymStrPutS | SymStrPutC | SymStrPutI | SymStrPutU | SymStrPutD | SymStrPutB
  | SymIoPipeOpen | SymIoPipeClose
  | SymIoGrant | SymIoJobs

||| Canonical wire ID for each builtin.
public export
symId : BuiltinSym -> Nat
symId SymIoPutStr                = 0
symId SymIoPutChar               = 1
symId SymIoPutS                  = 2
symId SymExit                    = 3
symId SymStrLength               = 4
symId SymStrBytesLength          = 5
symId SymStrScalarBytes          = 6
symId SymStrFreeze               = 7
symId SymBigAdd                  = 8
symId SymBigCmp                  = 9
symId SymNatFromBig              = 10
symId SymToInt                   = 11
symId SymBigSub                  = 16
symId SymBigMul                  = 17
symId SymBigDiv                  = 18
symId SymBigMod                  = 19
symId SymBigNeg                  = 20
symId SymBigAnd                  = 21
symId SymBigOr                   = 22
symId SymBigXor                  = 23
symId SymBigShl                  = 24
symId SymBigShr                  = 25
symId SymBigFromDouble           = 26
symId SymBigToDouble             = 27
symId SymBigFromStr              = 28
symId SymStrHead                 = 29
symId SymStrTail                 = 30
symId SymStrIndex                = 31
symId SymStrReverse              = 32
symId SymStrSubstr               = 33
symId SymStrCmp                  = 34
symId SymStrToInt                = 35
symId SymStrToDouble             = 36
symId SymIoGetLine               = 37
symId SymIoGetByte               = 38
symId SymIoPutU                  = 39
symId SymIoPutF64                = 40
symId SymIoPutBig                = 41
symId SymBigFromIntS             = 42
symId SymBigFromIntU             = 43
symId SymBigToInt                = 44
symId SymIoArgCount              = 45
symId SymIoArg                   = 46
symId SymBigPred                 = 47
symId SymSmallWord               = 48
symId SymStrScalarAt             = 49
symId SymStrDropBytes            = 50
symId SymIoStrerror              = 51
symId SymIoBufferCopy            = 52
symId SymIoBufferSetString       = 53
symId SymIoBufferGetString       = 54
symId SymIoReadBytes             = 55
symId SymIoWriteBytes            = 56
symId SymIoEof                   = 57
symId SymIoFileOpen              = 58
symId SymIoFileClose             = 59
symId SymIoFileError             = 60
symId SymIoFileErrno             = 61
symId SymIoFileReadLine          = 62
symId SymIoFileReadChars         = 63
symId SymIoFileReadChar          = 64
symId SymIoFileWriteLine         = 65
symId SymIoFileFlush             = 66
symId SymIoFileSeekLine          = 67
symId SymIoFileRemove            = 68
symId SymIoFileSize              = 69
symId SymIoFilePoll              = 70
symId SymIoFileIsTty             = 71
symId SymIoFileTime              = 72
symId SymHandleFileTimeAtimeSec  = 73
symId SymHandleFileTimeAtimeNsec = 74
symId SymHandleFileTimeMtimeSec  = 75
symId SymHandleFileTimeMtimeNsec = 76
symId SymHandleFileTimeCtimeSec  = 77
symId SymHandleFileTimeCtimeNsec = 78
symId SymIoFileChmod             = 79
symId SymIoDirCurrent            = 80
symId SymIoDirChange             = 81
symId SymIoDirCreate             = 82
symId SymIoDirRemove             = 83
symId SymIoDirOpen               = 84
symId SymIoDirClose              = 85
symId SymIoDirEntry              = 86
symId SymIoEnvGet                = 87
symId SymIoEnvPair               = 88
symId SymIoEnvSet                = 89
symId SymIoEnvUnset              = 90
symId SymIoSleep                 = 91
symId SymIoUsleep                = 92
symId SymIoTime                  = 93
symId SymIoPid                   = 94
symId SymIoTermRaw               = 95
symId SymIoTermReset             = 96
symId SymIoTermCols              = 97
symId SymIoTermLines             = 98
symId SymIoErrno                 = 99
symId SymIoClockMonotonic        = 100
symId SymIoClockUtc              = 101
symId SymIoClockProcess          = 102
symId SymIoClockThread           = 103
symId SymHandleString            = 104
symId SymIoHandleFree            = 105
symId SymHandleHoldsString       = 106
symId SymIoNProcessors           = 107
symId SymStrConcat               = 109
symId SymStrPutS                 = 110
symId SymStrPutC                 = 111
symId SymStrPutI                 = 112
symId SymStrPutU                 = 113
symId SymStrPutD                 = 114
symId SymStrPutB                 = 115
symId SymIoPipeOpen              = 116
symId SymIoPipeClose             = 117
symId SymIoGrant                 = 118
symId SymIoJobs                  = 119

||| Decode a canonical wire ID.
public export
symFromId : Nat -> Maybe BuiltinSym
symFromId 0   = Just SymIoPutStr
symFromId 1   = Just SymIoPutChar
symFromId 2   = Just SymIoPutS
symFromId 3   = Just SymExit
symFromId 4   = Just SymStrLength
symFromId 5   = Just SymStrBytesLength
symFromId 6   = Just SymStrScalarBytes
symFromId 7   = Just SymStrFreeze
symFromId 8   = Just SymBigAdd
symFromId 9   = Just SymBigCmp
symFromId 10  = Just SymNatFromBig
symFromId 11  = Just SymToInt
symFromId 16  = Just SymBigSub
symFromId 17  = Just SymBigMul
symFromId 18  = Just SymBigDiv
symFromId 19  = Just SymBigMod
symFromId 20  = Just SymBigNeg
symFromId 21  = Just SymBigAnd
symFromId 22  = Just SymBigOr
symFromId 23  = Just SymBigXor
symFromId 24  = Just SymBigShl
symFromId 25  = Just SymBigShr
symFromId 26  = Just SymBigFromDouble
symFromId 27  = Just SymBigToDouble
symFromId 28  = Just SymBigFromStr
symFromId 29  = Just SymStrHead
symFromId 30  = Just SymStrTail
symFromId 31  = Just SymStrIndex
symFromId 32  = Just SymStrReverse
symFromId 33  = Just SymStrSubstr
symFromId 34  = Just SymStrCmp
symFromId 35  = Just SymStrToInt
symFromId 36  = Just SymStrToDouble
symFromId 37  = Just SymIoGetLine
symFromId 38  = Just SymIoGetByte
symFromId 39  = Just SymIoPutU
symFromId 40  = Just SymIoPutF64
symFromId 41  = Just SymIoPutBig
symFromId 42  = Just SymBigFromIntS
symFromId 43  = Just SymBigFromIntU
symFromId 44  = Just SymBigToInt
symFromId 45  = Just SymIoArgCount
symFromId 46  = Just SymIoArg
symFromId 47  = Just SymBigPred
symFromId 48  = Just SymSmallWord
symFromId 49  = Just SymStrScalarAt
symFromId 50  = Just SymStrDropBytes
symFromId 51  = Just SymIoStrerror
symFromId 52  = Just SymIoBufferCopy
symFromId 53  = Just SymIoBufferSetString
symFromId 54  = Just SymIoBufferGetString
symFromId 55  = Just SymIoReadBytes
symFromId 56  = Just SymIoWriteBytes
symFromId 57  = Just SymIoEof
symFromId 58  = Just SymIoFileOpen
symFromId 59  = Just SymIoFileClose
symFromId 60  = Just SymIoFileError
symFromId 61  = Just SymIoFileErrno
symFromId 62  = Just SymIoFileReadLine
symFromId 63  = Just SymIoFileReadChars
symFromId 64  = Just SymIoFileReadChar
symFromId 65  = Just SymIoFileWriteLine
symFromId 66  = Just SymIoFileFlush
symFromId 67  = Just SymIoFileSeekLine
symFromId 68  = Just SymIoFileRemove
symFromId 69  = Just SymIoFileSize
symFromId 70  = Just SymIoFilePoll
symFromId 71  = Just SymIoFileIsTty
symFromId 72  = Just SymIoFileTime
symFromId 73  = Just SymHandleFileTimeAtimeSec
symFromId 74  = Just SymHandleFileTimeAtimeNsec
symFromId 75  = Just SymHandleFileTimeMtimeSec
symFromId 76  = Just SymHandleFileTimeMtimeNsec
symFromId 77  = Just SymHandleFileTimeCtimeSec
symFromId 78  = Just SymHandleFileTimeCtimeNsec
symFromId 79  = Just SymIoFileChmod
symFromId 80  = Just SymIoDirCurrent
symFromId 81  = Just SymIoDirChange
symFromId 82  = Just SymIoDirCreate
symFromId 83  = Just SymIoDirRemove
symFromId 84  = Just SymIoDirOpen
symFromId 85  = Just SymIoDirClose
symFromId 86  = Just SymIoDirEntry
symFromId 87  = Just SymIoEnvGet
symFromId 88  = Just SymIoEnvPair
symFromId 89  = Just SymIoEnvSet
symFromId 90  = Just SymIoEnvUnset
symFromId 91  = Just SymIoSleep
symFromId 92  = Just SymIoUsleep
symFromId 93  = Just SymIoTime
symFromId 94  = Just SymIoPid
symFromId 95  = Just SymIoTermRaw
symFromId 96  = Just SymIoTermReset
symFromId 97  = Just SymIoTermCols
symFromId 98  = Just SymIoTermLines
symFromId 99  = Just SymIoErrno
symFromId 100 = Just SymIoClockMonotonic
symFromId 101 = Just SymIoClockUtc
symFromId 102 = Just SymIoClockProcess
symFromId 103 = Just SymIoClockThread
symFromId 104 = Just SymHandleString
symFromId 105 = Just SymIoHandleFree
symFromId 106 = Just SymHandleHoldsString
symFromId 107 = Just SymIoNProcessors
symFromId 109 = Just SymStrConcat
symFromId 110 = Just SymStrPutS
symFromId 111 = Just SymStrPutC
symFromId 112 = Just SymStrPutI
symFromId 113 = Just SymStrPutU
symFromId 114 = Just SymStrPutD
symFromId 115 = Just SymStrPutB
symFromId 116 = Just SymIoPipeOpen
symFromId 117 = Just SymIoPipeClose
symFromId 118 = Just SymIoGrant
symFromId 119 = Just SymIoJobs
symFromId _   = Nothing

public export
Eq BuiltinSym where
  a == b = symId a == symId b

||| Every builtin decodes to itself.
public export
symIdRoundtrip : (s : BuiltinSym) -> symFromId (symId s) = Just s
symIdRoundtrip SymIoPutStr                = Refl
symIdRoundtrip SymIoPutChar               = Refl
symIdRoundtrip SymIoPutS                  = Refl
symIdRoundtrip SymExit                    = Refl
symIdRoundtrip SymStrLength               = Refl
symIdRoundtrip SymStrBytesLength          = Refl
symIdRoundtrip SymStrScalarBytes          = Refl
symIdRoundtrip SymStrFreeze               = Refl
symIdRoundtrip SymBigAdd                  = Refl
symIdRoundtrip SymBigCmp                  = Refl
symIdRoundtrip SymNatFromBig              = Refl
symIdRoundtrip SymToInt                   = Refl
symIdRoundtrip SymBigSub                  = Refl
symIdRoundtrip SymBigMul                  = Refl
symIdRoundtrip SymBigDiv                  = Refl
symIdRoundtrip SymBigMod                  = Refl
symIdRoundtrip SymBigNeg                  = Refl
symIdRoundtrip SymBigAnd                  = Refl
symIdRoundtrip SymBigOr                   = Refl
symIdRoundtrip SymBigXor                  = Refl
symIdRoundtrip SymBigShl                  = Refl
symIdRoundtrip SymBigShr                  = Refl
symIdRoundtrip SymBigFromDouble           = Refl
symIdRoundtrip SymBigToDouble             = Refl
symIdRoundtrip SymBigFromStr              = Refl
symIdRoundtrip SymStrHead                 = Refl
symIdRoundtrip SymStrTail                 = Refl
symIdRoundtrip SymStrIndex                = Refl
symIdRoundtrip SymStrReverse              = Refl
symIdRoundtrip SymStrSubstr               = Refl
symIdRoundtrip SymStrCmp                  = Refl
symIdRoundtrip SymStrToInt                = Refl
symIdRoundtrip SymStrToDouble             = Refl
symIdRoundtrip SymIoGetLine               = Refl
symIdRoundtrip SymIoGetByte               = Refl
symIdRoundtrip SymIoPutU                  = Refl
symIdRoundtrip SymIoPutF64                = Refl
symIdRoundtrip SymIoPutBig                = Refl
symIdRoundtrip SymBigFromIntS             = Refl
symIdRoundtrip SymBigFromIntU             = Refl
symIdRoundtrip SymBigToInt                = Refl
symIdRoundtrip SymIoArgCount              = Refl
symIdRoundtrip SymIoArg                   = Refl
symIdRoundtrip SymBigPred                 = Refl
symIdRoundtrip SymSmallWord               = Refl
symIdRoundtrip SymStrScalarAt             = Refl
symIdRoundtrip SymStrDropBytes            = Refl
symIdRoundtrip SymIoStrerror              = Refl
symIdRoundtrip SymIoBufferCopy            = Refl
symIdRoundtrip SymIoBufferSetString       = Refl
symIdRoundtrip SymIoBufferGetString       = Refl
symIdRoundtrip SymIoReadBytes             = Refl
symIdRoundtrip SymIoWriteBytes            = Refl
symIdRoundtrip SymIoEof                   = Refl
symIdRoundtrip SymIoFileOpen              = Refl
symIdRoundtrip SymIoFileClose             = Refl
symIdRoundtrip SymIoFileError             = Refl
symIdRoundtrip SymIoFileErrno             = Refl
symIdRoundtrip SymIoFileReadLine          = Refl
symIdRoundtrip SymIoFileReadChars         = Refl
symIdRoundtrip SymIoFileReadChar          = Refl
symIdRoundtrip SymIoFileWriteLine         = Refl
symIdRoundtrip SymIoFileFlush             = Refl
symIdRoundtrip SymIoFileSeekLine          = Refl
symIdRoundtrip SymIoFileRemove            = Refl
symIdRoundtrip SymIoFileSize              = Refl
symIdRoundtrip SymIoFilePoll              = Refl
symIdRoundtrip SymIoFileIsTty             = Refl
symIdRoundtrip SymIoFileTime              = Refl
symIdRoundtrip SymHandleFileTimeAtimeSec  = Refl
symIdRoundtrip SymHandleFileTimeAtimeNsec = Refl
symIdRoundtrip SymHandleFileTimeMtimeSec  = Refl
symIdRoundtrip SymHandleFileTimeMtimeNsec = Refl
symIdRoundtrip SymHandleFileTimeCtimeSec  = Refl
symIdRoundtrip SymHandleFileTimeCtimeNsec = Refl
symIdRoundtrip SymIoFileChmod             = Refl
symIdRoundtrip SymIoDirCurrent            = Refl
symIdRoundtrip SymIoDirChange             = Refl
symIdRoundtrip SymIoDirCreate             = Refl
symIdRoundtrip SymIoDirRemove             = Refl
symIdRoundtrip SymIoDirOpen               = Refl
symIdRoundtrip SymIoDirClose              = Refl
symIdRoundtrip SymIoDirEntry              = Refl
symIdRoundtrip SymIoEnvGet                = Refl
symIdRoundtrip SymIoEnvPair               = Refl
symIdRoundtrip SymIoEnvSet                = Refl
symIdRoundtrip SymIoEnvUnset              = Refl
symIdRoundtrip SymIoSleep                 = Refl
symIdRoundtrip SymIoUsleep                = Refl
symIdRoundtrip SymIoTime                  = Refl
symIdRoundtrip SymIoPid                   = Refl
symIdRoundtrip SymIoTermRaw               = Refl
symIdRoundtrip SymIoTermReset             = Refl
symIdRoundtrip SymIoTermCols              = Refl
symIdRoundtrip SymIoTermLines             = Refl
symIdRoundtrip SymIoErrno                 = Refl
symIdRoundtrip SymIoClockMonotonic        = Refl
symIdRoundtrip SymIoClockUtc              = Refl
symIdRoundtrip SymIoClockProcess          = Refl
symIdRoundtrip SymIoClockThread           = Refl
symIdRoundtrip SymHandleString            = Refl
symIdRoundtrip SymIoHandleFree            = Refl
symIdRoundtrip SymHandleHoldsString       = Refl
symIdRoundtrip SymIoNProcessors           = Refl
symIdRoundtrip SymStrConcat               = Refl
symIdRoundtrip SymStrPutS                 = Refl
symIdRoundtrip SymStrPutC                 = Refl
symIdRoundtrip SymStrPutI                 = Refl
symIdRoundtrip SymStrPutU                 = Refl
symIdRoundtrip SymStrPutD                 = Refl
symIdRoundtrip SymStrPutB                 = Refl
symIdRoundtrip SymIoPipeOpen              = Refl
symIdRoundtrip SymIoPipeClose             = Refl
symIdRoundtrip SymIoGrant                 = Refl
symIdRoundtrip SymIoJobs                  = Refl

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

ioW : String -> List (Ty, OwnershipMode) -> Ty -> ExtSym
ioW nm ps r = MkExtSym nm ps r effIO MemWrite False

-- A File can hold a child process. Both ways of closing it can wait.
closeIO : String -> Ty -> ExtSym
closeIO nm r = MkExtSym nm [br ti64] r (joinEff effIO effWait) MemWrite False

ioWAlloc : String -> List (Ty, OwnershipMode) -> Ty -> ExtSym
ioWAlloc nm ps r = MkExtSym nm ps r effIO MemWrite True

ioR : String -> List (Ty, OwnershipMode) -> Ty -> ExtSym
ioR nm ps r = MkExtSym nm ps r effIO MemRead False

bgW : String -> List (Ty, OwnershipMode) -> Ty -> ExtSym
bgW nm ps r = MkExtSym nm ps r pureEff MemWrite True

stA : String -> List (Ty, OwnershipMode) -> Ty -> ExtSym
stA nm ps r = MkExtSym nm ps r pureEff MemArgMemRead False

||| ABI, effect and memory metadata for every builtin.
public export
builtinExtSym : BuiltinSym -> ExtSym
builtinExtSym SymIoPutStr                = ioW "idris_rt_io_put_str" [br TStr] TUnit
builtinExtSym SymIoPutChar               = ioW "idris_rt_io_put_char" [br TChar] TUnit
builtinExtSym SymIoPutS                  = ioW "idris_rt_io_put_s" [br ti64] TUnit
builtinExtSym SymExit                    = MkExtSym "idris_rt_exit" [br tu8] TUnit effExit MemWrite False
builtinExtSym SymStrLength               = stA "idris_rt_str_length" [br TStr] ti64
builtinExtSym SymStrBytesLength          = stA "idris_rt_str_bytes_length" [br TStr] ti64
builtinExtSym SymStrScalarBytes          = MkExtSym "idris_rt_str_scalar_bytes" [br TChar] ti64 pureEff MemNone False
builtinExtSym SymStrFreeze               = MkExtSym "idris_rt_str_freeze" [ow TBuilder] TStr pureEff MemWrite False
builtinExtSym SymBigAdd                  = bgW "idris_rt_big_add" [br TBig, br TBig] TBig
builtinExtSym SymBigCmp                  = MkExtSym "idris_rt_big_cmp" [br TBig, br TBig] ti32 pureEff MemRead False
builtinExtSym SymNatFromBig              = MkExtSym "idris_rt_nat_from_big" [br TBig] TBig pureEff MemWrite False
builtinExtSym SymToInt                   = MkExtSym "idris_rt_to_int" [br TF64] ti64 pureEff MemNone False
builtinExtSym SymBigSub                  = bgW "idris_rt_big_sub" [br TBig, br TBig] TBig
builtinExtSym SymBigMul                  = bgW "idris_rt_big_mul" [br TBig, br TBig] TBig
builtinExtSym SymBigDiv                  = bgW "idris_rt_big_div" [br TBig, br TBig] TBig
builtinExtSym SymBigMod                  = bgW "idris_rt_big_mod" [br TBig, br TBig] TBig
builtinExtSym SymBigNeg                  = bgW "idris_rt_big_neg" [br TBig] TBig
builtinExtSym SymBigAnd                  = bgW "idris_rt_big_and" [br TBig, br TBig] TBig
builtinExtSym SymBigOr                   = bgW "idris_rt_big_or" [br TBig, br TBig] TBig
builtinExtSym SymBigXor                  = bgW "idris_rt_big_xor" [br TBig, br TBig] TBig
builtinExtSym SymBigShl                  = bgW "idris_rt_big_shl" [br TBig, br TBig] TBig
builtinExtSym SymBigShr                  = bgW "idris_rt_big_shr" [br TBig, br TBig] TBig
builtinExtSym SymBigFromDouble           = bgW "idris_rt_big_from_double" [br TF64] TBig
builtinExtSym SymBigToDouble             = MkExtSym "idris_rt_big_to_double" [br TBig] TF64 pureEff MemRead False
builtinExtSym SymBigFromStr              = bgW "idris_rt_big_from_str" [br TStr] TBig
builtinExtSym SymStrHead                 = stA "idris_rt_str_head" [br TStr] TChar
builtinExtSym SymStrTail                 = bgW "idris_rt_str_tail" [br TStr] TStr
builtinExtSym SymStrIndex                = stA "idris_rt_str_index" [br TStr, br ti64] TChar
builtinExtSym SymStrReverse              = bgW "idris_rt_str_reverse" [br TStr] TStr
builtinExtSym SymStrSubstr               = bgW "idris_rt_str_substr" [br TStr, br ti64, br ti64] TStr
builtinExtSym SymStrCmp                  = MkExtSym "idris_rt_str_cmp" [br TStr, br TStr] ti32 pureEff MemRead False
builtinExtSym SymStrToInt                = MkExtSym "idris_rt_str_to_int" [br TStr] ti64 pureEff MemRead False
builtinExtSym SymStrToDouble             = MkExtSym "idris_rt_str_to_double" [br TStr] TF64 pureEff MemRead False
builtinExtSym SymIoGetLine               = ioWAlloc "idris_rt_io_get_line" [] TStr
builtinExtSym SymIoGetByte               = ioW "idris_rt_io_get_byte" [] ti32
builtinExtSym SymIoPutU                  = ioW "idris_rt_io_put_u" [br tu64] TUnit
builtinExtSym SymIoPutF64                = ioW "idris_rt_io_put_f64" [br TF64] TUnit
builtinExtSym SymIoPutBig                = ioW "idris_rt_io_put_big" [br TBig] TUnit
builtinExtSym SymBigFromIntS             = bgW "idris_rt_big_from_int_s" [br ti64] TBig
builtinExtSym SymBigFromIntU             = bgW "idris_rt_big_from_int_u" [br tu64] TBig
builtinExtSym SymBigToInt                = MkExtSym "idris_rt_big_to_int" [br TBig] ti64 pureEff MemRead False
builtinExtSym SymIoArgCount              = MkExtSym "idris_rt_io_arg_count" [] ti64 pureEff MemRead False
builtinExtSym SymIoArg                   = MkExtSym "idris_rt_io_arg" [br ti64] TStr pureEff MemWrite True
builtinExtSym SymBigPred                 = bgW "idris_rt_big_pred" [br TBig] TBig
builtinExtSym SymSmallWord               = MkExtSym "idris_rt_small_word" [br ti64] TBig pureEff MemNone False
builtinExtSym SymStrScalarAt             = stA "idris_rt_str_scalar_at" [br TStr, br ti64] TChar
builtinExtSym SymStrDropBytes            = bgW "idris_rt_str_drop_bytes" [br TStr, br ti64] TStr
builtinExtSym SymIoStrerror              = MkExtSym "idris_rt_io_strerror" [br ti64] TStr pureEff MemWrite True
builtinExtSym SymIoBufferCopy            = ioW "idris_rt_io_buffer_copy" [br TBuffer, br ti64, br ti64, br TBuffer, br ti64] TUnit
builtinExtSym SymIoBufferSetString       = ioW "idris_rt_io_buffer_set_string" [br TBuffer, br ti64, br TStr] TUnit
builtinExtSym SymIoBufferGetString       = ioWAlloc "idris_rt_io_buffer_get_string" [br TBuffer, br ti64, br ti64] TStr
builtinExtSym SymIoReadBytes             = ioW "idris_rt_io_read_bytes" [br ti64, br TBuffer, br ti64, br ti64] ti64
builtinExtSym SymIoWriteBytes            = ioW "idris_rt_io_write_bytes" [br ti64, br TBuffer, br ti64, br ti64] ti64
builtinExtSym SymIoEof                   = ioW "idris_rt_io_eof" [br ti64] ti64
builtinExtSym SymIoFileOpen              = ioW "idris_rt_io_file_open" [br TStr, br TStr] ti64
builtinExtSym SymIoFileClose             = closeIO "idris_rt_io_file_close" TUnit
builtinExtSym SymIoPipeOpen              = ioW "idris_rt_io_pipe_open" [br TStr, br TStr] ti64
builtinExtSym SymIoPipeClose             = closeIO "idris_rt_io_pipe_close" ti64
builtinExtSym SymIoGrant                 = ioW "idris_rt_io_grant" [] ti64
builtinExtSym SymIoJobs                  = MkExtSym "idris_rt_io_jobs" [br TStr] TStr (joinEff effIO effWait) MemWrite True
builtinExtSym SymIoFileError             = ioW "idris_rt_io_file_error" [br ti64] ti64
builtinExtSym SymIoFileErrno             = ioR "idris_rt_io_file_errno" [] ti64
builtinExtSym SymIoFileReadLine          = ioW "idris_rt_io_file_read_line" [br ti64] ti64
builtinExtSym SymIoFileReadChars         = ioW "idris_rt_io_file_read_chars" [br ti64, br ti64] ti64
builtinExtSym SymIoFileReadChar          = ioW "idris_rt_io_file_read_char" [br ti64] ti64
builtinExtSym SymIoFileWriteLine         = ioW "idris_rt_io_file_write_line" [br ti64, br TStr] ti64
builtinExtSym SymIoFileFlush             = ioW "idris_rt_io_file_flush" [br ti64] ti64
builtinExtSym SymIoFileSeekLine          = ioW "idris_rt_io_file_seek_line" [br ti64] ti64
builtinExtSym SymIoFileRemove            = ioW "idris_rt_io_file_remove" [br TStr] ti64
builtinExtSym SymIoFileSize              = ioW "idris_rt_io_file_size" [br ti64] ti64
builtinExtSym SymIoFilePoll              = ioW "idris_rt_io_file_poll" [br ti64] ti64
builtinExtSym SymIoFileIsTty             = ioW "idris_rt_io_file_is_tty" [br ti64] ti64
builtinExtSym SymIoFileTime              = ioW "idris_rt_io_file_time" [br ti64] ti64
builtinExtSym SymHandleFileTimeAtimeSec  = MkExtSym "idris_rt_handle_file_time_atime_sec" [br ti64] ti64 pureEff MemRead False
builtinExtSym SymHandleFileTimeAtimeNsec = MkExtSym "idris_rt_handle_file_time_atime_nsec" [br ti64] ti64 pureEff MemRead False
builtinExtSym SymHandleFileTimeMtimeSec  = MkExtSym "idris_rt_handle_file_time_mtime_sec" [br ti64] ti64 pureEff MemRead False
builtinExtSym SymHandleFileTimeMtimeNsec = MkExtSym "idris_rt_handle_file_time_mtime_nsec" [br ti64] ti64 pureEff MemRead False
builtinExtSym SymHandleFileTimeCtimeSec  = MkExtSym "idris_rt_handle_file_time_ctime_sec" [br ti64] ti64 pureEff MemRead False
builtinExtSym SymHandleFileTimeCtimeNsec = MkExtSym "idris_rt_handle_file_time_ctime_nsec" [br ti64] ti64 pureEff MemRead False
builtinExtSym SymIoFileChmod             = ioW "idris_rt_io_file_chmod" [br TStr, br ti64] ti64
builtinExtSym SymIoDirCurrent            = ioW "idris_rt_io_dir_current" [] ti64
builtinExtSym SymIoDirChange             = ioW "idris_rt_io_dir_change" [br TStr] ti64
builtinExtSym SymIoDirCreate             = ioW "idris_rt_io_dir_create" [br TStr] ti64
builtinExtSym SymIoDirRemove             = ioW "idris_rt_io_dir_remove" [br TStr] TUnit
builtinExtSym SymIoDirOpen               = ioW "idris_rt_io_dir_open" [br TStr] ti64
builtinExtSym SymIoDirClose              = ioW "idris_rt_io_dir_close" [br ti64] TUnit
builtinExtSym SymIoDirEntry              = ioW "idris_rt_io_dir_entry" [br ti64] ti64
builtinExtSym SymIoEnvGet                = ioW "idris_rt_io_env_get" [br TStr] ti64
builtinExtSym SymIoEnvPair               = ioW "idris_rt_io_env_pair" [br ti64] ti64
builtinExtSym SymIoEnvSet                = ioW "idris_rt_io_env_set" [br TStr, br TStr, br ti64] ti64
builtinExtSym SymIoEnvUnset              = ioW "idris_rt_io_env_unset" [br TStr] ti64
builtinExtSym SymIoSleep                 = ioW "idris_rt_io_sleep" [br ti64] TUnit
builtinExtSym SymIoUsleep                = ioW "idris_rt_io_usleep" [br ti64] TUnit
builtinExtSym SymIoTime                  = ioW "idris_rt_io_time" [] ti64
builtinExtSym SymIoPid                   = ioR "idris_rt_io_pid" [] ti64
builtinExtSym SymIoTermRaw               = ioW "idris_rt_io_term_raw" [] ti64
builtinExtSym SymIoTermReset             = ioW "idris_rt_io_term_reset" [] TUnit
builtinExtSym SymIoTermCols              = ioW "idris_rt_io_term_cols" [] ti64
builtinExtSym SymIoTermLines             = ioW "idris_rt_io_term_lines" [] ti64
builtinExtSym SymIoErrno                 = ioR "idris_rt_io_errno" [] ti64
builtinExtSym SymIoClockMonotonic        = ioW "idris_rt_io_clock_monotonic" [] ti64
builtinExtSym SymIoClockUtc              = ioW "idris_rt_io_clock_utc" [] ti64
builtinExtSym SymIoClockProcess          = ioW "idris_rt_io_clock_process" [] ti64
builtinExtSym SymIoClockThread           = ioW "idris_rt_io_clock_thread" [] ti64
builtinExtSym SymHandleString            = MkExtSym "idris_rt_handle_string" [br ti64] TStr effIO MemWrite False
builtinExtSym SymIoHandleFree            = ioW "idris_rt_io_handle_free" [br ti64] TUnit
builtinExtSym SymHandleHoldsString       = MkExtSym "idris_rt_handle_holds_string" [br ti64] TBool pureEff MemRead False
builtinExtSym SymIoNProcessors           = ioR "idris_rt_io_n_processors" [] ti64
builtinExtSym SymStrConcat               = MkExtSym "idris_rt_str_concat" [] TStr pureEff MemNone True
builtinExtSym SymStrPutS                 = MkExtSym "idris_rt_str_put_s_bld" [ow TBuilder, br TStr] TBuilder pureEff MemWrite True
builtinExtSym SymStrPutC                 = MkExtSym "idris_rt_str_put_c_bld" [ow TBuilder, br TChar] TBuilder pureEff MemWrite True
builtinExtSym SymStrPutI                 = MkExtSym "idris_rt_str_put_i_bld" [ow TBuilder, br ti64] TBuilder pureEff MemWrite True
builtinExtSym SymStrPutU                 = MkExtSym "idris_rt_str_put_u_bld" [ow TBuilder, br tu64] TBuilder pureEff MemWrite True
builtinExtSym SymStrPutD                 = MkExtSym "idris_rt_str_put_d_bld" [ow TBuilder, br TF64] TBuilder pureEff MemWrite True
builtinExtSym SymStrPutB                 = MkExtSym "idris_rt_str_put_b_bld" [ow TBuilder, br TBig] TBuilder pureEff MemWrite True

public export
symName : BuiltinSym -> String
symName s = (builtinExtSym s).name

public export
Show BuiltinSym where
  show = symName

-- A builtin carries exactly its closed opcode. Imported calls carry
-- only a digest-qualified symbol, checked in this module's registry.
public export
data External = BuiltinCall BuiltinSym | RustCall String

public export
Eq External where
  BuiltinCall x == BuiltinCall y = x == y
  RustCall x == RustCall y = x == y
  _ == _ = False

public export
externalName : External -> String
externalName (BuiltinCall s) = symName s
externalName (RustCall name) = name

||| Single-source parameter (type, ownership) list for any builtin call of arity `arity`.
||| Handles variadic `SymStrConcat` (all `TStr`, `Borrow`) uniformly across verification,
||| borrow inference, Perceus liveness, and reuse analysis.
public export
extCallParamSpecs : BuiltinSym -> (arity : Nat) -> List (Ty, OwnershipMode)
extCallParamSpecs SymStrConcat arity = replicate arity (TStr, Borrow)
extCallParamSpecs s            _     = (builtinExtSym s).params

-- Match the logical argument types, including each buffer and its extent.
-- ABI widths alone do not establish the domain of a character or an index.
export
checkExternal : RustRegistry -> External -> List Ty -> Ty -> Either String ()
checkExternal imports (RustCall name) args result = do
  Just leaf <- pure (resolveImport imports name)
    | Nothing => Left ("missing Rust descriptor for " ++ name)
  unless (args == leaf.operands && result == leaf.result) $
    Left ("Rust signature mismatch for " ++ leaf.primitive)
checkExternal _ (BuiltinCall s) args result =
  unless (result == (builtinExtSym s).ret && matches args (extCallParamSpecs s (length args))) $
    Left ("ext_call @" ++ symName s ++ " signature mismatch")
  where
    matches : List Ty -> List (Ty, OwnershipMode) -> Bool
    matches [] [] = True
    matches (x :: xs) ((y, _) :: ys) = x == y && matches xs ys
    matches _ _ = False
