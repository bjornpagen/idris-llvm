-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Closed runtime symbols with a checked wire-ID bijection and ABI metadata.
module UOp.ExtSym

import Data.List
import Data.SortedMap as SM
import Data.SortedSet as SS
import UOp.Bits
import UOp.Effects
import UOp.Types

%default total

-- Rust imports borrow every managed argument until the call returns.
-- The descriptor digest and leaf symbol travel together in the name.
public export
rustImportId : Nat
rustImportId = 65536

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
  primitive : String
  symbol : String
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
(.callKey) : RustLeaf -> String
(.callKey) leaf = leaf.symbol ++ "/" ++ leaf.contractDigest

-- Both names select the same descriptor. Even two different digests
-- cannot share one native symbol in the final link.
export
data RustRegistry = Registry (SM.SortedMap String RustLeaf) (SM.SortedMap String RustLeaf)

export
noImports : RustRegistry
noImports = Registry SM.empty SM.empty

export
indexImports : List RustLeaf -> Either String RustRegistry
indexImports leaves = map snd (foldlM register (SS.empty, noImports) leaves)
  where
    register : (SS.SortedSet String, RustRegistry) -> RustLeaf ->
               Either String (SS.SortedSet String, RustRegistry)
    register (symbols, Registry names keys) leaf = do
      Nothing <- pure (SM.lookup leaf.primitive names)
        | Just _ => Left ("ambiguous Rust primitive " ++ leaf.primitive)
      when (SS.contains leaf.symbol symbols) $ Left ("ambiguous Rust symbol " ++ leaf.symbol)
      Right (SS.insert leaf.symbol symbols,
             Registry (SM.insert leaf.primitive leaf names) (SM.insert leaf.callKey leaf keys))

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

||| A dispatcher owns a mixed Borrow/Owned argument and drops it on the
||| borrowing arm. Only unanimous alternatives can require exclusivity.
public export
mergeArgMode : OwnershipMode -> OwnershipMode -> Either String OwnershipMode
mergeArgMode Borrow Borrow = Right Borrow
mergeArgMode Owned  Owned  = Right Owned
mergeArgMode Unique Unique = Right Unique
mergeArgMode Owned  Borrow = Right Owned
mergeArgMode Borrow Owned  = Right Owned
mergeArgMode Unique other  = Left ("conflicting explicit parameter ownership mode: Unique vs " ++ show other)
mergeArgMode other  Unique = Left ("conflicting explicit parameter ownership mode: " ++ show other ++ " vs Unique")

public export
0 mergeArgModeNeverFabricatesUnique :
    (m1, m2 : OwnershipMode) -> mergeArgMode m1 m2 = Right Unique -> (m1 = Unique, m2 = Unique)
mergeArgModeNeverFabricatesUnique Unique Unique Refl = (Refl, Refl)
mergeArgModeNeverFabricatesUnique Borrow Borrow Refl impossible
mergeArgModeNeverFabricatesUnique Owned  Owned  Refl impossible
mergeArgModeNeverFabricatesUnique Owned  Borrow Refl impossible
mergeArgModeNeverFabricatesUnique Borrow Owned  Refl impossible
mergeArgModeNeverFabricatesUnique Unique Borrow Refl impossible
mergeArgModeNeverFabricatesUnique Unique Owned  Refl impossible
mergeArgModeNeverFabricatesUnique Borrow Unique Refl impossible
mergeArgModeNeverFabricatesUnique Owned  Unique Refl impossible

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
record ExtFlags where
  constructor MkExtFlags
  isFork            : Bool
  isAllocatorHelper : Bool
  foldable          : Bool
  writesRc          : Bool
  noReturn          : Bool
  cold              : Bool
  alwaysInline      : Bool

public export
defaultExtFlags : ExtFlags
defaultExtFlags = MkExtFlags False False False False False False False

public export
record ExtSym where
  constructor MkExtSym
  symId     : Nat
  name      : String
  params    : List (Ty, OwnershipMode)
  ret       : Ty
  effects   : Effects
  mem       : MemEffect
  allocates : Bool
  flags     : ExtFlags

||| An ordered builtin can be redundant after its operands are evaluated.
||| This never licenses a floating recipe at construction.
public export
extCanHashCons : ExtSym -> Bool
extCanHashCons s =
     canEliminate s.effects
  && s.mem == MemNone
  && not s.allocates
  && not s.flags.writesRc
  && not s.flags.isFork

||| Single-source heap-read invalidation predicate for external calls:
||| true iff calling `s` may write heap memory or mutate reference counts,
||| requiring cached heap-read hash-consing (`FIELD`/`TAG`/`ARRAY_INDEX`)
||| to be evicted. Distinct from observable `s.effects` (DCE/motion) and
||| `extCanHashCons s` (pure value numbering).
public export
extSymInvalidatesHeapReads : ExtSym -> Bool
extSymInvalidatesHeapReads s = s.mem == MemWrite || s.flags.writesRc

||| Closed runtime ABI. New symbols are appended to preserve existing IDs.
||| Compiler passes pattern-match `BuiltinSym` directly with zero string comparisons.
public export
data BuiltinSym
  -- 0..15: Core IO, String, BigInt, Arena & Shard-Fork
  = SymIoPutStr | SymIoPutChar | SymIoPutS | SymExit
  | SymStrLength | SymStrBytesLength | SymStrScalarBytes | SymStrFreeze
  | SymBigAdd | SymBigCmp | SymNatFromBig | SymToInt
  | SymArenaOpen | SymArenaClose | SymMemrefCopy | SymShardFork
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
  -- 91..108: Time, process, terminal, clocks, handles & IOArray
  | SymIoSleep | SymIoUsleep | SymIoTime | SymIoPid
  | SymIoTermRaw | SymIoTermReset | SymIoTermCols | SymIoTermLines | SymIoErrno
  | SymIoClockMonotonic | SymIoClockUtc | SymIoClockProcess | SymIoClockThread
  | SymHandleString | SymIoHandleFree | SymHandleHoldsString | SymIoNProcessors
  | SymIoArrayLen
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
symId SymArenaOpen               = 12
symId SymArenaClose              = 13
symId SymMemrefCopy              = 14
symId SymShardFork               = 15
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
symId SymIoArrayLen              = 108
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
symFromId 12  = Just SymArenaOpen
symFromId 13  = Just SymArenaClose
symFromId 14  = Just SymMemrefCopy
symFromId 15  = Just SymShardFork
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
symFromId 108 = Just SymIoArrayLen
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
symIdRoundtrip SymArenaOpen               = Refl
symIdRoundtrip SymArenaClose              = Refl
symIdRoundtrip SymMemrefCopy              = Refl
symIdRoundtrip SymShardFork               = Refl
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
symIdRoundtrip SymIoArrayLen              = Refl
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

public export
flFold : ExtFlags
flFold = { foldable := True } defaultExtFlags

public export
flFoldIn : ExtFlags
flFoldIn = { foldable := True, alwaysInline := True } defaultExtFlags

public export
flFoldRcIn : ExtFlags
flFoldRcIn = { foldable := True, writesRc := True, alwaysInline := True } defaultExtFlags

public export
mkSym : BuiltinSym -> String -> List (Ty, OwnershipMode) -> Ty ->
        Effects -> MemEffect -> Bool -> ExtFlags -> ExtSym
mkSym s nm ps r eff mem alloc fl = MkExtSym (symId s) nm ps r eff mem alloc fl

public export
ioW : BuiltinSym -> String -> List (Ty, OwnershipMode) -> Ty -> ExtSym
ioW s nm ps r = mkSym s nm ps r effIO MemWrite False defaultExtFlags

-- A File can hold a child process. Both ways of closing it can wait.
closeIO : BuiltinSym -> String -> Ty -> ExtSym
closeIO s nm r = mkSym s nm [br THandle] r (joinEff effIO effWait) MemWrite False defaultExtFlags

public export
ioWAlloc : BuiltinSym -> String -> List (Ty, OwnershipMode) -> Ty -> ExtSym
ioWAlloc s nm ps r = mkSym s nm ps r effIO MemWrite True defaultExtFlags

public export
ioR : BuiltinSym -> String -> List (Ty, OwnershipMode) -> Ty -> ExtSym
ioR s nm ps r = mkSym s nm ps r effIO MemRead False defaultExtFlags

public export
bgW : BuiltinSym -> String -> List (Ty, OwnershipMode) -> Ty -> ExtSym
bgW s nm ps r = mkSym s nm ps r pureEff MemWrite True flFold

public export
bgIn : BuiltinSym -> String -> List (Ty, OwnershipMode) -> Ty -> ExtSym
bgIn s nm ps r = mkSym s nm ps r pureEff MemWrite True flFoldIn

public export
stA : BuiltinSym -> String -> List (Ty, OwnershipMode) -> Ty -> ExtSym
stA s nm ps r = mkSym s nm ps r pureEff MemArgMemRead False flFold

||| ABI, effect and memory metadata for every builtin.
public export
builtinExtSym : BuiltinSym -> ExtSym
builtinExtSym s@SymIoPutStr                = ioW s "idris_rt_io_put_str" [br TStr] TUnit
builtinExtSym s@SymIoPutChar               = ioW s "idris_rt_io_put_char" [br TChar] TUnit
builtinExtSym s@SymIoPutS                  = ioW s "idris_rt_io_put_s" [br ti64] TUnit
builtinExtSym s@SymExit                    = mkSym s "idris_rt_exit" [br tu8] TUnit effExit MemWrite False ({ noReturn := True } defaultExtFlags)
builtinExtSym s@SymStrLength               = stA s "idris_rt_str_length" [br TStr] ti64
builtinExtSym s@SymStrBytesLength          = stA s "idris_rt_str_bytes_length" [br TStr] ti64
builtinExtSym s@SymStrScalarBytes          = mkSym s "idris_rt_str_scalar_bytes" [br TChar] ti64 pureEff MemNone False flFold
builtinExtSym s@SymStrFreeze               = mkSym s "idris_rt_str_freeze" [ow TBuilder] TStr pureEff MemWrite False defaultExtFlags
builtinExtSym s@SymBigAdd                  = bgIn s "idris_rt_big_add" [br TBig, br TBig] TBig
builtinExtSym s@SymBigCmp                  = mkSym s "idris_rt_big_cmp" [br TBig, br TBig] ti32 pureEff MemRead False flFoldIn
builtinExtSym s@SymNatFromBig              = mkSym s "idris_rt_nat_from_big" [br TBig] TBig pureEff MemWrite False flFoldRcIn
builtinExtSym s@SymToInt                   = mkSym s "idris_rt_to_int" [br TF64] ti64 pureEff MemNone False flFold
builtinExtSym s@SymArenaOpen               = mkSym s "idris_rt_arena_open" [br ti64] THandle pureEff MemWrite True defaultExtFlags
builtinExtSym s@SymArenaClose              = mkSym s "idris_rt_arena_close" [ow THandle] TUnit pureEff MemWrite False defaultExtFlags
builtinExtSym s@SymMemrefCopy              = mkSym s "idris_rt_memref_copy" [br ti64, br ti32, br THandle, br THandle] TUnit pureEff MemWrite False defaultExtFlags
builtinExtSym s@SymShardFork               = mkSym s "idris_rt_shard_fork" [ow (TClosure 0)] THandle effIO MemWrite True ({ isFork := True } defaultExtFlags)
builtinExtSym s@SymBigSub                  = bgIn s "idris_rt_big_sub" [br TBig, br TBig] TBig
builtinExtSym s@SymBigMul                  = bgIn s "idris_rt_big_mul" [br TBig, br TBig] TBig
builtinExtSym s@SymBigDiv                  = bgW  s "idris_rt_big_div" [br TBig, br TBig] TBig
builtinExtSym s@SymBigMod                  = bgW  s "idris_rt_big_mod" [br TBig, br TBig] TBig
builtinExtSym s@SymBigNeg                  = bgIn s "idris_rt_big_neg" [br TBig] TBig
builtinExtSym s@SymBigAnd                  = bgW  s "idris_rt_big_and" [br TBig, br TBig] TBig
builtinExtSym s@SymBigOr                   = bgW  s "idris_rt_big_or" [br TBig, br TBig] TBig
builtinExtSym s@SymBigXor                  = bgW  s "idris_rt_big_xor" [br TBig, br TBig] TBig
builtinExtSym s@SymBigShl                  = bgW  s "idris_rt_big_shl" [br TBig, br TBig] TBig
builtinExtSym s@SymBigShr                  = bgW  s "idris_rt_big_shr" [br TBig, br TBig] TBig
builtinExtSym s@SymBigFromDouble           = bgW  s "idris_rt_big_from_double" [br TF64] TBig
builtinExtSym s@SymBigToDouble             = mkSym s "idris_rt_big_to_double" [br TBig] TF64 pureEff MemRead False flFold
builtinExtSym s@SymBigFromStr              = bgW  s "idris_rt_big_from_str" [br TStr] TBig
builtinExtSym s@SymStrHead                 = stA  s "idris_rt_str_head" [br TStr] TChar
builtinExtSym s@SymStrTail                 = bgW  s "idris_rt_str_tail" [br TStr] TStr
builtinExtSym s@SymStrIndex                = stA  s "idris_rt_str_index" [br TStr, br ti64] TChar
builtinExtSym s@SymStrReverse              = bgW  s "idris_rt_str_reverse" [br TStr] TStr
builtinExtSym s@SymStrSubstr               = bgW  s "idris_rt_str_substr" [br TStr, br ti64, br ti64] TStr
builtinExtSym s@SymStrCmp                  = mkSym s "idris_rt_str_cmp" [br TStr, br TStr] ti32 pureEff MemRead False flFold
builtinExtSym s@SymStrToInt                = mkSym s "idris_rt_str_to_int" [br TStr] ti64 pureEff MemRead False flFold
builtinExtSym s@SymStrToDouble             = mkSym s "idris_rt_str_to_double" [br TStr] TF64 pureEff MemRead False flFold
builtinExtSym s@SymIoGetLine               = ioWAlloc s "idris_rt_io_get_line" [] TStr
builtinExtSym s@SymIoGetByte               = ioW s "idris_rt_io_get_byte" [] ti32
builtinExtSym s@SymIoPutU                  = ioW s "idris_rt_io_put_u" [br tu64] TUnit
builtinExtSym s@SymIoPutF64                = ioW s "idris_rt_io_put_f64" [br TF64] TUnit
builtinExtSym s@SymIoPutBig                = ioW s "idris_rt_io_put_big" [br TBig] TUnit
builtinExtSym s@SymBigFromIntS             = bgIn s "idris_rt_big_from_int_s" [br ti64] TBig
builtinExtSym s@SymBigFromIntU             = bgIn s "idris_rt_big_from_int_u" [br tu64] TBig
builtinExtSym s@SymBigToInt                = mkSym s "idris_rt_big_to_int" [br TBig] ti64 pureEff MemRead False flFoldIn
builtinExtSym s@SymIoArgCount              = mkSym s "idris_rt_io_arg_count" [] ti64 pureEff MemRead False defaultExtFlags
builtinExtSym s@SymIoArg                   = mkSym s "idris_rt_io_arg" [br ti64] TStr pureEff MemWrite True defaultExtFlags
builtinExtSym s@SymBigPred                 = bgIn s "idris_rt_big_pred" [br TBig] TBig
builtinExtSym s@SymSmallWord               = mkSym s "idris_rt_small_word" [br ti64] TBig pureEff MemNone False flFoldIn
builtinExtSym s@SymStrScalarAt             = stA s "idris_rt_str_scalar_at" [br TStr, br ti64] TChar
builtinExtSym s@SymStrDropBytes            = bgW s "idris_rt_str_drop_bytes" [br TStr, br ti64] TStr
builtinExtSym s@SymIoStrerror              = mkSym s "idris_rt_io_strerror" [br ti64] TStr pureEff MemWrite True defaultExtFlags
builtinExtSym s@SymIoBufferCopy            = ioW s "idris_rt_io_buffer_copy" [br TBuffer, br ti64, br ti64, br TBuffer, br ti64] TUnit
builtinExtSym s@SymIoBufferSetString       = ioW s "idris_rt_io_buffer_set_string" [br TBuffer, br ti64, br TStr] TUnit
builtinExtSym s@SymIoBufferGetString       = ioWAlloc s "idris_rt_io_buffer_get_string" [br TBuffer, br ti64, br ti64] TStr
builtinExtSym s@SymIoReadBytes             = ioW s "idris_rt_io_read_bytes" [br THandle, br TBuffer, br ti64, br ti64] ti64
builtinExtSym s@SymIoWriteBytes            = ioW s "idris_rt_io_write_bytes" [br THandle, br TBuffer, br ti64, br ti64] ti64
builtinExtSym s@SymIoEof                   = ioW s "idris_rt_io_eof" [br THandle] ti64
builtinExtSym s@SymIoFileOpen              = ioW s "idris_rt_io_file_open" [br TStr, br TStr] THandle
builtinExtSym s@SymIoFileClose             = closeIO s "idris_rt_io_file_close" TUnit
builtinExtSym s@SymIoPipeOpen              = ioW s "idris_rt_io_pipe_open" [br TStr, br TStr] THandle
builtinExtSym s@SymIoPipeClose             = closeIO s "idris_rt_io_pipe_close" ti64
builtinExtSym s@SymIoGrant                 = ioW s "idris_rt_io_grant" [] ti64
builtinExtSym s@SymIoJobs                  = mkSym s "idris_rt_io_jobs" [br TStr] TStr (joinEff effIO effWait) MemWrite True defaultExtFlags
builtinExtSym s@SymIoFileError             = ioW s "idris_rt_io_file_error" [br THandle] ti64
builtinExtSym s@SymIoFileErrno             = ioR s "idris_rt_io_file_errno" [] ti64
builtinExtSym s@SymIoFileReadLine          = ioW s "idris_rt_io_file_read_line" [br THandle] THandle
builtinExtSym s@SymIoFileReadChars         = ioW s "idris_rt_io_file_read_chars" [br ti64, br THandle] THandle
builtinExtSym s@SymIoFileReadChar          = ioW s "idris_rt_io_file_read_char" [br THandle] ti64
builtinExtSym s@SymIoFileWriteLine         = ioW s "idris_rt_io_file_write_line" [br THandle, br TStr] ti64
builtinExtSym s@SymIoFileFlush             = ioW s "idris_rt_io_file_flush" [br THandle] ti64
builtinExtSym s@SymIoFileSeekLine          = ioW s "idris_rt_io_file_seek_line" [br THandle] ti64
builtinExtSym s@SymIoFileRemove            = ioW s "idris_rt_io_file_remove" [br TStr] ti64
builtinExtSym s@SymIoFileSize              = ioW s "idris_rt_io_file_size" [br THandle] ti64
builtinExtSym s@SymIoFilePoll              = ioW s "idris_rt_io_file_poll" [br THandle] ti64
builtinExtSym s@SymIoFileIsTty             = ioW s "idris_rt_io_file_is_tty" [br THandle] ti64
builtinExtSym s@SymIoFileTime              = ioW s "idris_rt_io_file_time" [br THandle] THandle
builtinExtSym s@SymHandleFileTimeAtimeSec  = mkSym s "idris_rt_handle_file_time_atime_sec" [br THandle] ti64 pureEff MemRead False defaultExtFlags
builtinExtSym s@SymHandleFileTimeAtimeNsec = mkSym s "idris_rt_handle_file_time_atime_nsec" [br THandle] ti64 pureEff MemRead False defaultExtFlags
builtinExtSym s@SymHandleFileTimeMtimeSec  = mkSym s "idris_rt_handle_file_time_mtime_sec" [br THandle] ti64 pureEff MemRead False defaultExtFlags
builtinExtSym s@SymHandleFileTimeMtimeNsec = mkSym s "idris_rt_handle_file_time_mtime_nsec" [br THandle] ti64 pureEff MemRead False defaultExtFlags
builtinExtSym s@SymHandleFileTimeCtimeSec  = mkSym s "idris_rt_handle_file_time_ctime_sec" [br THandle] ti64 pureEff MemRead False defaultExtFlags
builtinExtSym s@SymHandleFileTimeCtimeNsec = mkSym s "idris_rt_handle_file_time_ctime_nsec" [br THandle] ti64 pureEff MemRead False defaultExtFlags
builtinExtSym s@SymIoFileChmod             = ioW s "idris_rt_io_file_chmod" [br TStr, br ti64] ti64
builtinExtSym s@SymIoDirCurrent            = ioW s "idris_rt_io_dir_current" [] THandle
builtinExtSym s@SymIoDirChange             = ioW s "idris_rt_io_dir_change" [br TStr] ti64
builtinExtSym s@SymIoDirCreate             = ioW s "idris_rt_io_dir_create" [br TStr] ti64
builtinExtSym s@SymIoDirRemove             = ioW s "idris_rt_io_dir_remove" [br TStr] TUnit
builtinExtSym s@SymIoDirOpen               = ioW s "idris_rt_io_dir_open" [br TStr] THandle
builtinExtSym s@SymIoDirClose              = ioW s "idris_rt_io_dir_close" [br THandle] TUnit
builtinExtSym s@SymIoDirEntry              = ioW s "idris_rt_io_dir_entry" [br THandle] THandle
builtinExtSym s@SymIoEnvGet                = ioW s "idris_rt_io_env_get" [br TStr] THandle
builtinExtSym s@SymIoEnvPair               = ioW s "idris_rt_io_env_pair" [br ti64] THandle
builtinExtSym s@SymIoEnvSet                = ioW s "idris_rt_io_env_set" [br TStr, br TStr, br ti64] ti64
builtinExtSym s@SymIoEnvUnset              = ioW s "idris_rt_io_env_unset" [br TStr] ti64
builtinExtSym s@SymIoSleep                 = ioW s "idris_rt_io_sleep" [br ti64] TUnit
builtinExtSym s@SymIoUsleep                = ioW s "idris_rt_io_usleep" [br ti64] TUnit
builtinExtSym s@SymIoTime                  = ioW s "idris_rt_io_time" [] ti64
builtinExtSym s@SymIoPid                   = ioR s "idris_rt_io_pid" [] ti64
builtinExtSym s@SymIoTermRaw               = ioW s "idris_rt_io_term_raw" [] ti64
builtinExtSym s@SymIoTermReset             = ioW s "idris_rt_io_term_reset" [] TUnit
builtinExtSym s@SymIoTermCols              = ioW s "idris_rt_io_term_cols" [] ti64
builtinExtSym s@SymIoTermLines             = ioW s "idris_rt_io_term_lines" [] ti64
builtinExtSym s@SymIoErrno                 = ioR s "idris_rt_io_errno" [] ti64
builtinExtSym s@SymIoClockMonotonic        = ioW s "idris_rt_io_clock_monotonic" [] ti64
builtinExtSym s@SymIoClockUtc              = ioW s "idris_rt_io_clock_utc" [] ti64
builtinExtSym s@SymIoClockProcess          = ioW s "idris_rt_io_clock_process" [] ti64
builtinExtSym s@SymIoClockThread           = ioW s "idris_rt_io_clock_thread" [] ti64
builtinExtSym s@SymHandleString            = mkSym s "idris_rt_handle_string" [br THandle] TStr effIO MemWrite False ({ writesRc := True } defaultExtFlags)
builtinExtSym s@SymIoHandleFree            = ioW s "idris_rt_io_handle_free" [br THandle] TUnit
builtinExtSym s@SymHandleHoldsString       = mkSym s "idris_rt_handle_holds_string" [br THandle] TBool pureEff MemRead False defaultExtFlags
builtinExtSym s@SymIoNProcessors           = ioR s "idris_rt_io_n_processors" [] ti64
builtinExtSym s@SymIoArrayLen              = stA s "idris_rt_ioarray_len" [br (TIOArray TUnit)] ti64
builtinExtSym s@SymStrConcat               = mkSym s "idris_rt_str_concat" [] TStr pureEff MemNone True flFold
builtinExtSym s@SymStrPutS                 = mkSym s "idris_rt_str_put_s_bld" [ow TBuilder, br TStr] TBuilder pureEff MemWrite True defaultExtFlags
builtinExtSym s@SymStrPutC                 = mkSym s "idris_rt_str_put_c_bld" [ow TBuilder, br TChar] TBuilder pureEff MemWrite True defaultExtFlags
builtinExtSym s@SymStrPutI                 = mkSym s "idris_rt_str_put_i_bld" [ow TBuilder, br ti64] TBuilder pureEff MemWrite True defaultExtFlags
builtinExtSym s@SymStrPutU                 = mkSym s "idris_rt_str_put_u_bld" [ow TBuilder, br tu64] TBuilder pureEff MemWrite True defaultExtFlags
builtinExtSym s@SymStrPutD                 = mkSym s "idris_rt_str_put_d_bld" [ow TBuilder, br TF64] TBuilder pureEff MemWrite True defaultExtFlags
builtinExtSym s@SymStrPutB                 = mkSym s "idris_rt_str_put_b_bld" [ow TBuilder, br TBig] TBuilder pureEff MemWrite True defaultExtFlags

public export
symName : BuiltinSym -> String
symName s = (builtinExtSym s).name

public export
Show BuiltinSym where
  show = symName

public export
allBuiltinSyms : List BuiltinSym
allBuiltinSyms =
  [ SymIoPutStr, SymIoPutChar, SymIoPutS, SymExit
  , SymStrLength, SymStrBytesLength, SymStrScalarBytes, SymStrFreeze
  , SymBigAdd, SymBigCmp, SymNatFromBig, SymToInt
  , SymArenaOpen, SymArenaClose, SymMemrefCopy, SymShardFork
  , SymBigSub, SymBigMul, SymBigDiv, SymBigMod
  , SymBigNeg, SymBigAnd, SymBigOr, SymBigXor
  , SymBigShl, SymBigShr, SymBigFromDouble, SymBigToDouble, SymBigFromStr
  , SymStrHead, SymStrTail, SymStrIndex, SymStrReverse
  , SymStrSubstr, SymStrCmp, SymStrToInt, SymStrToDouble
  , SymIoGetLine, SymIoGetByte, SymIoPutU, SymIoPutF64, SymIoPutBig
  , SymBigFromIntS, SymBigFromIntU, SymBigToInt, SymIoArgCount
  , SymIoArg, SymBigPred, SymSmallWord, SymStrScalarAt
  , SymStrDropBytes, SymIoStrerror
  , SymIoBufferCopy, SymIoBufferSetString, SymIoBufferGetString
  , SymIoReadBytes, SymIoWriteBytes, SymIoEof
  , SymIoFileOpen, SymIoFileClose, SymIoFileError, SymIoFileErrno
  , SymIoFileReadLine, SymIoFileReadChars, SymIoFileReadChar, SymIoFileWriteLine
  , SymIoFileFlush, SymIoFileSeekLine, SymIoFileRemove, SymIoFileSize
  , SymIoFilePoll, SymIoFileIsTty, SymIoFileTime
  , SymHandleFileTimeAtimeSec, SymHandleFileTimeAtimeNsec
  , SymHandleFileTimeMtimeSec, SymHandleFileTimeMtimeNsec
  , SymHandleFileTimeCtimeSec, SymHandleFileTimeCtimeNsec
  , SymIoFileChmod
  , SymIoDirCurrent, SymIoDirChange, SymIoDirCreate, SymIoDirRemove
  , SymIoDirOpen, SymIoDirClose, SymIoDirEntry
  , SymIoEnvGet, SymIoEnvPair, SymIoEnvSet, SymIoEnvUnset
  , SymIoSleep, SymIoUsleep, SymIoTime, SymIoPid
  , SymIoTermRaw, SymIoTermReset, SymIoTermCols, SymIoTermLines, SymIoErrno
  , SymIoClockMonotonic, SymIoClockUtc, SymIoClockProcess, SymIoClockThread
  , SymHandleString, SymIoHandleFree, SymHandleHoldsString, SymIoNProcessors
  , SymIoArrayLen
  , SymStrConcat
  , SymStrPutS, SymStrPutC, SymStrPutI, SymStrPutU, SymStrPutD, SymStrPutB
  , SymIoPipeOpen, SymIoPipeClose
  , SymIoGrant, SymIoJobs
  ]

||| Identity includes both parts of the emitted call. A matching spelling
||| cannot transfer a builtin's effects to a different symbol ID.
public export
resolveBuiltinSym : Nat -> String -> Maybe BuiltinSym
resolveBuiltinSym sid nm = do
  s <- symFromId sid
  guard (symName s == nm)
  pure s

-- Named Core ABI constants (derived from the single-source `builtinExtSym` table)

public export
symIoPutStr : ExtSym
symIoPutStr = builtinExtSym SymIoPutStr

public export
symIoPutChar : ExtSym
symIoPutChar = builtinExtSym SymIoPutChar

public export
symExit : ExtSym
symExit = builtinExtSym SymExit

public export
symStrLength : ExtSym
symStrLength = builtinExtSym SymStrLength

public export
symStrBytesLength : ExtSym
symStrBytesLength = builtinExtSym SymStrBytesLength

public export
symStrScalarBytes : ExtSym
symStrScalarBytes = builtinExtSym SymStrScalarBytes

public export
symStrFreeze : ExtSym
symStrFreeze = builtinExtSym SymStrFreeze

public export
symStrConcat : ExtSym
symStrConcat = builtinExtSym SymStrConcat

public export
symStrPutS : ExtSym
symStrPutS = builtinExtSym SymStrPutS

public export
symStrPutC : ExtSym
symStrPutC = builtinExtSym SymStrPutC

public export
symStrPutI : ExtSym
symStrPutI = builtinExtSym SymStrPutI

public export
symStrPutU : ExtSym
symStrPutU = builtinExtSym SymStrPutU

public export
symStrPutD : ExtSym
symStrPutD = builtinExtSym SymStrPutD

public export
symStrPutB : ExtSym
symStrPutB = builtinExtSym SymStrPutB

||| Single-source parameter (type, ownership) list for any builtin call of arity `arity`.
||| Handles variadic `SymStrConcat` (all `TStr`, `Borrow`) uniformly across verification,
||| borrow inference, Perceus liveness, and reuse analysis.
public export
extCallParamSpecs : BuiltinSym -> (arity : Nat) -> List (Ty, OwnershipMode)
extCallParamSpecs SymStrConcat arity = replicate arity (TStr, Borrow)
extCallParamSpecs s            _     = (builtinExtSym s).params

-- Only runtime builtins use representation aliases. A Rust leaf must
-- match its descriptor exactly, including a buffer's adjacent extent.
export
checkExternal : RustRegistry -> Nat -> String -> List Ty -> Ty -> Either String ()
checkExternal imports sid name args result =
  if sid == rustImportId then do
    Just leaf <- pure (resolveImport imports name)
      | Nothing => Left ("missing Rust descriptor for " ++ name)
    unless (args == leaf.operands && result == leaf.result) $
      Left ("Rust signature mismatch for " ++ leaf.primitive)
  else do
    Just s <- pure (resolveBuiltinSym sid name)
      | Nothing => Left ("invalid external symbol #" ++ show sid ++ " @" ++ name)
    unless (matches args (extCallParamSpecs s (length args)) && sameABI result (builtinExtSym s).ret) $
      Left ("ext_call @" ++ name ++ " signature mismatch")
  where
    sameABI : Ty -> Ty -> Bool
    sameABI (TIOArray _) (TIOArray TUnit) = True
    sameABI (TInt W64 Signed) THandle = True
    sameABI THandle (TInt W64 Signed) = True
    sameABI (TInt W32 Signed) TChar = True
    sameABI TChar (TInt W32 Signed) = True
    sameABI actual expected = actual == expected

    matches : List Ty -> List (Ty, OwnershipMode) -> Bool
    matches [] [] = True
    matches (x :: xs) ((y, _) :: ys) = sameABI x y && matches xs ys
    matches _ _ = False

||| Select the typed builder-append `BuiltinSym` for a piece type.
public export
strPutSymForTy : Ty -> Maybe BuiltinSym
strPutSymForTy TStr               = Just SymStrPutS
strPutSymForTy TChar              = Just SymStrPutC
strPutSymForTy (TInt W64 Signed)  = Just SymStrPutI
strPutSymForTy (TInt W64 Unsigned) = Just SymStrPutU
strPutSymForTy TF64               = Just SymStrPutD
strPutSymForTy TBig               = Just SymStrPutB
strPutSymForTy _                  = Nothing

||| True iff `bs` is one of the typed string-builder append primitives.
public export
isStrPutSym : BuiltinSym -> Bool
isStrPutSym SymStrPutS = True
isStrPutSym SymStrPutC = True
isStrPutSym SymStrPutI = True
isStrPutSym SymStrPutU = True
isStrPutSym SymStrPutD = True
isStrPutSym SymStrPutB = True
isStrPutSym _          = False

public export
symBigAdd : ExtSym
symBigAdd = builtinExtSym SymBigAdd

public export
symBigCmp : ExtSym
symBigCmp = builtinExtSym SymBigCmp

public export
symNatFromBig : ExtSym
symNatFromBig = builtinExtSym SymNatFromBig

public export
coreExtSyms : List ExtSym
coreExtSyms = map builtinExtSym allBuiltinSyms

public export
lookupExtSym : Nat -> List ExtSym -> Maybe ExtSym
lookupExtSym _ [] = Nothing
lookupExtSym k (s :: ss) = if s.symId == k then Just s else lookupExtSym k ss

public export
lookupExtSymByName : String -> List ExtSym -> Maybe ExtSym
lookupExtSymByName _ [] = Nothing
lookupExtSymByName nm (s :: ss) = if s.name == nm then Just s else lookupExtSymByName nm ss
