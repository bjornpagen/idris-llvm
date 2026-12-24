-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Executable semantics for typed and decoded functions.
|||
||| Models the checked runtime contract directly:
||| - Normalized fixed-width scalars (`BitsWord`) and IEEE-754 binary64 arithmetic.
||| - Distinct nominal heap addresses (`CellAddr`, `ArrAddr`, `HoleAddr`, `MemoAddr`,
|||   `FrameOff`) and strictly positive live reference counts (`rc = S extra >= 1`).
||| - Closed typed `MachineFault` (zero string payloads), exhaustive drop/dup/op
|||   dispatch, UAF / double-free / bad-free / unshare-on-unique / premature-hole-read /
|||   double-hole-fill / blackhole-memo / frame-underflow / leak detection.
||| - Structurally recursive statement spines and linearly threaded activation fuel.
module UOp.Eval

import Control.WellFounded
import Data.Bits
import Data.List
import Data.Maybe
import Data.Nat
import Data.Vect
import Decidable.Equality
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Pass.RewritePure
import UOp.Typed
import UOp.Types

%default total

-- Nominal heap and frame addresses (distinct types prevent cross-table confusion)

public export
data CellAddr = MkCellAddr Nat

public export
Eq CellAddr where
  MkCellAddr a == MkCellAddr b = a == b

public export
Ord CellAddr where
  compare (MkCellAddr a) (MkCellAddr b) = compare a b

public export
Show CellAddr where
  show (MkCellAddr a) = show a

public export
data ArrAddr = MkArrAddr Nat

public export
Eq ArrAddr where
  MkArrAddr a == MkArrAddr b = a == b

public export
Ord ArrAddr where
  compare (MkArrAddr a) (MkArrAddr b) = compare a b

public export
Show ArrAddr where
  show (MkArrAddr a) = show a

public export
data HoleAddr = MkHoleAddr Nat

public export
Eq HoleAddr where
  MkHoleAddr a == MkHoleAddr b = a == b

public export
Ord HoleAddr where
  compare (MkHoleAddr a) (MkHoleAddr b) = compare a b

public export
Show HoleAddr where
  show (MkHoleAddr a) = show a

public export
data MemoAddr = MkMemoAddr Nat

public export
Eq MemoAddr where
  MkMemoAddr a == MkMemoAddr b = a == b

public export
Ord MemoAddr where
  compare (MkMemoAddr a) (MkMemoAddr b) = compare a b

public export
Show MemoAddr where
  show (MkMemoAddr a) = show a

public export
data FrameOff = MkFrameOff Nat

public export
Eq FrameOff where
  MkFrameOff a == MkFrameOff b = a == b

public export
Ord FrameOff where
  compare (MkFrameOff a) (MkFrameOff b) = compare a b

public export
Show FrameOff where
  show (MkFrameOff a) = show a

||| Nominal constructor identity pairing a sum type ID with a constructor tag.
public export
record CtorTag where
  constructor MkCtorTag
  sumId  : Nat
  ctorId : Nat

public export
Eq CtorTag where
  a == b = a.sumId == b.sumId && a.ctorId == b.ctorId

||| Typed heap object reference carried by memory-safety faults.
public export
data HeapAddr
  = AddrCell CellAddr
  | AddrArr ArrAddr
  | AddrHole HoleAddr
  | AddrMemo MemoAddr

public export
Eq HeapAddr where
  AddrCell a == AddrCell b = a == b
  AddrArr a  == AddrArr b  = a == b
  AddrHole a == AddrHole b = a == b
  AddrMemo a == AddrMemo b = a == b
  _          == _          = False

public export
Show HeapAddr where
  show (AddrCell a) = "cell@" ++ show a
  show (AddrArr a)  = "arr@" ++ show a
  show (AddrHole a) = "hole@" ++ show a
  show (AddrMemo a) = "memo@" ++ show a

-- Backing identity is independent of a borrowed coordinate system.
-- Each stride belongs to one extent. A rank-zero array has no axes.
public export
data ArrayLayout = LinearStorage | Strided Integer (List (Integer, Integer))

public export
Eq ArrayLayout where
  LinearStorage == LinearStorage = True
  Strided x xs == Strided y ys = x == y && xs == ys
  _ == _ = False

||| Runtime values in the checked reference machine.
||| Fixed-width integers carry sealed `BitsWord w`, making unnormalized payloads unrepresentable.
public export
data Val : Type where
  VUnit    : Val
  VBool    : Bool -> Val
  VBits    : (w : Width) -> Signedness -> BitsWord w -> Val
  VF64     : Bits64 -> Val
  VF32     : Bits32 -> Val
  VF16     : Bits16 -> Val
  VBF16    : Bits16 -> Val
  VChar    : Char -> Val
  VFin     : (bound : Bits64) -> (val : Bits64) -> Val
  VBig     : Integer -> Val
  VStr     : String -> Val
  VBuilder : String -> Val
  VAtom    : (sumId : Nat) -> (ctorId : Nat) -> Val
  VCell    : CellAddr -> Val
  VArray   : ArrAddr -> ArrayLayout -> Val
  VCaf     : ArrAddr -> Val
  VHole    : HoleAddr -> Val
  VMemo    : MemoAddr -> Val
  -- A body number is local to its creator, even after a call returns.
  VClosure : FnGraph -> RegionId -> List Val -> Val
  VToken   : Maybe CellAddr -> Val

||| Construct a normalized fixed-width integer value.
public export
mkVBits : (w : Width) -> Signedness -> Integer -> Val
mkVBits w s x = VBits w s (bitsWord w x)

public export
eqVal : Val -> Val -> Bool
eqValList : List Val -> List Val -> Bool

eqVal VUnit VUnit = True
eqVal (VBool a) (VBool b) = a == b
eqVal (VBits w1 s1 a) (VBits w2 s2 b) =
  case decEqWidth w1 w2 of
    Yes Refl => s1 == s2 && a == b
    No _     => False
eqVal (VF64 a) (VF64 b) = eqF64Bits a b
eqVal (VF32 a) (VF32 b) = a == b
eqVal (VF16 a) (VF16 b) = a == b
eqVal (VBF16 a) (VBF16 b) = a == b
eqVal (VChar a) (VChar b) = a == b
eqVal (VFin b1 v1) (VFin b2 v2) = b1 == b2 && v1 == v2
eqVal (VBig a) (VBig b) = a == b
eqVal (VStr a) (VStr b) = a == b
eqVal (VBuilder a) (VBuilder b) = a == b
eqVal (VAtom s1 c1) (VAtom s2 c2) = s1 == s2 && c1 == c2
eqVal (VCell a) (VCell b) = a == b
eqVal (VCaf a) (VCaf b) = a == b
eqVal (VArray a x) (VArray b y) = a == b && x == y
eqVal (VHole a) (VHole b) = a == b
eqVal (VMemo a) (VMemo b) = a == b
eqVal (VClosure f r1 c1) (VClosure g r2 c2) = r1 == r2 && f == g && eqValList c1 c2
eqVal (VToken a) (VToken b) = a == b
eqVal _ _ = False

eqValList [] [] = True
eqValList (x :: xs) (y :: ys) = eqVal x y && eqValList xs ys
eqValList _ _ = False

public export
Eq Val where
  (==) = eqVal

public export
Show Val where
  show VUnit = "()"
  show (VBool b) = show b
  show (VBits w s word) = show s ++ show w ++ "#" ++ show (interpWord w s word)
  show (VF64 b) = "f64@0x" ++ show b
  show (VF32 b) = "f32@0x" ++ show b
  show (VF16 b) = "f16@0x" ++ show b
  show (VBF16 b) = "bf16@0x" ++ show b
  show (VChar c) = show c
  show (VFin b v) = "fin<" ++ show b ++ ">#" ++ show v
  show (VBig n) = "big#" ++ show n
  show (VStr s) = "\"" ++ s ++ "\""
  show (VBuilder s) = "builder(\"" ++ s ++ "\")"
  show (VAtom sid cid) = "atom#" ++ show sid ++ "." ++ show cid
  show (VCell a) = "cell@" ++ show a
  show (VCaf a) = "caf@" ++ show a
  show (VArray a LinearStorage) = "arr@" ++ show a
  show (VArray a (Strided off _)) = "view@" ++ show a ++ "+" ++ show off
  show (VHole a) = "hole@" ++ show a
  show (VMemo a) = "memo@" ++ show a
  show (VClosure fg r _) = "clos@" ++ fg.fnName ++ ".r" ++ show r
  show (VToken Nothing) = "tok(null)"
  show (VToken (Just a)) = "tok(@" ++ show a ++ ")"

||| Observable eager-semantics trace event.
||| Crash payloads are typed per variant so mismatched cause/detail pairs are unrepresentable.
public export
data Event
  = EvStdout String
  | EvExit Int
  | EvCrash CrashCause Loc
  | EvCrashMsg Loc String
  | EvCrashExit Loc Integer

public export
Eq Event where
  EvStdout a      == EvStdout b      = a == b
  EvExit a        == EvExit b        = a == b
  EvCrash c1 l1   == EvCrash c2 l2   = c1 == c2 && l1 == l2
  EvCrashMsg l1 a == EvCrashMsg l2 b = l1 == l2 && a == b
  EvCrashExit l1 a == EvCrashExit l2 b = l1 == l2 && a == b
  _               == _               = False

public export
Show Event where
  show (EvStdout s)      = "stdout(" ++ show s ++ ")"
  show (EvExit c)        = "exit(" ++ show c ++ ")"
  show (EvCrash c l)     = "crash(" ++ show c ++ "@" ++ show l ++ ")"
  show (EvCrashMsg l m)  = "crash(" ++ show CrashUserMessage ++ "@" ++ show l ++ ", " ++ show m ++ ")"
  show (EvCrashExit l n) = "crash(" ++ show CrashExitStatusOutOfRange ++ "@" ++ show l ++ ", " ++ show n ++ ")"

||| Cell state in the checked heap (`extra = 0` means unique `rc = 1`; `extra = S k` means `rc = S (S k)`).
public export
data CellState : Type where
  CellLive   : (extra : Nat) -> (sumId : Nat) -> (ctorId : Nat) -> (fields : List Val) -> CellState
  CellStatic : (sumId : Nat) -> (ctorId : Nat) -> (fields : List Val) -> CellState
  CellToken  : (sumId : Nat) -> (ctorId : Nat) -> (fields : List Val) -> CellState
  CellDead   : CellState

||| An unwritten slot or one borrowed by ARRAY_UPDATE cannot be read or dropped.
public export
data ArraySlot
  = SlotVal Val
  | SlotVacated

||| Array state in the checked heap (`extra = 0` means unique `rc = 1`).
public export
data ArrState : Type where
  ArrLive : (extra : Nat) -> (slots : List ArraySlot) -> ArrState
  ArrDead : ArrState

||| Linear write-once TRMC destination hole state.
public export
data HoleState
  = HoleEmpty
  | HoleFilled Val
  | HoleTaken

||| A region number belongs to the creator, even when the memo escapes.
public export
data MemoPayload
  = MemoUneval FnGraph RegionId (List Val)
  | MemoEvaluating
  | MemoForced Val

||| Memo state in the checked heap (`extra = 0` means unique `rc = 1`).
public export
data MemoState : Type where
  MemoLive : (extra : Nat) -> MemoPayload -> MemoState
  MemoDead : MemoState

||| Closed runtime operand/contract mismatch classification (zero prose payloads).
public export
data MismatchKind
  = MismatchResetOperand
  | MismatchTakeFieldsUnique
  | MismatchTakeFieldsCtor
  | MismatchResetArity
  | MismatchReuseNeedsToken
  | MismatchReuseCtor
  | MismatchReuseNotToken
  | MismatchReuseMask
  | MismatchReuseMissingToken
  | MismatchConHoleMissingInit
  | MismatchAluDivZero AluOp
  | MismatchAluOperands AluOp
  | MismatchBitcastWidth
  | MismatchBitcastScalar
  | MismatchCastNonFinite CastOp
  | MismatchCastOperands CastOp
  | MismatchGuardOperands GuardKind
  | MismatchGuardMissingVal
  | MismatchCrashOperand
  | MismatchExtOperands BuiltinSym
  | MismatchAcOp AcOp
  | MismatchExpectedIndex
  | MismatchZeroElement Ty
  | MismatchInvalidAlloc Ty
  | MismatchBufferScalar Ty
  | MismatchBufferPayload
  | MismatchBufferPayloadTy
  | MismatchByteExchange
  | MismatchByteStorage
  | MismatchLinearStorage
  | MismatchArrayIndexRank
  | MismatchArrayIndexTarget
  | MismatchArrayViewAxes
  | MismatchArrayViewTarget
  | MismatchTagTarget
  | MismatchFieldTarget
  | MismatchFrameOperands FrameKind
  | MismatchFramePopSize
  | MismatchUnavailableNode UOpId
  | MismatchUnestablishedNode UOpId
  | MismatchExpectedBool
  | MismatchHoleFieldNotHole
  | MismatchHoleFieldTarget
  | MismatchHoleFillOperands
  | MismatchHoleTakeOperands
  | MismatchApplyTarget
  | MismatchCafInitializer
  | MismatchIORefInitializer
  | MismatchAllocCount
  | MismatchArrayBuildRank
  | MismatchRangeExtent
  | MismatchReduceOperands
  | MismatchArrayUpdateOperands
  | MismatchMemoForceTarget
  | MismatchShuffleOperands
  | MissingParticipants
  | MismatchDupArity
  | MismatchDropArity
  | MismatchIsUniqueArity
  | MismatchRegionArgCount RegionId
  | MismatchReturnArity
  | MismatchSwitchScrutinee
  | MismatchTermInStmts Op
  | MismatchNonTermOp Op
  | MismatchRefillOccupied

public export
Eq MismatchKind where
  MismatchResetOperand         == MismatchResetOperand         = True
  MismatchTakeFieldsUnique     == MismatchTakeFieldsUnique     = True
  MismatchTakeFieldsCtor       == MismatchTakeFieldsCtor       = True
  MismatchResetArity           == MismatchResetArity           = True
  MismatchReuseNeedsToken      == MismatchReuseNeedsToken      = True
  MismatchReuseCtor            == MismatchReuseCtor            = True
  MismatchReuseNotToken        == MismatchReuseNotToken        = True
  MismatchReuseMask            == MismatchReuseMask            = True
  MismatchReuseMissingToken    == MismatchReuseMissingToken    = True
  MismatchConHoleMissingInit   == MismatchConHoleMissingInit   = True
  MismatchAluDivZero a         == MismatchAluDivZero b         = a == b
  MismatchAluOperands a        == MismatchAluOperands b        = a == b
  MismatchBitcastWidth         == MismatchBitcastWidth         = True
  MismatchBitcastScalar        == MismatchBitcastScalar        = True
  MismatchCastNonFinite a      == MismatchCastNonFinite b      = a == b
  MismatchCastOperands a       == MismatchCastOperands b       = a == b
  MismatchGuardOperands a      == MismatchGuardOperands b      = a == b
  MismatchGuardMissingVal      == MismatchGuardMissingVal      = True
  MismatchCrashOperand         == MismatchCrashOperand         = True
  MismatchExtOperands a        == MismatchExtOperands b        = a == b
  MismatchAcOp a               == MismatchAcOp b               = a == b
  MismatchExpectedIndex        == MismatchExpectedIndex        = True
  MismatchZeroElement a        == MismatchZeroElement b        = a == b
  MismatchInvalidAlloc a       == MismatchInvalidAlloc b       = a == b
  MismatchBufferScalar a       == MismatchBufferScalar b       = a == b
  MismatchBufferPayload        == MismatchBufferPayload        = True
  MismatchBufferPayloadTy      == MismatchBufferPayloadTy      = True
  MismatchByteExchange         == MismatchByteExchange         = True
  MismatchByteStorage          == MismatchByteStorage          = True
  MismatchLinearStorage        == MismatchLinearStorage        = True
  MismatchArrayIndexRank       == MismatchArrayIndexRank       = True
  MismatchArrayIndexTarget     == MismatchArrayIndexTarget     = True
  MismatchArrayViewAxes        == MismatchArrayViewAxes        = True
  MismatchArrayViewTarget      == MismatchArrayViewTarget      = True
  MismatchTagTarget            == MismatchTagTarget            = True
  MismatchFieldTarget          == MismatchFieldTarget          = True
  MismatchFrameOperands a      == MismatchFrameOperands b      = a == b
  MismatchFramePopSize         == MismatchFramePopSize         = True
  MismatchUnavailableNode a    == MismatchUnavailableNode b    = a == b
  MismatchUnestablishedNode a  == MismatchUnestablishedNode b  = a == b
  MismatchExpectedBool         == MismatchExpectedBool         = True
  MismatchHoleFieldNotHole     == MismatchHoleFieldNotHole     = True
  MismatchHoleFieldTarget      == MismatchHoleFieldTarget      = True
  MismatchHoleFillOperands     == MismatchHoleFillOperands     = True
  MismatchHoleTakeOperands     == MismatchHoleTakeOperands     = True
  MismatchApplyTarget          == MismatchApplyTarget          = True
  MismatchCafInitializer       == MismatchCafInitializer       = True
  MismatchIORefInitializer     == MismatchIORefInitializer     = True
  MismatchAllocCount           == MismatchAllocCount           = True
  MismatchArrayBuildRank       == MismatchArrayBuildRank       = True
  MismatchRangeExtent          == MismatchRangeExtent          = True
  MismatchReduceOperands       == MismatchReduceOperands       = True
  MismatchArrayUpdateOperands  == MismatchArrayUpdateOperands  = True
  MismatchMemoForceTarget      == MismatchMemoForceTarget      = True
  MismatchShuffleOperands      == MismatchShuffleOperands      = True
  MissingParticipants          == MissingParticipants          = True
  MismatchDupArity             == MismatchDupArity             = True
  MismatchDropArity            == MismatchDropArity            = True
  MismatchIsUniqueArity        == MismatchIsUniqueArity        = True
  MismatchRegionArgCount a     == MismatchRegionArgCount b     = a == b
  MismatchReturnArity          == MismatchReturnArity          = True
  MismatchSwitchScrutinee      == MismatchSwitchScrutinee      = True
  MismatchTermInStmts a        == MismatchTermInStmts b        = a == b
  MismatchNonTermOp a          == MismatchNonTermOp b          = a == b
  MismatchRefillOccupied       == MismatchRefillOccupied       = True
  _                            == _                            = False

public export
Show MismatchKind where
  show MismatchResetOperand        = "reset expects sum value"
  show MismatchTakeFieldsUnique    = "take_fields requires a unique cell"
  show MismatchTakeFieldsCtor      = "take_fields constructor mismatch"
  show MismatchResetArity          = "invalid reset operands"
  show MismatchReuseNeedsToken     = "reuse requires a held token"
  show MismatchReuseCtor           = "reuse constructor mismatch"
  show MismatchReuseNotToken       = "reuse expects VToken"
  show MismatchReuseMask           = "reuse mask outside fields"
  show MismatchReuseMissingToken   = "reuse missing token"
  show MismatchConHoleMissingInit  = "missing initializer before constructor hole"
  show (MismatchAluDivZero op)     = "unguarded " ++ show op ++ " by zero"
  show (MismatchAluOperands op)    = "invalid operands for " ++ show op
  show MismatchBitcastWidth        = "bitcast width mismatch"
  show MismatchBitcastScalar       = "invalid scalar bitcast"
  show (MismatchCastNonFinite op)  = "nonfinite integer conversion (" ++ show op ++ ")"
  show (MismatchCastOperands op)   = "invalid cast: " ++ show op
  show (MismatchGuardOperands gk)  = "malformed guard operands for " ++ show gk
  show MismatchGuardMissingVal     = "guard missing val"
  show MismatchCrashOperand        = "invalid crash operand"
  show (MismatchExtOperands s)     = "invalid operands for ext @" ++ symName s
  show (MismatchAcOp op)           = "invalid AcOp " ++ acOpName op
  show MismatchExpectedIndex       = "expected an i64 coordinate"
  show (MismatchZeroElement t)     = "unsupported zero element " ++ show t
  show (MismatchInvalidAlloc t)    = "invalid array allocation " ++ show t
  show (MismatchBufferScalar t)    = "invalid buffer scalar " ++ show t
  show MismatchBufferPayload       = "invalid buffer payload"
  show MismatchBufferPayloadTy     = "buffer payload type mismatch"
  show MismatchByteExchange        = "byte offset cannot exchange"
  show MismatchByteStorage         = "expected byte storage"
  show MismatchLinearStorage       = "expected linear storage"
  show MismatchArrayIndexRank      = "array_index rank mismatch"
  show MismatchArrayIndexTarget    = "array_index needs a shaped array or linear index"
  show MismatchArrayViewAxes       = "unpaired array_view axes"
  show MismatchArrayViewTarget     = "array_view expects an array"
  show MismatchTagTarget           = "tag expects sum value"
  show MismatchFieldTarget         = "field expects cell"
  show (MismatchFrameOperands fk)  = "invalid operands for frame." ++ frameKindName fk
  show MismatchFramePopSize        = "frame pop size mismatch"
  show (MismatchUnavailableNode u) = "unavailable result v" ++ show u
  show (MismatchUnestablishedNode u) = "unestablished result v" ++ show u
  show MismatchExpectedBool        = "expected a boolean"
  show MismatchHoleFieldNotHole    = "hole.field slot is not a hole"
  show MismatchHoleFieldTarget     = "hole.field expects cell"
  show MismatchHoleFillOperands    = "hole.fill expects (hole, val)"
  show MismatchHoleTakeOperands    = "hole.take expects hole"
  show MismatchApplyTarget         = "apply expects closure"
  show MismatchCafInitializer      = "caf requires a constant atom initializer"
  show MismatchIORefInitializer    = "IORef expects an initializer"
  show MismatchAllocCount          = "alloc expects i64 count"
  show MismatchArrayBuildRank      = "array_build rank mismatch"
  show MismatchRangeExtent         = "range expects i64 extent"
  show MismatchReduceOperands      = "reduce expects (i64, init)"
  show MismatchArrayUpdateOperands = "array_update expects (larr, i64)"
  show MismatchMemoForceTarget     = "memo_force expects memo"
  show MismatchShuffleOperands     = "shuffle expects (val, laneOrMask)"
  show MissingParticipants         = "scalar evaluation cannot rendezvous a GPU team"
  show MismatchDupArity            = "dup expects 1 arg"
  show MismatchDropArity           = "drop expects 1 arg"
  show MismatchIsUniqueArity       = "is_unique expects 1 arg"
  show (MismatchRegionArgCount r)  = "argument count in r" ++ show r
  show MismatchReturnArity         = "return expects 0 or 1 val"
  show MismatchSwitchScrutinee     = "switch expects int/bool/char"
  show (MismatchTermInStmts o)     = "terminator in stmts: " ++ show o
  show (MismatchNonTermOp o)       = "non-term op: " ++ show o
  show MismatchRefillOccupied      = "refillSlot on non-vacated slot"

||| Closed machine fault type (zero string payloads; prose rendered solely in `Show`).
public export
data MachineFault
  = FaultUseAfterFree HeapAddr
  | FaultDoubleFree HeapAddr
  | FaultBadFreeCount HeapAddr Nat
  | FaultUnshareOnUnique HeapAddr
  | FaultDropStaticCell CellAddr
  | FaultPrematureHoleRead HoleAddr
  | FaultDoubleHoleFill HoleAddr
  | FaultVacatedSlotRead ArrAddr Nat
  | FaultFrameUnderflow
  | FaultFrameOutOfBounds FrameOff
  | FaultOutOfBounds ArrAddr Integer
  | FaultFieldOutOfBounds CellAddr Nat
  | FaultMemoryLeak Nat
  | FaultMissingCell CellAddr
  | FaultMissingArr ArrAddr
  | FaultMissingHole HoleAddr
  | FaultMissingMemo MemoAddr
  | FaultMissingNode UOpId
  | FaultMissingRegion RegionId
  | FaultMissingFn UOpId
  | FaultUninitializedFrame FrameOff
  | FaultUnimplementedExt External
  | FaultDropNullToken
  | FaultTokenDropKind DropKind
  | FaultLinearDup
  | FaultNegativeAlloc Integer
  | FaultMismatch MismatchKind
  | FaultOutOfFuel

public export
Eq MachineFault where
  FaultUseAfterFree a       == FaultUseAfterFree b       = a == b
  FaultDoubleFree a         == FaultDoubleFree b         = a == b
  FaultBadFreeCount a n1    == FaultBadFreeCount b n2    = a == b && n1 == n2
  FaultUnshareOnUnique a    == FaultUnshareOnUnique b    = a == b
  FaultDropStaticCell a     == FaultDropStaticCell b     = a == b
  FaultPrematureHoleRead a  == FaultPrematureHoleRead b  = a == b
  FaultDoubleHoleFill a     == FaultDoubleHoleFill b     = a == b
  FaultVacatedSlotRead a i1 == FaultVacatedSlotRead b i2 = a == b && i1 == i2
  FaultFrameUnderflow       == FaultFrameUnderflow       = True
  FaultFrameOutOfBounds a   == FaultFrameOutOfBounds b   = a == b
  FaultOutOfBounds a i1     == FaultOutOfBounds b i2     = a == b && i1 == i2
  FaultFieldOutOfBounds a i == FaultFieldOutOfBounds b j = a == b && i == j
  FaultMemoryLeak a         == FaultMemoryLeak b         = a == b
  FaultMissingCell a        == FaultMissingCell b        = a == b
  FaultMissingArr a         == FaultMissingArr b         = a == b
  FaultMissingHole a        == FaultMissingHole b        = a == b
  FaultMissingMemo a        == FaultMissingMemo b        = a == b
  FaultMissingNode a        == FaultMissingNode b        = a == b
  FaultMissingRegion a      == FaultMissingRegion b      = a == b
  FaultMissingFn a          == FaultMissingFn b          = a == b
  FaultUninitializedFrame a == FaultUninitializedFrame b = a == b
  FaultUnimplementedExt a   == FaultUnimplementedExt b   = a == b
  FaultDropNullToken        == FaultDropNullToken        = True
  FaultTokenDropKind a      == FaultTokenDropKind b      = a == b
  FaultLinearDup            == FaultLinearDup            = True
  FaultNegativeAlloc a      == FaultNegativeAlloc b      = a == b
  FaultMismatch a           == FaultMismatch b           = a == b
  FaultOutOfFuel            == FaultOutOfFuel            = True
  _                         == _                         = False

public export
Show MachineFault where
  show (FaultUseAfterFree a)       = "use-after-free " ++ show a
  show (FaultDoubleFree a)         = "double-free " ++ show a
  show (FaultBadFreeCount a n)     = "bad-free " ++ show a ++ " rc=" ++ show n
  show (FaultUnshareOnUnique a)    = "unshare-on-unique " ++ show a
  show (FaultDropStaticCell a)     = "bad-free static cell@" ++ show a
  show (FaultPrematureHoleRead a)  = "premature-hole-read @" ++ show a
  show (FaultDoubleHoleFill a)     = "double-hole-fill @" ++ show a
  show (FaultVacatedSlotRead a i)  = "vacated-slot-read arr@" ++ show a ++ "[" ++ show i ++ "]"
  show FaultFrameUnderflow         = "frame-stack-underflow"
  show (FaultFrameOutOfBounds o)   = "frame-out-of-bounds +" ++ show o
  show (FaultOutOfBounds a i)      = "out-of-bounds arr@" ++ show a ++ "[" ++ show i ++ "]"
  show (FaultFieldOutOfBounds a i) = "field-out-of-bounds cell@" ++ show a ++ "." ++ show i
  show (FaultMemoryLeak n)         = "memory-leak: " ++ show n ++ " live resources"
  show (FaultMissingCell a)        = "missing cell@" ++ show a
  show (FaultMissingArr a)         = "missing arr@" ++ show a
  show (FaultMissingHole a)        = "missing hole@" ++ show a
  show (FaultMissingMemo a)        = "missing memo@" ++ show a
  show (FaultMissingNode u)        = "missing node v" ++ show u
  show (FaultMissingRegion r)      = "missing region r" ++ show r
  show (FaultMissingFn u)          = "missing callee at v" ++ show u
  show (FaultUninitializedFrame o) = "uninitialized frame field +" ++ show o
  show (FaultUnimplementedExt e)   = "unimplemented ext @" ++ externalName e
  show FaultDropNullToken          = "drop.token on null token"
  show (FaultTokenDropKind dk)     = "invalid drop." ++ dropKindName dk ++ " on token/value"
  show FaultLinearDup              = "dup on strictly linear value"
  show (FaultNegativeAlloc n)      = "negative allocation size " ++ show n
  show (FaultMismatch k)           = "type error: " ++ show k
  show FaultOutOfFuel              = "out of fuel"

-- A frame owns the byte range from the previous top to this one.
-- Keep a logical value only for each initialized field start.
public export
record EvalFrame where
  constructor MkEvalFrame
  endByte : Integer
  fields  : List (FrameOff, Val)

public export
record Heap where
  constructor MkHeap
  nextCell       : CellAddr
  nextArr        : ArrAddr
  nextHole       : HoleAddr
  nextMemo       : MemoAddr
  cells          : List (CellAddr, CellState)
  arrays         : List (ArrAddr, ArrState)
  holes          : List (HoleAddr, HoleState)
  memos          : List (MemoAddr, MemoState)
  cafs           : List (CtorTag, ArrAddr)
  frames         : List EvalFrame
  traceRev       : List Event
  liveAllocCount : Nat
  allocsMade     : Nat
  rcOpsCount     : Nat

public export
emptyHeap : Heap
emptyHeap =
  MkHeap (MkCellAddr 1) (MkArrAddr 1) (MkHoleAddr 1) (MkMemoAddr 1)
         [] [] [] [] [] [] [] 0 0 0

public export
heapTrace : Heap -> List Event
heapTrace h = reverse h.traceRev

public export
heapStdout : Heap -> List String
heapStdout h = mapMaybe (\case EvStdout s => Just s; _ => Nothing) (heapTrace h)

bumpCell : CellAddr -> CellAddr
bumpCell (MkCellAddr n) = MkCellAddr (S n)

bumpArr : ArrAddr -> ArrAddr
bumpArr (MkArrAddr n) = MkArrAddr (S n)

bumpHole : HoleAddr -> HoleAddr
bumpHole (MkHoleAddr n) = MkHoleAddr (S n)

bumpMemo : MemoAddr -> MemoAddr
bumpMemo (MkMemoAddr n) = MkMemoAddr (S n)

-- Checked heap primitive operations

public export
setAssoc : Eq k => k -> v -> List (k, v) -> List (k, v)
setAssoc k v [] = [(k, v)]
setAssoc k v ((k', v') :: rest) =
  if k == k' then (k, v) :: rest else (k', v') :: setAssoc k v rest

public export
listGet : Nat -> List a -> Maybe a
listGet _ [] = Nothing
listGet Z (x :: _) = Just x
listGet (S k) (_ :: xs) = listGet k xs

public export
listSet : Nat -> a -> List a -> Maybe (List a)
listSet _ _ [] = Nothing
listSet Z v (_ :: xs) = Just (v :: xs)
listSet (S k) v (x :: xs) = map (x ::) (listSet k v xs)

public export
allocCell : Nat -> Nat -> List Val -> Heap -> (CellAddr, Heap)
allocCell sid cid fs h =
  let a = h.nextCell
      h' = { nextCell := bumpCell a
           , cells := (a, CellLive 0 sid cid fs) :: h.cells
           , liveAllocCount := S h.liveAllocCount
           , allocsMade := S h.allocsMade
           } h
  in (a, h')

public export
allocStaticCell : CtorTag -> List Val -> Heap -> (CellAddr, Heap)
allocStaticCell tag fs h =
  let a = h.nextCell
  in (a, { nextCell := bumpCell a, cells := (a, CellStatic tag.sumId tag.ctorId fs) :: h.cells } h)

-- Atoms have no payload, including when the target keeps a static tag
-- header. Other closed constants get an address but no dynamic credit.
construct : Formation -> CtorTag -> List Val -> Heap -> (Val, Heap)
construct _ tag [] h = (VAtom tag.sumId tag.ctorId, h)
construct StaticCell tag fs h =
  let (a, h1) = allocStaticCell tag fs h in (VCell a, h1)
construct FreshCell tag fs h =
  let (a, h1) = allocCell tag.sumId tag.ctorId fs h in (VCell a, h1)
construct (OpenFields _ _) tag fs h =
  let (a, h1) = allocCell tag.sumId tag.ctorId fs h in (VCell a, h1)

-- A CAF is a permanent root. Only its contents participate in ownership
-- transfer. Re-entering the same initializer never resets a cached value.
activateCaf : CtorTag -> Heap -> (Val, Heap)
activateCaf tag h = case lookup tag h.cafs of
  Just a => (VCaf a, h)
  Nothing =>
    let a = h.nextArr
        slot = ArrLive 0 [SlotVal (VAtom tag.sumId tag.ctorId)]
    in (VCaf a, { nextArr := bumpArr a
                , cafs := (tag, a) :: h.cafs
                , arrays := (a, slot) :: h.arrays
                } h)

allocSlots : List ArraySlot -> Heap -> (ArrAddr, Heap)
allocSlots slots h =
  let a = h.nextArr
      h' = { nextArr := bumpArr a
           , arrays := (a, ArrLive 0 slots) :: h.arrays
           , liveAllocCount := S h.liveAllocCount
           , allocsMade := S h.allocsMade
           } h
  in (a, h')

public export
allocArray : List Val -> Heap -> (ArrAddr, Heap)
allocArray elems = allocSlots (map SlotVal elems)

public export
allocHole : Heap -> (HoleAddr, Heap)
allocHole h =
  let a = h.nextHole
      h' = { nextHole := bumpHole a
           , holes := (a, HoleEmpty) :: h.holes
           } h
  in (a, h')

public export
allocMemo : MemoPayload -> Heap -> (MemoAddr, Heap)
allocMemo payload h =
  let a = h.nextMemo
      h' = { nextMemo := bumpMemo a
           , memos := (a, MemoLive 0 payload) :: h.memos
           , liveAllocCount := S h.liveAllocCount
           , allocsMade := S h.allocsMade
           } h
  in (a, h')

public export
fillHole : HoleAddr -> Val -> Heap -> Either MachineFault Heap
fillHole a v h =
  case lookup a h.holes of
    Nothing => Left (FaultMissingHole a)
    Just (HoleFilled _) => Left (FaultDoubleHoleFill a)
    Just HoleTaken => Left (FaultDoubleHoleFill a)
    Just HoleEmpty =>
      Right ({ holes := setAssoc a (HoleFilled v) h.holes } h)

public export
takeHole : HoleAddr -> Heap -> Either MachineFault (Val, Heap)
takeHole a h =
  case lookup a h.holes of
    Nothing => Left (FaultMissingHole a)
    Just HoleEmpty => Left (FaultPrematureHoleRead a)
    Just HoleTaken => Left (FaultUseAfterFree (AddrHole a))
    Just (HoleFilled v) =>
      Right (v, { holes := setAssoc a HoleTaken h.holes } h)

public export
peekHole : HoleAddr -> Heap -> Either MachineFault Val
peekHole a h =
  case lookup a h.holes of
    Nothing => Left (FaultMissingHole a)
    Just HoleEmpty => Left (FaultPrematureHoleRead a)
    Just HoleTaken => Left (FaultUseAfterFree (AddrHole a))
    Just (HoleFilled v) => Right v

||| Atomic slot <-> slot swap on an array cell: total on `i == k`, 0 RC ops, 0 allocs.
public export
swapSlot : Heap -> ArrAddr -> Nat -> Nat -> Either MachineFault Heap
swapSlot h a i k =
  case lookup a h.arrays of
    Nothing => Left (FaultMissingArr a)
    Just ArrDead => Left (FaultUseAfterFree (AddrArr a))
    Just (ArrLive extra slots) =>
      if i == k then
        case listGet i slots of
          Nothing => Left (FaultOutOfBounds a (cast i))
          Just SlotVacated => Left (FaultVacatedSlotRead a i)
          Just (SlotVal _) => Right h
      else
        case (listGet i slots, listGet k slots) of
          (Just (SlotVal vi), Just (SlotVal vk)) =>
            case listSet i (SlotVal vk) slots of
              Nothing => Left (FaultOutOfBounds a (cast i))
              Just s1 =>
                case listSet k (SlotVal vi) s1 of
                  Nothing => Left (FaultOutOfBounds a (cast k))
                  Just slots' => Right ({ arrays := setAssoc a (ArrLive extra slots') h.arrays } h)
          (Just SlotVacated, _) => Left (FaultVacatedSlotRead a i)
          (_, Just SlotVacated) => Left (FaultVacatedSlotRead a k)
          (Nothing, _) => Left (FaultOutOfBounds a (cast i))
          (_, Nothing) => Left (FaultOutOfBounds a (cast k))

||| Atomic slot <-> SSA value exchange: returns old value, 0 hidden release, 0 allocs.
public export
exchangeSlot : Heap -> ArrAddr -> Nat -> Val -> Either MachineFault (Val, Heap)
exchangeSlot h a idx newVal =
  case lookup a h.arrays of
    Nothing => Left (FaultMissingArr a)
    Just ArrDead => Left (FaultUseAfterFree (AddrArr a))
    Just (ArrLive extra slots) =>
      case listGet idx slots of
        Nothing => Left (FaultOutOfBounds a (cast idx))
        Just SlotVacated => Left (FaultVacatedSlotRead a idx)
        Just (SlotVal oldVal) =>
          case listSet idx (SlotVal newVal) slots of
            Nothing => Left (FaultOutOfBounds a (cast idx))
            Just slots' => Right (oldVal, { arrays := setAssoc a (ArrLive extra slots') h.arrays } h)

||| Vacate slot `idx` during `ARRAY_UPDATE` so the slot cannot be read again until refilled.
public export
vacateSlot : Heap -> ArrAddr -> Nat -> Either MachineFault (Val, Heap)
vacateSlot h a idx =
  case lookup a h.arrays of
    Nothing => Left (FaultMissingArr a)
    Just ArrDead => Left (FaultUseAfterFree (AddrArr a))
    Just (ArrLive extra slots) =>
      case listGet idx slots of
        Nothing => Left (FaultOutOfBounds a (cast idx))
        Just SlotVacated => Left (FaultVacatedSlotRead a idx)
        Just (SlotVal oldVal) =>
          case listSet idx SlotVacated slots of
            Nothing => Left (FaultOutOfBounds a (cast idx))
            Just slots' => Right (oldVal, { arrays := setAssoc a (ArrLive extra slots') h.arrays } h)

||| Refill a vacated slot at the end of `ARRAY_UPDATE`.
public export
refillSlot : Heap -> ArrAddr -> Nat -> Val -> Either MachineFault Heap
refillSlot h a idx newVal =
  case lookup a h.arrays of
    Nothing => Left (FaultMissingArr a)
    Just ArrDead => Left (FaultUseAfterFree (AddrArr a))
    Just (ArrLive extra slots) =>
      case listGet idx slots of
        Nothing => Left (FaultOutOfBounds a (cast idx))
        Just SlotVacated =>
          case listSet idx (SlotVal newVal) slots of
            Nothing => Left (FaultOutOfBounds a (cast idx))
            Just slots' => Right ({ arrays := setAssoc a (ArrLive extra slots') h.arrays } h)
        Just (SlotVal _) => Left (FaultMismatch MismatchRefillOccupied)

liveMemo : MemoAddr -> Heap -> Either MachineFault (Nat, MemoPayload)
liveMemo a h = case lookup a h.memos of
  Nothing => Left (FaultMissingMemo a)
  Just MemoDead => Left (FaultUseAfterFree (AddrMemo a))
  Just (MemoLive extra payload) => Right (extra, payload)

||| Exhaustive retention over all runtime values; duplicating a strictly linear
||| capability (`VToken`, `VHole`, `VBuilder`) faults with `FaultLinearDup`.
public export
dupVal : Val -> Heap -> Either MachineFault Heap
dupVal (VCell a) h =
  case lookup a h.cells of
    Nothing => Left (FaultMissingCell a)
    Just CellDead => Left (FaultUseAfterFree (AddrCell a))
    Just (CellToken _ _ _) => Left (FaultUseAfterFree (AddrCell a))
    Just (CellStatic _ _ _) => Right h
    Just (CellLive extra sid cid fs) =>
      Right ({ cells := setAssoc a (CellLive (S extra) sid cid fs) h.cells
             , rcOpsCount := S h.rcOpsCount
             } h)
dupVal (VArray a _) h =
  case lookup a h.arrays of
    Nothing => Left (FaultMissingArr a)
    Just ArrDead => Left (FaultUseAfterFree (AddrArr a))
    Just (ArrLive extra slots) =>
      Right ({ arrays := setAssoc a (ArrLive (S extra) slots) h.arrays
             , rcOpsCount := S h.rcOpsCount
             } h)
dupVal (VMemo a) h = do
  (extra, payload) <- liveMemo a h
  Right ({ memos := setAssoc a (MemoLive (S extra) payload) h.memos
         , rcOpsCount := S h.rcOpsCount } h)
dupVal (VClosure _ _ caps) h = retain caps h
  where
    retain : List Val -> Heap -> Either MachineFault Heap
    retain [] hp = Right hp
    retain (v :: vs) hp = dupVal v hp >>= retain vs
dupVal (VToken _) _   = Left FaultLinearDup
dupVal (VHole _) _    = Left FaultLinearDup
dupVal (VBuilder _) _ = Left FaultLinearDup
dupVal VUnit h        = Right h
dupVal (VBool _) h    = Right h
dupVal (VBits _ _ _) h = Right h
dupVal (VF64 _) h     = Right h
dupVal (VF32 _) h     = Right h
dupVal (VF16 _) h     = Right h
dupVal (VBF16 _) h    = Right h
dupVal (VChar _) h    = Right h
dupVal (VFin _ _) h   = Right h
dupVal (VBig _) h     = Right h
dupVal (VStr _) h     = Right h
dupVal (VAtom _ _) h  = Right h
dupVal (VCaf _) h     = Right h

public export
isUniqueVal : Val -> Heap -> Either MachineFault Bool
isUniqueVal (VCell a) h =
  case lookup a h.cells of
    Nothing => Left (FaultMissingCell a)
    Just CellDead => Left (FaultUseAfterFree (AddrCell a))
    Just (CellToken _ _ _) => Left (FaultUseAfterFree (AddrCell a))
    Just (CellStatic _ _ _) => Right False
    Just (CellLive Z _ _ _) => Right True
    Just (CellLive (S _) _ _ _) => Right False
isUniqueVal (VArray a _) h =
  case lookup a h.arrays of
    Nothing => Left (FaultMissingArr a)
    Just ArrDead => Left (FaultUseAfterFree (AddrArr a))
    Just (ArrLive Z _) => Right True
    Just (ArrLive (S _) _) => Right False
isUniqueVal (VMemo a) h = do
  (extra, _) <- liveMemo a h
  Right (extra == 0)
isUniqueVal VUnit _            = Right False
isUniqueVal (VBool _) _        = Right False
isUniqueVal (VBits _ _ _) _    = Right False
isUniqueVal (VF64 _) _         = Right False
isUniqueVal (VF32 _) _         = Right False
isUniqueVal (VF16 _) _         = Right False
isUniqueVal (VBF16 _) _        = Right False
isUniqueVal (VChar _) _        = Right False
isUniqueVal (VFin _ _) _       = Right False
isUniqueVal (VBig _) _         = Right False
isUniqueVal (VStr _) _         = Right False
isUniqueVal (VBuilder _) _     = Right False
isUniqueVal (VAtom _ _) _      = Right False
isUniqueVal (VCaf _) _         = Right False
isUniqueVal (VHole _) _        = Right False
isUniqueVal (VClosure _ _ _) _ = Right False
isUniqueVal (VToken _) _       = Right False

||| Detach the storage. Only a non-null token carries a payload for
||| the instruction to release or transfer to its established projections.
||| - Unique (`extra == 0`): transitions cell to `CellToken`, yields `VToken (Just a)` (0 allocs).
||| - Shared (`extra == S k`): decrements `extra` to `k`, leaves original intact, yields `VToken Nothing`.
||| - Static or atom: yields `VToken Nothing`.
public export
resetCell : Val -> Heap -> Either MachineFault (Val, Heap)
resetCell (VAtom _ _) h = Right (VToken Nothing, h)
resetCell (VCell a) h =
  case lookup a h.cells of
    Nothing => Left (FaultMissingCell a)
    Just CellDead => Left (FaultUseAfterFree (AddrCell a))
    Just (CellToken _ _ _) => Left (FaultUseAfterFree (AddrCell a))
    Just (CellStatic _ _ _) => Right (VToken Nothing, h)
    Just (CellLive Z sid cid fs) =>
      Right (VToken (Just a), { cells := setAssoc a (CellToken sid cid fs) h.cells } h)
    Just (CellLive (S k) sid cid fs) =>
      Right (VToken Nothing,
             { cells := setAssoc a (CellLive k sid cid fs) h.cells
             , rcOpsCount := S h.rcOpsCount
             } h)
resetCell _ _ = Left (FaultMismatch MismatchResetOperand)

||| Exact structural bound for acyclic heap traversal (zero magic fuel).
heapBound : Heap -> Nat
heapBound h = S (length h.cells + length h.arrays + length h.memos + length h.holes)

data ValueDropKind = VDFull | VDUniqueDeep | VDUnshare

valueDropToKind : ValueDropKind -> DropKind
valueDropToKind VDFull       = DropFull
valueDropToKind VDUniqueDeep = DropUniqueDeep
valueDropToKind VDUnshare    = DropUnshare

dropTokenVal : DropKind -> Bool -> Val -> Heap -> Either MachineFault Heap
dropTokenVal _  False (VToken Nothing)  _ = Left FaultDropNullToken
dropTokenVal _  True  (VToken Nothing)  h = Right h
dropTokenVal _  _     (VToken (Just a)) h =
  case lookup a h.cells of
    Nothing => Left (FaultMissingCell a)
    Just CellDead => Left (FaultDoubleFree (AddrCell a))
    Just (CellToken _ _ _) =>
      Right ({ cells := setAssoc a CellDead h.cells
             , liveAllocCount := minus h.liveAllocCount 1
             } h)
    Just (CellLive extra _ _ _) => Left (FaultBadFreeCount (AddrCell a) (S extra))
    Just (CellStatic _ _ _) => Left (FaultDropStaticCell a)
dropTokenVal dk _ VUnit            _ = Left (FaultTokenDropKind dk)
dropTokenVal dk _ (VBool _)        _ = Left (FaultTokenDropKind dk)
dropTokenVal dk _ (VBits _ _ _)    _ = Left (FaultTokenDropKind dk)
dropTokenVal dk _ (VF64 _)         _ = Left (FaultTokenDropKind dk)
dropTokenVal dk _ (VF32 _)         _ = Left (FaultTokenDropKind dk)
dropTokenVal dk _ (VF16 _)         _ = Left (FaultTokenDropKind dk)
dropTokenVal dk _ (VBF16 _)        _ = Left (FaultTokenDropKind dk)
dropTokenVal dk _ (VChar _)        _ = Left (FaultTokenDropKind dk)
dropTokenVal dk _ (VFin _ _)       _ = Left (FaultTokenDropKind dk)
dropTokenVal dk _ (VBig _)         _ = Left (FaultTokenDropKind dk)
dropTokenVal dk _ (VStr _)         _ = Left (FaultTokenDropKind dk)
dropTokenVal dk _ (VBuilder _)     _ = Left (FaultTokenDropKind dk)
dropTokenVal dk _ (VAtom _ _)      _ = Left (FaultTokenDropKind dk)
dropTokenVal dk _ (VCell _)        _ = Left (FaultTokenDropKind dk)
dropTokenVal dk _ (VArray _ _)     _ = Left (FaultTokenDropKind dk)
dropTokenVal dk _ (VCaf _)         _ = Left (FaultTokenDropKind dk)
dropTokenVal dk _ (VHole _)        _ = Left (FaultTokenDropKind dk)
dropTokenVal dk _ (VMemo _)        _ = Left (FaultTokenDropKind dk)
dropTokenVal dk _ (VClosure _ _ _) _ = Left (FaultTokenDropKind dk)

slotVal : ArraySlot -> Maybe Val
slotVal (SlotVal v) = Just v
slotVal SlotVacated = Nothing

dropValBounded : Nat -> DropKind -> Val -> Heap -> Either MachineFault Heap
dropValueBounded : Nat -> ValueDropKind -> Val -> Heap -> Either MachineFault Heap
dropListBounded : Nat -> List Val -> Heap -> Either MachineFault Heap
dropCapsBounded : Nat -> List Val -> Heap -> Either MachineFault Heap

dropListBounded _ [] h = Right h
dropListBounded bound (v :: vs) h =
  case dropValBounded bound DropFull v h of
    Left err => Left err
    Right h1 => dropListBounded bound vs h1

dropCapsBounded _ [] h = Right h
dropCapsBounded bound (c :: cs) h =
  case dropValueBounded bound VDFull c h of
    Left err => Left err
    Right h1 => dropCapsBounded bound cs h1

dropValBounded Z _ _ _ = Left FaultOutOfFuel
dropValBounded (S _) DropToken v h = dropTokenVal DropToken False v h
dropValBounded (S _) DropMaybeToken v h = dropTokenVal DropMaybeToken True v h
dropValBounded (S bound) DropFull v h = dropValueBounded bound VDFull v h
dropValBounded (S bound) DropUniqueDeep v h = dropValueBounded bound VDUniqueDeep v h
dropValBounded (S bound) DropUnshare v h = dropValueBounded bound VDUnshare v h

dropValueBounded _ dk (VToken _) _ = Left (FaultTokenDropKind (valueDropToKind dk))
-- An inline closure owns its captures but occupies no address. Descend
-- structurally on captures, spending a heap step only on an actual allocation.
dropValueBounded bound _ (VClosure _ _ caps) h = dropCapsBounded bound caps h
dropValueBounded bound dk (VCell a) h =
  case lookup a h.cells of
    Nothing => Left (FaultMissingCell a)
    Just CellDead => Left (FaultDoubleFree (AddrCell a))
    Just (CellToken _ _ _) =>
      case dk of
        VDUnshare    => Left (FaultUseAfterFree (AddrCell a))
        VDFull       => Left (FaultDoubleFree (AddrCell a))
        VDUniqueDeep => Left (FaultDoubleFree (AddrCell a))
    Just (CellStatic _ _ _) =>
      case dk of
        VDFull       => Right h
        VDUnshare    => Right h
        VDUniqueDeep => Left (FaultDropStaticCell a)
    Just (CellLive Z _ _ fs) =>
      case dk of
        VDUnshare => Left (FaultUnshareOnUnique (AddrCell a))
        VDFull =>
          let h1 = { cells := setAssoc a CellDead h.cells
                   , liveAllocCount := minus h.liveAllocCount 1
                   , rcOpsCount := S h.rcOpsCount
                   } h
          in dropListBounded bound fs h1
        VDUniqueDeep =>
          let h1 = { cells := setAssoc a CellDead h.cells
                   , liveAllocCount := minus h.liveAllocCount 1
                   } h
          in dropListBounded bound fs h1
    Just (CellLive (S k) sid cid fs) =>
      case dk of
        VDUniqueDeep => Left (FaultBadFreeCount (AddrCell a) (S (S k)))
        VDFull =>
          Right ({ cells := setAssoc a (CellLive k sid cid fs) h.cells
                 , rcOpsCount := S h.rcOpsCount
                 } h)
        VDUnshare =>
          Right ({ cells := setAssoc a (CellLive k sid cid fs) h.cells
                 , rcOpsCount := S h.rcOpsCount
                 } h)
dropValueBounded bound dk (VArray a _) h =
  case lookup a h.arrays of
    Nothing => Left (FaultMissingArr a)
    Just ArrDead => Left (FaultDoubleFree (AddrArr a))
    Just (ArrLive Z slots) =>
      case dk of
        VDUnshare => Left (FaultUnshareOnUnique (AddrArr a))
        VDFull =>
          let h1 = { arrays := setAssoc a ArrDead h.arrays
                   , liveAllocCount := minus h.liveAllocCount 1
                   , rcOpsCount := S h.rcOpsCount
                   } h
          in dropListBounded bound (mapMaybe slotVal slots) h1
        VDUniqueDeep =>
          let h1 = { arrays := setAssoc a ArrDead h.arrays
                   , liveAllocCount := minus h.liveAllocCount 1
                   } h
          in dropListBounded bound (mapMaybe slotVal slots) h1
    Just (ArrLive (S k) slots) =>
      case dk of
        VDUniqueDeep => Left (FaultBadFreeCount (AddrArr a) (S (S k)))
        VDFull =>
          Right ({ arrays := setAssoc a (ArrLive k slots) h.arrays
                 , rcOpsCount := S h.rcOpsCount
                 } h)
        VDUnshare =>
          Right ({ arrays := setAssoc a (ArrLive k slots) h.arrays
                 , rcOpsCount := S h.rcOpsCount
                 } h)
dropValueBounded bound dk (VMemo a) h =
  case lookup a h.memos of
    Nothing => Left (FaultMissingMemo a)
    Just MemoDead => Left (FaultDoubleFree (AddrMemo a))
    Just (MemoLive Z payload) =>
      case dk of
        VDUnshare => Left (FaultUnshareOnUnique (AddrMemo a))
        VDFull =>
          let released = { memos := setAssoc a MemoDead h.memos
                         , liveAllocCount := minus h.liveAllocCount 1
                         , rcOpsCount := S h.rcOpsCount
                         } h
          in case payload of
            MemoUneval _ _ caps => dropListBounded bound caps released
            MemoForced v        => dropValBounded bound DropFull v released
            MemoEvaluating      => Right released
        VDUniqueDeep =>
          let released = { memos := setAssoc a MemoDead h.memos
                         , liveAllocCount := minus h.liveAllocCount 1
                         } h
          in case payload of
            MemoUneval _ _ caps => dropListBounded bound caps released
            MemoForced v        => dropValBounded bound DropFull v released
            MemoEvaluating      => Right released
    Just (MemoLive (S k) payload) =>
      case dk of
        VDUniqueDeep => Left (FaultBadFreeCount (AddrMemo a) (S (S k)))
        VDFull =>
          Right ({ memos := setAssoc a (MemoLive k payload) h.memos
                 , rcOpsCount := S h.rcOpsCount
                 } h)
        VDUnshare =>
          Right ({ memos := setAssoc a (MemoLive k payload) h.memos
                 , rcOpsCount := S h.rcOpsCount
                 } h)
dropValueBounded bound dk (VHole ha) h =
  case dk of
    VDUnshare => Left (FaultUnshareOnUnique (AddrHole ha))
    VDFull =>
      case lookup ha h.holes of
        Nothing => Left (FaultMissingHole ha)
        Just HoleEmpty => Left (FaultPrematureHoleRead ha)
        Just HoleTaken => Left (FaultDoubleFree (AddrHole ha))
        Just (HoleFilled v) =>
          let h1 = { holes := setAssoc ha HoleTaken h.holes } h
          in dropValBounded bound DropFull v h1
    VDUniqueDeep =>
      case lookup ha h.holes of
        Nothing => Left (FaultMissingHole ha)
        Just HoleEmpty => Left (FaultPrematureHoleRead ha)
        Just HoleTaken => Left (FaultDoubleFree (AddrHole ha))
        Just (HoleFilled v) =>
          let h1 = { holes := setAssoc ha HoleTaken h.holes } h
          in dropValBounded bound DropFull v h1
dropValueBounded _ _ VUnit h        = Right h
dropValueBounded _ _ (VBool _) h    = Right h
dropValueBounded _ _ (VBits _ _ _) h = Right h
dropValueBounded _ _ (VF64 _) h     = Right h
dropValueBounded _ _ (VF32 _) h     = Right h
dropValueBounded _ _ (VF16 _) h     = Right h
dropValueBounded _ _ (VBF16 _) h    = Right h
dropValueBounded _ _ (VChar _) h    = Right h
dropValueBounded _ _ (VFin _ _) h   = Right h
dropValueBounded _ _ (VBig _) h     = Right h
dropValueBounded _ _ (VStr _) h     = Right h
dropValueBounded _ _ (VBuilder _) h = Right h
dropValueBounded _ _ (VAtom _ _) h  = Right h
dropValueBounded _ _ (VCaf _) h     = Right h

public export
dropVal : DropKind -> Val -> Heap -> Either MachineFault Heap
dropVal dk v h = dropValBounded (heapBound h) dk v h

||| `OpReuse`: overwrites a `CellToken` in place (0 allocs!) or allocates fresh on `NullToken`.
public export
reuseCell : Val -> Nat -> Nat -> List Val -> Heap -> Either MachineFault (Val, Heap)
reuseCell (VToken Nothing) sid cid fs h =
  let (a, h1) = allocCell sid cid fs h
  in Right (VCell a, h1)
reuseCell (VToken (Just a)) sid cid fs h =
  case lookup a h.cells of
    Nothing => Left (FaultMissingCell a)
    Just CellDead => Left (FaultUseAfterFree (AddrCell a))
    Just (CellToken _ _ _) =>
      Right (VCell a, { cells := setAssoc a (CellLive 0 sid cid fs) h.cells } h)
    Just (CellLive extra _ _ _) => Left (FaultBadFreeCount (AddrCell a) (S extra))
    Just (CellStatic _ _ _) => Left (FaultDropStaticCell a)
reuseCell _ _ _ _ _ = Left (FaultMismatch MismatchReuseNotToken)

-- Only the storage is held. Its old bytes are available for skipped
-- writes but never carry another credit for the children.
tokenPayload : CellAddr -> Heap -> Either MachineFault (CtorTag, List Val)
tokenPayload a h = case lookup a h.cells of
  Just (CellToken s c fs)     => Right (MkCtorTag s c, fs)
  Nothing                     => Left (FaultMissingCell a)
  Just CellDead               => Left (FaultUseAfterFree (AddrCell a))
  Just (CellLive extra _ _ _) => Left (FaultBadFreeCount (AddrCell a) (S extra))
  Just (CellStatic _ _ _)     => Left (FaultDropStaticCell a)

evalReset : ResetMode -> List Val -> Heap -> Either MachineFault (Val, Heap)
evalReset ReleaseFields [v] h = do
  (tok, held) <- resetCell v h
  case tok of
    VToken (Just a) => do
      (_, fs) <- tokenPayload a held
      map (tok,) (dropListBounded (heapBound held) fs held)
    _ => Right (tok, held)
-- The ownership checker proves slot coverage and provenance, including
-- projections passed through frames. All were demanded before detaching.
evalReset (TakeFields sid cid) (v :: _) h = do
  (tok@(VToken (Just a)), held) <- resetCell v h
    | _ => Left (FaultMismatch MismatchTakeFieldsUnique)
  (tag, _) <- tokenPayload a held
  unless (tag == MkCtorTag sid cid) (Left (FaultMismatch MismatchTakeFieldsCtor))
  Right (tok, held)
evalReset _ _ _ = Left (FaultMismatch MismatchResetArity)

-- A successful expansion consumes one initializer per clear bit before
-- the last hole across the 64 mask bits and preserves the entire suffix.
data Expanded : Nat -> Bits64 -> List Val -> List Val -> Type where
  Done   : Expanded Z m vs vs
  Suffix : Expanded k 0 vs vs
  Given  : (0 clear : (m .&. 1 == 0) = True) -> Expanded k (shiftR m 1) vs fs ->
           Expanded (S k) m (v :: vs) (v :: fs)
  Vacant : (0 hole : (m .&. 1 == 0) = False) -> Expanded k (shiftR m 1) vs fs ->
           Expanded (S k) m vs (VHole a :: fs)

record Fields (0 mask : Bits64) (0 inputs : List Val) where
  constructor Filled
  values : List Val
  heap : Heap
  0 aligned : Expanded 64 mask inputs values

expandConFields : (mask : Bits64) -> (vs : List Val) -> Heap -> Either MachineFault (Fields mask vs)
expandConFields mask vs hp = do
  (fs ** (hp1, ok)) <- expand 64 mask vs hp
  Right (Filled fs hp1 ok)
  where
    expand : (k : Nat) -> (m : Bits64) -> (vs : List Val) -> Heap ->
             Either MachineFault (fs : List Val ** (Heap, Expanded k m vs fs))
    expand Z     _ vs hp' = Right (vs ** (hp', Done))
    expand (S _) 0 vs hp' = Right (vs ** (hp', Suffix))
    expand (S k) m vs hp' with (m .&. 1 == 0) proof bit
      _ | False = do
        let (a, hp1) = allocHole hp'
        (fs ** (hp2, ok)) <- expand k (shiftR m 1) vs hp1
        Right (VHole a :: fs ** (hp2, Vacant bit ok))
      _ | True = case vs of
        [] => Left (FaultMismatch MismatchConHoleMissingInit)
        v :: rest => do
          (fs ** (hp1, ok)) <- expand k (shiftR m 1) rest hp'
          Right (v :: fs ** (hp1, Given bit ok))

-- Pure dual-host IEEE-754 binary64 <-> Double bit conversions

e1, e2, e4, e8, e16, e32, e64, e128, e256, e512 : Double
e1   = 2.0
e2   = e1 * e1
e4   = e2 * e2
e8   = e4 * e4
e16  = e8 * e8
e32  = e16 * e16
e64  = e32 * e32
e128 = e64 * e64
e256 = e128 * e128
e512 = e256 * e256

m1, m2, m4, m8, m16, m32, m64, m128, m256, m512 : Double
m1   = 0.5
m2   = m1 * m1
m4   = m2 * m2
m8   = m4 * m4
m16  = m8 * m8
m32  = m16 * m16
m64  = m32 * m32
m128 = m64 * m64
m256 = m128 * m128
m512 = m256 * m256

minNormalDouble : Double
minNormalDouble = m512 * (m256 * m128 * m64 * m32 * m16 * m8 * m4 * m2)

pow2_26, pow2_52 : Double
pow2_26 = e16 * e8 * e2
pow2_52 = pow2_26 * pow2_26

scaleDown : (Double, Int) -> Double -> Double -> Int -> (Double, Int)
scaleDown (v, e) thresh inv k = if v >= thresh then (v * inv, e + k) else (v, e)

scaleUp : (Double, Int) -> Double -> Double -> Int -> (Double, Int)
scaleUp (v, e) thresh mul k = if v < thresh then (v * mul, e - k) else (v, e)

int52ToBits64 : Double -> Bits64
int52ToBits64 d =
  let hiD = floor (d / pow2_26)
      loD = d - hiD * pow2_26
      hi : Bits64 = cast {to = Bits64} (the Int (cast hiD))
      lo : Bits64 = cast {to = Bits64} (the Int (cast loD))
  in shiftL hi 26 .|. lo

scalePow2 : Double -> Int -> Double
scalePow2 v e =
  if e >= 0 then
    let k : Bits64 = cast e
        v1 = if (k .&. 1)   /= 0 then v  * e1   else v
        v2 = if (k .&. 2)   /= 0 then v1 * e2   else v1
        v3 = if (k .&. 4)   /= 0 then v2 * e4   else v2
        v4 = if (k .&. 8)   /= 0 then v3 * e8   else v3
        v5 = if (k .&. 16)  /= 0 then v4 * e16  else v4
        v6 = if (k .&. 32)  /= 0 then v5 * e32  else v5
        v7 = if (k .&. 64)  /= 0 then v6 * e64  else v6
        v8 = if (k .&. 128) /= 0 then v7 * e128 else v7
        v9 = if (k .&. 256) /= 0 then v8 * e256 else v8
    in if (k .&. 512) /= 0 then v9 * e512 else v9
  else
    let k : Bits64 = cast (negate e)
        v1 = if (k .&. 512) /= 0 then v  * m512 else v
        v2 = if (k .&. 256) /= 0 then v1 * m256 else v1
        v3 = if (k .&. 128) /= 0 then v2 * m128 else v2
        v4 = if (k .&. 64)  /= 0 then v3 * m64  else v3
        v5 = if (k .&. 32)  /= 0 then v4 * m32  else v4
        v6 = if (k .&. 16)  /= 0 then v5 * m16  else v5
        v7 = if (k .&. 8)   /= 0 then v6 * m8   else v6
        v8 = if (k .&. 4)   /= 0 then v7 * m4   else v7
        v9 = if (k .&. 2)   /= 0 then v8 * m2   else v8
    in if (k .&. 1) /= 0 then v9 * m1 else v9

||| Pure bit-exact IEEE-754 binary64 encoding from `Double`.
public export
doubleToF64Bits : Double -> Bits64
doubleToF64Bits x =
  if x /= x then f64QuietNaNBits
  else if x == 0.0 then if (1.0 / x) < 0.0 then f64NegZeroBits else f64PosZeroBits
  else if (x - x) /= 0.0 then if x > 0.0 then f64PosInfBits else f64NegInfBits
  else
    let sign : Bits64 = if x < 0.0 then doubleSignBit else 0
        ax = abs x
    in if ax < minNormalDouble
         then
           let scaled = ((ax * e512) * e512) * (e32 * e16 * e2)
           in sign .|. int52ToBits64 scaled
         else
           let (norm, ex) =
                 if ax >= 1.0
                   then
                     let s1 = scaleDown (ax, 0) e512 m512 512
                         s2 = scaleDown s1 e256 m256 256
                         s3 = scaleDown s2 e128 m128 128
                         s4 = scaleDown s3 e64 m64 64
                         s5 = scaleDown s4 e32 m32 32
                         s6 = scaleDown s5 e16 m16 16
                         s7 = scaleDown s6 e8 m8 8
                         s8 = scaleDown s7 e4 m4 4
                         s9 = scaleDown s8 e2 m2 2
                     in scaleDown s9 e1 m1 1
                   else
                     let s1 = scaleUp (ax, 0) m512 e512 512
                         s2 = scaleUp s1 m256 e256 256
                         s3 = scaleUp s2 m128 e128 128
                         s4 = scaleUp s3 m64 e64 64
                         s5 = scaleUp s4 m32 e32 32
                         s6 = scaleUp s5 m16 e16 16
                         s7 = scaleUp s6 m8 e8 8
                         s8 = scaleUp s7 m4 e4 4
                         s9 = scaleUp s8 m2 e2 2
                         s10 = scaleUp s9 m1 e1 1
                     in scaleUp s10 1.0 e1 1
               be : Bits64 = cast {to = Bits64} (ex + 1023)
               mant = int52ToBits64 ((norm - 1.0) * pow2_52)
           in sign .|. shiftL be 52 .|. mant

||| Pure bit-exact IEEE-754 binary64 decoding to `Double`.
public export
f64BitsToDouble : Bits64 -> Double
f64BitsToDouble bits =
  let neg  = (bits .&. doubleSignBit) /= 0
      expB = shiftR (bits .&. doubleExpMask) 52
      frac = bits .&. 0x000FFFFFFFFFFFFF
  in if expB == 0x7FF
       then if frac /= 0
              then 0.0 / 0.0
              else if neg then (-1.0) / 0.0 else 1.0 / 0.0
       else if expB == 0 && frac == 0
              then if neg then (-1.0) * 0.0 else 0.0
       else
         let fracHi : Double = cast {to = Double} (shiftR frac 26)
             fracLo : Double = cast {to = Double} (frac .&. 0x3FFFFFF)
             mant52 : Double = fracHi * pow2_26 + fracLo
             mag : Double =
               if expB == 0
                 then ((mant52 * m512) * m512) * (m32 * m16 * m2)
                 else scalePow2 (1.0 + mant52 / pow2_52) (cast expB - 1023)
         in if neg then negate mag else mag

isNaNF64Bits : Bits64 -> Bool
isNaNF64Bits b = (b .&. doubleMagMask) > doubleExpMask

f64UnOp : (Double -> Double) -> Bits64 -> Bits64
f64UnOp f a = doubleToF64Bits (f (f64BitsToDouble a))

f64BinOp : (Double -> Double -> Double) -> Bits64 -> Bits64 -> Bits64
f64BinOp f a b = doubleToF64Bits (f (f64BitsToDouble a) (f64BitsToDouble b))

f64MinBits : Bits64 -> Bits64 -> Bits64
f64MinBits a b =
  if isNaNF64Bits a then b
  else if isNaNF64Bits b then a
  else let da = f64BitsToDouble a
           db = f64BitsToDouble b
       in if da == 0.0 && db == 0.0
            then if a == f64NegZeroBits || b == f64NegZeroBits then f64NegZeroBits else f64PosZeroBits
            else if da <= db then a else b

f64MaxBits : Bits64 -> Bits64 -> Bits64
f64MaxBits a b =
  if isNaNF64Bits a then b
  else if isNaNF64Bits b then a
  else let da = f64BitsToDouble a
           db = f64BitsToDouble b
       in if da == 0.0 && db == 0.0
            then if a == f64PosZeroBits || b == f64PosZeroBits then f64PosZeroBits else f64NegZeroBits
            else if da >= db then a else b

evalReuse : CtorTag -> ReusePlan -> Val -> List Val -> Heap -> Either MachineFault (Val, Heap)
evalReuse tag plan tok fs h = do
  let mask = reuseMask plan
      holes = reuseHoleMask plan
  Filled expanded h1 _ <- expandConFields holes fs h
  fields : List Val <- case tok of
    VToken Nothing => do
      when (needsToken plan) (Left (FaultMismatch MismatchReuseNeedsToken))
      Right expanded
    VToken (Just a) => do
      (oldTag, old) <- tokenPayload a h1
      when (mask /= 0 || keepsTag plan) $
        unless (oldTag == tag && length old == length expanded)
          (Left (FaultMismatch MismatchReuseCtor))
      merge mask old expanded
    _ => Left (FaultMismatch MismatchReuseNotToken)
  case fields of
    [] => map (VAtom tag.sumId tag.ctorId,) (dropVal DropMaybeToken tok h1)
    _ => reuseCell tok tag.sumId tag.ctorId fields h1
  where
    merge : Bits64 -> List Val -> List Val -> Either MachineFault (List Val)
    merge 0 _ xs = Right xs
    merge bits (prev :: old) (v :: vs) =
      map ((if (bits .&. 1) == 0 then v else prev) ::) (merge (shiftR bits 1) old vs)
    merge _ _ _ = Left (FaultMismatch MismatchReuseMask)

-- Exact pure ALU, Cast, Guard, and External Runtime evaluation

switchValue : Val -> Maybe Integer
switchValue (VBits w s word) = Just (interpWord w s word)
switchValue (VBool b) = Just (if b then 1 else 0)
switchValue (VChar c) = Just (cast (ord c))
switchValue (VFin _ v) = Just (cast v)
switchValue _ = Nothing

public export
constToVal : ConstVal -> Val
constToVal CUnit           = VUnit
constToVal (CBool b)       = VBool b
constToVal (CBits w s n)   = mkVBits w s n
constToVal (CF64 bits)     = VF64 bits
constToVal (CChar c)       = VChar c
constToVal (CBig n)        = VBig n
constToVal (CStr s)        = VStr s
constToVal (CAtom sid cid) = VAtom sid cid
constToVal (CFin b v)      = VFin b v

-- A literal is one scalar operand, never a borrowed cell or a token.
public export
literal : Val -> Maybe ConstVal
literal (VBits w s word) = Just (CBits w s (rawBits word))
literal (VBool b) = Just (CBool b)
literal (VChar c) = Just (CChar c)
literal (VFin b v) = Just (CFin b v)
literal (VBig n) = Just (CBig n)
literal (VF64 b) = Just (CF64 b)
literal _ = Nothing

public export
0 literalOfConst : (c : ConstVal) ->
  literal (constToVal c) =
    case c of
      CBits w s n => Just (CBits w s (maskBits w n))
      CBool b     => Just (CBool b)
      CChar ch    => Just (CChar ch)
      CFin b v    => Just (CFin b v)
      CBig n      => Just (CBig n)
      CF64 b      => Just (CF64 b)
      CUnit       => Nothing
      CStr _      => Nothing
      CAtom _ _   => Nothing
literalOfConst (CBits w s n) = cong (\r => Just (CBits w s r)) (rawBitsOfWord w n)
literalOfConst (CBool _)     = Refl
literalOfConst (CChar _)     = Refl
literalOfConst (CFin _ _)    = Refl
literalOfConst (CBig _)      = Refl
literalOfConst (CF64 _)      = Refl
literalOfConst CUnit         = Refl
literalOfConst (CStr _)      = Refl
literalOfConst (CAtom _ _)   = Refl

public export
literalAlu : AluOp -> List Val -> Maybe ConstVal
literalAlu op vs = traverse literal vs >>= evalAluConst op

aluFault : AluOp -> List Val -> MachineFault
aluFault op [_, VBits _ _ b] =
  if aluRequiresNonZero op && rawBits b == 0
    then FaultMismatch (MismatchAluDivZero op)
    else FaultMismatch (MismatchAluOperands op)
aluFault op _ = FaultMismatch (MismatchAluOperands op)

evalLut4 : {wIdx : Width} -> (wTbl, wDst : Width) -> Signedness -> BitsWord wIdx -> BitsWord wTbl -> Either MachineFault Val
evalLut4 wTbl wDst sDst idx tbl =
  let sh = (rawBits idx `mod` 16) * 4
  in Right (mkVBits wDst sDst (bitShr wTbl Unsigned (rawBits tbl) sh))

evalAluExtra : AluOp -> List Val -> Either MachineFault Val
evalAluExtra AluSqrt  [VF64 a] = Right (VF64 (f64UnOp sqrt a))
evalAluExtra AluSin   [VF64 a] = Right (VF64 (f64UnOp sin a))
evalAluExtra AluCos   [VF64 a] = Right (VF64 (f64UnOp cos a))
evalAluExtra AluTan   [VF64 a] = Right (VF64 (f64UnOp tan a))
evalAluExtra AluASin  [VF64 a] = Right (VF64 (f64UnOp asin a))
evalAluExtra AluACos  [VF64 a] = Right (VF64 (f64UnOp acos a))
evalAluExtra AluATan  [VF64 a] = Right (VF64 (f64UnOp atan a))
evalAluExtra AluExp   [VF64 a] = Right (VF64 (f64UnOp exp a))
evalAluExtra AluLog   [VF64 a] = Right (VF64 (f64UnOp log a))
evalAluExtra AluFloor [VF64 a] = Right (VF64 (f64UnOp floor a))
evalAluExtra AluCeil  [VF64 a] = Right (VF64 (f64UnOp ceiling a))
evalAluExtra AluRecip [VF64 a] = Right (VF64 (f64UnOp (1.0 /) a))
evalAluExtra AluExp2  [VF64 a] = Right (VF64 (f64UnOp (pow 2.0) a))
evalAluExtra AluLog2  [VF64 a] = Right (VF64 (f64UnOp (\x => log x / log 2.0) a))
evalAluExtra AluRsqrt [VF64 a] = Right (VF64 (f64UnOp (\x => 1.0 / sqrt x) a))
evalAluExtra AluFAdd  [VF64 a, VF64 b] = Right (VF64 (f64BinOp (+) a b))
evalAluExtra AluFSub  [VF64 a, VF64 b] = Right (VF64 (f64BinOp (-) a b))
evalAluExtra AluFMul  [VF64 a, VF64 b] = Right (VF64 (f64BinOp (*) a b))
evalAluExtra AluFDiv  [VF64 a, VF64 b] = Right (VF64 (f64BinOp (/) a b))
evalAluExtra AluFPow  [VF64 a, VF64 b] = Right (VF64 (f64BinOp pow a b))
evalAluExtra AluFLt   [VF64 a, VF64 b] =
  Right (VBool (not (isNaNF64Bits a || isNaNF64Bits b) && f64BitsToDouble a < f64BitsToDouble b))
evalAluExtra AluFLe   [VF64 a, VF64 b] =
  Right (VBool (not (isNaNF64Bits a || isNaNF64Bits b) && f64BitsToDouble a <= f64BitsToDouble b))
evalAluExtra AluMin   [VF64 a, VF64 b] = Right (VF64 (f64MinBits a b))
evalAluExtra AluMax   [VF64 a, VF64 b] = Right (VF64 (f64MaxBits a b))
evalAluExtra AluFma   [VF64 a, VF64 b, VF64 c] =
  Right (VF64 (doubleToF64Bits (f64BitsToDouble a * f64BitsToDouble b + f64BitsToDouble c)))
evalAluExtra AluLut4 [VBits wIdx _ idx, VBits wTbl sTbl tbl] =
  if widthBits wIdx <= widthBits wTbl
    then evalLut4 wTbl wTbl sTbl idx tbl
    else Left (FaultMismatch (MismatchAluOperands AluLut4))
evalAluExtra op vs = Left (aluFault op vs)

public export
evalAlu : AluOp -> List Val -> Either MachineFault Val
evalAlu op vs = case literalAlu op vs of
  Just c => Right (constToVal c)
  Nothing => evalAluExtra op vs

evalAluWithTy : AluOp -> Ty -> List Val -> Either MachineFault Val
evalAluWithTy AluLut4 (TInt wDst sDst) [VBits wIdx _ idx, VBits wTbl _ tbl] =
  if widthBits wIdx <= widthBits wTbl && widthBits wDst <= widthBits wTbl
    then evalLut4 wTbl wDst sDst idx tbl
    else Left (FaultMismatch (MismatchAluOperands AluLut4))
evalAluWithTy op _ vs = evalAlu op vs

-- Storage moves the exact payload, including signed zeros and NaN bits.
scalarStorage : Ty -> Maybe (Width, Integer -> Val)
scalarStorage (TInt w s) = Just (w, mkVBits w s)
scalarStorage TBool = Just (W8, \x => VBool (x `mod` 2 == 1))
scalarStorage TF64 = Just (W64, VF64 . cast)
scalarStorage TF32 = Just (W32, VF32 . cast)
scalarStorage TF16 = Just (W16, VF16 . cast)
scalarStorage TBF16 = Just (W16, VBF16 . cast)
scalarStorage _ = Nothing

scalarBits : Val -> Maybe (Ty, Integer)
scalarBits (VBits w s word) = Just (TInt w s, rawBits word)
scalarBits (VBool b) = Just (TBool, if b then 1 else 0)
scalarBits (VF64 x) = Just (TF64, cast x)
scalarBits (VF32 x) = Just (TF32, cast x)
scalarBits (VF16 x) = Just (TF16, cast x)
scalarBits (VBF16 x) = Just (TBF16, cast x)
scalarBits _ = Nothing

public export
literalCast : CastOp -> Ty -> Val -> Maybe ConstVal
literalCast op dst v = do
  c <- literal v
  if castTypesOk op (constTy c) dst then evalCastConst op dst c else Nothing

-- Storage-only floating formats and runtime float/int conversions.
evalCastExtra : CastOp -> Ty -> Val -> Either MachineFault Val
evalCastExtra CastBitcast dst v = case (scalarBits v, scalarStorage dst) of
  (Just (src, raw), Just (_, decode)) =>
    if castTypesOk CastBitcast src dst then Right (decode raw)
    else Left (FaultMismatch MismatchBitcastWidth)
  _ => Left (FaultMismatch MismatchBitcastScalar)
evalCastExtra CastSIToFP TF64 (VBits w Signed word) =
  Right (VF64 (doubleToF64Bits (cast (toSignedWord w word))))
evalCastExtra CastUIToFP TF64 (VBits _ Unsigned word) =
  Right (VF64 (doubleToF64Bits (cast (rawBits word))))
evalCastExtra CastFPToSI (TInt _ Signed) (VF64 b) =
  if not (isFiniteF64Bits b)
    then Left (FaultMismatch (MismatchCastNonFinite CastFPToSI))
    else Left (FaultMismatch (MismatchCastOperands CastFPToSI))
evalCastExtra CastFPToUI (TInt _ Unsigned) (VF64 b) =
  if not (isFiniteF64Bits b)
    then Left (FaultMismatch (MismatchCastNonFinite CastFPToUI))
    else Left (FaultMismatch (MismatchCastOperands CastFPToUI))
evalCastExtra op _ _ = Left (FaultMismatch (MismatchCastOperands op))

public export
evalCast : CastOp -> Ty -> Val -> Either MachineFault Val
evalCast op dst v = case literalCast op dst v of
  Just c => Right (constToVal c)
  Nothing => evalCastExtra op dst v

||| Exhaustive guard condition check over `GuardKind` (zero unsound `_ = True`).
public export
checkGuardVal : GuardKind -> List Val -> Either MachineFault Bool
checkGuardVal GuardNonZero [VBits _ _ word] = Right (rawBits word /= 0)
checkGuardVal GuardInBounds [VBits W64 Signed i, VBits W64 Signed len] =
  let si = toSignedWord W64 i
      sl = toSignedWord W64 len
  in Right (si >= 0 && si < sl)
checkGuardVal GuardInRange [VBits W64 Signed off, VBits W64 Signed cnt, VBits W64 Signed sz] =
  let so = toSignedWord W64 off
      sc = toSignedWord W64 cnt
      ss = toSignedWord W64 sz
  in Right (so >= 0 && sc >= 0 && so <= ss && sc <= ss - so)
checkGuardVal GuardNonEmpty [VStr s] = Right (s /= "")
checkGuardVal GuardFinite [VF64 bits] = Right (isFiniteF64Bits bits)
checkGuardVal GuardFitsByte [VBits W64 Signed x] =
  let sx = toSignedWord W64 x
  in Right (sx >= 0 && sx < 256)
checkGuardVal GuardTag [VBits W32 Unsigned actual, VBits W32 Unsigned expected] =
  Right (actual == expected)
checkGuardVal gk _ = Left (FaultMismatch (MismatchGuardOperands gk))

||| Result of running a UOp function on the checked reference oracle.
public export
data EvalOutcome
  = OutReturned Val Heap
  | OutExited Int Heap
  | OutCrashed CrashCause Loc Heap
  | OutFault MachineFault Heap

||| Abnormal activation stop (makes `Left (OutReturned ...)` unrepresentable).
data EvalStop
  = StopExited Int Heap
  | StopCrashed CrashCause Loc Heap
  | StopFault MachineFault Heap

stopToOutcome : EvalStop -> EvalOutcome
stopToOutcome (StopExited code h) = OutExited code h
stopToOutcome (StopCrashed c l h) = OutCrashed c l h
stopToOutcome (StopFault f h)     = OutFault f h

reportCrash : CrashPayload Val -> Loc -> Heap -> EvalStop
reportCrash (BareCrash cause) loc h =
  StopCrashed cause loc ({ traceRev := EvCrash cause loc :: h.traceRev } h)
reportCrash (UserMessage (VStr msg)) loc h =
  StopCrashed CrashUserMessage loc ({ traceRev := EvCrashMsg loc msg :: h.traceRev } h)
reportCrash (UserMessage _) _ h = StopFault (FaultMismatch MismatchCrashOperand) h
reportCrash (ExitStatus (VBits W64 Signed word)) loc h =
  let code = toSignedWord W64 word
  in StopCrashed CrashExitStatusOutOfRange loc ({ traceRev := EvCrashExit loc code :: h.traceRev } h)
reportCrash (ExitStatus _) _ h = StopFault (FaultMismatch MismatchCrashOperand) h

||| Builtin runtime dispatch: splits by symbol first so wrong arity/operand types
||| fault with `MismatchExtOperands`, distinct from `FaultUnimplementedExt`.
evalExtSym : BuiltinSym -> List Val -> Heap -> Either MachineFault (Either Int (Val, Heap))
evalExtSym SymIoPutStr vs h = case vs of
  [VStr s] => Right (Right (VUnit, { traceRev := EvStdout s :: h.traceRev } h))
  _ => Left (FaultMismatch (MismatchExtOperands SymIoPutStr))
evalExtSym SymIoPutChar vs h = case vs of
  [VChar c] => Right (Right (VUnit, { traceRev := EvStdout (pack [c]) :: h.traceRev } h))
  _ => Left (FaultMismatch (MismatchExtOperands SymIoPutChar))
evalExtSym SymIoPutS vs h = case vs of
  [VBits W64 Signed n] => Right (Right (VUnit, { traceRev := EvStdout (show (toSignedWord W64 n)) :: h.traceRev } h))
  _ => Left (FaultMismatch (MismatchExtOperands SymIoPutS))
evalExtSym SymIoPutU vs h = case vs of
  [VBits W64 Unsigned n] => Right (Right (VUnit, { traceRev := EvStdout (show (rawBits n)) :: h.traceRev } h))
  _ => Left (FaultMismatch (MismatchExtOperands SymIoPutU))
evalExtSym SymIoPutF64 vs h = case vs of
  [VF64 bits] => Right (Right (VUnit, { traceRev := EvStdout (show (f64BitsToDouble bits)) :: h.traceRev } h))
  _ => Left (FaultMismatch (MismatchExtOperands SymIoPutF64))
evalExtSym SymIoPutBig vs h = case vs of
  [VBig n] => Right (Right (VUnit, { traceRev := EvStdout (show n) :: h.traceRev } h))
  _ => Left (FaultMismatch (MismatchExtOperands SymIoPutBig))
evalExtSym SymExit vs _ = case vs of
  [VBits W8 Unsigned n] => Right (Left (cast (rawBits n)))
  _ => Left (FaultMismatch (MismatchExtOperands SymExit))
evalExtSym SymStrFreeze vs h = case vs of
  [VBuilder s] => Right (Right (VStr s, h))
  _ => Left (FaultMismatch (MismatchExtOperands SymStrFreeze))
evalExtSym SymStrConcat ps h = do
  parts <- traverse (\case VStr s => Right s; _ => Left (FaultMismatch (MismatchExtOperands SymStrConcat))) ps
  Right (Right (VStr (concat parts), h))
evalExtSym SymStrPutS vs h = case vs of
  [VBuilder b, VStr s] => Right (Right (VBuilder (b ++ s), h))
  _ => Left (FaultMismatch (MismatchExtOperands SymStrPutS))
evalExtSym SymStrPutC vs h = case vs of
  [VBuilder b, VChar c] => Right (Right (VBuilder (b ++ pack [c]), h))
  _ => Left (FaultMismatch (MismatchExtOperands SymStrPutC))
evalExtSym SymStrPutI vs h = case vs of
  [VBuilder b, VBits W64 Signed n] => Right (Right (VBuilder (b ++ show (toSignedWord W64 n)), h))
  _ => Left (FaultMismatch (MismatchExtOperands SymStrPutI))
evalExtSym SymStrPutU vs h = case vs of
  [VBuilder b, VBits W64 Unsigned n] => Right (Right (VBuilder (b ++ show (rawBits n)), h))
  _ => Left (FaultMismatch (MismatchExtOperands SymStrPutU))
evalExtSym SymStrPutD vs h = case vs of
  [VBuilder b, VF64 bits] => Right (Right (VBuilder (b ++ show (f64BitsToDouble bits)), h))
  _ => Left (FaultMismatch (MismatchExtOperands SymStrPutD))
evalExtSym SymStrPutB vs h = case vs of
  [VBuilder b, VBig n] => Right (Right (VBuilder (b ++ show n), h))
  _ => Left (FaultMismatch (MismatchExtOperands SymStrPutB))
evalExtSym SymStrLength vs h = case vs of
  [VStr s] => Right (Right (mkVBits W64 Signed (cast (length s)), h))
  _ => Left (FaultMismatch (MismatchExtOperands SymStrLength))
evalExtSym SymStrBytesLength vs h = case vs of
  [VStr s] => Right (Right (mkVBits W64 Signed (cast (utf8ByteLength s)), h))
  _ => Left (FaultMismatch (MismatchExtOperands SymStrBytesLength))
evalExtSym SymStrScalarBytes vs h = case vs of
  [VChar c] => Right (Right (mkVBits W64 Signed (cast (utf8ScalarBytes c)), h))
  _ => Left (FaultMismatch (MismatchExtOperands SymStrScalarBytes))
evalExtSym SymStrCmp vs h = case vs of
  [VStr a, VStr b] =>
    let r : Integer = if a < b then -1 else if a > b then 1 else 0
    in Right (Right (mkVBits W32 Signed r, h))
  _ => Left (FaultMismatch (MismatchExtOperands SymStrCmp))
evalExtSym SymBigAdd vs h = case vs of
  [VBig a, VBig b] => Right (Right (VBig (a + b), h))
  _ => Left (FaultMismatch (MismatchExtOperands SymBigAdd))
evalExtSym SymBigSub vs h = case vs of
  [VBig a, VBig b] => Right (Right (VBig (a - b), h))
  _ => Left (FaultMismatch (MismatchExtOperands SymBigSub))
evalExtSym SymBigMul vs h = case vs of
  [VBig a, VBig b] => Right (Right (VBig (a * b), h))
  _ => Left (FaultMismatch (MismatchExtOperands SymBigMul))
evalExtSym SymBigNeg vs h = case vs of
  [VBig a] => Right (Right (VBig (negate a), h))
  _ => Left (FaultMismatch (MismatchExtOperands SymBigNeg))
evalExtSym SymBigPred vs h = case vs of
  [VBig a] => Right (Right (VBig (if a > 0 then a - 1 else 0), h))
  _ => Left (FaultMismatch (MismatchExtOperands SymBigPred))
evalExtSym SymBigCmp vs h = case vs of
  [VBig a, VBig b] =>
    let r : Integer = if a < b then -1 else if a > b then 1 else 0
    in Right (Right (mkVBits W32 Signed r, h))
  _ => Left (FaultMismatch (MismatchExtOperands SymBigCmp))
evalExtSym SymNatFromBig vs h = case vs of
  [VBig a] => Right (Right (VBig (if a < 0 then 0 else a), h))
  _ => Left (FaultMismatch (MismatchExtOperands SymNatFromBig))
evalExtSym SymBigFromIntS vs h = case vs of
  [VBits W64 Signed a] => Right (Right (VBig (toSignedWord W64 a), h))
  _ => Left (FaultMismatch (MismatchExtOperands SymBigFromIntS))
evalExtSym SymBigFromIntU vs h = case vs of
  [VBits W64 Unsigned a] => Right (Right (VBig (rawBits a), h))
  _ => Left (FaultMismatch (MismatchExtOperands SymBigFromIntU))
evalExtSym SymBigToInt vs h = case vs of
  [VBig a] => Right (Right (mkVBits W64 Signed a, h))
  _ => Left (FaultMismatch (MismatchExtOperands SymBigToInt))
evalExtSym s _ _ = Left (FaultUnimplementedExt (BuiltinCall s))

evalExt : External -> List Val -> Heap -> Either MachineFault (Either Int (Val, Heap))
evalExt (BuiltinCall s) vs h = evalExtSym s vs h
evalExt ext@(RustCall _) _ _ = Left (FaultUnimplementedExt ext)

public export
evalAcOp : AcOp -> Val -> Val -> Either MachineFault Val
evalAcOp op (VBits w1 s1 a) (VBits w2 s2 b) =
  case (decEqWidth w1 w2, decEqSignedness s1 s2) of
    (Yes Refl, Yes Refl) =>
      let ra = rawBits a
          rb = rawBits b
      in Right $ case op of
        AcAdd => mkVBits w1 s1 (bitAdd w1 ra rb)
        AcMul => mkVBits w1 s1 (bitMul w1 ra rb)
        AcMin => mkVBits w1 s1 (bitMin w1 s1 ra rb)
        AcMax => mkVBits w1 s1 (bitMax w1 s1 ra rb)
        AcAnd => mkVBits w1 s1 (bitAnd w1 ra rb)
        AcOr  => mkVBits w1 s1 (bitOr  w1 ra rb)
        AcXor => mkVBits w1 s1 (bitXor w1 ra rb)
    _ => Left (FaultMismatch (MismatchAcOp op))
evalAcOp AcAnd (VBool a) (VBool b) = Right (VBool (a && b))
evalAcOp AcOr  (VBool a) (VBool b) = Right (VBool (a || b))
evalAcOp AcXor (VBool a) (VBool b) = Right (VBool (a /= b))
evalAcOp AcAdd (VF64 a)  (VF64 b)  = Right (VF64 (f64BinOp (+) a b))
evalAcOp AcMul (VF64 a)  (VF64 b)  = Right (VF64 (f64BinOp (*) a b))
evalAcOp AcMin (VF64 a)  (VF64 b)  = Right (VF64 (f64MinBits a b))
evalAcOp AcMax (VF64 a)  (VF64 b)  = Right (VF64 (f64MaxBits a b))
evalAcOp op _ _ = Left (FaultMismatch (MismatchAcOp op))

liveSlots : ArrAddr -> Heap -> Either MachineFault (Nat, List ArraySlot)
liveSlots a h = case lookup a h.arrays of
  Just (ArrLive extra slots) => Right (extra, slots)
  Just ArrDead => Left (FaultUseAfterFree (AddrArr a))
  Nothing => Left (FaultMissingArr a)

readArraySlot : ArrAddr -> Integer -> Heap -> Either MachineFault Val
readArraySlot a si h = do
  (_, slots) <- liveSlots a h
  when (si < 0) (Left (FaultOutOfBounds a si))
  case listGet (cast si) slots of
    Just (SlotVal v) => Right v
    Just SlotVacated => Left (FaultVacatedSlotRead a (cast si))
    Nothing => Left (FaultOutOfBounds a si)

asIndex : Val -> Either MachineFault Integer
asIndex (VBits W64 Signed word) = Right (toSignedWord W64 word)
asIndex _ = Left (FaultMismatch MismatchExpectedIndex)

-- SlotVacated denotes the temporary transfer in an update. No allocator
-- publishes a vacated slot, even for an unsupported machine scalar.
zeroElement : Ty -> Either MachineFault Val
zeroElement TBuffer = Right (mkVBits W8 Unsigned 0)
zeroElement (TLArray _ TUnit) = Right VUnit
zeroElement (TLArray _ TChar) = Right (VChar (chr 0))
zeroElement (TLArray _ (TFin b)) = Right (VFin b 0)
zeroElement (TLArray _ t) = case scalarStorage t of
  Just (_, decode) => Right (decode 0)
  Nothing => Left (FaultMismatch (MismatchZeroElement t))
zeroElement t = Left (FaultMismatch (MismatchInvalidAlloc t))

slotAccess : ArrAddr -> Integer -> BufferAccess Val -> Heap -> Either MachineFault (Val, Heap)
slotAccess a i access h =
  if i < 0 then Left (FaultOutOfBounds a i)
  else case access.action of
    ReadCell => map (, h) (readArraySlot a i h)
    WriteCell val => do
      -- Retain even on self-assignment. Only exchange moves the old owner out.
      let managed = isManagedTy access.elementTy
      held <- if managed then dupVal val h else Right h
      (extra, slots) <- liveSlots a held
      Just updated <- pure (listSet (cast i) (SlotVal val) slots)
        | Nothing => Left (FaultOutOfBounds a i)
      let stored = { arrays := setAssoc a (ArrLive extra updated) held.arrays } held
      case (if managed then listGet (cast i) slots else Nothing) of
        Just (SlotVal old) => map (VUnit,) (dropVal DropFull old stored)
        _ => Right (VUnit, stored)
    ExchangeCell _ _ val => exchangeSlot h a (cast i) val

-- The byte span is validated as a whole before replacing any of it.
-- Byte zero always holds the low bits, even at an unaligned address.
byteAccess : ArrAddr -> Integer -> Ty -> BufferAction Val -> Heap -> Either MachineFault (Val, Heap)
byteAccess a i t action h = do
  Just (w, decode) <- pure (scalarStorage t)
    | Nothing => Left (FaultMismatch (MismatchBufferScalar t))
  let byteCount = widthBits w `div` 8
  (extra, slots) <- liveSlots a h
  when (i < 0) (Left (FaultOutOfBounds a i))
  let (before, rest) = splitAt (cast i) slots
  let (bytes, after) = splitAt byteCount rest
  unless (length bytes == byteCount) (Left (FaultOutOfBounds a i))
  case action of
    ReadCell => do
      raw <- readLE bytes
      Right (decode raw, h)
    WriteCell v => do
      Just (ty, raw) <- pure (scalarBits v)
        | Nothing => Left (FaultMismatch MismatchBufferPayload)
      unless (ty == t) (Left (FaultMismatch MismatchBufferPayloadTy))
      let updated = before ++ writeLE w raw ++ after
      Right (VUnit, { arrays := setAssoc a (ArrLive extra updated) h.arrays } h)
    ExchangeCell _ _ _ => Left (FaultMismatch MismatchByteExchange)
  where
    readLE : List ArraySlot -> Either MachineFault Integer
    readLE [] = Right 0
    readLE (SlotVal (VBits W8 Unsigned word) :: xs) = do
      high <- readLE xs
      Right (rawBits word + 256 * high)
    readLE _ = Left (FaultMismatch MismatchByteStorage)

    writeByte : Integer -> ArraySlot
    writeByte x = SlotVal (mkVBits W8 Unsigned x)

    writeLE : Width -> Integer -> List ArraySlot
    writeLE W8  x = [writeByte x]
    writeLE W16 x = [writeByte x, writeByte (x `div` 256)]
    writeLE W32 x = [writeByte x, writeByte (x `div` 256), writeByte (x `div` 65536), writeByte (x `div` 16777216)]
    writeLE W64 x =
      let lo = x `mod` 4294967296
          hi = x `div` 4294967296
      in [writeByte lo, writeByte (lo `div` 256), writeByte (lo `div` 65536), writeByte (lo `div` 16777216),
          writeByte hi, writeByte (hi `div` 256), writeByte (hi `div` 65536), writeByte (hi `div` 16777216)]

evalAccess : BufferAccess Val -> Heap -> Either MachineFault (Val, Heap)
evalAccess access h = case access.address of
  ExtentOf (VArray a LinearStorage) => do
    (_, slots) <- liveSlots a h
    Right (mkVBits W64 Signed (cast (length slots)), h)
  ExtentOf _ => Left (FaultMismatch MismatchLinearStorage)
  RefCell (VArray a LinearStorage) => slotAccess a 0 access h
  RefCell (VCaf a) => slotAccess a 0 access h
  RefCell _ => Left (FaultMismatch MismatchLinearStorage)
  LinearSlot (VArray a LinearStorage) idx => indexed a idx
  LinearSlot _ _ => Left (FaultMismatch MismatchLinearStorage)
  IOSlot (VArray a LinearStorage) idx => indexed a idx
  IOSlot _ _ => Left (FaultMismatch MismatchLinearStorage)
  ByteOffset (VArray a LinearStorage) idx => do
    i <- asIndex idx
    byteAccess a i access.elementTy access.action h
  ByteOffset _ _ => Left (FaultMismatch MismatchLinearStorage)
  where
    indexed : ArrAddr -> Val -> Either MachineFault (Val, Heap)
    indexed a idx = do
      i <- asIndex idx
      slotAccess a i access h

denseShape : List Integer -> ArrayLayout
denseShape es = Strided 0 (snd (foldl step (1, []) (reverse es)))
  where
    step : (Integer, List (Integer, Integer)) -> Integer -> (Integer, List (Integer, Integer))
    step (stride, axes) extent = (stride * extent, (extent, stride) :: axes)

evalArrayIndexVal : Val -> List Val -> Heap -> Either MachineFault Val
evalArrayIndexVal (VArray a LinearStorage) [i] h = do
  idx <- asIndex i
  readArraySlot a idx h
evalArrayIndexVal (VArray a (Strided off axes)) indices h = do
  lin <- locate off axes indices
  readArraySlot a lin h
  where
    locate : Integer -> List (Integer, Integer) -> List Val -> Either MachineFault Integer
    locate acc [] [] = Right acc
    locate acc ((e, stride) :: ds) (v :: vs) = do
      i <- asIndex v
      if i < 0 || i >= e then Left (FaultOutOfBounds a i) else locate (acc + i * stride) ds vs
    locate _ _ _ = Left (FaultMismatch MismatchArrayIndexRank)
evalArrayIndexVal _ _ _ = Left (FaultMismatch MismatchArrayIndexTarget)

evalArrayViewVal : Val -> Val -> List Val -> List Val -> Either MachineFault Val
evalArrayViewVal (VArray a layout) start extVs strVs = do
  offset <- asIndex start
  exts <- traverse asIndex extVs
  strides <- traverse asIndex strVs
  unless (length exts == length strides) (Left (FaultMismatch MismatchArrayViewAxes))
  let origin = case layout of LinearStorage => 0; Strided off _ => off
  Right (VArray a (Strided (origin + offset) (zip exts strides)))
evalArrayViewVal _ _ _ _ = Left (FaultMismatch MismatchArrayViewTarget)

evalTagVal : Val -> Heap -> Either MachineFault Val
evalTagVal (VAtom _ cid) _ = Right (mkVBits W32 Unsigned (cast cid))
evalTagVal (VCell a) h =
  case lookup a h.cells of
    Just (CellLive _ _ cid _) => Right (mkVBits W32 Unsigned (cast cid))
    Just (CellStatic _ cid _) => Right (mkVBits W32 Unsigned (cast cid))
    Just CellDead => Left (FaultUseAfterFree (AddrCell a))
    Just (CellToken _ _ _) => Left (FaultUseAfterFree (AddrCell a))
    Nothing => Left (FaultMissingCell a)
evalTagVal _ _ = Left (FaultMismatch MismatchTagTarget)

evalFieldVal : Nat -> Val -> Heap -> Either MachineFault Val
evalFieldVal idx (VCell a) h =
  case lookup a h.cells of
    Just (CellLive _ _ _ fs) =>
      case listGet idx fs of
        Just (VHole ha) => peekHole ha h
        Just fv         => Right fv
        Nothing         => Left (FaultFieldOutOfBounds a idx)
    Just (CellStatic _ _ fs) =>
      case listGet idx fs of
        Just fv => Right fv
        Nothing => Left (FaultFieldOutOfBounds a idx)
    Just CellDead => Left (FaultUseAfterFree (AddrCell a))
    Just (CellToken _ _ _) => Left (FaultUseAfterFree (AddrCell a))
    Nothing => Left (FaultMissingCell a)
evalFieldVal _ _ _ = Left (FaultMismatch MismatchFieldTarget)

frameTop : List EvalFrame -> Integer
frameTop [] = 0
frameTop (f :: _) = f.endByte

-- A tag can be read at top minus one word or written at base plus offset.
frameField : Integer -> FrameOff -> List EvalFrame -> Either MachineFault (EvalFrame, List EvalFrame, FrameOff)
frameField _ _ [] = Left FaultFrameUnderflow
frameField ptr off@(MkFrameOff rawOff) (f :: rest) =
  let addr = ptr + cast rawOff
      base = frameTop rest
  in if addr >= base && addr < f.endByte
       then Right (f, rest, MkFrameOff (cast (addr - base)))
       else Left (FaultFrameOutOfBounds off)

evalFrameOp : FrameKind -> Nat -> Ty -> List Val -> Heap -> Either MachineFault (Val, Heap)
evalFrameOp fk n ty vs h = do
  Just op <- pure (frameAccess address fk n ty vs)
    | Nothing => Left (FaultMismatch (MismatchFrameOperands fk))
  case op of
    FrameEnter bytes =>
      let base = frameTop h.frames
          fresh = MkEvalFrame (base + cast bytes) []
      in Right (mkVBits W64 Signed base, { frames := fresh :: h.frames } h)
    FrameCursor => Right (mkVBits W64 Signed (frameTop h.frames), h)
    FrameLeave bytes => case h.frames of
      [] => Left FaultFrameUnderflow
      f :: rest => if f.endByte == frameTop rest + cast bytes
                     then Right (VUnit, { frames := rest } h)
                     else Left (FaultMismatch MismatchFramePopSize)
    FrameRead ptr off => do
      (f, _, slot) <- frameField ptr (MkFrameOff off) h.frames
      Just v <- pure (lookup slot f.fields) | Nothing => Left (FaultUninitializedFrame slot)
      Right (v, h)
    FrameWrite ptr off v => do
      (f, rest, slot) <- frameField ptr (MkFrameOff off) h.frames
      let updated = { fields := setAssoc slot v f.fields } f
      Right (VUnit, { frames := updated :: rest } h)
  where
    address : Val -> Maybe Integer
    address (VBits W64 Signed ptr) = Just (toSignedWord W64 ptr)
    address _ = Nothing

-- Only admitted scalar recipes can be evaluated on demand. Reading
-- storage belongs to the statement below that establishes the result.
public export
evalPureNode : UOpNode -> List Val -> Either MachineFault Val
evalPureNode nd vs = case nd.instr of
  InstConst c => case vs of
    [] => Right (constToVal c)
    _ :: _ => unavailable
  InstAlu aop => evalAluWithTy aop nd.ty vs
  InstCast cop => case vs of
    [v] => evalCast cop nd.ty v
    _   => Left (FaultMismatch (MismatchCastOperands cop))
  InstWhere => case vs of
    [VBool c, vt, vf] => Right (if c then vt else vf)
    _ => Left (FaultMismatch MismatchExpectedBool)
  InstGuard _ _ _    => unavailable
  InstSwitch _ _     => unavailable
  InstCon _ _ _      => unavailable
  InstField _ _ _    => unavailable
  InstTag            => unavailable
  InstLambda _ _     => unavailable
  InstApply          => unavailable
  InstMemoDelay _ _  => unavailable
  InstMemoForce _    => unavailable
  InstArrayBuild _ _ => unavailable
  InstArrayIndex     => unavailable
  InstArrayView _    => unavailable
  InstRange _ _      => unavailable
  InstReduce _ _ _   => unavailable
  InstSync _      => unavailable
  InstAlloc _        => unavailable
  InstLoad           => unavailable
  InstStore          => unavailable
  InstExchange _ _   => unavailable
  InstArrayUpdate _  => unavailable
  InstShuffle _      => unavailable
  InstDup            => unavailable
  InstDrop _         => unavailable
  InstIsUnique       => unavailable
  InstReset _        => unavailable
  InstReuse _ _ _    => unavailable
  InstHole _         => unavailable
  InstFrameOp _ _    => unavailable
  InstCall _         => unavailable
  InstTailCall _     => unavailable
  InstExtCall _      => unavailable
  InstReturn         => unavailable
  InstJump _         => unavailable
  InstCrash _ _      => unavailable
  where
    unavailable : Either MachineFault Val
    unavailable = Left (FaultMismatch (MismatchUnavailableNode nd.nodeId))

evalValue : UOpNode -> List Val -> Heap -> Either MachineFault Val
evalValue nd vs h = case nd.instr of
  InstConst _        => evalPureNode nd vs
  InstAlu _          => evalPureNode nd vs
  InstCast _         => evalPureNode nd vs
  InstWhere          => evalPureNode nd vs
  InstTag            => case vs of
    [v] => evalTagVal v h
    _   => Left (FaultMismatch MismatchTagTarget)
  InstField _ _ idx  => case vs of
    [v] => evalFieldVal idx v h
    _   => Left (FaultMismatch MismatchFieldTarget)
  InstArrayIndex     => case vs of
    arr :: idxs => evalArrayIndexVal arr idxs h
    []          => Left (FaultMismatch MismatchArrayIndexTarget)
  InstArrayView rk   => case vs of
    base :: off :: rest => let (exts, strs) = splitAt rk rest in evalArrayViewVal base off exts strs
    _                   => Left (FaultMismatch MismatchArrayViewTarget)
  InstGuard _ _ _    => unavailable
  InstSwitch _ _     => unavailable
  InstCon _ _ _      => unavailable
  InstLambda _ _     => unavailable
  InstApply          => unavailable
  InstMemoDelay _ _  => unavailable
  InstMemoForce _    => unavailable
  InstArrayBuild _ _ => unavailable
  InstRange _ _      => unavailable
  InstReduce _ _ _   => unavailable
  InstSync _      => unavailable
  InstAlloc _        => unavailable
  InstLoad           => unavailable
  InstStore          => unavailable
  InstExchange _ _   => unavailable
  InstArrayUpdate _  => unavailable
  InstShuffle _      => unavailable
  InstDup            => unavailable
  InstDrop _         => unavailable
  InstIsUnique       => unavailable
  InstReset _        => unavailable
  InstReuse _ _ _    => unavailable
  InstHole _         => unavailable
  InstFrameOp _ _    => unavailable
  InstCall _         => unavailable
  InstTailCall _     => unavailable
  InstExtCall _      => unavailable
  InstReturn         => unavailable
  InstJump _         => unavailable
  InstCrash _ _      => unavailable
  where
    unavailable : Either MachineFault Val
    unavailable = Left (FaultMismatch (MismatchUnavailableNode nd.nodeId))

public export
0 observeChoice : Val -> Val -> Val -> Either MachineFault Val
observeChoice (VBool b) x y = Right (if b then x else y)
observeChoice _ _ _ = Left (FaultMismatch MismatchExpectedBool)

||| The binding lemma observes the value at its original evaluation point.
||| In particular, projections consult the same heap as the flat evaluator.
public export
0 observeBinding : Binding tenv ctx gctx t -> Env ctx Val -> Heap -> Either MachineFault Val
observeBinding (EConst c) _ _ = Right (constToVal c)
observeBinding (EAluUnary op v _) env _ = evalAlu op [lookupVar env v]
observeBinding (EAluBin op x y _) env _ = evalAlu op [lookupVar env x, lookupVar env y]
observeBinding (EAluDiv op _ x y) env _ = evalAlu op [lookupVar env x, lookupVar env y]
observeBinding (EAluTernary op x y z _) env _ = evalAlu op [lookupVar env x, lookupVar env y, lookupVar env z]
observeBinding (ECast op v t) env _ = evalCast op t (lookupVar env v)
observeBinding (EWhere a c x y) env _ =
  observeChoice (lookupVar env c) (lookupVar env x) (lookupVar env y)
observeBinding (ETag v) env h = evalTagVal (lookupVar env v) h
observeBinding (EFieldVal _ _ i _ v) env h = evalFieldVal i (lookupVar env v) h
observeBinding (EArrayIndex _ xs ix) env h = evalArrayIndexVal (lookupVar env xs) (lookupVectVars env ix) h
observeBinding (EArrayView _ xs _ off sizes strides) env _ =
  evalArrayViewVal (lookupVar env xs) (lookupVar env off) (lookupVectVars env sizes) (lookupVectVars env strides)

evalBinding : UOpNode -> List (Ty, Val) -> Heap -> Either MachineFault (Val, Heap)
evalBinding nd operands h = case viewBufferAccess nd.instr nd.ty operands of
  Just access => evalAccess access h
  Nothing => map (, h) (evalValue nd (map snd operands) h)

-- Flat Arena Evaluator (`runFn` / `runFnChecked`)

ValEnv : Type
ValEnv = List (UOpId, Definition, Val)

setVal : UOpNode -> Val -> ValEnv -> ValEnv
setVal n v env = (n.nodeId, Result n, v) :: env

bindParams : RegionId -> List BlockArg -> List Val -> ValEnv -> Maybe ValEnv
bindParams _ [] [] env = Just env
bindParams r (p :: ps) (v :: vs) env = bindParams r ps vs ((p.argId, Argument r p, v) :: env)
bindParams _ _ _ _ = Nothing

-- Fastest axis first. An empty axis list visits the scalar coordinate
-- once. A nonpositive extent anywhere visits no coordinate at all.
Coordinate : Type
Coordinate = List (Integer, Integer)

firstCoordinate : List Integer -> Maybe Coordinate
firstCoordinate es = if any (<= 0) es then Nothing else Just (map (0,) (reverse es))

advance : Coordinate -> Maybe Coordinate
advance [] = Nothing
advance ((i, n) :: rest) =
  if i + 1 < n then Just ((i + 1, n) :: rest)
  else map ((0, n) ::) (advance rest)

||| Remaining linear activation fuel proven `<= budget` (proof erased at runtime).
record FuelRem (0 budget : Nat) where
  constructor MkFuelRem
  rem     : Nat
  0 bound : LTE rem budget

demandOperands : FnGraph -> List UOpId -> ValEnv -> Either MachineFault (List (Ty, Val), ValEnv)
demandOperands fg = goMany (S (length fg.nodes))
  where
    mutual
      goOne : Nat -> UOpId -> ValEnv -> Either MachineFault ((Ty, Val), ValEnv)
      goOne Z _ _ = Left FaultOutOfFuel
      goOne (S bound) u env =
        case lookup u env of
          Just (def, v) => Right ((defTy def, v), env)
          Nothing =>
            case lookupNode u fg.nodes of
              Nothing => Left (FaultMissingNode u)
              Just nd => do
                unless (floatingRecipe nd) (Left (FaultMismatch (MismatchUnestablishedNode u)))
                (vs, env1) <- goMany bound nd.src env
                v <- evalPureNode nd (map snd vs)
                Right ((nd.ty, v), setVal nd v env1)

      goMany : Nat -> List UOpId -> ValEnv -> Either MachineFault (List (Ty, Val), ValEnv)
      goMany _ [] env = Right ([], env)
      goMany bound (u :: us) env = do
        (v, env1) <- goOne bound u env
        (vs, env2) <- goMany bound us env1
        Right (v :: vs, env2)

demandVals : FnGraph -> List UOpId -> ValEnv -> Either MachineFault (List Val, ValEnv)
demandVals fg us env = map (\(vs, e) => (map snd vs, e)) (demandOperands fg us env)

mutual

  -- Build, range and reduction thread fuel linearly across iterations so nested
  -- loops cannot multiply the step budget exponentially.
  evalIndexed : (fuel : Nat) -> (0 _ : Accessible LT fuel) ->
                List FnGraph -> FnGraph -> RegionId -> Maybe Coordinate ->
                ValEnv -> Heap -> (a -> Val -> Either MachineFault a) -> a ->
                Either EvalStop (a, Heap, FuelRem fuel)
  evalIndexed fuel _ _ _ _ Nothing _ h _ acc = Right (acc, h, MkFuelRem fuel reflexive)
  evalIndexed Z _ _ _ _ (Just _) _ h _ _ = Left (StopFault FaultOutOfFuel h)
  evalIndexed (S k) (Access rec) prog fg body (Just point) env h step acc =
    let args = foldl (\vs, (i, _) => mkVBits W64 Signed i :: vs) [] point
    in case evalRegion k (rec k reflexive) prog fg body args env h of
      Left stop => Left stop
      Right (v, h1, MkFuelRem r1 le1) =>
        case step acc v of
          Left f => Left (StopFault f h1)
          Right acc1 =>
            case evalIndexed r1 (rec r1 (LTESucc le1)) prog fg body (advance point) env h1 step acc1 of
              Left stop => Left stop
              Right (res, h2, MkFuelRem r2 le2) =>
                Right (res, h2, MkFuelRem r2 (lteSuccRight (transitive le2 le1)))

  -- Evaluation transfers the captures to the body. The cache owns the
  -- result and every observer receives a separate credit, including the first.
  evalMemo : (fuel : Nat) -> (0 _ : Accessible LT fuel) ->
             List FnGraph -> MemoAddr -> Loc -> Heap ->
             Either EvalStop (Val, Heap, FuelRem fuel)
  evalMemo fuel acc prog a loc h = do
    Right (extra, payload) <- pure (liveMemo a h) | Left f => Left (StopFault f h)
    case payload of
      MemoEvaluating => Left (reportCrash (BareCrash CrashSuspensionForcedItself) loc h)
      MemoForced v => observe v h (MkFuelRem fuel reflexive)
      MemoUneval creator body caps =>
        let busy = { memos := setAssoc a (MemoLive extra MemoEvaluating) h.memos } h
        in case evalRegion fuel acc prog creator body caps [] busy of
          Left stop => Left stop
          Right (v, hp, rem) => do
            Right (count, _) <- pure (liveMemo a hp) | Left f => Left (StopFault f hp)
            observe v ({ memos := setAssoc a (MemoLive count (MemoForced v)) hp.memos } hp) rem
    where
      observe : Val -> Heap -> FuelRem fuel -> Either EvalStop (Val, Heap, FuelRem fuel)
      observe v hp rem = case dupVal v hp of
        Left f => Left (StopFault f hp)
        Right retained => Right (v, retained, rem)

  evalStmtNode : (cur : Nat) -> (0 _ : Accessible LT cur) ->
                 List FnGraph -> FnGraph -> UOpNode -> ValEnv -> Heap ->
                 Either EvalStop (Val, ValEnv, Heap, FuelRem cur)
  evalStmtNode cur acc prog fg nd env h =
    let stay : Val -> ValEnv -> Heap -> Either EvalStop (Val, ValEnv, Heap, FuelRem cur)
        stay v e1 h1 = Right (v, e1, h1, MkFuelRem cur reflexive)
        runBinding : Either EvalStop (Val, ValEnv, Heap, FuelRem cur)
        runBinding = case demandOperands fg nd.src env of
          Left f => Left (StopFault f h)
          Right (vs, env1) => case evalBinding nd vs h of
            Left f => Left (StopFault f h)
            Right (v, h1) => stay v env1 h1
        allocZeroed : Either EvalStop (Val, ValEnv, Heap, FuelRem cur)
        allocZeroed = case demandVals fg nd.src env of
          Left f => Left (StopFault f h)
          Right ([VBits W64 Signed word], env1) =>
            let sn = toSignedWord W64 word
            in if sn < 0 then Left (StopFault (FaultNegativeAlloc sn) h)
               else case zeroElement nd.ty of
                 Left f => Left (StopFault f h)
                 Right v =>
                   let (a, h1) = allocArray (replicate (cast sn) v) h
                   in stay (VArray a LinearStorage) env1 h1
          Right _ => Left (StopFault (FaultMismatch MismatchAllocCount) h)
    in case nd.instr of
      InstSync ArriveCta => Left (StopFault (FaultMismatch MissingParticipants) h)
      InstSync ArriveWarp => Left (StopFault (FaultMismatch MissingParticipants) h)
      InstSync _ => stay VUnit env h
      InstGuard gk cause loc =>
        case demandVals fg nd.src env of
          Left f => Left (StopFault f h)
          Right (vs, env1) =>
            case checkGuardVal gk vs of
              Left f => Left (StopFault f h)
              Right passed => case vs of
                [] => Left (StopFault (FaultMismatch MismatchGuardMissingVal) h)
                v :: _ => if passed then stay v env1 h else Left (reportCrash (guardFailure cause v) loc h)
      InstCon sid cid kind =>
        case demandVals fg nd.src env of
          Left f => Left (StopFault f h)
          Right (inits, env1) => do
            Right (Filled fields h1 _) <- pure (expandConFields (holeMask kind) inits h)
              | Left f => Left (StopFault f h)
            let (v, h2) = construct kind (MkCtorTag sid cid) fields h1
            stay v env1 h2
      InstHole HoleRoot =>
        let (ha, h1) = allocHole h in stay (VHole ha) env h1
      InstHole (HoleField idx) =>
        case demandVals fg nd.src env of
          Left f => Left (StopFault f h)
          Right ([VCell a], env1) =>
            case lookup a h.cells of
              Nothing => Left (StopFault (FaultMissingCell a) h)
              Just (CellLive _ _ _ fs) =>
                case listGet idx fs of
                  Just (VHole ha) => stay (VHole ha) env1 h
                  _ => Left (StopFault (FaultMismatch MismatchHoleFieldNotHole) h)
              Just (CellStatic _ _ _) => Left (StopFault (FaultMismatch MismatchHoleFieldNotHole) h)
              Just (CellToken _ _ _) => Left (StopFault (FaultUseAfterFree (AddrCell a)) h)
              Just CellDead => Left (StopFault (FaultUseAfterFree (AddrCell a)) h)
          Right _ => Left (StopFault (FaultMismatch MismatchHoleFieldTarget) h)
      InstHole HoleFill =>
        case demandVals fg nd.src env of
          Left f => Left (StopFault f h)
          Right ([VHole ha, val], env1) =>
            case fillHole ha val h of
              Left f => Left (StopFault f h)
              Right h1 => stay VUnit env1 h1
          Right _ => Left (StopFault (FaultMismatch MismatchHoleFillOperands) h)
      InstHole HoleTake =>
        case demandVals fg nd.src env of
          Left f => Left (StopFault f h)
          Right ([VHole ha], env1) =>
            case takeHole ha h of
              Left f => Left (StopFault f h)
              Right (v, h1) => stay v env1 h1
          Right _ => Left (StopFault (FaultMismatch MismatchHoleTakeOperands) h)
      InstLambda _ lamR =>
        case demandVals fg nd.src env of
          Left f => Left (StopFault f h)
          Right (caps, env1) => stay (VClosure fg lamR caps) env1 h
      InstApply =>
        case demandVals fg nd.src env of
          Left f => Left (StopFault f h)
          Right (VClosure owner lamR caps :: args, env1) =>
            case evalRegion cur acc prog owner lamR (args ++ caps) [] h of
              Left stop => Left stop
              Right (v, h1, rem) => Right (v, env1, h1, rem)
          Right _ => Left (StopFault (FaultMismatch MismatchApplyTarget) h)
      InstAlloc AllocBuilder => stay (VBuilder "") env h
      InstAlloc AllocCaf => do
        Just (sid, cid) <- pure (cafIdentity (\u => lookupNode u fg.nodes) nd)
          | Nothing => Left (StopFault (FaultMismatch MismatchCafInitializer) h)
        let (ref, h1) = activateCaf (MkCtorTag sid cid) h
        stay ref env h1
      InstAlloc AllocIORef => do
        Right (values, env1) <- pure (demandVals fg nd.src env)
          | Left f => Left (StopFault f h)
        let [v] = values | _ => Left (StopFault (FaultMismatch MismatchIORefInitializer) h)
        Right retained <- pure (dupVal v h) | Left f => Left (StopFault f h)
        let (a, h1) = allocArray [v] retained
        stay (VArray a LinearStorage) env1 h1
      InstAlloc AllocHeapUncounted => allocZeroed
      InstAlloc AllocHeapObject    => allocZeroed
      InstAlloc AllocBuffer        => allocZeroed
      InstAlloc AllocArena         => allocZeroed
      InstAlloc AllocLocal         => allocZeroed
      InstAlloc AllocShared        => allocZeroed
      InstAlloc AllocPeer          => allocZeroed
      InstArrayBuild rank bodyR => do
        Right (values, env1) <- pure (demandVals fg nd.src env)
          | Left f => Left (StopFault f h)
        Right sizes <- pure (traverse asIndex values) | Left f => Left (StopFault f h)
        unless (length sizes == rank) (Left (StopFault (FaultMismatch MismatchArrayBuildRank) h))
        (vs, h1, rem) <- evalIndexed cur acc prog fg bodyR (firstCoordinate sizes) env1 h
                                     (\ac, v => Right (v :: ac)) []
        let (a, h2) = allocArray (reverse vs) h1
        let layout = case nd.ty of TArray _ _ => denseShape sizes; _ => LinearStorage
        Right (VArray a layout, env1, h2, rem)
      InstRange _ bodyR =>
        case demandVals fg nd.src env of
          Left f => Left (StopFault f h)
          Right ([VBits W64 Signed word], env1) => do
            (_, h1, rem) <- evalIndexed cur acc prog fg bodyR
                                        (firstCoordinate [toSignedWord W64 word]) env1 h
                                        (\_, _ => Right ()) ()
            Right (VUnit, env1, h1, rem)
          Right _ => Left (StopFault (FaultMismatch MismatchRangeExtent) h)
      InstReduce step _ bodyR =>
        case demandVals fg nd.src env of
          Left f => Left (StopFault f h)
          Right ([VBits W64 Signed word, seed], env1) => do
            (v, h1, rem) <- evalIndexed cur acc prog fg bodyR
                                        (firstCoordinate [toSignedWord W64 word]) env1 h
                                        (evalAcOp step.operation) seed
            Right (v, env1, h1, rem)
          Right _ => Left (StopFault (FaultMismatch MismatchReduceOperands) h)
      InstArrayUpdate updR =>
        case demandVals fg nd.src env of
          Left f => Left (StopFault f h)
          Right ([VArray a LinearStorage, VBits W64 Signed idx], env1) =>
            let si = toSignedWord W64 idx
            in if si < 0 then Left (StopFault (FaultOutOfBounds a si) h)
               else case vacateSlot h a (cast si) of
                 Left f => Left (StopFault f h)
                 Right (oldElem, hVacated) =>
                   case evalRegion cur acc prog fg updR [oldElem] [] hVacated of
                     Left stop => Left stop
                     Right (newElem, hAfter, rem) =>
                       case refillSlot hAfter a (cast si) newElem of
                         Left f => Left (StopFault f hAfter)
                         Right hRefilled => Right (VUnit, env1, hRefilled, rem)
          Right _ => Left (StopFault (FaultMismatch MismatchArrayUpdateOperands) h)
      InstMemoDelay _ memoR =>
        case demandVals fg nd.src env of
          Left f => Left (StopFault f h)
          Right (caps, env1) =>
            let (a, h1) = allocMemo (MemoUneval fg memoR caps) h
            in stay (VMemo a) env1 h1
      InstMemoForce loc =>
        case demandVals fg nd.src env of
          Left f => Left (StopFault f h)
          Right ([VMemo a], env1) => do
            (v, h1, rem) <- evalMemo cur acc prog a loc h
            Right (v, env1, h1, rem)
          Right _ => Left (StopFault (FaultMismatch MismatchMemoForceTarget) h)
      InstShuffle _ =>
        case demandVals fg nd.src env of
          Left f => Left (StopFault f h)
          Right ([v, _], env1) => stay v env1 h
          Right _ => Left (StopFault (FaultMismatch MismatchShuffleOperands) h)
      InstDup =>
        case demandVals fg nd.src env of
          Left f => Left (StopFault f h)
          Right ([v], env1) =>
            case dupVal v h of
              Left f => Left (StopFault f h)
              Right h1 => stay VUnit env1 h1
          Right _ => Left (StopFault (FaultMismatch MismatchDupArity) h)
      InstDrop dk =>
        case demandVals fg nd.src env of
          Left f => Left (StopFault f h)
          Right ([v], env1) =>
            case dropVal dk v h of
              Left f => Left (StopFault f h)
              Right h1 => stay VUnit env1 h1
          Right _ => Left (StopFault (FaultMismatch MismatchDropArity) h)
      InstIsUnique =>
        case demandVals fg nd.src env of
          Left f => Left (StopFault f h)
          Right ([v], env1) =>
            case isUniqueVal v h of
              Left f => Left (StopFault f h)
              Right b => stay (VBool b) env1 h
          Right _ => Left (StopFault (FaultMismatch MismatchIsUniqueArity) h)
      InstReset mode =>
        case demandVals fg nd.src env of
          Left f => Left (StopFault f h)
          Right (vs, env1) =>
            case evalReset mode vs h of
              Left f => Left (StopFault f h)
              Right (tok, h1) => stay tok env1 h1
      InstReuse sid cid plan =>
        case demandVals fg nd.src env of
          Left f => Left (StopFault f h)
          Right (tok :: fs, env1) =>
            case evalReuse (MkCtorTag sid cid) plan tok fs h of
              Left f => Left (StopFault f h)
              Right (v, h1) => stay v env1 h1
          Right ([], _) => Left (StopFault (FaultMismatch MismatchReuseMissingToken) h)
      InstFrameOp fk n =>
        case demandVals fg nd.src env of
          Left f => Left (StopFault f h)
          Right (vs, env1) =>
            case evalFrameOp fk n nd.ty vs h of
              Left f => Left (StopFault f h)
              Right (v, h1) => stay v env1 h1
      InstExtCall target =>
        case demandVals fg nd.src env of
          Left f => Left (StopFault f h)
          Right (vs, env1) =>
            case evalExt target vs h of
              Left f => Left (StopFault f h)
              Right (Left code) =>
                let hE = { traceRev := EvExit code :: h.traceRev } h
                in Left (StopExited code hE)
              Right (Right (v, h1)) => stay v env1 h1
      InstCall calleeNm =>
        case (find (\f => f.fnName == calleeNm) prog, demandVals fg nd.src env) of
          (Nothing, _) => Left (StopFault (FaultMissingFn nd.nodeId) h)
          (_, Left f) => Left (StopFault f h)
          (Just callee, Right (vs, env1)) =>
            case evalRegion cur acc prog callee callee.root vs [] h of
              Left stop => Left stop
              Right (v, h1, rem) => Right (v, env1, h1, rem)
      -- Value/projection/buffer bindings scheduled on the statement spine
      InstConst _      => runBinding
      InstAlu _        => runBinding
      InstCast _       => runBinding
      InstWhere        => runBinding
      InstField _ _ _  => runBinding
      InstTag          => runBinding
      InstArrayIndex   => runBinding
      InstArrayView _  => runBinding
      InstLoad         => runBinding
      InstStore        => runBinding
      InstExchange _ _ => runBinding
      -- Terminators are illegal inside a statement spine
      InstReturn       => Left (StopFault (FaultMismatch (MismatchTermInStmts OpReturn)) h)
      InstJump _       => Left (StopFault (FaultMismatch (MismatchTermInStmts OpJump)) h)
      InstSwitch _ _   => Left (StopFault (FaultMismatch (MismatchTermInStmts OpSwitch)) h)
      InstTailCall _   => Left (StopFault (FaultMismatch (MismatchTermInStmts OpTailCall)) h)
      InstCrash _ _    => Left (StopFault (FaultMismatch (MismatchTermInStmts OpCrash)) h)

  -- Structurally recursive on the statement spine: straight-line statements spend
  -- zero activation fuel, and sub-activations thread remaining fuel linearly.
  evalStmts : {0 cap : _} -> (0 _ : Accessible LT (S cap)) ->
              (cur : Nat) -> (0 _ : LTE cur cap) ->
              List FnGraph -> FnGraph -> List UOpId -> ValEnv -> Heap ->
              Either EvalStop (ValEnv, Heap, FuelRem cur)
  evalStmts _ cur _ _ _ [] env h = Right (env, h, MkFuelRem cur reflexive)
  evalStmts acc@(Access rec) cur ok prog fg (uid :: rest) env h =
    case lookupNode uid fg.nodes of
      Nothing => Left (StopFault (FaultMissingNode uid) h)
      Just nd =>
        case evalStmtNode cur (rec cur (LTESucc ok)) prog fg nd env h of
          Left stop => Left stop
          Right (v, env1, h1, MkFuelRem r1 le1) =>
            case evalStmts acc r1 (transitive le1 ok) prog fg rest (setVal nd v env1) h1 of
              Left stop => Left stop
              Right (env2, h2, MkFuelRem r2 le2) =>
                Right (env2, h2, MkFuelRem r2 (transitive le2 le1))

  -- Only the enclosing activations survive. Simultaneous jump operands
  -- have already been read from the old environment.
  pruneEnvForRegion : FnGraph -> RegionId -> ValEnv -> ValEnv
  pruneEnvForRegion fg rid =
    filter (\(_, def, _) => let home = defHome def in home /= rid && dominates fg.regions home rid)

  evalRegion : (fuel : Nat) -> (0 _ : Accessible LT fuel) ->
               List FnGraph -> FnGraph -> RegionId -> List Val -> ValEnv -> Heap ->
               Either EvalStop (Val, Heap, FuelRem fuel)
  evalRegion Z _ _ _ _ _ _ h = Left (StopFault FaultOutOfFuel h)
  evalRegion (S k) acc@(Access rec) prog fg rid argVals outerEnv h =
    case lookupRegion rid fg.regions of
      Nothing => Left (StopFault (FaultMissingRegion rid) h)
      Just rn => case bindParams rid rn.args argVals (pruneEnvForRegion fg rid outerEnv) of
        Nothing => Left (StopFault (FaultMismatch (MismatchRegionArgCount rid)) h)
        Just env0 => case evalStmts acc k reflexive prog fg rn.stmts env0 h of
          Left early => Left early
          Right (env1, h1, MkFuelRem r1 le1) =>
            case evalTerm r1 (rec r1 (LTESucc le1)) prog fg rn.term env1 h1 of
              Left stop => Left stop
              Right (v, h2, MkFuelRem r2 le2) =>
                Right (v, h2, MkFuelRem r2 (lteSuccRight (transitive le2 le1)))

  evalTerm : (fuel : Nat) -> (0 _ : Accessible LT fuel) ->
             List FnGraph -> FnGraph -> UOpId -> ValEnv -> Heap ->
             Either EvalStop (Val, Heap, FuelRem fuel)
  evalTerm fuel acc prog fg tid env h =
    let nonTerm : UOpNode -> Either EvalStop (Val, Heap, FuelRem fuel)
        nonTerm tn = Left (StopFault (FaultMismatch (MismatchNonTermOp tn.op)) h)
    in case lookupNode tid fg.nodes of
      Nothing => Left (StopFault (FaultMissingNode tid) h)
      Just tn =>
        case tn.instr of
          InstReturn =>
            case demandVals fg tn.src env of
              Left f => Left (StopFault f h)
              Right ([v], _) => Right (v, h, MkFuelRem fuel reflexive)
              Right ([], _)  => Right (VUnit, h, MkFuelRem fuel reflexive)
              Right _ => Left (StopFault (FaultMismatch MismatchReturnArity) h)
          InstJump targetR =>
            case demandVals fg tn.src env of
              Left f => Left (StopFault f h)
              Right (vs, env1) => evalRegion fuel acc prog fg targetR vs env1 h
          InstSwitch arms defR =>
            case demandVals fg tn.src env of
              Left f => Left (StopFault f h)
              Right ([value], env1) =>
                case switchValue value of
                  Just k => evalRegion fuel acc prog fg (dispatch k arms defR) [] env1 h
                  Nothing => Left (StopFault (FaultMismatch MismatchSwitchScrutinee) h)
              Right _ => Left (StopFault (FaultMismatch MismatchSwitchScrutinee) h)
          InstTailCall calleeNm =>
            case (find (\f => f.fnName == calleeNm) prog, demandVals fg tn.src env) of
              (Nothing, _) => Left (StopFault (FaultMissingFn tn.nodeId) h)
              (_, Left f) => Left (StopFault f h)
              (Just callee, Right (vs, _)) =>
                evalRegion fuel acc prog callee callee.root vs [] h
          InstCrash cause loc => case demandVals fg tn.src env of
            Left f => Left (StopFault f h)
            Right (vs, _) => case crashPayload cause vs of
              Nothing => Left (StopFault (FaultMismatch MismatchCrashOperand) h)
              Just payload => Left (reportCrash payload loc h)
          InstConst _        => nonTerm tn
          InstAlu _          => nonTerm tn
          InstCast _         => nonTerm tn
          InstWhere          => nonTerm tn
          InstGuard _ _ _    => nonTerm tn
          InstCon _ _ _      => nonTerm tn
          InstField _ _ _    => nonTerm tn
          InstTag            => nonTerm tn
          InstLambda _ _     => nonTerm tn
          InstApply          => nonTerm tn
          InstMemoDelay _ _  => nonTerm tn
          InstMemoForce _    => nonTerm tn
          InstArrayBuild _ _ => nonTerm tn
          InstArrayIndex     => nonTerm tn
          InstArrayView _    => nonTerm tn
          InstRange _ _      => nonTerm tn
          InstReduce _ _ _   => nonTerm tn
          InstSync _      => nonTerm tn
          InstAlloc _        => nonTerm tn
          InstLoad           => nonTerm tn
          InstStore          => nonTerm tn
          InstExchange _ _   => nonTerm tn
          InstArrayUpdate _  => nonTerm tn
          InstShuffle _      => nonTerm tn
          InstDup            => nonTerm tn
          InstDrop _         => nonTerm tn
          InstIsUnique       => nonTerm tn
          InstReset _        => nonTerm tn
          InstReuse _ _ _    => nonTerm tn
          InstHole _         => nonTerm tn
          InstFrameOp _ _    => nonTerm tn
          InstCall _         => nonTerm tn
          InstExtCall _      => nonTerm tn

||| Execute a flat arena function on the checked reference oracle.
public export
runFn : Nat -> List FnGraph -> FnGraph -> List Val -> Heap -> EvalOutcome
runFn fuel prog fg args h =
  either stopToOutcome (\(v, h1, _) => OutReturned v h1)
    (evalRegion fuel (sizeAccessible fuel) prog fg fg.root args [] h)

openHole : HoleState -> Bool
openHole HoleEmpty      = True
openHole (HoleFilled _) = True
openHole HoleTaken      = False

||| Execute a function, drop its returned value, and fault with `FaultMemoryLeak`
||| if any heap allocations, unconsumed TRMC holes, or unpopped frames remain.
public export
runFnChecked : Nat -> List FnGraph -> FnGraph -> List Val -> Heap -> EvalOutcome
runFnChecked fuel prog fg args h =
  case runFn fuel prog fg args h of
    OutReturned v h1 =>
      case dropVal DropFull v h1 of
        Left f => OutFault f h1
        Right h2 =>
          let leaked = h2.liveAllocCount + length (filter (openHole . snd) h2.holes) + length h2.frames
          in if leaked > 0
               then OutFault (FaultMemoryLeak leaked) h2
               else OutReturned v h2
    other => other
