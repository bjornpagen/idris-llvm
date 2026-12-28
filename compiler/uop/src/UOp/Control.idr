-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Control operands and their wire encodings, independent of the enclosing
||| opcode. A symbol for one member cannot serve as another member's row.
module UOp.Control

import Data.Bits
import Data.List
import Data.Maybe
import Decidable.Equality
import UOp.Bits
import UOp.Types

%default total

public export
record WireSymbol (0 member : family) where
  constructor TagByte
  wireByte : Bits8
  mnemonic : String

public export
record FixedSymbol (0 member : family) where
  constructor FixedTag
  wireByte : Bits8
  mnemonic : String
  operandArity : Nat

-- Guard kinds & crash causes

public export
data GuardKind
  = GuardNonZero
  | GuardInBounds
  | GuardInRange
  | GuardNonEmpty
  | GuardFinite
  | GuardFitsByte
  | GuardTag

public export
guardKindInfo : (op : GuardKind) -> FixedSymbol op
guardKindInfo GuardNonZero  = FixedTag 0 "nonzero" 1
guardKindInfo GuardInBounds = FixedTag 1 "in_bounds" 2
guardKindInfo GuardInRange  = FixedTag 2 "in_range" 3
guardKindInfo GuardNonEmpty = FixedTag 3 "nonempty" 1
guardKindInfo GuardFinite   = FixedTag 4 "finite" 1
guardKindInfo GuardFitsByte = FixedTag 5 "fits_byte" 1
guardKindInfo GuardTag      = FixedTag 8 "tag" 2

public export
guardKindCode : GuardKind -> Bits8
guardKindCode g = (guardKindInfo g).wireByte

public export
allGuardKinds : List GuardKind
allGuardKinds =
  [ GuardNonZero, GuardInBounds, GuardInRange, GuardNonEmpty
  , GuardFinite, GuardFitsByte, GuardTag
  ]

public export
guardKindFromCode : Bits8 -> Maybe GuardKind
guardKindFromCode = decodeCodeTable guardKindCode allGuardKinds

public export
0 guardKindFromCodeCanon : (b : Bits8) -> (g : GuardKind) -> guardKindFromCode b = Just g -> guardKindCode g = b
guardKindFromCodeCanon = decodeCodeTableCanon guardKindCode allGuardKinds

public export
Eq GuardKind where
  a == b = guardKindCode a == guardKindCode b

public export
guardKindName : GuardKind -> String
guardKindName g = (guardKindInfo g).mnemonic

public export
Show GuardKind where
  show = guardKindName

||| A guard returns its first operand on success. Its remaining operands
||| belong to the relation it establishes. SignedIndexBelow len means
||| 0 <= index && index < len, even when len is an arbitrary signed value.
public export
data GuardCondition a
  = NonZeroInt
  | SignedIndexBelow a
  | SignedSliceWithin a a
  | NonEmptyString
  | FiniteFloat
  | FitsByte
  | MatchesTag a

public export
guardArity : GuardKind -> Nat
guardArity g = (guardKindInfo g).operandArity

public export
record GuardView (a : Type) (0 kind : GuardKind) (0 xs : List a) where
  constructor Guarded
  subject : a
  condition : GuardCondition a
  0 exact : guardArity kind = length xs

public export
guardCondition : (k : GuardKind) -> (xs : List a) -> Maybe (GuardView a k xs)
guardCondition GuardNonZero  [x]            = Just (Guarded x NonZeroInt Refl)
guardCondition GuardInBounds [i, len]       = Just (Guarded i (SignedIndexBelow len) Refl)
guardCondition GuardInRange  [off, cnt, sz] = Just (Guarded off (SignedSliceWithin cnt sz) Refl)
guardCondition GuardNonEmpty [s]            = Just (Guarded s NonEmptyString Refl)
guardCondition GuardFinite   [x]            = Just (Guarded x FiniteFloat Refl)
guardCondition GuardFitsByte [x]            = Just (Guarded x FitsByte Refl)
guardCondition GuardTag      [t, expected]  = Just (Guarded t (MatchesTag expected) Refl)
guardCondition _             _              = Nothing

public export
data CrashCause
  = CrashDivisionByZero
  | CrashIndexOutOfBounds
  | CrashStringIndexOutOfRange
  | CrashHeadOfEmptyString
  | CrashTailOfEmptyString
  | CrashByteRangeOutsideBuffer
  | CrashNonFiniteCast
  | CrashNotAString
  | CrashNoClauseMatched
  | CrashSuspensionForcedItself
  | CrashExitStatusOutOfRange
  | CrashPremiseFalse
  | CrashUserMessage

public export
crashCauseInfo : (op : CrashCause) -> WireSymbol op
crashCauseInfo CrashDivisionByZero         = TagByte 0 "division_by_zero"
crashCauseInfo CrashIndexOutOfBounds       = TagByte 1 "index_out_of_bounds"
crashCauseInfo CrashStringIndexOutOfRange  = TagByte 2 "string_index_out_of_range"
crashCauseInfo CrashHeadOfEmptyString      = TagByte 3 "head_of_empty_string"
crashCauseInfo CrashTailOfEmptyString      = TagByte 4 "tail_of_empty_string"
crashCauseInfo CrashByteRangeOutsideBuffer = TagByte 5 "byte_range_outside_buffer"
crashCauseInfo CrashNonFiniteCast          = TagByte 6 "non_finite_cast"
crashCauseInfo CrashNotAString             = TagByte 7 "not_a_string"
crashCauseInfo CrashNoClauseMatched        = TagByte 8 "no_clause_matched"
crashCauseInfo CrashSuspensionForcedItself = TagByte 9 "suspension_forced_itself"
crashCauseInfo CrashExitStatusOutOfRange   = TagByte 10 "exit_status_out_of_range"
crashCauseInfo CrashPremiseFalse           = TagByte 11 "premise_false"
crashCauseInfo CrashUserMessage            = TagByte 12 "user_message"

public export
crashCauseCode : CrashCause -> Bits8
crashCauseCode c = (crashCauseInfo c).wireByte

public export
allCrashCauses : List CrashCause
allCrashCauses =
  [ CrashDivisionByZero, CrashIndexOutOfBounds, CrashStringIndexOutOfRange
  , CrashHeadOfEmptyString, CrashTailOfEmptyString, CrashByteRangeOutsideBuffer
  , CrashNonFiniteCast, CrashNotAString, CrashNoClauseMatched
  , CrashSuspensionForcedItself, CrashExitStatusOutOfRange
  , CrashPremiseFalse, CrashUserMessage
  ]

public export
crashCauseFromCode : Bits8 -> Maybe CrashCause
crashCauseFromCode = decodeCodeTable crashCauseCode allCrashCauses

public export
0 crashCauseFromCodeCanon : (b : Bits8) -> (c : CrashCause) -> crashCauseFromCode b = Just c -> crashCauseCode c = b
crashCauseFromCodeCanon = decodeCodeTableCanon crashCauseCode allCrashCauses

public export
Eq CrashCause where
  a == b = crashCauseCode a == crashCauseCode b

public export
crashCauseName : CrashCause -> String
crashCauseName c = (crashCauseInfo c).mnemonic

public export
Show CrashCause where
  show = crashCauseName

-- Direct crashes have exactly zero or one operand. A failed guard can
-- report its first input, but never its other bounds or backing values.
public export
data CrashPayload a = BareCrash CrashCause | UserMessage a | ExitStatus a

public export
guardFailure : CrashCause -> a -> CrashPayload a
guardFailure CrashExitStatusOutOfRange v = ExitStatus v
guardFailure CrashUserMessage          v = UserMessage v
guardFailure cause                     _ = BareCrash cause

public export
crashPayload : CrashCause -> List a -> Maybe (CrashPayload a)
crashPayload cause []  = Just (BareCrash cause)
crashPayload cause [v] = case guardFailure cause v of
  BareCrash _   => Nothing
  UserMessage x => Just (UserMessage x)
  ExitStatus x  => Just (ExitStatus x)
crashPayload _ (_ :: _ :: _) = Nothing

public export
payloadOk : CrashPayload Ty -> Bool
payloadOk (BareCrash _)   = True
payloadOk (UserMessage t) = t == TStr
payloadOk (ExitStatus t)  = t == TInt W64 Signed

public export
crashTypesOk : CrashCause -> List Ty -> Bool
crashTypesOk cause ts = maybe False payloadOk (crashPayload cause ts)

||| A guard may name a cause whose crash accepts what the failed guard reports.
public export
0 GuardCauseOk : CrashCause -> Ty -> Type
GuardCauseOk cause r = payloadOk (guardFailure cause r) = True

public export
decideGuardCauseOk : (cause : CrashCause) -> (r : Ty) -> Maybe (GuardCauseOk cause r)
decideGuardCauseOk cause r with (payloadOk (guardFailure cause r))
  _ | True  = Just Refl
  _ | False = Nothing

||| Linear TRMC destination hole sub-operations (eliminating `CHole`,
||| `FieldHoleAddr`, and dummy index 0 on `Load`/`Store`).
public export
data HoleKind
  = HoleRoot
  | HoleField Nat
  | HoleFill
  | HoleTake

public export
Eq HoleKind where
  HoleRoot    == HoleRoot    = True
  HoleField i == HoleField j = i == j
  HoleFill    == HoleFill    = True
  HoleTake    == HoleTake    = True
  _           == _           = False

public export
holeKindName : HoleKind -> String
holeKindName HoleRoot      = "root"
holeKindName (HoleField i) = "field#" ++ show i
holeKindName HoleFill      = "fill"
holeKindName HoleTake      = "take"

public export
data FrameKind
  = FramePush | FrameTop | FramePop | FrameFieldLoad | FrameFieldStore

public export
frameKindInfo : (op : FrameKind) -> FixedSymbol op
frameKindInfo FramePush       = FixedTag 0 "push" 0
frameKindInfo FrameTop        = FixedTag 1 "top" 0
frameKindInfo FramePop        = FixedTag 2 "pop" 0
frameKindInfo FrameFieldLoad  = FixedTag 3 "fload" 1
frameKindInfo FrameFieldStore = FixedTag 4 "fstore" 2

public export
frameKindCode : FrameKind -> Bits8
frameKindCode f = (frameKindInfo f).wireByte

public export
allFrameKinds : List FrameKind
allFrameKinds = [FramePush, FrameTop, FramePop, FrameFieldLoad, FrameFieldStore]

public export
frameKindFromCode : Bits8 -> Maybe FrameKind
frameKindFromCode = decodeCodeTable frameKindCode allFrameKinds

public export
0 frameKindFromCodeCanon : (b : Bits8) -> (f : FrameKind) -> frameKindFromCode b = Just f -> frameKindCode f = b
frameKindFromCodeCanon = decodeCodeTableCanon frameKindCode allFrameKinds

public export
Eq FrameKind where
  a == b = frameKindCode a == frameKindCode b

public export
frameKindName : FrameKind -> String
frameKindName f = (frameKindInfo f).mnemonic

-- Frames use signed 64-bit byte addresses. Decode the wire operands once
-- per consumer, keeping the checked address separate from the payload.
public export
frameArity : FrameKind -> Nat
frameArity f = (frameKindInfo f).operandArity

public export
data FrameAccess : Type -> (a : Type) -> (0 kind : FrameKind) -> (0 xs : List a) -> Type where
  FrameEnter  : Nat -> FrameAccess p a FramePush []
  FrameCursor : FrameAccess p a FrameTop []
  FrameLeave  : Nat -> FrameAccess p a FramePop []
  FrameRead   : p -> Nat -> FrameAccess p a FrameFieldLoad [base]
  FrameWrite  : p -> Nat -> a -> FrameAccess p a FrameFieldStore [base, value]

public export
frameAccess : (a -> Maybe p) -> (kind : FrameKind) -> Nat -> Ty -> (xs : List a) ->
              Maybe (FrameAccess p a kind xs)
frameAccess _    FramePush       n   (TInt W64 Signed) []     = Just (FrameEnter n)
frameAccess _    FrameTop        0   (TInt W64 Signed) []     = Just FrameCursor
frameAccess _    FramePop        n   TUnit             []     = Just (FrameLeave n)
frameAccess addr FrameFieldLoad  off _                 [b]    = map (\p => FrameRead p off) (addr b)
frameAccess addr FrameFieldStore off TUnit             [b, v] = map (\p => FrameWrite p off v) (addr b)
frameAccess _    _               _   _                 _      = Nothing

public export
frameAddress : Ty -> Maybe ()
frameAddress ty = case decEqTy ty (TInt W64 Signed) of
  Yes _ => Just ()
  No  _ => Nothing

public export
frameSignature : FrameKind -> Nat -> Ty -> List Ty -> Bool
frameSignature kind off result operands = isJust (frameAccess frameAddress kind off result operands)

public export
0 frameArityOf : (access : Maybe (FrameAccess p a kind xs)) -> isJust access = True ->
                 frameArity kind = length xs
frameArityOf (Just (FrameEnter _))    _ = Refl
frameArityOf (Just FrameCursor)       _ = Refl
frameArityOf (Just (FrameLeave _))    _ = Refl
frameArityOf (Just (FrameRead _ _))   _ = Refl
frameArityOf (Just (FrameWrite _ _ _)) _ = Refl
frameArityOf Nothing Refl impossible

public export
data RegionKind
  = RgnFnBody | RgnJoin | RgnLoop | RgnSwitchArm
  | RgnLambda | RgnMemo | RgnArrayBody | RgnRangeBody
  | RgnReduceBody | RgnUpdateBody

public export
rgnKindInfo : (op : RegionKind) -> WireSymbol op
rgnKindInfo RgnFnBody     = TagByte 0 "fn"
rgnKindInfo RgnJoin       = TagByte 1 "join"
rgnKindInfo RgnLoop       = TagByte 2 "loop"
rgnKindInfo RgnSwitchArm  = TagByte 3 "arm"
rgnKindInfo RgnLambda     = TagByte 4 "lam"
rgnKindInfo RgnMemo       = TagByte 5 "memo"
rgnKindInfo RgnArrayBody  = TagByte 6 "arr"
rgnKindInfo RgnRangeBody  = TagByte 7 "range"
rgnKindInfo RgnReduceBody = TagByte 8 "reduce"
rgnKindInfo RgnUpdateBody = TagByte 9 "upd"

public export
rgnKindCode : RegionKind -> Bits8
rgnKindCode r = (rgnKindInfo r).wireByte

public export
allRegionKinds : List RegionKind
allRegionKinds =
  [ RgnFnBody, RgnJoin, RgnLoop, RgnSwitchArm, RgnLambda
  , RgnMemo, RgnArrayBody, RgnRangeBody, RgnReduceBody, RgnUpdateBody
  ]

public export
rgnKindFromCode : Bits8 -> Maybe RegionKind
rgnKindFromCode = decodeCodeTable rgnKindCode allRegionKinds

public export
0 rgnKindFromCodeCanon : (b : Bits8) -> (r : RegionKind) -> rgnKindFromCode b = Just r -> rgnKindCode r = b
rgnKindFromCodeCanon = decodeCodeTableCanon rgnKindCode allRegionKinds

public export
Eq RegionKind where
  a == b = rgnKindCode a == rgnKindCode b

public export
rgnKindName : RegionKind -> String
rgnKindName r = (rgnKindInfo r).mnemonic
