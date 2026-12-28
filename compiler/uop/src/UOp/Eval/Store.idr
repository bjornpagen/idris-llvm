-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A single kind-indexed object table, frame stack and observable log.
||| The store can be inspected without importing the execution loop.
module UOp.Eval.Store

import Data.List
import Data.Maybe
import Decidable.Equality
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import public UOp.Value

%default total

||| Nominal constructor identity pairing a sum type ID with a constructor tag.
public export
record CtorTag where
  constructor MkCtorTag
  sumId  : Nat
  ctorId : Nat

public export
Eq CtorTag where
  a == b = a.sumId == b.sumId && a.ctorId == b.ctorId

||| Observable eager-semantics trace event.
||| Crash payloads are typed per variant so mismatched cause/detail pairs are unrepresentable.
||| Opaque external/device boundary interaction recorded verbatim in the trace.
public export
data OpaqueOp
  = OpqExt External
  | OpqSync Sync
  | OpqShuffle ShuffleMode

public export
Eq OpaqueOp where
  OpqExt a     == OpqExt b     = a == b
  OpqSync a    == OpqSync b    = a == b
  OpqShuffle a == OpqShuffle b = a == b
  _            == _            = False

public export
Show OpaqueOp where
  show (OpqExt e)     = "ext(" ++ externalName e ++ ")"
  show (OpqSync s)    = "sync(" ++ show s ++ ")"
  show (OpqShuffle s) = "shuffle(" ++ show s ++ ")"

public export
opaqueEffects : OpaqueOp -> Effects
opaqueEffects (OpqExt (BuiltinCall s)) = (builtinExtSym s).effects
opaqueEffects (OpqExt (RustCall _))    = MkEffects True True True False True
opaqueEffects (OpqSync _)              = (opSpec OpSync).intrinsicEff
opaqueEffects (OpqShuffle _)           = (opSpec OpShuffle).intrinsicEff

||| Authoritative checked opaque action in `imports`.
||| Delegates external signatures directly to `UOp.ExtSym.parseExternalCall`
||| (single upstream signature authority) and enforces `UOp.Arena`'s sync and
||| shuffle operand/result rules (`[] -> TUnit`, `[valTy, TInt w sg] -> valTy`).
public export
data CheckedOpaque : (0 imports : RustRegistry) -> OpaqueOp -> List Ty -> Ty -> Type where
  CheckedSync :
    (s : Sync) ->
    CheckedOpaque imports (OpqSync s) [] TUnit
  CheckedShuffle :
    (m : ShuffleMode) -> (valTy : Ty) -> (w : Width) -> (sg : Signedness) ->
    CheckedOpaque imports (OpqShuffle m) [valTy, TInt w sg] valTy
  CheckedBuiltinOp :
    (s : BuiltinSym) -> (argTys : List Ty) ->
    (0 parsed : parseExternalCall imports (BuiltinCall s) argTys (builtinExtSym s).ret = Right (CheckedBuiltin s)) ->
    CheckedOpaque imports (OpqExt (BuiltinCall s)) argTys (builtinExtSym s).ret
  CheckedRustOp :
    (nm : String) -> (leaf : RustLeaf) ->
    (0 parsed : parseExternalCall imports (RustCall nm) leaf.operands leaf.result = Right (CheckedRust leaf)) ->
    CheckedOpaque imports (OpqExt (RustCall nm)) leaf.operands leaf.result

public export
data Event
  = EvStdout String
  | EvExit Int
  | EvCrash CrashCause Loc
  | EvCrashMsg Loc String
  | EvCrashExit Loc Integer
  | EvOpaque OpaqueOp (List Val) Ty

public export
eqVals : List Val -> List Val -> Bool
eqVals [] [] = True
eqVals (x :: xs) (y :: ys) = eqVal x y && eqVals xs ys
eqVals _ _ = False

public export
Eq Event where
  EvStdout a         == EvStdout b         = a == b
  EvExit a           == EvExit b           = a == b
  EvCrash c1 l1      == EvCrash c2 l2      = c1 == c2 && l1 == l2
  EvCrashMsg l1 a    == EvCrashMsg l2 b    = l1 == l2 && a == b
  EvCrashExit l1 a   == EvCrashExit l2 b   = l1 == l2 && a == b
  EvOpaque o1 a1 t1  == EvOpaque o2 a2 t2  = o1 == o2 && eqVals a1 a2 && t1 == t2
  _                  == _                  = False

public export
Show Event where
  show (EvStdout s)        = "stdout(" ++ show s ++ ")"
  show (EvExit c)          = "exit(" ++ show c ++ ")"
  show (EvCrash c l)       = "crash(" ++ show c ++ "@" ++ show l ++ ")"
  show (EvCrashMsg l m)    = "crash(" ++ show CrashUserMessage ++ "@" ++ show l ++ ", " ++ show m ++ ")"
  show (EvCrashExit l n)   = "crash(" ++ show CrashExitStatusOutOfRange ++ "@" ++ show l ++ ", " ++ show n ++ ")"
  show (EvOpaque op vs ty) = "opaque(" ++ show op ++ ", " ++ show vs ++ " : " ++ show ty ++ ")"

||| An unwritten slot or one borrowed by ARRAY_UPDATE cannot be read or dropped.
public export
data ArraySlot : Ty -> Type where
  SlotVal     : Value e -> ArraySlot e
  SlotVacated : ArraySlot e

||| A field holds a value, or is still open: then the destination has the value.
public export
data Field = Whole Val | Open (Addr Holes)

public export
data Contents : Kind -> Type where
  Cell    : CtorTag -> List Field -> Contents Cells
  Slots   : List (ArraySlot e) -> Contents (Arrays e)
  -- A region number belongs to the creator, even when the memo escapes.
  Delayed : FnGraph -> RegionId -> List Val -> Contents (Memos t)
  Forcing : Contents (Memos t)
  Forced  : Value t -> Contents (Memos t)
  ||| A write-once destination, empty until its one write.
  Hole    : Maybe Val -> Contents Holes

||| `Live 0` has one owner, `Live extra` has `S extra`. Nobody owns a static
||| object. A token holds the storage of a reset cell, not its fields.
public export
data State : Kind -> Type where
  Live   : (extra : Nat) -> Contents k -> State k
  Static : Contents k -> State k
  Token  : CtorTag -> List Field -> State Cells
  Dead   : State k

||| Where a type did not fit.
public export
data Site = Node UOpId | Entering RegionId | Leaving RegionId

public export
Eq Site where
  Node a     == Node b     = a == b
  Entering a == Entering b = a == b
  Leaving a  == Leaving b  = a == b
  _          == _          = False

public export
Show Site where
  show (Node u)     = "v" ++ show u
  show (Entering r) = "the arguments of r" ++ show r
  show (Leaving r)  = "the result of r" ++ show r

||| Closed machine fault type (zero string payloads; prose rendered solely in `Show`).
public export
data MachineFault : Type where
  FaultMissing            : Addr k -> MachineFault
  FaultUseAfterFree       : Addr k -> MachineFault
  FaultDoubleFree         : Addr k -> MachineFault
  FaultBadFreeCount       : Addr k -> Nat -> MachineFault
  FaultUnshareOnUnique    : Addr k -> MachineFault
  FaultDropStatic         : Addr k -> MachineFault
  FaultPrematureHoleRead  : Addr Holes -> MachineFault
  FaultDoubleHoleFill     : Addr Holes -> MachineFault
  FaultVacatedSlotRead    : Addr (Arrays e) -> Integer -> MachineFault
  FaultFrameUnderflow     : MachineFault
  FaultFrameOutOfBounds   : Integer -> MachineFault
  FaultOutOfBounds        : Addr (Arrays e) -> Integer -> MachineFault
  FaultFieldOutOfBounds   : Nat -> MachineFault
  FaultMemoryLeak         : Nat -> MachineFault
  FaultMissingNode        : UOpId -> MachineFault
  FaultMissingRegion      : RegionId -> MachineFault
  FaultMissingFn          : UOpId -> MachineFault
  FaultUninitializedFrame : Integer -> MachineFault
  FaultUnimplementedExt   : External -> MachineFault
  FaultDropNullToken      : MachineFault
  FaultTokenDropKind      : DropKind -> MachineFault
  FaultLinearDup          : MachineFault
  FaultNegativeAlloc      : Integer -> MachineFault
  FaultIllTyped           : Site -> MachineFault
  FaultScalar             : ScalarFault -> MachineFault
  FaultUnestablished      : UOpId -> MachineFault
  FaultMisplaced          : Op -> MachineFault
  FaultNoTeam             : MachineFault
  FaultOccupiedSlot       : Integer -> MachineFault
  FaultMissingToken       : MachineFault
  FaultWrongCell          : CtorTag -> MachineFault
  FaultSettledField       : Nat -> MachineFault
  FaultReleaseCycle       : MachineFault
  FaultDemandCycle        : UOpId -> MachineFault
  FaultOutOfFuel          : MachineFault

public export
Eq MachineFault where
  FaultMissing a            == FaultMissing b            = a.number == b.number
  FaultUseAfterFree a       == FaultUseAfterFree b       = a.number == b.number
  FaultDoubleFree a         == FaultDoubleFree b         = a.number == b.number
  FaultBadFreeCount a n1    == FaultBadFreeCount b n2    = a.number == b.number && n1 == n2
  FaultUnshareOnUnique a    == FaultUnshareOnUnique b    = a.number == b.number
  FaultDropStatic a         == FaultDropStatic b         = a.number == b.number
  FaultPrematureHoleRead a  == FaultPrematureHoleRead b  = a == b
  FaultDoubleHoleFill a     == FaultDoubleHoleFill b     = a == b
  FaultVacatedSlotRead a i1 == FaultVacatedSlotRead b i2 = a.number == b.number && i1 == i2
  FaultFrameUnderflow       == FaultFrameUnderflow       = True
  FaultFrameOutOfBounds a   == FaultFrameOutOfBounds b   = a == b
  FaultOutOfBounds a i1     == FaultOutOfBounds b i2     = a.number == b.number && i1 == i2
  FaultFieldOutOfBounds i   == FaultFieldOutOfBounds j   = i == j
  FaultMemoryLeak a         == FaultMemoryLeak b         = a == b
  FaultMissingNode a        == FaultMissingNode b        = a == b
  FaultMissingRegion a      == FaultMissingRegion b      = a == b
  FaultMissingFn a          == FaultMissingFn b          = a == b
  FaultUninitializedFrame a == FaultUninitializedFrame b = a == b
  FaultUnimplementedExt a   == FaultUnimplementedExt b   = a == b
  FaultDropNullToken        == FaultDropNullToken        = True
  FaultTokenDropKind a      == FaultTokenDropKind b      = a == b
  FaultLinearDup            == FaultLinearDup            = True
  FaultNegativeAlloc a      == FaultNegativeAlloc b      = a == b
  FaultIllTyped a           == FaultIllTyped b           = a == b
  FaultScalar a             == FaultScalar b             = a == b
  FaultUnestablished a      == FaultUnestablished b      = a == b
  FaultMisplaced a          == FaultMisplaced b          = a == b
  FaultNoTeam               == FaultNoTeam               = True
  FaultOccupiedSlot a       == FaultOccupiedSlot b       = a == b
  FaultMissingToken         == FaultMissingToken         = True
  FaultWrongCell a          == FaultWrongCell b          = a == b
  FaultSettledField a       == FaultSettledField b       = a == b
  FaultReleaseCycle         == FaultReleaseCycle         = True
  FaultDemandCycle a        == FaultDemandCycle b        = a == b
  FaultOutOfFuel            == FaultOutOfFuel            = True
  _                         == _                         = False

public export
Show MachineFault where
  show (FaultMissing a)            = "missing object " ++ show a
  show (FaultUseAfterFree a)       = "use-after-free " ++ show a
  show (FaultDoubleFree a)         = "double-free " ++ show a
  show (FaultBadFreeCount a n)     = "bad-free " ++ show a ++ " rc=" ++ show n
  show (FaultUnshareOnUnique a)    = "unshare-on-unique " ++ show a
  show (FaultDropStatic a)         = "bad-free static " ++ show a
  show (FaultPrematureHoleRead a)  = "premature-hole-read " ++ show a
  show (FaultDoubleHoleFill a)     = "double-hole-fill " ++ show a
  show (FaultVacatedSlotRead a i)  = "vacated-slot-read arr" ++ show a ++ "[" ++ show i ++ "]"
  show FaultFrameUnderflow         = "frame-stack-underflow"
  show (FaultFrameOutOfBounds o)   = "frame-out-of-bounds +" ++ show o
  show (FaultOutOfBounds a i)      = "out-of-bounds arr" ++ show a ++ "[" ++ show i ++ "]"
  show (FaultFieldOutOfBounds i)   = "field-out-of-bounds ." ++ show i
  show (FaultMemoryLeak n)         = "memory-leak: " ++ show n ++ " live resources"
  show (FaultMissingNode u)        = "missing node v" ++ show u
  show (FaultMissingRegion r)      = "missing region r" ++ show r
  show (FaultMissingFn u)          = "missing callee at v" ++ show u
  show (FaultUninitializedFrame o) = "uninitialized frame field +" ++ show o
  show (FaultUnimplementedExt e)   = "unimplemented ext @" ++ externalName e
  show FaultDropNullToken          = "drop.token on null token"
  show (FaultTokenDropKind dk)     = "invalid drop." ++ dropKindName dk ++ " on token/value"
  show FaultLinearDup              = "dup on strictly linear value"
  show (FaultNegativeAlloc n)      = "negative allocation size " ++ show n
  show (FaultIllTyped site)        = "ill-typed at " ++ show site
  show (FaultScalar why)           = show why
  show (FaultUnestablished u)      = "unestablished result v" ++ show u
  show (FaultMisplaced op)         = "no place for " ++ show op
  show FaultNoTeam                 = "scalar evaluation cannot rendezvous a GPU team"
  show (FaultOccupiedSlot i)       = "refilled an occupied slot [" ++ show i ++ "]"
  show FaultMissingToken           = "the step needs the storage of a unique cell"
  show (FaultWrongCell tag)        = "the storage of #" ++ show tag.sumId ++ "." ++ show tag.ctorId ++ " does not fit"
  show (FaultSettledField i)       = "no destination in field ." ++ show i
  show FaultReleaseCycle           = "internal error: release exceeded live-object bound"
  show (FaultDemandCycle u)        = "internal error: pure demand exceeded acyclic bound at v" ++ show u
  show FaultOutOfFuel              = "out of fuel"

||| A value read back with its type is the one asked for, or the graph is ill typed.
public export
found : (t : Ty) -> Site -> Val -> Either MachineFault (Value t)
found t site (u ** v) = case decEqTy u t of
  Yes Refl => Right v
  No _     => Left (FaultIllTyped site)

-- A frame owns the byte range from the previous top to this one.
-- Keep a logical value only for each initialized field start.
public export
record EvalFrame where
  constructor MkEvalFrame
  endByte : Integer
  fields  : List (Integer, Val)

public export
HeapRows : Type
HeapRows = List (Nat, (k : Kind ** State k))

public export
record Heap where
  constructor MkHeap
  next       : Nat
  objects    : HeapRows
  cafs       : List (CtorTag, (e : Ty ** Addr (Arrays e)))
  frames     : List EvalFrame
  traceRev   : List Event
  allocsMade : Nat
  rcOpsCount : Nat
  ||| The sums that the layout copies by value: no step counts or frees them.
  uncounted  : List Nat

-- A token still owns its bytes, and a destination its write. Nobody owes the
-- release of a static object.
public export
held : State k -> Bool
held (Live _ _)  = True
held (Token _ _) = True
held (Static _)  = False
held Dead        = False

public export
owed : HeapRows -> Nat
owed [] = 0
owed ((_, (_ ** s)) :: rest) = ifThenElse (held s) 1 0 + owed rest

||| Objects not yet released, read off the table: no step keeps a count.
public export
(.liveAllocCount) : Heap -> Nat
h.liveAllocCount = owed h.objects

public export
heapTrace : Heap -> List Event
heapTrace h = reverse h.traceRev

public export
heapStdout : Heap -> List String
heapStdout h = foldl (\out, ev => case ev of EvStdout s => s :: out; _ => out) [] h.traceRev

-- Checked heap primitive operations

public export
setAssoc : Eq k => k -> v -> List (k, v) -> List (k, v)
setAssoc k v [] = [(k, v)]
setAssoc k v ((k', v') :: rest) =
  if k == k' then (k', v) :: rest else (k', v') :: setAssoc k v rest

public export
headRowTy : {0 k, kind : Kind} -> Maybe (kind = k) -> Addr k -> State kind -> Either MachineFault (State k)
headRowTy Nothing a _ = Left (FaultMissing a)
headRowTy (Just Refl) _ st = Right st

public export
lookupToRow : {k : Kind} -> Addr k -> Maybe (j : Kind ** State j) -> Either MachineFault (State k)
lookupToRow a Nothing = Left (FaultMissing a)
lookupToRow a (Just (kind ** s)) = headRowTy (sameKind kind k) a s

public export
rowAt : {k : Kind} -> Addr k -> HeapRows -> Either MachineFault (State k)
rowAt a rows = lookupToRow a (lookup a.number rows)

public export
stateAt : {k : Kind} -> Addr k -> Heap -> Either MachineFault (State k)
stateAt a h = rowAt a h.objects

public export
put : {k : Kind} -> Addr k -> State k -> Heap -> Heap
put a s h = { objects := setAssoc a.number (k ** s) h.objects } h

||| An object in use: what it holds, and the heap with that replaced.
public export
contents : {k : Kind} -> Addr k -> Heap -> Either MachineFault (Contents k, Contents k -> Heap)
contents a h = case stateAt a h of
  Left err => Left err
  Right (Live extra c) => Right (c, \new => put a (Live extra new) h)
  Right (Static c)     => Right (c, \new => put a (Static new) h)
  Right (Token _ _)    => Left (FaultUseAfterFree a)
  Right Dead           => Left (FaultUseAfterFree a)

public export
allKeysBelow : Nat -> List (Nat, a) -> Bool
allKeysBelow _ [] = True
allKeysBelow bound ((k, _) :: rest) = k < bound && allKeysBelow bound rest

public export
noDupNats : List Nat -> Bool
noDupNats [] = True
noDupNats (x :: xs) = not (elem x xs) && noDupNats xs

public export
distinctKeysBelow : Nat -> List (Nat, a) -> Bool
distinctKeysBelow bound rows = allKeysBelow bound rows && noDupNats (map fst rows)

public export
disjointNats : List Nat -> List Nat -> Bool
disjointNats xs ys = all (\x => not (elem x ys)) xs
