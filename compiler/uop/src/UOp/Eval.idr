-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Executable semantics for typed and decoded functions.
|||
||| Models the checked runtime contract directly:
||| - Every value is indexed by its type (`UOp.Value`), so no step asks what kind of
|||   value it has. A step compares the types of its operands and its result with its
|||   instruction once, on entry, and faults with `FaultIllTyped` or goes on with the
|||   equalities. The checker's verdict on a graph does not contain them: it answers
|||   yes or no. The same comparison (`found`) meets each value that comes back with
|||   its type only: a region's arguments and result, and what was in a constructor
|||   field, a destination or a frame word, because a sum's type does not list the
|||   types of its fields.
||| - One table of heap objects, addresses that say what they hold, and strictly
|||   positive live reference counts (`rc = S extra >= 1`).
||| - Closed typed `MachineFault` (zero string payloads), exhaustive drop/dup/op
|||   dispatch, UAF / double-free / bad-free / unshare-on-unique / premature-hole-read /
|||   double-hole-fill / blackhole-memo / frame-underflow / leak detection.
||| - Structurally recursive statement spines and linearly threaded activation fuel.
module UOp.Eval

import Control.WellFounded
import Data.Bits
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Data.Vect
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
record Heap where
  constructor MkHeap
  next       : Nat
  objects    : List (Nat, (k : Kind ** State k))
  cafs       : List (CtorTag, (e : Ty ** Addr (Arrays e)))
  frames     : List EvalFrame
  traceRev   : List Event
  allocsMade : Nat
  rcOpsCount : Nat
  ||| The sums that the layout copies by value: no step counts or frees them.
  uncounted  : List Nat

public export
emptyHeap : Heap
emptyHeap = MkHeap 1 [] [] [] [] 0 0 []

-- A token still owns its bytes, and a destination its write. Nobody owes the
-- release of a static object.
public export
held : State k -> Bool
held (Live _ _)  = True
held (Token _ _) = True
held (Static _)  = False
held Dead        = False

public export
owed : List (Nat, (k : Kind ** State k)) -> Nat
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
heapStdout h = mapMaybe (\case EvStdout s => Just s; _ => Nothing) (heapTrace h)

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
rowAt : {k : Kind} -> Addr k -> List (Nat, (j : Kind ** State j)) -> Either MachineFault (State k)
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
place : {k : Kind} -> State k -> Heap -> (Addr k, Heap)
place s h = (At h.next, { next $= S, objects $= ((h.next, (k ** s)) ::) } h)

public export
allocate : {k : Kind} -> Contents k -> Heap -> (Addr k, Heap)
allocate c h = place (Live 0 c) ({ allocsMade $= S } h)

public export
allocCell : Nat -> Nat -> List Val -> Heap -> (Addr Cells, Heap)
allocCell sid cid fs = allocate (Cell (MkCtorTag sid cid) (map Whole fs))

public export
allocStaticCell : CtorTag -> List Val -> Heap -> (Addr Cells, Heap)
allocStaticCell tag fs = place (Static (Cell tag (map Whole fs)))

public export
allocArray : {e : Ty} -> List (Value e) -> Heap -> (Addr (Arrays e), Heap)
allocArray elems = allocate (Slots (map SlotVal elems))

public export
allocMemo : {t : Ty} -> Contents (Memos t) -> Heap -> (Addr (Memos t), Heap)
allocMemo = allocate

public export
allocHole : Heap -> (Addr Holes, Heap)
allocHole = place (Live 0 (Hole Nothing))

-- A constructor without fields has no payload, including when the target keeps
-- a static tag header. An uncounted sum is copied with its fields.
plain : CtorTag -> List Field -> Heap -> Maybe (List Val)
plain _ [] _ = Just []
plain tag fs h = if elem tag.sumId h.uncounted then traverse (\case Whole v => Just v; Open _ => Nothing) fs else Nothing

-- Other closed constants get an address but no dynamic credit.
construct : Formation -> (tag : CtorTag) -> List Field -> Heap -> (Value (TSum tag.sumId), Heap)
construct kind tag fs h = case plain tag fs h of
  Just vs => (VPlain tag.sumId tag.ctorId vs, h)
  Nothing => mapFst VCell $ case kind of
    StaticCell     => place (Static (Cell tag fs)) h
    FreshCell      => allocate (Cell tag fs) h
    OpenFields _ _ => allocate (Cell tag fs) h

-- A CAF is a permanent root. Only its contents participate in ownership
-- transfer. Re-entering the same initializer never resets a cached value.
activateCaf : CtorTag -> Heap -> ((e : Ty ** Addr (Arrays e)), Heap)
activateCaf tag h = case lookup tag h.cafs of
  Just root => (root, h)
  Nothing =>
    let (a, h1) = place (Static (Slots [SlotVal (VPlain tag.sumId tag.ctorId [])])) h
        root = (TSum tag.sumId ** a)
    in (root, { cafs $= ((tag, root) ::) } h1)

public export
fillHole : Addr Holes -> Val -> Heap -> Either MachineFault Heap
fillHole a v h = stateAt a h >>= \case
  Live extra (Hole Nothing) => Right (put a (Live extra (Hole (Just v))) h)
  _ => Left (FaultDoubleHoleFill a)

public export
peekHole : Addr Holes -> Heap -> Either MachineFault Val
peekHole a h = do
  (Hole v, _) <- contents a h
  maybe (Left (FaultPrematureHoleRead a)) Right v

public export
takeHole : Addr Holes -> Heap -> Either MachineFault (Val, Heap)
takeHole a h = map (, put a Dead h) (peekHole a h)

public export
slotOf : Integer -> List (ArraySlot e) -> Maybe (ArraySlot e)
slotOf i slots = if i < 0 then Nothing else getAt (cast i) slots

public export
slotIn : Addr (Arrays e) -> Integer -> List (ArraySlot e) -> (Contents (Arrays e) -> Heap) ->
         Either MachineFault (ArraySlot e, ArraySlot e -> Heap)
slotIn a i slots replace = case slotOf i slots of
  Nothing   => Left (FaultOutOfBounds a i)
  Just slot => Right (slot, \new => replace (Slots (let (pre, rest) = splitAt (cast i) slots in pre ++ new :: drop 1 rest)))

||| The slot at an index, and the heap with it replaced.
public export
slotAt : {e : Ty} -> Addr (Arrays e) -> Integer -> Heap -> Either MachineFault (ArraySlot e, ArraySlot e -> Heap)
slotAt a i h = case contents a h of
  Left err => Left err
  Right (Slots slots, replace) => slotIn a i slots replace

||| A slot that holds a value. The caller replaces it, or only looks.
public export
heldSlot : {e : Ty} -> Addr (Arrays e) -> Integer -> Heap -> Either MachineFault (Value e, ArraySlot e -> Heap)
heldSlot a i h = do
  (SlotVal v, replace) <- slotAt a i h
    | (SlotVacated, _) => Left (FaultVacatedSlotRead a i)
  Right (v, replace)

||| Atomic slot <-> SSA value exchange: returns old value, 0 hidden release, 0 allocs.
public export
exchangeSlot : {e : Ty} -> Heap -> Addr (Arrays e) -> Integer -> Value e -> Either MachineFault (Value e, Heap)
exchangeSlot h a i new = map (\(old, replace) => (old, replace (SlotVal new))) (heldSlot a i h)

||| Refill a vacated slot at the end of `ARRAY_UPDATE`.
refillSlot : {e : Ty} -> Heap -> Addr (Arrays e) -> Integer -> Value e -> Either MachineFault Heap
refillSlot h a i new = do
  (SlotVacated, replace) <- slotAt a i h
    | (SlotVal _, _) => Left (FaultOccupiedSlot i)
  Right (replace (SlotVal new))

||| What a value owes the heap. An inline closure owns its captures but
||| occupies no address. Builders, destinations and tokens have one consumer.
public export
data Owns : Val -> Type where
  Plain       : Owns v
  Credit      : {k : Kind} -> Addr k -> Owns v
  Inline      : Owns (_ ** VPlain sid cid vs)
  Captures    : Owns (_ ** VClosure fg r vs)
  Writer      : Owns v
  Destination : Addr Holes -> Owns v
  Storage     : Maybe (Addr Cells) -> Owns v

public export
owns : (v : Val) -> Owns v
owns (_ ** VUnit)          = Plain
owns (_ ** VBool _)        = Plain
owns (_ ** VBits _ _ _)    = Plain
owns (_ ** VF64 _)         = Plain
owns (_ ** VF32 _)         = Plain
owns (_ ** VF16 _)         = Plain
owns (_ ** VBF16 _)        = Plain
owns (_ ** VChar _)        = Plain
owns (_ ** VFin _ _)       = Plain
owns (_ ** VBig _)         = Plain
owns (_ ** VStr _)         = Plain
owns (_ ** VPlain _ _ _)   = Inline
owns (_ ** VCell a)        = Credit a
owns (_ ** VArray _ a)     = Credit a
owns (_ ** VView a _ _)    = Credit a
owns (_ ** VMemo a)        = Credit a
owns (_ ** VClosure _ _ _) = Captures
owns (_ ** VBuilder _)     = Writer
owns (_ ** VHole a)        = Destination a
owns (_ ** VToken a)       = Storage a

||| Exhaustive retention over all runtime values; duplicating a strictly linear
||| capability (`VToken`, `VHole`, `VBuilder`) faults with `FaultLinearDup`.
public export
dupVal : Val -> Heap -> Either MachineFault Heap
dupAll : List Val -> Heap -> Either MachineFault Heap

dupVal v h with (owns v)
  dupVal _ h | Plain = Right h
  dupVal _ h | Credit a = case stateAt a h of
    Left err => Left err
    Right (Live extra c) => Right (put a (Live (S extra) c) ({ rcOpsCount $= S } h))
    Right (Static _)     => Right h
    Right (Token _ _)    => Left (FaultUseAfterFree a)
    Right Dead           => Left (FaultUseAfterFree a)
  dupVal (_ ** VPlain _ _ vs) h | Inline = dupAll vs h
  dupVal (_ ** VClosure _ _ vs) h | Captures = dupAll vs h
  dupVal _ _ | Writer        = Left FaultLinearDup
  dupVal _ _ | Destination _ = Left FaultLinearDup
  dupVal _ _ | Storage _     = Left FaultLinearDup

dupAll [] h = Right h
dupAll (v :: vs) h = dupVal v h >>= dupAll vs

public export
isUniqueVal : Val -> Heap -> Either MachineFault Bool
isUniqueVal v h = case owns v of
  Credit a      => stateAt a h >>= \case
    Live extra _ => Right (extra == 0)
    Static _     => Right False
    _            => Left (FaultUseAfterFree a)
  _ => Right False

||| Detach the storage. Only a non-null token carries a payload for
||| the instruction to release or transfer to its established projections.
||| - Unique (`extra == 0`): transitions cell to `Token`, yields `VToken (Just a)` (0 allocs).
||| - Shared (`extra == S k`): decrements `extra` to `k`, leaves original intact, yields `VToken Nothing`.
||| - Static or atom: yields `VToken Nothing`.
public export
resetCell : Value (TSum sid) -> Heap -> Either MachineFault (Maybe (Addr Cells), Heap)
resetCell (VPlain _ _ _) h = Right (Nothing, h)
resetCell (VCell a) h = stateAt a h >>= \case
  Live Z (Cell tag fs) => Right (Just a, put a (Token tag fs) h)
  Live (S k) c => Right (Nothing, put a (Live k c) ({ rcOpsCount $= S } h))
  Static _ => Right (Nothing, h)
  _ => Left (FaultUseAfterFree a)

-- Only the storage is held. Its old bytes are available for skipped
-- writes but never carry another credit for the children.
public export
tokenPayload : Addr Cells -> Heap -> Either MachineFault (CtorTag, List Field)
tokenPayload a h = stateAt a h >>= \case
  Token tag fs => Right (tag, fs)
  Dead         => Left (FaultUseAfterFree a)
  Live extra _ => Left (FaultBadFreeCount a (S extra))
  Static _     => Left (FaultDropStatic a)

public export
data ValueDropKind = VDFull | VDUniqueDeep | VDUnshare

valueDropToKind : ValueDropKind -> DropKind
valueDropToKind VDFull       = DropFull
valueDropToKind VDUniqueDeep = DropUniqueDeep
valueDropToKind VDUnshare    = DropUnshare

||| Free the storage that a token holds. Only a nullable token may hold none.
public export
dropToken : (nullable : Bool) -> Maybe (Addr Cells) -> Heap -> Either MachineFault Heap
dropToken nullable Nothing h = if nullable then Right h else Left FaultDropNullToken
dropToken _ (Just a) h = case tokenPayload a h of
  Left (FaultUseAfterFree _) => Left (FaultDoubleFree a)
  Left err => Left err
  Right _ => Right (put a Dead h)

-- Give up one credit: the owners left beside this one, or `Nothing` when it
-- was the last and the storage goes. A static drop of a unique value was
-- proved, so it counts no RC operation.
releaseCredit : ValueDropKind -> Addr k -> Nat -> Heap -> Either MachineFault (Maybe Nat, Heap)
releaseCredit VDUnshare    a Z     _ = Left (FaultUnshareOnUnique a)
releaseCredit VDUniqueDeep a (S k) _ = Left (FaultBadFreeCount a (S (S k)))
releaseCredit VDUniqueDeep _ Z     h = Right (Nothing, h)
releaseCredit VDFull       _ Z     h = Right (Nothing, { rcOpsCount $= S } h)
releaseCredit VDFull       _ (S k) h = Right (Just k, { rcOpsCount $= S } h)
releaseCredit VDUnshare    _ (S k) h = Right (Just k, { rcOpsCount $= S } h)

public export
fieldToVal : Field -> Val
fieldToVal (Whole v) = v
fieldToVal (Open a)  = (THolePtr TUnit ** VHole a)

public export
slotToVal : {e : Ty} -> ArraySlot e -> Maybe Val
slotToVal (SlotVal v) = Just (e ** v)
slotToVal SlotVacated = Nothing

-- What goes when the object goes. An open field names its destination, whose type a drop never reads.
public export
children : {k : Kind} -> Contents k -> List Val
children (Cell _ fs)        = map fieldToVal fs
children {k = Arrays e} (Slots slots) = mapMaybe (slotToVal {e}) slots
children (Delayed _ _ caps) = caps
children Forcing            = []
children {k = Memos t} (Forced v) = [(t ** v)]
children (Hole v)           = toList v

-- Only a freed object spends a heap step. Captures descend structurally.
release : Nat -> ValueDropKind -> Val -> Heap -> Either MachineFault Heap
releaseAll : Nat -> List Val -> Heap -> Either MachineFault Heap
free : {k : Kind} -> Nat -> Addr k -> Contents k -> Heap -> Either MachineFault Heap

releaseAll _ [] h = Right h
releaseAll bound [v] h = release bound VDFull v h
releaseAll bound (v :: vs) h = release bound VDFull v h >>= releaseAll bound vs

free Z _ _ _ = Left FaultReleaseCycle
free (S bound) a c h = releaseAll bound (children c) (put a Dead h)

release bound dk v h with (owns v)
  release _ _ _ h | Plain = Right h
  release _ _ _ h | Writer = Right h
  release _ dk _ _ | Storage _ = Left (FaultTokenDropKind (valueDropToKind dk))
  release bound _ (_ ** VPlain _ _ vs) h | Inline = releaseAll bound vs h
  release bound _ (_ ** VClosure _ _ vs) h | Captures = releaseAll bound vs h
  release _ VDUnshare _ _ | Destination a = Left (FaultUnshareOnUnique a)
  release bound _ _ h | Destination a = stateAt a h >>= \case
    Live _ (Hole Nothing)  => Left (FaultPrematureHoleRead a)
    Live _ (Hole (Just v)) => free bound a (Hole (Just v)) h
    Static _               => Left (FaultDropStatic a)
    Dead                   => Left (FaultDoubleFree a)
  release bound dk _ h | Credit a = stateAt a h >>= \case
    Dead => Left (FaultDoubleFree a)
    Token _ _ => Left (case dk of VDUnshare => FaultUseAfterFree a; _ => FaultDoubleFree a)
    Static _ => case dk of VDFull => Right h; VDUnshare => Right h; VDUniqueDeep => Left (FaultDropStatic a)
    Live extra c => releaseCredit dk a extra h >>= \case
      (Nothing, h1) => free bound a c h1
      (Just k, h1)  => Right (put a (Live k c) h1)

public export
isPlainVal : Val -> Bool
isPlainVal v = case owns v of Plain => True; Writer => True; _ => False

freeNode : {k : Kind} -> Addr k -> Contents k -> Heap -> Either MachineFault Heap
freeNode a c h =
  let h1 = put a Dead h
      cs = children c
  in if all isPlainVal cs then Right h1
     else releaseAll h1.liveAllocCount cs h1

dropVals : List Val -> Heap -> Either MachineFault Heap

||| O(1) on scalars, writers, static objects, shared decrements, and leaf frees;
||| scans `liveAllocCount` only when freeing an object holding non-plain children.
public export
dropVal : ValueDropKind -> Val -> Heap -> Either MachineFault Heap
dropVal dk v h with (owns v)
  dropVal _ _ h | Plain = Right h
  dropVal _ _ h | Writer = Right h
  dropVal dk _ _ | Storage _ = Left (FaultTokenDropKind (valueDropToKind dk))
  dropVal _ (_ ** VPlain _ _ vs) h | Inline = dropVals vs h
  dropVal _ (_ ** VClosure _ _ vs) h | Captures = dropVals vs h
  dropVal VDUnshare _ _ | Destination a = Left (FaultUnshareOnUnique a)
  dropVal _ _ h | Destination a = stateAt a h >>= \case
    Live _ (Hole Nothing)  => Left (FaultPrematureHoleRead a)
    Live _ (Hole (Just w)) => freeNode a (Hole (Just w)) h
    Static _               => Left (FaultDropStatic a)
    Dead                   => Left (FaultDoubleFree a)
  dropVal dk _ h | Credit a = stateAt a h >>= \case
    Dead => Left (FaultDoubleFree a)
    Token _ _ => Left (case dk of VDUnshare => FaultUseAfterFree a; _ => FaultDoubleFree a)
    Static _ => case dk of VDFull => Right h; VDUnshare => Right h; VDUniqueDeep => Left (FaultDropStatic a)
    Live extra c => releaseCredit dk a extra h >>= \case
      (Nothing, h1) => freeNode a c h1
      (Just k, h1)  => Right (put a (Live k c) h1)

dropVals [] h = Right h
dropVals [v] h = dropVal VDFull v h
dropVals (v :: vs) h = dropVal VDFull v h >>= dropVals vs

||| `OpReuse`: overwrites a `Token` in place (0 allocs!) or allocates fresh on a null token.
public export
reuseCell : Maybe (Addr Cells) -> CtorTag -> List Field -> Heap -> Either MachineFault (Addr Cells, Heap)
reuseCell Nothing tag fs h = Right (allocate (Cell tag fs) h)
reuseCell (Just a) tag fs h = tokenPayload a h $> (a, put a (Live 0 (Cell tag fs)) h)

evalReset : ResetMode -> Value (TSum sid) -> Heap -> Either MachineFault (Value TReuseTok, Heap)
evalReset ReleaseFields (VPlain _ _ vs) h =
  map (VToken Nothing,) (dropVals vs h)
evalReset mode v h = do
  (Just a, detached) <- resetCell v h
    | (Nothing, rest) => case mode of
        ReleaseFields => Right (VToken Nothing, rest)
        TakeFields _ _ => Left FaultMissingToken
  (tag, fs) <- tokenPayload a detached
  case mode of
    TakeFields s c => unless (tag == MkCtorTag s c) (Left (FaultWrongCell tag))
    ReleaseFields => Right ()
  -- Destinations are evaluator storage. Preserve the bytes for skipped
  -- writes, never the address of a consumed slot or a second child credit.
  (payload, stored) <- if any (\case Open _ => True; Whole _ => False) fs
    then do (vs, next) <- settle fs detached
            let saved = map Whole vs
            Right (saved, put a (Token tag saved) next)
    else Right (fs, detached)
  case mode of
    TakeFields _ _ => Right (VToken (Just a), stored)
    ReleaseFields =>
      let cs = children (Cell tag payload)
      in if all isPlainVal cs then Right (VToken (Just a), stored)
         else map (VToken (Just a),) (releaseAll stored.liveAllocCount cs stored)
  where
    settle : List Field -> Heap -> Either MachineFault (List Val, Heap)
    settle [] hp = Right ([], hp)
    settle (Whole val :: rest) hp = map (mapFst (val ::)) (settle rest hp)
    settle (Open slot :: rest) hp = takeHole slot hp >>= \(val,hp') =>
      map (mapFst (val ::)) (settle rest hp')

expandConFields : Site -> (mask : Bits64) -> (vs : List Val) -> Heap -> Either MachineFault (List Field, Heap)
expandConFields site mask vs hp = expand 64 mask vs hp
  where
    expand : Nat -> Bits64 -> List Val -> Heap -> Either MachineFault (List Field, Heap)
    expand Z     _ xs hp' = Right (map Whole xs, hp')
    expand (S _) 0 xs hp' = Right (map Whole xs, hp')
    expand (S k) m xs hp' =
      if (m .&. 1) /= 0 then do
        let (a, hp1) = allocHole hp'
        (fs, hp2) <- expand k (shiftR m 1) xs hp1
        Right (Open a :: fs, hp2)
      else case xs of
        [] => Left (FaultIllTyped site)
        x :: rest => do
          (fs, hp1) <- expand k (shiftR m 1) rest hp'
          Right (Whole x :: fs, hp1)

evalReuse : Site -> (tag : CtorTag) -> ReusePlan -> Maybe (Addr Cells) -> List Val -> Heap -> Either MachineFault (Value (TSum tag.sumId), Heap)
evalReuse site tag plan tok vs h = do
  let mask = reuseMask plan
  (expanded, h1) <- expandConFields site (reuseHoleMask plan) vs h
  fields <- case tok of
    Nothing => do
      when (needsToken plan) (Left FaultMissingToken)
      Right expanded
    Just a => do
      (oldTag, old) <- tokenPayload a h1
      when (mask /= 0 || keepsTag plan) $
        unless (oldTag == tag && length old == length expanded) (Left (FaultWrongCell oldTag))
      Right (merge mask old expanded)
  case plain tag fields h1 of
    Just whole => map (VPlain tag.sumId tag.ctorId whole,) (dropToken True tok h1)
    Nothing    => map (mapFst VCell) (reuseCell tok tag fields h1)
  where
    -- Both spines have one length wherever the mask has a bit.
    merge : Bits64 -> List Field -> List Field -> List Field
    merge bits (prev :: old) (v :: new) = (if (bits .&. 1) == 0 then v else prev) :: merge (shiftR bits 1) old new
    merge _ [] new = new
    merge _ _ [] = []

-- Guards, crashes and calls of the runtime

public export
switchValue : Val -> Maybe Integer
switchValue (TInt _ _ ** v)   = Just (number v)
switchValue (TBool ** VBool b) = Just (if b then 1 else 0)
switchValue (TChar ** VChar c) = Just (cast (ord c))
switchValue (TFin _ ** VFin _ v) = Just (cast v)
switchValue _ = Nothing

scalar : Result t -> Either MachineFault (Value t)
scalar (Exact v)    = Right v
scalar (Modelled v) = Right v
scalar (Stuck why)  = Left (FaultScalar why)

||| Whether the condition holds, and the value that the guard passes on.
public export
guardHolds : {0 t : Ty} -> GuardTyping gk cause ts t -> All Value ts -> Either MachineFault (Bool, Value t)
guardHolds GTNonZero [v] = Right (number v /= 0, v)
guardHolds GTNonZeroBig [v@(VBig n)] = Right (n /= 0, v)
guardHolds GTInBounds [v, len] = Right (number v >= 0 && number v < number len, v)
guardHolds GTInRange [v, count, size] =
  let off = number v
      n = number count
      end = number size
  in Right (off >= 0 && n >= 0 && off <= end && n <= end - off, v)
guardHolds GTNonEmpty [v@(VStr s)] = Right (s /= [], v)
guardHolds GTFinite [v] = case v of
  VF64 bits => Right (isFiniteF64Bits bits, v)
  _         => Left (FaultScalar Unmodelled)
guardHolds GTFitsByte [v] = Right (number v >= 0 && number v < 256, v)
guardHolds GTTag [v, expected] = Right (number v == number expected, v)

||| Result of running a UOp function on the checked reference oracle.
public export
data EvalOutcome
  = OutReturned Val Heap
  | OutExited Int Heap
  | OutCrashed CrashCause Loc Heap
  | OutFault MachineFault Heap

||| Abnormal activation stop (makes `Left (OutReturned ...)` unrepresentable).
public export
data EvalStop
  = StopExited Int Heap
  | StopCrashed CrashCause Loc Heap
  | StopFault MachineFault Heap

public export
stopToOutcome : EvalStop -> EvalOutcome
stopToOutcome (StopExited code h) = OutExited code h
stopToOutcome (StopCrashed c l h) = OutCrashed c l h
stopToOutcome (StopFault f h)     = OutFault f h

public export
reportCrash : UOpId -> CrashPayload Val -> Loc -> Heap -> EvalStop
reportCrash _ (BareCrash cause) loc h =
  StopCrashed cause loc ({ traceRev := EvCrash cause loc :: h.traceRev } h)
reportCrash _ (UserMessage (TStr ** VStr msg)) loc h =
  StopCrashed CrashUserMessage loc ({ traceRev := EvCrashMsg loc (pack msg) :: h.traceRev } h)
reportCrash _ (ExitStatus (TInt W64 Signed ** code)) loc h =
  StopCrashed CrashExitStatusOutOfRange loc ({ traceRev := EvCrashExit loc (number code) :: h.traceRev } h)
reportCrash u _ _ h = StopFault (FaultIllTyped (Node u)) h

public export
data Reply = Prints (Value TStr) | Gives Val | Exits Integer

utf8ScalarBytes : Char -> Integer
utf8ScalarBytes c = let n = ord c in if n < 0x80 then 1 else if n < 0x800 then 2 else if n < 0x10000 then 3 else 4

utf8ByteLength : List Char -> Integer
utf8ByteLength = foldl (\acc, c => acc + utf8ScalarBytes c) 0

-- The caller has compared the operands with the symbol's signature.
public export
builtin : BuiltinSym -> List Val -> Maybe Reply
builtin SymIoPutStr       [(TStr ** s)] = Just (Prints s)
builtin SymIoPutChar      [(_ ** VChar c)] = Just (Prints (VStr [c]))
builtin SymIoPutS         [(TInt _ _ ** n)] = Just (Prints (VStr (unpack (show (number n)))))
builtin SymIoPutU         [(TInt _ _ ** n)] = Just (Prints (VStr (unpack (show (number n)))))
builtin SymIoPutF64       [(_ ** VF64 x)] = Just (Prints (VStr (unpack (show (f64BitsToDouble x)))))
builtin SymIoPutBig       [(_ ** VBig n)] = Just (Prints (VStr (unpack (show n))))
builtin SymExit           [(TInt _ _ ** n)] = Just (Exits (number n))
builtin SymStrFreeze      [(_ ** VBuilder s)] = Just (Gives (_ ** VStr s))
builtin SymStrConcat      vs = map (\parts => Gives (_ ** VStr (foldr (++) [] parts))) (traverse (\case (_ ** VStr s) => Just s; _ => Nothing) vs)
builtin SymStrPutS        [(_ ** VBuilder b), (_ ** VStr s)] = Just (Gives (_ ** VBuilder (b ++ s)))
builtin SymStrPutC        [(_ ** VBuilder b), (_ ** VChar c)] = Just (Gives (_ ** VBuilder (b ++ [c])))
builtin SymStrPutI        [(_ ** VBuilder b), (TInt _ _ ** n)] = Just (Gives (_ ** VBuilder (b ++ unpack (show (number n)))))
builtin SymStrPutU        [(_ ** VBuilder b), (TInt _ _ ** n)] = Just (Gives (_ ** VBuilder (b ++ unpack (show (number n)))))
builtin SymStrPutD        [(_ ** VBuilder b), (_ ** VF64 x)] = Just (Gives (_ ** VBuilder (b ++ unpack (show (f64BitsToDouble x)))))
builtin SymStrPutB        [(_ ** VBuilder b), (_ ** VBig n)] = Just (Gives (_ ** VBuilder (b ++ unpack (show n))))
builtin SymStrLength      [(_ ** VStr s)] = Just (Gives (mkVBits W64 Signed (cast (length s))))
builtin SymStrBytesLength [(_ ** VStr s)] = Just (Gives (mkVBits W64 Signed (cast (utf8ByteLength s))))
builtin SymStrScalarBytes [(_ ** VChar c)] = Just (Gives (mkVBits W64 Signed (cast (utf8ScalarBytes c))))
builtin SymStrCmp         [(_ ** VStr a), (_ ** VStr b)] = Just (Gives (mkVBits W32 Signed (if a < b then -1 else if a > b then 1 else 0)))
builtin SymBigAdd         [(_ ** VBig a), (_ ** VBig b)] = Just (Gives (_ ** VBig (a + b)))
builtin SymBigSub         [(_ ** VBig a), (_ ** VBig b)] = Just (Gives (_ ** VBig (a - b)))
builtin SymBigMul         [(_ ** VBig a), (_ ** VBig b)] = Just (Gives (_ ** VBig (a * b)))
builtin SymBigNeg         [(_ ** VBig a)] = Just (Gives (_ ** VBig (negate a)))
builtin SymBigPred        [(_ ** VBig a)] = Just (Gives (_ ** VBig (if a > 0 then a - 1 else 0)))
builtin SymBigCmp         [(_ ** VBig a), (_ ** VBig b)] = Just (Gives (mkVBits W32 Signed (if a < b then -1 else if a > b then 1 else 0)))
builtin SymNatFromBig     [(_ ** VBig a)] = Just (Gives (_ ** VBig (max 0 a)))
builtin SymBigFromIntS    [(TInt _ _ ** n)] = Just (Gives (_ ** VBig (number n)))
builtin SymBigFromIntU    [(TInt _ _ ** n)] = Just (Gives (_ ** VBig (number n)))
builtin SymBigToInt       [(_ ** VBig n)] = Just (Gives (mkVBits W64 Signed n))
builtin _ _ = Nothing

||| The numbers of a coordinate or a shape.
indices : List Val -> Maybe (List Integer)
indices [] = Just []
indices ((TInt W64 Signed ** i) :: vs) = map (number i ::) (indices vs)
indices _ = Nothing

-- The payload of a scalar in storage, signed zeros and NaN bits included.
scalarStorage : (t : Ty) -> Maybe (Width, Value t -> Integer, Integer -> Value t)
scalarStorage (TInt w s) = Just (w, (\(VBits _ _ x) => rawBits x), word w s)
scalarStorage TBool = Just (W8, (\(VBool b) => if b then 1 else 0), \x => VBool (x `mod` 2 == 1))
scalarStorage TF64 = Just (W64, (\(VF64 x) => cast x), VF64 . cast)
scalarStorage TF32 = Just (W32, (\(VF32 x) => cast x), VF32 . cast)
scalarStorage TF16 = Just (W16, (\(VF16 x) => cast x), VF16 . cast)
scalarStorage TBF16 = Just (W16, (\(VBF16 x) => cast x), VBF16 . cast)
scalarStorage _ = Nothing

zeroElement : (t : Ty) -> Either MachineFault (Value t)
zeroElement TUnit = Right VUnit
zeroElement TChar = Right (VChar (chr 0))
zeroElement (TFin b) = Right (VFin b 0)
zeroElement t = maybe (Left (FaultScalar Unmodelled)) (\(_, _, decode) => Right (decode 0)) (scalarStorage t)

-- The byte span is validated as a whole before replacing any of it.
-- Byte zero always holds the low bits, even at an unaligned address.
bytesAt : Addr (Arrays (TInt W8 Unsigned)) -> Integer -> Width -> Heap ->
          Either MachineFault (List (ArraySlot (TInt W8 Unsigned)), List (ArraySlot (TInt W8 Unsigned)) -> Heap)
bytesAt a i w h = do
  (Slots slots, replace) <- contents a h
  let count = widthBits w `div` 8
      (before, rest) = splitAt (cast i) slots
      (bytes, after) = splitAt count rest
  unless (i >= 0 && length bytes == count) (Left (FaultOutOfBounds a i))
  Right (bytes, \new => replace (Slots (before ++ new ++ after)))

readLE : Addr (Arrays (TInt W8 Unsigned)) -> Integer -> List (ArraySlot (TInt W8 Unsigned)) -> Either MachineFault Integer
readLE _ _ [] = Right 0
readLE a i (SlotVacated :: _) = Left (FaultVacatedSlotRead a i)
readLE a i (SlotVal v :: rest) = map (\high => number v + 256 * high) (readLE a (i + 1) rest)

writeLE : Nat -> Integer -> List (ArraySlot (TInt W8 Unsigned))
writeLE Z _ = []
writeLE (S k) x = SlotVal (word W8 Unsigned x) :: writeLE k (x `div` 256)

readBytes : Addr (Arrays (TInt W8 Unsigned)) -> Integer -> (t : Ty) -> Heap -> Either MachineFault (Value t)
readBytes a i t h = do
  let Just (w, _, decode) = scalarStorage t | Nothing => Left (FaultScalar Unmodelled)
  raw <- bytesAt a i w h >>= readLE a i . fst
  Right (decode raw)

writeBytes : {t : Ty} -> Addr (Arrays (TInt W8 Unsigned)) -> Integer -> Value t -> Heap -> Either MachineFault Heap
writeBytes a i v h = do
  let Just (w, encode, _) = scalarStorage t | Nothing => Left (FaultScalar Unmodelled)
  map (\(_, replace) => replace (writeLE (widthBits w `div` 8) (encode v))) (bytesAt a i w h)

||| The slot that the first operands name, and the operands after them.
slotNamed : List Val -> Maybe ((e : Ty ** (Addr (Arrays e), Integer)), List Val)
slotNamed ((TIORef e ** VArray OfRef a) :: rest) = Just ((e ** (a, 0)), rest)
slotNamed ((TLArray 1 e ** VArray OfArray a) :: (TInt W64 Signed ** i) :: rest) = Just ((e ** (a, number i)), rest)
slotNamed ((TIOArray e ** VArray OfShared a) :: (TInt W64 Signed ** i) :: rest) = Just ((e ** (a, number i)), rest)
slotNamed _ = Nothing

-- Retain even on self-assignment. Only exchange moves the old owner out.
storeSlot : {e : Ty} -> Addr (Arrays e) -> Integer -> Value e -> Heap -> Either MachineFault Heap
storeSlot a i v h = do
  (old, replace) <- dupVal (e ** v) h >>= slotAt a i
  case old of
    SlotVal prev => dropVal VDFull (e ** prev) (replace (SlotVal v))
    SlotVacated  => Right (replace (SlotVal v))

||| Each extent with its stride in a dense array, the last axis fastest.
dense : Vect n Integer -> Vect n (Integer, Integer)
dense extents = snd (go extents)
  where
    go : Vect k Integer -> (Integer, Vect k (Integer, Integer))
    go [] = (1, [])
    go (n :: ns) = let (stride, axes) = go ns in (stride * n, (n, stride) :: axes)

located : {e : Ty} -> Addr (Arrays e) -> Integer -> Vect n (Integer, Integer) -> Vect n Integer -> Either MachineFault Integer
located a at [] [] = Right at
located a at ((n, stride) :: axes) (i :: is) =
  if i < 0 || i >= n then Left (FaultOutOfBounds a i) else located a (at + i * stride) axes is

fieldOf : Nat -> Value (TSum sid) -> Heap -> Either MachineFault Field
fieldOf idx v h = do
  selected <- case v of
    VPlain _ _ vs => Right (map Whole (head' (drop idx vs)))
    VCell a       => map (\(Cell _ fs, _) => head' (drop idx fs)) (contents a h)
  maybe (Left (FaultFieldOutOfBounds idx)) Right selected

frameTop : List EvalFrame -> Integer
frameTop [] = 0
frameTop (f :: _) = f.endByte

-- A tag can be read at top minus one word or written at base plus offset.
frameField : Integer -> Nat -> List EvalFrame -> Either MachineFault (EvalFrame, List EvalFrame, Integer)
frameField _ _ [] = Left FaultFrameUnderflow
frameField ptr off (f :: rest) =
  let addr = ptr + cast off
      base = frameTop rest
  in if addr >= base && addr < f.endByte
       then Right (f, rest, addr - base)
       else Left (FaultFrameOutOfBounds (cast off))

evalFrameOp : FrameAccess Integer Val kind vs -> Heap -> Either MachineFault (Val, Heap)
evalFrameOp op h = case op of
  FrameEnter bytes =>
    let base = frameTop h.frames
        fresh = MkEvalFrame (base + cast bytes) []
    in Right (mkVBits W64 Signed base, { frames := fresh :: h.frames } h)
  FrameCursor => Right (mkVBits W64 Signed (frameTop h.frames), h)
  FrameLeave bytes => case h.frames of
    [] => Left FaultFrameUnderflow
    f :: rest => if f.endByte == frameTop rest + cast bytes
                   then Right ((TUnit ** VUnit), { frames := rest } h)
                   else Left (FaultFrameOutOfBounds (cast bytes))
  FrameRead ptr off => do
    (f, _, slot) <- frameField ptr off h.frames
    Just v <- pure (lookup slot f.fields) | Nothing => Left (FaultUninitializedFrame slot)
    Right (v, h)
  FrameWrite ptr off v => do
    (f, rest, slot) <- frameField ptr off h.frames
    let updated = { fields := setAssoc slot v f.fields } f
    Right ((TUnit ** VUnit), { frames := updated :: rest } h)

frameWord : Val -> Maybe Integer
frameWord (TInt W64 Signed ** ptr) = Just (number ptr)
frameWord _ = Nothing

typed : (vs : List Val) -> All Value (map DPair.fst vs)
typed [] = []
typed ((_ ** v) :: vs) = v :: typed vs

-- Only admitted scalar recipes can be evaluated on demand. Reading
-- storage belongs to the statement below that establishes the result.
public export
compute : UOpId -> (t : Ty) -> (i : Instruction) -> (0 pure : opCanHashCons (instructionOp i) = True) -> List Val -> Either MachineFault (Value t)
compute uid t i pure vs = case i of
  InstConst c => case vs of
    [] => found t (Node uid) (constTy c ** constant c)
    _  => illTyped
  InstAlu op => case decideAluTyping op (map DPair.fst vs) t of
    Just ty => scalar (scalarAlu ty (typed vs))
    Nothing => illTyped
  InstCast op => case vs of
    [(a ** v)] => case decideCastTyping op a t of
      Just ty => scalar (scalarCast ty v)
      Nothing => illTyped
    _ => illTyped
  InstWhere => case vs of
    [(TBool ** VBool c), yes, no] => do
      a <- found t (Node uid) yes
      b <- found t (Node uid) no
      Right (if c then a else b)
    _ => illTyped
  where
    illTyped : Either MachineFault (Value t)
    illTyped = Left (FaultIllTyped (Node uid))

public export
evalPure : UOpId -> (t : Ty) -> Instruction -> List Val -> Either MachineFault (Value t)
evalPure uid t i vs with (opCanHashCons (instructionOp i)) proof pure
  _ | True = compute uid t i pure vs
  _ | False = Left (FaultMisplaced (instructionOp i))

public export
evalPureNode : (nd : UOpNode) -> List Val -> Either MachineFault (Value nd.ty)
evalPureNode nd = evalPure nd.nodeId nd.ty nd.instr

-- Flat Arena Evaluator (`runFn` / `runFnChecked`)

public export
ValEnv : Type
ValEnv = List (UOpId, Definition, Val)

||| What a region can read: the arguments and results bound so far, and what the
||| recipes asked for were worth over exactly these.
public export
record Scope where
  constructor MkScope
  bound  : ValEnv
  worked : List (UOpId, Val)

public export
worth : UOpId -> Scope -> Maybe Val
worth u env = map snd (lookup u env.bound) <|> lookup u env.worked

||| Binding an id that was already read may change it, so nothing worked out stays.
public export
bind : UOpId -> Definition -> Val -> Scope -> Scope
bind u d v env = MkScope ((u, d, v) :: env.bound) (maybe env.worked (const []) (worth u env))

public export
setVal : (n : UOpNode) -> Value n.ty -> Scope -> Scope
setVal n v = bind n.nodeId (Result n) (n.ty ** v)

public export
bindParams : RegionId -> List BlockArg -> List Val -> Scope -> Either MachineFault Scope
bindParams _ [] [] env = Right env
bindParams r (p :: ps) (v :: vs) env =
  found p.argTy (Entering r) v >>= \x => bindParams r ps vs (bind p.argId (Argument r p) (p.argTy ** x) env)
bindParams r _ _ _ = Left (FaultIllTyped (Entering r))

-- Fastest axis first. An empty axis list visits the scalar coordinate
-- once. A nonpositive extent anywhere visits no coordinate at all.
public export
Coordinate : Type
Coordinate = List (Integer, Integer)

public export
firstCoordinate : List Integer -> Maybe Coordinate
firstCoordinate es = if any (<= 0) es then Nothing else Just (map (0,) (reverse es))

public export
advance : Coordinate -> Maybe Coordinate
advance [] = Nothing
advance ((i, n) :: rest) =
  if i + 1 < n then Just ((i + 1, n) :: rest)
  else map ((0, n) ::) (advance rest)

||| Remaining linear activation fuel proven `<= budget` (proof erased at runtime).
public export
record FuelRem (0 budget : Nat) where
  constructor MkFuelRem
  rem     : Nat
  0 bound : LTE rem budget

public export
demandOne : FnGraph -> Nat -> UOpId -> Scope -> Either MachineFault (Val, Scope)
public export
demandMany : FnGraph -> Nat -> List UOpId -> Scope -> Either MachineFault (List Val, Scope)

demandOne _ Z u _ = Left (FaultDemandCycle u)
demandOne fg (S bound) u env = case worth u env of
  Just v => Right (v, env)
  Nothing => case lookupNode u fg.nodes of
    Nothing => Left (FaultMissingNode u)
    Just nd => do
      unless (floatingRecipe nd) (Left (FaultUnestablished u))
      (vs, env1) <- demandMany fg bound nd.src env
      v <- evalPureNode nd vs
      Right ((nd.ty ** v), { worked $= ((u, (nd.ty ** v)) ::) } env1)

demandMany _ _ [] env = Right ([], env)
demandMany fg bound (u :: us) env = do
  (v, env1) <- demandOne fg bound u env
  (vs, env2) <- demandMany fg bound us env1
  Right (v :: vs, env2)

public export
demandOperands : FnGraph -> List UOpId -> Scope -> Either MachineFault (List Val, Scope)
demandOperands fg = demandMany fg (S (length fg.nodes))

-- A projection forwards a value only after the constructor's operands
-- have been established. A fault in either demand is still the first fault.
public export
0 firstDemandFault : (fg : FnGraph) -> (x,y : UOpId) -> (env : Scope) -> (err : MachineFault) ->
  demandOne fg (S (length fg.nodes)) x env = Left err -> demandOperands fg [x,y] env = Left err
firstDemandFault fg x y env err stops = rewrite stops in Refl

public export
0 secondDemandFault : (fg : FnGraph) -> (x,y : UOpId) -> (env,mid : Scope) -> (v : Val) -> (err : MachineFault) ->
  demandOne fg (S (length fg.nodes)) x env = Right (v,mid) -> demandOne fg (S (length fg.nodes)) y mid = Left err ->
  demandOperands fg [x,y] env = Left err
secondDemandFault fg x y env mid v err ready stops = rewrite ready in rewrite stops in Refl

||| What a build makes of its elements: an array of its extents, or a row.
public export
data Shape : Ty -> Ty -> Type where
  Dense : Vect n Integer -> Shape (TArray n e) e
  InRow : Row t e -> Shape t e

||| What a loop has made of the rounds behind it.
public export
data Loop : Ty -> Type where
  Building : {e : Ty} -> Shape t e -> List (Value e) -> Loop t
  Ranging  : Loop TUnit
  Reducing : {t : Ty} -> AcOp -> Value t -> Loop t

public export
afterRound : RegionId -> Loop t -> Val -> Either MachineFault (Loop t)
afterRound r (Building shape built) v = map (\x => Building shape (x :: built)) (found _ (Leaving r) v)
afterRound r Ranging v = map (const Ranging) (found TUnit (Leaving r) v)
afterRound r (Reducing op sofar) v = found _ (Leaving r) v >>= map (Reducing op) . scalar . combine op sofar

public export
loopResult : Loop t -> Heap -> (Value t, Heap)
loopResult (Building (Dense extents) built) h = mapFst (\a => VView a 0 (dense extents)) (allocArray (reverse built) h)
loopResult (Building (InRow row) built) h = mapFst (VArray row) (allocArray (reverse built) h)
loopResult Ranging h = (VUnit, h)
loopResult (Reducing _ sofar) h = (sofar, h)

extent : {e : Ty} -> Addr (Arrays e) -> Heap -> Either MachineFault (Value (TInt W64 Signed))
extent a h = map (\(Slots slots, _) => word W64 Signed (cast (length slots))) (contents a h)

readTag : Site -> (t : Ty) -> List Val -> Heap -> Either MachineFault (Value t)
readTag _ (TInt W32 Unsigned) [(_ ** VPlain _ cid _)] _ = Right (word W32 Unsigned (cast cid))
readTag _ (TInt W32 Unsigned) [(_ ** VCell a)] h = map (\(Cell tag _, _) => word W32 Unsigned (cast tag.ctorId)) (contents a h)
readTag site _ _ _ = Left (FaultIllTyped site)

readField : Site -> Nat -> (t : Ty) -> List Val -> Heap -> Either MachineFault (Value t)
readField site idx t [(TSum _ ** v)] h = fieldOf idx v h >>= (\case
  Whole x   => Right x
  Open hole => peekHole hole h) >>= found t site
readField site _ _ _ _ = Left (FaultIllTyped site)

-- A fresh inline pair with a scalar result. The second field can carry
-- an arbitrary obligation, including a suspended memo. Releasing the pair
-- must reproduce that exact drop, including failure and heap changes.
export
0 projectFreshHead : (tag : CtorTag) -> (site : Site) -> (bit : Bool) -> (other : Val) -> (h : Heap) ->
  elem tag.sumId h.uncounted = True ->
  let x = the Val (TBool ** VBool bit)
      args = [x,other]
      payload = [Whole x, Whole other]
      built = construct FreshCell tag payload h
      boxed = the Val (TSum tag.sumId ** fst built)
      h1 = snd built
  in (expandConFields site (holeMask FreshCell) args h = Right (payload,h),
      h1 = h,
      readField site 0 TBool [boxed] h1 = Right (VBool bit),
      dropVal VDFull boxed h1 = dropVal VDFull other h)
projectFreshHead tag site bit other h layout =
  rewrite layout in (Refl, Refl, Refl, Refl)

load : Site -> (t : Ty) -> List Val -> Heap -> Either MachineFault (Value t)
load _ (TInt W64 Signed) [(_ ** VArray OfShared a)] h = extent a h
load _ (TInt W64 Signed) [(_ ** VArray OfBuffer a)] h = extent a h
load _ t [(_ ** VArray OfBuffer a), (TInt W64 Signed ** i)] h = readBytes a (number i) t h
load site t vs h = case slotNamed vs of
  Just ((e ** (a, i)), []) => heldSlot a i h >>= \(v, _) => found t site (e ** v)
  _ => Left (FaultIllTyped site)

||| Where a terminator sends its region: out of the run, back to who runs it, to
||| another region of the function, or into another function.
public export
data Leave = Stop EvalStop | Give Val | Jump RegionId | Pick RegionId | Become FnGraph

||| What an instruction does once its operands are read: finish, run a region
||| and go on from its result, or end the region it stands in.
public export
data Next : (0 bodies : List RegionId) -> Ty -> Type where
  Done  : Either EvalStop (Value t, Heap) -> Next bodies t
  ||| Code that sees only its arguments: closure, delayed value, update body, callee.
  Apart : FnGraph -> RegionId -> List Val -> Heap -> (Val -> Heap -> Either EvalStop (Value t, Heap)) -> Next bodies t
  ||| A body of this activation, once per coordinate: build, range, reduce.
  Each  : (body : RegionId) -> {auto 0 own : Elem body bodies} -> Maybe Coordinate -> Loop t -> Heap -> Next bodies t
  ||| A terminator: where it leads, and the fault it is inside a statement spine.
  Leaves : (misplaced : EvalStop) -> Leave -> Next bodies t

public export
orFault : Heap -> Either MachineFault a -> Either EvalStop a
orFault _ (Right x) = Right x
orFault h (Left f)  = Left (StopFault f h)

||| Boundary semantics for opaque external/device operations.
public export
HostOracle : Type
HostOracle = (op : OpaqueOp) -> (args : List Val) -> (retTy : Ty) -> (h : Heap) ->
             Either EvalStop (Value retTy, Heap)

public export
noHostOracle : HostOracle
noHostOracle (OpqExt target) _ _ h = Left (StopFault (FaultUnimplementedExt target) h)
noHostOracle (OpqSync _)     _ _ h = Left (StopFault FaultNoTeam h)
noHostOracle (OpqShuffle _)  _ _ h = Left (StopFault FaultNoTeam h)

||| One step parameterized by an explicit host/device boundary oracle.
public export
nextWith : HostOracle -> List FnGraph -> (self : FnGraph) -> (nd : UOpNode) -> List Val -> Heap ->
           Next (instrRegions nd.instr) nd.ty
nextWith oracle prog self nd operands h = run nd.instr nd.ty operands
  where
    site : Site
    site = Node nd.nodeId

    step : Either MachineFault (Value t, Heap) -> Next rs t
    step r = Done (orFault h r)

    value : Either MachineFault (Value t) -> Next rs t
    value r = step (map (, h) r)

    effect : Either MachineFault Heap -> Next rs TUnit
    effect r = step (map (VUnit,) r)

    -- What comes with its own type: out of storage, or of the sum it names.
    back : {t : Ty} -> Either MachineFault (Val, Heap) -> Next rs t
    back r = step (r >>= \(v, h1) => map (, h1) (found t site v))

    illTyped : Next rs t
    illTyped = step (Left (FaultIllTyped site))

    unfit : Leave
    unfit = Stop (StopFault (FaultIllTyped site) h)

    leaves : Leave -> Next rs t
    leaves = Leaves (StopFault (FaultMisplaced nd.op) h)

    result : {t : Ty} -> RegionId -> Val -> Heap -> Either EvalStop (Value t, Heap)
    result r v h1 = orFault h1 (map (, h1) (found t (Leaving r) v))

    observe : {t : Ty} -> Value t -> Heap -> Either MachineFault (Value t, Heap)
    observe v h1 = map (v,) (dupVal (t ** v) h1)

    zeroed : {e : Ty} -> Row t e -> Integer -> Next rs t
    zeroed row n = step $ do
      when (n < 0) (Left (FaultNegativeAlloc n))
      zero <- zeroElement e
      Right (mapFst (VArray row) (allocArray (replicate (cast n) zero) h))

    built : (body : RegionId) -> {auto 0 own : Elem body rs} -> {e : Ty} -> List Integer -> Shape t e -> Next rs t
    built body sizes shape = Each body (firstCoordinate sizes) (Building shape []) h

    run : (i : Instruction) -> (t : Ty) -> List Val -> Next (instrRegions i) t
    run i@(InstConst _) t vs = value (evalPure nd.nodeId t i vs)
    run i@(InstAlu _) t vs = value (evalPure nd.nodeId t i vs)
    run i@(InstCast _) t vs = value (evalPure nd.nodeId t i vs)
    run InstWhere t vs = value (evalPure nd.nodeId t InstWhere vs)
    run InstTag t vs = value (readTag site t vs h)
    run (InstField _ _ idx) t vs = value (readField site idx t vs h)
    run InstArrayIndex _ ((TArray n e ** VView a off axes) :: at) = case indices at >>= toVect n of
      Just is => back (located a off axes is >>= \i => map (\(v, _) => ((e ** v), h)) (heldSlot a i h))
      Nothing => illTyped
    run InstArrayIndex _ _ = illTyped
    run (InstArrayView _) (TArray n e) ((TArray _ d ** VView a origin _) :: (TInt W64 Signed ** off) :: axes) =
      case (decEqTy d e, splitAt n <$> indices axes) of
        (Yes Refl, Just (extents, strides)) => case (toVect n extents, toVect n strides) of
          (Just ns, Just ss) => value (Right (VView a (origin + number off) (zip ns ss)))
          _ => illTyped
        _ => illTyped
    run (InstArrayView _) _ _ = illTyped
    run InstLoad t vs = value (load site t vs h)
    run InstStore TUnit [(_ ** VArray OfBuffer a), (TInt W64 Signed ** i), (_ ** v)] = effect (writeBytes a (number i) v h)
    run InstStore TUnit vs = case slotNamed vs of
      Just ((e ** (a, i)), [v]) => effect (found e site v >>= \x => storeSlot a i x h)
      _ => illTyped
    run InstStore _ _ = illTyped
    run (InstExchange _ _) _ vs = case slotNamed vs of
      Just ((e ** (a, i)), [v]) => back (found e site v >>= map (\(old, h1) => ((e ** old), h1)) . exchangeSlot h a i)
      _ => illTyped
    run (InstSync ArriveCta) TUnit [] =
      let h1 = { traceRev $= (EvOpaque (OpqSync ArriveCta) [] TUnit ::) } h
      in Done (oracle (OpqSync ArriveCta) [] TUnit h1)
    run (InstSync ArriveWarp) TUnit [] =
      let h1 = { traceRev $= (EvOpaque (OpqSync ArriveWarp) [] TUnit ::) } h
      in Done (oracle (OpqSync ArriveWarp) [] TUnit h1)
    run (InstSync _) TUnit [] = value (Right VUnit)
    run (InstSync _) _ _ = illTyped
    run (InstGuard gk cause loc) t vs = case decideGuardTyping gk cause (map DPair.fst vs) t of
      Nothing => illTyped
      Just ok => Done (orFault h (guardHolds ok (typed vs)) >>= \(passed, v) =>
        if passed then Right (v, h) else Left (reportCrash nd.nodeId (guardFailure cause (t ** v)) loc h))
    run (InstCon sid cid kind) _ vs = back $ do
      (fields, h1) <- expandConFields site (holeMask kind) vs h
      let (v, h2) = construct kind (MkCtorTag sid cid) fields h1
      Right ((TSum sid ** v), h2)
    run (InstHole HoleRoot) (THolePtr _) [] = step (Right (mapFst VHole (allocHole h)))
    run (InstHole (HoleField idx)) (THolePtr _) [(TSum _ ** v)] = value $ fieldOf idx v h >>= \case
      Open hole => Right (VHole hole)
      Whole _   => Left (FaultSettledField idx)
    run (InstHole HoleFill) TUnit [(THolePtr e ** VHole a), v] = effect (found e site v >>= \x => fillHole a (e ** x) h)
    run (InstHole HoleTake) _ [(THolePtr _ ** VHole a)] = back (takeHole a h)
    run (InstHole _) _ _ = illTyped
    run (InstLambda _ body) (TClosure _) vs = value (Right (VClosure self body vs))
    run (InstLambda _ _) _ _ = illTyped
    run InstApply _ ((TClosure _ ** VClosure owner body caps) :: args) = Apart owner body (args ++ caps) h (result body)
    run InstApply _ _ = illTyped
    run (InstAlloc AllocBuilder) TBuilder [] = value (Right (VBuilder []))
    run (InstAlloc AllocCaf) _ [(TSum _ ** VPlain sid cid [])] =
      back (Right (mapFst (\(e ** a) => (TIORef e ** VArray OfRef a)) (activateCaf (MkCtorTag sid cid) h)))
    run (InstAlloc AllocIORef) (TIORef e) [v] = step $ do
      x <- found e site v
      map (mapFst (VArray OfRef) . allocArray [x]) (dupVal v h)
    run (InstAlloc AllocBuffer) TBuffer [(TInt W64 Signed ** n)] = zeroed OfBuffer (number n)
    run (InstAlloc _) (TLArray _ _) [(TInt W64 Signed ** n)] = zeroed OfArray (number n)
    run (InstAlloc _) _ _ = illTyped
    run (InstArrayBuild _ body) (TArray n _) vs = case indices vs >>= toVect n of
      Just sizes => built body (toList sizes) (Dense sizes)
      Nothing    => illTyped
    run (InstArrayBuild _ body) (TLArray 1 _) [(TInt W64 Signed ** n)] = built body [number n] (InRow OfArray)
    run (InstArrayBuild _ body) (TIOArray _) [(TInt W64 Signed ** n)] = built body [number n] (InRow OfShared)
    run (InstArrayBuild _ _) _ _ = illTyped
    run (InstRange _ body) TUnit [(TInt W64 Signed ** n)] = Each body (firstCoordinate [number n]) Ranging h
    run (InstRange _ _) _ _ = illTyped
    run (InstReduce reducer _ body) t [(TInt W64 Signed ** n), seed] = case found t site seed of
      Right v => Each body (firstCoordinate [number n]) (Reducing reducer.operation v) h
      Left f  => step (Left f)
    run (InstReduce _ _ _) _ _ = illTyped
    run (InstArrayUpdate body) TUnit [(TLArray 1 e ** VArray OfArray a), (TInt W64 Signed ** i)] = case heldSlot a (number i) h of
      Left f => step (Left f)
      Right (old, replace) => Apart self body [(e ** old)] (replace SlotVacated)
        (\new, h1 => orFault h1 (found e (Leaving body) new >>= map (VUnit,) . refillSlot h1 a (number i)))
    run (InstArrayUpdate _) _ _ = illTyped
    run (InstMemoDelay _ body) (TMemo _) vs = step (Right (mapFst VMemo (allocMemo (Delayed self body vs) h)))
    run (InstMemoDelay _ _) _ _ = illTyped
    -- Evaluation transfers the captures to the body. The cache owns the
    -- result and every observer receives a separate credit, including the first.
    run (InstMemoForce loc) t [(TMemo e ** VMemo a)] = case decEqTy e t of
      No _ => illTyped
      Yes Refl => case contents a h of
        Left f => step (Left f)
        Right (Forcing, _)  => Done (Left (reportCrash nd.nodeId (BareCrash CrashSuspensionForcedItself) loc h))
        Right (Forced v, _) => step (observe v h)
        Right (Delayed creator body caps, replace) => Apart creator body caps (replace Forcing)
          (\v, h1 => orFault h1 (do
            x <- found t (Leaving body) v
            (_, cache) <- contents a h1
            observe x (cache (Forced x))))
    run (InstMemoForce _) _ _ = illTyped
    run (InstShuffle sk) t vs@[(a ** _), (TInt _ _ ** _)] = case decEqTy a t of
      No _     => illTyped
      Yes Refl =>
        let h1 = { traceRev $= (EvOpaque (OpqShuffle sk) vs t ::) } h
        in Done (oracle (OpqShuffle sk) vs t h1)
    run (InstShuffle _) _ _ = illTyped
    run InstDup TUnit [v] = effect (dupVal v h)
    run InstDup _ _ = illTyped
    run (InstDrop DropFull) TUnit [v] = effect (dropVal VDFull v h)
    run (InstDrop DropUniqueDeep) TUnit [v] = effect (dropVal VDUniqueDeep v h)
    run (InstDrop DropUnshare) TUnit [v] = effect (dropVal VDUnshare v h)
    run (InstDrop DropToken) TUnit [(_ ** VToken a)] = effect (dropToken False a h)
    run (InstDrop DropMaybeToken) TUnit [(_ ** VToken a)] = effect (dropToken True a h)
    run (InstDrop _) _ _ = illTyped
    run InstIsUnique TBool [v] = value (map VBool (isUniqueVal v h))
    run InstIsUnique _ _ = illTyped
    run (InstReset mode) TReuseTok ((TSum _ ** v) :: _) = step (evalReset mode v h)
    run (InstReset _) _ _ = illTyped
    run (InstReuse sid cid plan) _ ((_ ** VToken a) :: vs) =
      back (map (\(v, h1) => ((TSum sid ** v), h1)) (evalReuse site (MkCtorTag sid cid) plan a vs h))
    run (InstReuse _ _ _) _ _ = illTyped
    run (InstFrameOp fk n) t vs = case frameAccess frameWord fk n t vs of
      Just op => back (evalFrameOp op h)
      Nothing => illTyped
    run (InstExtCall target@(RustCall _)) t vs =
      let h1 = { traceRev $= (EvOpaque (OpqExt target) vs t ::) } h
      in Done (oracle (OpqExt target) vs t h1)
    run (InstExtCall target@(BuiltinCall s)) t vs = case checkExternal noImports target (map DPair.fst vs) t of
      Left _ => illTyped
      Right () => case builtin s vs of
        Nothing                =>
          let h1 = { traceRev $= (EvOpaque (OpqExt target) vs t ::) } h
          in Done (oracle (OpqExt target) vs t h1)
        Just (Prints (VStr s)) => back (Right ((TUnit ** VUnit), { traceRev $= (EvStdout (pack s) ::) } h))
        Just (Gives v)         => back (Right (v, h))
        Just (Exits code)      => Done (Left (StopExited (cast code) ({ traceRev $= (EvExit (cast code) ::) } h)))
    run (InstCall callee) _ vs = case find (\f => f.fnId == callee) prog of
      Nothing => step (Left (FaultMissingFn nd.nodeId))
      Just fg => Apart fg fg.root vs h (result fg.root)
    run InstReturn _ vs = leaves $ case vs of
      []  => Give (TUnit ** VUnit)
      [v] => Give v
      _   => unfit
    run (InstJump target) _ _ = leaves (Jump target)
    run (InstSwitch arms other) _ vs = leaves $ case map switchValue vs of
      [Just k] => Pick (dispatch k arms other)
      _        => unfit
    run (InstTailCall callee) _ _ = leaves $
      maybe (Stop (StopFault (FaultMissingFn nd.nodeId) h)) Become (find (\f => f.fnId == callee) prog)
    run (InstCrash cause loc) _ vs = leaves $
      maybe unfit (\payload => Stop (reportCrash nd.nodeId payload loc h)) (crashPayload cause vs)

||| Only a jump leaves regions, so only a jump drops what they computed: the
||| values of the regions it leaves and of the target's last round. An arm or a
||| body starts inside the running region, whose values are all current.
public export
pruneEnvForRegion : FnGraph -> RegionId -> Scope -> Scope
pruneEnvForRegion fg rid env =
  MkScope (filter (\(_, def, _) => let home = defHome def in home /= rid && dominates fg.regions home rid) env.bound) []

public export
next : List FnGraph -> (self : FnGraph) -> (nd : UOpNode) -> List Val -> Heap -> Next (instrRegions nd.instr) nd.ty
next = nextWith noHostOracle

mutual

  -- Build, range and reduction thread fuel linearly across iterations so nested
  -- loops cannot multiply the step budget exponentially.
  public export
  evalIndexedWith : HostOracle -> (fuel : Nat) -> (0 _ : Accessible LT fuel) ->
                    List FnGraph -> FnGraph -> RegionId -> Maybe Coordinate ->
                    Scope -> Heap -> Loop t -> Either EvalStop (Loop t, Heap, FuelRem fuel)
  evalIndexedWith _ fuel _ _ _ _ Nothing _ h loop = Right (loop, h, MkFuelRem fuel reflexive)
  evalIndexedWith _ Z _ _ _ _ (Just _) _ h _ = Left (StopFault FaultOutOfFuel h)
  evalIndexedWith oracle (S k) (Access rec) prog fg body (Just point) env h loop = do
    let args = foldl (\vs, at => mkVBits W64 Signed (fst at) :: vs) [] point
    (v, h1, MkFuelRem r1 le1) <- evalRegionWith oracle k (rec k reflexive) prog fg body args env h
    loop1 <- orFault h1 (afterRound body loop v)
    (res, h2, MkFuelRem r2 le2) <- evalIndexedWith oracle r1 (rec r1 (LTESucc le1)) prog fg body (advance point) env h1 loop1
    Right (res, h2, MkFuelRem r2 (lteSuccRight (transitive le2 le1)))

  -- Structurally recursive on the statement spine: straight-line statements spend
  -- zero activation fuel, and sub-activations thread remaining fuel linearly.
  public export
  evalStmtsWith : HostOracle -> {0 cap : _} -> (0 _ : Accessible LT (S cap)) ->
                  (cur : Nat) -> (0 _ : LTE cur cap) ->
                  List FnGraph -> FnGraph -> List UOpId -> Scope -> Heap ->
                  Either EvalStop (Scope, Heap, FuelRem cur)
  evalStmtsWith _ _ cur _ _ _ [] env h = Right (env, h, MkFuelRem cur reflexive)
  evalStmtsWith oracle acc@(Access rec) cur ok prog fg (uid :: rest) env h = do
    let Just nd = lookupNode uid fg.nodes | Nothing => Left (StopFault (FaultMissingNode uid) h)
    (operands, env1) <- orFault h (demandOperands fg nd.src env)
    (v, h1, MkFuelRem r1 le1) <- followWith oracle cur (rec cur (LTESucc ok)) prog fg env1 (nextWith oracle prog fg nd operands h)
    (env2, h2, MkFuelRem r2 le2) <- evalStmtsWith oracle acc r1 (transitive le1 ok) prog fg rest (setVal nd v env1) h1
    Right (env2, h2, MkFuelRem r2 (transitive le2 le1))

  public export
  followWith : HostOracle -> (cur : Nat) -> (0 _ : Accessible LT cur) -> List FnGraph -> FnGraph -> Scope -> Next bodies t ->
               Either EvalStop (Value t, Heap, FuelRem cur)
  followWith _ cur _ _ _ _ (Done r) = map (\(v, h) => (v, h, MkFuelRem cur reflexive)) r
  followWith oracle cur acc prog _ _ (Apart owner body args h finish) = do
    (v, h1, rem) <- evalRegionWith oracle cur acc prog owner body args (MkScope [] []) h
    (w, h2) <- finish v h1
    Right (w, h2, rem)
  followWith oracle cur acc prog fg env (Each body at loop h) = do
    (ended, h1, rem) <- evalIndexedWith oracle cur acc prog fg body at env h loop
    let done = loopResult ended h1
    Right (fst done, snd done, rem)
  followWith _ _ _ _ _ _ (Leaves misplaced _) = Left misplaced

  public export
  evalRegionWith : HostOracle -> (fuel : Nat) -> (0 _ : Accessible LT fuel) ->
                   List FnGraph -> FnGraph -> RegionId -> List Val -> Scope -> Heap ->
                   Either EvalStop (Val, Heap, FuelRem fuel)
  evalRegionWith _ Z _ _ _ _ _ _ h = Left (StopFault FaultOutOfFuel h)
  evalRegionWith oracle (S k) acc@(Access rec) prog fg rid args env h = do
    let Just rn = lookupRegion rid fg.regions | Nothing => Left (StopFault (FaultMissingRegion rid) h)
    let Right env0 = bindParams rid rn.args args env | Left f => Left (StopFault f h)
    (env1, h1, MkFuelRem r1 le1) <- evalStmtsWith oracle acc k reflexive prog fg rn.stmts env0 h
    (v, h2, MkFuelRem r2 le2) <- evalTermWith oracle r1 (rec r1 (LTESucc le1)) prog fg rn.term env1 h1
    Right (v, h2, MkFuelRem r2 (lteSuccRight (transitive le2 le1)))

  public export
  evalTermWith : HostOracle -> (fuel : Nat) -> (0 _ : Accessible LT fuel) ->
                 List FnGraph -> FnGraph -> UOpId -> Scope -> Heap ->
                 Either EvalStop (Val, Heap, FuelRem fuel)
  evalTermWith oracle fuel acc prog fg tid env h = do
    let Just tn = lookupNode tid fg.nodes | Nothing => Left (StopFault (FaultMissingNode tid) h)
    (vs, env1) <- orFault h (demandOperands fg tn.src env)
    goOnWith oracle fuel acc prog fg tn.op env1 vs h (nextWith oracle prog fg tn vs h)

  public export
  goOnWith : HostOracle -> (fuel : Nat) -> (0 _ : Accessible LT fuel) -> List FnGraph -> FnGraph -> Op -> Scope -> List Val -> Heap ->
             Next bodies t -> Either EvalStop (Val, Heap, FuelRem fuel)
  goOnWith _ _ _ _ _ op _ _ h (Done _) = Left (StopFault (FaultMisplaced op) h)
  goOnWith _ _ _ _ _ op _ _ h (Apart _ _ _ _ _) = Left (StopFault (FaultMisplaced op) h)
  goOnWith _ _ _ _ _ op _ _ h (Each _ _ _ _) = Left (StopFault (FaultMisplaced op) h)
  goOnWith _ _ _ _ _ _ _ _ _ (Leaves _ (Stop stop)) = Left stop
  goOnWith _ fuel _ _ _ _ _ _ h (Leaves _ (Give v)) = Right (v, h, MkFuelRem fuel reflexive)
  goOnWith oracle fuel acc prog fg _ env vs h (Leaves _ (Jump target)) = evalRegionWith oracle fuel acc prog fg target vs (pruneEnvForRegion fg target env) h
  goOnWith oracle fuel acc prog fg _ env _ h (Leaves _ (Pick arm)) = evalRegionWith oracle fuel acc prog fg arm [] env h
  goOnWith oracle fuel acc prog _ _ _ vs h (Leaves _ (Become to)) = evalRegionWith oracle fuel acc prog to to.root vs (MkScope [] []) h

public export
follow : (cur : Nat) -> (0 _ : Accessible LT cur) -> List FnGraph -> FnGraph -> Scope -> Next bodies t -> Either EvalStop (Value t, Heap, FuelRem cur)
follow = followWith noHostOracle

public export
goOn : (fuel : Nat) -> (0 _ : Accessible LT fuel) -> List FnGraph -> FnGraph -> Op -> Scope -> List Val -> Heap -> Next bodies t -> Either EvalStop (Val, Heap, FuelRem fuel)
goOn = goOnWith noHostOracle

-- The caller has already demanded both arguments. Both deleted steps must
-- finish at the same heap, including its trace and credits. Relating the
-- returns alone would miss a fault in either step.
public export
0 HeadSteps : (sid, cid : Nat) -> (box, field, ret, direct : UOpNode) -> Type
HeadSteps sid cid box field ret direct =
  (prog : List FnGraph) -> (before, after : FnGraph) -> (x, y : Bool) -> (h : Heap) ->
  elem sid h.uncounted = True ->
  let first = the Val (TBool ** VBool x)
      args = [first, the Val (TBool ** VBool y)]
      pair = the Val (TSum sid ** VPlain sid cid args)
      scope = MkScope [] []
      step : UOpNode -> List Val -> Either EvalStop (Val, Heap)
      step n vs = map (\(v, hp, _) => (the Val (n.ty ** v), hp))
                      (follow 0 (sizeAccessible 0) prog before scope (next prog before n vs h))
      give : FnGraph -> UOpNode -> Either EvalStop (Val, Heap, FuelRem 0)
      give f n = goOn 0 (sizeAccessible 0) prog f n.op scope [first] h (next prog f n [first] h)
  in (step box args = Right (pair, h), step field [pair] = Right (first, h),
      give before ret = give after direct, dropVal VDFull pair h = Right h)

export
0 headSteps : (sid, cid : Nat) -> (r : RegionId) -> (x, y, b, f, t : UOpId) ->
  HeadSteps sid cid (allocatedNode b (TSum sid) r [x,y] (InstCon sid cid FreshCell))
                    (allocatedNode f TBool r [b] (InstField sid cid 0))
                    (mkTermNode t r [f] InstReturn).node (mkTermNode t r [x] InstReturn).node
headSteps sid cid r x y b f t prog before after a d h uncounted with (decEqTy (TSum sid) (TSum sid)) proof ok
  _ | No no = void (no Refl)
  _ | Yes Refl = rewrite uncounted in rewrite ok in (Refl, Refl, Refl, Refl)

||| Execute a flat arena function with an explicit host/device boundary oracle.
public export
runFnWith : HostOracle -> Nat -> List FnGraph -> FnGraph -> List Val -> Heap -> EvalOutcome
runFnWith oracle fuel prog fg args h =
  case evalRegionWith oracle fuel (sizeAccessible fuel) prog fg fg.root args (MkScope [] []) h of
    Left stop => stopToOutcome stop
    Right (v, h1, _) => case found fg.retTy (Leaving fg.root) v of
      Left f  => OutFault f h1
      Right _ => OutReturned v h1

||| Execute a flat arena function on the default no-host-oracle evaluator.
public export
runFn : Nat -> List FnGraph -> FnGraph -> List Val -> Heap -> EvalOutcome
runFn = runFnWith noHostOracle

||| A normal return releases the result, then what each CAF holds.
public export
settle : Val -> Heap -> Either MachineFault Heap
settle v h = dropVal VDFull v h >>= \h1 => foldlM root ({ cafs := [] } h1) (map snd h1.cafs)
  where
    root : Heap -> (e : Ty ** Addr (Arrays e)) -> Either MachineFault Heap
    root h (e ** a) = contents a h >>= \(slots, _) => freeNode a slots h

||| Execute a function with an explicit oracle, `settle` it, and fault with
||| `FaultMemoryLeak` if any object, unconsumed TRMC hole or unpopped frame remains.
public export
runFnCheckedWith : HostOracle -> Nat -> List FnGraph -> FnGraph -> List Val -> Heap -> EvalOutcome
runFnCheckedWith oracle fuel prog fg args h =
  case runFnWith oracle fuel prog fg args h of
    OutReturned v h1 =>
      case settle v h1 of
        Left f => OutFault f h1
        Right h2 =>
          case h2.liveAllocCount + length h2.frames of
            Z => OutReturned v h2
            leaked@(S _) => OutFault (FaultMemoryLeak leaked) h2
    other => other

public export
runFnChecked : Nat -> List FnGraph -> FnGraph -> List Val -> Heap -> EvalOutcome
runFnChecked = runFnCheckedWith noHostOracle

public export
prefixBefore : UOpId -> List UOpId -> Maybe (List UOpId)
prefixBefore _ [] = Nothing
prefixBefore target (u :: us) =
  if u == target then Just [] else map (u ::) (prefixBefore target us)

-- Point-sensitive, isolation-respecting lexical visibility at `(rid, uid)`:
-- stops at isolated regions (`RgnLambda`, `RgnMemo`, `RgnUpdateBody`), requires
-- `uid` to belong to `rid` (returning `[]` on missing/wrong-region `uid`), and
-- includes only bindings strictly before the owning instruction, declaration
-- position, or exit of each ancestor region (never later parent statements).
public export
inScopeAt : FnGraph -> RegionId -> UOpId -> List (UOpId, Ty)
inScopeAt fg rid uid =
  case (lookupRegion rid fg.regions, lookupNode uid fg.nodes) of
    (Just rn, Just nd) =>
      if nd.home /= rid then []
      else case (if uid == rn.term then Just rn.stmts else prefixBefore uid rn.stmts) of
        Nothing => []
        Just prior =>
          let hereBinds = map (\a => (a.argId, a.argTy)) rn.args ++ mapMaybe lookupTy prior
          in if isIsolatedKind rn.kind then hereBinds
             else case rn.parent of
               Nothing => hereBinds
               Just p  => climb (length fg.regions) [rid] rid p ++ hereBinds
    _ => []
  where
    lookupTy : UOpId -> Maybe (UOpId, Ty)
    lookupTy u = map (\n => (u, n.ty)) (lookupNode u fg.nodes)

    parentVisibleStmts : RegionNode -> RegionId -> List UOpId
    parentVisibleStmts pr childId =
      case find (\u => maybe False (\n => elem childId (instrRegions n.instr)) (lookupNode u fg.nodes)) pr.stmts of
        Just ownerU => fromMaybe [] (prefixBefore ownerU pr.stmts)
        Nothing =>
          case find (\(_, dest) => dest == childId) pr.decls of
            Just (pos, _) => take pos pr.stmts
            Nothing       => pr.stmts

    climb : Nat -> List RegionId -> RegionId -> RegionId -> List (UOpId, Ty)
    climb Z _ _ _ = []
    climb (S k) seen childId curId =
      if elem curId seen then []
      else case lookupRegion curId fg.regions of
        Nothing => []
        Just pr =>
          let prBinds = map (\a => (a.argId, a.argTy)) pr.args ++
                        mapMaybe lookupTy (parentVisibleStmts pr childId)
          in if isIsolatedKind pr.kind then prBinds
             else case pr.parent of
               Nothing => prBinds
               Just gp => climb k (curId :: seen) curId gp ++ prBinds

public export 0 TracePrefix : List Event -> List Event -> Type
TracePrefix xs ys = (rest : List Event ** xs ++ rest = ys)

public export
0 prefixRefl : (xs : List Event) -> TracePrefix xs xs
prefixRefl xs = ([] ** appendNilRightNeutral xs)

public export 0 BoundTyped : List (UOpId, Ty) -> Scope -> Type
BoundTyped bs env = (u : UOpId) -> (t : Ty) -> Elem (u, t) bs -> (v : Value t ** worth u env = Just (t ** v))

public export 0 TotalDemand : FnGraph -> List (UOpId, Ty) -> UOpId -> Type
TotalDemand fg bs u = (env : Scope) -> BoundTyped bs env -> (v : Val ** e' : Scope ** demandOne fg (S (length fg.nodes)) u env = Right (v, e'))

public export
0 ValidArgsFor : Maybe (List BlockArg) -> List Val -> Type
ValidArgsFor Nothing _ = Void
ValidArgsFor (Just ps) args = map DPair.fst args = map (.argTy) ps

public export 0 ValidArgs : FnGraph -> List Val -> Type
ValidArgs fg args = ValidArgsFor fg.rootArgs args

public export
plainScalarOk : Val -> Bool
plainScalarOk (_ ** VFin b val) = b >= 2 && val < b
plainScalarOk v = isPlainVal v

-- Live/static/token storage checks (rejects `Dead` and absent addresses).
public export
stateAlive : Either MachineFault (State k) -> Bool
stateAlive (Right (Live _ _))  = True
stateAlive (Right (Static _))  = True
stateAlive (Right (Token _ _)) = True
stateAlive _                   = False

public export
addrAlive : {k : Kind} -> Addr k -> Heap -> Bool
addrAlive a h = stateAlive (stateAt a h)

public export
statePresent : Either MachineFault (State k) -> Bool
statePresent (Right _) = True
statePresent (Left _)  = False

public export
addrPresent : {k : Kind} -> Addr k -> Heap -> Bool
addrPresent a h = statePresent (stateAt a h)

public export
addrOk : (allowDead : Bool) -> {k : Kind} -> Addr k -> Heap -> Bool
addrOk False a h = addrAlive a h
addrOk True  a h = addrPresent a h

0 aliveImpliesPresent : {0 k : Kind} -> {0 a : Addr k} -> {0 h : Heap} ->
                        addrAlive a h = True -> addrPresent a h = True
aliveImpliesPresent {a} {h} ok with (stateAt a h)
  _ | Right (Live _ _)  = Refl
  _ | Right (Static _)  = Refl
  _ | Right (Token _ _) = Refl
  _ | Right Dead        = absurd ok
  _ | Left _            = absurd ok

public export
viewInBounds : Integer -> Vect n (Integer, Integer) -> Integer -> Bool
viewInBounds off axes len =
  if off < 0 || len < 0 then False
  else if any (\(ext, _) => ext < 0) (toList axes) then False
  else if any (\(ext, _) => ext == 0) (toList axes) then True
  else
    let (lo, hi) = foldl (\(mn, mx), (ext, str) =>
          let span = (ext - 1) * str
          in if span >= 0 then (mn, mx + span) else (mn + span, mx)) (off, off) axes
    in lo >= 0 && hi < len

public export
lookupCtorTys : List (Nat, List (List Ty)) -> Nat -> Nat -> Maybe (List Ty)
lookupCtorTys sums sid cid = lookup sid sums >>= getAt cid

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

0 splitAnd : {0 a, b : Bool} -> (a && b) = True -> (a = True, b = True)
splitAnd {a = True} {b = True} Refl = (Refl, Refl)
splitAnd {a = False} Refl impossible
splitAnd {a = True} {b = False} Refl impossible

0 rightEq : {0 a, b : Type} -> {0 x, y : b} -> the (Either a b) (Right x) = Right y -> x = y
rightEq Refl = Refl

0 headRowEq : {0 k, kind : Kind} -> {0 a : Addr k} -> {0 st : State kind} -> {0 s : State k} ->
              (0 sk : Maybe (kind = k)) -> headRowTy sk a st = Right s ->
              (p : kind = k ** replace {p = State} p st = s)
headRowEq (Just Refl) eq = (Refl ** rightEq eq)
headRowEq Nothing eq = absurd eq

0 eqNatTrue : (a, b : Nat) -> (a == b) = True -> a = b
eqNatTrue Z Z _ = Refl
eqNatTrue (S a) (S b) eq = cong S (eqNatTrue a b eq)
eqNatTrue Z (S _) eq = absurd eq
eqNatTrue (S _) Z eq = absurd eq

0 ltNotEq : (a, b : Nat) -> (a < b) = True -> (a == b) = False
ltNotEq Z Z lt = absurd lt
ltNotEq Z (S _) _ = Refl
ltNotEq (S _) Z lt = absurd lt
ltNotEq (S a) (S b) lt = ltNotEq a b lt

public export
justInj : {0 a : Type} -> {0 x, y : a} -> the (Maybe a) (Just x) = Just y -> x = y
justInj Refl = Refl

public export
decEqBuiltinSym : (x, y : BuiltinSym) -> Dec (x = y)
decEqBuiltinSym x y = case decEq (symCode x) (symCode y) of
  No neq => No (\eq => neq (cong symCode eq))
  Yes eq => Yes (justInj (trans (sym (symCodeRoundtrip x))
                                (trans (cong symFromCode eq) (symCodeRoundtrip y))))

public export
decEqTys : (xs, ys : List Ty) -> Dec (xs = ys)
decEqTys [] [] = Yes Refl
decEqTys (x :: xs) (y :: ys) = case (decEqTy x y, decEqTys xs ys) of
  (Yes Refl, Yes Refl) => Yes Refl
  (No neq, _)          => No (\Refl => neq Refl)
  (_, No neq)          => No (\Refl => neq Refl)
decEqTys [] (_ :: _) = No (\case Refl impossible)
decEqTys (_ :: _) [] = No (\case Refl impossible)

||| Single runtime constructor for `CheckedOpaque`, delegating external calls
||| directly to `UOp.ExtSym.parseExternalCall`.
public export
checkOpaque : (imports : RustRegistry) -> (op : OpaqueOp) -> (argTys : List Ty) -> (retTy : Ty) ->
              Maybe (CheckedOpaque imports op argTys retTy)
checkOpaque _ (OpqSync s) [] TUnit = Just (CheckedSync s)
checkOpaque _ (OpqSync _) _  _     = Nothing
checkOpaque _ (OpqShuffle m) [valTy, TInt w sg] retTy =
  case decEqTy valTy retTy of
    Yes Refl => Just (CheckedShuffle m valTy w sg)
    No _     => Nothing
checkOpaque _ (OpqShuffle _) _ _ = Nothing
checkOpaque imports (OpqExt (BuiltinCall s)) argTys retTy with (parseExternalCall imports (BuiltinCall s) argTys retTy) proof p
  _ | Left _ = Nothing
  _ | Right (CheckedBuiltin s') =
        case (decEqBuiltinSym s' s, decEqTy retTy (builtinExtSym s).ret) of
          (Yes Refl, Yes Refl) => Just (CheckedBuiltinOp s argTys p)
          _                    => Nothing
  _ | Right (CheckedRust _) = Nothing
checkOpaque imports (OpqExt (RustCall nm)) argTys retTy with (parseExternalCall imports (RustCall nm) argTys retTy) proof p
  _ | Left _ = Nothing
  _ | Right (CheckedRust leaf) =
        case (decEqTys argTys leaf.operands, decEqTy retTy leaf.result) of
          (Yes Refl, Yes Refl) => Just (CheckedRustOp nm leaf p)
          _                    => Nothing
  _ | Right (CheckedBuiltin _) = Nothing

public export
0 rejectedExtNotChecked : {0 imports : RustRegistry} -> {0 ext : External} ->
                          {0 argTys : List Ty} -> {0 retTy : Ty} -> {0 err : ExtSymError} ->
                          parseExternalCall imports ext argTys retTy = Left err ->
                          CheckedOpaque imports (OpqExt ext) argTys retTy -> Void
rejectedExtNotChecked rej (CheckedBuiltinOp _ _ ok) = absurd (trans (sym rej) ok)
rejectedExtNotChecked rej (CheckedRustOp _ _ ok)    = absurd (trans (sym rej) ok)

0 lookupElemNat : (x : Nat) -> (y : val) -> (rows : List (Nat, val)) ->
                  lookup x rows = Just y -> Elem (x, y) rows
lookupElemNat _ _ [] eq = absurd eq
lookupElemNat x y ((k, v) :: rest) eq with (x == k) proof p
  _ | True = rewrite eqNatTrue x k p in rewrite justInj eq in Here
  _ | False = There (lookupElemNat x y rest eq)

0 elemKeyLt : {0 bound, n : Nat} -> {0 x : val} -> {0 rows : List (Nat, val)} ->
              allKeysBelow bound rows = True -> Elem (n, x) rows -> (n < bound) = True
elemKeyLt {rows = ((_, _) :: _)} ok Here = fst (splitAnd ok)
elemKeyLt {rows = ((_, _) :: _)} ok (There p) = elemKeyLt (snd (splitAnd ok)) p

0 rowAtToElem : {0 k : Kind} -> {0 a : Addr k} -> {0 s : State k} ->
                (rows : List (Nat, (j : Kind ** State j))) ->
                rowAt a rows = Right s ->
                Elem (a.number, (k ** s)) rows
rowAtToElem rows eq with (lookup a.number rows) proof lk
  _ | Nothing = absurd eq
  _ | Just (kind ** st) =
        let (Refl ** sEq) = headRowEq (sameKind kind k) eq
        in rewrite sym sEq in lookupElemNat a.number (kind ** st) rows lk

-- Unified live/present address-closure checks (False excludes absent AND `Dead`; True allows `Dead` in historical trace events).
mutual
  public export
  allAddrsAt : (allowDead : Bool) -> Heap -> Val -> Bool
  allAddrsAt ad h (_ ** VCell a)           = addrOk ad a h
  allAddrsAt ad h (_ ** VArray OfArray a)  = addrOk ad a h
  allAddrsAt ad h (_ ** VArray OfShared a) = addrOk ad a h
  allAddrsAt ad h (_ ** VArray OfRef a)    = addrOk ad a h
  allAddrsAt ad h (_ ** VArray OfBuffer a) = addrOk ad a h
  allAddrsAt ad h (_ ** VView a _ _)       = addrOk ad a h
  allAddrsAt ad h (_ ** VHole a)           = addrOk ad a h
  allAddrsAt ad h (_ ** VMemo a)           = addrOk ad a h
  allAddrsAt ad h (_ ** VToken (Just a))   = addrOk ad a h
  allAddrsAt ad h (_ ** VPlain _ _ vs)     = allAddrsAtList ad h vs
  allAddrsAt ad h (_ ** VClosure _ _ vs)   = allAddrsAtList ad h vs
  allAddrsAt _  _ _                        = True

  public export
  allAddrsAtList : (allowDead : Bool) -> Heap -> List Val -> Bool
  allAddrsAtList _  _ []        = True
  allAddrsAtList ad h (v :: vs) = allAddrsAt ad h v && allAddrsAtList ad h vs

public export
allAddrsLive : Heap -> Val -> Bool
allAddrsLive = allAddrsAt False

public export
allAddrsLiveList : Heap -> List Val -> Bool
allAddrsLiveList = allAddrsAtList False

public export
eventAddrsPresent : Heap -> Event -> Bool
eventAddrsPresent h (EvOpaque _ vs _) = allAddrsAtList True h vs
eventAddrsPresent _ _                 = True

public export
eventsAddrsPresent : Heap -> List Event -> Bool
eventsAddrsPresent _ []        = True
eventsAddrsPresent h (e :: es) = eventAddrsPresent h e && eventsAddrsPresent h es

public export
heapTraceClosed : Heap -> Bool
heapTraceClosed h = eventsAddrsPresent h h.traceRev

public export
stateVals : {k : Kind} -> State k -> List Val
stateVals (Live _ c)   = children c
stateVals (Static c)   = children c
stateVals (Token _ fs) = children (Cell (MkCtorTag 0 0) fs)
stateVals Dead         = []

public export
rowsAddrsLive : Heap -> List (Nat, (k : Kind ** State k)) -> Bool
rowsAddrsLive _ [] = True
rowsAddrsLive h ((_, (_ ** st)) :: rest) = allAddrsLiveList h (stateVals st) && rowsAddrsLive h rest

public export
heapAddrsClosed : Heap -> Bool
heapAddrsClosed h = rowsAddrsLive h h.objects

public export
0 OutcomeClosed : EvalOutcome -> Type
OutcomeClosed (OutReturned v h)  = (heapAddrsClosed h = True, heapTraceClosed h = True, allAddrsLive h v = True)
OutcomeClosed (OutExited _ h)    = (heapAddrsClosed h = True, heapTraceClosed h = True)
OutcomeClosed (OutCrashed _ _ h) = (heapAddrsClosed h = True, heapTraceClosed h = True)
OutcomeClosed (OutFault _ h)     = (heapAddrsClosed h = True, heapTraceClosed h = True)

-- Unified ownership & aliasing checks on entry arguments.
mutual
  public export
  valAddrs : (linearOnly : Bool) -> Val -> List (k : Kind ** Addr k)
  valAddrs False (_ ** VCell a)         = [(Cells ** a)]
  valAddrs False (_ ** VArray _ a)      = [(_ ** a)]
  valAddrs False (_ ** VView a _ _)     = [(_ ** a)]
  valAddrs _     (_ ** VHole a)         = [(Holes ** a)]
  valAddrs False (_ ** VMemo a)         = [(_ ** a)]
  valAddrs _     (_ ** VToken (Just a)) = [(Cells ** a)]
  valAddrs l     (_ ** VPlain _ _ vs)   = valAddrsList l vs
  valAddrs l     (_ ** VClosure _ _ vs) = valAddrsList l vs
  valAddrs _     _                      = []

  public export
  valAddrsList : (linearOnly : Bool) -> List Val -> List (k : Kind ** Addr k)
  valAddrsList _ []        = []
  valAddrsList l (v :: vs) = valAddrs l v ++ valAddrsList l vs

public export
ownedAddrs : Val -> List Nat
ownedAddrs v = map (\(_ ** a) => a.number) (valAddrs False v)

public export
linearAddrs : Val -> List Nat
linearAddrs v = map (\(_ ** a) => a.number) (valAddrs True v)

public export
disjointNats : List Nat -> List Nat -> Bool
disjointNats xs ys = all (\x => not (elem x ys)) xs

public export
isUniqueAddr : {k : Kind} -> Addr k -> Heap -> Bool
isUniqueAddr a h = case stateAt a h of
  Right (Live Z _) => True
  _                => False

public export
allUniqueCredit : Val -> Heap -> Bool
allUniqueCredit v h = all (\(_ ** a) => isUniqueAddr a h) (valAddrs False v)

public export
uniqueAddrsOk : List BlockArg -> List Val -> Heap -> Bool
uniqueAddrsOk ps args h = go ps args [] []
  where
    go : List BlockArg -> List Val -> List Nat -> List Nat -> Bool
    go [] [] _ _ = True
    go (p :: ps') (v :: vs') seenAll seenStrict =
      let oa = ownedAddrs v
          la = linearAddrs v
          linOk = disjointNats la seenAll
          uniqOk = case p.argMode of
                     Unique => allUniqueCredit v h && disjointNats oa seenAll
                     _      => disjointNats oa seenStrict
          strict' = case p.argMode of
                      Unique => oa ++ la ++ seenStrict
                      _      => la ++ seenStrict
      in linOk && uniqOk && go ps' vs' (oa ++ seenAll) strict'
    go _ _ _ _ = False

public export
0 ArgOwnFor : Maybe (List BlockArg) -> List Val -> Heap -> Type
ArgOwnFor Nothing _ _ = Void
ArgOwnFor (Just ps) args h = uniqueAddrsOk ps args h = True

public export
0 ArgOwnershipOk : (0 fg : FnGraph) -> (0 args : List Val) -> (0 h : Heap) -> Type
ArgOwnershipOk fg args h = ArgOwnFor fg.rootArgs args h

-- Flat, non-dereferencing computable validity check (O(|heap|), supports cyclic refs).
public export
addrMatches : {k : Kind} -> (Contents k -> Bool) -> Addr k -> Heap -> Bool
addrMatches p a h = case stateAt a h of
  Right (Live _ c) => p c
  Right (Static c) => p c
  _                => False

public export
isTokenAddr : Addr Cells -> Heap -> Bool
isTokenAddr a h = case stateAt a h of
  Right (Token _ _) => True
  _                 => False

mutual
  public export
  validVal : (fo : Bool) -> List (Nat, List (List Ty)) -> List Nat -> Heap -> Val -> Bool
  validVal _  _    _     _ v@(_ ** VFin _ _)        = plainScalarOk v
  validVal fo sums plain h (_ ** VPlain sid cid vs) =
    validVals fo sums plain h vs &&
    lookupCtorTys sums sid cid == Just (map DPair.fst vs) &&
    (case vs of [] => True; _ => elem sid plain)
  validVal _  _    _     h (TSum sid ** VCell a)    = addrMatches (\case Cell tag _ => tag.sumId == sid) a h
  validVal _  _    _     h (_ ** VArray OfArray a)  = addrMatches (\_ => True) a h
  validVal _  _    _     h (_ ** VArray OfShared a) = addrMatches (\_ => True) a h
  validVal _  _    _     h (_ ** VArray OfRef a)    = addrMatches (\_ => True) a h
  validVal _  _    _     h (_ ** VArray OfBuffer a) = addrMatches (\_ => True) a h
  validVal _  _    _     h (_ ** VView a off axes)  = addrMatches (\case Slots ss => viewInBounds off axes (cast (length ss))) a h
  validVal _  _    _     h (THolePtr t ** VHole a)  = addrMatches (\case Hole mv => maybe True (\x => fst x == t) mv) a h
  validVal fo _    _     h (_ ** VMemo a)           = not fo && addrMatches (\_ => True) a h
  validVal fo sums plain h (_ ** VClosure fg r cs)  = validVals fo sums plain h cs && not fo && isJust (lookupRegion r fg.regions)
  validVal _  _    _     _ (_ ** VToken Nothing)    = True
  validVal _  _    _     h (_ ** VToken (Just a))   = isTokenAddr a h
  validVal _  _    _     _ _                        = True

  public export
  validVals : (fo : Bool) -> List (Nat, List (List Ty)) -> List Nat -> Heap -> List Val -> Bool
  validVals _  _    _     _ []        = True
  validVals fo sums plain h (v :: vs) = validVal fo sums plain h v && validVals fo sums plain h vs

public export
validField : Bool -> List (Nat, List (List Ty)) -> List Nat -> Heap -> Ty -> Field -> Bool
validField fo sums plain h t (Whole v) = validVal fo sums plain h v && fst v == t
validField _  _    _     h t (Open a)  = addrMatches (\case Hole mv => maybe True (\x => fst x == t) mv) a h

public export
validFields : Bool -> List (Nat, List (List Ty)) -> List Nat -> Heap -> List Ty -> List Field -> Bool
validFields _  _    _     _ []        []        = True
validFields fo sums plain h (t :: ts) (f :: fs) = validField fo sums plain h t f && validFields fo sums plain h ts fs
validFields _  _    _     _ _         _         = False

public export
validContents : {k : Kind} -> Bool -> List (Nat, List (List Ty)) -> List Nat -> Heap -> Contents k -> Bool
validContents fo sums plain h (Cell tag fs) =
  maybe False (\fTys => validFields fo sums plain h fTys fs) (lookupCtorTys sums tag.sumId tag.ctorId)
validContents fo sums plain h c@(Slots _) = validVals fo sums plain h (children c)
validContents fo sums plain h (Delayed fg r cs) = validVals fo sums plain h cs && not fo && isJust (lookupRegion r fg.regions)
validContents fo _    _     _ Forcing           = not fo
validContents {k = Memos t} fo sums plain h (Forced v) = validVal fo sums plain h (t ** v) && not fo
validContents fo sums plain h c@(Hole _) = validVals fo sums plain h (children c)

public export
validState : {k : Kind} -> Bool -> List (Nat, List (List Ty)) -> List Nat -> Heap -> State k -> Bool
validState fo sums plain h (Live _ c)    = validContents fo sums plain h c
validState fo sums plain h (Static c)    = validContents fo sums plain h c
validState fo sums plain h (Token tag fs) =
  maybe False (\fTys => validFields fo sums plain h fTys fs) (lookupCtorTys sums tag.sumId tag.ctorId)
validState _  _    _     _ Dead          = True

public export
validRows : Bool -> List (Nat, List (List Ty)) -> List Nat -> Heap -> List (Nat, (k : Kind ** State k)) -> Bool
validRows _  _    _     _ [] = True
validRows fo sums plain h ((_, (_ ** st)) :: rest) = validState fo sums plain h st && validRows fo sums plain h rest

public export
validHeap : (fo : Bool) -> List (Nat, List (List Ty)) -> List Nat -> Heap -> Bool
validHeap fo sums plain h = distinctKeysBelow h.next h.objects && heapTraceClosed h && validRows fo sums plain h h.objects

mutual
  public export
  valFns : Val -> List FnGraph
  valFns (_ ** VPlain _ _ vs)    = valsFns vs
  valFns (_ ** VClosure fg _ cs) = fg :: valsFns cs
  valFns _                       = []

  public export
  valsFns : List Val -> List FnGraph
  valsFns []        = []
  valsFns (v :: vs) = valFns v ++ valsFns vs

rowFns : {k : Kind} -> State k -> List FnGraph
rowFns (Live _ (Delayed fg _ cs)) = fg :: valsFns cs
rowFns (Static (Delayed fg _ cs)) = fg :: valsFns cs
rowFns st                         = valsFns (stateVals st)

public export
heapFns : List (Nat, (k : Kind ** State k)) -> List FnGraph
heapFns [] = []
heapFns ((_, (_ ** st)) :: rest) = rowFns st ++ heapFns rest

public export
record ValidEntryState (0 fo : Bool) (0 sums : List (Nat, List (List Ty))) (0 plain : List Nat)
                       (0 fg : FnGraph) (0 args : List Val) (0 h : Heap) where
  constructor MkValidEntryState
  0 argsOk      : ValidArgs fg args
  0 uncountedOk : h.uncounted = plain
  0 heapOk      : validHeap fo sums plain h = True
  0 valsOk      : validVals fo sums plain h args = True
  0 ownOk       : ArgOwnershipOk fg args h

public export
0 validEntryKeys : {0 fo : Bool} -> {0 sums : List (Nat, List (List Ty))} -> {0 plain : List Nat} ->
                   {0 fg : FnGraph} -> {0 args : List Val} -> {0 h : Heap} ->
                   ValidEntryState fo sums plain fg args h -> distinctKeysBelow h.next h.objects = True
validEntryKeys (MkValidEntryState _ _ hOk _ _) = fst (splitAnd hOk)

public export
0 validEntryTraceClosed : {0 fo : Bool} -> {0 sums : List (Nat, List (List Ty))} -> {0 plain : List Nat} ->
                          {0 fg : FnGraph} -> {0 args : List Val} -> {0 h : Heap} ->
                          ValidEntryState fo sums plain fg args h -> heapTraceClosed h = True
validEntryTraceClosed (MkValidEntryState _ _ hOk _ _) = fst (splitAnd (snd (splitAnd hOk)))

0 addrMatchesAlive : {0 k : Kind} -> {0 p : Contents k -> Bool} -> {0 a : Addr k} -> {0 h : Heap} ->
                     addrMatches p a h = True -> addrAlive a h = True
addrMatchesAlive {a} {h} ok with (stateAt a h)
  _ | Right (Live _ _)  = Refl
  _ | Right (Static _)  = Refl
  _ | Right (Token _ _) = absurd ok
  _ | Right Dead        = absurd ok
  _ | Left _            = absurd ok

0 isTokenAlive : {0 a : Addr Cells} -> {0 h : Heap} ->
                 isTokenAddr a h = True -> addrAlive a h = True
isTokenAlive {a} {h} ok with (stateAt a h)
  _ | Right (Token _ _) = Refl
  _ | Right (Live _ _)  = absurd ok
  _ | Right (Static _)  = absurd ok
  _ | Right Dead        = absurd ok
  _ | Left _            = absurd ok

0 maybeFalseTrue : {0 a : Type} -> {0 f : a -> Bool} -> {0 m : Maybe a} ->
                   maybe False f m = True -> (x : a ** f x = True)
maybeFalseTrue {m = Nothing} eq = absurd eq
maybeFalseTrue {m = Just x}  eq = (x ** eq)

0 mkAnd : {0 a, b : Bool} -> a = True -> b = True -> (a && b) = True
mkAnd Refl Refl = Refl

mutual
  0 validValLive : {0 fo : Bool} -> {0 sums : List (Nat, List (List Ty))} -> {0 plain : List Nat} ->
                   {0 hp : Heap} -> (v : Val) -> validVal fo sums plain hp v = True -> allAddrsLive hp v = True
  validValLive (_ ** VUnit) _            = Refl
  validValLive (_ ** VBool _) _          = Refl
  validValLive (_ ** VBits _ _ _) _      = Refl
  validValLive (_ ** VF64 _) _           = Refl
  validValLive (_ ** VF32 _) _           = Refl
  validValLive (_ ** VF16 _) _           = Refl
  validValLive (_ ** VBF16 _) _          = Refl
  validValLive (_ ** VChar _) _          = Refl
  validValLive (_ ** VFin _ _) _         = Refl
  validValLive (_ ** VBig _) _           = Refl
  validValLive (_ ** VStr _) _           = Refl
  validValLive (_ ** VBuilder _) _       = Refl
  validValLive (_ ** VPlain _ _ vs) ok   = validValsLive {hp} vs (fst (splitAnd ok))
  validValLive (_ ** VCell _) ok         = addrMatchesAlive ok
  validValLive (_ ** VArray OfArray _) ok  = addrMatchesAlive ok
  validValLive (_ ** VArray OfShared _) ok = addrMatchesAlive ok
  validValLive (_ ** VArray OfRef _) ok    = addrMatchesAlive ok
  validValLive (_ ** VArray OfBuffer _) ok = addrMatchesAlive ok
  validValLive (_ ** VView _ _ _) ok     = addrMatchesAlive ok
  validValLive (_ ** VHole _) ok         = addrMatchesAlive ok
  validValLive (_ ** VMemo _) ok         = addrMatchesAlive (snd (splitAnd ok))
  validValLive (_ ** VClosure _ _ cs) ok = validValsLive {hp} cs (fst (splitAnd ok))
  validValLive (_ ** VToken Nothing) _   = Refl
  validValLive (_ ** VToken (Just _)) ok = isTokenAlive ok

  0 validValsLive : {0 fo : Bool} -> {0 sums : List (Nat, List (List Ty))} -> {0 plain : List Nat} ->
                    {0 hp : Heap} -> (vs : List Val) -> validVals fo sums plain hp vs = True -> allAddrsLiveList hp vs = True
  validValsLive [] _ = Refl
  validValsLive (v :: vs) ok =
    let (hOk, tOk) = splitAnd ok in mkAnd (validValLive {hp} v hOk) (validValsLive {hp} vs tOk)

0 validFieldsLive : {0 fo : Bool} -> {0 sums : List (Nat, List (List Ty))} -> {0 plain : List Nat} ->
                    {0 hp : Heap} -> (ts : List Ty) -> (fs : List Field) ->
                    validFields fo sums plain hp ts fs = True ->
                    allAddrsLiveList hp (map Eval.fieldToVal fs) = True
validFieldsLive [] [] _ = Refl
validFieldsLive (_ :: ts) (Whole v :: fs) ok =
  let (hOk, tOk) = splitAnd ok in mkAnd (validValLive {hp} v (fst (splitAnd hOk))) (validFieldsLive {hp} ts fs tOk)
validFieldsLive (_ :: ts) (Open _ :: fs) ok =
  let (hOk, tOk) = splitAnd ok in mkAnd (addrMatchesAlive hOk) (validFieldsLive {hp} ts fs tOk)
validFieldsLive [] (_ :: _) ok = absurd ok
validFieldsLive (_ :: _) [] ok = absurd ok

0 validContentsLive : {0 fo : Bool} -> {0 sums : List (Nat, List (List Ty))} -> {0 plain : List Nat} ->
                      {0 hp : Heap} -> {0 k : Kind} -> (c : Contents k) ->
                      validContents fo sums plain hp c = True -> allAddrsLiveList hp (children c) = True
validContentsLive (Cell _ fs) ok               = let (ts ** tOk) = maybeFalseTrue ok in validFieldsLive {hp} ts fs tOk
validContentsLive c@(Slots _) ok               = validValsLive {hp} (children c) ok
validContentsLive (Delayed _ _ cs) ok          = validValsLive {hp} cs (fst (splitAnd ok))
validContentsLive Forcing _                    = Refl
validContentsLive {k = Memos t} (Forced v) ok  = mkAnd (validValLive {hp} (t ** v) (fst (splitAnd ok))) Refl
validContentsLive c@(Hole _) ok                = validValsLive {hp} (children c) ok

0 validStateLive : {0 fo : Bool} -> {0 sums : List (Nat, List (List Ty))} -> {0 plain : List Nat} ->
                   {0 hp : Heap} -> {0 k : Kind} -> (s : State k) ->
                   validState fo sums plain hp s = True -> allAddrsLiveList hp (stateVals s) = True
validStateLive (Live _ c) ok    = validContentsLive {hp} c ok
validStateLive (Static c) ok    = validContentsLive {hp} c ok
validStateLive (Token _ fs) ok  = let (ts ** tOk) = maybeFalseTrue ok in validFieldsLive {hp} ts fs tOk
validStateLive {k = Cells} Dead _    = Refl
validStateLive {k = Arrays _} Dead _ = Refl
validStateLive {k = Memos _} Dead _  = Refl
validStateLive {k = Holes} Dead _    = Refl

0 validRowsLive : {0 fo : Bool} -> {0 sums : List (Nat, List (List Ty))} -> {0 plain : List Nat} ->
                  {0 hp : Heap} -> (rows : List (Nat, (k : Kind ** State k))) ->
                  validRows fo sums plain hp rows = True -> rowsAddrsLive hp rows = True
validRowsLive [] _ = Refl
validRowsLive ((_, (_ ** st)) :: rest) ok =
  let (hOk, tOk) = splitAnd ok in mkAnd (validStateLive {hp} st hOk) (validRowsLive {hp} rest tOk)

public export
0 validEntryClosed : {0 fo : Bool} -> {0 sums : List (Nat, List (List Ty))} -> {0 plain : List Nat} ->
                     {0 fg : FnGraph} -> {0 args : List Val} -> {0 h : Heap} ->
                     ValidEntryState fo sums plain fg args h -> heapAddrsClosed h = True
validEntryClosed (MkValidEntryState _ _ hOk _ _) = validRowsLive h.objects (snd (splitAnd (snd (splitAnd hOk))))

0 elemLiveClosed : {0 h : Heap} -> {0 row : (Nat, (k : Kind ** State k))} ->
                   {0 rows : List (Nat, (k : Kind ** State k))} ->
                   rowsAddrsLive h rows = True -> Elem row rows ->
                   allAddrsLiveList h (stateVals (snd (snd row))) = True
elemLiveClosed {rows = ((_, (_ ** _)) :: _)} cl Here = fst (splitAnd cl)
elemLiveClosed {rows = ((_, (_ ** _)) :: _)} cl (There p) = elemLiveClosed (snd (splitAnd cl)) p

0 stateAtLiveClosed : {0 k : Kind} -> {0 a : Addr k} -> {0 h : Heap} -> {0 s : State k} ->
                      heapAddrsClosed h = True -> stateAt a h = Right s -> allAddrsLiveList h (stateVals s) = True
stateAtLiveClosed cl eq = elemLiveClosed cl (rowAtToElem h.objects eq)

export
0 transportValidEntry : {0 fo : Bool} -> {0 s1, s2 : List (Nat, List (List Ty))} -> {0 plain : List Nat} ->
                        {0 f1, f2 : FnGraph} -> {0 args : List Val} -> {0 h : Heap} ->
                        (0 sumsEq : s2 = s1) -> (0 argsEq : f2.rootArgs = f1.rootArgs) ->
                        ValidEntryState fo s1 plain f1 args h -> ValidEntryState fo s2 plain f2 args h
transportValidEntry Refl argsEq (MkValidEntryState aOk uOk hOk vOk oOk) =
  MkValidEntryState (rewrite argsEq in aOk) uOk hOk vOk (rewrite argsEq in oOk)

-- Legal boundary oracle: preserves effect permissions, frame discipline,
-- live-heap & trace closure, and relational congruence across equivalent heaps.
public export
0 ValidOracleRes : (op : OpaqueOp) -> (retTy : Ty) -> (h : Heap) -> Either EvalStop (Value retTy, Heap) -> Type
ValidOracleRes _ retTy h (Right (v, h')) =
  (heapAddrsClosed h' = True, heapTraceClosed h' = True, allAddrsLive h' (retTy ** v) = True,
   h'.frames = h.frames, h'.uncounted = h.uncounted, TracePrefix (heapTrace h) (heapTrace h'))
ValidOracleRes op _ h (Left (StopExited _ h')) =
  ((opaqueEffects op).exit = True, heapAddrsClosed h' = True, heapTraceClosed h' = True, TracePrefix (heapTrace h) (heapTrace h'))
ValidOracleRes op _ h (Left (StopCrashed _ _ h')) =
  ((opaqueEffects op).crash = True, heapAddrsClosed h' = True, heapTraceClosed h' = True, TracePrefix (heapTrace h) (heapTrace h'))
ValidOracleRes _ _ _ (Left (StopFault _ _)) = Void

-- Entry predicates over the actual linked module (zero arbitrary-trace `EntryCall`).
public export
0 LegalEntry : (0 mod : UIRModule) -> (0 plain : List Nat) -> (0 fg : FnGraph) -> (0 args : List Val) -> (0 h : Heap) -> Type
LegalEntry mod plain fg args h =
  (Elem fg mod.fns, ValidEntryState False mod.sums plain fg args h, All (\f => Elem f mod.fns) (valsFns args ++ heapFns h.objects))

public export
0 RootEntryOk : (0 plain : List Nat) -> (0 m : UIRModule) -> (0 fg : FnGraph) -> (0 args : List Val) -> (0 h : Heap) -> Type
RootEntryOk plain m fg args h =
  (h.frames = [], ValidEntryState True m.sums plain fg args h)

||| A concrete call edge witnessed directly by a single evaluator step (`nextWith`).
public export
data ActualCallEdge : (0 oracle : HostOracle) -> (0 mod : UIRModule) ->
                      (0 caller, callee : FnGraph) -> (0 callArgs : List Val) -> (0 h : Heap) -> Type where
  DirectEdge : (0 inM : Elem caller mod.fns) -> (0 inM' : Elem callee mod.fns) ->
               (0 nd : UOpNode) -> (0 inN : Elem nd caller.nodes) ->
               (0 ops : List Val) -> (0 h0 : Heap) ->
               (0 cont : Val -> Heap -> Either EvalStop (Value nd.ty, Heap)) ->
               (0 step : nextWith oracle mod.fns caller nd ops h0 = Apart callee callee.root callArgs h cont) ->
               ActualCallEdge oracle mod caller callee callArgs h
  TailEdge   : (0 inM : Elem caller mod.fns) -> (0 inM' : Elem callee mod.fns) ->
               (0 nd : UOpNode) -> (0 inN : Elem nd caller.nodes) ->
               (0 stop : EvalStop) ->
               (0 step : nextWith oracle mod.fns caller nd callArgs h = Leaves stop (Become callee)) ->
               ActualCallEdge oracle mod caller callee callArgs h

-- Linked endpoint record (bundles module + `Arena.LinkedProof` at its exact phase/registry).
public export
record LinkedMod (0 ph : Phase) (0 imports : RustRegistry) (0 plain : List Nat) where
  constructor MkLinkedMod
  mod      : UIRModule
  0 linked : LinkedProof ph imports mod

-- ONE unified observational relation (exact bit-for-bit scalar equality, live-heap address bijection).
public export
data All2 : {0 a, b : Type} -> (0 r : a -> b -> Type) -> List a -> List b -> Type where
  Nil2  : All2 r [] []
  Cons2 : {0 x : a} -> {0 y : b} -> r x y -> All2 r xs ys -> All2 r (x :: xs) (y :: ys)

0 all2Sym : {0 a : Type} -> {0 r1, r2 : a -> a -> Type} -> {0 xs, ys : List a} ->
            ({0 x, y : a} -> r1 x y -> r2 y x) -> All2 r1 xs ys -> All2 r2 ys xs
all2Sym _ Nil2 = Nil2
all2Sym f (Cons2 p ps) = Cons2 (f p) (all2Sym f ps)

0 all2Trans : {0 a : Type} -> {0 r1, r2, r3 : a -> a -> Type} -> {0 xs, ys, zs : List a} ->
              ({0 x, y, z : a} -> r1 x y -> r2 y z -> r3 x z) ->
              All2 r1 xs ys -> All2 r2 ys zs -> All2 r3 xs zs
all2Trans _ Nil2 Nil2 = Nil2
all2Trans f (Cons2 p ps) (Cons2 q qs) = Cons2 (f p q) (all2Trans f ps qs)

0 all2SplitAppend : {0 a : Type} -> {0 r : a -> a -> Type} -> {0 xs, ys, zs : List a} ->
                    All2 r (xs ++ ys) zs ->
                    (p : List a ** q : List a ** (All2 r xs p, All2 r ys q, p ++ q = zs))
all2SplitAppend {xs = []} al = ([] ** zs ** (Nil2, al, Refl))
all2SplitAppend {xs = (_ :: xs')} (Cons2 {y} h t) =
  let (p ** q ** (hp, hq, eq)) = all2SplitAppend {xs = xs'} t
  in (y :: p ** q ** (Cons2 h hp, hq, cong (y ::) eq))

public export
record AddrRel where
  constructor MkAddrRel
  0 rel : {0 k : Kind} -> Addr k -> Addr k -> Type

public export
symAddrRel : AddrRel -> AddrRel
symAddrRel r = MkAddrRel (\a, b => r.rel b a)

public export
compAddrRel : AddrRel -> AddrRel -> AddrRel
compAddrRel r1 r2 = MkAddrRel (\a, c => (b : Addr _ ** (r1.rel a b, r2.rel b c)))

public export
addrRelAt : (allowDead : Bool) -> Heap -> AddrRel
addrRelAt ad h = MkAddrRel (\a, b => (a = b, addrOk ad a h = True))

public export
presentAddrRel : Heap -> AddrRel
presentAddrRel = addrRelAt True

export
Uninhabited (the Val (TBool ** VBool True) = (TBool ** VBool False)) where
  uninhabited Refl impossible

export
Uninhabited (the Val (TBool ** VBool False) = (TBool ** VBool True)) where
  uninhabited Refl impossible

mutual
  public export
  data ObsVal : (0 bij : AddrRel) -> Val -> Val -> Type where
    ObsScalar  : (0 plain : isPlainVal v1 = True) -> (0 eq : v1 = v2) -> ObsVal bij v1 v2
    ObsPlain   : ObsVals bij xs ys -> ObsVal bij (TSum s ** VPlain s c xs) (TSum s ** VPlain s c ys)
    ObsCell    : {0 a, b : Addr Cells} -> bij.rel a b -> ObsVal bij (TSum s ** VCell a) (TSum s ** VCell b)
    ObsArray   : {0 t, e : Ty} -> {0 r : Row t e} -> {0 a, b : Addr (Arrays e)} -> bij.rel a b -> ObsVal bij (t ** VArray {e} r a) (t ** VArray {e} r b)
    ObsView    : {0 e : Ty} -> {0 a, b : Addr (Arrays e)} -> bij.rel a b -> ObsVal bij (TArray n e ** VView a off axes) (TArray n e ** VView b off axes)
    ObsHole    : {0 a, b : Addr Holes} -> bij.rel a b -> ObsVal bij (THolePtr t ** VHole a) (THolePtr t ** VHole b)
    ObsMemo    : {0 t : Ty} -> {0 a, b : Addr (Memos t)} -> bij.rel a b -> ObsVal bij (TMemo t ** VMemo a) (TMemo t ** VMemo b)
    ObsClos    : ObsVals bij xs ys -> ObsVal bij (TClosure c ** VClosure fg r xs) (TClosure c ** VClosure fg r ys)
    ObsTokNull : ObsVal bij (TReuseTok ** VToken Nothing) (TReuseTok ** VToken Nothing)
    ObsTok     : {0 a, b : Addr Cells} -> bij.rel a b -> ObsVal bij (TReuseTok ** VToken (Just a)) (TReuseTok ** VToken (Just b))

  public export
  data ObsVals : (0 bij : AddrRel) -> List Val -> List Val -> Type where
    OVNil  : ObsVals bij [] []
    OVCons : ObsVal bij x y -> ObsVals bij xs ys -> ObsVals bij (x :: xs) (y :: ys)

public export
data ObsField : (0 bij : AddrRel) -> Field -> Field -> Type where
  OFWhole : ObsVal bij v1 v2 -> ObsField bij (Whole v1) (Whole v2)
  OFOpen  : {0 a, b : Addr Holes} -> bij.rel a b -> ObsField bij (Open a) (Open b)

public export
data ObsSlot : (0 bij : AddrRel) -> ArraySlot e -> ArraySlot e -> Type where
  OSVal : ObsVal bij (e ** v1) (e ** v2) -> ObsSlot bij (SlotVal v1) (SlotVal v2)
  OSVac : ObsSlot bij SlotVacated SlotVacated

public export
data ObsContents : (0 bij : AddrRel) -> Contents k -> Contents k -> Type where
  OCCell    : All2 (ObsField bij) fs1 fs2 -> ObsContents bij (Cell tag fs1) (Cell tag fs2)
  OCSlots   : All2 (ObsSlot bij) s1 s2 -> ObsContents bij (Slots s1) (Slots s2)
  OCDelayed : ObsVals bij c1 c2 -> ObsContents bij (Delayed fg r c1) (Delayed fg r c2)
  OCForcing : ObsContents bij Forcing Forcing
  OCForced  : ObsVal bij (t ** v1) (t ** v2) -> ObsContents bij (Forced {t} v1) (Forced {t} v2)
  OCHoleN   : ObsContents bij (Hole Nothing) (Hole Nothing)
  OCHoleJ   : ObsVal bij v1 v2 -> ObsContents bij (Hole (Just v1)) (Hole (Just v2))

public export
data ObsState : (0 bij : AddrRel) -> State k -> State k -> Type where
  OStLive   : ObsContents bij c1 c2 -> ObsState bij (Live extra c1) (Live extra c2)
  OStStatic : ObsContents bij c1 c2 -> ObsState bij (Static c1) (Static c2)
  OStToken  : All2 (ObsField bij) fs1 fs2 -> ObsState bij (Token tag fs1) (Token tag fs2)
  OStDead   : ObsState bij Dead Dead

public export
data ObsEvent : (0 bij : AddrRel) -> Event -> Event -> Type where
  OEvStdout    : (s : String) -> ObsEvent bij (EvStdout s) (EvStdout s)
  OEvExit      : (c : Int) -> ObsEvent bij (EvExit c) (EvExit c)
  OEvCrash     : (c : CrashCause) -> (l : Loc) -> ObsEvent bij (EvCrash c l) (EvCrash c l)
  OEvCrashMsg  : (l : Loc) -> (m : String) -> ObsEvent bij (EvCrashMsg l m) (EvCrashMsg l m)
  OEvCrashExit : (l : Loc) -> (n : Integer) -> ObsEvent bij (EvCrashExit l n) (EvCrashExit l n)
  OEvOpaque    : ObsVals bij a1 a2 -> ObsEvent bij (EvOpaque op a1 ty) (EvOpaque op a2 ty)

public export
record StateBij (0 bij : AddrRel) (0 h1, h2 : Heap) where
  constructor MkStateBij
  0 func   : {0 k : Kind} -> {0 a, b, c : Addr k} -> bij.rel a b -> bij.rel a c -> b = c
  0 inj    : {0 k : Kind} -> {0 a, b, c : Addr k} -> bij.rel a c -> bij.rel b c -> a = b
  0 objsOk : {0 k : Kind} -> {0 a, b : Addr k} -> bij.rel a b ->
             (s1 : State k ** s2 : State k ** (stateAt a h1 = Right s1, stateAt b h2 = Right s2, ObsState bij s1 s2))

public export
record HeapEquiv (0 bij : AddrRel) (0 h1, h2 : Heap) where
  constructor MkHeapEquiv
  0 func     : {0 k : Kind} -> {0 a, b, c : Addr k} -> bij.rel a b -> bij.rel a c -> b = c
  0 inj      : {0 k : Kind} -> {0 a, b, c : Addr k} -> bij.rel a c -> bij.rel b c -> a = b
  0 traceEq  : All2 (ObsEvent bij) (heapTrace h1) (heapTrace h2)
  0 liveEq   : h1.liveAllocCount = h2.liveAllocCount
  0 framesEq : length h1.frames = length h2.frames
  0 objsOk   : {0 k : Kind} -> {0 a, b : Addr k} -> bij.rel a b ->
               (s1 : State k ** s2 : State k ** (stateAt a h1 = Right s1, stateAt b h2 = Right s2, ObsState bij s1 s2))
  0 leftCov  : {0 k : Kind} -> {0 a : Addr k} -> {0 s : State k} -> stateAt a h1 = Right s -> held s = True -> (b : Addr k ** bij.rel a b)
  0 rightCov : {0 k : Kind} -> {0 b : Addr k} -> {0 s : State k} -> stateAt b h2 = Right s -> held s = True -> (a : Addr k ** bij.rel a b)

public export
0 heapEquivToStateBij : {0 bij : AddrRel} -> {0 h1, h2 : Heap} -> HeapEquiv bij h1 h2 -> StateBij bij h1 h2
heapEquivToStateBij he = MkStateBij he.func he.inj he.objsOk

0 statePresentWitness : {0 k : Kind} -> {0 e : Either MachineFault (State k)} ->
                        statePresent e = True -> (s : State k ** e = Right s)
statePresentWitness {e = Right s} _ = (s ** Refl)
statePresentWitness {e = Left _} ok = absurd ok

mutual
  0 allLiveImpliesPresent : {0 h : Heap} -> (v : Val) -> allAddrsAt False h v = True -> allAddrsAt True h v = True
  allLiveImpliesPresent (_ ** VUnit) _            = Refl
  allLiveImpliesPresent (_ ** VBool _) _          = Refl
  allLiveImpliesPresent (_ ** VBits _ _ _) _      = Refl
  allLiveImpliesPresent (_ ** VF64 _) _           = Refl
  allLiveImpliesPresent (_ ** VF32 _) _           = Refl
  allLiveImpliesPresent (_ ** VF16 _) _           = Refl
  allLiveImpliesPresent (_ ** VBF16 _) _          = Refl
  allLiveImpliesPresent (_ ** VChar _) _          = Refl
  allLiveImpliesPresent (_ ** VFin _ _) _         = Refl
  allLiveImpliesPresent (_ ** VBig _) _           = Refl
  allLiveImpliesPresent (_ ** VStr _) _           = Refl
  allLiveImpliesPresent (_ ** VBuilder _) _       = Refl
  allLiveImpliesPresent (_ ** VPlain _ _ vs) ok   = allLiveListImpliesPresent vs ok
  allLiveImpliesPresent (_ ** VCell _) ok         = aliveImpliesPresent ok
  allLiveImpliesPresent (_ ** VArray OfArray _) ok  = aliveImpliesPresent ok
  allLiveImpliesPresent (_ ** VArray OfShared _) ok = aliveImpliesPresent ok
  allLiveImpliesPresent (_ ** VArray OfRef _) ok    = aliveImpliesPresent ok
  allLiveImpliesPresent (_ ** VArray OfBuffer _) ok = aliveImpliesPresent ok
  allLiveImpliesPresent (_ ** VView _ _ _) ok     = aliveImpliesPresent ok
  allLiveImpliesPresent (_ ** VHole _) ok         = aliveImpliesPresent ok
  allLiveImpliesPresent (_ ** VMemo _) ok         = aliveImpliesPresent ok
  allLiveImpliesPresent (_ ** VClosure _ _ cs) ok = allLiveListImpliesPresent cs ok
  allLiveImpliesPresent (_ ** VToken Nothing) _   = Refl
  allLiveImpliesPresent (_ ** VToken (Just _)) ok = aliveImpliesPresent ok

  0 allLiveListImpliesPresent : {0 h : Heap} -> (vs : List Val) -> allAddrsAtList False h vs = True -> allAddrsAtList True h vs = True
  allLiveListImpliesPresent [] _ = Refl
  allLiveListImpliesPresent (v :: vs) ok =
    let (hOk, tOk) = splitAnd ok in mkAnd (allLiveImpliesPresent v hOk) (allLiveListImpliesPresent vs tOk)

0 stateAliveWitness : {0 k : Kind} -> {0 e : Either MachineFault (State k)} ->
                      stateAlive e = True -> (s : State k ** e = Right s)
stateAliveWitness {e = Right (Live e c)} _   = (Live e c ** Refl)
stateAliveWitness {e = Right (Static c)} _   = (Static c ** Refl)
stateAliveWitness {e = Right (Token t fs)} _ = (Token t fs ** Refl)
stateAliveWitness {e = Right Dead} ok        = absurd ok
stateAliveWitness {e = Left _} ok            = absurd ok

0 addrOkWitness : (ad : Bool) -> {0 k : Kind} -> {0 a : Addr k} -> {0 h : Heap} ->
                  addrOk ad a h = True -> (s : State k ** stateAt a h = Right s)
addrOkWitness False ok = stateAliveWitness ok
addrOkWitness True  ok = statePresentWitness ok

0 heldImpliesAlive : {0 k : Kind} -> {0 a : Addr k} -> {0 s : State k} -> {0 h : Heap} ->
                     stateAt a h = Right s -> held s = True -> addrAlive a h = True
heldImpliesAlive {s = Live _ _} eq _   = rewrite eq in Refl
heldImpliesAlive {s = Static _} _ hd   = absurd hd
heldImpliesAlive {s = Token _ _} eq _  = rewrite eq in Refl
heldImpliesAlive {s = Dead} _ hd       = absurd hd

0 obsStateHeld : {0 bij : AddrRel} -> {0 k : Kind} -> {0 s1, s2 : State k} ->
                 ObsState bij s1 s2 -> held s1 = held s2
obsStateHeld (OStLive _)   = Refl
obsStateHeld (OStStatic _) = Refl
obsStateHeld (OStToken _)  = Refl
obsStateHeld OStDead       = Refl

0 notPlainArr : {0 t, e : Ty} -> {0 r : Row t e} -> {0 a : Addr (Arrays e)} ->
                isPlainVal (t ** VArray {e} r a) = True -> Void
notPlainArr {r = OfArray} eq  = absurd eq
notPlainArr {r = OfShared} eq = absurd eq
notPlainArr {r = OfRef} eq    = absurd eq
notPlainArr {r = OfBuffer} eq = absurd eq

0 notPlainView : {0 n : Nat} -> {0 e : Ty} -> {0 a : Addr (Arrays e)} ->
                 {0 off : Integer} -> {0 axes : Vect n (Integer, Integer)} ->
                 isPlainVal (TArray n e ** VView a off axes) = True -> Void
notPlainView eq = absurd eq

mutual
  export
  0 obsValReflAt : (ad : Bool) -> {0 h : Heap} -> (v : Val) -> allAddrsAt ad h v = True -> ObsVal (addrRelAt ad h) v v
  obsValReflAt _ (_ ** VUnit) _            = ObsScalar Refl Refl
  obsValReflAt _ (_ ** VBool _) _          = ObsScalar Refl Refl
  obsValReflAt _ (_ ** VBits _ _ _) _      = ObsScalar Refl Refl
  obsValReflAt _ (_ ** VF64 _) _           = ObsScalar Refl Refl
  obsValReflAt _ (_ ** VF32 _) _           = ObsScalar Refl Refl
  obsValReflAt _ (_ ** VF16 _) _           = ObsScalar Refl Refl
  obsValReflAt _ (_ ** VBF16 _) _          = ObsScalar Refl Refl
  obsValReflAt _ (_ ** VChar _) _          = ObsScalar Refl Refl
  obsValReflAt _ (_ ** VFin _ _) _         = ObsScalar Refl Refl
  obsValReflAt _ (_ ** VBig _) _           = ObsScalar Refl Refl
  obsValReflAt _ (_ ** VStr _) _           = ObsScalar Refl Refl
  obsValReflAt _ (_ ** VBuilder _) _       = ObsScalar Refl Refl
  obsValReflAt ad (_ ** VPlain _ _ vs) ok   = ObsPlain (obsValsReflAt ad vs ok)
  obsValReflAt _ (_ ** VCell _) ok         = ObsCell (Refl, ok)
  obsValReflAt _ (_ ** VArray OfArray _) ok  = ObsArray (Refl, ok)
  obsValReflAt _ (_ ** VArray OfShared _) ok = ObsArray (Refl, ok)
  obsValReflAt _ (_ ** VArray OfRef _) ok    = ObsArray (Refl, ok)
  obsValReflAt _ (_ ** VArray OfBuffer _) ok = ObsArray (Refl, ok)
  obsValReflAt _ (_ ** VView _ _ _) ok     = ObsView (Refl, ok)
  obsValReflAt _ (_ ** VHole _) ok         = ObsHole (Refl, ok)
  obsValReflAt _ (_ ** VMemo _) ok         = ObsMemo (Refl, ok)
  obsValReflAt ad (_ ** VClosure _ _ cs) ok = ObsClos (obsValsReflAt ad cs ok)
  obsValReflAt _ (_ ** VToken Nothing) _   = ObsTokNull
  obsValReflAt _ (_ ** VToken (Just _)) ok = ObsTok (Refl, ok)

  export
  0 obsValsReflAt : (ad : Bool) -> {0 h : Heap} -> (vs : List Val) -> allAddrsAtList ad h vs = True -> ObsVals (addrRelAt ad h) vs vs
  obsValsReflAt _ [] _ = OVNil
  obsValsReflAt ad (v :: vs) ok = let (hOk, tOk) = splitAnd ok in OVCons (obsValReflAt ad v hOk) (obsValsReflAt ad vs tOk)

0 obsEventReflPresent : {0 h : Heap} -> (e : Event) -> eventAddrsPresent h e = True -> ObsEvent (presentAddrRel h) e e
obsEventReflPresent (EvStdout s) _       = OEvStdout s
obsEventReflPresent (EvExit c) _         = OEvExit c
obsEventReflPresent (EvCrash c l) _      = OEvCrash c l
obsEventReflPresent (EvCrashMsg l m) _   = OEvCrashMsg l m
obsEventReflPresent (EvCrashExit l n) _  = OEvCrashExit l n
obsEventReflPresent (EvOpaque _ vs _) ok = OEvOpaque (obsValsReflAt True vs ok)

0 obsEventsReflPresent : {0 h : Heap} -> (es : List Event) -> eventsAddrsPresent h es = True -> All2 (ObsEvent (presentAddrRel h)) es es
obsEventsReflPresent [] _ = Nil2
obsEventsReflPresent (e :: es) ok =
  let (hOk, tOk) = splitAnd ok in Cons2 (obsEventReflPresent e hOk) (obsEventsReflPresent es tOk)

0 eventsPresentRev : {0 h : Heap} -> (xs, acc : List Event) ->
                     eventsAddrsPresent h xs = True -> eventsAddrsPresent h acc = True ->
                     eventsAddrsPresent h (reverseOnto acc xs) = True
eventsPresentRev [] _ _ accOk = accOk
eventsPresentRev (x :: xs) acc xsOk accOk =
  let (hOk, tOk) = splitAnd xsOk
  in eventsPresentRev xs (x :: acc) tOk (mkAnd hOk accOk)

0 obsTraceReflPresent : (h : Heap) -> (0 clT : heapTraceClosed h = True) ->
                        All2 (ObsEvent (presentAddrRel h)) (heapTrace h) (heapTrace h)
obsTraceReflPresent h clT = obsEventsReflPresent (reverse h.traceRev) (eventsPresentRev h.traceRev [] clT Refl)

0 obsFieldReflPresent : {0 h : Heap} -> (f : Field) ->
                        allAddrsAt False h (fieldToVal f) = True -> ObsField (presentAddrRel h) f f
obsFieldReflPresent (Whole v) ok = OFWhole (obsValReflAt True v (allLiveImpliesPresent v ok))
obsFieldReflPresent (Open _) ok  = OFOpen (Refl, aliveImpliesPresent ok)

0 obsFieldsReflPresent : {0 h : Heap} -> (fs : List Field) ->
                         allAddrsLiveList h (map Eval.fieldToVal fs) = True ->
                         All2 (ObsField (presentAddrRel h)) fs fs
obsFieldsReflPresent [] _ = Nil2
obsFieldsReflPresent (Whole v :: fs) ok =
  let (hOk, tOk) = splitAnd ok in Cons2 (OFWhole (obsValReflAt True v (allLiveImpliesPresent v hOk))) (obsFieldsReflPresent fs tOk)
obsFieldsReflPresent (Open _ :: fs) ok =
  let (hOk, tOk) = splitAnd ok in Cons2 (OFOpen (Refl, aliveImpliesPresent hOk)) (obsFieldsReflPresent fs tOk)

0 obsSlotsReflPresent : {0 h : Heap} -> {0 e : Ty} -> (ss : List (ArraySlot e)) ->
                        allAddrsLiveList h (mapMaybe (Eval.slotToVal {e}) ss) = True ->
                        All2 (ObsSlot (presentAddrRel h)) ss ss
obsSlotsReflPresent [] _ = Nil2
obsSlotsReflPresent (SlotVacated :: ss) ok = Cons2 OSVac (obsSlotsReflPresent ss ok)
obsSlotsReflPresent (SlotVal v :: ss) ok =
  let (hOk, tOk) = splitAnd ok in Cons2 (OSVal (obsValReflAt True (e ** v) (allLiveImpliesPresent (e ** v) hOk))) (obsSlotsReflPresent ss tOk)

0 obsContentsReflPresent : {0 h : Heap} -> {0 k : Kind} -> (c : Contents k) ->
                           allAddrsLiveList h (children c) = True -> ObsContents (presentAddrRel h) c c
obsContentsReflPresent (Cell _ fs) ok               = OCCell (obsFieldsReflPresent fs ok)
obsContentsReflPresent {k = Arrays e} (Slots ss) ok = OCSlots (obsSlotsReflPresent {e} ss ok)
obsContentsReflPresent (Delayed _ _ cs) ok          = OCDelayed (obsValsReflAt True cs (allLiveListImpliesPresent cs ok))
obsContentsReflPresent Forcing _                    = OCForcing
obsContentsReflPresent {k = Memos t} (Forced v) ok  = OCForced (obsValReflAt True (t ** v) (allLiveImpliesPresent (t ** v) (fst (splitAnd ok))))
obsContentsReflPresent (Hole Nothing) _             = OCHoleN
obsContentsReflPresent (Hole (Just v)) ok           = OCHoleJ (obsValReflAt True v (allLiveImpliesPresent v (fst (splitAnd ok))))

0 obsStateReflPresent : {0 h : Heap} -> {0 k : Kind} -> (s : State k) ->
                        allAddrsLiveList h (stateVals s) = True -> ObsState (presentAddrRel h) s s
obsStateReflPresent (Live _ c) ok   = OStLive (obsContentsReflPresent c ok)
obsStateReflPresent (Static c) ok   = OStStatic (obsContentsReflPresent c ok)
obsStateReflPresent (Token _ fs) ok = OStToken (obsFieldsReflPresent fs ok)
obsStateReflPresent Dead _          = OStDead

export
0 stateBijRefl : (h : Heap) -> (0 cl : heapAddrsClosed h = True) -> StateBij (presentAddrRel h) h h
stateBijRefl h cl =
  MkStateBij
    (\(p, _), (q, _) => trans (sym p) q)
    (\(p, _), (q, _) => trans p (sym q))
    (\(eq, pres) =>
      case eq of
        Refl => let (s ** eA) = addrOkWitness True pres
                in (s ** s ** (eA, eA, obsStateReflPresent s (stateAtLiveClosed cl eA))))

export
0 heapEquivRefl : (h : Heap) -> (0 cl : heapAddrsClosed h = True) -> (0 clT : heapTraceClosed h = True) ->
                  HeapEquiv (presentAddrRel h) h h
heapEquivRefl h cl clT =
  let sb = stateBijRefl h cl
  in MkHeapEquiv sb.func sb.inj (obsTraceReflPresent h clT) Refl Refl sb.objsOk
       (\eq, hd => (_ ** (Refl, aliveImpliesPresent (heldImpliesAlive eq hd))))
       (\eq, hd => (_ ** (Refl, aliveImpliesPresent (heldImpliesAlive eq hd))))

0 rowAtFreshNeq : {0 k, k0 : Kind} -> (a : Addr k) -> (n : Nat) -> (st : State k0) ->
                  (rows : List (Nat, (j : Kind ** State j))) ->
                  (0 neq : (a.number == n) = False) ->
                  rowAt a ((n, (k0 ** st)) :: rows) = rowAt a rows
rowAtFreshNeq a n st rows neq =
  cong (lookupToRow a) (the (lookup a.number ((n, (k0 ** st)) :: rows) = lookup a.number rows) (rewrite neq in Refl))

0 rowAtFreshEq : {0 k, k0 : Kind} -> (a : Addr k) -> (n : Nat) -> (st : State k0) ->
                 (rows : List (Nat, (j : Kind ** State j))) ->
                 (0 eq : (a.number == n) = True) ->
                 rowAt a ((n, (k0 ** st)) :: rows) = headRowTy (sameKind k0 k) a st
rowAtFreshEq a n st rows eq =
  cong (lookupToRow a) (the (lookup a.number ((n, (k0 ** st)) :: rows) = Just (k0 ** st)) (rewrite eq in Refl))

0 deadNotHeld : {0 k : Kind} -> {0 s : State k} -> Dead = s -> held s = True -> Void
deadNotHeld Refl hd = absurd hd

0 eqNatReflLocal : (n : Nat) -> (n == n) = True
eqNatReflLocal Z = Refl
eqNatReflLocal (S n) = eqNatReflLocal n

0 neqNatFalse : (a, b : Nat) -> Not (a = b) -> (a == b) = False
neqNatFalse Z Z neq = void (neq Refl)
neqNatFalse Z (S _) _ = Refl
neqNatFalse (S _) Z _ = Refl
neqNatFalse (S a) (S b) neq = neqNatFalse a b (\p => neq (cong S p))

||| Reusable equivalence across allocating & immediately freeing a fresh `Dead` slot.
export
0 heapEquivFreshDead : (h : Heap) -> (0 cl : heapAddrsClosed h = True) ->
                       (0 clT : heapTraceClosed h = True) ->
                       (0 keys : distinctKeysBelow h.next h.objects = True) ->
                       {0 k0 : Kind} ->
                       HeapEquiv (presentAddrRel h) h ({ next $= S, objects $= ((h.next, (k0 ** Dead)) ::) } h)
heapEquivFreshDead (MkHeap next objs cafs frames tr al rc unc) cl clT keys {k0} =
  let 0 below = fst (splitAnd keys)
      0 checkRight : {0 k : Kind} -> (b : Addr k) -> (s : State k) ->
                     stateAt b (MkHeap (S next) ((next, (k0 ** Dead)) :: objs) cafs frames tr al rc unc) = Right s ->
                     held s = True ->
                     (a : Addr k ** (a = b, addrPresent a (MkHeap next objs cafs frames tr al rc unc) = True))
      checkRight {k} b s eB hd = case decEq b.number next of
        Yes eq =>
          let 0 eHead = trans (sym (rowAtFreshEq b next Dead objs (rewrite eq in eqNatReflLocal next))) eB
              0 (Refl ** sEq) = headRowEq (sameKind k0 k) eHead
          in void (deadNotHeld sEq hd)
        No neq =>
          let 0 eOld = trans (sym (rowAtFreshNeq b next Dead objs (neqNatFalse b.number next neq))) eB
          in (b ** (Refl, aliveImpliesPresent {h = MkHeap next objs cafs frames tr al rc unc} (heldImpliesAlive {h = MkHeap next objs cafs frames tr al rc unc} eOld hd)))
  in MkHeapEquiv
       (\(p, _), (q, _) => trans (sym p) q)
       (\(p, _), (q, _) => trans p (sym q))
       (obsTraceReflPresent (MkHeap next objs cafs frames tr al rc unc) clT) Refl Refl
       (\(eq, pres) =>
         case eq of
           Refl => let (s ** eA) = addrOkWitness True {h = MkHeap next objs cafs frames tr al rc unc} pres
                       0 neq = ltNotEq _ next (elemKeyLt below (rowAtToElem objs eA))
                   in (s ** s ** (eA, trans (rowAtFreshNeq _ next Dead objs neq) eA, obsStateReflPresent s (stateAtLiveClosed cl eA))))
       (\eq, hd => (_ ** (Refl, aliveImpliesPresent {h = MkHeap next objs cafs frames tr al rc unc} (heldImpliesAlive {h = MkHeap next objs cafs frames tr al rc unc} eq hd))))
       (\eB, hd => checkRight _ _ eB hd)

mutual
  export
  0 obsValSym : {0 bij : AddrRel} -> {0 v1, v2 : Val} -> ObsVal bij v1 v2 -> ObsVal (symAddrRel bij) v2 v1
  obsValSym (ObsScalar p eq) = rewrite sym eq in ObsScalar p Refl
  obsValSym (ObsPlain xs)    = ObsPlain (obsValsSym xs)
  obsValSym (ObsCell r)      = ObsCell r
  obsValSym (ObsArray r)     = ObsArray r
  obsValSym (ObsView r)      = ObsView r
  obsValSym (ObsHole r)      = ObsHole r
  obsValSym (ObsMemo r)      = ObsMemo r
  obsValSym (ObsClos xs)     = ObsClos (obsValsSym xs)
  obsValSym ObsTokNull       = ObsTokNull
  obsValSym (ObsTok r)       = ObsTok r

  export
  0 obsValsSym : {0 bij : AddrRel} -> {0 xs, ys : List Val} -> ObsVals bij xs ys -> ObsVals (symAddrRel bij) ys xs
  obsValsSym OVNil          = OVNil
  obsValsSym (OVCons x xs)  = OVCons (obsValSym x) (obsValsSym xs)

0 obsFieldSym : {0 bij : AddrRel} -> {0 f1, f2 : Field} -> ObsField bij f1 f2 -> ObsField (symAddrRel bij) f2 f1
obsFieldSym (OFWhole v) = OFWhole (obsValSym v)
obsFieldSym (OFOpen r)  = OFOpen r

0 obsSlotSym : {0 bij : AddrRel} -> {0 e : Ty} -> {0 s1, s2 : ArraySlot e} -> ObsSlot bij s1 s2 -> ObsSlot (symAddrRel bij) s2 s1
obsSlotSym (OSVal v) = OSVal (obsValSym v)
obsSlotSym OSVac     = OSVac

0 obsContentsSym : {0 bij : AddrRel} -> {0 k : Kind} -> {0 c1, c2 : Contents k} -> ObsContents bij c1 c2 -> ObsContents (symAddrRel bij) c2 c1
obsContentsSym (OCCell fs)    = OCCell (all2Sym obsFieldSym fs)
obsContentsSym (OCSlots ss)   = OCSlots (all2Sym obsSlotSym ss)
obsContentsSym (OCDelayed cs) = OCDelayed (obsValsSym cs)
obsContentsSym OCForcing      = OCForcing
obsContentsSym (OCForced v)   = OCForced (obsValSym v)
obsContentsSym OCHoleN        = OCHoleN
obsContentsSym (OCHoleJ v)    = OCHoleJ (obsValSym v)

0 obsStateSym : {0 bij : AddrRel} -> {0 k : Kind} -> {0 s1, s2 : State k} -> ObsState bij s1 s2 -> ObsState (symAddrRel bij) s2 s1
obsStateSym (OStLive c)   = OStLive (obsContentsSym c)
obsStateSym (OStStatic c) = OStStatic (obsContentsSym c)
obsStateSym (OStToken fs) = OStToken (all2Sym obsFieldSym fs)
obsStateSym OStDead       = OStDead

0 obsEventSym : {0 bij : AddrRel} -> {0 e1, e2 : Event} -> ObsEvent bij e1 e2 -> ObsEvent (symAddrRel bij) e2 e1
obsEventSym (OEvStdout s)      = OEvStdout s
obsEventSym (OEvExit c)        = OEvExit c
obsEventSym (OEvCrash c l)     = OEvCrash c l
obsEventSym (OEvCrashMsg l m)  = OEvCrashMsg l m
obsEventSym (OEvCrashExit l n) = OEvCrashExit l n
obsEventSym (OEvOpaque as)     = OEvOpaque (obsValsSym as)

export
0 stateBijSym : {0 bij : AddrRel} -> {0 h1, h2 : Heap} -> StateBij bij h1 h2 -> StateBij (symAddrRel bij) h2 h1
stateBijSym sb =
  MkStateBij sb.inj sb.func
    (\r => let (s1 ** s2 ** (e1, e2, st)) = sb.objsOk r in (s2 ** s1 ** (e2, e1, obsStateSym st)))

export
0 heapEquivSym : {0 bij : AddrRel} -> {0 h1, h2 : Heap} -> HeapEquiv bij h1 h2 -> HeapEquiv (symAddrRel bij) h2 h1
heapEquivSym he =
  let sb = stateBijSym (heapEquivToStateBij he)
  in MkHeapEquiv sb.func sb.inj (all2Sym obsEventSym he.traceEq) (sym he.liveEq) (sym he.framesEq)
       sb.objsOk he.rightCov he.leftCov

export
0 obsValNotPlain : {0 bij : AddrRel} -> {0 v1, v2 : Val} ->
                   ObsVal bij v1 v2 -> isPlainVal v1 = True -> v1 = v2
obsValNotPlain (ObsScalar _ eq) _                     = eq
obsValNotPlain (ObsPlain _) p                         = absurd p
obsValNotPlain (ObsCell _) p                          = absurd p
obsValNotPlain (ObsArray _) p                         = void (notPlainArr p)
obsValNotPlain (ObsView {n} {e} {a} {off} {axes} _) p = void (notPlainView {n} {e} {a} {off} {axes} p)
obsValNotPlain (ObsHole _) p                          = absurd p
obsValNotPlain (ObsMemo _) p                          = absurd p
obsValNotPlain (ObsClos _) p                          = absurd p
obsValNotPlain ObsTokNull p                           = absurd p
obsValNotPlain (ObsTok _) p                           = absurd p

mutual
  export
  0 obsValTrans : {0 r1, r2 : AddrRel} -> {0 v1, v2, v3 : Val} ->
                  ObsVal r1 v1 v2 -> ObsVal r2 v2 v3 -> ObsVal (compAddrRel r1 r2) v1 v3
  obsValTrans (ObsScalar p e1) q =
    ObsScalar p (trans e1 (obsValNotPlain q (rewrite sym e1 in p)))
  obsValTrans p (ObsScalar q e2) =
    let 0 eq12 = sym (obsValNotPlain (obsValSym p) q)
    in ObsScalar (rewrite eq12 in q) (trans eq12 e2)
  obsValTrans (ObsPlain xs) (ObsPlain ys)       = ObsPlain (obsValsTrans xs ys)
  obsValTrans (ObsCell p) (ObsCell q)           = ObsCell (_ ** (p, q))
  obsValTrans (ObsArray p) (ObsArray q)         = ObsArray (_ ** (p, q))
  obsValTrans (ObsView p) (ObsView q)           = ObsView (_ ** (p, q))
  obsValTrans (ObsHole p) (ObsHole q)           = ObsHole (_ ** (p, q))
  obsValTrans (ObsMemo p) (ObsMemo q)           = ObsMemo (_ ** (p, q))
  obsValTrans (ObsClos xs) (ObsClos ys)         = ObsClos (obsValsTrans xs ys)
  obsValTrans ObsTokNull ObsTokNull             = ObsTokNull
  obsValTrans (ObsTok p) (ObsTok q)             = ObsTok (_ ** (p, q))

  export
  0 obsValsTrans : {0 r1, r2 : AddrRel} -> {0 xs, ys, zs : List Val} ->
                   ObsVals r1 xs ys -> ObsVals r2 ys zs -> ObsVals (compAddrRel r1 r2) xs zs
  obsValsTrans OVNil OVNil = OVNil
  obsValsTrans (OVCons x xs) (OVCons y ys) = OVCons (obsValTrans x y) (obsValsTrans xs ys)

0 obsFieldTrans : {0 r1, r2 : AddrRel} -> {0 f1, f2, f3 : Field} ->
                  ObsField r1 f1 f2 -> ObsField r2 f2 f3 -> ObsField (compAddrRel r1 r2) f1 f3
obsFieldTrans (OFWhole p) (OFWhole q) = OFWhole (obsValTrans p q)
obsFieldTrans (OFOpen p) (OFOpen q)   = OFOpen (_ ** (p, q))

0 obsSlotTrans : {0 r1, r2 : AddrRel} -> {0 e : Ty} -> {0 s1, s2, s3 : ArraySlot e} ->
                 ObsSlot r1 s1 s2 -> ObsSlot r2 s2 s3 -> ObsSlot (compAddrRel r1 r2) s1 s3
obsSlotTrans (OSVal p) (OSVal q) = OSVal (obsValTrans p q)
obsSlotTrans OSVac OSVac         = OSVac

0 obsContentsTrans : {0 r1, r2 : AddrRel} -> {0 k : Kind} -> {0 c1, c2, c3 : Contents k} ->
                     ObsContents r1 c1 c2 -> ObsContents r2 c2 c3 -> ObsContents (compAddrRel r1 r2) c1 c3
obsContentsTrans (OCCell xs) (OCCell ys)       = OCCell (all2Trans obsFieldTrans xs ys)
obsContentsTrans (OCSlots xs) (OCSlots ys)     = OCSlots (all2Trans obsSlotTrans xs ys)
obsContentsTrans (OCDelayed xs) (OCDelayed ys) = OCDelayed (obsValsTrans xs ys)
obsContentsTrans OCForcing OCForcing           = OCForcing
obsContentsTrans (OCForced p) (OCForced q)     = OCForced (obsValTrans p q)
obsContentsTrans OCHoleN OCHoleN               = OCHoleN
obsContentsTrans (OCHoleJ p) (OCHoleJ q)       = OCHoleJ (obsValTrans p q)

0 obsStateTrans : {0 r1, r2 : AddrRel} -> {0 k : Kind} -> {0 s1, s2, s3 : State k} ->
                  ObsState r1 s1 s2 -> ObsState r2 s2 s3 -> ObsState (compAddrRel r1 r2) s1 s3
obsStateTrans (OStLive p) (OStLive q)     = OStLive (obsContentsTrans p q)
obsStateTrans (OStStatic p) (OStStatic q) = OStStatic (obsContentsTrans p q)
obsStateTrans (OStToken xs) (OStToken ys) = OStToken (all2Trans obsFieldTrans xs ys)
obsStateTrans OStDead OStDead             = OStDead

0 obsEventTrans : {0 r1, r2 : AddrRel} -> {0 e1, e2, e3 : Event} ->
                 ObsEvent r1 e1 e2 -> ObsEvent r2 e2 e3 -> ObsEvent (compAddrRel r1 r2) e1 e3
obsEventTrans (OEvStdout s) (OEvStdout _)          = OEvStdout s
obsEventTrans (OEvExit c) (OEvExit _)              = OEvExit c
obsEventTrans (OEvCrash c l) (OEvCrash _ _)        = OEvCrash c l
obsEventTrans (OEvCrashMsg l m) (OEvCrashMsg _ _)  = OEvCrashMsg l m
obsEventTrans (OEvCrashExit l n) (OEvCrashExit _ _) = OEvCrashExit l n
obsEventTrans (OEvOpaque a1) (OEvOpaque a2)        = OEvOpaque (obsValsTrans a1 a2)

export
0 stateBijTrans : {0 r1, r2 : AddrRel} -> {0 h1, h2, h3 : Heap} ->
                  StateBij r1 h1 h2 -> StateBij r2 h2 h3 -> StateBij (compAddrRel r1 r2) h1 h3
stateBijTrans sb1 sb2 =
  MkStateBij
    (\{k}, {a}, {b}, {c}, (b1 ** (p1, q1)), (b2 ** (p2, q2)) =>
      sb2.func (replace {p = \x => r2.rel x b} (sb1.func p1 p2) q1) q2)
    (\{k}, {a}, {b}, {c}, (b1 ** (p1, q1)), (b2 ** (p2, q2)) =>
      sb1.inj (replace {p = \x => r1.rel a x} (sb2.inj q1 q2) p1) p2)
    (\(b ** (p, q)) =>
      let (s1 ** s2 ** (e1, e2, st1)) = sb1.objsOk p
          (s2' ** s3 ** (e2', e3, st2)) = sb2.objsOk q
      in case trans (sym e2) e2' of
           Refl => (s1 ** s3 ** (e1, e3, obsStateTrans st1 st2)))

export
0 heapEquivTrans : {0 r1, r2 : AddrRel} -> {0 h1, h2, h3 : Heap} ->
                   HeapEquiv r1 h1 h2 -> HeapEquiv r2 h2 h3 -> HeapEquiv (compAddrRel r1 r2) h1 h3
heapEquivTrans he1 he2 =
  let sb = stateBijTrans (heapEquivToStateBij he1) (heapEquivToStateBij he2)
  in MkHeapEquiv sb.func sb.inj
       (all2Trans obsEventTrans he1.traceEq he2.traceEq)
       (trans he1.liveEq he2.liveEq)
       (trans he1.framesEq he2.framesEq)
       sb.objsOk
       (\e1, hd1 =>
         let (b ** p) = he1.leftCov e1 hd1
             (s1 ** s2 ** (e1', e2, st1)) = he1.objsOk p
             (c ** q) = he2.leftCov e2 (trans (sym (obsStateHeld st1)) (rewrite sym (rightEq (trans (sym e1) e1')) in hd1))
         in (c ** (b ** (p, q))))
       (\e3, hd3 =>
         let (b ** q) = he2.rightCov e3 hd3
             (s2 ** s3 ** (e2, e3', st2)) = he2.objsOk q
             (a ** p) = he1.rightCov e2 (trans (obsStateHeld st2) (rewrite sym (rightEq (trans (sym e3) e3')) in hd3))
         in (a ** (b ** (p, q))))

-- Unified relational trace prefix (relates `EvOpaque` managed operands under `StateBij`).
public export
0 ObsTracePrefix : Heap -> Heap -> Type
ObsTracePrefix h1 h2 =
  (bij : AddrRel ** pref : List Event ** rest : List Event **
    (StateBij bij h1 h2, All2 (ObsEvent bij) (heapTrace h1) pref, pref ++ rest = heapTrace h2))

public export
0 obsTracePrefixRefl : (h : Heap) -> (0 cl : heapAddrsClosed h = True) -> (0 clT : heapTraceClosed h = True) ->
                       ObsTracePrefix h h
obsTracePrefixRefl h cl clT =
  (presentAddrRel h ** heapTrace h ** [] ** (stateBijRefl h cl, obsTraceReflPresent h clT, appendNilRightNeutral (heapTrace h)))

public export
0 obsTracePrefixTrans : {0 h1, h2, h3 : Heap} -> ObsTracePrefix h1 h2 -> ObsTracePrefix h2 h3 -> ObsTracePrefix h1 h3
obsTracePrefixTrans (r1 ** p1 ** r1Rest ** (sb1, ev1, eq1)) (r2 ** p2 ** r2Rest ** (sb2, ev2, eq2)) =
  let (pref ** midRest ** (evA, _, splitEq)) =
        all2SplitAppend {xs = p1} {ys = r1Rest} (replace {p = \xs => All2 (ObsEvent r2) xs p2} (sym eq1) ev2)
  in (compAddrRel r1 r2 ** pref ** midRest ++ r2Rest **
       (stateBijTrans sb1 sb2, all2Trans obsEventTrans ev1 evA,
        trans (appendAssociative pref midRest r2Rest) (trans (cong (++ r2Rest) splitEq) eq2)))

-- Relational congruence law for authorized host/device oracles.
public export
0 ExtendsBij : (0 bij, bij' : AddrRel) -> (0 h1, h2 : Heap) -> Type
ExtendsBij bij bij' h1 h2 =
  {0 k : Kind} -> {0 a, b : Addr k} -> bij.rel a b ->
  addrPresent a h1 = True -> addrPresent b h2 = True -> bij'.rel a b

public export
0 OracleRel : (0 bij : AddrRel) -> (retTy : Ty) ->
              Either EvalStop (Value retTy, Heap) -> Either EvalStop (Value retTy, Heap) -> Type
OracleRel bij retTy (Right (v1, h1')) (Right (v2, h2')) =
  (bij' : AddrRel ** (ExtendsBij bij bij' h1' h2', HeapEquiv bij' h1' h2', ObsVal bij' (retTy ** v1) (retTy ** v2)))
OracleRel bij _ (Left (StopExited c1 h1')) (Left (StopExited c2 h2')) =
  (bij' : AddrRel ** (ExtendsBij bij bij' h1' h2', StateBij bij' h1' h2', All2 (ObsEvent bij') (heapTrace h1') (heapTrace h2'), c1 = c2))
OracleRel bij _ (Left (StopCrashed k1 l1 h1')) (Left (StopCrashed k2 l2 h2')) =
  (bij' : AddrRel ** (ExtendsBij bij bij' h1' h2', StateBij bij' h1' h2', All2 (ObsEvent bij') (heapTrace h1') (heapTrace h2'), k1 = k2, l1 = l2))
OracleRel _ _ _ _ = Void

public export
0 obsValTyEq : {0 bij : AddrRel} -> {0 v1, v2 : Val} -> ObsVal bij v1 v2 -> fst v1 = fst v2
obsValTyEq (ObsScalar _ eq) = cong DPair.fst eq
obsValTyEq (ObsPlain _)     = Refl
obsValTyEq (ObsCell _)      = Refl
obsValTyEq (ObsArray _)     = Refl
obsValTyEq (ObsView _)      = Refl
obsValTyEq (ObsHole _)      = Refl
obsValTyEq (ObsMemo _)      = Refl
obsValTyEq (ObsClos _)      = Refl
obsValTyEq ObsTokNull       = Refl
obsValTyEq (ObsTok _)       = Refl

public export
0 obsValsTysEq : {0 bij : AddrRel} -> {0 xs, ys : List Val} -> ObsVals bij xs ys -> map DPair.fst xs = map DPair.fst ys
obsValsTysEq OVNil         = Refl
obsValsTysEq (OVCons x xs) = cong2 (::) (obsValTyEq x) (obsValsTysEq xs)

public export
0 ValidOracle : (0 imports : RustRegistry) -> HostOracle -> Type
ValidOracle imports oracle =
  ( (op : OpaqueOp) -> (args : List Val) -> (retTy : Ty) -> (h : Heap) ->
    (0 checked : CheckedOpaque imports op (map DPair.fst args) retTy) ->
    (0 clH : heapAddrsClosed h = True) -> (0 clT : heapTraceClosed h = True) -> (0 clA : allAddrsLiveList h args = True) ->
    ValidOracleRes op retTy h (oracle op args retTy h)
  , (op : OpaqueOp) -> (retTy : Ty) -> (bij : AddrRel) -> (args1, args2 : List Val) -> (h1, h2 : Heap) ->
    (0 checked : CheckedOpaque imports op (map DPair.fst args1) retTy) ->
    (0 he : HeapEquiv bij h1 h2) -> (0 av : ObsVals bij args1 args2) ->
    (0 cl1 : (heapAddrsClosed h1 = True, heapTraceClosed h1 = True, allAddrsLiveList h1 args1 = True)) ->
    (0 cl2 : (heapAddrsClosed h2 = True, heapTraceClosed h2 = True, allAddrsLiveList h2 args2 = True)) ->
    OracleRel bij retTy (oracle op args1 retTy h1) (oracle op args2 retTy h2) )

public export
data Finished : EvalOutcome -> Type where
  FinRet   : Finished (OutReturned v h)
  FinExit  : Finished (OutExited c h)
  FinCrash : Finished (OutCrashed k l h)

public export 0 MatchObs : (o1, o2 : EvalOutcome) -> Finished o1 -> Finished o2 -> Type
MatchObs (OutReturned v1 h1) (OutReturned v2 h2) FinRet FinRet =
  (bij : AddrRel ** (HeapEquiv bij h1 h2, ObsVal bij v1 v2, allAddrsLive h1 v1 = True, allAddrsLive h2 v2 = True))
MatchObs (OutExited c1 h1) (OutExited c2 h2) FinExit FinExit =
  (bij : AddrRel ** (StateBij bij h1 h2, All2 (ObsEvent bij) (heapTrace h1) (heapTrace h2), c1 = c2))
MatchObs (OutCrashed k1 l1 h1) (OutCrashed k2 l2 h2) FinCrash FinCrash =
  (bij : AddrRel ** (StateBij bij h1 h2, All2 (ObsEvent bij) (heapTrace h1) (heapTrace h2), k1 = k2, l1 = l2))
MatchObs _ _ _ _ = Void

export
0 matchObsRefl : {0 o : EvalOutcome} -> (f : Finished o) -> (0 cl : OutcomeClosed o) -> MatchObs o o f f
matchObsRefl {o = OutReturned v h} FinRet (hcl, tcl, vcl) =
  (presentAddrRel h ** (heapEquivRefl h hcl tcl, obsValReflAt True v (allLiveImpliesPresent v vcl), vcl, vcl))
matchObsRefl {o = OutExited _ h} FinExit (hcl, tcl) =
  (presentAddrRel h ** (stateBijRefl h hcl, obsTraceReflPresent h tcl, Refl))
matchObsRefl {o = OutCrashed _ _ h} FinCrash (hcl, tcl) =
  (presentAddrRel h ** (stateBijRefl h hcl, obsTraceReflPresent h tcl, Refl, Refl))

export
0 matchObsSym : {0 o1, o2 : EvalOutcome} -> {0 f1 : Finished o1} -> {0 f2 : Finished o2} ->
                MatchObs o1 o2 f1 f2 -> MatchObs o2 o1 f2 f1
matchObsSym {f1 = FinRet} {f2 = FinRet} (bij ** (he, ov, l1, l2)) =
  (symAddrRel bij ** (heapEquivSym he, obsValSym ov, l2, l1))
matchObsSym {f1 = FinExit} {f2 = FinExit} (bij ** (sb, ev, cEq)) =
  (symAddrRel bij ** (stateBijSym sb, all2Sym obsEventSym ev, sym cEq))
matchObsSym {f1 = FinCrash} {f2 = FinCrash} (bij ** (sb, ev, kEq, lEq)) =
  (symAddrRel bij ** (stateBijSym sb, all2Sym obsEventSym ev, sym kEq, sym lEq))

export
0 matchObsTrans : {0 o1, o2, o3 : EvalOutcome} ->
                  {0 f1 : Finished o1} -> {0 f2 : Finished o2} -> {0 f3 : Finished o3} ->
                  MatchObs o1 o2 f1 f2 -> MatchObs o2 o3 f2 f3 -> MatchObs o1 o3 f1 f3
matchObsTrans {f1 = FinRet} {f2 = FinRet} {f3 = FinRet} (r1 ** (he1, ov1, l1, _)) (r2 ** (he2, ov2, _, l3)) =
  (compAddrRel r1 r2 ** (heapEquivTrans he1 he2, obsValTrans ov1 ov2, l1, l3))
matchObsTrans {f1 = FinExit} {f2 = FinExit} {f3 = FinExit} (r1 ** (sb1, ev1, c1)) (r2 ** (sb2, ev2, c2)) =
  (compAddrRel r1 r2 ** (stateBijTrans sb1 sb2, all2Trans obsEventTrans ev1 ev2, trans c1 c2))
matchObsTrans {f1 = FinCrash} {f2 = FinCrash} {f3 = FinCrash} (r1 ** (sb1, ev1, k1, l1)) (r2 ** (sb2, ev2, k2, l2)) =
  (compAddrRel r1 r2 ** (stateBijTrans sb1 sb2, all2Trans obsEventTrans ev1 ev2, trans k1 k2, trans l1 l2))
matchObsTrans {f1 = FinRet} {f2 = FinExit} x _ = absurd x
matchObsTrans {f1 = FinRet} {f2 = FinCrash} x _ = absurd x
matchObsTrans {f1 = FinExit} {f2 = FinRet} x _ = absurd x
matchObsTrans {f1 = FinExit} {f2 = FinCrash} x _ = absurd x
matchObsTrans {f1 = FinCrash} {f2 = FinRet} x _ = absurd x
matchObsTrans {f1 = FinCrash} {f2 = FinExit} x _ = absurd x
matchObsTrans {f1 = FinRet} {f2 = FinRet} {f3 = FinExit} _ y = absurd y
matchObsTrans {f1 = FinRet} {f2 = FinRet} {f3 = FinCrash} _ y = absurd y
matchObsTrans {f1 = FinExit} {f2 = FinExit} {f3 = FinRet} _ y = absurd y
matchObsTrans {f1 = FinExit} {f2 = FinExit} {f3 = FinCrash} _ y = absurd y
matchObsTrans {f1 = FinCrash} {f2 = FinCrash} {f3 = FinRet} _ y = absurd y
matchObsTrans {f1 = FinCrash} {f2 = FinCrash} {f3 = FinExit} _ y = absurd y

public export
OutcomeHeap : EvalOutcome -> Heap
OutcomeHeap (OutReturned _ h)  = h
OutcomeHeap (OutExited _ h)    = h
OutcomeHeap (OutCrashed _ _ h) = h
OutcomeHeap (OutFault _ h)     = h

public export 0 NoMachineFault : EvalOutcome -> Type
NoMachineFault (OutFault FaultOutOfFuel _) = ()
NoMachineFault (OutFault _ _)              = Void
NoMachineFault _                           = ()

public export 0 RunsEquiv : {0 fuel : Type} -> (f1, f2 : fuel -> EvalOutcome) -> Type
RunsEquiv f1 f2 =
  ( (k : fuel) -> (NoMachineFault (f1 k), NoMachineFault (f2 k))
  , (k1 : fuel) -> (fin1 : Finished (f1 k1)) -> (k2 : fuel ** fin2 : Finished (f2 k2) ** MatchObs (f1 k1) (f2 k2) fin1 fin2)
  , (k2 : fuel) -> (fin2 : Finished (f2 k2)) -> (k1 : fuel ** fin1 : Finished (f1 k1) ** MatchObs (f1 k1) (f2 k2) fin1 fin2)
  , (k1 : fuel) -> (k2 : fuel ** ObsTracePrefix (OutcomeHeap (f1 k1)) (OutcomeHeap (f2 k2)))
  , (k2 : fuel) -> (k1 : fuel ** ObsTracePrefix (OutcomeHeap (f2 k2)) (OutcomeHeap (f1 k1))) )

0 outcomeClosedHeaps : {0 o : EvalOutcome} -> OutcomeClosed o -> (heapAddrsClosed (OutcomeHeap o) = True, heapTraceClosed (OutcomeHeap o) = True)
outcomeClosedHeaps {o = OutReturned _ _} (h, t, _) = (h, t)
outcomeClosedHeaps {o = OutExited _ _}   (h, t)    = (h, t)
outcomeClosedHeaps {o = OutCrashed _ _ _} (h, t)   = (h, t)
outcomeClosedHeaps {o = OutFault _ _}    (h, t)    = (h, t)

0 matchEq : {0 a, b : EvalOutcome} -> (0 eq : a = b) -> (f : Finished a) -> (0 cl : OutcomeClosed a) ->
            (f2 : Finished b ** MatchObs a b f f2)
matchEq Refl f cl = (f ** matchObsRefl f cl)

0 matchEqRev : {0 a, b : EvalOutcome} -> (0 eq : a = b) -> (f2 : Finished b) -> (0 cl : OutcomeClosed a) ->
               (f1 : Finished a ** MatchObs a b f1 f2)
matchEqRev Refl f cl = (f ** matchObsRefl f cl)

0 noFinAtFuel : {0 o : EvalOutcome} -> {0 h : Heap} -> o = OutFault FaultOutOfFuel h -> Finished o -> Void
noFinAtFuel Refl f = case f of {}

-- Compositional combinators directly on `RunsEquiv` (zero duplicate relation).
export
0 runsRefl : {0 r : Nat -> EvalOutcome} ->
             ((k : Nat) -> (NoMachineFault (r k), OutcomeClosed (r k))) -> RunsEquiv r r
runsRefl ok =
  ( \k => (fst (ok k), fst (ok k))
  , \k, f => (k ** f ** matchObsRefl f (snd (ok k)))
  , \k, f => (k ** f ** matchObsRefl f (snd (ok k)))
  , \k => let (hc, tc) = outcomeClosedHeaps (snd (ok k)) in (k ** obsTracePrefixRefl (OutcomeHeap (r k)) hc tc)
  , \k => let (hc, tc) = outcomeClosedHeaps (snd (ok k)) in (k ** obsTracePrefixRefl (OutcomeHeap (r k)) hc tc) )

export
0 runsSym : {0 r1, r2 : Nat -> EvalOutcome} -> RunsEquiv r1 r2 -> RunsEquiv r2 r1
runsSym (nf, f, b, tf, tb) =
  ( \k => let (x, y) = nf k in (y, x)
  , \k2, f2 => let (k1 ** f1 ** m) = b k2 f2 in (k1 ** f1 ** matchObsSym m)
  , \k1, f1 => let (k2 ** f2 ** m) = f k1 f1 in (k2 ** f2 ** matchObsSym m)
  , tb, tf )

export
0 runsTrans : {0 r1, r2, r3 : Nat -> EvalOutcome} -> RunsEquiv r1 r2 -> RunsEquiv r2 r3 -> RunsEquiv r1 r3
runsTrans (nf1, f1, b1, tf1, tb1) (nf2, f2, b2, tf2, tb2) =
  ( \k => (fst (nf1 k), snd (nf2 k))
  , \k1, x1 => let (k2 ** x2 ** m1) = f1 k1 x1; (k3 ** x3 ** m2) = f2 k2 x2 in (k3 ** x3 ** matchObsTrans m1 m2)
  , \k3, x3 => let (k2 ** x2 ** m2) = b2 k3 x3; (k1 ** x1 ** m1) = b1 k2 x2 in (k1 ** x1 ** matchObsTrans m1 m2)
  , \k1 => let (k2 ** p1) = tf1 k1; (k3 ** p2) = tf2 k2 in (k3 ** obsTracePrefixTrans p1 p2)
  , \k3 => let (k2 ** p2) = tb2 k3; (k1 ** p1) = tb1 k2 in (k1 ** obsTracePrefixTrans p2 p1) )

export
0 runsSameSteps : {0 r1, r2 : Nat -> EvalOutcome} ->
                  ((k : Nat) -> (NoMachineFault (r1 k), OutcomeClosed (r1 k))) ->
                  ((k : Nat) -> r1 k = r2 k) -> RunsEquiv r1 r2
runsSameSteps ok eq =
  ( \k => (fst (ok k), rewrite sym (eq k) in fst (ok k))
  , \k, f1 => let (f2 ** m) = matchEq (eq k) f1 (snd (ok k)) in (k ** f2 ** m)
  , \k, f2 => let (f1 ** m) = matchEqRev (eq k) f2 (snd (ok k)) in (k ** f1 ** m)
  , \k => let (hc, tc) = outcomeClosedHeaps (snd (ok k))
          in (k ** rewrite sym (eq k) in obsTracePrefixRefl (OutcomeHeap (r1 k)) hc tc)
  , \k => let (hc, tc) = outcomeClosedHeaps (snd (ok k))
          in (k ** rewrite sym (eq k) in obsTracePrefixRefl (OutcomeHeap (r1 k)) hc tc) )

export
0 runsDelay : {0 r0, r1, r2 : Nat -> EvalOutcome} ->
              RunsEquiv r0 r1 ->
              (h : Heap ** (r2 Z = OutFault FaultOutOfFuel h, ObsTracePrefix h (OutcomeHeap (r1 Z)))) ->
              ((k : Nat) -> r2 (S k) = r1 k) -> RunsEquiv r0 r2
runsDelay (nf, fwd, bwd, tf, tb) (h ** (eqZ, prefZ)) shift =
  ( \k => (fst (nf k), case k of Z => rewrite eqZ in (); S j => rewrite shift j in snd (nf j))
  , \k0, f0 => let (k1 ** f1 ** m) = fwd k0 f0 in (S k1 ** rewrite shift k1 in f1 ** rewrite shift k1 in m)
  , \k2, f2 => case k2 of
      Z => absurd (noFinAtFuel eqZ f2)
      S j => let (k0 ** f0 ** m) = bwd j (rewrite sym (shift j) in f2) in (k0 ** f0 ** rewrite shift j in m)
  , \k0 => let (k1 ** p) = tf k0 in (S k1 ** rewrite shift k1 in p)
  , \k2 => case k2 of
      Z => let (k0 ** p) = tb Z in (k0 ** rewrite eqZ in obsTracePrefixTrans prefZ p)
      S j => let (k0 ** p) = tb j in (k0 ** rewrite shift j in p) )

export
0 runsDropDelay : {0 r0, r1, r2 : Nat -> EvalOutcome} ->
                  RunsEquiv r1 r2 ->
                  (h : Heap ** (r0 Z = OutFault FaultOutOfFuel h, ObsTracePrefix h (OutcomeHeap (r1 Z)))) ->
                  ((k : Nat) -> r0 (S k) = r1 k) -> RunsEquiv r0 r2
runsDropDelay s dz shift = runsSym (runsDelay (runsSym s) dz shift)

-- Function replacement in a linked module.
public export
replaceFn : FnId -> FnGraph -> List FnGraph -> List FnGraph
replaceFn _ _ [] = []
replaceFn target new (f :: fs) = (if f.fnId == target then new else f) :: replaceFn target new fs

public export
replaceInMod : FnGraph -> UIRModule -> UIRModule
replaceInMod after m = { fns := replaceFn after.fnId after m.fns } m

-- Endpoint-indexed module & function observation contracts (allows mixed opaque/Rust programs).
public export
0 ModFnPairObs : (0 imports : RustRegistry) -> (0 plain : List Nat) -> (0 m1, m2 : UIRModule) -> Maybe FnGraph -> Maybe FnGraph -> Type
ModFnPairObs imports plain m1 m2 (Just f1) (Just f2) =
  (oracle : HostOracle) -> (0 okO : ValidOracle imports oracle) ->
  (args : List Val) -> (h : Heap) -> (0 entry : RootEntryOk plain m1 f1 args h) ->
  RunsEquiv (\k => runFnWith oracle k m1.fns f1 args h) (\k => runFnWith oracle k m2.fns f2 args h)
ModFnPairObs _ _ _ _ _ _ = Void

public export
0 ModFnPairSim : (0 imports : RustRegistry) -> (0 plain : List Nat) -> (0 m1, m2 : UIRModule) -> Maybe FnGraph -> Maybe FnGraph -> Type
ModFnPairSim imports plain m1 m2 (Just f1) (Just f2) =
  (f2.rootArgs = f1.rootArgs, ModFnPairObs imports plain m1 m2 (Just f1) (Just f2))
ModFnPairSim _ _ _ _ _ _ = Void

public export
0 LinkedModuleObs : {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
                    (0 before : LinkedMod ph1 imports plain) ->
                    (0 after  : LinkedMod ph2 imports plain) -> Type
LinkedModuleObs before after =
  (rid : FnId) -> (0 isRoot : Elem rid (forget before.mod.roots)) ->
  ModFnPairObs imports plain before.mod after.mod
    (find (\f => f.fnId == rid) before.mod.fns)
    (find (\f => f.fnId == rid) after.mod.fns)

public export
record ModuleSim {0 ph1, ph2 : Phase} {0 imports : RustRegistry} {0 plain : List Nat}
                 (0 before : LinkedMod ph1 imports plain)
                 (0 after  : LinkedMod ph2 imports plain) where
  constructor MkModuleSim
  0 sameRoots : after.mod.roots = before.mod.roots
  0 sameSums  : after.mod.sums  = before.mod.sums
  0 rootsOk   : (rid : FnId) -> (0 isRoot : Elem rid (forget before.mod.roots)) ->
                ModFnPairSim imports plain before.mod after.mod
                  (find (\f => f.fnId == rid) before.mod.fns)
                  (find (\f => f.fnId == rid) after.mod.fns)

0 liftPair : {0 imports : RustRegistry} -> {0 plain : List Nat} -> {0 m1, m2 : UIRModule} -> {0 r1, r2 : Maybe FnGraph} ->
             ModFnPairSim imports plain m1 m2 r1 r2 -> ModFnPairObs imports plain m1 m2 r1 r2
liftPair {r1 = Just _} {r2 = Just _} (_, obs) = obs
liftPair {r1 = Nothing} v = v
liftPair {r1 = Just _} {r2 = Nothing} v = v

export
0 liftModuleSim : {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
                  {0 before : LinkedMod ph1 imports plain} -> {0 after : LinkedMod ph2 imports plain} ->
                  ModuleSim before after -> LinkedModuleObs before after
liftModuleSim (MkModuleSim _ _ rOk) rid isRoot = liftPair (rOk rid isRoot)

export
0 modSimRefl : {0 ph : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
               (0 m : LinkedMod ph imports plain) ->
               (0 hasRoots : (rid : FnId) -> Elem rid (forget m.mod.roots) -> (f : FnGraph ** find (\x => x.fnId == rid) m.mod.fns = Just f)) ->
               (0 nf : (rid : FnId) -> (0 isRoot : Elem rid (forget m.mod.roots)) ->
                       (f : FnGraph) -> find (\x => x.fnId == rid) m.mod.fns = Just f ->
                       (oracle : HostOracle) -> (0 okO : ValidOracle imports oracle) ->
                       (args : List Val) -> (h : Heap) -> (0 entry : RootEntryOk plain m.mod f args h) ->
                       (k : Nat) -> (NoMachineFault (runFnWith oracle k m.mod.fns f args h), OutcomeClosed (runFnWith oracle k m.mod.fns f args h))) ->
               ModuleSim m m
modSimRefl m hasRoots nf =
  MkModuleSim Refl Refl $ \rid, isRoot =>
    let 0 (f ** hit) = hasRoots rid isRoot
    in rewrite hit in (Refl, \oracle, okO, args, h, entry => runsRefl (nf rid isRoot f hit oracle okO args h entry))

0 symPair : {0 imports : RustRegistry} -> {0 plain : List Nat} -> {0 m1, m2 : UIRModule} -> (0 sS : m2.sums = m1.sums) ->
            {0 r1, r2 : Maybe FnGraph} -> ModFnPairSim imports plain m1 m2 r1 r2 -> ModFnPairSim imports plain m2 m1 r2 r1
symPair sS {r1 = Just f1} {r2 = Just f2} (argsEq, obs) =
  (sym argsEq, \oracle, okO, args, h, (noF, valid2) =>
    runsSym (obs oracle okO args h (noF, transportValidEntry (sym sS) (sym argsEq) valid2)))
symPair _ {r1 = Nothing} v = absurd v
symPair _ {r1 = Just _} {r2 = Nothing} v = absurd v

export
0 modSimSym : {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
              {0 m1 : LinkedMod ph1 imports plain} -> {0 m2 : LinkedMod ph2 imports plain} ->
              ModuleSim m1 m2 -> ModuleSim m2 m1
modSimSym (MkModuleSim sR sS rOk) =
  MkModuleSim (sym sR) (sym sS) $ \rid, isRoot2 =>
    symPair sS (rOk rid (rewrite sym sR in isRoot2))

0 transPair : {0 imports : RustRegistry} -> {0 plain : List Nat} -> {0 m1, m2, m3 : UIRModule} -> (0 sS1 : m2.sums = m1.sums) ->
              {0 r1, r2, r3 : Maybe FnGraph} ->
              ModFnPairSim imports plain m1 m2 r1 r2 -> ModFnPairSim imports plain m2 m3 r2 r3 -> ModFnPairSim imports plain m1 m3 r1 r3
transPair sS1 {r1 = Just f1} {r2 = Just f2} {r3 = Just f3} (a12, o12) (a23, o23) =
  (trans a23 a12, \oracle, okO, args, h, entry1@(noF, valid1) =>
    runsTrans (o12 oracle okO args h entry1)
              (o23 oracle okO args h (noF, transportValidEntry sS1 a12 valid1)))
transPair _ {r1 = Nothing} v _ = absurd v
transPair _ {r1 = Just _} {r2 = Nothing} v _ = absurd v
transPair _ {r1 = Just _} {r2 = Just _} {r3 = Nothing} _ v = absurd v

||| Chains two simulations at the single identical middle endpoint `m2` (supports `p -> q -> r`).
export
0 modSimTrans : {0 ph1, ph2, ph3 : Phase} -> {0 imports : RustRegistry} -> {0 plain : List Nat} ->
                {0 m1 : LinkedMod ph1 imports plain} ->
                {0 m2 : LinkedMod ph2 imports plain} ->
                {0 m3 : LinkedMod ph3 imports plain} ->
                ModuleSim m1 m2 -> ModuleSim m2 m3 -> ModuleSim m1 m3
modSimTrans (MkModuleSim sR1 sS1 rOk1) (MkModuleSim sR2 sS2 rOk2) =
  MkModuleSim (trans sR2 sR1) (trans sS2 sS1) $ \rid, isRoot1 =>
    transPair sS1 (rOk1 rid isRoot1) (rOk2 rid (rewrite sR1 in isRoot1))

-- Backward-compatible arity-preserving aliases for `UOp.Pass.Sweep` / `SweepClients`.
public export 0 FnModEquiv : (plain : List Nat) -> (prog1, prog2 : List FnGraph) -> (before, after : FnGraph) -> Type
FnModEquiv plain prog1 prog2 before after =
  {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} ->
  (0 m1 : LinkedMod ph1 imports plain) -> (0 m2 : LinkedMod ph2 imports plain) ->
  (0 eq1 : m1.mod.fns = prog1) -> (0 eq2 : m2.mod.fns = prog2) ->
  (oracle : HostOracle) -> (0 okO : ValidOracle imports oracle) ->
  (args : List Val) -> (h : Heap) -> (0 entry : LegalEntry m1.mod plain before args h) ->
  RunsEquiv (\k => runFnWith oracle k prog1 before args h) (\k => runFnWith oracle k prog2 after args h)

public export 0 FnObsEquiv : (plain : List Nat) -> (before, after : FnGraph) -> Type
FnObsEquiv plain before after =
  {0 ph : Phase} -> {0 imports : RustRegistry} ->
  (0 m : LinkedMod ph imports plain) ->
  (0 lAfter : LinkedProof ph imports (replaceInMod after m.mod)) ->
  (oracle : HostOracle) -> (0 okO : ValidOracle imports oracle) ->
  (args : List Val) -> (h : Heap) -> (0 entry : LegalEntry m.mod plain before args h) ->
  RunsEquiv (\k => runFnWith oracle k m.mod.fns before args h)
            (\k => runFnWith oracle k (replaceInMod after m.mod).fns after args h)

public export 0 ModuleObsEquiv : (plain : List Nat) -> (before, after : UIRModule) -> Type
ModuleObsEquiv plain before after =
  {0 ph1, ph2 : Phase} -> {0 imports : RustRegistry} ->
  (0 l1 : LinkedProof ph1 imports before) -> (0 l2 : LinkedProof ph2 imports after) ->
  LinkedModuleObs (MkLinkedMod {plain} before l1) (MkLinkedMod {plain} after l2)
