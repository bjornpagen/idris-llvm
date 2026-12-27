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
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Pass.InlineUtil
import UOp.Pass.RewritePure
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
setAt : Nat -> a -> List a -> List a
setAt _ _ [] = []
setAt Z v (_ :: xs) = v :: xs
setAt (S k) v (x :: xs) = x :: setAt k v xs

public export
rowAt : {k : Kind} -> Addr k -> List (Nat, (j : Kind ** State j)) -> Either MachineFault (State k)
rowAt a rows = case lookup a.number rows of
  Nothing => Left (FaultMissing a)
  Just (kind ** s) => case sameKind kind k of
    Nothing => Left (FaultMissing a)
    Just Refl => Right s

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

place : {k : Kind} -> State k -> Heap -> (Addr k, Heap)
place s h = (At h.next, { next $= S, objects $= ((h.next, (k ** s)) ::) } h)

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
  Just slot => Right (slot, \new => replace (Slots (setAt (cast i) new slots)))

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

-- What goes when the object goes. An open field names its destination, whose type a drop never reads.
public export
children : {k : Kind} -> Contents k -> List Val
children (Cell _ fs)        = map (\case Whole v => v; Open a => (THolePtr TUnit ** VHole a)) fs
children {k = Arrays e} (Slots slots) = mapMaybe (\case SlotVal v => Just (e ** v); SlotVacated => Nothing) slots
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

free Z _ _ _ = Left FaultOutOfFuel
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

||| Every free leaves one more dead object, so the table bounds the descent.
public export
dropVal : ValueDropKind -> Val -> Heap -> Either MachineFault Heap
dropVal dk v h = release (length h.objects) dk v h

||| `OpReuse`: overwrites a `Token` in place (0 allocs!) or allocates fresh on a null token.
public export
reuseCell : Maybe (Addr Cells) -> CtorTag -> List Field -> Heap -> Either MachineFault (Addr Cells, Heap)
reuseCell Nothing tag fs h = Right (allocate (Cell tag fs) h)
reuseCell (Just a) tag fs h = tokenPayload a h $> (a, put a (Live 0 (Cell tag fs)) h)

evalReset : ResetMode -> Value (TSum sid) -> Heap -> Either MachineFault (Value TReuseTok, Heap)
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
    ReleaseFields => map (VToken (Just a),) (releaseAll (length stored.objects) (children (Cell tag payload)) stored)
  where
    settle : List Field -> Heap -> Either MachineFault (List Val, Heap)
    settle [] hp = Right ([], hp)
    settle (Whole val :: rest) hp = map (mapFst (val ::)) (settle rest hp)
    settle (Open slot :: rest) hp = takeHole slot hp >>= \(val,hp') =>
      map (mapFst (val ::)) (settle rest hp')

-- A successful expansion consumes one initializer per clear bit before
-- the last hole across the 64 mask bits and preserves the entire suffix.
data Expanded : Nat -> Bits64 -> List Val -> List Field -> Type where
  Spent  : Expanded Z m vs (map Whole vs)
  Suffix : Expanded k 0 vs (map Whole vs)
  Given  : (0 clear : (m .&. 1 == 0) = True) -> Expanded k (shiftR m 1) vs fs ->
           Expanded (S k) m (v :: vs) (Whole v :: fs)
  Vacant : (0 hole : (m .&. 1 == 0) = False) -> Expanded k (shiftR m 1) vs fs ->
           Expanded (S k) m vs (Open a :: fs)

record Fields (0 mask : Bits64) (0 inputs : List Val) where
  constructor Filled
  values : List Field
  heap : Heap
  0 aligned : Expanded 64 mask inputs values

expandConFields : Site -> (mask : Bits64) -> (vs : List Val) -> Heap -> Either MachineFault (Fields mask vs)
expandConFields site mask vs hp = do
  (fs ** (hp1, ok)) <- expand 64 mask vs hp
  Right (Filled fs hp1 ok)
  where
    expand : (k : Nat) -> (m : Bits64) -> (vs : List Val) -> Heap ->
             Either MachineFault (fs : List Field ** (Heap, Expanded k m vs fs))
    expand Z     _ vs hp' = Right (map Whole vs ** (hp', Spent))
    expand (S _) 0 vs hp' = Right (map Whole vs ** (hp', Suffix))
    expand (S k) m vs hp' with (m .&. 1 == 0) proof bit
      _ | False = do
        let (a, hp1) = allocHole hp'
        (fs ** (hp2, ok)) <- expand k (shiftR m 1) vs hp1
        Right (Open a :: fs ** (hp2, Vacant bit ok))
      _ | True = case vs of
        [] => Left (FaultIllTyped site)
        v :: rest => do
          (fs ** (hp1, ok)) <- expand k (shiftR m 1) rest hp'
          Right (Whole v :: fs ** (hp1, Given bit ok))

evalReuse : Site -> (tag : CtorTag) -> ReusePlan -> Maybe (Addr Cells) -> List Val -> Heap -> Either MachineFault (Value (TSum tag.sumId), Heap)
evalReuse site tag plan tok vs h = do
  let mask = reuseMask plan
  Filled expanded h1 _ <- expandConFields site (reuseHoleMask plan) vs h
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
guardHolds : {t : Ty} -> GuardTyping gk cause ts t -> All Value ts -> Either MachineFault (Bool, Value t)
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
    VPlain _ _ vs => Right (map Whole (nthList idx vs))
    VCell a       => map (\(Cell _ fs, _) => nthList idx fs) (contents a h)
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

demandOne _ Z _ _ = Left FaultOutOfFuel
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
export
0 firstDemandFault : (fg : FnGraph) -> (x,y : UOpId) -> (env : Scope) -> (err : MachineFault) ->
  demandOne fg (S (length fg.nodes)) x env = Left err ->
  demandOperands fg [x,y] env = Left err
firstDemandFault fg x y env err stops = rewrite stops in Refl

export
0 secondDemandFault : (fg : FnGraph) -> (x,y : UOpId) -> (env,mid : Scope) -> (v : Val) -> (err : MachineFault) ->
  demandOne fg (S (length fg.nodes)) x env = Right (v,mid) ->
  demandOne fg (S (length fg.nodes)) y mid = Left err ->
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
afterRound _ Ranging _ = Right Ranging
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
  in (fieldAccess (packedField (holeMask FreshCell) 0) args = FirstInput {xs = [other]} x,
      map (\fs => (fs.values, fs.heap)) (expandConFields site (holeMask FreshCell) args h) = Right (payload,h),
      h1 = h,
      readField site 0 TBool [boxed] h1 = Right (VBool bit),
      dropVal VDFull boxed h1 = dropVal VDFull other h)
projectFreshHead tag site bit other h layout =
  rewrite layout in (Refl, Refl, Refl, Refl, Refl)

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

||| One step. The patterns below compare the operand types with the instruction,
||| each instruction once, and its last line is the one answer when they differ.
public export
next : List FnGraph -> (self : FnGraph) -> (nd : UOpNode) -> List Val -> Heap -> Next (instrRegions nd.instr) nd.ty
next prog self nd operands h = run nd.instr nd.ty operands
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
    run (InstSync ArriveCta) _ _ = step (Left FaultNoTeam)
    run (InstSync ArriveWarp) _ _ = step (Left FaultNoTeam)
    run (InstSync _) TUnit [] = value (Right VUnit)
    run (InstSync _) _ _ = illTyped
    run (InstGuard gk cause loc) t vs = case decideGuardTyping gk cause (map DPair.fst vs) t of
      Nothing => illTyped
      Just ok => Done (orFault h (guardHolds ok (typed vs)) >>= \(passed, v) =>
        if passed then Right (v, h) else Left (reportCrash nd.nodeId (guardFailure cause (t ** v)) loc h))
    run (InstCon sid cid kind) _ vs = back $ do
      Filled fields h1 _ <- expandConFields site (holeMask kind) vs h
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
    run (InstShuffle _) _ [v, (TInt _ _ ** _)] = back (Right (v, h))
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
    run (InstExtCall target@(RustCall _)) _ _ = step (Left (FaultUnimplementedExt target))
    run (InstExtCall target@(BuiltinCall s)) t vs = case checkExternal noImports target (map DPair.fst vs) t of
      Left _ => illTyped
      Right () => case builtin s vs of
        Nothing                => step (Left (FaultUnimplementedExt target))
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

mutual

  -- Build, range and reduction thread fuel linearly across iterations so nested
  -- loops cannot multiply the step budget exponentially.
  public export
  evalIndexed : (fuel : Nat) -> (0 _ : Accessible LT fuel) ->
                List FnGraph -> FnGraph -> RegionId -> Maybe Coordinate ->
                Scope -> Heap -> Loop t -> Either EvalStop (Loop t, Heap, FuelRem fuel)
  evalIndexed fuel _ _ _ _ Nothing _ h loop = Right (loop, h, MkFuelRem fuel reflexive)
  evalIndexed Z _ _ _ _ (Just _) _ h _ = Left (StopFault FaultOutOfFuel h)
  evalIndexed (S k) (Access rec) prog fg body (Just point) env h loop = do
    let args = foldl (\vs, at => mkVBits W64 Signed (fst at) :: vs) [] point
    (v, h1, MkFuelRem r1 le1) <- evalRegion k (rec k reflexive) prog fg body args env h
    loop1 <- orFault h1 (afterRound body loop v)
    (res, h2, MkFuelRem r2 le2) <- evalIndexed r1 (rec r1 (LTESucc le1)) prog fg body (advance point) env h1 loop1
    Right (res, h2, MkFuelRem r2 (lteSuccRight (transitive le2 le1)))

  -- Structurally recursive on the statement spine: straight-line statements spend
  -- zero activation fuel, and sub-activations thread remaining fuel linearly.
  public export
  evalStmts : {0 cap : _} -> (0 _ : Accessible LT (S cap)) ->
              (cur : Nat) -> (0 _ : LTE cur cap) ->
              List FnGraph -> FnGraph -> List UOpId -> Scope -> Heap ->
              Either EvalStop (Scope, Heap, FuelRem cur)
  evalStmts _ cur _ _ _ [] env h = Right (env, h, MkFuelRem cur reflexive)
  evalStmts acc@(Access rec) cur ok prog fg (uid :: rest) env h = do
    let Just nd = lookupNode uid fg.nodes | Nothing => Left (StopFault (FaultMissingNode uid) h)
    (operands, env1) <- orFault h (demandOperands fg nd.src env)
    (v, h1, MkFuelRem r1 le1) <- follow cur (rec cur (LTESucc ok)) prog fg env1 (next prog fg nd operands h)
    (env2, h2, MkFuelRem r2 le2) <- evalStmts acc r1 (transitive le1 ok) prog fg rest (setVal nd v env1) h1
    Right (env2, h2, MkFuelRem r2 (transitive le2 le1))

  public export
  follow : (cur : Nat) -> (0 _ : Accessible LT cur) -> List FnGraph -> FnGraph -> Scope -> Next bodies t ->
           Either EvalStop (Value t, Heap, FuelRem cur)
  follow cur _ _ _ _ (Done r) = map (\(v, h) => (v, h, MkFuelRem cur reflexive)) r
  follow cur acc prog _ _ (Apart owner body args h finish) = do
    (v, h1, rem) <- evalRegion cur acc prog owner body args (MkScope [] []) h
    (w, h2) <- finish v h1
    Right (w, h2, rem)
  follow cur acc prog fg env (Each body at loop h) = do
    (ended, h1, rem) <- evalIndexed cur acc prog fg body at env h loop
    let done = loopResult ended h1
    Right (fst done, snd done, rem)
  follow _ _ _ _ _ (Leaves misplaced _) = Left misplaced

  public export
  evalRegion : (fuel : Nat) -> (0 _ : Accessible LT fuel) ->
               List FnGraph -> FnGraph -> RegionId -> List Val -> Scope -> Heap ->
               Either EvalStop (Val, Heap, FuelRem fuel)
  evalRegion Z _ _ _ _ _ _ h = Left (StopFault FaultOutOfFuel h)
  evalRegion (S k) acc@(Access rec) prog fg rid args env h = do
    let Just rn = lookupRegion rid fg.regions | Nothing => Left (StopFault (FaultMissingRegion rid) h)
    let Right env0 = bindParams rid rn.args args env | Left f => Left (StopFault f h)
    (env1, h1, MkFuelRem r1 le1) <- evalStmts acc k reflexive prog fg rn.stmts env0 h
    (v, h2, MkFuelRem r2 le2) <- evalTerm r1 (rec r1 (LTESucc le1)) prog fg rn.term env1 h1
    Right (v, h2, MkFuelRem r2 (lteSuccRight (transitive le2 le1)))

  public export
  evalTerm : (fuel : Nat) -> (0 _ : Accessible LT fuel) ->
             List FnGraph -> FnGraph -> UOpId -> Scope -> Heap ->
             Either EvalStop (Val, Heap, FuelRem fuel)
  evalTerm fuel acc prog fg tid env h = do
    let Just tn = lookupNode tid fg.nodes | Nothing => Left (StopFault (FaultMissingNode tid) h)
    (vs, env1) <- orFault h (demandOperands fg tn.src env)
    goOn fuel acc prog fg tn.op env1 vs h (next prog fg tn vs h)

  public export
  goOn : (fuel : Nat) -> (0 _ : Accessible LT fuel) -> List FnGraph -> FnGraph -> Op -> Scope -> List Val -> Heap ->
         Next bodies t -> Either EvalStop (Val, Heap, FuelRem fuel)
  goOn _ _ _ _ op _ _ h (Done _) = Left (StopFault (FaultMisplaced op) h)
  goOn _ _ _ _ op _ _ h (Apart _ _ _ _ _) = Left (StopFault (FaultMisplaced op) h)
  goOn _ _ _ _ op _ _ h (Each _ _ _ _) = Left (StopFault (FaultMisplaced op) h)
  goOn _ _ _ _ _ _ _ _ (Leaves _ (Stop stop)) = Left stop
  goOn fuel _ _ _ _ _ _ h (Leaves _ (Give v)) = Right (v, h, MkFuelRem fuel reflexive)
  goOn fuel acc prog fg _ env vs h (Leaves _ (Jump target)) = evalRegion fuel acc prog fg target vs (pruneEnvForRegion fg target env) h
  goOn fuel acc prog fg _ env _ h (Leaves _ (Pick arm)) = evalRegion fuel acc prog fg arm [] env h
  goOn fuel acc prog _ _ _ vs h (Leaves _ (Become to)) = evalRegion fuel acc prog to to.root vs (MkScope [] []) h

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

||| Execute a flat arena function on the checked reference oracle.
public export
runFn : Nat -> List FnGraph -> FnGraph -> List Val -> Heap -> EvalOutcome
runFn fuel prog fg args h =
  either stopToOutcome (\(v, h1, _) => OutReturned v h1)
    (evalRegion fuel (sizeAccessible fuel) prog fg fg.root args (MkScope [] []) h)

||| A normal return releases the result, then what each CAF holds.
public export
settle : Val -> Heap -> Either MachineFault Heap
settle v h = dropVal VDFull v h >>= \h1 => foldlM root ({ cafs := [] } h1) (map snd h1.cafs)
  where
    root : Heap -> (e : Ty ** Addr (Arrays e)) -> Either MachineFault Heap
    root h (e ** a) = contents a h >>= \(slots, _) => free (length h.objects) a slots h

||| Execute a function, `settle` it, and fault with `FaultMemoryLeak`
||| if any object, unconsumed TRMC hole or unpopped frame remains.
public export
runFnChecked : Nat -> List FnGraph -> FnGraph -> List Val -> Heap -> EvalOutcome
runFnChecked fuel prog fg args h =
  case runFn fuel prog fg args h of
    OutReturned v h1 =>
      case settle v h1 of
        Left f => OutFault f h1
        Right h2 =>
          case h2.liveAllocCount + length h2.frames of
            Z => OutReturned v h2
            leaked@(S _) => OutFault (FaultMemoryLeak leaked) h2
    other => other
