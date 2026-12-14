-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Executable checked-heap + LIFO frame-stack reference semantics oracle
||| plus an independent direct evaluator (`evalTyped`) over `Typed.Region`.
|||
||| Models the checked runtime contract directly:
||| - Exact fixed-width bitvector arithmetic (`UOp.Bits`) and IEEE-754 `Bits64`.
||| - Exact live reference counts, dead tombstones, UAF / double-free / bad-free /
|||   unshare-on-unique / premature-hole-read / double-hole-fill / blackhole-memo /
|||   frame-underflow / leak detection.
||| - Zero magic fuel on terminating operations (`dropVal` bounded by live heap
|||   cardinality; `demandVal` bounded by node count).
||| - Observable event trace (`EvStdout`, `EvExit`, `EvCrash`, `EvWait`).
module UOp.Eval

import Data.Bits
import Data.List
import Data.Maybe
import Data.String
import Data.Vect
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

public export
Addr : Type
Addr = Nat

||| Runtime values in the checked reference machine. No floating `VUnset` exists.
public export
data Val : Type where
  VUnit    : Val
  VBool    : Bool -> Val
  VBits    : Width -> Signedness -> Integer -> Val
  VF64     : Bits64 -> Val
  VChar    : Char -> Val
  VBig     : Integer -> Val
  VStr     : String -> Val
  VBuilder : String -> Val
  VAtom    : (sumId : Nat) -> (ctorId : Nat) -> Val
  VCell    : Addr -> Val
  VArray   : Addr -> Val
  VView    : Addr -> (offset : Integer) -> (extents : List Integer) -> (strides : List Integer) -> Val
  VHole    : Addr -> Val
  VMemo    : Addr -> Val
  VClosure : RegionId -> List Val -> Val
  VToken   : Maybe Addr -> Val
  VFuture  : Maybe Val -> Val

public export
eqVal : Val -> Val -> Bool
eqValList : List Val -> List Val -> Bool

eqVal VUnit VUnit = True
eqVal (VBool a) (VBool b) = a == b
eqVal (VBits w1 s1 a) (VBits w2 s2 b) = w1 == w2 && s1 == s2 && maskBits w1 a == maskBits w2 b
eqVal (VF64 a) (VF64 b) = eqF64Bits a b
eqVal (VChar a) (VChar b) = a == b
eqVal (VBig a) (VBig b) = a == b
eqVal (VStr a) (VStr b) = a == b
eqVal (VBuilder a) (VBuilder b) = a == b
eqVal (VAtom s1 c1) (VAtom s2 c2) = s1 == s2 && c1 == c2
eqVal (VCell a) (VCell b) = a == b
eqVal (VArray a) (VArray b) = a == b
eqVal (VView a1 o1 e1 s1) (VView a2 o2 e2 s2) = a1 == a2 && o1 == o2 && e1 == e2 && s1 == s2
eqVal (VHole a) (VHole b) = a == b
eqVal (VMemo a) (VMemo b) = a == b
eqVal (VClosure r1 c1) (VClosure r2 c2) = r1 == r2 && eqValList c1 c2
eqVal (VToken a) (VToken b) = a == b
eqVal (VFuture Nothing) (VFuture Nothing) = True
eqVal (VFuture (Just a)) (VFuture (Just b)) = eqVal a b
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
  show (VBits w s n) = show s ++ show w ++ "#" ++ show (interpBits w s n)
  show (VF64 b) = "f64@0x" ++ show b
  show (VChar c) = show c
  show (VBig n) = "big#" ++ show n
  show (VStr s) = "\"" ++ s ++ "\""
  show (VBuilder s) = "builder(\"" ++ s ++ "\")"
  show (VAtom sid cid) = "atom#" ++ show sid ++ "." ++ show cid
  show (VCell a) = "cell@" ++ show a
  show (VArray a) = "arr@" ++ show a
  show (VView a off _ _) = "view@" ++ show a ++ "+" ++ show off
  show (VHole a) = "hole@" ++ show a
  show (VMemo a) = "memo@" ++ show a
  show (VClosure r _) = "clos@r" ++ show r
  show (VToken Nothing) = "tok(null)"
  show (VToken (Just a)) = "tok(@" ++ show a ++ ")"
  show (VFuture Nothing) = "future(cancel)"
  show (VFuture (Just _)) = "future(ready)"

||| Observable eager-semantics trace event.
public export
data Event
  = EvStdout String
  | EvExit Int
  | EvCrash CrashCause Loc
  | EvWait Bool

public export
Eq Event where
  EvStdout a == EvStdout b = a == b
  EvExit a == EvExit b = a == b
  EvCrash c1 l1 == EvCrash c2 l2 = c1 == c2 && l1 == l2
  EvWait a == EvWait b = a == b
  _ == _ = False

public export
Show Event where
  show (EvStdout s) = "stdout(" ++ show s ++ ")"
  show (EvExit c) = "exit(" ++ show c ++ ")"
  show (EvCrash c l) = "crash(" ++ show c ++ "@" ++ show l ++ ")"
  show (EvWait b) = "wait(" ++ (if b then "resume" else "cancel") ++ ")"

||| Cell state in the checked heap.
public export
data CellState : Type where
  CellLive   : (rc : Nat) -> (sumId : Nat) -> (ctorId : Nat) -> (fields : List Val) -> CellState
  CellStatic : (sumId : Nat) -> (ctorId : Nat) -> (fields : List Val) -> CellState
  CellToken  : (sumId : Nat) -> (ctorId : Nat) -> (fields : List Val) -> CellState
  CellDead   : CellState

||| Slot inside a linear/mutable array (`SlotVacated` exists ONLY during `ARRAY_UPDATE`).
public export
data ArraySlot
  = SlotVal Val
  | SlotVacated

public export
data ArrState : Type where
  ArrLive : (rc : Nat) -> (slots : List ArraySlot) -> ArrState
  ArrDead : ArrState

||| Linear write-once TRMC destination hole state.
public export
data HoleState
  = HoleEmpty
  | HoleFilled Val
  | HoleTaken

||| Lazy suspension state.
public export
data MemoState
  = MemoUneval RegionId (List Val)
  | MemoEvaluating
  | MemoForced Val
  | MemoDead

public export
data MachineFault
  = FaultUseAfterFree Addr
  | FaultDoubleFree Addr
  | FaultBadFreeCount Addr Nat
  | FaultUnshareOnUnique Addr
  | FaultPrematureHoleRead Addr
  | FaultDoubleHoleFill Addr
  | FaultVacatedSlotRead Addr Nat
  | FaultFrameUnderflow
  | FaultOutOfBounds Addr Integer
  | FaultMemoryLeak Nat
  | FaultMissingEntity String
  | FaultTypeError String
  | FaultOutOfFuel

public export
Eq MachineFault where
  FaultUseAfterFree a == FaultUseAfterFree b = a == b
  FaultDoubleFree a == FaultDoubleFree b = a == b
  FaultBadFreeCount a n1 == FaultBadFreeCount b n2 = a == b && n1 == n2
  FaultUnshareOnUnique a == FaultUnshareOnUnique b = a == b
  FaultPrematureHoleRead a == FaultPrematureHoleRead b = a == b
  FaultDoubleHoleFill a == FaultDoubleHoleFill b = a == b
  FaultVacatedSlotRead a i1 == FaultVacatedSlotRead b i2 = a == b && i1 == i2
  FaultFrameUnderflow == FaultFrameUnderflow = True
  FaultOutOfBounds a i1 == FaultOutOfBounds b i2 = a == b && i1 == i2
  FaultMemoryLeak a == FaultMemoryLeak b = a == b
  FaultMissingEntity a == FaultMissingEntity b = a == b
  FaultTypeError a == FaultTypeError b = a == b
  FaultOutOfFuel == FaultOutOfFuel = True
  _ == _ = False

public export
Show MachineFault where
  show (FaultUseAfterFree a) = "use-after-free @" ++ show a
  show (FaultDoubleFree a) = "double-free @" ++ show a
  show (FaultBadFreeCount a n) = "bad-free @" ++ show a ++ " rc=" ++ show n
  show (FaultUnshareOnUnique a) = "unshare-on-unique @" ++ show a
  show (FaultPrematureHoleRead a) = "premature-hole-read @" ++ show a
  show (FaultDoubleHoleFill a) = "double-hole-fill @" ++ show a
  show (FaultVacatedSlotRead a i) = "vacated-slot-read @" ++ show a ++ "[" ++ show i ++ "]"
  show FaultFrameUnderflow = "frame-stack-underflow"
  show (FaultOutOfBounds a i) = "out-of-bounds @" ++ show a ++ "[" ++ show i ++ "]"
  show (FaultMemoryLeak n) = "memory-leak: " ++ show n ++ " live allocations"
  show (FaultMissingEntity s) = "missing entity: " ++ s
  show (FaultTypeError s) = "type error: " ++ s
  show FaultOutOfFuel = "out of fuel"

-- A frame owns the byte range from the previous top to this one.
-- Keep a logical value only for each initialized field start.
public export
record EvalFrame where
  constructor MkEvalFrame
  endByte : Integer
  fields : List (Addr, Val)

public export
record Heap where
  constructor MkHeap
  nextAddr       : Addr
  cells          : List (Addr, CellState)
  arrays         : List (Addr, ArrState)
  holes          : List (Addr, HoleState)
  memos          : List (Addr, MemoState)
  frames         : List EvalFrame
  traceRev       : List Event
  liveAllocCount : Nat
  allocsMade     : Nat
  rcOpsCount     : Nat

public export
emptyHeap : Heap
emptyHeap = MkHeap 1 [] [] [] [] [] [] 0 0 0

public export
heapTrace : Heap -> List Event
heapTrace h = reverse h.traceRev

public export
heapStdout : Heap -> List String
heapStdout h = collect (heapTrace h)
  where
    collect : List Event -> List String
    collect [] = []
    collect (EvStdout s :: es) = s :: collect es
    collect (_ :: es) = collect es

-- Checked heap primitive operations

public export
setAssoc : Addr -> a -> List (Addr, a) -> List (Addr, a)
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
allocCell : Nat -> Nat -> List Val -> Heap -> (Addr, Heap)
allocCell sid cid fs h =
  let a = h.nextAddr
      h' = { nextAddr := S a
           , cells := (a, CellLive 1 sid cid fs) :: h.cells
           , liveAllocCount := S h.liveAllocCount
           , allocsMade := S h.allocsMade
           } h
  in (a, h')

public export
allocArray : List Val -> Heap -> (Addr, Heap)
allocArray elems h =
  let a = h.nextAddr
      h' = { nextAddr := S a
           , arrays := (a, ArrLive 1 (map SlotVal elems)) :: h.arrays
           , liveAllocCount := S h.liveAllocCount
           , allocsMade := S h.allocsMade
           } h
  in (a, h')

public export
allocHole : Heap -> (Addr, Heap)
allocHole h =
  let a = h.nextAddr
      h' = { nextAddr := S a
           , holes := (a, HoleEmpty) :: h.holes
           } h
  in (a, h')

public export
fillHole : Addr -> Val -> Heap -> Either MachineFault Heap
fillHole a v h =
  case lookup a h.holes of
    Nothing => Left (FaultMissingEntity ("hole@" ++ show a))
    Just (HoleFilled _) => Left (FaultDoubleHoleFill a)
    Just HoleTaken => Left (FaultDoubleHoleFill a)
    Just HoleEmpty =>
      Right ({ holes := setAssoc a (HoleFilled v) h.holes } h)

public export
takeHole : Addr -> Heap -> Either MachineFault (Val, Heap)
takeHole a h =
  case lookup a h.holes of
    Nothing => Left (FaultMissingEntity ("hole@" ++ show a))
    Just HoleEmpty => Left (FaultPrematureHoleRead a)
    Just HoleTaken => Left (FaultUseAfterFree a)
    Just (HoleFilled v) =>
      Right (v, { holes := setAssoc a HoleTaken h.holes } h)

public export
peekHole : Addr -> Heap -> Either MachineFault Val
peekHole a h =
  case lookup a h.holes of
    Nothing => Left (FaultMissingEntity ("hole@" ++ show a))
    Just HoleEmpty => Left (FaultPrematureHoleRead a)
    Just HoleTaken => Left (FaultUseAfterFree a)
    Just (HoleFilled v) => Right v

||| Atomic slot <-> slot swap on an array cell: total on `i == k`, 0 RC ops, 0 allocs.
public export
swapSlot : Heap -> Addr -> Nat -> Nat -> Either MachineFault Heap
swapSlot h a i k =
  case lookup a h.arrays of
    Nothing => Left (FaultMissingEntity ("arr@" ++ show a))
    Just ArrDead => Left (FaultUseAfterFree a)
    Just (ArrLive rc slots) =>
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
                  Just slots' => Right ({ arrays := setAssoc a (ArrLive rc slots') h.arrays } h)
          (Just SlotVacated, _) => Left (FaultVacatedSlotRead a i)
          (_, Just SlotVacated) => Left (FaultVacatedSlotRead a k)
          _ => Left (FaultOutOfBounds a (cast i))

||| Atomic slot <-> SSA value exchange: returns old value, 0 hidden release, 0 allocs.
public export
exchangeSlot : Heap -> Addr -> Nat -> Val -> Either MachineFault (Val, Heap)
exchangeSlot h a idx newVal =
  case lookup a h.arrays of
    Nothing => Left (FaultMissingEntity ("arr@" ++ show a))
    Just ArrDead => Left (FaultUseAfterFree a)
    Just (ArrLive rc slots) =>
      case listGet idx slots of
        Nothing => Left (FaultOutOfBounds a (cast idx))
        Just SlotVacated => Left (FaultVacatedSlotRead a idx)
        Just (SlotVal oldVal) =>
          case listSet idx (SlotVal newVal) slots of
            Nothing => Left (FaultOutOfBounds a (cast idx))
            Just slots' => Right (oldVal, { arrays := setAssoc a (ArrLive rc slots') h.arrays } h)

||| Vacate slot `idx` during `ARRAY_UPDATE` so the slot cannot be read again until refilled.
public export
vacateSlot : Heap -> Addr -> Nat -> Either MachineFault (Val, Heap)
vacateSlot h a idx =
  case lookup a h.arrays of
    Nothing => Left (FaultMissingEntity ("arr@" ++ show a))
    Just ArrDead => Left (FaultUseAfterFree a)
    Just (ArrLive rc slots) =>
      case listGet idx slots of
        Nothing => Left (FaultOutOfBounds a (cast idx))
        Just SlotVacated => Left (FaultVacatedSlotRead a idx)
        Just (SlotVal oldVal) =>
          case listSet idx SlotVacated slots of
            Nothing => Left (FaultOutOfBounds a (cast idx))
            Just slots' => Right (oldVal, { arrays := setAssoc a (ArrLive rc slots') h.arrays } h)

||| Refill a vacated slot at the end of `ARRAY_UPDATE`.
public export
refillSlot : Heap -> Addr -> Nat -> Val -> Either MachineFault Heap
refillSlot h a idx newVal =
  case lookup a h.arrays of
    Nothing => Left (FaultMissingEntity ("arr@" ++ show a))
    Just ArrDead => Left (FaultUseAfterFree a)
    Just (ArrLive rc slots) =>
      case listGet idx slots of
        Nothing => Left (FaultOutOfBounds a (cast idx))
        Just SlotVacated =>
          case listSet idx (SlotVal newVal) slots of
            Nothing => Left (FaultOutOfBounds a (cast idx))
            Just slots' => Right ({ arrays := setAssoc a (ArrLive rc slots') h.arrays } h)
        Just (SlotVal _) => Left (FaultTypeError "refillSlot on non-vacated slot")

public export
dupVal : Val -> Heap -> Either MachineFault Heap
dupVal (VCell a) h =
  case lookup a h.cells of
    Nothing => Left (FaultMissingEntity ("cell@" ++ show a))
    Just CellDead => Left (FaultUseAfterFree a)
    Just (CellToken _ _ _) => Left (FaultUseAfterFree a)
    Just (CellStatic _ _ _) => Right h
    Just (CellLive rc sid cid fs) =>
      Right ({ cells := setAssoc a (CellLive (S rc) sid cid fs) h.cells
             , rcOpsCount := S h.rcOpsCount
             } h)
dupVal (VArray a) h =
  case lookup a h.arrays of
    Nothing => Left (FaultMissingEntity ("arr@" ++ show a))
    Just ArrDead => Left (FaultUseAfterFree a)
    Just (ArrLive rc slots) =>
      Right ({ arrays := setAssoc a (ArrLive (S rc) slots) h.arrays
             , rcOpsCount := S h.rcOpsCount
             } h)
dupVal _ h = Right h

public export
isUniqueVal : Val -> Heap -> Either MachineFault Bool
isUniqueVal (VCell a) h =
  case lookup a h.cells of
    Nothing => Left (FaultMissingEntity ("cell@" ++ show a))
    Just CellDead => Left (FaultUseAfterFree a)
    Just (CellToken _ _ _) => Left (FaultUseAfterFree a)
    Just (CellStatic _ _ _) => Right False
    Just (CellLive rc _ _ _) => Right (rc == 1)
isUniqueVal (VArray a) h =
  case lookup a h.arrays of
    Nothing => Left (FaultMissingEntity ("arr@" ++ show a))
    Just ArrDead => Left (FaultUseAfterFree a)
    Just (ArrLive rc _) => Right (rc == 1)
isUniqueVal _ _ = Right False

||| Atomic Perceus `OpReset`: sole producer of non-null `VToken`.
||| - Unique (`rc == 1`): transitions cell to `CellToken`, yields `VToken (Just a)` (0 allocs).
||| - Shared (`rc >= 2`): decrements `rc`, leaves original intact, yields `VToken Nothing`.
||| - Static (`rc == 0`) or atom: yields `VToken Nothing`.
public export
resetCell : Val -> Heap -> Either MachineFault (Val, Heap)
resetCell (VAtom _ _) h = Right (VToken Nothing, h)
resetCell (VCell a) h =
  case lookup a h.cells of
    Nothing => Left (FaultMissingEntity ("cell@" ++ show a))
    Just CellDead => Left (FaultUseAfterFree a)
    Just (CellToken _ _ _) => Left (FaultUseAfterFree a)
    Just (CellStatic _ _ _) => Right (VToken Nothing, h)
    Just (CellLive 1 sid cid fs) =>
      Right (VToken (Just a), { cells := setAssoc a (CellToken sid cid fs) h.cells } h)
    Just (CellLive (S (S k)) sid cid fs) =>
      Right (VToken Nothing,
             { cells := setAssoc a (CellLive (S k) sid cid fs) h.cells
             , rcOpsCount := S h.rcOpsCount
             } h)
    Just (CellLive Z _ _ _) => Left (FaultBadFreeCount a 0)
resetCell _ _ = Left (FaultTypeError "reset expects sum value")

||| Exact structural bound for acyclic heap traversal (zero magic fuel).
heapBound : Heap -> Nat
heapBound h = S (length h.cells + length h.arrays + length h.memos + length h.holes)

dropValBounded : Nat -> DropKind -> Val -> Heap -> Either MachineFault Heap
dropListBounded : Nat -> List Val -> Heap -> Either MachineFault Heap
dropSlotsBounded : Nat -> List ArraySlot -> Heap -> Either MachineFault Heap

dropListBounded _ [] h = Right h
dropListBounded bound (v :: vs) h =
  case dropValBounded bound DropFull v h of
    Left err => Left err
    Right h1 => dropListBounded bound vs h1

dropSlotsBounded _ [] h = Right h
dropSlotsBounded bound (SlotVacated :: ss) h = dropSlotsBounded bound ss h
dropSlotsBounded bound (SlotVal v :: ss) h =
  case dropValBounded bound DropFull v h of
    Left err => Left err
    Right h1 => dropSlotsBounded bound ss h1

dropValBounded Z _ _ _ = Left FaultOutOfFuel
dropValBounded (S bound) DropUnshare (VCell a) h =
  case lookup a h.cells of
    Nothing => Left (FaultMissingEntity ("cell@" ++ show a))
    Just CellDead => Left (FaultUseAfterFree a)
    Just (CellToken _ _ _) => Left (FaultUseAfterFree a)
    Just (CellStatic _ _ _) => Right h
    Just (CellLive (S (S k)) sid cid fs) =>
      Right ({ cells := setAssoc a (CellLive (S k) sid cid fs) h.cells
             , rcOpsCount := S h.rcOpsCount
             } h)
    Just (CellLive _ _ _ _) => Left (FaultUnshareOnUnique a)
dropValBounded (S _) DropToken (VToken Nothing) _ = Left (FaultDoubleFree 0)
dropValBounded (S _) DropToken (VToken (Just a)) h =
  case lookup a h.cells of
    Nothing => Left (FaultMissingEntity ("tok@" ++ show a))
    Just CellDead => Left (FaultDoubleFree a)
    Just (CellToken _ _ _) =>
      Right ({ cells := setAssoc a CellDead h.cells
             , liveAllocCount := minus h.liveAllocCount 1
             } h)
    Just (CellLive 1 _ _ _) =>
      Right ({ cells := setAssoc a CellDead h.cells
             , liveAllocCount := minus h.liveAllocCount 1
             } h)
    Just (CellLive rc _ _ _) => Left (FaultBadFreeCount a rc)
    Just (CellStatic _ _ _) => Left (FaultBadFreeCount a 0)
dropValBounded (S _) DropMaybeToken (VToken Nothing) h = Right h
dropValBounded (S bound) DropMaybeToken (VToken (Just a)) h =
  dropValBounded bound DropToken (VToken (Just a)) h
dropValBounded (S bound) DropUniqueDeep (VCell a) h =
  case lookup a h.cells of
    Nothing => Left (FaultMissingEntity ("cell@" ++ show a))
    Just CellDead => Left (FaultDoubleFree a)
    Just (CellLive 1 _ _ fs) =>
      let h1 = { cells := setAssoc a CellDead h.cells
               , liveAllocCount := minus h.liveAllocCount 1
               } h
      in dropListBounded bound fs h1
    Just (CellLive rc _ _ _) => Left (FaultBadFreeCount a rc)
    Just _ => Left (FaultBadFreeCount a 0)
dropValBounded (S bound) DropFull (VCell a) h =
  case lookup a h.cells of
    Nothing => Left (FaultMissingEntity ("cell@" ++ show a))
    Just CellDead => Left (FaultDoubleFree a)
    Just (CellToken _ _ _) => Left (FaultDoubleFree a)
    Just (CellStatic _ _ _) => Right h
    Just (CellLive 1 _ _ fs) =>
      let h1 = { cells := setAssoc a CellDead h.cells
               , liveAllocCount := minus h.liveAllocCount 1
               , rcOpsCount := S h.rcOpsCount
               } h
      in dropListBounded bound fs h1
    Just (CellLive (S (S k)) sid cid fs) =>
      Right ({ cells := setAssoc a (CellLive (S k) sid cid fs) h.cells
             , rcOpsCount := S h.rcOpsCount
             } h)
    Just (CellLive Z _ _ _) => Left (FaultBadFreeCount a 0)
dropValBounded (S bound) DropFull (VArray a) h =
  case lookup a h.arrays of
    Nothing => Left (FaultMissingEntity ("arr@" ++ show a))
    Just ArrDead => Left (FaultDoubleFree a)
    Just (ArrLive 1 slots) =>
      let h1 = { arrays := setAssoc a ArrDead h.arrays
               , liveAllocCount := minus h.liveAllocCount 1
               , rcOpsCount := S h.rcOpsCount
               } h
      in dropSlotsBounded bound slots h1
    Just (ArrLive (S (S k)) slots) =>
      Right ({ arrays := setAssoc a (ArrLive (S k) slots) h.arrays
             , rcOpsCount := S h.rcOpsCount
             } h)
    Just (ArrLive Z _) => Left (FaultBadFreeCount a 0)
dropValBounded (S bound) DropFull (VHole ha) h =
  case lookup ha h.holes of
    Just (HoleFilled v) => dropValBounded bound DropFull v h
    _ => Right h
dropValBounded (S _) _ (VMemo a) h =
  case lookup a h.memos of
    Nothing => Right h
    Just MemoDead => Left (FaultDoubleFree a)
    Just _ =>
      Right ({ memos := setAssoc a MemoDead h.memos
             , liveAllocCount := minus h.liveAllocCount 1
             } h)
dropValBounded (S _) _ _ h = Right h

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
    Nothing => Left (FaultMissingEntity ("tok@" ++ show a))
    Just CellDead => Left (FaultUseAfterFree a)
    Just (CellToken _ _ _) =>
      Right (VCell a, { cells := setAssoc a (CellLive 1 sid cid fs) h.cells } h)
    Just (CellLive rc _ _ _) => Left (FaultBadFreeCount a rc)
    Just (CellStatic _ _ _) => Left (FaultBadFreeCount a 0)
reuseCell _ _ _ _ _ = Left (FaultTypeError "reuse expects VToken")

-- Expand `CON` initialized fields with freshly allocated TRMC hole slots from `holeMask`

expandConFields : Bits64 -> Nat -> List Val -> Heap -> (List Val, Heap)
expandConFields mask idx inits h = go (S (length inits + 64)) mask idx inits h
  where
    pow2 : Nat -> Integer
    pow2 Z     = 1
    pow2 (S k) = 2 * pow2 k

    go : Nat -> Bits64 -> Nat -> List Val -> Heap -> (List Val, Heap)
    go Z _ _ vs hp = (vs, hp)
    go (S k) m i vs hp =
      if m == 0 then (vs, hp)
      else
        let bit : Bits64 = cast (pow2 i)
        in if (m .&. bit) /= 0 then
             let (ha, hp1) = allocHole hp
                 (rest, hp2) = go k (xor m bit) (S i) vs hp1
             in (VHole ha :: rest, hp2)
           else case vs of
             [] => ([], hp)
             (v :: vs') =>
               let (rest, hp1) = go k m (S i) vs' hp
               in (v :: rest, hp1)

-- Exact pure ALU, Cast, Guard, and External Runtime evaluation

public export
constToVal : ConstVal -> Val
constToVal CUnit           = VUnit
constToVal (CBool b)       = VBool b
constToVal (CBits w s n)   = VBits w s (maskBits w n)
constToVal (CF64 bits)     = VF64 bits
constToVal (CChar c)       = VChar c
constToVal (CBig n)        = VBig n
constToVal (CStr s)        = VStr s
constToVal (CAtom sid cid) = VAtom sid cid
constToVal CEmptyBuilder   = VBuilder ""
constToVal CNullToken      = VToken Nothing

f64EqBits : Bits64 -> Bits64 -> Bool
f64EqBits a b =
  let isNan : Bits64 -> Bool
      isNan x = (x .&. doubleMagMask) > doubleExpMask
      bothZero = (a .&. doubleMagMask) == 0 && (b .&. doubleMagMask) == 0
  in not (isNan a) && not (isNan b) && (a == b || bothZero)

public export
evalAlu : AluOp -> List Val -> Either MachineFault Val
evalAlu AluNeg [VBits w s a] = Right (VBits w s (bitNeg w a))
evalAlu AluBitNot [VBits w s a] = Right (VBits w s (bitNot w a))
evalAlu AluNot [VBool b] = Right (VBool (not b))
evalAlu AluFNeg [VF64 b] = Right (VF64 (xor b doubleSignBit))
evalAlu AluPopcnt [VBits w s a] = Right (VBits w s (bitPopcnt w a))
evalAlu AluClz [VBits w s a] = Right (VBits w s (bitClz w a))
evalAlu AluCtz [VBits w s a] = Right (VBits w s (bitCtz w a))
evalAlu AluBswap [VBits w s a] = Right (VBits w s (bitBswap w a))
evalAlu AluAdd [VBits w s a, VBits _ _ b] = Right (VBits w s (bitAdd w a b))
evalAlu AluSub [VBits w s a, VBits _ _ b] = Right (VBits w s (bitSub w a b))
evalAlu AluMul [VBits w s a, VBits _ _ b] = Right (VBits w s (bitMul w a b))
evalAlu AluAnd [VBits w s a, VBits _ _ b] = Right (VBits w s (bitAnd w a b))
evalAlu AluOr  [VBits w s a, VBits _ _ b] = Right (VBits w s (bitOr w a b))
evalAlu AluXor [VBits w s a, VBits _ _ b] = Right (VBits w s (bitXor w a b))
evalAlu AluRotl [VBits w s a, VBits _ _ b] = Right (VBits w s (bitRotl w a b))
evalAlu AluMulHi [VBits w s a, VBits _ _ b] = Right (VBits w s (bitMulHi w s a b))
evalAlu (AluLop3 imm) [VBits w s a, VBits _ _ b, VBits _ _ c] = Right (VBits w s (bitLop3 w imm a b c))
evalAlu AluPrmt [VBits W32 s a, VBits W32 _ b, VBits W32 _ sel] = Right (VBits W32 s (bitPrmt a b sel))
evalAlu AluShlS [VBits w Signed a, VBits _ Signed b] = Right (VBits w Signed (bitShl w Signed a b))
evalAlu AluShlU [VBits w Unsigned a, VBits _ Unsigned b] = Right (VBits w Unsigned (bitShl w Unsigned a b))
evalAlu AluShrS [VBits w Signed a, VBits _ Signed b] = Right (VBits w Signed (bitShr w Signed a b))
evalAlu AluShrU [VBits w Unsigned a, VBits _ Unsigned b] = Right (VBits w Unsigned (bitShr w Unsigned a b))
evalAlu AluUDiv [VBits w Unsigned a, VBits _ Unsigned b] =
  if maskBits w b == 0 then Left (FaultTypeError "unguarded udiv by zero")
  else Right (VBits w Unsigned (bitUDiv w a b))
evalAlu AluURem [VBits w Unsigned a, VBits _ Unsigned b] =
  if maskBits w b == 0 then Left (FaultTypeError "unguarded urem by zero")
  else Right (VBits w Unsigned (bitURem w a b))
evalAlu AluEuclidDiv [VBits w Signed a, VBits _ Signed b] =
  if maskBits w b == 0 then Left (FaultTypeError "unguarded ediv by zero")
  else Right (VBits w Signed (bitEuclidDiv w a b))
evalAlu AluEuclidMod [VBits w Signed a, VBits _ Signed b] =
  if maskBits w b == 0 then Left (FaultTypeError "unguarded emod by zero")
  else Right (VBits w Signed (bitEuclidMod w a b))
evalAlu AluEq [VBits w _ a, VBits _ _ b] = Right (VBool (bitEq w a b))
evalAlu AluEq [VBool a, VBool b] = Right (VBool (a == b))
evalAlu AluEq [VChar a, VChar b] = Right (VBool (a == b))
evalAlu AluNe [VBits w _ a, VBits _ _ b] = Right (VBool (not (bitEq w a b)))
evalAlu AluNe [VBool a, VBool b] = Right (VBool (a /= b))
evalAlu AluNe [VChar a, VChar b] = Right (VBool (a /= b))
evalAlu AluSLt [VBits w _ a, VBits _ _ b] = Right (VBool (bitSLt w a b))
evalAlu AluSLe [VBits w _ a, VBits _ _ b] = Right (VBool (bitSLe w a b))
evalAlu AluULt [VBits w _ a, VBits _ _ b] = Right (VBool (bitULt w a b))
evalAlu AluULe [VBits w _ a, VBits _ _ b] = Right (VBool (bitULe w a b))
evalAlu AluMin [VBits w s a, VBits _ _ b] = Right (VBits w s (bitMin w s a b))
evalAlu AluMax [VBits w s a, VBits _ _ b] = Right (VBits w s (bitMax w s a b))
evalAlu AluFEq [VF64 a, VF64 b] = Right (VBool (f64EqBits a b))
evalAlu AluFNe [VF64 a, VF64 b] = Right (VBool (not (f64EqBits a b)))
evalAlu op _ = Left (FaultTypeError ("unsupported alu op/operands: " ++ show op))

public export
evalCast : CastOp -> Ty -> Val -> Either MachineFault Val
evalCast CastZExt (TInt w2 s2) (VBits w1 _ a) =
  if widthBits w1 < widthBits w2 then Right (VBits w2 s2 (castZExtBits w1 w2 a))
  else Left (FaultTypeError "zext requires strictly wider destination")
evalCast CastSExt (TInt w2 s2) (VBits w1 _ a) =
  if widthBits w1 < widthBits w2 then Right (VBits w2 s2 (castSExtBits w1 w2 a))
  else Left (FaultTypeError "sext requires strictly wider destination")
evalCast CastTrunc (TInt w2 s2) (VBits w1 _ a) =
  if widthBits w2 < widthBits w1 then Right (VBits w2 s2 (castTruncBits w1 w2 a))
  else Left (FaultTypeError "trunc requires strictly narrower destination")
evalCast CastBitcast (TInt w2 s2) (VBits w1 _ a) =
  if w1 == w2 then Right (VBits w2 s2 (maskBits w2 a))
  else Left (FaultTypeError "bitcast width mismatch")
evalCast CastBitcast TF64 (VBits W64 _ a) = Right (VF64 (cast (maskBits W64 a)))
evalCast CastBitcast (TInt W64 s2) (VF64 b) = Right (VBits W64 s2 (maskBits W64 (cast b)))
evalCast CastBitcast TChar (VBits W32 Unsigned a) = Right (VChar (chr (cast (maskBits W32 a))))
evalCast CastBitcast (TInt W32 Unsigned) (VChar c) = Right (VBits W32 Unsigned (maskBits W32 (cast (ord c))))
evalCast CastNumWiden TBig (VBits w s a) = Right (VBig (interpBits w s a))
evalCast CastNumNarrow (TInt w s) (VBig n) = Right (VBits w s (maskBits w n))
evalCast cop _ _ = Left (FaultTypeError ("invalid cast: " ++ show cop))

||| Exhaustive guard condition check over all 8 `GuardKind`s (zero unsound `_ = True`).
public export
checkGuardVal : GuardKind -> List Val -> Either MachineFault Bool
checkGuardVal GuardNonZero [VBits w _ x] = Right (maskBits w x /= 0)
checkGuardVal GuardInBounds [VBits W64 Signed i, VBits W64 Signed len] =
  let si = toSigned W64 i
      sl = toSigned W64 len
  in Right (si >= 0 && si < sl)
checkGuardVal GuardInRange [VBits W64 Signed off, VBits W64 Signed cnt, VBits W64 Signed sz] =
  let so = toSigned W64 off
      sc = toSigned W64 cnt
      ss = toSigned W64 sz
  in Right (so >= 0 && sc >= 0 && so <= ss && sc <= ss - so)
checkGuardVal GuardNonEmpty [VStr s] = Right (s /= "")
checkGuardVal GuardFinite [VF64 bits] = Right (isFiniteF64Bits bits)
checkGuardVal GuardFitsByte [VBits W64 Signed x] =
  let sx = toSigned W64 x
  in Right (sx >= 0 && sx < 256)
checkGuardVal GuardHoldsString [VArray a, VBits W64 Signed off, VBits W64 Signed len] =
  Right (a /= 0 && toSigned W64 off >= 0 && toSigned W64 len >= 0)
checkGuardVal GuardDistinctBuf [VArray a, VArray b] = Right (a /= b)
checkGuardVal gk _ = Left (FaultTypeError ("malformed guard operands for " ++ show gk))

valToStr : Val -> String
valToStr (VStr s) = s
valToStr (VChar c) = pack [c]
valToStr (VBits w s n) = show (interpBits w s n)
valToStr (VBig n) = show n
valToStr v = show v

||| Result of running a UOp function on the checked reference oracle.
public export
data EvalOutcome
  = OutReturned Val Heap
  | OutExited Int Heap
  | OutCrashed CrashCause Loc Heap
  | OutFault MachineFault Heap

evalExtSym : BuiltinSym -> List Val -> Heap -> Either MachineFault (Either Int (Val, Heap))
evalExtSym SymIoPutStr [VStr s] h =
  Right (Right (VUnit, { traceRev := EvStdout s :: h.traceRev } h))
evalExtSym SymIoPutChar [VChar c] h =
  Right (Right (VUnit, { traceRev := EvStdout (pack [c]) :: h.traceRev } h))
evalExtSym SymIoPutS [VBits W64 Signed n] h =
  Right (Right (VUnit, { traceRev := EvStdout (show (toSigned W64 n)) :: h.traceRev } h))
evalExtSym SymExit [VBits W8 Unsigned n] h =
  let code : Int = cast (maskBits W8 n)
  in Right (Left code)
evalExtSym SymStrFreeze [VBuilder s] h = Right (Right (VStr s, h))
evalExtSym SymStrConcat ps h = Right (Right (VStr (concat (map valToStr ps)), h))
evalExtSym SymStrPutS [VBuilder b, VStr s] h = Right (Right (VBuilder (b ++ s), h))
evalExtSym SymStrPutC [VBuilder b, VChar c] h = Right (Right (VBuilder (b ++ pack [c]), h))
evalExtSym SymStrPutI [VBuilder b, VBits W64 Signed n] h = Right (Right (VBuilder (b ++ show (toSigned W64 n)), h))
evalExtSym SymStrPutU [VBuilder b, VBits W64 Unsigned n] h = Right (Right (VBuilder (b ++ show (maskBits W64 n)), h))
evalExtSym SymStrPutD [VBuilder b, v] h = Right (Right (VBuilder (b ++ valToStr v), h))
evalExtSym SymStrPutB [VBuilder b, VBig n] h = Right (Right (VBuilder (b ++ show n), h))
evalExtSym SymStrLength [VStr s] h = Right (Right (VBits W64 Signed (maskBits W64 (cast (length s))), h))
evalExtSym SymStrBytesLength [VStr s] h = Right (Right (VBits W64 Signed (maskBits W64 (cast (length s))), h))
evalExtSym SymStrScalarBytes [VChar c] h =
  let cp = ord c
      nb : Integer = if cp <= 0x7F then 1 else if cp <= 0x7FF then 2 else if cp <= 0xFFFF then 3 else 4
  in Right (Right (VBits W64 Signed nb, h))
evalExtSym SymStrCmp [VStr a, VStr b] h =
  let r : Integer = if a < b then -1 else if a > b then 1 else 0
  in Right (Right (VBits W32 Signed (maskBits W32 r), h))
evalExtSym SymBigAdd [VBig a, VBig b] h = Right (Right (VBig (a + b), h))
evalExtSym SymBigSub [VBig a, VBig b] h = Right (Right (VBig (a - b), h))
evalExtSym SymBigMul [VBig a, VBig b] h = Right (Right (VBig (a * b), h))
evalExtSym SymBigNeg [VBig a] h = Right (Right (VBig (negate a), h))
evalExtSym SymBigPred [VBig a] h = Right (Right (VBig (if a > 0 then a - 1 else 0), h))
evalExtSym SymBigCmp [VBig a, VBig b] h =
  let r : Integer = if a < b then -1 else if a > b then 1 else 0
  in Right (Right (VBits W32 Signed (maskBits W32 r), h))
evalExtSym SymNatFromBig [VBig a] h = Right (Right (VBig (if a < 0 then 0 else a), h))
evalExtSym SymBigFromIntS [VBits W64 Signed a] h = Right (Right (VBig (toSigned W64 a), h))
evalExtSym SymBigFromIntU [VBits W64 Unsigned a] h = Right (Right (VBig (maskBits W64 a), h))
evalExtSym SymBigToInt [VBig a] h = Right (Right (VBits W64 Signed (maskBits W64 a), h))
evalExtSym s _ _ = Left (FaultMissingEntity ("ext @" ++ symName s))

evalExt : Nat -> String -> List Val -> Heap -> Either MachineFault (Either Int (Val, Heap))
evalExt sid nm vs h =
  case resolveBuiltinSym sid nm of
    Just s  => evalExtSym s vs h
    Nothing => Left (FaultMissingEntity ("ext @" ++ nm))

evalAcOp : AcOp -> Val -> Val -> Either MachineFault Val
evalAcOp AcAdd (VBits w s a) (VBits _ _ b) = Right (VBits w s (bitAdd w a b))
evalAcOp AcMul (VBits w s a) (VBits _ _ b) = Right (VBits w s (bitMul w a b))
evalAcOp AcMin (VBits w s a) (VBits _ _ b) = Right (VBits w s (bitMin w s a b))
evalAcOp AcMax (VBits w s a) (VBits _ _ b) = Right (VBits w s (bitMax w s a b))
evalAcOp AcAnd (VBits w s a) (VBits _ _ b) = Right (VBits w s (bitAnd w a b))
evalAcOp AcOr  (VBits w s a) (VBits _ _ b) = Right (VBits w s (bitOr w a b))
evalAcOp AcXor (VBits w s a) (VBits _ _ b) = Right (VBits w s (bitXor w a b))
evalAcOp _ _ _ = Left (FaultTypeError "unsupported AcOp")

readArraySlot : Addr -> Integer -> Heap -> Either MachineFault Val
readArraySlot a si h =
  case lookup a h.arrays of
    Just (ArrLive _ slots) =>
      if si < 0 then Left (FaultOutOfBounds a si)
      else case listGet (cast si) slots of
        Just (SlotVal v) => Right v
        Just SlotVacated => Left (FaultVacatedSlotRead a (cast si))
        Nothing => Left (FaultOutOfBounds a si)
    Just ArrDead => Left (FaultUseAfterFree a)
    Nothing => Left (FaultMissingEntity ("arr@" ++ show a))

evalArrayIndexVal : Val -> List Val -> Heap -> Either MachineFault Val
evalArrayIndexVal (VArray a) [VBits W64 Signed idx] h =
  readArraySlot a (toSigned W64 idx) h
evalArrayIndexVal (VView a off exts strs) idxVals h = do
  lin <- computeLin off exts strs idxVals
  readArraySlot a lin h
  where
    computeLin : Integer -> List Integer -> List Integer -> List Val -> Either MachineFault Integer
    computeLin acc [] [] [] = Right acc
    computeLin acc (e :: es) (st :: sts) (VBits W64 Signed ix :: is) =
      let si = toSigned W64 ix
      in if si < 0 || si >= e then Left (FaultOutOfBounds a si)
         else computeLin (acc + si * st) es sts is
    computeLin _ _ _ _ = Left (FaultTypeError "array_view rank mismatch")
evalArrayIndexVal _ _ _ = Left (FaultTypeError "array_index expects array/view + i64 indices")

evalArrayViewVal : Val -> Val -> List Val -> List Val -> Either MachineFault Val
evalArrayViewVal base (VBits W64 Signed off) extVs strVs = do
  exts <- mapI64 extVs
  strs <- mapI64 strVs
  let baseOff = toSigned W64 off
  case base of
    VArray a => Right (VView a baseOff exts strs)
    VView a o0 _ _ => Right (VView a (o0 + baseOff) exts strs)
    _ => Left (FaultTypeError "array_view expects array/view")
  where
    mapI64 : List Val -> Either MachineFault (List Integer)
    mapI64 [] = Right []
    mapI64 (VBits W64 Signed x :: xs) = map (toSigned W64 x ::) (mapI64 xs)
    mapI64 _ = Left (FaultTypeError "array_view extent/stride must be i64")
evalArrayViewVal _ _ _ _ = Left (FaultTypeError "array_view expects i64 offset")

evalTagVal : Val -> Heap -> Either MachineFault Val
evalTagVal (VAtom _ cid) _ = Right (VBits W32 Unsigned (maskBits W32 (cast cid)))
evalTagVal (VCell a) h =
  case lookup a h.cells of
    Just (CellLive _ _ cid _) => Right (VBits W32 Unsigned (maskBits W32 (cast cid)))
    Just (CellStatic _ cid _) => Right (VBits W32 Unsigned (maskBits W32 (cast cid)))
    Just CellDead => Left (FaultUseAfterFree a)
    Just (CellToken _ _ _) => Left (FaultUseAfterFree a)
    Nothing => Left (FaultMissingEntity ("cell@" ++ show a))
evalTagVal _ _ = Left (FaultTypeError "tag expects sum value")

evalFieldVal : Nat -> Val -> Heap -> Either MachineFault Val
evalFieldVal idx (VCell a) h =
  case lookup a h.cells of
    Just (CellLive _ _ _ fs) =>
      case listGet idx fs of
        Just (VHole ha) => peekHole ha h
        Just fv         => Right fv
        Nothing         => Left (FaultOutOfBounds a (cast idx))
    Just (CellStatic _ _ fs) =>
      case listGet idx fs of
        Just fv => Right fv
        Nothing => Left (FaultOutOfBounds a (cast idx))
    Just CellDead => Left (FaultUseAfterFree a)
    Just (CellToken _ _ _) => Left (FaultUseAfterFree a)
    Nothing => Left (FaultMissingEntity ("cell@" ++ show a))
evalFieldVal _ _ _ = Left (FaultTypeError "field expects cell")

frameTop : List EvalFrame -> Integer
frameTop [] = 0
frameTop (f :: _) = f.endByte

-- A tag can be read at top minus one word or written at base plus offset.
frameField : Integer -> Nat -> List EvalFrame -> Either MachineFault (EvalFrame, List EvalFrame, Addr)
frameField _ _ [] = Left FaultFrameUnderflow
frameField ptr off (f :: rest) =
  let addr = ptr + cast off
      base = frameTop rest
  in if addr >= base && addr < f.endByte
       then Right (f, rest, cast (addr - base))
       else Left (FaultOutOfBounds 0 addr)

evalFrameOp : FrameKind -> Nat -> Ty -> List Val -> Heap -> Either MachineFault (Val, Heap)
evalFrameOp fk n ty vs h = do
  Just op <- pure (frameAccess address fk n ty vs)
    | Nothing => Left (FaultTypeError "invalid operands for frame operation")
  case op of
    FrameEnter bytes =>
      let base = frameTop h.frames
          fresh = MkEvalFrame (base + cast bytes) []
      in Right (VBits W64 Signed base, { frames := fresh :: h.frames } h)
    FrameCursor => Right (VBits W64 Signed (frameTop h.frames), h)
    FrameLeave bytes => case h.frames of
      [] => Left FaultFrameUnderflow
      f :: rest => if f.endByte == frameTop rest + cast bytes
                     then Right (VUnit, { frames := rest } h)
                     else Left (FaultTypeError "frame pop size mismatch")
    FrameRead ptr off => do
      (f, _, slot) <- frameField ptr off h.frames
      Just v <- pure (lookup slot f.fields) | Nothing => Left (FaultMissingEntity "uninitialized frame field")
      Right (v, h)
    FrameWrite ptr off v => do
      (f, rest, slot) <- frameField ptr off h.frames
      let updated = { fields := setAssoc slot v f.fields } f
      Right (VUnit, { frames := updated :: rest } h)
  where
    address : Val -> Maybe Integer
    address (VBits W64 Signed ptr) = Just ptr
    address _ = Nothing

-- Pure node evaluation (strictly read-only on `Heap`!)

public export
evalPureNode : UOpNode -> List Val -> Heap -> Either MachineFault Val
evalPureNode nd vs h =
  case nd.op of
    OpConst =>
      case nd.arg of
        ArgConst c => Right (constToVal c)
        _ => Left (FaultTypeError "const missing ArgConst")
    OpAlu =>
      case nd.arg of
        ArgAlu aop => evalAlu aop vs
        _ => Left (FaultTypeError "alu missing ArgAlu")
    OpCast =>
      case (nd.arg, vs) of
        (ArgCast cop, [v]) => evalCast cop nd.ty v
        _ => Left (FaultTypeError "cast expects 1 operand")
    OpWhere =>
      case vs of
        [VBool c, vt, vf] => Right (if c then vt else vf)
        _ => Left (FaultTypeError "where expects (bool, a, a)")
    OpTag =>
      case vs of
        [v] => evalTagVal v h
        _ => Left (FaultTypeError "tag expects 1 sum arg")
    OpField =>
      case (nd.arg, vs) of
        (ArgField _ _ idx, [v]) => evalFieldVal idx v h
        _ => Left (FaultTypeError "field expects 1 cell arg")
    OpArrayIndex =>
      case vs of
        (arr :: idxs) => evalArrayIndexVal arr idxs h
        _ => Left (FaultTypeError "array_index expects (arr, idxs...)")
    OpArrayView =>
      case (nd.arg, vs) of
        (ArgArrayView rk, base :: off :: rest) =>
          let (exts, strs) = splitAt rk rest
          in evalArrayViewVal base off exts strs
        _ => Left (FaultTypeError "array_view expects (base, off, exts..., strs...)")
    OpExtCall =>
      case nd.arg of
        ArgExtSym sid nm =>
          case evalExt sid nm vs h of
            Left f => Left f
            Right (Left _) => Left (FaultTypeError "pure ext_call exited")
            Right (Right (v, _)) => Right v
        _ => Left (FaultTypeError "pure ext_call missing arg")
    _ => Left (FaultTypeError ("non-pure op in pure eval: " ++ show nd.op))

-- Flat Arena Evaluator (`runFn`)

ValEnv : Type
ValEnv = List (UOpId, Val)

setVal : UOpId -> Val -> ValEnv -> ValEnv
setVal u v env = (u, v) :: env

bindParams : List UOpId -> List Val -> ValEnv -> ValEnv
bindParams [] _ env = env
bindParams _ [] env = env
bindParams (p :: ps) (v :: vs) env = bindParams ps vs (setVal p v env)

lookupFnGraph : String -> List FnGraph -> Maybe FnGraph
lookupFnGraph _ [] = Nothing
lookupFnGraph nm (f :: fs) = if f.fnName == nm then Just f else lookupFnGraph nm fs

mutual
  demandVal : Nat -> FnGraph -> UOpId -> ValEnv -> Heap -> Either MachineFault (Val, ValEnv)
  demandVal Z _ _ _ _ = Left FaultOutOfFuel
  demandVal (S bound) fg u env h =
    case lookup u env of
      Just v => Right (v, env)
      Nothing =>
        case lookupNode u fg.nodes of
          Nothing => Left (FaultMissingEntity ("v" ++ show u))
          Just nd => do
            (vs, env1) <- demandVals bound fg nd.src env h
            v <- evalPureNode nd vs h
            Right (v, setVal u v env1)

  demandVals : Nat -> FnGraph -> List UOpId -> ValEnv -> Heap -> Either MachineFault (List Val, ValEnv)
  demandVals _ _ [] env _ = Right ([], env)
  demandVals bound fg (u :: us) env h = do
    (v, env1) <- demandVal bound fg u env h
    (vs, env2) <- demandVals bound fg us env1 h
    Right (v :: vs, env2)

  evalBuildElems : Nat -> List FnGraph -> FnGraph -> RegionId -> Nat -> Nat ->
                   ValEnv -> Heap -> List Val -> Either MachineFault (List Val, Heap)
  evalBuildElems Z _ _ _ _ _ _ _ _ = Left FaultOutOfFuel
  evalBuildElems (S fuel) prog fg bodyR cur n env h accRev =
    if cur >= n then Right (reverse accRev, h)
    else case evalRegion fuel prog fg bodyR [VBits W64 Signed (maskBits W64 (cast cur))] env h of
      OutReturned v h1 => evalBuildElems fuel prog fg bodyR (S cur) n env h1 (v :: accRev)
      OutFault f _ => Left f
      OutCrashed c _ _ => Left (FaultTypeError ("crash in array_build: " ++ show c))
      OutExited _ _ => Left (FaultTypeError "exit in array_build")

  evalReduceLoop : Nat -> List FnGraph -> FnGraph -> AcOp -> RegionId -> Nat -> Nat ->
                   Val -> ValEnv -> Heap -> Either MachineFault (Val, Heap)
  evalReduceLoop Z _ _ _ _ _ _ _ _ _ = Left FaultOutOfFuel
  evalReduceLoop (S fuel) prog fg acOp bodyR cur n acc env h =
    if cur >= n then Right (acc, h)
    else case evalRegion fuel prog fg bodyR [VBits W64 Signed (maskBits W64 (cast cur))] env h of
      OutReturned v h1 =>
        case evalAcOp acOp acc v of
          Left f => Left f
          Right acc' => evalReduceLoop fuel prog fg acOp bodyR (S cur) n acc' env h1
      OutFault f _ => Left f
      OutCrashed c _ _ => Left (FaultTypeError ("crash in reduce: " ++ show c))
      OutExited _ _ => Left (FaultTypeError "exit in reduce")

  evalRangeLoop : Nat -> List FnGraph -> FnGraph -> RegionId -> Nat -> Nat ->
                  ValEnv -> Heap -> Either MachineFault Heap
  evalRangeLoop Z _ _ _ _ _ _ _ = Left FaultOutOfFuel
  evalRangeLoop (S fuel) prog fg bodyR cur n env h =
    if cur >= n then Right h
    else case evalRegion fuel prog fg bodyR [VBits W64 Signed (maskBits W64 (cast cur))] env h of
      OutReturned _ h1 => evalRangeLoop fuel prog fg bodyR (S cur) n env h1
      OutFault f _ => Left f
      OutCrashed c _ _ => Left (FaultTypeError ("crash in range: " ++ show c))
      OutExited _ _ => Left (FaultTypeError "exit in range")

  evalStmts : Nat -> List FnGraph -> FnGraph -> List UOpId -> ValEnv -> Heap ->
              Either EvalOutcome (ValEnv, Heap)
  evalStmts Z _ _ _ _ h = Left (OutFault FaultOutOfFuel h)
  evalStmts _ _ _ [] env h = Right (env, h)
  evalStmts (S fuel) prog fg (uid :: rest) env h =
    let nodeBound = S (length fg.nodes)
    in case lookupNode uid fg.nodes of
      Nothing => Left (OutFault (FaultMissingEntity ("v" ++ show uid)) h)
      Just nd =>
        case nd.op of
          OpJoin => evalStmts fuel prog fg rest env h
          OpLoop => evalStmts fuel prog fg rest env h
          OpBarrier => evalStmts fuel prog fg rest env h
          OpGuard =>
            case nd.arg of
              ArgGuard gk cause loc =>
                case demandVals nodeBound fg nd.src env h of
                  Left f => Left (OutFault f h)
                  Right (vs, env1) =>
                    case checkGuardVal gk vs of
                      Left f => Left (OutFault f h)
                      Right True =>
                        case vs of
                          (v :: _) => evalStmts fuel prog fg rest (setVal uid v env1) h
                          [] => Left (OutFault (FaultTypeError "guard missing val") h)
                      Right False =>
                        let hC = { traceRev := EvCrash cause loc :: h.traceRev } h
                        in Left (OutCrashed cause loc hC)
              _ => Left (OutFault (FaultTypeError "guard missing arg") h)
          OpCon =>
            case nd.arg of
              ArgCon sid cid hmask =>
                case demandVals nodeBound fg nd.src env h of
                  Left f => Left (OutFault f h)
                  Right (inits, env1) =>
                    let (fields, h1) = expandConFields hmask 0 inits h
                        (a, h2) = allocCell sid cid fields h1
                    in evalStmts fuel prog fg rest (setVal uid (VCell a) env1) h2
              _ => Left (OutFault (FaultTypeError "con missing arg") h)
          OpHole =>
            case nd.arg of
              ArgHole HoleRoot =>
                let (ha, h1) = allocHole h
                in evalStmts fuel prog fg rest (setVal uid (VHole ha) env) h1
              ArgHole (HoleField idx) =>
                case demandVals nodeBound fg nd.src env h of
                  Left f => Left (OutFault f h)
                  Right ([VCell a], env1) =>
                    case lookup a h.cells of
                      Just (CellLive _ _ _ fs) =>
                        case listGet idx fs of
                          Just (VHole ha) => evalStmts fuel prog fg rest (setVal uid (VHole ha) env1) h
                          _ => Left (OutFault (FaultTypeError "hole.field slot is not a hole") h)
                      _ => Left (OutFault (FaultUseAfterFree a) h)
                  Right _ => Left (OutFault (FaultTypeError "hole.field expects cell") h)
              ArgHole HoleFill =>
                case demandVals nodeBound fg nd.src env h of
                  Left f => Left (OutFault f h)
                  Right ([VHole ha, val], env1) =>
                    case fillHole ha val h of
                      Left f => Left (OutFault f h)
                      Right h1 => evalStmts fuel prog fg rest env1 h1
                  Right _ => Left (OutFault (FaultTypeError "hole.fill expects (hole, val)") h)
              ArgHole HoleTake =>
                case demandVals nodeBound fg nd.src env h of
                  Left f => Left (OutFault f h)
                  Right ([VHole ha], env1) =>
                    case takeHole ha h of
                      Left f => Left (OutFault f h)
                      Right (v, h1) => evalStmts fuel prog fg rest (setVal uid v env1) h1
                  Right _ => Left (OutFault (FaultTypeError "hole.take expects hole") h)
              _ => Left (OutFault (FaultTypeError "hole missing arg") h)
          OpLambda =>
            case nd.arg of
              ArgLambda _ lamR =>
                case demandVals nodeBound fg nd.src env h of
                  Left f => Left (OutFault f h)
                  Right (caps, env1) =>
                    evalStmts fuel prog fg rest (setVal uid (VClosure lamR caps) env1) h
              _ => Left (OutFault (FaultTypeError "lambda missing arg") h)
          OpApply =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right (VClosure lamR caps :: args, env1) =>
                case evalRegion fuel prog fg lamR (args ++ caps) [] h of
                  OutReturned v h1 => evalStmts fuel prog fg rest (setVal uid v env1) h1
                  other => Left other
              Right _ => Left (OutFault (FaultTypeError "apply expects closure") h)
          OpAlloc =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right ([VBits W64 Signed n], env1) =>
                let sn = toSigned W64 n
                in if sn <= 0 then
                     let (a, h1) = allocArray [] h
                     in evalStmts fuel prog fg rest (setVal uid (VArray a) env1) h1
                   else
                     let (a, h1) = allocArray (replicate (cast sn) (VBits W64 Signed 0)) h
                     in evalStmts fuel prog fg rest (setVal uid (VArray a) env1) h1
              Right _ => Left (OutFault (FaultTypeError "alloc expects i64 count") h)
          OpLoad =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right ([VArray a, VBits W64 Signed idx], env1) =>
                let si = toSigned W64 idx
                in case lookup a h.arrays of
                  Just (ArrLive _ slots) =>
                    if si < 0 then Left (OutFault (FaultOutOfBounds a si) h)
                    else case listGet (cast si) slots of
                      Just (SlotVal v) => evalStmts fuel prog fg rest (setVal uid v env1) h
                      Just SlotVacated => Left (OutFault (FaultVacatedSlotRead a (cast si)) h)
                      Nothing => Left (OutFault (FaultOutOfBounds a si) h)
                  Just ArrDead => Left (OutFault (FaultUseAfterFree a) h)
                  Nothing => Left (OutFault (FaultMissingEntity ("arr@" ++ show a)) h)
              Right ([VArray a], env1) =>
                -- IORef 1-slot load
                case lookup a h.arrays of
                  Just (ArrLive _ (SlotVal v :: _)) => evalStmts fuel prog fg rest (setVal uid v env1) h
                  _ => Left (OutFault (FaultUseAfterFree a) h)
              Right _ => Left (OutFault (FaultTypeError "load expects mutable target") h)
          OpStore =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right ([VArray a, VBits W64 Signed idx, val], env1) =>
                let si = toSigned W64 idx
                in case lookup a h.arrays of
                  Just (ArrLive rc slots) =>
                    if si < 0 then Left (OutFault (FaultOutOfBounds a si) h)
                    else case listSet (cast si) (SlotVal val) slots of
                      Nothing => Left (OutFault (FaultOutOfBounds a si) h)
                      Just slots' =>
                        evalStmts fuel prog fg rest env1 ({ arrays := setAssoc a (ArrLive rc slots') h.arrays } h)
                  Just ArrDead => Left (OutFault (FaultUseAfterFree a) h)
                  Nothing => Left (OutFault (FaultMissingEntity ("arr@" ++ show a)) h)
              Right ([VArray a, val], env1) =>
                case lookup a h.arrays of
                  Just (ArrLive rc (_ :: ss)) =>
                    evalStmts fuel prog fg rest env1 ({ arrays := setAssoc a (ArrLive rc (SlotVal val :: ss)) h.arrays } h)
                  _ => Left (OutFault (FaultUseAfterFree a) h)
              Right _ => Left (OutFault (FaultTypeError "store expects mutable target") h)
          OpExchange =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right ([VArray a, VBits W64 Signed idx, val], env1) =>
                let si = toSigned W64 idx
                in if si < 0 then Left (OutFault (FaultOutOfBounds a si) h)
                   else case exchangeSlot h a (cast si) val of
                     Left f => Left (OutFault f h)
                     Right (oldV, h1) => evalStmts fuel prog fg rest (setVal uid oldV env1) h1
              Right _ => Left (OutFault (FaultTypeError "exchange expects (larr, i64, val)") h)
          OpArrayBuild =>
            case nd.arg of
              ArgArrayBuild _ bodyR =>
                case demandVals nodeBound fg nd.src env h of
                  Left f => Left (OutFault f h)
                  Right ([VBits W64 Signed n], env1) =>
                    let sn = toSigned W64 n
                    in if sn <= 0 then
                         let (a, h1) = allocArray [] h
                         in evalStmts fuel prog fg rest (setVal uid (VArray a) env1) h1
                       else case evalBuildElems fuel prog fg bodyR 0 (cast sn) env1 h [] of
                         Left f => Left (OutFault f h)
                         Right (elems, h1) =>
                           let (a, h2) = allocArray elems h1
                           in evalStmts fuel prog fg rest (setVal uid (VArray a) env1) h2
                  Right _ => Left (OutFault (FaultTypeError "array_build rank-1 expects 1 extent") h)
              _ => Left (OutFault (FaultTypeError "array_build missing arg") h)
          OpRange =>
            case nd.arg of
              ArgRange _ bodyR =>
                case demandVals nodeBound fg nd.src env h of
                  Left f => Left (OutFault f h)
                  Right ([VBits W64 Signed n], env1) =>
                    let sn = toSigned W64 n
                    in if sn <= 0 then evalStmts fuel prog fg rest env1 h
                       else case evalRangeLoop fuel prog fg bodyR 0 (cast sn) env1 h of
                         Left f => Left (OutFault f h)
                         Right h1 => evalStmts fuel prog fg rest env1 h1
                  Right _ => Left (OutFault (FaultTypeError "range expects i64 extent") h)
              _ => Left (OutFault (FaultTypeError "range missing arg") h)
          OpReduce =>
            case nd.arg of
              ArgReduce acOp bodyR =>
                case demandVals nodeBound fg nd.src env h of
                  Left f => Left (OutFault f h)
                  Right ([VBits W64 Signed n, initV], env1) =>
                    let sn = toSigned W64 n
                    in if sn <= 0 then evalStmts fuel prog fg rest (setVal uid initV env1) h
                       else case evalReduceLoop fuel prog fg acOp bodyR 0 (cast sn) initV env1 h of
                         Left f => Left (OutFault f h)
                         Right (resV, h1) => evalStmts fuel prog fg rest (setVal uid resV env1) h1
                  Right _ => Left (OutFault (FaultTypeError "reduce expects (i64, init)") h)
              _ => Left (OutFault (FaultTypeError "reduce missing arg") h)
          OpArrayUpdate =>
            case nd.arg of
              ArgArrayUpdate updR =>
                case demandVals nodeBound fg nd.src env h of
                  Left f => Left (OutFault f h)
                  Right ([VArray a, VBits W64 Signed idx], env1) =>
                    let si = toSigned W64 idx
                    in if si < 0 then Left (OutFault (FaultOutOfBounds a si) h)
                       else case vacateSlot h a (cast si) of
                         Left f => Left (OutFault f h)
                         Right (oldElem, hVacated) =>
                           case evalRegion fuel prog fg updR [oldElem] [] hVacated of
                             OutReturned newElem hAfter =>
                               case refillSlot hAfter a (cast si) newElem of
                                 Left f => Left (OutFault f hAfter)
                                 Right hRefilled => evalStmts fuel prog fg rest env1 hRefilled
                             other => Left other
                  Right _ => Left (OutFault (FaultTypeError "array_update expects (larr, i64)") h)
              _ => Left (OutFault (FaultTypeError "array_update missing arg") h)
          OpMemoDelay =>
            case nd.arg of
              ArgMemoDelay _ memoR =>
                case demandVals nodeBound fg nd.src env h of
                  Left f => Left (OutFault f h)
                  Right (caps, env1) =>
                    let a = h.nextAddr
                        h1 = { nextAddr := S a
                             , memos := (a, MemoUneval memoR caps) :: h.memos
                             , liveAllocCount := S h.liveAllocCount
                             , allocsMade := S h.allocsMade
                             } h
                    in evalStmts fuel prog fg rest (setVal uid (VMemo a) env1) h1
              _ => Left (OutFault (FaultTypeError "memo_delay missing arg") h)
          OpMemoForce =>
            case nd.arg of
              ArgMemoForce mode _ =>
                case demandVals nodeBound fg nd.src env h of
                  Left f => Left (OutFault f h)
                  Right ([VMemo a], env1) =>
                    case lookup a h.memos of
                      Nothing => Left (OutFault (FaultMissingEntity ("memo@" ++ show a)) h)
                      Just MemoDead => Left (OutFault (FaultUseAfterFree a) h)
                      Just MemoEvaluating =>
                        let loc = MkLoc "<memo>" 0 0
                            hC = { traceRev := EvCrash CrashSuspensionForcedItself loc :: h.traceRev } h
                        in Left (OutCrashed CrashSuspensionForcedItself loc hC)
                      Just (MemoForced v) =>
                        let h1 = case mode of
                              MemoShared => h
                              MemoConsume => { memos := setAssoc a MemoDead h.memos
                                             , liveAllocCount := minus h.liveAllocCount 1
                                             } h
                        in evalStmts fuel prog fg rest (setVal uid v env1) h1
                      Just (MemoUneval memoR caps) =>
                        let hBlack = { memos := setAssoc a MemoEvaluating h.memos } h
                        in case evalRegion fuel prog fg memoR caps env1 hBlack of
                          OutCrashed c l hC => Left (OutCrashed c l hC)
                          OutExited code hE => Left (OutExited code hE)
                          OutFault f hF => Left (OutFault f hF)
                          OutReturned v h2 =>
                            let h3 = case mode of
                                  MemoShared => { memos := setAssoc a (MemoForced v) h2.memos } h2
                                  MemoConsume => { memos := setAssoc a MemoDead h2.memos
                                                 , liveAllocCount := minus h2.liveAllocCount 1
                                                 } h2
                            in evalStmts fuel prog fg rest (setVal uid v env1) h3
                  Right _ => Left (OutFault (FaultTypeError "memo_force expects memo") h)
              _ => Left (OutFault (FaultTypeError "memo_force missing arg") h)
          OpShuffle =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right ([v, _], env1) => evalStmts fuel prog fg rest (setVal uid v env1) h
              Right _ => Left (OutFault (FaultTypeError "shuffle expects (val, laneOrMask)") h)
          OpAsyncCopy =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right (_ :: _ :: _ :: _, env1) =>
                evalStmts fuel prog fg rest (setVal uid (VFuture (Just VUnit)) env1) h
              Right _ => Left (OutFault (FaultTypeError "async_copy expects >= 3 operands") h)
          OpDup =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right ([v], env1) =>
                case dupVal v h of
                  Left f => Left (OutFault f h)
                  Right h1 => evalStmts fuel prog fg rest env1 h1
              Right _ => Left (OutFault (FaultTypeError "dup expects 1 arg") h)
          OpDrop =>
            case nd.arg of
              ArgDrop dk =>
                case demandVals nodeBound fg nd.src env h of
                  Left f => Left (OutFault f h)
                  Right ([v], env1) =>
                    case dropVal dk v h of
                      Left f => Left (OutFault f h)
                      Right h1 => evalStmts fuel prog fg rest env1 h1
                  Right _ => Left (OutFault (FaultTypeError "drop expects 1 arg") h)
              _ => Left (OutFault (FaultTypeError "drop missing DropKind") h)
          OpIsUnique =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right ([v], env1) =>
                case isUniqueVal v h of
                  Left f => Left (OutFault f h)
                  Right b => evalStmts fuel prog fg rest (setVal uid (VBool b) env1) h
              Right _ => Left (OutFault (FaultTypeError "is_unique expects 1 arg") h)
          OpReset =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right ([v], env1) =>
                case resetCell v h of
                  Left f => Left (OutFault f h)
                  Right (tok, h1) => evalStmts fuel prog fg rest (setVal uid tok env1) h1
              Right _ => Left (OutFault (FaultTypeError "reset expects 1 sum arg") h)
          OpReuse =>
            case nd.arg of
              ArgReuse sid cid _ =>
                case demandVals nodeBound fg nd.src env h of
                  Left f => Left (OutFault f h)
                  Right (tok :: fs, env1) =>
                    case reuseCell tok sid cid fs h of
                      Left f => Left (OutFault f h)
                      Right (v, h1) => evalStmts fuel prog fg rest (setVal uid v env1) h1
                  Right ([], _) => Left (OutFault (FaultTypeError "reuse missing token") h)
              _ => Left (OutFault (FaultTypeError "reuse missing arg") h)
          OpFrameOp =>
            case nd.arg of
              ArgFrame fk n =>
                case demandVals nodeBound fg nd.src env h of
                  Left f => Left (OutFault f h)
                  Right (vs, env1) =>
                    case evalFrameOp fk n nd.ty vs h of
                      Left f => Left (OutFault f h)
                      Right (v, h1) => evalStmts fuel prog fg rest (setVal uid v env1) h1
              _ => Left (OutFault (FaultTypeError "frame_op missing arg") h)
          OpExtCall =>
            case nd.arg of
              ArgExtSym sid nm =>
                case demandVals nodeBound fg nd.src env h of
                  Left f => Left (OutFault f h)
                  Right (vs, env1) =>
                    case evalExt sid nm vs h of
                      Left f => Left (OutFault f h)
                      Right (Left code) =>
                        let hE = { traceRev := EvExit code :: h.traceRev } h
                        in Left (OutExited code hE)
                      Right (Right (v, h1)) => evalStmts fuel prog fg rest (setVal uid v env1) h1
              _ => Left (OutFault (FaultTypeError "ext_call missing arg") h)
          OpCall =>
            case nd.arg of
              ArgCall _ calleeNm =>
                case (lookupFnGraph calleeNm prog, demandVals nodeBound fg nd.src env h) of
                  (Nothing, _) => Left (OutFault (FaultMissingEntity ("fn @" ++ calleeNm)) h)
                  (_, Left f) => Left (OutFault f h)
                  (Just callee, Right (vs, env1)) =>
                    case evalRegion fuel prog callee callee.root vs [] h of
                      OutReturned v h1 => evalStmts fuel prog fg rest (setVal uid v env1) h1
                      other => Left other
              _ => Left (OutFault (FaultTypeError "call missing arg") h)
          op => case opRole op of
            RolePure => case demandVal nodeBound fg uid env h of
              Left f => Left (OutFault f h)
              Right (_, env1) => evalStmts fuel prog fg rest env1 h
            _ => Left (OutFault (FaultTypeError ("unhandled stmt op: " ++ show nd.op)) h)

  pruneEnvForRegion : FnGraph -> RegionId -> ValEnv -> ValEnv
  pruneEnvForRegion fg rid env =
    filter (\(u, _) => case lookupNode u fg.nodes of
                         Nothing => False
                         Just nd => not (dominates fg.regions rid nd.home)) env

  evalRegion : Nat -> List FnGraph -> FnGraph -> RegionId -> List Val -> ValEnv -> Heap -> EvalOutcome
  evalRegion Z _ _ _ _ _ h = OutFault FaultOutOfFuel h
  evalRegion (S fuel) prog fg rid argVals outerEnv h =
    case lookupRegion rid fg.regions of
      Nothing => OutFault (FaultMissingEntity ("r" ++ show rid)) h
      Just rn =>
        let cleanEnv = pruneEnvForRegion fg rid outerEnv
            env0 = bindParams rn.params argVals cleanEnv
        in case evalStmts fuel prog fg rn.stmts env0 h of
          Left early => early
          Right (env1, h1) => evalTerm fuel prog fg rn.term env1 h1

  evalTerm : Nat -> List FnGraph -> FnGraph -> UOpId -> ValEnv -> Heap -> EvalOutcome
  evalTerm Z _ _ _ _ h = OutFault FaultOutOfFuel h
  evalTerm (S fuel) prog fg tid env h =
    let nodeBound = S (length fg.nodes)
    in case lookupNode tid fg.nodes of
      Nothing => OutFault (FaultMissingEntity ("term v" ++ show tid)) h
      Just tn =>
        case tn.op of
          OpReturn =>
            case demandVals nodeBound fg tn.src env h of
              Left f => OutFault f h
              Right ([v], _) => OutReturned v h
              Right ([], _)  => OutReturned VUnit h
              Right _ => OutFault (FaultTypeError "return expects 0 or 1 val") h
          OpJump =>
            case tn.arg of
              ArgJump targetR =>
                case demandVals nodeBound fg tn.src env h of
                  Left f => OutFault f h
                  Right (vs, env1) => evalRegion fuel prog fg targetR vs env1 h
              _ => OutFault (FaultTypeError "jump missing target") h
          OpSwitch =>
            case tn.arg of
              ArgSwitch arms defR =>
                case demandVals nodeBound fg tn.src env h of
                  Left f => OutFault f h
                  Right ([VBits w s raw], env1) =>
                    let k = interpBits w s raw
                        target = fromMaybe defR (lookup k arms)
                    in evalRegion fuel prog fg target [] env1 h
                  Right ([VBool b], env1) =>
                    let k : Integer = if b then 1 else 0
                        target = fromMaybe defR (lookup k arms)
                    in evalRegion fuel prog fg target [] env1 h
                  Right ([VChar c], env1) =>
                    let k : Integer = cast (ord c)
                        target = fromMaybe defR (lookup k arms)
                    in evalRegion fuel prog fg target [] env1 h
                  Right _ => OutFault (FaultTypeError "switch expects int/bool/char") h
              _ => OutFault (FaultTypeError "switch missing arms") h
          OpTailCall =>
            case tn.arg of
              ArgCall _ calleeNm =>
                case (lookupFnGraph calleeNm prog, demandVals nodeBound fg tn.src env h) of
                  (Nothing, _) => OutFault (FaultMissingEntity ("fn @" ++ calleeNm)) h
                  (_, Left f) => OutFault f h
                  (Just callee, Right (vs, _)) =>
                    evalRegion fuel prog callee callee.root vs [] h
              _ => OutFault (FaultTypeError "tail_call missing arg") h
          OpCrash =>
            case tn.arg of
              ArgCrash cause loc =>
                let hC = { traceRev := EvCrash cause loc :: h.traceRev } h
                in OutCrashed cause loc hC
              _ => OutFault (FaultTypeError "crash missing arg") h
          OpUnreachable => OutFault (FaultTypeError "reached UNREACHABLE") h
          OpWait =>
            case tn.arg of
              ArgWait resR canR =>
                case demandVals nodeBound fg tn.src env h of
                  Left f => OutFault f h
                  Right ([VFuture (Just v)], env1) =>
                    evalRegion fuel prog fg resR [v] env1 ({ traceRev := EvWait True :: h.traceRev } h)
                  Right ([VFuture Nothing], env1) =>
                    evalRegion fuel prog fg canR [] env1 ({ traceRev := EvWait False :: h.traceRev } h)
                  Right _ => OutFault (FaultTypeError "wait expects future") h
              _ => OutFault (FaultTypeError "wait missing arg") h
          _ => OutFault (FaultTypeError ("non-term op: " ++ show tn.op)) h

||| Execute a flat arena function on the checked reference oracle.
public export
runFn : Nat -> List FnGraph -> FnGraph -> List Val -> Heap -> EvalOutcome
runFn fuel prog fg args h = evalRegion fuel prog fg fg.root args [] h

-- Independent Direct Evaluator on Intrinsically Typed `PureExpr` & `Region`
-- Never touches `Arena` or `ScopedTable`; serves as ground truth for lowering soundness!

public export
evalWhereVal : Val -> Val -> Val -> Either MachineFault Val
evalWhereVal (VBool b) vt vf = Right (if b then vt else vf)
evalWhereVal _ _ _           = Left (FaultTypeError "where condition not bool")

public export
evalExtPureVal : Nat -> String -> List Val -> Heap -> Either MachineFault Val
evalExtPureVal sid nm vs h =
  case evalExt sid nm vs h of
    Left f => Left f
    Right (Left _) => Left (FaultTypeError "pure ext exited")
    Right (Right (v, _)) => Right v

||| Direct pure evaluation over `PureExpr`. Its type signature proves pure
||| expressions are strictly read-only on `Heap` (zero heap mutation possible).
public export
evalPureTyped : PureExpr tenv ctx gctx t -> Env ctx Val -> Heap -> Either MachineFault Val
evalPureTyped (EConst c) _ _ = Right (constToVal c)
evalPureTyped (EAluUnary op v _) env _ = evalAlu op [lookupVar env v]
evalPureTyped (EAluBin op v1 v2 _) env _ = evalAlu op [lookupVar env v1, lookupVar env v2]
evalPureTyped (EAluDiv op _ v1 v2) env _ = evalAlu op [lookupVar env v1, lookupVar env v2]
evalPureTyped (ECast cop v resTy) env _ = evalCast cop resTy (lookupVar env v)
evalPureTyped (EWhere _ vc vt vf) env _ =
  evalWhereVal (lookupVar env vc) (lookupVar env vt) (lookupVar env vf)
evalPureTyped (EFieldVal _ _ fidx _ v) env h = evalFieldVal fidx (lookupVar env v) h
evalPureTyped (ETag v) env h = evalTagVal (lookupVar env v) h
evalPureTyped (EArrayIndex _ arr idxs) env h =
  evalArrayIndexVal (lookupVar env arr) (lookupVectVars env idxs) h
evalPureTyped (EArrayView _ arr _ off exts strs) env _ =
  evalArrayViewVal (lookupVar env arr) (lookupVar env off) (lookupVectVars env exts) (lookupVectVars env strs)
evalPureTyped (EExtPure sym args) env h =
  evalExtPureVal sym.symId sym.name (lookupAllVars env args) h

||| Total conversion from `AllVars` into a length-indexed `Env` (zero `Maybe`).
public export
allVarsToEnv : Env ctx Val -> AllVars ctx ts -> Env ts Val
allVarsToEnv _   NilV         = ENil
allVarsToEnv env (ConsV v vs) = ECons (lookupVar env v) (allVarsToEnv env vs)

public export
listToEnv : (ts : List Ty) -> List Val -> Either MachineFault (Env ts Val)
listToEnv [] [] = Right ENil
listToEnv (t :: ts) (v :: vs) = map (ECons v) (listToEnv ts vs)
listToEnv _ _ = Left (FaultTypeError "argument count mismatch in evalTyped")

mutual
  public export
  data JoinEnv : (0 tenv : TypeEnv) -> (0 sigs : List FnSig) -> (0 cenv : ClosEnv) -> (ph : Phase) ->
                 (joins : List (List Ty)) -> (retT : Ty) -> Type where
    JENil  : JoinEnv tenv sigs cenv ph [] retT
    JECons : {0 ps : List Ty} -> {0 oj, ol : List (List Ty)} -> {0 oc : List Ty} -> {0 og : GuardCtx} ->
             JoinEnv tenv sigs cenv ph oj retT ->
             LoopEnv tenv sigs cenv ph ol retT ->
             Env oc Val ->
             Region tenv sigs cenv ph oj ol (ps ++ oc) og retT ->
             JoinEnv tenv sigs cenv ph js retT ->
             JoinEnv tenv sigs cenv ph (ps :: js) retT

  public export
  data LoopEnv : (0 tenv : TypeEnv) -> (0 sigs : List FnSig) -> (0 cenv : ClosEnv) -> (ph : Phase) ->
                 (loops : List (List Ty)) -> (retT : Ty) -> Type where
    LENil  : LoopEnv tenv sigs cenv ph [] retT
    LECons : {0 ps : List Ty} -> {0 oj, ol : List (List Ty)} -> {0 oc : List Ty} -> {0 og : GuardCtx} ->
             JoinEnv tenv sigs cenv ph oj retT ->
             LoopEnv tenv sigs cenv ph ol retT ->
             Env oc Val ->
             Region tenv sigs cenv ph oj (ps :: ol) (ps ++ oc) og retT ->
             LoopEnv tenv sigs cenv ph ls retT ->
             LoopEnv tenv sigs cenv ph (ps :: ls) retT

evalBufTarget : Env ctx Val -> BufTarget ctx a -> (Val, Maybe Val)
evalBufTarget env (BufLArray b i)  = (lookupVar env b, Just (lookupVar env i))
evalBufTarget env (BufIOArray b i) = (lookupVar env b, Just (lookupVar env i))
evalBufTarget env (BufIORef r)     = (lookupVar env r, Nothing)
evalBufTarget env (BufBytes b i)   = (lookupVar env b, Just (lookupVar env i))

public export
data TypedClosure : (0 tenv : TypeEnv) -> (0 sigs : List FnSig) -> (0 cenv : ClosEnv) -> (ph : Phase) -> Type where
  MkTypedClosure : (argTys : List Ty) -> (capTys : List Ty) -> (resTy : Ty) ->
                   Region tenv sigs cenv ph [] [] (argTys ++ capTys) [] resTy ->
                   TypedClosure tenv sigs cenv ph

public export
data TypedMemo : (0 tenv : TypeEnv) -> (0 sigs : List FnSig) -> (0 cenv : ClosEnv) -> (ph : Phase) -> Type where
  MkTypedMemo : (capTys : List Ty) -> (resTy : Ty) ->
                Region tenv sigs cenv ph [] [] capTys [] resTy ->
                TypedMemo tenv sigs cenv ph

public export
record TypedStore (0 tenv : TypeEnv) (0 sigs : List FnSig) (0 cenv : ClosEnv) (ph : Phase) where
  constructor MkTypedStore
  nextBodyId : Nat
  closures   : List (Nat, TypedClosure tenv sigs cenv ph)
  memos      : List (Nat, TypedMemo tenv sigs cenv ph)

public export
emptyTypedStore : TypedStore tenv sigs cenv ph
emptyTypedStore = MkTypedStore 1 [] []

mutual
  evalJoinJump : Nat -> TypedStore tenv sigs cenv ph ->
                 JoinEnv tenv sigs cenv ph js retT -> JoinVar js ps -> Env ps Val -> Heap ->
                 (EvalOutcome, TypedStore tenv sigs cenv ph)
  evalJoinJump fuel st (JECons oj ol oc body _) JHere argEnv h =
    evalRegionTypedS fuel st oj ol (appendEnv argEnv oc) body h
  evalJoinJump fuel st (JECons _ _ _ _ rest) (JThere jv) argEnv h =
    evalJoinJump fuel st rest jv argEnv h

  evalLoopJump : Nat -> TypedStore tenv sigs cenv ph ->
                 LoopEnv tenv sigs cenv ph ls retT -> LoopVar ls ps -> Env ps Val -> Heap ->
                 (EvalOutcome, TypedStore tenv sigs cenv ph)
  evalLoopJump fuel st (LECons oj ol oc body rest) LHere argEnv h =
    evalRegionTypedS fuel st oj (LECons oj ol oc body ol) (appendEnv argEnv oc) body h
  evalLoopJump fuel st (LECons _ _ _ _ rest) (LThere lv) argEnv h =
    evalLoopJump fuel st rest lv argEnv h

  evalBuildTyped : Nat -> TypedStore tenv sigs cenv ph -> Nat -> Nat -> Env ctx Val ->
                   Region tenv sigs cenv ph [] [] (TInt W64 Signed :: ctx) bgctx elemTy ->
                   Heap -> List Val -> Either MachineFault (List Val, Heap, TypedStore tenv sigs cenv ph)
  evalBuildTyped Z _ _ _ _ _ _ _ = Left FaultOutOfFuel
  evalBuildTyped (S fuel) st cur n env body h accRev =
    if cur >= n then Right (reverse accRev, h, st)
    else case evalRegionTypedS fuel st JENil LENil (ECons (VBits W64 Signed (maskBits W64 (cast cur))) env) body h of
      (OutReturned v h1, st1) => evalBuildTyped fuel st1 (S cur) n env body h1 (v :: accRev)
      (OutFault f _, _) => Left f
      (OutCrashed c _ _, _) => Left (FaultTypeError ("crash in array_build: " ++ show c))
      (OutExited _ _, _) => Left (FaultTypeError "exit in array_build")

  evalRangeTyped : Nat -> TypedStore tenv sigs cenv ph -> Nat -> Nat -> Env ctx Val ->
                   Region tenv sigs cenv ph [] [] (TInt W64 Signed :: ctx) bgctx TUnit ->
                   Heap -> Either MachineFault (Heap, TypedStore tenv sigs cenv ph)
  evalRangeTyped Z _ _ _ _ _ _ = Left FaultOutOfFuel
  evalRangeTyped (S fuel) st cur n env body h =
    if cur >= n then Right (h, st)
    else case evalRegionTypedS fuel st JENil LENil (ECons (VBits W64 Signed (maskBits W64 (cast cur))) env) body h of
      (OutReturned _ h1, st1) => evalRangeTyped fuel st1 (S cur) n env body h1
      (OutFault f _, _) => Left f
      (OutCrashed c _ _, _) => Left (FaultTypeError ("crash in range: " ++ show c))
      (OutExited _ _, _) => Left (FaultTypeError "exit in range")

  evalReduceTyped : Nat -> TypedStore tenv sigs cenv ph -> AcOp -> Nat -> Nat -> Val -> Env ctx Val ->
                    Region tenv sigs cenv ph [] [] (TInt W64 Signed :: ctx) bgctx accTy ->
                    Heap -> Either MachineFault (Val, Heap, TypedStore tenv sigs cenv ph)
  evalReduceTyped Z _ _ _ _ _ _ _ _ = Left FaultOutOfFuel
  evalReduceTyped (S fuel) st acOp cur n acc env body h =
    if cur >= n then Right (acc, h, st)
    else case evalRegionTypedS fuel st JENil LENil (ECons (VBits W64 Signed (maskBits W64 (cast cur))) env) body h of
      (OutReturned v h1, st1) =>
        case evalAcOp acOp acc v of
          Left f => Left f
          Right acc' => evalReduceTyped fuel st1 acOp (S cur) n acc' env body h1
      (OutFault f _, _) => Left f
      (OutCrashed c _ _, _) => Left (FaultTypeError ("crash in reduce: " ++ show c))
      (OutExited _ _, _) => Left (FaultTypeError "exit in reduce")

  public export
  evalRegionTypedS : Nat -> TypedStore tenv sigs cenv ph ->
                     JoinEnv tenv sigs cenv ph joins retT ->
                     LoopEnv tenv sigs cenv ph loops retT ->
                     Env ctx Val ->
                     Region tenv sigs cenv ph joins loops ctx gctx retT ->
                     Heap -> (EvalOutcome, TypedStore tenv sigs cenv ph)
  evalRegionTypedS Z st _ _ _ _ h = (OutFault FaultOutOfFuel h, st)
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SPure e k) h =
    case evalPureTyped e vEnv h of
      Left f  => (OutFault f h, st)
      Right v => evalRegionTypedS fuel st jEnv lEnv (ECons v vEnv) k h
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SGuard g cause loc _ _ v extras body) h =
    let vs = lookupVar vEnv v :: lookupAllVars vEnv extras
    in case checkGuardVal g vs of
      Left f => (OutFault f h, st)
      Right True => evalRegionTypedS fuel st jEnv lEnv (ECons (lookupVar vEnv v) vEnv) body h
      Right False =>
        let hC = { traceRev := EvCrash cause loc :: h.traceRev } h
        in (OutCrashed cause loc hC, st)
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SJoin _ jBody cont) h =
    evalRegionTypedS fuel st (JECons jEnv lEnv vEnv jBody jEnv) lEnv vEnv cont h
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SLoop _ inits body) h =
    let argEnv = allVarsToEnv vEnv inits
        lEnv'  = LECons jEnv lEnv vEnv body lEnv
    in evalRegionTypedS fuel st jEnv lEnv' (appendEnv argEnv vEnv) body h
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SExtCall sym args k) h =
    case evalExt sym.symId sym.name (lookupAllVars vEnv args) h of
      Left f => (OutFault f h, st)
      Right (Left code) => (OutExited code ({ traceRev := EvExit code :: h.traceRev } h), st)
      Right (Right (v, h1)) => evalRegionTypedS fuel st jEnv lEnv (ECons v vEnv) k h1
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SCon sid cid _ finits k) h =
    let inits = lookupFieldInits vEnv finits
        hmask = holeMaskOf finits
        (fields, h1) = expandConFields hmask 0 inits h
        (a, h2) = allocCell sid cid fields h1
    in evalRegionTypedS fuel st jEnv lEnv (ECons (VCell a) vEnv) k h2
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SHoleRoot _ k) h =
    let (ha, h1) = allocHole h
    in evalRegionTypedS fuel st jEnv lEnv (ECons (VHole ha) vEnv) k h1
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SHoleField _ _ fidx _ cell k) h =
    case lookupVar vEnv cell of
      VCell a =>
        case lookup a h.cells of
          Just (CellLive _ _ _ fs) =>
            case listGet fidx fs of
              Just (VHole ha) => evalRegionTypedS fuel st jEnv lEnv (ECons (VHole ha) vEnv) k h
              _ => (OutFault (FaultTypeError "hole.field not a hole") h, st)
          _ => (OutFault (FaultUseAfterFree a) h, st)
      _ => (OutFault (FaultTypeError "hole.field expects cell") h, st)
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SHoleFill hp val k) h =
    case lookupVar vEnv hp of
      VHole ha =>
        case fillHole ha (lookupVar vEnv val) h of
          Left f => (OutFault f h, st)
          Right h1 => evalRegionTypedS fuel st jEnv lEnv vEnv k h1
      _ => (OutFault (FaultTypeError "hole.fill expects hole") h, st)
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SHoleTake _ hp k) h =
    case lookupVar vEnv hp of
      VHole ha =>
        case takeHole ha h of
          Left f => (OutFault f h, st)
          Right (v, h1) => evalRegionTypedS fuel st jEnv lEnv (ECons v vEnv) k h1
      _ => (OutFault (FaultTypeError "hole.take expects hole") h, st)
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SLambda _ capTys argTys resTy caps body k) h =
    let lamId = st.nextBodyId
        st1 = { nextBodyId := S lamId
              , closures := (lamId, MkTypedClosure argTys capTys resTy body) :: st.closures
              } st
        capVals = lookupAllVars vEnv caps
    in evalRegionTypedS fuel st1 jEnv lEnv (ECons (VClosure lamId capVals) vEnv) k h
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SApply closV _ _ args k) h =
    case lookupVar vEnv closV of
      VClosure lamId caps =>
        case lookup lamId st.closures of
          Nothing => (OutFault (FaultMissingEntity ("clos@" ++ show lamId)) h, st)
          Just (MkTypedClosure argTys capTys _ body) =>
            case listToEnv (argTys ++ capTys) (lookupAllVars vEnv args ++ caps) of
              Left f => (OutFault f h, st)
              Right envBody =>
                case evalRegionTypedS fuel st JENil LENil envBody body h of
                  (OutReturned v h1, st1) => evalRegionTypedS fuel st1 jEnv lEnv (ECons v vEnv) k h1
                  other => other
      _ => (OutFault (FaultTypeError "apply expects closure") h, st)
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SMemoDelay resTy _ capTys caps body k) h =
    let mid = st.nextBodyId
        st1 = { nextBodyId := S mid
              , memos := (mid, MkTypedMemo capTys resTy body) :: st.memos
              } st
        a = h.nextAddr
        h1 = { nextAddr := S a
             , memos := (a, MemoUneval mid (lookupAllVars vEnv caps)) :: h.memos
             , liveAllocCount := S h.liveAllocCount
             , allocsMade := S h.allocsMade
             } h
    in evalRegionTypedS fuel st1 jEnv lEnv (ECons (VMemo a) vEnv) k h1
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SMemoForce mode _ thunkV k) h =
    case lookupVar vEnv thunkV of
      VMemo a =>
        case lookup a h.memos of
          Nothing => (OutFault (FaultMissingEntity ("memo@" ++ show a)) h, st)
          Just MemoDead => (OutFault (FaultUseAfterFree a) h, st)
          Just MemoEvaluating =>
            let loc = MkLoc "<memo>" 0 0
                hC = { traceRev := EvCrash CrashSuspensionForcedItself loc :: h.traceRev } h
            in (OutCrashed CrashSuspensionForcedItself loc hC, st)
          Just (MemoForced v) =>
            let h1 = case mode of
                  MemoShared => h
                  MemoConsume => { memos := setAssoc a MemoDead h.memos
                                 , liveAllocCount := minus h.liveAllocCount 1
                                 } h
            in evalRegionTypedS fuel st jEnv lEnv (ECons v vEnv) k h1
          Just (MemoUneval mid caps) =>
            case lookup mid st.memos of
              Nothing => (OutFault (FaultMissingEntity ("memoBody@" ++ show mid)) h, st)
              Just (MkTypedMemo capTys _ body) =>
                case listToEnv capTys caps of
                  Left f => (OutFault f h, st)
                  Right envBody =>
                    let hBlack = { memos := setAssoc a MemoEvaluating h.memos } h
                    in case evalRegionTypedS fuel st JENil LENil envBody body hBlack of
                      (OutReturned v h2, st1) =>
                        let h3 = case mode of
                              MemoShared => { memos := setAssoc a (MemoForced v) h2.memos } h2
                              MemoConsume => { memos := setAssoc a MemoDead h2.memos
                                             , liveAllocCount := minus h2.liveAllocCount 1
                                             } h2
                        in evalRegionTypedS fuel st1 jEnv lEnv (ECons v vEnv) k h3
                      other => other
      _ => (OutFault (FaultTypeError "memo_force expects memo") h, st)
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SArrayBuild (S Z) _ [extV] body k) h =
    case lookupVar vEnv extV of
      VBits W64 Signed n =>
        let sn = toSigned W64 n
        in if sn <= 0 then
             let (a, h1) = allocArray [] h
             in evalRegionTypedS fuel st jEnv lEnv (ECons (VArray a) vEnv) k h1
           else case evalBuildTyped fuel st 0 (cast sn) vEnv body h [] of
             Left f => (OutFault f h, st)
             Right (elems, h1, st1) =>
               let (a, h2) = allocArray elems h1
               in evalRegionTypedS fuel st1 jEnv lEnv (ECons (VArray a) vEnv) k h2
      _ => (OutFault (FaultTypeError "array_build expects i64") h, st)
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SRange _ extV body k) h =
    case lookupVar vEnv extV of
      VBits W64 Signed n =>
        let sn = toSigned W64 n
        in if sn <= 0 then evalRegionTypedS fuel st jEnv lEnv vEnv k h
           else case evalRangeTyped fuel st 0 (cast sn) vEnv body h of
             Left f => (OutFault f h, st)
             Right (h1, st1) => evalRegionTypedS fuel st1 jEnv lEnv vEnv k h1
      _ => (OutFault (FaultTypeError "range expects i64") h, st)
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SReduce step _ extV initV body k) h =
    case lookupVar vEnv extV of
      VBits W64 Signed n =>
        let sn = toSigned W64 n
            iv = lookupVar vEnv initV
        in if sn <= 0 then evalRegionTypedS fuel st jEnv lEnv (ECons iv vEnv) k h
           else case evalReduceTyped fuel st step.operation 0 (cast sn) iv vEnv body h of
             Left f => (OutFault f h, st)
             Right (resV, h1, st1) => evalRegionTypedS fuel st1 jEnv lEnv (ECons resV vEnv) k h1
      _ => (OutFault (FaultTypeError "reduce expects i64") h, st)
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SBarrier _ k) h =
    evalRegionTypedS fuel st jEnv lEnv vEnv k h
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SAlloc _ cntV _ k) h =
    case lookupVar vEnv cntV of
      VBits W64 Signed n =>
        let sn = toSigned W64 n
            (a, h1) = allocArray (if sn <= 0 then [] else replicate (cast sn) (VBits W64 Signed 0)) h
        in evalRegionTypedS fuel st jEnv lEnv (ECons (VArray a) vEnv) k h1
      _ => (OutFault (FaultTypeError "alloc expects i64") h, st)
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SLoad _ _ tgt k) h =
    case evalBufTarget vEnv tgt of
      (VArray a, Just (VBits W64 Signed idx)) =>
        let si = toSigned W64 idx
        in case lookup a h.arrays of
          Just (ArrLive _ slots) =>
            if si < 0 then (OutFault (FaultOutOfBounds a si) h, st)
            else case listGet (cast si) slots of
              Just (SlotVal v) => evalRegionTypedS fuel st jEnv lEnv (ECons v vEnv) k h
              Just SlotVacated => (OutFault (FaultVacatedSlotRead a (cast si)) h, st)
              Nothing => (OutFault (FaultOutOfBounds a si) h, st)
          _ => (OutFault (FaultUseAfterFree a) h, st)
      (VArray a, Nothing) =>
        case lookup a h.arrays of
          Just (ArrLive _ (SlotVal v :: _)) => evalRegionTypedS fuel st jEnv lEnv (ECons v vEnv) k h
          _ => (OutFault (FaultUseAfterFree a) h, st)
      _ => (OutFault (FaultTypeError "load target mismatch") h, st)
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SStore _ tgt valV k) h =
    let val = lookupVar vEnv valV
    in case evalBufTarget vEnv tgt of
      (VArray a, Just (VBits W64 Signed idx)) =>
        let si = toSigned W64 idx
        in case lookup a h.arrays of
          Just (ArrLive rc slots) =>
            if si < 0 then (OutFault (FaultOutOfBounds a si) h, st)
            else case listSet (cast si) (SlotVal val) slots of
              Nothing => (OutFault (FaultOutOfBounds a si) h, st)
              Just slots' => evalRegionTypedS fuel st jEnv lEnv vEnv k ({ arrays := setAssoc a (ArrLive rc slots') h.arrays } h)
          _ => (OutFault (FaultUseAfterFree a) h, st)
      (VArray a, Nothing) =>
        case lookup a h.arrays of
          Just (ArrLive rc (_ :: ss)) =>
            evalRegionTypedS fuel st jEnv lEnv vEnv k ({ arrays := setAssoc a (ArrLive rc (SlotVal val :: ss)) h.arrays } h)
          _ => (OutFault (FaultUseAfterFree a) h, st)
      _ => (OutFault (FaultTypeError "store target mismatch") h, st)
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SExchange _ _ _ bufV idxV valV k) h =
    case (lookupVar vEnv bufV, lookupVar vEnv idxV) of
      (VArray a, VBits W64 Signed idx) =>
        let si = toSigned W64 idx
        in if si < 0 then (OutFault (FaultOutOfBounds a si) h, st)
           else case exchangeSlot h a (cast si) (lookupVar vEnv valV) of
             Left f => (OutFault f h, st)
             Right (oldV, h1) => evalRegionTypedS fuel st jEnv lEnv (ECons oldV vEnv) k h1
      _ => (OutFault (FaultTypeError "exchange expects (larr, i64)") h, st)
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SArrayUpdate _ bufV idxV upd k) h =
    case (lookupVar vEnv bufV, lookupVar vEnv idxV) of
      (VArray a, VBits W64 Signed idx) =>
        let si = toSigned W64 idx
        in if si < 0 then (OutFault (FaultOutOfBounds a si) h, st)
           else case vacateSlot h a (cast si) of
             Left f => (OutFault f h, st)
             Right (oldElem, hVac) =>
               case evalRegionTypedS fuel st JENil LENil (ECons oldElem ENil) upd hVac of
                 (OutReturned newElem hAfter, st1) =>
                   case refillSlot hAfter a (cast si) newElem of
                     Left f => (OutFault f hAfter, st1)
                     Right hRefilled => evalRegionTypedS fuel st1 jEnv lEnv vEnv k hRefilled
                 other => other
      _ => (OutFault (FaultTypeError "array_update expects (larr, i64)") h, st)
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SShuffle _ _ valV _ k) h =
    evalRegionTypedS fuel st jEnv lEnv (ECons (lookupVar vEnv valV) vEnv) k h
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SAsyncCopy _ _ _ _ k) h =
    evalRegionTypedS fuel st jEnv lEnv (ECons (VFuture (Just VUnit)) vEnv) k h
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SDup v k) h =
    case dupVal (lookupVar vEnv v) h of
      Left f => (OutFault f h, st)
      Right h1 => evalRegionTypedS fuel st jEnv lEnv vEnv k h1
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SDrop dk v k) h =
    case dropVal dk (lookupVar vEnv v) h of
      Left f => (OutFault f h, st)
      Right h1 => evalRegionTypedS fuel st jEnv lEnv vEnv k h1
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SIsUnique v k) h =
    case isUniqueVal (lookupVar vEnv v) h of
      Left f => (OutFault f h, st)
      Right b => evalRegionTypedS fuel st jEnv lEnv (ECons (VBool b) vEnv) k h
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SReset cellV k) h =
    case resetCell (lookupVar vEnv cellV) h of
      Left f => (OutFault f h, st)
      Right (tok, h1) => evalRegionTypedS fuel st jEnv lEnv (ECons tok vEnv) k h1
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SReuse tokV sid cid _ _ fs k) h =
    case reuseCell (lookupVar vEnv tokV) sid cid (lookupAllVars vEnv fs) h of
      Left f => (OutFault f h, st)
      Right (v, h1) => evalRegionTypedS fuel st jEnv lEnv (ECons v vEnv) k h1
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (SFrameOp fk n _ ty args k) h =
    case evalFrameOp fk n ty (lookupAllVars vEnv args) h of
      Left f => (OutFault f h, st)
      Right (v, h1) => evalRegionTypedS fuel st jEnv lEnv (ECons v vEnv) k h1
  evalRegionTypedS (S _) st _ _ vEnv (TReturn v) h = (OutReturned (lookupVar vEnv v) h, st)
  evalRegionTypedS (S fuel) st jEnv _ vEnv (TJumpJoin jv args) h =
    evalJoinJump fuel st jEnv jv (allVarsToEnv vEnv args) h
  evalRegionTypedS (S fuel) st _ lEnv vEnv (TJumpLoop lv args) h =
    evalLoopJump fuel st lEnv lv (allVarsToEnv vEnv args) h
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (TSwitch scrut arms defArm) h =
    case lookupVar vEnv scrut of
      VBits w s raw =>
        let k = interpBits w s raw
            arm = fromMaybe defArm (lookup k arms)
        in evalRegionTypedS fuel st jEnv lEnv vEnv arm h
      VBool b =>
        let k : Integer = if b then 1 else 0
            arm = fromMaybe defArm (lookup k arms)
        in evalRegionTypedS fuel st jEnv lEnv vEnv arm h
      VChar c =>
        let k : Integer = cast (ord c)
            arm = fromMaybe defArm (lookup k arms)
        in evalRegionTypedS fuel st jEnv lEnv vEnv arm h
      _ => (OutFault (FaultTypeError "switch expects int/bool/char") h, st)
  evalRegionTypedS (S _) st _ _ _ (TCrash cause loc _) h =
    (OutCrashed cause loc ({ traceRev := EvCrash cause loc :: h.traceRev } h), st)
  evalRegionTypedS (S _) st _ _ _ (TUnreachable _) h =
    (OutFault (FaultTypeError "reached UNREACHABLE") h, st)
  evalRegionTypedS (S fuel) st jEnv lEnv vEnv (TWait _ futV resR canR) h =
    case lookupVar vEnv futV of
      VFuture (Just v) =>
        evalRegionTypedS fuel st jEnv lEnv (ECons v vEnv) resR ({ traceRev := EvWait True :: h.traceRev } h)
      VFuture Nothing =>
        evalRegionTypedS fuel st jEnv lEnv vEnv canR ({ traceRev := EvWait False :: h.traceRev } h)
      _ => (OutFault (FaultTypeError "wait expects future") h, st)
  evalRegionTypedS (S _) st _ _ _ _ h =
    (OutFault (FaultTypeError "evalRegionTyped standalone op requires module runner") h, st)

||| Direct total evaluation of intrinsically typed `Region` (independent of `Arena`).
public export
evalRegionTyped : Nat ->
                  JoinEnv tenv sigs cenv ph joins retT ->
                  LoopEnv tenv sigs cenv ph loops retT ->
                  Env ctx Val ->
                  Region tenv sigs cenv ph joins loops ctx gctx retT ->
                  Heap -> EvalOutcome
evalRegionTyped fuel jEnv lEnv vEnv body h =
  Builtin.fst (evalRegionTypedS fuel emptyTypedStore jEnv lEnv vEnv body h)

||| Run an intrinsically typed function directly (independent of `Arena` lowering).
public export
runTypedFn : Nat -> TypedFn tenv sigs cenv ph -> List Val -> Heap -> EvalOutcome
runTypedFn fuel fn args h =
  case listToEnv (map Builtin.fst fn.params) args of
    Left f => OutFault f h
    Right env0 => evalRegionTyped fuel JENil LENil env0 fn.body h

