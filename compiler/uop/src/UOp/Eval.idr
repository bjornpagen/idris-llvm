-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Executable semantics for typed and decoded functions.
|||
||| Models the checked runtime contract directly:
||| - Exact fixed-width arithmetic (`UOp.Bits`) and bit-preserving scalar storage.
||| - Exact live reference counts, dead tombstones, UAF / double-free / bad-free /
|||   unshare-on-unique / premature-hole-read / double-hole-fill / blackhole-memo /
|||   frame-underflow / leak detection.
||| - Zero magic fuel on terminating operations (`dropVal` bounded by live heap
|||   cardinality; `demandVal` bounded by node count).
||| - Observable event trace (`EvStdout`, `EvExit`, `EvCrash`).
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

-- Backing identity is independent of a borrowed coordinate system.
-- Each stride belongs to one extent. A rank-zero array has no axes.
public export
data ArrayLayout = LinearStorage | Strided Integer (List (Integer, Integer))

public export
Eq ArrayLayout where
  LinearStorage == LinearStorage = True
  Strided x xs == Strided y ys = x == y && xs == ys
  _ == _ = False

||| Runtime values in the checked reference machine. No floating `VUnset` exists.
public export
data Val : Type where
  VUnit    : Val
  VBool    : Bool -> Val
  VBits    : Width -> Signedness -> Integer -> Val
  VF64     : Bits64 -> Val
  VF32     : Bits32 -> Val
  VF16     : Bits16 -> Val
  VBF16    : Bits16 -> Val
  VChar    : Char -> Val
  VBig     : Integer -> Val
  VStr     : String -> Val
  VBuilder : String -> Val
  VAtom    : (sumId : Nat) -> (ctorId : Nat) -> Val
  VCell    : Addr -> Val
  VArray   : Addr -> ArrayLayout -> Val
  VCaf     : Addr -> Val
  VHole    : Addr -> Val
  VMemo    : Addr -> Val
  VClosure : RegionId -> List Val -> Val
  VToken   : Maybe Addr -> Val

public export
eqVal : Val -> Val -> Bool
eqValList : List Val -> List Val -> Bool

eqVal VUnit VUnit = True
eqVal (VBool a) (VBool b) = a == b
eqVal (VBits w1 s1 a) (VBits w2 s2 b) = w1 == w2 && s1 == s2 && maskBits w1 a == maskBits w2 b
eqVal (VF64 a) (VF64 b) = eqF64Bits a b
eqVal (VF32 a) (VF32 b) = a == b
eqVal (VF16 a) (VF16 b) = a == b
eqVal (VBF16 a) (VBF16 b) = a == b
eqVal (VChar a) (VChar b) = a == b
eqVal (VBig a) (VBig b) = a == b
eqVal (VStr a) (VStr b) = a == b
eqVal (VBuilder a) (VBuilder b) = a == b
eqVal (VAtom s1 c1) (VAtom s2 c2) = s1 == s2 && c1 == c2
eqVal (VCell a) (VCell b) = a == b
eqVal (VCaf a) (VCaf b) = a == b
eqVal (VArray a x) (VArray b y) = a == b && x == y
eqVal (VHole a) (VHole b) = a == b
eqVal (VMemo a) (VMemo b) = a == b
eqVal (VClosure r1 c1) (VClosure r2 c2) = r1 == r2 && eqValList c1 c2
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
  show (VBits w s n) = show s ++ show w ++ "#" ++ show (interpBits w s n)
  show (VF64 b) = "f64@0x" ++ show b
  show (VF32 b) = "f32@0x" ++ show b
  show (VF16 b) = "f16@0x" ++ show b
  show (VBF16 b) = "bf16@0x" ++ show b
  show (VChar c) = show c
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
  show (VClosure r _) = "clos@r" ++ show r
  show (VToken Nothing) = "tok(null)"
  show (VToken (Just a)) = "tok(@" ++ show a ++ ")"

||| Observable eager-semantics trace event.
public export
data Event
  = EvStdout String
  | EvExit Int
  | EvCrash CrashCause Loc (Maybe String)

public export
Eq Event where
  EvStdout a == EvStdout b = a == b
  EvExit a == EvExit b = a == b
  EvCrash c1 l1 m1 == EvCrash c2 l2 m2 = c1 == c2 && l1 == l2 && m1 == m2
  _ == _ = False

public export
Show Event where
  show (EvStdout s) = "stdout(" ++ show s ++ ")"
  show (EvExit c) = "exit(" ++ show c ++ ")"
  show (EvCrash c l payload) =
    "crash(" ++ show c ++ "@" ++ show l ++ maybe "" ((", " ++) . show) payload ++ ")"

||| Cell state in the checked heap.
public export
data CellState : Type where
  CellLive   : (rc : Nat) -> (sumId : Nat) -> (ctorId : Nat) -> (fields : List Val) -> CellState
  CellStatic : (sumId : Nat) -> (ctorId : Nat) -> (fields : List Val) -> CellState
  CellToken  : (sumId : Nat) -> (ctorId : Nat) -> (fields : List Val) -> CellState
  CellDead   : CellState

||| An unwritten slot or one borrowed by ARRAY_UPDATE cannot be read or dropped.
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

||| A region number belongs to the creator, even when the memo escapes.
public export
data MemoPayload
  = MemoUneval FnGraph RegionId (List Val)
  | MemoEvaluating
  | MemoForced Val

public export
data MemoState = MemoLive Nat MemoPayload | MemoDead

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
  cafs           : List ((Nat, Nat), Addr)
  frames         : List EvalFrame
  traceRev       : List Event
  liveAllocCount : Nat
  allocsMade     : Nat
  rcOpsCount     : Nat

public export
emptyHeap : Heap
emptyHeap = MkHeap 1 [] [] [] [] [] [] [] 0 0 0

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

-- Atoms have no payload, including when the target keeps a static tag
-- header. Other closed constants get an address but no dynamic credit.
construct : Formation -> Nat -> Nat -> List Val -> Heap -> (Val, Heap)
construct _ sid cid [] h = (VAtom sid cid, h)
construct kind sid cid fs h =
  if kind == StaticCell
     then let a = h.nextAddr
          in (VCell a, { nextAddr := S a, cells := (a, CellStatic sid cid fs) :: h.cells } h)
     else let (a, h1) = allocCell sid cid fs h in (VCell a, h1)

-- A CAF is a permanent root. Only its contents participate in ownership
-- transfer. Re-entering the same initializer never resets a cached value.
activateCaf : Nat -> Nat -> Heap -> (Val, Heap)
activateCaf sid cid h = case lookup (sid, cid) h.cafs of
  Just a => (VCaf a, h)
  Nothing =>
    let a = h.nextAddr
        slot = ArrLive 1 [SlotVal (VAtom sid cid)]
    in (VCaf a, { nextAddr := S a, cafs := ((sid, cid), a) :: h.cafs,
                  arrays := (a, slot) :: h.arrays } h)

allocSlots : List ArraySlot -> Heap -> (Addr, Heap)
allocSlots slots h =
  let a = h.nextAddr
      h' = { nextAddr := S a
           , arrays := (a, ArrLive 1 slots) :: h.arrays
           , liveAllocCount := S h.liveAllocCount
           , allocsMade := S h.allocsMade
           } h
  in (a, h')

public export
allocArray : List Val -> Heap -> (Addr, Heap)
allocArray elems = allocSlots (map SlotVal elems)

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

liveMemo : Addr -> Heap -> Either MachineFault (Nat, MemoPayload)
liveMemo a h = case lookup a h.memos of
  Nothing => Left (FaultMissingEntity ("memo@" ++ show a))
  Just MemoDead => Left (FaultUseAfterFree a)
  Just (MemoLive Z _) => Left (FaultBadFreeCount a 0)
  Just (MemoLive rc payload) => Right (rc, payload)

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
dupVal (VArray a _) h =
  case lookup a h.arrays of
    Nothing => Left (FaultMissingEntity ("arr@" ++ show a))
    Just ArrDead => Left (FaultUseAfterFree a)
    Just (ArrLive rc slots) =>
      Right ({ arrays := setAssoc a (ArrLive (S rc) slots) h.arrays
             , rcOpsCount := S h.rcOpsCount
             } h)
dupVal (VMemo a) h = do
  (rc, payload) <- liveMemo a h
  Right ({ memos := setAssoc a (MemoLive (S rc) payload) h.memos
         , rcOpsCount := S h.rcOpsCount } h)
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
isUniqueVal (VArray a _) h =
  case lookup a h.arrays of
    Nothing => Left (FaultMissingEntity ("arr@" ++ show a))
    Just ArrDead => Left (FaultUseAfterFree a)
    Just (ArrLive rc _) => Right (rc == 1)
isUniqueVal (VMemo a) h = map ((== 1) . fst) (liveMemo a h)
isUniqueVal _ _ = Right False

||| Detach the storage. Only a non-null token carries a payload for
||| the instruction to release or transfer to its established projections.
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
dropValBounded (S bound) DropFull (VArray a _) h =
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
dropValBounded (S bound) kind (VMemo a) h =
  case lookup a h.memos of
    Nothing => Left (FaultMissingEntity ("memo@" ++ show a))
    Just MemoDead => Left (FaultDoubleFree a)
    Just (MemoLive Z _) => Left (FaultBadFreeCount a 0)
    Just (MemoLive 1 payload) => do
      when (kind == DropUnshare) (Left (FaultUnshareOnUnique a))
      let released = { memos := setAssoc a MemoDead h.memos
                     , liveAllocCount := minus h.liveAllocCount 1
                     , rcOpsCount := S h.rcOpsCount } h
      case payload of
        MemoUneval _ _ caps => dropListBounded bound caps released
        MemoForced v => dropValBounded bound DropFull v released
        MemoEvaluating => Right released
    Just (MemoLive (S (S k)) payload) => do
      when (kind == DropUniqueDeep) (Left (FaultBadFreeCount a (S (S k))))
      Right ({ memos := setAssoc a (MemoLive (S k) payload) h.memos
             , rcOpsCount := S h.rcOpsCount } h)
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

-- Only the storage is held. Its old bytes are available for skipped
-- writes but never carry another credit for the children.
tokenPayload : Addr -> Heap -> Either MachineFault (Nat, Nat, List Val)
tokenPayload a h = case lookup a h.cells of
  Just (CellToken s c fs) => Right (s, c, fs)
  _ => Left (FaultUseAfterFree a)

evalReset : ResetMode -> List Val -> Heap -> Either MachineFault (Val, Heap)
evalReset ReleaseFields [v] h = do
  (tok, held) <- resetCell v h
  case tok of
    VToken (Just a) => do
      (_, _, fs) <- tokenPayload a held
      map (tok,) (dropListBounded (heapBound held) fs held)
    _ => Right (tok, held)
-- The ownership checker proves slot coverage and provenance, including
-- projections passed through frames. All were demanded before detaching.
evalReset (TakeFields sid cid) (v :: _) h = do
  (tok@(VToken (Just a)), held) <- resetCell v h
    | _ => Left (FaultTypeError "take_fields requires a unique cell")
  (s, c, _) <- tokenPayload a held
  unless (sid == s && cid == c) (Left (FaultTypeError "take_fields constructor mismatch"))
  Right (tok, held)
evalReset _ _ _ = Left (FaultTypeError "invalid reset operands")

evalReuse : Nat -> Nat -> ReusePlan -> Val -> List Val -> Heap -> Either MachineFault (Val, Heap)
evalReuse sid cid plan tok fs h = do
  let mask = reuseMask plan
  fields : List Val <- case tok of
    VToken Nothing => do
      when (needsToken plan) (Left (FaultTypeError "reuse requires a held token"))
      Right fs
    VToken (Just a) => do
      (s, c, old) <- tokenPayload a h
      when (mask /= 0 || keepsTag plan) $
        unless (s == sid && c == cid && length old == length fs)
          (Left (FaultTypeError "reuse constructor mismatch"))
      merge mask old fs
    _ => Left (FaultTypeError "reuse expects VToken")
  case fields of
    [] => map (VAtom sid cid,) (dropVal DropMaybeToken tok h)
    _ => reuseCell tok sid cid fields h
  where
    merge : Bits64 -> List Val -> List Val -> Either MachineFault (List Val)
    merge 0 _ xs = Right xs
    merge bits (prev :: old) (v :: vs) =
      map ((if (bits .&. 1) == 0 then v else prev) ::) (merge (shiftR bits 1) old vs)
    merge _ _ _ = Left (FaultTypeError "reuse mask outside fields")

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

switchValue : Val -> Maybe Integer
switchValue (VBits w s raw) = switchKey (CBits w s raw)
switchValue (VBool b) = switchKey (CBool b)
switchValue (VChar c) = switchKey (CChar c)
switchValue _ = Nothing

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

-- Storage moves the exact payload, including signed zeros and NaN bits.
scalarStorage : Ty -> Maybe (Nat, Integer -> Val)
scalarStorage (TInt w s) = Just (widthBits w `div` 8, VBits w s . maskBits w)
scalarStorage TBool = Just (1, \x => VBool (x `mod` 2 == 1))
scalarStorage TF64 = Just (floatKindBytes F64, VF64 . cast)
scalarStorage TF32 = Just (floatKindBytes F32, VF32 . cast)
scalarStorage TF16 = Just (floatKindBytes F16, VF16 . cast)
scalarStorage TBF16 = Just (floatKindBytes BF16, VBF16 . cast)
scalarStorage _ = Nothing

scalarBits : Val -> Maybe (Ty, Integer)
scalarBits (VBits w s x) = Just (TInt w s, maskBits w x)
scalarBits (VBool b) = Just (TBool, if b then 1 else 0)
scalarBits (VF64 x) = Just (TF64, cast x)
scalarBits (VF32 x) = Just (TF32, cast x)
scalarBits (VF16 x) = Just (TF16, cast x)
scalarBits (VBF16 x) = Just (TBF16, cast x)
scalarBits _ = Nothing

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
evalCast CastBitcast TChar (VBits W32 Unsigned a) = Right (VChar (chr (cast (maskBits W32 a))))
evalCast CastBitcast (TInt W32 Unsigned) (VChar c) = Right (VBits W32 Unsigned (maskBits W32 (cast (ord c))))
evalCast CastBitcast dst v = case (scalarBits v, scalarStorage dst) of
  (Just (src, raw), Just (_, decode)) =>
    if canBitcastBool src dst then Right (decode raw)
    else Left (FaultTypeError "bitcast width mismatch")
  _ => Left (FaultTypeError "invalid scalar bitcast")
evalCast CastNumWiden TBig (VBits w s a) = Right (VBig (interpBits w s a))
evalCast CastNumNarrow (TInt w s) (VBig n) = Right (VBits w s (maskBits w n))
evalCast cop (TInt w s) (VF64 bits) =
  if castNeedsFinite cop && castTypesOk cop TF64 (TInt w s)
    then case finiteF64ToBits w bits of
      Just raw => Right (VBits w s raw)
      Nothing => Left (FaultTypeError "nonfinite integer conversion")
    else Left (FaultTypeError ("invalid cast: " ++ show cop))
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
checkGuardVal GuardHoldsString [VArray a LinearStorage, VBits W64 Signed off, VBits W64 Signed len] =
  Right (a /= 0 && toSigned W64 off >= 0 && toSigned W64 len >= 0)
checkGuardVal GuardDistinctBuf [VArray a LinearStorage, VArray b LinearStorage] = Right (a /= b)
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

reportCrash : CrashPayload Val -> Loc -> Heap -> EvalOutcome
reportCrash payload loc h = case payload of
  BareCrash cause => report cause Nothing
  UserMessage (VStr msg) => report CrashUserMessage (Just msg)
  ExitStatus (VBits W64 Signed n) => report CrashExitStatusOutOfRange (Just (show (toSigned W64 n)))
  _ => OutFault (FaultTypeError "invalid crash operand") h
  where
    report : CrashCause -> Maybe String -> EvalOutcome
    report cause msg = OutCrashed cause loc ({ traceRev := EvCrash cause loc msg :: h.traceRev } h)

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

evalExt : External -> List Val -> Heap -> Either MachineFault (Either Int (Val, Heap))
evalExt (BuiltinCall s) vs h = evalExtSym s vs h
evalExt (RustCall key) _ _ = Left (FaultMissingEntity ("ext @" ++ key))

evalAcOp : AcOp -> Val -> Val -> Either MachineFault Val
evalAcOp AcAdd (VBits w s a) (VBits _ _ b) = Right (VBits w s (bitAdd w a b))
evalAcOp AcMul (VBits w s a) (VBits _ _ b) = Right (VBits w s (bitMul w a b))
evalAcOp AcMin (VBits w s a) (VBits _ _ b) = Right (VBits w s (bitMin w s a b))
evalAcOp AcMax (VBits w s a) (VBits _ _ b) = Right (VBits w s (bitMax w s a b))
evalAcOp AcAnd (VBits w s a) (VBits _ _ b) = Right (VBits w s (bitAnd w a b))
evalAcOp AcOr  (VBits w s a) (VBits _ _ b) = Right (VBits w s (bitOr w a b))
evalAcOp AcXor (VBits w s a) (VBits _ _ b) = Right (VBits w s (bitXor w a b))
evalAcOp _ _ _ = Left (FaultTypeError "unsupported AcOp")

liveSlots : Addr -> Heap -> Either MachineFault (Nat, List ArraySlot)
liveSlots a h = case lookup a h.arrays of
  Just (ArrLive rc slots) => Right (rc, slots)
  Just ArrDead => Left (FaultUseAfterFree a)
  Nothing => Left (FaultMissingEntity ("arr@" ++ show a))

readArraySlot : Addr -> Integer -> Heap -> Either MachineFault Val
readArraySlot a si h = do
  (_, slots) <- liveSlots a h
  when (si < 0) (Left (FaultOutOfBounds a si))
  case listGet (cast si) slots of
    Just (SlotVal v) => Right v
    Just SlotVacated => Left (FaultVacatedSlotRead a (cast si))
    Nothing => Left (FaultOutOfBounds a si)

asIndex : Val -> Either MachineFault Integer
asIndex (VBits W64 Signed x) = Right (toSigned W64 x)
asIndex _ = Left (FaultTypeError "expected an i64 coordinate")

-- SlotVacated denotes the temporary transfer in an update. No allocator
-- publishes a vacated slot, even for an unsupported machine scalar.
zeroElement : Ty -> Either MachineFault Val
zeroElement TBuffer = Right (VBits W8 Unsigned 0)
zeroElement (TLArray _ TUnit) = Right VUnit
zeroElement (TLArray _ TChar) = Right (VChar (chr 0))
zeroElement (TLArray _ t) = case scalarStorage t of
  Just (_, decode) => Right (decode 0)
  Nothing => Left (FaultTypeError "unsupported zero element")
zeroElement _ = Left (FaultTypeError "invalid array allocation")

slotAccess : Addr -> Integer -> BufferAccess Val -> Heap -> Either MachineFault (Val, Heap)
slotAccess a i access h =
  if i < 0 then Left (FaultOutOfBounds a i)
  else case access.action of
    ReadCell => map (, h) (readArraySlot a i h)
    WriteCell val => do
      -- Retain even on self-assignment. Only exchange moves the old owner out.
      let managed = isManagedTy access.elementTy
      held <- if managed then dupVal val h else Right h
      (rc, slots) <- liveSlots a held
      Just updated <- pure (listSet (cast i) (SlotVal val) slots)
        | Nothing => Left (FaultOutOfBounds a i)
      let stored = { arrays := setAssoc a (ArrLive rc updated) held.arrays } held
      case (if managed then listGet (cast i) slots else Nothing) of
        Just (SlotVal old) => map (VUnit,) (dropVal DropFull old stored)
        _ => Right (VUnit, stored)
    ExchangeCell _ _ val => exchangeSlot h a (cast i) val

-- The byte span is validated as a whole before replacing any of it.
-- Byte zero always holds the low bits, even at an unaligned address.
byteAccess : Addr -> Integer -> Ty -> BufferAction Val -> Heap -> Either MachineFault (Val, Heap)
byteAccess a i t action h = do
  Just (width, decode) <- pure (scalarStorage t)
    | Nothing => Left (FaultTypeError "invalid buffer scalar")
  (rc, slots) <- liveSlots a h
  when (i < 0) (Left (FaultOutOfBounds a i))
  let (before, rest) = splitAt (cast i) slots
  let (bytes, after) = splitAt width rest
  unless (length bytes == width) (Left (FaultOutOfBounds a i))
  case action of
    ReadCell => do
      raw <- readLE bytes
      Right (decode raw, h)
    WriteCell v => do
      Just (ty, raw) <- pure (scalarBits v)
        | Nothing => Left (FaultTypeError "invalid buffer payload")
      unless (ty == t) (Left (FaultTypeError "buffer payload type mismatch"))
      let updated = before ++ writeLE width raw ++ after
      Right (VUnit, { arrays := setAssoc a (ArrLive rc updated) h.arrays } h)
    ExchangeCell _ _ _ => Left (FaultTypeError "byte offset cannot exchange")
  where
    readLE : List ArraySlot -> Either MachineFault Integer
    readLE [] = Right 0
    readLE (SlotVal (VBits W8 Unsigned x) :: xs) = do
      high <- readLE xs
      Right (maskBits W8 x + 256 * high)
    readLE _ = Left (FaultTypeError "expected byte storage")

    writeLE : Nat -> Integer -> List ArraySlot
    writeLE Z _ = []
    writeLE (S k) x = SlotVal (VBits W8 Unsigned (maskBits W8 x)) :: writeLE k (x `div` 256)

evalAccess : BufferAccess Val -> Heap -> Either MachineFault (Val, Heap)
evalAccess access h = case access.address of
  ExtentOf (VArray a LinearStorage) => do
    (_, slots) <- liveSlots a h
    Right (VBits W64 Signed (cast (length slots)), h)
  RefCell (VArray a LinearStorage) => slotAccess a 0 access h
  RefCell (VCaf a) => slotAccess a 0 access h
  LinearSlot (VArray a LinearStorage) idx => indexed a idx
  IOSlot (VArray a LinearStorage) idx => indexed a idx
  ByteOffset (VArray a LinearStorage) idx => do
    i <- asIndex idx
    byteAccess a i access.elementTy access.action h
  _ => Left (FaultTypeError "expected linear storage")
  where
    indexed : Addr -> Val -> Either MachineFault (Val, Heap)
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
    locate _ _ _ = Left (FaultTypeError "array_index rank mismatch")
evalArrayIndexVal _ _ _ = Left (FaultTypeError "array_index needs a shaped array or a single linear index")

evalArrayViewVal : Val -> Val -> List Val -> List Val -> Either MachineFault Val
evalArrayViewVal (VArray a layout) start extVs strVs = do
  offset <- asIndex start
  exts <- traverse asIndex extVs
  strides <- traverse asIndex strVs
  unless (length exts == length strides) (Left (FaultTypeError "unpaired array_view axes"))
  let origin = case layout of LinearStorage => 0; Strided off _ => off
  Right (VArray a (Strided (origin + offset) (zip exts strides)))
evalArrayViewVal _ _ _ _ = Left (FaultTypeError "array_view expects an array")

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

-- Only admitted scalar recipes can be evaluated on demand. Reading
-- storage belongs to the statement below that establishes the result.
public export
evalPureNode : UOpNode -> List Val -> Either MachineFault Val
evalPureNode nd vs = case (nd.instr, vs) of
  (InstConst c, []) => Right (constToVal c)
  (InstAlu aop, _) => evalAlu aop vs
  (InstCast cop, [v]) => evalCast cop nd.ty v
  (InstWhere, [VBool c, vt, vf]) => Right (if c then vt else vf)
  _ => Left (FaultTypeError ("unavailable result v" ++ show nd.nodeId))

evalValue : UOpNode -> List Val -> Heap -> Either MachineFault Val
evalValue nd vs h = case (nd.instr, vs) of
  (InstTag, [v]) => evalTagVal v h
  (InstField _ _ idx, [v]) => evalFieldVal idx v h
  (InstArrayIndex, arr :: idxs) => evalArrayIndexVal arr idxs h
  (InstArrayView rk, base :: off :: rest) =>
    let (exts, strs) = splitAt rk rest in evalArrayViewVal base off exts strs
  _ => evalPureNode nd vs

public export
0 observeChoice : Val -> Val -> Val -> Either MachineFault Val
observeChoice (VBool b) x y = Right (if b then x else y)
observeChoice _ _ _ = Left (FaultTypeError "expected a boolean")

||| The binding lemma observes the value at its original evaluation point.
||| In particular, projections consult the same heap as the flat evaluator.
public export
0 observeBinding : Binding tenv ctx gctx t -> Env ctx Val -> Heap -> Either MachineFault Val
observeBinding (EConst c) _ _ = Right (constToVal c)
observeBinding (EAluUnary op v _) env _ = evalAlu op [lookupVar env v]
observeBinding (EAluBin op x y _) env _ = evalAlu op [lookupVar env x, lookupVar env y]
observeBinding (EAluDiv op _ x y) env _ = evalAlu op [lookupVar env x, lookupVar env y]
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

-- Flat Arena Evaluator (`runFn`)

ValEnv : Type
ValEnv = List (UOpId, Definition, Val)

setVal : UOpNode -> Val -> ValEnv -> ValEnv
setVal n v env = (n.nodeId, Result n, v) :: env

bindParams : RegionId -> List BlockArg -> List Val -> ValEnv -> Maybe ValEnv
bindParams _ [] [] env = Just env
bindParams r (p :: ps) (v :: vs) env = bindParams r ps vs ((p.argId, Argument r p, v) :: env)
bindParams _ _ _ _ = Nothing

lookupFnGraph : String -> List FnGraph -> Maybe FnGraph
lookupFnGraph _ [] = Nothing
lookupFnGraph nm (f :: fs) = if f.fnName == nm then Just f else lookupFnGraph nm fs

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

mutual
  demandVal : Nat -> FnGraph -> UOpId -> ValEnv -> Heap -> Either MachineFault ((Ty, Val), ValEnv)
  demandVal Z _ _ _ _ = Left FaultOutOfFuel
  demandVal (S bound) fg u env h =
    case lookup u env of
      Just (def, v) => Right ((defTy def, v), env)
      Nothing =>
        case lookupNode u fg.nodes of
          Nothing => Left (FaultMissingEntity ("v" ++ show u))
          Just nd => do
            unless (floatingRecipe nd) (Left (FaultTypeError ("unestablished result v" ++ show u)))
            (vs, env1) <- demandVals bound fg nd.src env h
            v <- evalPureNode nd vs
            Right ((nd.ty, v), setVal nd v env1)

  demandOperands : Nat -> FnGraph -> List UOpId -> ValEnv -> Heap -> Either MachineFault (List (Ty, Val), ValEnv)
  demandOperands _ _ [] env _ = Right ([], env)
  demandOperands bound fg (u :: us) env h = do
    (v, env1) <- demandVal bound fg u env h
    (vs, env2) <- demandOperands bound fg us env1 h
    Right (v :: vs, env2)

  demandVals : Nat -> FnGraph -> List UOpId -> ValEnv -> Heap -> Either MachineFault (List Val, ValEnv)
  demandVals bound fg us env h = do
    (vs, env1) <- demandOperands bound fg us env h
    Right (map snd vs, env1)

  -- Build, range and reduction share the visit order and the original
  -- abnormal outcome, including its location and the heap at that point.
  evalIndexed : Nat -> List FnGraph -> FnGraph -> RegionId -> Maybe Coordinate ->
                ValEnv -> Heap -> (a -> Val -> Either MachineFault a) -> a ->
                Either EvalOutcome (a, Heap)
  evalIndexed _ _ _ _ Nothing _ h _ acc = Right (acc, h)
  evalIndexed Z _ _ _ _ _ h _ _ = Left (OutFault FaultOutOfFuel h)
  evalIndexed (S fuel) prog fg body (Just point) env h step acc =
    let args = foldl (\vs, (i, _) => VBits W64 Signed i :: vs) [] point
    in case evalRegion fuel prog fg body args env h of
      OutReturned v h1 => case step acc v of
        Left f => Left (OutFault f h1)
        Right acc1 => evalIndexed fuel prog fg body (advance point) env h1 step acc1
      other => Left other

  -- Evaluation transfers the captures to the body. The cache owns the
  -- result and every observer receives a separate credit, including the first.
  evalMemo : Nat -> List FnGraph -> Addr -> Loc -> Heap -> Either EvalOutcome (Val, Heap)
  evalMemo fuel prog a loc h = do
    Right (rc, payload) <- pure (liveMemo a h) | Left f => Left (OutFault f h)
    case payload of
      MemoEvaluating => Left (reportCrash (BareCrash CrashSuspensionForcedItself) loc h)
      MemoForced v => observe v h
      MemoUneval creator body caps =>
        let busy = { memos := setAssoc a (MemoLive rc MemoEvaluating) h.memos } h
        in case evalRegion fuel prog creator body caps [] busy of
          OutReturned v hp => do
            Right (count, _) <- pure (liveMemo a hp) | Left f => Left (OutFault f hp)
            observe v ({ memos := setAssoc a (MemoLive count (MemoForced v)) hp.memos } hp)
          other => Left other
    where
      observe : Val -> Heap -> Either EvalOutcome (Val, Heap)
      observe v hp = case dupVal v hp of
        Left f => Left (OutFault f hp)
        Right retained => Right (v, retained)

  evalStmts : Nat -> List FnGraph -> FnGraph -> List UOpId -> ValEnv -> Heap ->
              Either EvalOutcome (ValEnv, Heap)
  evalStmts Z _ _ _ _ h = Left (OutFault FaultOutOfFuel h)
  evalStmts _ _ _ [] env h = Right (env, h)
  evalStmts (S fuel) prog fg (uid :: rest) env h =
    let nodeBound = S (length fg.nodes)
    in case lookupNode uid fg.nodes of
      Nothing => Left (OutFault (FaultMissingEntity ("v" ++ show uid)) h)
      Just nd =>
        case nd.instr of
          InstBarrier _ => evalStmts fuel prog fg rest env h
          InstGuard gk cause loc =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right (vs, env1) =>
                case checkGuardVal gk vs of
                  Left f => Left (OutFault f h)
                  Right ok => case vs of
                    [] => Left (OutFault (FaultTypeError "guard missing val") h)
                    v :: _ => if ok then evalStmts fuel prog fg rest (setVal nd v env1) h
                              else Left (reportCrash (guardFailure cause v) loc h)
          InstCon sid cid kind =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right (inits, env1) =>
                let (fields, h1) = expandConFields (holeMask kind) 0 inits h
                    (v, h2) = construct kind sid cid fields h1
                in evalStmts fuel prog fg rest (setVal nd v env1) h2
          InstHole HoleRoot =>
            let (ha, h1) = allocHole h
            in evalStmts fuel prog fg rest (setVal nd (VHole ha) env) h1
          InstHole (HoleField idx) =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right ([VCell a], env1) =>
                case lookup a h.cells of
                  Just (CellLive _ _ _ fs) =>
                    case listGet idx fs of
                      Just (VHole ha) => evalStmts fuel prog fg rest (setVal nd (VHole ha) env1) h
                      _ => Left (OutFault (FaultTypeError "hole.field slot is not a hole") h)
                  _ => Left (OutFault (FaultUseAfterFree a) h)
              Right _ => Left (OutFault (FaultTypeError "hole.field expects cell") h)
          InstHole HoleFill =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right ([VHole ha, val], env1) =>
                case fillHole ha val h of
                  Left f => Left (OutFault f h)
                  Right h1 => evalStmts fuel prog fg rest env1 h1
              Right _ => Left (OutFault (FaultTypeError "hole.fill expects (hole, val)") h)
          InstHole HoleTake =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right ([VHole ha], env1) =>
                case takeHole ha h of
                  Left f => Left (OutFault f h)
                  Right (v, h1) => evalStmts fuel prog fg rest (setVal nd v env1) h1
              Right _ => Left (OutFault (FaultTypeError "hole.take expects hole") h)
          InstLambda _ lamR =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right (caps, env1) =>
                evalStmts fuel prog fg rest (setVal nd (VClosure lamR caps) env1) h
          InstApply =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right (VClosure lamR caps :: args, env1) =>
                case evalRegion fuel prog fg lamR (args ++ caps) [] h of
                  OutReturned v h1 => evalStmts fuel prog fg rest (setVal nd v env1) h1
                  other => Left other
              Right _ => Left (OutFault (FaultTypeError "apply expects closure") h)
          InstAlloc AllocBuilder => evalStmts fuel prog fg rest (setVal nd (VBuilder "") env) h
          InstAlloc AllocCaf => do
            Just (sid, cid) <- pure (cafIdentity (\u => lookupNode u fg.nodes) nd)
              | Nothing => Left (OutFault (FaultTypeError "caf requires a constant atom initializer") h)
            let (ref, h1) = activateCaf sid cid h
            evalStmts fuel prog fg rest (setVal nd ref env) h1
          InstAlloc AllocIORef => do
            Right (values, env1) <- pure (demandVals nodeBound fg nd.src env h)
              | Left f => Left (OutFault f h)
            let [v] = values | _ => Left (OutFault (FaultTypeError "IORef expects an initializer") h)
            Right retained <- pure (dupVal v h) | Left f => Left (OutFault f h)
            let (a, h1) = allocArray [v] retained
            evalStmts fuel prog fg rest (setVal nd (VArray a LinearStorage) env1) h1
          InstAlloc _ =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right ([VBits W64 Signed n], env1) =>
                case zeroElement nd.ty of
                  Left f => Left (OutFault f h)
                  Right v =>
                    let (a, h1) = allocArray (replicate (cast (toSigned W64 n)) v) h
                    in evalStmts fuel prog fg rest (setVal nd (VArray a LinearStorage) env1) h1
              Right _ => Left (OutFault (FaultTypeError "alloc expects i64 count") h)
          InstArrayBuild rank bodyR => do
            Right (values, env1) <- pure (demandVals nodeBound fg nd.src env h)
              | Left f => Left (OutFault f h)
            Right sizes <- pure (traverse asIndex values) | Left f => Left (OutFault f h)
            unless (length sizes == rank) (Left (OutFault (FaultTypeError "array_build rank mismatch") h))
            (vs, h1) <- evalIndexed fuel prog fg bodyR (firstCoordinate sizes) env1 h
                                    (\acc, v => Right (v :: acc)) []
            let (a, h2) = allocArray (reverse vs) h1
            let layout = case nd.ty of TArray _ _ => denseShape sizes; _ => LinearStorage
            evalStmts fuel prog fg rest (setVal nd (VArray a layout) env1) h2
          InstRange _ bodyR =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right ([VBits W64 Signed n], env1) => do
                (_, h1) <- evalIndexed fuel prog fg bodyR (firstCoordinate [toSigned W64 n]) env1 h
                                       (\_, _ => Right ()) ()
                evalStmts fuel prog fg rest (setVal nd VUnit env1) h1
              Right _ => Left (OutFault (FaultTypeError "range expects i64 extent") h)
          InstReduce step _ bodyR =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right ([VBits W64 Signed n, seed], env1) => do
                (v, h1) <- evalIndexed fuel prog fg bodyR (firstCoordinate [toSigned W64 n]) env1 h
                                       (evalAcOp step.operation) seed
                evalStmts fuel prog fg rest (setVal nd v env1) h1
              Right _ => Left (OutFault (FaultTypeError "reduce expects (i64, init)") h)
          InstArrayUpdate updR =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right ([VArray a LinearStorage, VBits W64 Signed idx], env1) =>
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
          InstMemoDelay _ memoR =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right (caps, env1) =>
                let a = h.nextAddr
                    h1 = { nextAddr := S a
                         , memos := (a, MemoLive 1 (MemoUneval fg memoR caps)) :: h.memos
                         , liveAllocCount := S h.liveAllocCount
                         , allocsMade := S h.allocsMade
                         } h
                in evalStmts fuel prog fg rest (setVal nd (VMemo a) env1) h1
          InstMemoForce loc =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right ([VMemo a], env1) => do
                (v, h1) <- evalMemo fuel prog a loc h
                evalStmts fuel prog fg rest (setVal nd v env1) h1
              Right _ => Left (OutFault (FaultTypeError "memo_force expects memo") h)
          InstShuffle _ =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right ([v, _], env1) => evalStmts fuel prog fg rest (setVal nd v env1) h
              Right _ => Left (OutFault (FaultTypeError "shuffle expects (val, laneOrMask)") h)
          InstDup =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right ([v], env1) =>
                case dupVal v h of
                  Left f => Left (OutFault f h)
                  Right h1 => evalStmts fuel prog fg rest env1 h1
              Right _ => Left (OutFault (FaultTypeError "dup expects 1 arg") h)
          InstDrop dk =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right ([v], env1) =>
                case dropVal dk v h of
                  Left f => Left (OutFault f h)
                  Right h1 => evalStmts fuel prog fg rest env1 h1
              Right _ => Left (OutFault (FaultTypeError "drop expects 1 arg") h)
          InstIsUnique =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right ([v], env1) =>
                case isUniqueVal v h of
                  Left f => Left (OutFault f h)
                  Right b => evalStmts fuel prog fg rest (setVal nd (VBool b) env1) h
              Right _ => Left (OutFault (FaultTypeError "is_unique expects 1 arg") h)
          InstReset mode =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right (vs, env1) =>
                case evalReset mode vs h of
                  Left f => Left (OutFault f h)
                  Right (tok, h1) => evalStmts fuel prog fg rest (setVal nd tok env1) h1
          InstReuse sid cid plan =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right (tok :: fs, env1) =>
                case evalReuse sid cid plan tok fs h of
                  Left f => Left (OutFault f h)
                  Right (v, h1) => evalStmts fuel prog fg rest (setVal nd v env1) h1
              Right ([], _) => Left (OutFault (FaultTypeError "reuse missing token") h)
          InstFrameOp fk n =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right (vs, env1) =>
                case evalFrameOp fk n nd.ty vs h of
                  Left f => Left (OutFault f h)
                  Right (v, h1) => evalStmts fuel prog fg rest (setVal nd v env1) h1
          InstExtCall target =>
            case demandVals nodeBound fg nd.src env h of
              Left f => Left (OutFault f h)
              Right (vs, env1) =>
                case evalExt target vs h of
                  Left f => Left (OutFault f h)
                  Right (Left code) =>
                    let hE = { traceRev := EvExit code :: h.traceRev } h
                    in Left (OutExited code hE)
                  Right (Right (v, h1)) => evalStmts fuel prog fg rest (setVal nd v env1) h1
          InstCall calleeNm =>
            case (lookupFnGraph calleeNm prog, demandVals nodeBound fg nd.src env h) of
              (Nothing, _) => Left (OutFault (FaultMissingEntity ("fn @" ++ calleeNm)) h)
              (_, Left f) => Left (OutFault f h)
              (Just callee, Right (vs, env1)) =>
                case evalRegion fuel prog callee callee.root vs [] h of
                  OutReturned v h1 => evalStmts fuel prog fg rest (setVal nd v env1) h1
                  other => Left other
          _ => case demandOperands nodeBound fg nd.src env h of
            Left f => Left (OutFault f h)
            Right (vs, env1) => case evalBinding nd vs h of
              Left f => Left (OutFault f h)
              Right (v, h1) => evalStmts fuel prog fg rest (setVal nd v env1) h1

  -- Only the enclosing activations survive. Simultaneous jump operands
  -- have already been read from the old environment.
  pruneEnvForRegion : FnGraph -> RegionId -> ValEnv -> ValEnv
  pruneEnvForRegion fg rid =
    filter (\(_, def, _) => let home = defHome def in home /= rid && dominates fg.regions home rid)

  evalRegion : Nat -> List FnGraph -> FnGraph -> RegionId -> List Val -> ValEnv -> Heap -> EvalOutcome
  evalRegion Z _ _ _ _ _ h = OutFault FaultOutOfFuel h
  evalRegion (S fuel) prog fg rid argVals outerEnv h =
    case lookupRegion rid fg.regions of
      Nothing => OutFault (FaultMissingEntity ("r" ++ show rid)) h
      Just rn => case bindParams rid rn.args argVals (pruneEnvForRegion fg rid outerEnv) of
        Nothing => OutFault (FaultTypeError ("argument count in r" ++ show rid)) h
        Just env0 => case evalStmts fuel prog fg rn.stmts env0 h of
          Left early => early
          Right (env1, h1) => evalTerm fuel prog fg rn.term env1 h1

  evalTerm : Nat -> List FnGraph -> FnGraph -> UOpId -> ValEnv -> Heap -> EvalOutcome
  evalTerm Z _ _ _ _ h = OutFault FaultOutOfFuel h
  evalTerm (S fuel) prog fg tid env h =
    let nodeBound = S (length fg.nodes)
    in case lookupNode tid fg.nodes of
      Nothing => OutFault (FaultMissingEntity ("term v" ++ show tid)) h
      Just tn =>
        case tn.instr of
          InstReturn =>
            case demandVals nodeBound fg tn.src env h of
              Left f => OutFault f h
              Right ([v], _) => OutReturned v h
              Right ([], _)  => OutReturned VUnit h
              Right _ => OutFault (FaultTypeError "return expects 0 or 1 val") h
          InstJump targetR =>
            case demandVals nodeBound fg tn.src env h of
              Left f => OutFault f h
              Right (vs, env1) => evalRegion fuel prog fg targetR vs env1 h
          InstSwitch arms defR =>
            case demandVals nodeBound fg tn.src env h of
              Left f => OutFault f h
              Right ([value], env1) =>
                case switchValue value of
                  Just k => evalRegion fuel prog fg (dispatch k arms defR) [] env1 h
                  Nothing => OutFault (FaultTypeError "switch expects int/bool/char") h
              Right _ => OutFault (FaultTypeError "switch expects int/bool/char") h
          InstTailCall calleeNm =>
            case (lookupFnGraph calleeNm prog, demandVals nodeBound fg tn.src env h) of
              (Nothing, _) => OutFault (FaultMissingEntity ("fn @" ++ calleeNm)) h
              (_, Left f) => OutFault f h
              (Just callee, Right (vs, _)) =>
                evalRegion fuel prog callee callee.root vs [] h
          InstCrash cause loc => case demandVals nodeBound fg tn.src env h of
            Left f => OutFault f h
            Right (vs, _) => case crashPayload cause vs of
              Nothing => OutFault (FaultTypeError "invalid crash operands") h
              Just payload => reportCrash payload loc h
          _ => OutFault (FaultTypeError ("non-term op: " ++ show tn.op)) h

||| Execute a flat arena function on the checked reference oracle.
public export
runFn : Nat -> List FnGraph -> FnGraph -> List Val -> Heap -> EvalOutcome
runFn fuel prog fg args h = evalRegion fuel prog fg fg.root args [] h

||| Typed functions use the same activation and storage semantics as decoded graphs.
public export
runTypedFn : Nat -> TypedFn tenv sigs cenv ph -> List Val -> Heap -> EvalOutcome
runTypedFn fuel fn args h =
  let graph = lowerToArena fn in runFn fuel [graph] graph args h
