-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Rank-2 region-scoped mutable state threads (`ST s a`) with zero-copy
||| linear borrows, dense O(1) mutable data structures, and strictly
||| tail-recursive loop combinators.
|||
||| `ST` is an opaque interface indexed by an erased region `0 s : Type` and
||| returning an opaque `STRes s a`: external modules cannot forge or unwrap
||| `ST` actions, rank-2 quantification over `0 s` prevents references,
||| borrows, or `ST` closures from escaping `runST`/`withBorrow*`, and the
||| compiler frontend specializes `ST` interface parameters at call sites.
||| Bulk operations keep the state transition outside the element loop.
|||
||| Because `ST s` linearly threads `(1 st : s)`, `withBorrowArray` and
||| `withBorrowVec` instantiate `s` to the borrowed `LArray`/`Vec` directly,
||| giving unrestricted O(1) read-only access inside `ST s` and returning the
||| unique linear resource at scope exit with zero copy and zero escape hatches.
module Linear.ST

import Array
import Data.Fin.Properties
import Data.IOArray.Prims
import Data.Nat
import Data.Singleton
import Data.So
import Linear.Notation
import Linear.ST.HashMap
import Linear.Vec

%default total

------------------------------------------------------------------------------
-- Core ST Monad and Region Soundness Boundary
------------------------------------------------------------------------------

||| Opaque result of running one `ST s a` step, pairing an unrestricted result
||| with the linearly threaded region state. Its constructor is private so no
||| external module can forge or inspect `ST` actions.
export
data STRes : Type -> Type -> Type where
  MkSTRes : (val : a) -> (1 st : s) -> STRes s a

||| A suspended state-thread computation scoped to erased region `s`, yielding
||| `a`. Both `MkST` and `MkSTRes` are private to this module, so `ST` values
||| can only be built from the exported combinators and discharged through
||| `runST`, `withBorrowArray`, or `withBorrowVec`.
export
interface ST (0 s : Type) (0 a : Type) where
  constructor MkST
  runSTAct : (1 st : s) -> STRes s a

execST : ST s a -> (1 st : s) -> STRes s a
execST (MkST f) st = f st

%inline
bindSTRes : (1 r : STRes s a) -> (a -> ST s b) -> STRes s b
bindSTRes (MkSTRes x st1) k = execST (k x) st1

export %inline
pureST : a -> ST s a
pureST x = MkST (\st => MkSTRes x st)

export %inline
stBind : ST s a -> (a -> ST s b) -> ST s b
stBind rx k = MkST (\st => bindSTRes (execST rx st) k)

export %inline
mapST : (a -> b) -> ST s a -> ST s b
mapST f act = stBind act (\x => pureST (f x))

export %inline
apST : ST s (a -> b) -> ST s a -> ST s b
apST rf rx = stBind rf (\f => stBind rx (\x => pureST (f x)))

export
Functor (ST s) where
  map f act = mapST f act

export
Applicative (ST s) where
  pure x = pureST x
  rf <*> rx = apST rf rx

export
Monad (ST s) where
  rx >>= k = stBind rx k

||| Lazy sequencing for `ST` `do`-blocks. Matching `Prelude.(>>)`'s `Lazy`
||| second operand avoids eagerly constructing subsequent statements and allows
||| recursive `ST` functions without boxing memo cells on `runST`.
export %inline
(>>) : ST s () -> Lazy (ST s b) -> ST s b
ma >> mb = stBind ma (\_ => Force mb)

unwrapSTRes : (1 r : STRes () a) -> a
unwrapSTRes (MkSTRes x ()) = x

||| Discharge a region-polymorphic `ST` computation into a pure value. The
||| rank-2 erased region `0 s` guarantees no `STRef`, `STArray`, `STVec`,
||| `STTable`, `STBitSet`, `Borrow`, or `ST s` closure can escape.
export
runST : ((0 s : Type) -> ST s a) -> a
runST f = unwrapSTRes (execST (f ()) ())

||| Run `act` only when `cond` holds, specializing directly on `act` without
||| boxing a runtime `ST` closure across the branch.
export %inline
whenST : Bool -> Lazy (ST s ()) -> ST s ()
whenST cond act = ifThenElse cond (Delay (Force act)) (Delay (pureST ()))

||| Run `act` only when `cond` is `False`, without boxing a runtime `ST` closure.
export %inline
unlessST : Bool -> Lazy (ST s ()) -> ST s ()
unlessST cond act = ifThenElse cond (Delay (pureST ())) (Delay (Force act))

||| Branch between two `ST` actions while keeping both arms specialized.
export %inline
ifST : Bool -> Lazy (ST s a) -> Lazy (ST s a) -> ST s a
ifST cond t f = ifThenElse cond (Delay (Force t)) (Delay (Force f))

||| Run `f x` when the `Maybe` holds `Just x`, specializing directly on `f`.
export %inline
whenJustST : Maybe a -> (a -> ST s ()) -> ST s ()
whenJustST m f = maybe (pureST ()) f m

------------------------------------------------------------------------------
-- Low-Level Anchored Primitive Helpers
------------------------------------------------------------------------------

-- Every write action returns an `Int` passed to non-inline `seqUnit`, so
-- stock Idris 2's inliner keeps the strict call and Chez evaluates the effect
-- before returning `MkSTRes () st`, while `idris-llvm` inlines the 1-region
-- `seqUnit` leaf and lowers `PrimIO` directly to `Op::Alloc`/`Load`/`Store`.

seqUnit : Int -> (1 st : s) -> STRes s ()
seqUnit _ st = MkSTRes () st

swapSlotsPrim : ArrayData a -> Int -> Int -> PrimIO Int
swapSlotsPrim slots i j w =
  let MkIORes x w1 = prim__arrayGet slots i w
      MkIORes y w2 = prim__arrayGet slots j w1
      MkIORes _ w3 = prim__arraySet slots i y w2
      MkIORes _ w4 = prim__arraySet slots j x w3
  in MkIORes 0 w4

copySlots : ArrayData a -> ArrayData a -> (slot : Int) -> (left : Nat) -> PrimIO ()
copySlots _ _ _ Z w = MkIORes () w
copySlots src dst slot (S left) w =
  let MkIORes x w1 = prim__arrayGet src slot w
      MkIORes _ w2 = prim__arraySet dst slot x w1
  in copySlots src dst (slot + 1) left w2

fillSlots : ArrayData a -> (slot : Int) -> (left : Nat) -> a -> PrimIO Int
fillSlots _ _ Z _ w = MkIORes 0 w
fillSlots slots slot (S left) v w =
  let MkIORes _ w1 = prim__arraySet slots slot v w
  in fillSlots slots (slot + 1) left v w1

foldSlots : (acc -> Nat -> a -> acc) -> ArrayData a -> (idx : Nat) ->
            (slot : Int) -> (left : Nat) -> acc -> PrimIO acc
foldSlots _ _ _ _ Z acc w = MkIORes acc w
foldSlots f slots idx slot (S left) acc w =
  let MkIORes v w1 = prim__arrayGet slots slot w
  in foldSlots f slots (S idx) (slot + 1) left (f acc idx v) w1

------------------------------------------------------------------------------
-- STRef: Mutable Single-Cell Reference
------------------------------------------------------------------------------

-- Backed by a 1-slot `ArrayData a` allocated via `%extern prim__newArray`
-- rather than `Data.IORef.newIORef`: stock Idris 2's CSE pass can hoist
-- `HasIO`-wrapped `newIORef` calls with identical initial values into a
-- single global cell, whereas `%extern prim__newArray` always allocates fresh.

||| A mutable reference cell scoped to region `s`.
export
data STRef : (0 s : Type) -> Type -> Type where
  MkSTRef : ArrayData a -> STRef s a

writeCellPrim : ArrayData a -> a -> PrimIO Int
writeCellPrim cell v w =
  let MkIORes _ w1 = prim__arraySet cell 0 v w
  in MkIORes 0 w1

modifyCellPrim : ArrayData a -> (a -> a) -> PrimIO Int
modifyCellPrim cell f w =
  let MkIORes v w1 = prim__arrayGet cell 0 w
      MkIORes _ w2 = prim__arraySet cell 0 (f v) w1
  in MkIORes 0 w2

||| Allocate a fresh mutable reference initialized to `x`.
export
newSTRef : a -> ST s (STRef s a)
newSTRef x = MkST (\st =>
  MkSTRes (MkSTRef (unsafePerformIO (fromPrim (prim__newArray 1 x)))) st)

||| Read the current value of an `STRef`.
export
readSTRef : STRef s a -> ST s a
readSTRef (MkSTRef cell) = MkST (\st =>
  MkSTRes (unsafePerformIO (fromPrim (prim__arrayGet cell 0))) st)

||| Overwrite an `STRef` with `v`.
export
writeSTRef : STRef s a -> a -> ST s ()
writeSTRef (MkSTRef cell) v = MkST (\st =>
  seqUnit (unsafePerformIO (fromPrim (writeCellPrim cell v))) st)

||| Update an `STRef` in place by applying `f` to its current value.
export
modifySTRef : STRef s a -> (a -> a) -> ST s ()
modifySTRef (MkSTRef cell) f = MkST (\st =>
  seqUnit (unsafePerformIO (fromPrim (modifyCellPrim cell f))) st)

------------------------------------------------------------------------------
-- STArray: Fixed-Size O(1) Dense Mutable Array
------------------------------------------------------------------------------

||| A fixed-length mutable dense array of `n` elements scoped to region `s`.
export
data STArray : (0 s : Type) -> (n : Nat) -> Type -> Type where
  MkSTArray : (len : Nat) -> (slots : ArrayData a) -> STArray s len a

||| Allocate a dense mutable array of `n` slots, each initialized to `v`.
export
newSTArray : (n : Nat) -> a -> ST s (STArray s n a)
newSTArray n v = MkST (\st =>
  MkSTRes (MkSTArray n (unsafePerformIO (fromPrim (prim__newArray (cast n) v)))) st)

||| The array's length, matching its type index `n`.
export
stArrayLen : STArray s n a -> Nat
stArrayLen (MkSTArray len _) = len

||| Overwrite exactly the live extent in a single state transition.
export
fillSTArray : STArray s n a -> a -> ST s ()
fillSTArray (MkSTArray len slots) v = MkST (\st =>
  seqUnit (unsafePerformIO (fromPrim (fillSlots slots 0 len v))) st)

||| A fixed array has a value in every slot. The loop derives its extent
||| from the handle and visits each index once in ascending order.
export
foldSTArray : (acc -> Nat -> a -> acc) -> acc -> STArray s n a -> ST s acc
foldSTArray f z (MkSTArray len slots) = MkST (\st =>
  MkSTRes (unsafePerformIO (fromPrim (foldSlots f slots 0 0 len z))) st)

readAtST : ArrayData a -> Int -> ST s a
readAtST slots i = MkST (\st => MkSTRes (unsafePerformIO (fromPrim (prim__arrayGet slots i))) st)

writeAtST : ArrayData a -> Int -> a -> ST s ()
writeAtST slots i v = MkST (\st =>
  seqUnit (unsafePerformIO (fromPrim (\w => let MkIORes _ w1 = prim__arraySet slots i v w in MkIORes (the Int 0) w1))) st)

modifyAtST : ArrayData a -> Int -> (a -> a) -> ST s ()
modifyAtST slots i f = MkST (\st =>
  seqUnit (unsafePerformIO (fromPrim (\w =>
    let MkIORes x w1 = prim__arrayGet slots i w
        MkIORes _ w2 = prim__arraySet slots i (f x) w1
    in MkIORes (the Int 0) w2))) st)

||| Read slot `i`, proven in bounds by erased witness `ok`.
export
readSTArray : STArray s n a -> (i : Nat) -> {auto 0 ok : LT i n} -> ST s a
readSTArray (MkSTArray _ slots) i = readAtST slots (cast i)

||| Write `v` into slot `i`, proven in bounds by erased witness `ok`.
export
writeSTArray : STArray s n a -> (i : Nat) -> {auto 0 ok : LT i n} -> a -> ST s ()
writeSTArray (MkSTArray _ slots) i = writeAtST slots (cast i)

||| Read slot `i` indexed by `Fin n`.
export
readSTArrayFin : STArray s n a -> Fin n -> ST s a
readSTArrayFin (MkSTArray _ slots) i = readAtST slots (cast (finToNat i))

||| Write `v` into slot `i` indexed by `Fin n`.
export
writeSTArrayFin : STArray s n a -> Fin n -> a -> ST s ()
writeSTArrayFin (MkSTArray _ slots) i = writeAtST slots (cast (finToNat i))

||| Bounds-checked read for dynamic `Nat` indices.
export
readSTArrayNat : STArray s n a -> Nat -> ST s (Maybe a)
readSTArrayNat (MkSTArray len slots) i =
  if i < len then map Just (readAtST slots (cast i)) else pureST Nothing

||| Bounds-checked write for dynamic `Nat` indices; out-of-range writes are
||| ignored.
export
writeSTArrayNat : STArray s n a -> Nat -> a -> ST s ()
writeSTArrayNat (MkSTArray len slots) i v =
  if i < len then writeAtST slots (cast i) v else pureST ()

||| Update slot `i` in place with `f`, proven in bounds by erased witness `ok`.
export
modifySTArray : STArray s n a -> (i : Nat) -> {auto 0 ok : LT i n} -> (a -> a) -> ST s ()
modifySTArray (MkSTArray _ slots) i = modifyAtST slots (cast i)

||| Bounds-checked in-place update for dynamic `Nat` indices.
export
modifySTArrayNat : STArray s n a -> Nat -> (a -> a) -> ST s ()
modifySTArrayNat (MkSTArray len slots) i f =
  if i < len then modifyAtST slots (cast i) f else pureST ()

||| Swap slots `i` and `j` in place, total even when `i == j`.
export
swapSTArray : STArray s n a -> (i, j : Nat) -> {auto 0 oki : LT i n} -> {auto 0 okj : LT j n} -> ST s ()
swapSTArray (MkSTArray _ slots) i j = MkST (\st =>
  seqUnit (unsafePerformIO (fromPrim (swapSlotsPrim slots (cast i) (cast j)))) st)

||| Bounds-checked swap of dynamic `Nat` slots `i` and `j`.
export
swapSTArrayNat : STArray s n a -> Nat -> Nat -> ST s ()
swapSTArrayNat (MkSTArray len slots) i j = MkST (\st =>
  if i < len && j < len
    then seqUnit (unsafePerformIO (fromPrim (swapSlotsPrim slots (cast i) (cast j)))) st
    else MkSTRes () st)

||| Snapshot an `STArray` into an immutable `Array [<n] a`. Copies the slots
||| because the `STArray` handle is unrestricted and may still be mutated after
||| freezing.
export
freezeSTArray : STArray s n a -> ST s (Array [<n] a)
freezeSTArray (MkSTArray len slots) = MkST (\st =>
  let arr = unsafePerformIO (tabulateIO [<len] (\idx => fromPrim (prim__arrayGet slots (cast (finToNat (toFin1 idx))))))
  in MkSTRes arr st)

------------------------------------------------------------------------------
-- Shared Growable Backing Buffer (STVec & STTable)
------------------------------------------------------------------------------

-- Unboxed 2-word `meta` (`[0] = len/hi`, `[1] = cap`) paired with a 1-slot
-- backing pointer keeps capacity and storage mutation free of heap wrapper
-- cells and managed `ArrayData Nat` refcount/BigInt overhead on every access.
growCapPrim : ArrayData Int -> ArrayData (ArrayData (Maybe a)) -> (live, cap : Int) -> Nat -> PrimIO (ArrayData (Maybe a))
growCapPrim meta bufRef live cap need w =
  let MkIORes slots w2 = prim__arrayGet bufRef 0 w
      newCapNat = roomFor (cast cap) need
      newCap = cast {to = Int} newCapNat
      MkIORes fresh w3 = prim__newArray newCap Nothing w2
      MkIORes () w4 = copySlots slots fresh 0 (cast live) w3
      MkIORes _ w5 = prim__arraySet meta 1 newCap w4
      MkIORes _ w6 = prim__arraySet bufRef 0 fresh w5
  in MkIORes fresh w6

------------------------------------------------------------------------------
-- STVec: Growable O(1)-Amortized Mutable Vector
------------------------------------------------------------------------------

||| A growable dense mutable vector scoped to region `s`. Vacated slots are
||| immediately reset to `Nothing` so counted memory releases dropped elements.
export
data STVec : (0 s : Type) -> Type -> Type where
  MkSTVec : (meta : ArrayData Int) -> (bufRef : ArrayData (ArrayData (Maybe a))) -> STVec s a

-- The extent is the length of a vector or the high-water mark of a table.
-- The constructor determines which mutations are available to its owner.
newSlotsPrim : (ArrayData Int -> ArrayData (ArrayData (Maybe a)) -> b) -> Nat -> PrimIO b
newSlotsPrim build initCap w =
  let cap0 = cast {to = Int} (max 4 initCap)
      MkIORes slots w1 = prim__newArray cap0 Nothing w
      MkIORes meta w2 = prim__newArray 2 (the Int 0) w1
      MkIORes _ w3 = prim__arraySet meta 1 cap0 w2
      MkIORes bufRef w4 = prim__newArray 1 slots w3
  in MkIORes (build meta bufRef) w4

-- The slow path alone takes the backing reference into a resize. Both
-- paths pass the resulting slots and the world directly to the writer.
appendSlot : ArrayData Int -> ArrayData (Maybe a) -> Int -> a -> PrimIO Nat
appendSlot meta slots len x w =
  let MkIORes _ w1 = prim__arraySet slots len (Just x) w
      MkIORes _ w2 = prim__arraySet meta 0 (len + 1) w1
  in MkIORes (cast len) w2

pushVecPrim : ArrayData Int -> ArrayData (ArrayData (Maybe a)) -> a -> PrimIO Nat
pushVecPrim meta bufRef x w =
  let MkIORes len w1 = prim__arrayGet meta 0 w
      MkIORes cap w2 = prim__arrayGet meta 1 w1
  in if len < cap
       then let MkIORes slots w3 = prim__arrayGet bufRef 0 w2
            in appendSlot meta slots len x w3
       else let MkIORes slots w3 = growCapPrim meta bufRef len cap (S (cast len)) w2
            in appendSlot meta slots len x w3

popVecPrim : ArrayData Int -> ArrayData (ArrayData (Maybe a)) -> PrimIO (Maybe a)
popVecPrim meta bufRef w =
  let MkIORes len w1 = prim__arrayGet meta 0 w
  in if len <= 0
       then MkIORes Nothing w1
       else
         let k = len - 1
             MkIORes slots w2 = prim__arrayGet bufRef 0 w1
             MkIORes val w3 = prim__arrayGet slots k w2
             MkIORes _ w4 = prim__arraySet slots k Nothing w3
             MkIORes _ w5 = prim__arraySet meta 0 k w4
         in MkIORes val w5

lookupSlotPrim : ArrayData Int -> ArrayData (ArrayData (Maybe a)) -> Nat -> PrimIO (Maybe a)
lookupSlotPrim meta bufRef i w =
  let MkIORes len w1 = prim__arrayGet meta 0 w
  in if i < cast len
       then let MkIORes slots w2 = prim__arrayGet bufRef 0 w1
            in prim__arrayGet slots (cast i) w2
       else MkIORes Nothing w1

replaceVecPrim : ArrayData Int -> ArrayData (ArrayData (Maybe a)) -> Nat -> a -> PrimIO (Maybe a)
replaceVecPrim meta bufRef i x w =
  let MkIORes len w1 = prim__arrayGet meta 0 w
  in if i < cast len
       then let MkIORes slots w2 = prim__arrayGet bufRef 0 w1
                slot = cast {to = Int} i
                MkIORes old w3 = prim__arrayGet slots slot w2
                MkIORes _ w4 = prim__arraySet slots slot (Just x) w3
            in MkIORes old w4
       else MkIORes Nothing w1

clearLivePrim : ArrayData Int -> ArrayData (ArrayData (Maybe a)) -> PrimIO Int
clearLivePrim meta bufRef w =
  let MkIORes len w1 = prim__arrayGet meta 0 w
  in if len <= 0
       then MkIORes 0 w1
       else let MkIORes slots w2 = prim__arrayGet bufRef 0 w1
                MkIORes _ w3 = fillSlots slots 0 (cast len) Nothing w2
                MkIORes _ w4 = prim__arraySet meta 0 0 w3
            in MkIORes 0 w4

collectVecBack : ArrayData (Maybe a) -> (slot : Int) -> (left : Nat) -> List a -> PrimIO (List a)
collectVecBack _ _ Z acc w = MkIORes acc w
collectVecBack slots slot (S left) acc w =
  let MkIORes mv w1 = prim__arrayGet slots slot w
      acc1 = case mv of Just x => x :: acc; Nothing => acc
  in collectVecBack slots (slot - 1) left acc1 w1

toListVecPrim : ArrayData Int -> ArrayData (ArrayData (Maybe a)) -> PrimIO (List a)
toListVecPrim meta bufRef w =
  let MkIORes len w1 = prim__arrayGet meta 0 w
  in if len <= 0
       then MkIORes [] w1
       else let MkIORes slots w2 = prim__arrayGet bufRef 0 w1
            in collectVecBack slots (len - 1) (cast len) [] w2

fillListSlots : ArrayData (Maybe a) -> (slot : Int) -> List a -> PrimIO ()
fillListSlots _ _ [] w = MkIORes () w
fillListSlots slots slot (x :: xs) w =
  let MkIORes _ w1 = prim__arraySet slots slot (Just x) w
  in fillListSlots slots (slot + 1) xs w1

fromListVecPrim : List a -> PrimIO (STVec s a)
fromListVecPrim xs w =
  let len = cast {to = Int} (length xs)
      cap0 = if len < 4 then 4 else len
      MkIORes slots w1 = prim__newArray cap0 Nothing w
      MkIORes () w2 = fillListSlots slots 0 xs w1
      MkIORes meta w3 = prim__newArray 2 len w2
      MkIORes _ w4 = prim__arraySet meta 1 cap0 w3
      MkIORes bufRef w5 = prim__newArray 1 slots w4
  in MkIORes (MkSTVec meta bufRef) w5

||| Allocate an empty growable vector with initial capacity hint `initCap`.
export
newSTVec : Nat -> ST s (STVec s a)
newSTVec initCap = MkST (\st => MkSTRes (unsafePerformIO (fromPrim (newSlotsPrim MkSTVec initCap))) st)

||| Current number of elements in the vector.
export
lenSTVec : STVec s a -> ST s Nat
lenSTVec (MkSTVec meta _) = MkST (\st =>
  MkSTRes (cast (unsafePerformIO (fromPrim (prim__arrayGet meta 0)))) st)

||| Append `x` in O(1) amortized time, returning its index.
export
pushSTVec : STVec s a -> a -> ST s Nat
pushSTVec (MkSTVec lenRef bufRef) x = MkST (\st =>
  MkSTRes (unsafePerformIO (fromPrim (pushVecPrim lenRef bufRef x))) st)

||| Remove and return the last element, or `Nothing` if empty.
export
popSTVec : STVec s a -> ST s (Maybe a)
popSTVec (MkSTVec lenRef bufRef) = MkST (\st =>
  MkSTRes (unsafePerformIO (fromPrim (popVecPrim lenRef bufRef))) st)

||| Bounds-checked element read at index `i`.
export
readSTVec : STVec s a -> Nat -> ST s (Maybe a)
readSTVec (MkSTVec lenRef bufRef) i = MkST (\st =>
  MkSTRes (unsafePerformIO (fromPrim (lookupSlotPrim lenRef bufRef i))) st)

||| Replace a live element, returning the displaced value. An absent index
||| returns Nothing and leaves the vector unchanged.
export
replaceSTVec : STVec s a -> Nat -> a -> ST s (Maybe a)
replaceSTVec (MkSTVec lenRef bufRef) i x = MkST (\st =>
  MkSTRes (unsafePerformIO (fromPrim (replaceVecPrim lenRef bufRef i x))) st)

||| Remove all elements, releasing references in every live slot while keeping
||| the allocated capacity.
export
clearSTVec : STVec s a -> ST s ()
clearSTVec (MkSTVec lenRef bufRef) = MkST (\st =>
  seqUnit (unsafePerformIO (fromPrim (clearLivePrim lenRef bufRef))) st)

||| Materialize the vector's elements in order as a `List`.
export
toListSTVec : STVec s a -> ST s (List a)
toListSTVec (MkSTVec lenRef bufRef) = MkST (\st =>
  MkSTRes (unsafePerformIO (fromPrim (toListVecPrim lenRef bufRef))) st)

||| Build a mutable vector from a `List` in one allocation pass.
export
fromListSTVec : List a -> ST s (STVec s a)
fromListSTVec xs = MkST (\st =>
  MkSTRes (unsafePerformIO (fromPrim (fromListVecPrim xs))) st)

------------------------------------------------------------------------------
-- STTable: O(1) Dense Growable Nat -> Maybe a Slot Table
------------------------------------------------------------------------------

||| Dense growable `Nat`-keyed slot table scoped to region `s`. Tracks the
||| high-water mark `hi` (one past the greatest inserted key) so `clearST`,
||| `toListST`, `foldST`, and geometric growth touch only `[0, hi)`.
export
data STTable : (0 s : Type) -> Type -> Type where
  MkSTTable : (meta : ArrayData Int) -> (bufRef : ArrayData (ArrayData (Maybe a))) -> STTable s a

putTablePrim : ArrayData Int -> ArrayData (ArrayData (Maybe a)) -> Int -> Nat -> a -> PrimIO Int
putTablePrim meta bufRef hi k v w =
  let MkIORes cap w2 = prim__arrayGet meta 1 w
  in if k < cast cap
       then let ki = cast {to = Int} k
                MkIORes slots w3 = prim__arrayGet bufRef 0 w2
                MkIORes _ w4 = prim__arraySet slots ki (Just v) w3
                need = ki + 1
            in if need > hi
                 then let MkIORes _ w5 = prim__arraySet meta 0 need w4 in MkIORes 0 w5
                 else MkIORes 0 w4
       else let MkIORes slots w3 = growCapPrim meta bufRef hi cap (S k) w2
                ki = cast {to = Int} k
                MkIORes _ w4 = prim__arraySet slots ki (Just v) w3
                MkIORes _ w5 = prim__arraySet meta 0 (ki + 1) w4
            in MkIORes 0 w5

insertTablePrim : ArrayData Int -> ArrayData (ArrayData (Maybe a)) -> Nat -> a -> PrimIO Int
insertTablePrim meta bufRef k v w =
  let MkIORes hi w1 = prim__arrayGet meta 0 w in putTablePrim meta bufRef hi k v w1

deleteTablePrim : ArrayData Int -> ArrayData (ArrayData (Maybe a)) -> Nat -> PrimIO Int
deleteTablePrim meta bufRef k w =
  let MkIORes hi w1 = prim__arrayGet meta 0 w
  in if k < cast hi
       then let MkIORes slots w2 = prim__arrayGet bufRef 0 w1
                MkIORes _ w3 = prim__arraySet slots (cast k) Nothing w2
            in MkIORes 0 w3
       else MkIORes 0 w1

-- Below hi the slot exists, but a gap or a deletion still reads Nothing.
-- Its replacement cannot change hi. Only a new entry beyond it can grow.
modifyTablePrim : ArrayData Int -> ArrayData (ArrayData (Maybe a)) -> Nat -> (Maybe a -> Maybe a) -> PrimIO Int
modifyTablePrim meta bufRef k f w =
  let MkIORes hi w1 = prim__arrayGet meta 0 w
  in if k < cast hi
       then let ki = cast {to = Int} k
                MkIORes slots w2 = prim__arrayGet bufRef 0 w1
                MkIORes cur w3 = prim__arrayGet slots ki w2
                MkIORes _ w4 = prim__arraySet slots ki (f cur) w3
            in MkIORes 0 w4
       else case f Nothing of
              Nothing => MkIORes 0 w1
              Just v => putTablePrim meta bufRef hi k v w1

collectTableBack : ArrayData (Maybe a) -> Int -> Nat -> List (Nat, a) -> PrimIO (List (Nat, a))
collectTableBack _ _ Z acc w = MkIORes acc w
collectTableBack slots slot (S left) acc w =
  let MkIORes mv w1 = prim__arrayGet slots slot w
      acc1 = case mv of Just v => (left, v) :: acc; Nothing => acc
  in collectTableBack slots (slot - 1) left acc1 w1

toListTablePrim : ArrayData Int -> ArrayData (ArrayData (Maybe a)) -> PrimIO (List (Nat, a))
toListTablePrim meta bufRef w =
  let MkIORes hi w1 = prim__arrayGet meta 0 w
  in if hi <= 0
       then MkIORes [] w1
       else let MkIORes slots w2 = prim__arrayGet bufRef 0 w1
            in collectTableBack slots (hi - 1) (cast hi) [] w2

foldSlotsFrom : Nat -> (acc -> Nat -> a -> acc) -> acc -> ArrayData Int -> ArrayData (ArrayData (Maybe a)) -> PrimIO acc
foldSlotsFrom start f z meta bufRef w =
  let MkIORes hi w1 = prim__arrayGet meta 0 w
      MkIORes slots w2 = prim__arrayGet bufRef 0 w1
  in foldSlots (\acc, i, mv => case mv of Just v => f acc i v; Nothing => acc)
               slots start (cast start) (minus (cast hi) start) z w2

||| Fold the suffix starting at a saved length in one state transition.
export
foldSTVecFrom : Nat -> (acc -> Nat -> a -> acc) -> acc -> STVec s a -> ST s acc
foldSTVecFrom start f z (MkSTVec lenRef bufRef) = MkST (\st =>
  MkSTRes (unsafePerformIO (fromPrim (foldSlotsFrom start f z lenRef bufRef))) st)

||| Allocate an empty dense `Nat`-keyed table with initial slot hint `initCap`.
export
newSTTable : Nat -> ST s (STTable s a)
newSTTable initCap = MkST (\st => MkSTRes (unsafePerformIO (fromPrim (newSlotsPrim MkSTTable initCap))) st)

||| O(1) lookup by `Nat` key.
export
lookupST : STTable s a -> Nat -> ST s (Maybe a)
lookupST (MkSTTable hiRef bufRef) k = MkST (\st =>
  MkSTRes (unsafePerformIO (fromPrim (lookupSlotPrim hiRef bufRef k))) st)

||| O(1)-amortized insert/overwrite at `Nat` key `k`.
export
insertST : STTable s a -> Nat -> a -> ST s ()
insertST (MkSTTable hiRef bufRef) k v = MkST (\st =>
  seqUnit (unsafePerformIO (fromPrim (insertTablePrim hiRef bufRef k v))) st)

||| O(1) delete at `Nat` key `k`, immediately releasing any stored value.
export
deleteST : STTable s a -> Nat -> ST s ()
deleteST (MkSTTable hiRef bufRef) k = MkST (\st =>
  seqUnit (unsafePerformIO (fromPrim (deleteTablePrim hiRef bufRef k))) st)

||| O(1) membership test for key `k`.
export
containsST : STTable s a -> Nat -> ST s Bool
containsST (MkSTTable hiRef bufRef) k = MkST (\st =>
  let present = case unsafePerformIO (fromPrim (lookupSlotPrim hiRef bufRef k)) of
                  Just _ => True
                  Nothing => False
  in MkSTRes present st)

||| O(1)-amortized alter/upsert/delete at key `k` in one pass.
export
modifyST : STTable s a -> Nat -> (Maybe a -> Maybe a) -> ST s ()
modifyST (MkSTTable hiRef bufRef) k f = MkST (\st =>
  seqUnit (unsafePerformIO (fromPrim (modifyTablePrim hiRef bufRef k f))) st)

||| Remove all entries from `[0, hi)`, releasing all stored references and
||| resetting the high-water mark to 0.
export
clearST : STTable s a -> ST s ()
clearST (MkSTTable hiRef bufRef) = MkST (\st =>
  seqUnit (unsafePerformIO (fromPrim (clearLivePrim hiRef bufRef))) st)

||| All present `(key, value)` pairs in ascending key order.
export
toListST : STTable s a -> ST s (List (Nat, a))
toListST (MkSTTable hiRef bufRef) = MkST (\st =>
  MkSTRes (unsafePerformIO (fromPrim (toListTablePrim hiRef bufRef))) st)

||| Left fold over all present `(key, value)` pairs in ascending key order.
export
foldST : (acc -> Nat -> a -> acc) -> acc -> STTable s a -> ST s acc
foldST f z (MkSTTable hiRef bufRef) = MkST (\st =>
  MkSTRes (unsafePerformIO (fromPrim (foldSlotsFrom 0 f z hiRef bufRef))) st)

------------------------------------------------------------------------------
-- STBitSet: Packed 64-Bits-Per-Word Dense Bitset
------------------------------------------------------------------------------

||| Dense packed `Bits64` bitset over `[0, nBits)`, storing 64 bits per word.
||| Bits at or above `nBits` are never set, so trailing high bits in the final
||| word stay zero and whole-word scans need no end mask.
export
data STBitSet : (0 s : Type) -> Type where
  MkSTBitSet : (nBits : Nat) -> (nWords : Nat) -> (words : ArrayData Bits64) -> STBitSet s

wordsForBits : Nat -> Nat
wordsForBits nBits = divNatNZ (nBits + 63) 64 ItIsSucc

||| Count the set bits in parallel lanes, keeping the result in a
||| register until a consumer actually needs a natural number.
export
countBits64 : Bits64 -> Bits64
countBits64 x0 =
  let x1 = x0 - prim__and_Bits64 (prim__shr_Bits64 x0 1) 0x5555555555555555
      x2 = prim__and_Bits64 x1 0x3333333333333333 + prim__and_Bits64 (prim__shr_Bits64 x1 2) 0x3333333333333333
      x3 = prim__and_Bits64 (x2 + prim__shr_Bits64 x2 4) 0x0f0f0f0f0f0f0f0f
  in prim__shr_Bits64 (x3 * 0x0101010101010101) 56

setBitPrim : ArrayData Bits64 -> Int -> Bits64 -> PrimIO Int
setBitPrim words wi mask w =
  let MkIORes cur w1 = prim__arrayGet words wi w
      MkIORes _ w2 = prim__arraySet words wi (prim__or_Bits64 cur mask) w1
  in MkIORes 0 w2

clearBitPrim : ArrayData Bits64 -> Int -> Bits64 -> PrimIO Int
clearBitPrim words wi mask w =
  let MkIORes cur w1 = prim__arrayGet words wi w
      MkIORes _ w2 = prim__arraySet words wi (prim__and_Bits64 cur (prim__xor_Bits64 0xffffffffffffffff mask)) w1
  in MkIORes 0 w2

testBitPrim : ArrayData Bits64 -> Int -> Bits64 -> PrimIO Bool
testBitPrim words wi mask w =
  let MkIORes cur w1 = prim__arrayGet words wi w
  in MkIORes (prim__and_Bits64 cur mask /= 0) w1

tailMask : Nat -> Bits64
tailMask nBits =
  let rem = modNatNZ nBits 64 ItIsSucc
  in if rem == 0 then 0xffffffffffffffff else prim__shl_Bits64 1 (cast rem) - 1

unionWordsPrim : ArrayData Bits64 -> ArrayData Bits64 -> (slot : Int) -> (left : Nat) -> Bits64 -> PrimIO Int
unionWordsPrim _ _ _ Z _ w = MkIORes 0 w
unionWordsPrim dst src slot (S Z) lastMask w =
  let MkIORes d w1 = prim__arrayGet dst slot w
      MkIORes s w2 = prim__arrayGet src slot w1
      MkIORes _ w3 = prim__arraySet dst slot (prim__or_Bits64 d (prim__and_Bits64 s lastMask)) w2
  in MkIORes 0 w3
unionWordsPrim dst src slot (S left) lastMask w =
  let MkIORes d w1 = prim__arrayGet dst slot w
      MkIORes s w2 = prim__arrayGet src slot w1
      MkIORes _ w3 = prim__arraySet dst slot (prim__or_Bits64 d s) w2
  in unionWordsPrim dst src (slot + 1) left lastMask w3

unionWordsChangedPrim : ArrayData Bits64 -> ArrayData Bits64 -> (slot : Int) -> (left : Nat) ->
                        Bits64 -> Bool -> PrimIO Bool
unionWordsChangedPrim _ _ _ Z _ changed w = MkIORes changed w
unionWordsChangedPrim dst src slot (S Z) lastMask changed w =
  let MkIORes d w1 = prim__arrayGet dst slot w
      MkIORes s w2 = prim__arrayGet src slot w1
      u = prim__or_Bits64 d (prim__and_Bits64 s lastMask)
  in if u /= d
       then let MkIORes _ w3 = prim__arraySet dst slot u w2 in MkIORes True w3
       else MkIORes changed w2
unionWordsChangedPrim dst src slot (S left) lastMask changed w =
  let MkIORes d w1 = prim__arrayGet dst slot w
      MkIORes s w2 = prim__arrayGet src slot w1
      u = prim__or_Bits64 d s
  in if u /= d
       then let MkIORes _ w3 = prim__arraySet dst slot u w2
            in unionWordsChangedPrim dst src (slot + 1) left lastMask True w3
       else unionWordsChangedPrim dst src (slot + 1) left lastMask changed w2

intersectWordsPrim : ArrayData Bits64 -> ArrayData Bits64 -> (slot : Int) -> (common, tailClear : Nat) -> PrimIO Int
intersectWordsPrim dst _ slot Z tailClear w = fillSlots dst slot tailClear 0 w
intersectWordsPrim dst src slot (S left) tailClear w =
  let MkIORes d w1 = prim__arrayGet dst slot w
      MkIORes s w2 = prim__arrayGet src slot w1
      MkIORes _ w3 = prim__arraySet dst slot (prim__and_Bits64 d s) w2
  in intersectWordsPrim dst src (slot + 1) left tailClear w3

isEmptyWordsPrim : ArrayData Bits64 -> (slot : Int) -> (left : Nat) -> PrimIO Bool
isEmptyWordsPrim _ _ Z w = MkIORes True w
isEmptyWordsPrim words slot (S left) w =
  let MkIORes x w1 = prim__arrayGet words slot w
  in if x /= 0 then MkIORes False w1 else isEmptyWordsPrim words (slot + 1) left w1

countWordsPrim : ArrayData Bits64 -> (slot : Int) -> (left : Nat) -> Nat -> PrimIO Nat
countWordsPrim _ _ Z acc w = MkIORes acc w
countWordsPrim words slot (S left) acc w =
  let MkIORes x w1 = prim__arrayGet words slot w
  in countWordsPrim words (slot + 1) left (acc + cast (countBits64 x)) w1

||| Trailing zero count for any nonzero `Bits64` (`0..63`) via `(w & -w) - 1`.
ctzNonZero64 : Bits64 -> Int
ctzNonZero64 w =
  let lowBit = prim__and_Bits64 w (0 - w)
  in cast (countBits64 (lowBit - 1))

%inline
readWordST : ArrayData Bits64 -> Int -> ST s Bits64
readWordST words slot = MkST (\st =>
  MkSTRes (unsafePerformIO (fromPrim (prim__arrayGet words slot))) st)

forEachBitInWord : (base : Int) -> (word : Bits64) -> (left : Nat) ->
                   (Nat -> ST s ()) -> ST s ()
forEachBitInWord _ _ Z _ = pureST ()
forEachBitInWord base word (S left) f =
  if word == 0
    then pureST ()
    else let bit = base + ctzNonZero64 word
             next = prim__and_Bits64 word (word - 1)
         in stBind (f (cast bit)) (\_ => forEachBitInWord base next left f)

forEachWordGo : ArrayData Bits64 -> (slot : Int) -> (base : Int) -> (left : Nat) ->
                (Nat -> ST s ()) -> ST s ()
forEachWordGo _ _ _ Z _ = pureST ()
forEachWordGo words slot base (S left) f =
  stBind (readWordST words slot) (\word =>
    if word == 0
      then forEachWordGo words (slot + 1) (base + 64) left f
      else stBind (forEachBitInWord base word 64 f) (\_ =>
             forEachWordGo words (slot + 1) (base + 64) left f))

||| Allocate an empty dense bitset covering bits `[0, nBits)`.
export
newSTBitSet : Nat -> ST s (STBitSet s)
newSTBitSet nBits = MkST (\st =>
  let nw = wordsForBits nBits
      words = unsafePerformIO (fromPrim (prim__newArray (cast nw) (the Bits64 0)))
  in MkSTRes (MkSTBitSet nBits nw words) st)

||| Number of bit positions covered by this bitset.
export
bitSetCap : STBitSet s -> Nat
bitSetCap (MkSTBitSet nBits _ _) = nBits

||| Set bit `b` in O(1); out-of-range indices are ignored.
%inline
bitSlot : Nat -> (Int, Bits64)
bitSlot b = let bw = cast {to = Bits64} b in (cast (prim__shr_Bits64 bw 6), prim__shl_Bits64 1 (prim__and_Bits64 bw 63))

export
setBitST : STBitSet s -> Nat -> ST s ()
setBitST (MkSTBitSet nBits _ words) b = MkST (\st =>
  if b < nBits then let (wi, m) = bitSlot b in seqUnit (unsafePerformIO (fromPrim (setBitPrim words wi m))) st
  else MkSTRes () st)

||| Clear bit `b` in O(1); out-of-range indices are ignored.
export
clearBitST : STBitSet s -> Nat -> ST s ()
clearBitST (MkSTBitSet nBits _ words) b = MkST (\st =>
  if b < nBits then let (wi, m) = bitSlot b in seqUnit (unsafePerformIO (fromPrim (clearBitPrim words wi m))) st
  else MkSTRes () st)

||| Test bit `b` in O(1); out-of-range indices return `False`.
export
testBitST : STBitSet s -> Nat -> ST s Bool
testBitST (MkSTBitSet nBits _ words) b = MkST (\st =>
  if b < nBits then let (wi, m) = bitSlot b in MkSTRes (unsafePerformIO (fromPrim (testBitPrim words wi m))) st
  else MkSTRes False st)

||| Compute `dst := dst | src` word-by-word in place, masking any bits beyond
||| `dst`'s capacity so trailing high bits remain zero.
export
unionInPlaceST : STBitSet s -> STBitSet s -> ST s ()
unionInPlaceST (MkSTBitSet dstN dstW dst) (MkSTBitSet srcN srcW src) = MkST (\st =>
  let mask = if dstN < srcN then tailMask dstN else 0xffffffffffffffff
  in seqUnit (unsafePerformIO (fromPrim (unionWordsPrim dst src 0 (min dstW srcW) mask))) st)

||| Compute `dst := dst | src` in place, returning `True` iff any new bit was set.
export
unionInPlaceChangedST : STBitSet s -> STBitSet s -> ST s Bool
unionInPlaceChangedST (MkSTBitSet dstN dstW dst) (MkSTBitSet srcN srcW src) = MkST (\st =>
  let mask = if dstN < srcN then tailMask dstN else 0xffffffffffffffff
  in MkSTRes (unsafePerformIO (fromPrim (unionWordsChangedPrim dst src 0 (min dstW srcW) mask False))) st)

||| Compute `dst := dst & src` word-by-word in place, clearing any words in
||| `dst` beyond `src`'s length.
export
intersectInPlaceST : STBitSet s -> STBitSet s -> ST s ()
intersectInPlaceST (MkSTBitSet _ dstW dst) (MkSTBitSet _ srcW src) = MkST (\st =>
  let common = min dstW srcW
      tailClear = minus dstW common
  in seqUnit (unsafePerformIO (fromPrim (intersectWordsPrim dst src 0 common tailClear))) st)

||| Clear every bit in O(nBits / 64).
export
clearAllST : STBitSet s -> ST s ()
clearAllST (MkSTBitSet _ nw words) = MkST (\st =>
  seqUnit (unsafePerformIO (fromPrim (fillSlots words 0 nw 0))) st)

||| `True` iff no bit is set, scanning 64 bits per step.
export
isEmptyST : STBitSet s -> ST s Bool
isEmptyST (MkSTBitSet _ nw words) = MkST (\st =>
  MkSTRes (unsafePerformIO (fromPrim (isEmptyWordsPrim words 0 nw))) st)

||| Population count of all set bits using branchless 64-bit SWAR popcount.
export
countBitsST : STBitSet s -> ST s Nat
countBitsST (MkSTBitSet _ nw words) = MkST (\st =>
  MkSTRes (unsafePerformIO (fromPrim (countWordsPrim words 0 nw 0))) st)

||| Invoke `f b` for every set bit `b` in ascending order, skipping empty
||| 64-bit words in one check.
export
forEachBitST : STBitSet s -> (Nat -> ST s ()) -> ST s ()
forEachBitST (MkSTBitSet _ nw words) f = forEachWordGo words 0 0 nw f

------------------------------------------------------------------------------
-- STHashMap: Cache-Friendly Open-Addressed Flat Hash Map
------------------------------------------------------------------------------

||| Open-addressed flat hash map scoped to region `s`. Backed by
||| `Linear.ST.HashMap` (7-bit SwissTable fingerprint bytes + parallel `Maybe`
||| key/value arrays + Knuth backward-shift deletion with zero tombstones).
export
data STHashMap : (0 s : Type) -> Type -> Type -> Type where
  MkSTHashMap : HashMap k v -> STHashMap s k v

||| Allocate an open-addressed hash map with custom `hash` and `eq` functions.
export
newSTHashMap : (hash : k -> Bits64) -> (eq : k -> k -> Bool) -> (initCap : Nat) ->
               ST s (STHashMap s k v)
newSTHashMap hash eq initCap = MkST (\st =>
  MkSTRes (MkSTHashMap (unsafePerformIO (fromPrim (newHashMapPrim hash eq initCap)))) st)

||| Allocate an open-addressed hash map keyed by `String` (FNV-1a, zero `unpack`).
export
newSTStrHashMap : (initCap : Nat) -> ST s (STHashMap s String v)
newSTStrHashMap initCap = newSTHashMap hashString (==) initCap

||| Allocate an open-addressed hash map keyed by machine `Int` (SplitMix64).
export
newSTIntHashMap : (initCap : Nat) -> ST s (STHashMap s Int v)
newSTIntHashMap initCap = newSTHashMap hashInt (==) initCap

||| Current number of live entries in the map.
export
sizeSTHashMap : STHashMap s k v -> ST s Nat
sizeSTHashMap (MkSTHashMap m) = MkST (\st =>
  MkSTRes (unsafePerformIO (fromPrim (sizeHashMapPrim m))) st)

||| Current power-of-2 bucket capacity.
export
capacitySTHashMap : STHashMap s k v -> ST s Nat
capacitySTHashMap (MkSTHashMap m) = MkST (\st =>
  MkSTRes (unsafePerformIO (fromPrim (capHashMapPrim m))) st)

||| O(1)-expected lookup by key.
export
lookupSTHashMap : STHashMap s k v -> k -> ST s (Maybe v)
lookupSTHashMap (MkSTHashMap m) k = MkST (\st =>
  MkSTRes (unsafePerformIO (fromPrim (lookupHashMapPrim m k))) st)

||| O(1)-expected membership test.
export
containsSTHashMap : STHashMap s k v -> k -> ST s Bool
containsSTHashMap (MkSTHashMap m) k = MkST (\st =>
  let present = case unsafePerformIO (fromPrim (lookupHashMapPrim m k)) of
                  Just _  => True
                  Nothing => False
  in MkSTRes present st)

||| O(1)-amortized insert or overwrite.
export
insertSTHashMap : STHashMap s k v -> k -> v -> ST s ()
insertSTHashMap (MkSTHashMap m) k v = MkST (\st =>
  seqUnit (unsafePerformIO (fromPrim (insertHashMapPrim m k v))) st)

||| O(1)-expected backward-shift delete (zero tombstones; releases refs immediately).
export
deleteSTHashMap : STHashMap s k v -> k -> ST s ()
deleteSTHashMap (MkSTHashMap m) k = MkST (\st =>
  seqUnit (unsafePerformIO (fromPrim (deleteHashMapPrim m k))) st)

||| Update, insert, or delete the entry for `k` via `f`.
export
modifySTHashMap : STHashMap s k v -> k -> (Maybe v -> Maybe v) -> ST s ()
modifySTHashMap (MkSTHashMap m) k f = MkST (\st =>
  seqUnit (unsafePerformIO (fromPrim (modifyHashMapPrim m k f))) st)

||| Clear all entries, releasing references while retaining bucket capacity.
export
clearSTHashMap : STHashMap s k v -> ST s ()
clearSTHashMap (MkSTHashMap m) = MkST (\st =>
  seqUnit (unsafePerformIO (fromPrim (clearHashMapPrim m))) st)

||| Left fold over all live entries in bucket order.
export
foldSTHashMap : (acc -> k -> v -> acc) -> acc -> STHashMap s k v -> ST s acc
foldSTHashMap f z (MkSTHashMap m) = MkST (\st =>
  MkSTRes (unsafePerformIO (fromPrim (foldHashMapPrim f z m))) st)

||| Materialize all live `(key, value)` pairs as a `List`.
export
toListSTHashMap : STHashMap s k v -> ST s (List (k, v))
toListSTHashMap (MkSTHashMap m) = MkST (\st =>
  MkSTRes (unsafePerformIO (fromPrim (toListHashMapPrim m))) st)

------------------------------------------------------------------------------
-- Scoped Zero-Copy Read-Only Borrows
------------------------------------------------------------------------------

||| An unrestricted read-only borrow handle scoped to region `s`. Carries the
||| borrowed length and an erased proof tying the region state `s` to the
||| uniquely owned linear container, so reads happen in O(1) directly on the
||| linear array/vector without copying or reference leaks.
export
data Borrow : (0 s : Type) -> Type -> Type where
  MkBorrowArray : (len : Nat) -> (0 eq : s = LArray [<len] a) -> Borrow s (LArray [<len] a)
  MkBorrowVec   : (len : Nat) -> (0 eq : s = Vec len a) -> Borrow s (Vec len a)

||| Borrow a uniquely owned 1D `LArray` read-only inside an `ST` computation,
||| returning the result and the same unique `LArray` with zero copy.
export
withBorrowArray : (1 arr : LArray [<n] a) ->
                  ((0 s : Type) -> Borrow s (LArray [<n] a) -> ST s b) ->
                  Res b (const (LArray [<n] a))
withBorrowArray arr k =
  let ex # arr1 = LArray.shape arr
      Val len = extLenS ex
      MkSTRes res arr2 = execST (k (LArray [<len] a) (MkBorrowArray len Refl)) arr1
  in res # arr2

||| Borrow a uniquely owned linear `Vec` read-only inside an `ST` computation,
||| returning the result and the same unique `Vec` with zero copy.
export
withBorrowVec : (1 v : Vec n a) ->
                ((0 s : Type) -> Borrow s (Vec n a) -> ST s b) ->
                Res b (const (Vec n a))
withBorrowVec v k =
  let Val len # v1 = Linear.Vec.size v
      MkSTRes res v2 = execST (k (Vec len a) (MkBorrowVec len Refl)) v1
  in res # v2

||| Read element `i` from a borrowed `LArray`, proven in bounds by erased `ok`.
export
readBorrow : Borrow s (LArray [<n] a) -> (i : Nat) -> {auto 0 ok : LT i n} -> ST s a
readBorrow (MkBorrowArray _ Refl) i @{ok} = MkST (\arr =>
  let x # arr1 = LArray.read1 arr (natToFinLT i {prf = ok})
  in MkSTRes x arr1)

||| Read element `i` from a borrowed `LArray` using a `Fin n` index.
export
readBorrowFin : Borrow s (LArray [<n] a) -> Fin n -> ST s a
readBorrowFin (MkBorrowArray _ Refl) i = MkST (\arr =>
  let x # arr1 = LArray.read1 arr i
  in MkSTRes x arr1)

||| Bounds-checked read from a borrowed `LArray` at a dynamic `Nat` index.
export
readBorrowArrayNat : Borrow s (LArray [<n] a) -> Nat -> ST s (Maybe a)
readBorrowArrayNat (MkBorrowArray len Refl) i = MkST (\arr =>
  case choose (i < len) of
    Left lt =>
      let x # arr1 = LArray.read1 arr (natToFinLt i @{lt})
      in MkSTRes (Just x) arr1
    Right _ => MkSTRes Nothing arr)

||| Length of a borrowed `LArray` in O(1) pure time.
export
lenBorrowArray : Borrow s (LArray [<n] a) -> Nat
lenBorrowArray (MkBorrowArray len _) = len

||| Read element `i` from a borrowed `Vec`, proven in bounds by erased `ok`.
export
readBorrowVec : Borrow s (Vec n a) -> (i : Nat) -> {auto 0 ok : LT i n} -> ST s a
readBorrowVec (MkBorrowVec _ Refl) i @{ok} = MkST (\v =>
  let x # v1 = Linear.Vec.read v (natToFinLT i {prf = ok})
  in MkSTRes x v1)

||| Read element `i` from a borrowed `Vec` using a `Fin n` index.
export
readBorrowVecFin : Borrow s (Vec n a) -> Fin n -> ST s a
readBorrowVecFin (MkBorrowVec _ Refl) i = MkST (\v =>
  let x # v1 = Linear.Vec.read v i
  in MkSTRes x v1)

||| Bounds-checked read from a borrowed `Vec` at a dynamic `Nat` index.
export
readBorrowVecNat : Borrow s (Vec n a) -> Nat -> ST s (Maybe a)
readBorrowVecNat (MkBorrowVec len Refl) i = MkST (\v =>
  case choose (i < len) of
    Left lt =>
      let x # v1 = Linear.Vec.read v (natToFinLt i @{lt})
      in MkSTRes (Just x) v1
    Right _ => MkSTRes Nothing v)

||| Length of a borrowed `Vec` in O(1) pure time.
export
lenBorrowVec : Borrow s (Vec n a) -> Nat
lenBorrowVec (MkBorrowVec len _) = len

------------------------------------------------------------------------------
-- Strictly Tail-Recursive Loop Combinators
------------------------------------------------------------------------------

forRangeGo : (i, left : Nat) -> (Nat -> ST s ()) -> ST s ()
forRangeGo _ Z _ = pureST ()
forRangeGo i (S left) f = stBind (f i) (\_ => forRangeGo (S i) left f)

||| Run `f i` for every `i` in the half-open interval `[lo, hi)`.
export %inline
forRangeST : (lo, hi : Nat) -> (Nat -> ST s ()) -> ST s ()
forRangeST lo hi f = MkST (\st => execST (forRangeGo lo (minus hi lo) f) st)

||| Run `f i` in descending order `hi - 1, hi - 2, ..., 0`.
export
forDownST : (hi : Nat) -> (Nat -> ST s ()) -> ST s ()
forDownST Z _ = pureST ()
forDownST (S k) f = stBind (f k) (\_ => forDownST k f)

||| Run `f x` for each element `x` of a list in order.
export
forEachST : List a -> (a -> ST s ()) -> ST s ()
forEachST [] _ = pureST ()
forEachST (x :: xs) f = stBind (f x) (\_ => forEachST xs f)

foldRangeGo : (i, left : Nat) -> acc -> (acc -> Nat -> ST s acc) -> ST s acc
foldRangeGo _ Z acc _ = pureST acc
foldRangeGo i (S left) acc f = stBind (f acc i) (\acc1 => foldRangeGo (S i) left acc1 f)

||| Fold `f` across the half-open interval `[lo, hi)` starting from `init`.
export %inline
foldRangeST : (lo, hi : Nat) -> acc -> (acc -> Nat -> ST s acc) -> ST s acc
foldRangeST lo hi init f = MkST (\st => execST (foldRangeGo lo (minus hi lo) init f) st)

||| Repeatedly execute `cond` up to `fuel` times, stopping as soon as it
||| returns `False`.
export
whileFuelST : Nat -> ST s Bool -> ST s ()
whileFuelST Z _ = pureST ()
whileFuelST (S k) cond = stBind cond (\keepGoing => if keepGoing then whileFuelST k cond else pureST ())
