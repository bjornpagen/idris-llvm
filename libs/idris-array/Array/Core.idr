-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Arrays whose shape is in their type: the shapes, the two array types
||| and the handle a linear array is frozen behind, and the generating set
||| every other array function is written over.
|||
||| An array is a shape and an element at every index of it, in row-major
||| order. A shape is a snoc list of the axes' lengths, outermost first, so
||| that a function on the trailing cells finds its frame by unification.
||| An index holds a `Fin` per axis, so every index is inside its array by
||| type and a read checks nothing.
|||
||| Every function of the generating set has a body over base's primitive
||| arrays: that body is its one meaning, which both hosts run, and
||| idris-llvm lowers calls on them to the UOp array operations that
||| compute the same.
module Array.Core

import public Data.Fin
import Data.Fin.Properties
import Data.Fin.Split
import Data.IOArray.Prims
import Data.Nat
import Data.So
import Linear.Notation

%default total

export infixl 10 !!

------------------------------------------------------------------------------
-- Shapes
------------------------------------------------------------------------------

||| The lengths of an array's axes, outermost first.
public export
Shape : Type
Shape = SnocList Nat

||| The number of elements of an array of a shape: the product of its
||| lengths, 1 for a scalar.
public export
count : Shape -> Nat
count [<] = 1
count (s :< n) = count s * n

namespace Extents
  ||| A shape at run time. Its lengths are its index's, so a value of it is
  ||| the shape itself and cannot disagree with it.
  public export
  data Extents : Shape -> Type where
    Lin : Extents [<]
    (:<) : Extents s -> (n : Nat) -> Extents (s :< n)

namespace Index
  ||| A position in a shape: one `Fin` per axis, each below its length.
  public export
  data Index : Shape -> Type where
    Lin : Index [<]
    (:<) : Index s -> Fin n -> Index (s :< n)

namespace Cell
  ||| The form of an array's cells: how many trailing axes they take, their
  ||| lengths left to unification.
  public export
  data Cell : Shape -> Type where
    Lin : Cell [<]
    (:<) : Cell s -> (0 n : Nat) -> Cell (s :< n)

||| The number of elements of an array of these extents, at run time.
export
volume : Extents s -> Nat
volume [<] = 1
volume (e :< n) = volume e * n

||| The run-time count is the count of the shape.
export
0 volumeIsCount : (e : Extents s) -> volume e = count s
volumeIsCount [<] = Refl
volumeIsCount (e :< n) = cong (* n) (volumeIsCount e)

------------------------------------------------------------------------------
-- Positions
------------------------------------------------------------------------------

||| A product of successors is one.
0 bothOccupied : IsSucc a -> IsSucc b -> IsSucc (a * b)
bothOccupied ItIsSucc ItIsSucc = ItIsSucc

||| An axis that has a position has a length that is a successor.
0 positioned : Fin n -> IsSucc n
positioned FZ = ItIsSucc
positioned (FS _) = ItIsSucc

||| Extents that have an index have an element.
0 occupied : (e : Extents s) -> Index s -> IsSucc (volume e)
occupied [<] [<] = ItIsSucc
occupied (e :< _) (p :< j) = bothOccupied (occupied e p) (positioned j)

||| Extents with no element have no index: what one would read is absurd.
noElement : (0 e : Extents s) -> (0 empty : volume e = Z) -> (0 i : Index s) -> b
noElement e empty i = void (uninhabited (replace {p = IsSucc} empty (occupied e i)))

||| Where the elements of extents start: nowhere, since some axis has no
||| position, or at the first index, every axis at its first position.
data Start : Extents s -> Type where
  Elementless : (0 empty : volume e = Z) -> Start e
  From : {0 e : Extents s} -> Index s -> Start e

||| Where the elements of extents start, read off their lengths.
start : (e : Extents s) -> Start e
start [<] = From [<]
start (e :< Z) = Elementless (multZeroRightZero (volume e))
start (e :< S m) = case start e of
  Elementless empty => Elementless (cong (* S m) empty)
  From i => From (i :< FZ)

||| The index after `i` in row-major order, the last axis fastest; after the
||| last index, the first.
following : Extents s -> Index s -> Index s
following [<] [<] = [<]
following (e :< Z) (_ :< j) = absurd j
following (e :< S m) (p :< j) = case choose (S (finToNat j) < S m) of
  Left more => p :< natToFinLt (S (finToNat j)) @{more}
  Right _ => following e p :< FZ

||| The position of an index among the elements of extents, in row-major
||| order: the natural it is, as the extents and the index hold their
||| lengths and positions. One- and two-axis indices compute their offsets
||| directly without recursing; of more, each axis's position is added to
||| the frame's times the axis's length.
position : Extents s -> Index s -> Nat
position _ ([<] :< j) = finToNat j
position (_ :< n) ([<] :< i :< j) = finToNat i * n + finToNat j
position [<] [<] = 0
position (e :< n) (p :< j) = position e p * n + finToNat j

||| The slot of an index: its position, as the offset the slots take.
||| Computed as a natural and cast once: the stock host adds and multiplies
||| naturals as its integers are, where every step on an `Int` also wraps
||| it to 64 bits.
offset : Extents s -> Index s -> Int
offset e i = cast (position e i)

||| The extents of a frame and of its cells together.
joinExtents : Extents f -> Extents c -> Extents (f ++ c)
joinExtents ef [<] = ef
joinExtents ef (ec :< n) = joinExtents ef ec :< n

||| The extents of a frame and of its cells, apart, the cells' form
||| saying how many trailing axes are theirs.
splitExtents : Cell c -> Extents (f ++ c) -> (Extents f, Extents c)
splitExtents [<] e = (e, [<])
splitExtents (form :< _) (e :< n) = let (ef, ec) = splitExtents form e in (ef, ec :< n)

||| An index of the frame and one of a cell together.
joinIndex : Index f -> Index c -> Index (f ++ c)
joinIndex p [<] = p
joinIndex p (q :< j) = joinIndex p q :< j

||| An index of a frame and its cells, apart, as the cells' extents say.
splitIndex : Extents c -> Index (f ++ c) -> (Index f, Index c)
splitIndex [<] i = (i, [<])
splitIndex (ec :< _) (i :< j) = let (p, q) = splitIndex ec i in (p, q :< j)

||| A position below `k` as one below `n`, which is no less: the same
||| number.
widen : (0 _ : LTE k n) -> Fin k -> Fin n
widen fits j = natToFinLT (finToNat j) {prf = transitive (elemSmallerThanBound j) fits}

||| A position after the first `k` of `n` is below `n`.
0 droppedBelow : (k : Nat) -> LTE k n -> LT j (minus n k) -> LT (k + j) n
droppedBelow {n} {j} k fits below =
  replace {p = LTE (S (k + j))} (trans (plusCommutative k (minus n k)) (plusMinusLte k n fits))
    (replace {p = \m => LTE m (k + minus n k)} (sym (plusSuccRightSucc k j))
      (plusLteMonotoneLeft k (S j) (minus n k) below))

||| A position after the first `k` as a position of the whole axis: `k`
||| further on.
past : (k : Nat) -> (0 _ : LTE k n) -> Fin (minus n k) -> Fin n
past k fits j = natToFinLT (k + finToNat j) {prf = droppedBelow k fits (elemSmallerThanBound j)}

------------------------------------------------------------------------------
-- The two array types
------------------------------------------------------------------------------

-- Their constructors are this module's alone, so no other module can take
-- an array apart or build one but through the generating set. An array of
-- no element holds no slots: base's primitive array is made with an
-- element to fill it, and an array with no index has none to give.

||| An array: its extents and an element at every index. Never written
||| after it is built.
export
data Array : (0 s : Shape) -> Type -> Type where
  ||| No element: some axis has no position, so no index reads one.
  Empty : (e : Extents s) -> (0 empty : volume e = Z) -> Array s a
  ||| An element at every index, in row-major order, in the leading slots
  ||| of the primitive array: as many as the extents' volume, and perhaps
  ||| more after them that no index reads, which another array may hold.
  Stored : (e : Extents s) -> (slots : ArrayData a) -> Array s a

||| A linear array: its extents and an element at every index, written in
||| place. One is only ever given at quantity 1, fresh, to a continuation
||| that returns an unrestricted value, so no two references to one exist,
||| and no old version of it is read again; it leaves only by `freeze`. It
||| holds its extents and slots directly (one cell, not a wrapper around an
||| immutable `Array`), so every read, write, exchange, and swap chases one
||| pointer.
export
data LArray : (0 s : Shape) -> Type -> Type where
  ||| No element: some axis has no position, so no index reads or writes one.
  LEmpty : (e : Extents s) -> (0 empty : volume e = Z) -> LArray s a
  ||| An element at every index, in row-major order, in uniquely owned slots.
  LStored : (e : Extents s) -> (slots : ArrayData a) -> LArray s a

||| An array of no axes: one element.
public export
Scalar : Type -> Type
Scalar = Array [<]

||| An array of one axis of length `n`.
public export
Vector : Nat -> Type -> Type
Vector n = Array [<n]

||| An array of two axes, `m` rows of `n`.
public export
Matrix : Nat -> Nat -> Type -> Type
Matrix m n = Array [<m, n]

------------------------------------------------------------------------------
-- Slots
------------------------------------------------------------------------------

-- Every loop over slots is an action on the world as `PrimIO` writes one:
-- each step threads the world it is given to the next, so a loop is one
-- function of its counters, in constant stack, and builds no action for a
-- step. An offset is an `Int`, the slots' own coordinate; a loop ends on
-- the natural count of the steps it has left. Each effect sits in the one
-- chain of worlds the result is returned at the end of, so the value
-- cannot be had without the effect: no effect sits in a binding or an
-- argument whose value nothing uses, which the stock host's inliner would
-- drop.

||| `left` slots of `source`, from `from` on and `step` apart, copied into
||| the slots of `target` from `to` on and `step'` apart.
copyRun : (source : ArrayData a) -> (from, step : Int) -> (target : ArrayData a) -> (to, step' : Int) ->
          (left : Nat) -> PrimIO ()
copyRun source from step target to step' Z w = MkIORes () w
copyRun source from step target to step' (S left) w =
  let MkIORes x w = prim__arrayGet source from w
      MkIORes _ w = prim__arraySet target to x w
  in copyRun source (from + step) step target (to + step') step' left w

||| `rows` runs of `width` adjacent slots copied from `source` into
||| `target`, the runs `across` slots apart in `source` and `along` apart
||| in `target`.
copyRows : (source : ArrayData a) -> (from, across : Int) -> (target : ArrayData a) -> (to, along : Int) ->
           (width, rows : Nat) -> PrimIO ()
copyRows source from across target to along width Z w = MkIORes () w
copyRows source from across target to along width (S rows) w =
  let MkIORes _ w = copyRun source from 1 target to 1 width w
  in copyRows source (from + across) across target (to + along) along width rows w

||| `act` on an array's slots. An array with no element holds none, and
||| every reader below reads only runs of its source's elements, so of an
||| empty source it reads nothing: `act` does not run.
withSlots : Array s a -> (ArrayData a -> PrimIO ()) -> PrimIO ()
withSlots (Empty _ _) act w = MkIORes () w
withSlots (Stored _ slots) act w = act slots w

||| Fresh slots for the extents' elements, each `v` as it is made, then
||| written by `write`, and the array that holds them.
freshly : Extents s -> a -> (ArrayData a -> PrimIO ()) -> PrimIO (Array s a)
freshly e v write w =
  let MkIORes slots w = prim__newArray (cast (volume e)) v w
      MkIORes _ w = write slots w
  in MkIORes (Stored e slots) w

||| The array of the extents: none of their slots when they have no
||| element; else fresh ones, each `first` of the first index as it is
||| made, then written by `write`, given that index.
build : (e : Extents s) -> (first : Index s -> a) -> (write : Index s -> ArrayData a -> PrimIO ()) -> Array s a
build e first write = case start e of
  Elementless empty => Empty e empty
  From i => unsafePerformIO (fromPrim (freshly e (first i) (write i)))

------------------------------------------------------------------------------
-- The generating set
------------------------------------------------------------------------------

||| The extents the array was built with.
export
shape : Array s a -> Extents s
shape (Empty e _) = e
shape (Stored e _) = e

||| `f` at each of the `left` indices after `i` in row-major order, put in
||| the slots from `slot` on.
storeAfter : Extents s -> (Index s -> a) -> Index s -> ArrayData a -> (slot : Int) -> (left : Nat) -> PrimIO ()
storeAfter e f i slots slot Z w = MkIORes () w
storeAfter e f i slots slot (S left) w =
  let next = following e i
      MkIORes _ w = prim__arraySet slots slot (f next) w
  in storeAfter e f next slots (slot + 1) left w

||| `f` at every index after the first, the first's element in every slot
||| as it is made.
storeRest : Extents s -> (Index s -> a) -> Index s -> ArrayData a -> PrimIO ()
storeRest e f i slots = storeAfter e f i slots 1 (pred (volume e))

||| The array whose element at each index is `f` of the index: `f` is
||| applied once at each index, in row-major order (the last axis fastest),
||| and never when the shape has no element.
export
tabulate : Extents s -> (Index s -> a) -> Array s a
tabulate e f = build e f (storeRest e f)

||| Read one slot directly from `slots`.
readSlot : ArrayData a -> (slot : Int) -> a
readSlot slots slot = unsafePerformIO (fromPrim (prim__arrayGet slots slot))

||| The element at an index. The index is inside the array by its type, so
||| nothing is checked, and an array with no element has no index.
export
(!!) : Array s a -> Index s -> a
Empty e empty !! i = noElement e empty i
Stored e slots !! i = readSlot slots (offset e i)

||| The element of a 1D vector at a `Fin` position: direct offset into
||| `slots` without constructing an `Index` cell or walking `Extents`.
export
index1 : Vector n a -> Fin n -> a
index1 (Empty e empty) j = noElement e empty [<j]
index1 (Stored _ slots) j = readSlot slots (cast (finToNat j))

||| The left fold from `acc` over the elements of `x` under `q` along the
||| last axis, from position `done`, `left` of them still to come.
foldAxis : (b -> a -> b) -> Array (f :< n) a -> Index f -> (done, left : Nat) -> (0 _ : done + left = n) -> b -> b
foldAxis g x q done Z _ acc = acc
foldAxis g x q done (S left) fits acc =
  let 0 next = trans (plusSuccRightSucc done left) fits in
  foldAxis g x q (S done) left next
    (g acc (x !! (q :< natToFinLT done {prf = replace {p = LTE (S done)} next (lteAddRight (S done))})))

foldFrame : (b -> a -> b) -> Array f b -> Array (f :< n) a -> Extents (f :< n) -> Array f b
foldFrame g z x (fe :< len) = tabulate fe (\q => foldAxis g x q 0 len Refl (z !! q))

||| For each index `p` of the frame, in row-major order, the left fold over
||| the last axis from the frame's element of `z`:
||| `g (... (g (z !! p) (x !! (p :< 0))) ...) (x !! (p :< n - 1))`.
export
foldLast : (b -> a -> b) -> Array f b -> Array (f :< n) a -> Array f b
foldLast g z x = foldFrame g z x (shape x)

||| The scan of a run of `left` slots of `source` from `at` on, from `acc`,
||| each accumulator put in the same slot of `target`.
scanRun : (b -> a -> b) -> b -> (source : ArrayData a) -> (target : ArrayData b) -> (at : Int) -> (left : Nat) -> PrimIO ()
scanRun g acc source target at Z w = MkIORes () w
scanRun g acc source target at (S left) w =
  let MkIORes x w = prim__arrayGet source at w
      next = g acc x
      MkIORes _ w = prim__arraySet target at next w
  in scanRun g next source target (at + 1) left w

||| The scans of `rows` runs of `width` slots, each from the slot of
||| `starts` of its row.
scanRows : (b -> a -> b) -> (starts : ArrayData b) -> (row : Int) -> (source : ArrayData a) -> (target : ArrayData b) ->
           (at, across : Int) -> (width, rows : Nat) -> PrimIO ()
scanRows g starts row source target at across width Z w = MkIORes () w
scanRows g starts row source target at across width (S rows) w =
  let MkIORes acc w = prim__arrayGet starts row w
      MkIORes _ w = scanRun g acc source target at width w
  in scanRows g starts (row + 1) source target (at + across) across width rows w

||| The frame's element of `z` at the frame of an index.
startOf : Array f b -> Index (f :< n) -> b
startOf z (p :< _) = z !! p

scanned : (b -> a -> b) -> Array f b -> Array (f :< n) a -> Extents (f :< n) -> Array (f :< n) b
scanned g z x (fe :< n) =
  build (fe :< n) (startOf z)
    (\_, target => withSlots z (\starts => withSlots x (\slots => scanRows g starts 0 slots target 0 (cast n) n (volume fe))))

||| At `p :< j`, the left fold from `z !! p` over `x !! (p :< 0)` to
||| `x !! (p :< j)`, inclusive.
export
scanLast : (b -> a -> b) -> Array f b -> Array (f :< n) a -> Array (f :< n) b
scanLast g z x = scanned g z x (shape x)

||| The cell of `x` under the frame index `p`: its run of the cells'
||| volume, from where the frame index puts it.
cellAt : Extents f -> Extents c -> Array (f ++ c) a -> Index f -> Array c a
cellAt ef ec x p =
  build ec (\q => x !! joinIndex p q)
    (\_, target => withSlots x (\slots => copyRun slots (offset ef p * cast (volume ec)) 1 target 0 1 (volume ec)))

||| At each index `p` of the frame, the cell of `x` under `p`, its shape the
||| trailing axes the cell's form takes.
export
nest : Cell c -> Array (f ++ c) a -> Array f (Array c a)
nest form x = let (ef, ec) = splitExtents form (shape x) in tabulate ef (cellAt ef ec x)

||| The cells of `left` slots of `cells` from `at` on, each a run of
||| `width` slots copied into `target`, the runs one after another from
||| `to` on.
mergeRuns : (cells : ArrayData (Array c a)) -> (at : Int) -> (target : ArrayData a) -> (to, width' : Int) ->
            (width, left : Nat) -> PrimIO ()
mergeRuns cells at target to width' width Z w = MkIORes () w
mergeRuns cells at target to width' width (S left) w =
  let MkIORes cell w = prim__arrayGet cells at w
      MkIORes _ w = withSlots cell (\slots => copyRun slots 0 1 target to 1 width) w
  in mergeRuns cells (at + 1) target (to + width') width' width left w

||| The element of the cells at an index of the whole.
cellElement : Extents c -> Array f (Array c a) -> Index (f ++ c) -> a
cellElement ec x i = let (p, q) = splitIndex ec i in (x !! p) !! q

merged : Extents c -> Array f (Array c a) -> Extents f -> Array (f ++ c) a
merged ec x ef =
  build (joinExtents ef ec) (cellElement ec x)
    (\_, target => withSlots x (\cells => mergeRuns cells 0 target 0 (cast (volume ec)) (volume ec) (volume ef)))

||| The cells put back together: the inverse of `nest`. The cells' extents
||| are given, so that an empty frame, which has no cell to read them
||| from, still has a shape.
export
merge : Extents c -> Array f (Array c a) -> Array (f ++ c) a
merge ec x = merged ec x (shape x)

||| The same elements in the same row-major order, at other extents of the
||| same count: the same slots.
export
reshape : Extents t -> {auto 0 same : count s = count t} -> Array s a -> Array t a
reshape et @{same} (Empty e empty) =
  Empty et (trans (volumeIsCount et) (trans (sym same) (trans (sym (volumeIsCount e)) empty)))
reshape et (Stored e slots) = Stored et slots

||| The index of `x` an index of its transpose names: the last two
||| positions swapped back.
unswapped : Index (f :< n :< m) -> Index (f :< m :< n)
unswapped (p :< j :< i) = p :< i :< j

||| `rows` rows of `width` adjacent slots of `source` from `from` on, each
||| copied as a column of `target` from `to` on, its slots `height` apart,
||| each next column one after the last.
turnRows : (source : ArrayData a) -> (from, width' : Int) -> (target : ArrayData a) -> (to, height : Int) ->
           (width, rows : Nat) -> PrimIO ()
turnRows source from width' target to height width Z w = MkIORes () w
turnRows source from width' target to height width (S rows) w =
  let MkIORes _ w = copyRun source from 1 target to height width w
  in turnRows source (from + width') width' target (to + 1) height width rows w

||| `frames` matrices of `m` rows of `n`, each transposed into the same
||| slots of `target`.
turnFrames : (source : ArrayData a) -> (target : ArrayData a) -> (at, size : Int) -> (m, n, frames : Nat) -> PrimIO ()
turnFrames source target at size m n Z w = MkIORes () w
turnFrames source target at size m n (S frames) w =
  let MkIORes _ w = turnRows source at (cast n) target at (cast m) n m w
  in turnFrames source target (at + size) size m n frames w

transposed : Array (f :< m :< n) a -> Extents (f :< m :< n) -> Array (f :< n :< m) a
transposed x (fe :< m :< n) =
  build (fe :< n :< m) (\i => x !! unswapped i)
    (\_, target => withSlots x (\slots => turnFrames slots target 0 (cast (m * n)) m n (volume fe)))

||| The last two axes swapped: at `p :< j :< i`, the element of `x` at
||| `p :< i :< j`. With `nest` and `merge` it moves any axis to the end,
||| where `take`, `drop`, `(++)`, `pad` and the folds act.
export
transpose : Array (f :< m :< n) a -> Array (f :< n :< m) a
transpose x = transposed x (shape x)

||| The index of `x` an index of its first `k` positions names: the same.
leading : (0 _ : LTE k n) -> Index (f :< k) -> Index (f :< n)
leading fits (p :< j) = p :< widen fits j

||| The slots of an array that has an index: an array with no element has
||| none.
slotsOf : Array s a -> Index s -> ArrayData a
slotsOf (Empty e empty) i = noElement e empty i
slotsOf (Stored _ slots) _ = slots

||| An array of one row of `n`, or of many: the first `k` elements of one
||| row are the leading slots of its own, so the result holds them as
||| they are; of many rows, each row's first `k` are copied, after one
||| another, into fresh slots.
taken : (k : Nat) -> (0 fits : LTE k n) -> Array (f :< n) a -> Extents (f :< n) -> Array (f :< k) a
taken k fits x (fe :< n) = case start (fe :< k) of
  Elementless empty => Empty (fe :< k) empty
  From i => case volume fe of
    1 => Stored (fe :< k) (slotsOf x (leading fits i))
    rows => unsafePerformIO (fromPrim (freshly (fe :< k) (x !! leading fits i)
              (\target => copyRows (slotsOf x (leading fits i)) 0 (cast n) target 0 (cast k) k rows)))

||| The first `k` positions of the last axis: at `p :< j`, `x !! (p :< j)`.
export
take : (k : Nat) -> {auto 0 fits : LTE k n} -> Array (f :< n) a -> Array (f :< k) a
take k @{fits} x = taken k fits x (shape x)

||| The index of `x` an index of its positions after the first `k` names:
||| `k` further on.
trailing : (k : Nat) -> (0 _ : LTE k n) -> Index (f :< minus n k) -> Index (f :< n)
trailing k fits (p :< j) = p :< past k fits j

dropped : (k : Nat) -> (0 fits : LTE k n) -> Array (f :< n) a -> Extents (f :< n) -> Array (f :< minus n k) a
dropped k fits x (fe :< n) =
  build (fe :< minus n k) (\i => x !! trailing k fits i)
    (\i, target => copyRows (slotsOf x (trailing k fits i)) (cast k) (cast n) target 0 (cast (minus n k)) (minus n k) (volume fe))

||| The positions of the last axis after the first `k`: at `p :< j`,
||| `x !! (p :< k + j)`.
export
drop : (k : Nat) -> {auto 0 fits : LTE k n} -> Array (f :< n) a -> Array (f :< minus n k) a
drop k @{fits} x = dropped k fits x (shape x)

||| The element of two arrays one after the other at an index: the first's
||| where its last position is one of the first's, else the second's.
joinedAt : (n : Nat) -> Array (f :< n) a -> Array (f :< m) a -> Index (f :< n + m) -> a
joinedAt n x y (p :< j) = case splitSum {m = n} j of
  Left jx => x !! (p :< jx)
  Right jy => y !! (p :< jy)

appended : Array (f :< n) a -> Array (f :< m) a -> Extents (f :< n) -> Extents (f :< m) -> Array (f :< n + m) a
appended x y (fe :< n) (_ :< m) =
  build (fe :< n + m) (joinedAt n x y)
    (\_, target, w =>
       let MkIORes _ w = withSlots x (\slots => copyRows slots 0 (cast n) target 0 (cast (n + m)) n (volume fe)) w
       in withSlots y (\slots => copyRows slots 0 (cast m) target (cast n) (cast (n + m)) m (volume fe)) w)

||| The two arrays one after the other along the last axis: at `p :< j`,
||| `x !! (p :< j)` for `j < n`, else `y !! (p :< j - n)`.
export
(++) : Array (f :< n) a -> Array (f :< m) a -> Array (f :< n + m) a
x ++ y = appended x y (shape x) (shape y)

padded : (lo, hi : Nat) -> a -> Array (f :< n) a -> Extents (f :< n) -> Array (f :< lo + n + hi) a
padded lo hi v x (fe :< n) =
  build (fe :< lo + n + hi) (const v)
    (\_, target => withSlots x (\slots => copyRows slots 0 (cast n) target (cast lo) (cast (lo + n + hi)) n (volume fe)))

||| `lo` copies of `v`, the elements, then `hi` copies of `v`, along the last
||| axis.
export
pad : (lo, hi : Nat) -> a -> Array (f :< n) a -> Array (f :< lo + n + hi) a
pad lo hi v x = padded lo hi v x (shape x)

||| Every element of `slots` copied, then `v` at `at`.
copiedWith : Extents s -> ArrayData a -> (at : Int) -> a -> ArrayData a -> PrimIO ()
copiedWith e slots at v target w =
  let MkIORes _ w = copyRun slots 0 1 target 0 1 (volume e) w
  in prim__arraySet target at v w

||| A new array equal to `x` but `v` at `i`; `x` itself is unchanged.
export
update : Array s a -> Index s -> a -> Array s a
update (Empty e empty) i v = noElement e empty i
update (Stored e slots) i v = unsafePerformIO (fromPrim (freshly e v (copiedWith e slots (offset e i) v)))

------------------------------------------------------------------------------
-- Linear arrays
------------------------------------------------------------------------------

||| Fresh linear slots for the extents' elements, every slot holding `v`.
freshlyL : Extents s -> a -> PrimIO (LArray s a)
freshlyL e v w =
  let MkIORes slots w = prim__newArray (cast (volume e)) v w
  in MkIORes (LStored e slots) w

||| Fresh linear slots copied from `slots` for non-empty extents `e`.
copySlotsL : Extents s -> ArrayData a -> PrimIO (LArray s a)
copySlotsL e slots w =
  let MkIORes first w = prim__arrayGet slots 0 w
      MkIORes target w = prim__newArray (cast (volume e)) first w
      MkIORes _ w = copyRun slots 1 1 target 1 1 (pred (volume e)) w
  in MkIORes (LStored e target) w

||| Fresh linear slots with `k` more positions on the last axis, copying `n`
||| positions per row from `slots` and filling the new positions with `v`.
growSlotsL : Extents f -> (n, k : Nat) -> a -> ArrayData a -> PrimIO (LArray (f :< n + k) a)
growSlotsL fe n k v slots w =
  let e = fe :< n + k
      MkIORes target w = prim__newArray (cast (volume e)) v w
      MkIORes _ w = copyRows slots 0 (cast n) target 0 (cast (n + k)) n (volume fe) w
  in MkIORes (LStored e target) w

||| Write `v` into `slot` in place, returning `slots` so the caller depends on
||| the write on every host.
writeSlot : ArrayData a -> (slot : Int) -> a -> PrimIO (ArrayData a)
writeSlot slots slot v w = let MkIORes _ w = prim__arraySet slots slot v w in MkIORes slots w

||| Swap `v` into `slot` in place, returning the previous element. Hooked
||| directly to `Op::Exchange` on `idris-llvm` for zero-RC element moves.
exchangeRaw : ArrayData a -> (slot : Int) -> a -> PrimIO a
exchangeRaw slots slot v w =
  let MkIORes old w = prim__arrayGet slots slot w
      MkIORes _ w = prim__arraySet slots slot v w
  in MkIORes old w

||| Swap `v` into `slot` in place, returning the previous element and the
||| linear array in one chained world action.
exchangeSlot : Extents s -> ArrayData a -> (slot : Int) -> a -> PrimIO (Res a (const (LArray s a)))
exchangeSlot e slots slot v w =
  let MkIORes old w = exchangeRaw slots slot v w
  in MkIORes (old # LStored e slots) w

||| Swap slots `i` and `j` in place, returning `slots`. Total when `i == j`.
swapSlots : ArrayData a -> (i, j : Int) -> PrimIO (ArrayData a)
swapSlots slots i j w =
  let MkIORes x w = prim__arrayGet slots i w
      MkIORes y w = prim__arrayGet slots j w
      MkIORes _ w = prim__arraySet slots i y w
      MkIORes _ w = prim__arraySet slots j x w
  in MkIORes slots w

||| Replace `slot` with `f` of its current element in place, returning `slots`.
modifySlot : ArrayData a -> (slot : Int) -> (a -> a) -> PrimIO (ArrayData a)
modifySlot slots slot f w =
  let MkIORes old w = prim__arrayGet slots slot w
      MkIORes _ w = prim__arraySet slots slot (f old) w
  in MkIORes slots w

-- Declared outside its namespace, as `LArray` is, so that its constructors
-- stay this module's alone yet both `Frozen` and `LArray.withFrozen` reach
-- them.

||| A linear array frozen in place, behind a handle used once in the
||| region `r`: it holds the extents and slots directly (one flat cell) and
||| offers only reads, which give the handle back unchanged, so nothing writes
||| the slots while the handle lives. When the handle is given back it becomes
||| the linear array again in O(1), over the same slots. Only
||| `LArray.withFrozen` makes one, for a region fresh to its continuation, and
||| only it ends one, so neither the handle nor the array it holds outlives
||| that continuation; what leaves it is elements.
export
data Frozen : (0 r : Type) -> (0 s : Shape) -> Type -> Type where
  ||| No element: some axis has no position, so every peek is at the end.
  FEmpty : (e : Extents s) -> (0 empty : volume e = Z) -> Frozen r s a
  ||| Uniquely held slots frozen read-only for the lifetime of region `r`.
  FStored : (e : Extents s) -> (slots : ArrayData a) -> Frozen r s a

||| Freeze a linear array into a read-only handle over the same slots, O(1).
freezeRegion : (1 _ : LArray s a) -> Frozen r s a
freezeRegion (LEmpty e empty) = FEmpty e empty
freezeRegion (LStored e slots) = FStored e slots

||| Thaw a frozen handle back into the linear array over the same slots, O(1).
thawRegion : (1 _ : Res b (const (Frozen r s a))) -> Res b (const (LArray s a))
thawRegion (y # FEmpty e empty) = y # LEmpty e empty
thawRegion (y # FStored e slots) = y # LStored e slots

||| The room an array of `room` slots moves to when it needs `need`: at
||| least twice what it had, at least 4, and at least `need`, so that `k`
||| slots grown into one at a time copy fewer than `2k` in all. It is
||| `need` and what the doubling leaves past it, so that it holds `need`
||| by its form. Every growable array grows by it: the linear vector and
||| the world's array.
public export
roomFor : (room, need : Nat) -> Nat
roomFor room need = need + minus (max 4 (2 * room)) need

-- A function on linear arrays whose name a function on arrays or on
-- another type also has is told apart by this namespace, as Prelude tells
-- a list's from a snoc list's.
namespace LArray
  ||| The result of `k`, given a fresh linear array of the extents, every
  ||| element `v`. The continuation is used once, so it may hold other
  ||| linear values, and its result is unrestricted, so that the array
  ||| cannot leave it but by `freeze` and one `withArray` nests in
  ||| another's continuation: a program holds several linear arrays at
  ||| once. Every slot holds a value from the start, an empty array's
  ||| included, so no slot is ever unset.
  export
  withArray : Extents s -> a -> (1 _ : (1 _ : LArray s a) -> !* b) -> !* b
  withArray e v k = case start e of
    Elementless empty => k (LEmpty e empty)
    From _ => k (unsafePerformIO (fromPrim (freshlyL e v)))

  ||| The element at an index, and the array given back unchanged.
  export
  read : (1 _ : LArray s a) -> Index s -> Res a (const (LArray s a))
  read (LEmpty e empty) i = noElement e empty i
  read (LStored e slots) i = readSlot slots (offset e i) # LStored e slots

  ||| The array with `v` at `i`, written in place. No old version of the
  ||| array is read again, so writing in place is the value's meaning.
  export
  write : (1 _ : LArray s a) -> Index s -> a -> LArray s a
  write (LEmpty e empty) i _ = noElement e empty i
  write (LStored e slots) i v =
    LStored e (unsafePerformIO (fromPrim (writeSlot slots (offset e i) v)))

  ||| Swap `v` into slot `i` in place, returning the previous element and the
  ||| array in one atomic linear move.
  export
  exchange : (1 _ : LArray s a) -> Index s -> a -> Res a (const (LArray s a))
  exchange (LEmpty e empty) i _ = noElement e empty i
  exchange (LStored e slots) i v =
    unsafePerformIO (fromPrim (exchangeSlot e slots (offset e i) v))

  ||| Swap the elements at `i` and `j` in place. Total when `i` and `j` name
  ||| the same slot.
  export
  swap : (1 _ : LArray s a) -> Index s -> Index s -> LArray s a
  swap (LEmpty e empty) i _ = noElement e empty i
  swap (LStored e slots) i j =
    LStored e (unsafePerformIO (fromPrim (swapSlots slots (offset e i) (offset e j))))

  ||| Update slot `i` in place with `f` of its current element, computing the
  ||| slot offset once.
  export
  modify : (1 _ : LArray s a) -> Index s -> (a -> a) -> LArray s a
  modify (LEmpty e empty) i _ = noElement e empty i
  modify (LStored e slots) i f =
    LStored e (unsafePerformIO (fromPrim (modifySlot slots (offset e i) f)))

  ||| The element of a 1D linear array at `j`, and the array given back:
  ||| direct offset into `slots` with no `Index` cell and no `Extents` walk.
  export
  read1 : (1 _ : LArray [<n] a) -> Fin n -> Res a (const (LArray [<n] a))
  read1 (LEmpty e empty) j = noElement e empty [<j]
  read1 (LStored e slots) j = readSlot slots (cast (finToNat j)) # LStored e slots

  ||| A 1D linear array with `v` written at `j` in place: direct offset into
  ||| `slots` with no `Index` cell and no `Extents` walk.
  export
  write1 : (1 _ : LArray [<n] a) -> Fin n -> a -> LArray [<n] a
  write1 (LEmpty e empty) j _ = noElement e empty [<j]
  write1 (LStored e slots) j v =
    LStored e (unsafePerformIO (fromPrim (writeSlot slots (cast (finToNat j)) v)))

  ||| Swap `v` into slot `j` of a 1D linear array in place, returning the
  ||| previous element and the array in one atomic linear move.
  export
  exchange1 : (1 _ : LArray [<n] a) -> Fin n -> a -> Res a (const (LArray [<n] a))
  exchange1 (LEmpty e empty) j _ = noElement e empty [<j]
  exchange1 (LStored e slots) j v =
    unsafePerformIO (fromPrim (exchangeSlot e slots (cast (finToNat j)) v))

  ||| Swap slots `i` and `j` of a 1D linear array in place. Total when `i` and
  ||| `j` name the same slot.
  export
  swap1 : (1 _ : LArray [<n] a) -> Fin n -> Fin n -> LArray [<n] a
  swap1 (LEmpty e empty) i _ = noElement e empty [<i]
  swap1 (LStored e slots) i j =
    LStored e (unsafePerformIO (fromPrim (swapSlots slots (cast (finToNat i)) (cast (finToNat j)))))

  ||| Update slot `j` of a 1D linear array in place with `f` of its current
  ||| element, computing the offset once with no `Index` cell.
  export
  modify1 : (1 _ : LArray [<n] a) -> Fin n -> (a -> a) -> LArray [<n] a
  modify1 (LEmpty e empty) j _ = noElement e empty [<j]
  modify1 (LStored e slots) j f =
    LStored e (unsafePerformIO (fromPrim (modifySlot slots (cast (finToNat j)) f)))

  ||| The linear array's elements as an array, with no copy: the linear
  ||| array is consumed, so nothing writes them again.
  export
  freeze : (1 _ : LArray s a) -> !* (Array s a)
  freeze (LEmpty e empty) = MkBang (Empty e empty)
  freeze (LStored e slots) = MkBang (Stored e slots)

  ||| The result of `k`, given a fresh linear array with the array's
  ||| elements, as `withArray` gives one; the array is unchanged.
  export
  thaw : Array s a -> (1 _ : (1 _ : LArray s a) -> !* b) -> !* b
  thaw (Empty e empty) k = k (LEmpty e empty)
  thaw (Stored e slots) k = case start e of
    Elementless empty => k (LEmpty e empty)
    From _ => k (unsafePerformIO (fromPrim (copySlotsL e slots)))

  ||| What `k` returns, given the linear array's elements frozen in place
  ||| behind a handle of a fresh region, and the linear array back with
  ||| them, thawed in place: no copy either way. The handle is the one way
  ||| to the elements and `k` gives it back, and `k`'s result cannot name
  ||| the region, so when the slots are written again nothing but the
  ||| linear array reaches them.
  export
  withFrozen : (1 _ : LArray s a) ->
               (1 k : {0 r : Type} -> (1 _ : Frozen r s a) -> Res b (const (Frozen r s a))) ->
               Res b (const (LArray s a))
  withFrozen arr k = thawRegion (k {r = ()} (freezeRegion arr))

  ||| The extents, and the array given back unchanged.
  export
  shape : (1 _ : LArray s a) -> Res (Extents s) (const (LArray s a))
  shape (LEmpty e empty) = e # LEmpty e empty
  shape (LStored e slots) = e # LStored e slots

  ||| A fresh linear array `k` positions longer on the last axis: the old
  ||| elements at their indices and `v` in every new slot. The old array
  ||| is consumed.
  export
  grow : (k : Nat) -> a -> (1 _ : LArray (f :< n) a) -> LArray (f :< n + k) a
  grow k v (LEmpty (fe :< n) _) = case start (fe :< n + k) of
    Elementless empty => LEmpty (fe :< n + k) empty
    From _ => unsafePerformIO (fromPrim (freshlyL (fe :< n + k) v))
  grow k v (LStored (fe :< n) slots) = case start (fe :< n + k) of
    Elementless empty => LEmpty (fe :< n + k) empty
    From _ => unsafePerformIO (fromPrim (growSlotsL fe n k v slots))

||| What a frozen axis holds at a natural position: its end, or an element,
||| which leaves room for the position after it. The handle comes back
||| either way.
public export
data Peeked : (0 r : Type) -> (0 n : Nat) -> Type -> (0 at : Nat) -> Type where
  End : (1 input : Frozen r [<n] a) -> Peeked r n a at
  Holds : (1 input : Frozen r [<n] a) -> (x : a) -> (0 more : LT at n) -> Peeked r n a at

namespace Frozen
  ||| The element at an index, and the handle given back unchanged.
  export
  read : (1 _ : Frozen r s a) -> Index s -> Res a (const (Frozen r s a))
  read (FEmpty e empty) i = noElement e empty i
  read (FStored e slots) i = readSlot slots (offset e i) # FStored e slots

  ||| The element of a 1D frozen array at `j`, and the handle given back:
  ||| direct offset into `slots` with no `Index` cell and no `Extents` walk.
  export
  read1 : (1 _ : Frozen r [<n] a) -> Fin n -> Res a (const (Frozen r [<n] a))
  read1 (FEmpty e empty) j = noElement e empty [<j]
  read1 (FStored e slots) j = readSlot slots (cast (finToNat j)) # FStored e slots

  ||| The element at a natural position, or the end: one comparison with
  ||| the length the frozen array's own extents hold, the program's own, its
  ||| evidence erased. An empty array ends immediately without comparing.
  export
  peek : (1 _ : Frozen r [<n] a) -> (at : Nat) -> Peeked r n a at
  peek (FEmpty e empty) _ = End (FEmpty e empty)
  peek (FStored [<m] slots) at = case choose (at < m) of
    Left more => Holds (FStored [<m] slots) (readSlot slots (cast at)) (ltOpReflectsLT at m more)
    Right _ => End (FStored [<m] slots)

------------------------------------------------------------------------------
-- From the world
------------------------------------------------------------------------------

||| The result of `act` at each of the `left` indices after `i` in
||| row-major order, run in that order, put in the slots from `slot` on.
actAfter : Extents s -> (Index s -> IO a) -> Index s -> ArrayData a -> (slot : Int) -> (left : Nat) -> PrimIO ()
actAfter e act i slots slot Z w = MkIORes () w
actAfter e act i slots slot (S left) w =
  let next = following e i
      MkIORes v w = toPrim (act next) w
      MkIORes _ w = prim__arraySet slots slot v w
  in actAfter e act next slots (slot + 1) left w

||| The result of `act` at every index from the first, in row-major order:
||| the first's in every slot as it is made, and each later one's in its
||| own.
actFrom : Extents s -> (Index s -> IO a) -> Index s -> PrimIO (Array s a)
actFrom e act i w =
  let MkIORes v w = toPrim (act i) w
  in freshly e v (\slots => actAfter e act i slots 1 (pred (volume e))) w

||| The array whose element at each index is the result of `act` at the
||| index: the actions run once each, in row-major order and in the
||| world's order, and none runs when the shape has no element. This is
||| how a value is taken from something the world orders (a buffer, an
||| `IOArray`) once, so that the code that reads it after is pure.
export
tabulateIO : Extents s -> (Index s -> IO a) -> IO (Array s a)
tabulateIO e act = case start e of
  Elementless empty => pure (Empty e empty)
  From i => fromPrim (actFrom e act i)
