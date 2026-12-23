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
import Data.Singleton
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

volAcc : Nat -> Extents s -> Nat
volAcc acc [<] = acc
volAcc acc (e :< n) = volAcc (n * acc) e

||| The number of elements of an array of these extents, at run time.
export
volume : Extents s -> Nat
volume [<] = 1
volume ([<] :< n) = n
volume ([<] :< m :< n) = m * n
volume (e :< n) = volAcc n e

0 volAccIsCount : (acc : Nat) -> (e : Extents s) -> volAcc acc e = count s * acc
volAccIsCount acc [<] = sym (multOneLeftNeutral acc)
volAccIsCount acc (e :< n) =
  trans (volAccIsCount (n * acc) e) (multAssociative (count _) n acc)

||| The run-time count is the count of the shape.
export
0 volumeIsCount : (e : Extents s) -> volume e = count s
volumeIsCount [<] = Refl
volumeIsCount ([<] :< n) = sym (multOneLeftNeutral n)
volumeIsCount ([<] :< m :< n) = cong (* n) (sym (multOneLeftNeutral m))
volumeIsCount ((e :< k :< m) :< n) = volAccIsCount n (e :< k :< m)

0 volumeSnoc : (e : Extents s) -> (n : Nat) -> volume (e :< n) = volume e * n
volumeSnoc e n = trans (volumeIsCount (e :< n)) (cong (* n) (sym (volumeIsCount e)))

------------------------------------------------------------------------------
-- Positions
------------------------------------------------------------------------------

||| Trailing axis positions accumulated right-to-left so index traversals
||| run in tail position without spilling onto the frame stack.
data RevIndex : List Nat -> Type where
  RNil : RevIndex []
  RCons : Fin n -> RevIndex ns -> RevIndex (n :: ns)

snocIndex : Index f -> RevIndex ns -> Index (f <>< ns)
snocIndex acc RNil = acc
snocIndex acc (RCons j rest) = snocIndex (acc :< j) rest

||| Trailing axis extents accumulated right-to-left so extent joins and
||| splits run in tail position without spilling onto the frame stack.
data RevExtents : List Nat -> Type where
  RENil : RevExtents []
  RECons : (n : Nat) -> RevExtents ns -> RevExtents (n :: ns)

snocExtents : Extents f -> RevExtents ns -> Extents (f <>< ns)
snocExtents acc RENil = acc
snocExtents acc (RECons n rest) = snocExtents (acc :< n) rest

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
occupied (e :< n) (p :< j) =
  replace {p = IsSucc} (sym (volumeSnoc e n)) (bothOccupied (occupied e p) (positioned j))

||| Extents with no element have no index: what one would read is absurd.
noElement : (0 e : Extents s) -> (0 empty : volume e = Z) -> (0 i : Index s) -> b
noElement e empty i = void (uninhabited (replace {p = IsSucc} empty (occupied e i)))

||| Where the elements of extents start: nowhere, since some axis has no
||| position, or at the first index, every axis at its first position.
data Start : Extents s -> Type where
  Elementless : (0 empty : volume e = Z) -> Start e
  From : {0 e : Extents s} -> Index s -> Start e

0 countChipsZero : (f : Shape) -> (ns : List Nat) -> count f = Z -> count (f <>< ns) = Z
countChipsZero f [] eq = eq
countChipsZero f (n :: ns) eq = countChipsZero (f :< n) ns (rewrite eq in Refl)

startAcc : (0 orig : Extents (f <>< ns)) -> (0 origEq : volume orig = count (f <>< ns)) ->
           Extents f -> RevIndex ns -> Start orig
startAcc _ _ [<] suf = From (snocIndex [<] suf)
startAcc _ origEq (_ :< Z) _ =
  Elementless (trans origEq (countChipsZero (_ :< Z) _ (multZeroRightZero (count _))))
startAcc orig origEq (e :< S _) suf = startAcc orig origEq e (RCons FZ suf)

||| Where the elements of extents start, read off their lengths.
start : (e : Extents s) -> Start e
start [<] = From [<]
start ([<] :< Z) = Elementless Refl
start ([<] :< S _) = From [<FZ]
start ([<] :< Z :< _) = Elementless Refl
start ([<] :< S m :< Z) = Elementless (multZeroRightZero (S m))
start ([<] :< S _ :< S _) = From [<FZ, FZ]
start e = startAcc e (volumeIsCount e) e RNil

followAcc : Extents f -> Index f -> RevIndex ns -> Index (f <>< ns)
followAcc [<] [<] suf = snocIndex [<] suf
followAcc (_ :< Z) (_ :< j) _ = absurd j
followAcc (e :< S m) (p :< j) suf = case choose (S (finToNat j) < S m) of
  Left more => snocIndex (p :< natToFinLt (S (finToNat j)) @{more}) suf
  Right _ => followAcc e p (RCons FZ suf)

||| The index after `i` in row-major order, the last axis fastest; after the
||| last index, the first.
following : Extents s -> Index s -> Index s
following [<] [<] = [<]
following ([<] :< Z) ([<] :< j) = absurd j
following ([<] :< S m) ([<] :< j) = case choose (S (finToNat j) < S m) of
  Left more => [<natToFinLt (S (finToNat j)) @{more}]
  Right _ => [<FZ]
following ([<] :< Z :< _) ([<] :< i :< _) = absurd i
following ([<] :< _ :< Z) ([<] :< _ :< j) = absurd j
following ([<] :< S m :< S n) ([<] :< i :< j) = case choose (S (finToNat j) < S n) of
  Left more => [<i, natToFinLt (S (finToNat j)) @{more}]
  Right _ => case choose (S (finToNat i) < S m) of
    Left more => [<natToFinLt (S (finToNat i)) @{more}, FZ]
    Right _ => [<FZ, FZ]
following (e :< Z) (_ :< j) = absurd j
following (e :< S m) (p :< j) = case choose (S (finToNat j) < S m) of
  Left more => p :< natToFinLt (S (finToNat j)) @{more}
  Right _ => followAcc e p (RCons FZ RNil)

||| Tail-recursive Horner accumulation of row-major position from innermost
||| axis outward, tracking the running trailing-axes stride.
posAcc : (stride, acc : Nat) -> Extents s -> Index s -> Nat
posAcc _ acc [<] [<] = acc
posAcc stride acc _ ([<] :< j) = acc + finToNat j * stride
posAcc stride acc (e :< n) (p :< j) = posAcc (stride * n) (acc + finToNat j * stride) e p

||| The position of an index among the elements of extents, in row-major
||| order: the natural it is, as the extents and the index hold their
||| lengths and positions. One- and two-axis indices compute their offsets
||| directly without recursing; higher ranks tail-accumulate via `posAcc`.
position : Extents s -> Index s -> Nat
position _ ([<] :< j) = finToNat j
position (_ :< n) ([<] :< i :< j) = finToNat i * n + finToNat j
position [<] [<] = 0
position (e :< n) (p :< j) = posAcc n (finToNat j) e p

||| The slot of an index: its position, as the offset the slots take.
||| Computed as a natural and cast once: the stock host adds and multiplies
||| naturals as its integers are, where every step on an `Int` also wraps
||| it to 64 bits.
offset : Extents s -> Index s -> Int
offset e i = cast (position e i)

joinExtentsAcc : Extents f -> Extents c -> RevExtents ns -> Extents ((f ++ c) <>< ns)
joinExtentsAcc ef [<] suf = snocExtents ef suf
joinExtentsAcc ef (ec :< n) suf = joinExtentsAcc ef ec (RECons n suf)

||| The extents of a frame and of its cells together.
joinExtents : Extents f -> Extents c -> Extents (f ++ c)
joinExtents ef [<] = ef
joinExtents ef ([<] :< n) = ef :< n
joinExtents ef ec = joinExtentsAcc ef ec RENil

splitExtentsAcc : Cell c -> Extents (f ++ c) -> RevExtents ns -> (Extents f, Extents (c <>< ns))
splitExtentsAcc [<] e suf = (e, snocExtents [<] suf)
splitExtentsAcc (form :< _) (e :< n) suf = splitExtentsAcc form e (RECons n suf)

||| The extents of a frame and of its cells, apart, the cells' form
||| saying how many trailing axes are theirs.
splitExtents : Cell c -> Extents (f ++ c) -> (Extents f, Extents c)
splitExtents [<] e = (e, [<])
splitExtents ([<] :< _) (e :< n) = (e, [<n])
splitExtents form e = splitExtentsAcc form e RENil

0 countAppend : (f, c : Shape) -> count (f ++ c) = count f * count c
countAppend f [<] = sym (multOneRightNeutral (count f))
countAppend f (c :< n) = rewrite countAppend f c in sym (multAssociative (count f) (count c) n)

0 multSuccZeroRight : {a, b : Nat} -> IsSucc a -> a * b = Z -> b = Z
multSuccZeroRight {a = S _} {b = Z} ItIsSucc _ = Refl
multSuccZeroRight {a = S _} {b = S _} ItIsSucc eq = absurd eq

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

------------------------------------------------------------------------------
-- The generating set
------------------------------------------------------------------------------

||| The extents the array was built with.
export
shape : Array s a -> Extents s
shape (Empty e _) = e
shape (Stored e _) = e

||| Direct 1D tabulation tail loop: advances native slot counter and `Nat`
||| index together without calling `following` or checking axis bounds.
storeAfter1 : (Index [<n] -> a) -> ArrayData a -> (done : Nat) -> (slot : Int) -> (left : Nat) ->
              (0 _ : done + left = n) -> PrimIO ()
storeAfter1 _ _ _ _ Z _ w = MkIORes () w
storeAfter1 f slots done slot (S left) fits w =
  let 0 next = trans (plusSuccRightSucc done left) fits
      MkIORes _ w = prim__arraySet slots slot
        (f [<natToFinLT done {prf = replace {p = LTE (S done)} next (lteAddRight (S done))}]) w
  in storeAfter1 f slots (S done) (slot + 1) left next w

||| `f` at each of the `left` indices after `i` in row-major order, put in
||| the slots from `slot` on.
storeAfter : Extents s -> (Index s -> a) -> Index s -> ArrayData a -> (slot : Int) -> (left : Nat) -> PrimIO ()
storeAfter e f i slots slot Z w = MkIORes () w
storeAfter e f i slots slot (S left) w =
  let next = following e i
      MkIORes _ w = prim__arraySet slots slot (f next) w
  in storeAfter e f next slots (slot + 1) left w

tabulateInit0 : (Index [<] -> a) -> PrimIO (Array [<] a)
tabulateInit0 f w =
  let MkIORes slots w = prim__newArray 1 (f [<]) w
  in MkIORes (Stored [<] slots) w

tabulateInit1 : (m : Nat) -> (Index [<S m] -> a) -> PrimIO (Array [<S m] a)
tabulateInit1 m f w =
  let MkIORes slots w = prim__newArray (cast (S m)) (f [<FZ]) w
      MkIORes _ w = storeAfter1 f slots 1 1 m Refl w
  in MkIORes (Stored ([<] :< S m) slots) w

tabulateInit : Extents s -> (Index s -> a) -> Index s -> PrimIO (Array s a)
tabulateInit e f i w =
  let MkIORes slots w = prim__newArray (cast (volume e)) (f i) w
      MkIORes _ w = storeAfter e f i slots 1 (pred (volume e)) w
  in MkIORes (Stored e slots) w

||| The array whose element at each index is `f` of the index: `f` is
||| applied once at each index, in row-major order (the last axis fastest),
||| and never when the shape has no element.
export
tabulate : Extents s -> (Index s -> a) -> Array s a
tabulate [<] f = unsafePerformIO (fromPrim (tabulateInit0 f))
tabulate ([<] :< Z) _ = Empty ([<] :< Z) Refl
tabulate ([<] :< S m) f = unsafePerformIO (fromPrim (tabulateInit1 m f))
tabulate e f = case start e of
  Elementless empty => Empty e empty
  From i => unsafePerformIO (fromPrim (tabulateInit e f i))

fillInit : Extents s -> a -> PrimIO (Array s a)
fillInit e v w =
  let MkIORes slots w = prim__newArray (cast (volume e)) v w
  in MkIORes (Stored e slots) w

||| Array filled with `v` in a single allocation pass (no second write loop).
export
fillArray : Extents s -> a -> Array s a
fillArray e v = case start e of
  Elementless empty => Empty e empty
  From _ => unsafePerformIO (fromPrim (fillInit e v))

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

||| Flat left fold over `left` contiguous slots starting at `slot`.
foldSlotsL : (b -> a -> b) -> ArrayData a -> (slot : Int) -> (left : Nat) -> b -> PrimIO b
foldSlotsL _ _ _ Z acc w = MkIORes acc w
foldSlotsL g slots slot (S left) acc w =
  let MkIORes x w = prim__arrayGet slots slot w
  in foldSlotsL g slots (slot + 1) left (g acc x) w

||| Flat right fold over `left` contiguous slots stepping down from `slot`.
foldSlotsBack : (a -> b -> b) -> ArrayData a -> (slot : Int) -> (left : Nat) -> b -> PrimIO b
foldSlotsBack _ _ _ Z acc w = MkIORes acc w
foldSlotsBack g slots slot (S left) acc w =
  let MkIORes x w = prim__arrayGet slots slot w
  in foldSlotsBack g slots (slot - 1) left (g x acc) w

||| Flat left fold over every element of `x` in row-major order without
||| constructing intermediate `Index` cells or 1-element scalar arrays.
export
foldlArray : (b -> a -> b) -> b -> Array s a -> b
foldlArray _ z (Empty _ _) = z
foldlArray g z (Stored e slots) = unsafePerformIO (fromPrim (foldSlotsL g slots 0 (volume e) z))

||| Flat right fold over every element of `x` in row-major order without
||| reshaping or casting indices per element.
export
foldrArray : (a -> b -> b) -> b -> Array s a -> b
foldrArray _ z (Empty _ _) = z
foldrArray g z (Stored e slots) = case volume e of
  Z => z
  S rest => unsafePerformIO (fromPrim (foldSlotsBack g slots (cast rest) (S rest) z))

mapRun : (a -> b) -> (source : ArrayData a) -> (target : ArrayData b) -> (slot : Int) -> (left : Nat) -> PrimIO ()
mapRun _ _ _ _ Z w = MkIORes () w
mapRun f source target slot (S left) w =
  let MkIORes x w = prim__arrayGet source slot w
      MkIORes _ w = prim__arraySet target slot (f x) w
  in mapRun f source target (slot + 1) left w

mapInit : (a -> b) -> Extents s -> ArrayData a -> (rest : Nat) -> PrimIO (Array s b)
mapInit f e slots rest w =
  let MkIORes x0 w = prim__arrayGet slots 0 w
      MkIORes target w = prim__newArray (cast (S rest)) (f x0) w
      MkIORes _ w = mapRun f slots target 1 rest w
  in MkIORes (Stored e target) w

mapStored : (a -> b) -> (e : Extents s) -> ArrayData a -> (n : Nat) -> (0 _ : volume e = n) -> Array s b
mapStored _ e _ Z empty = Empty e empty
mapStored f e slots (S rest) _ = unsafePerformIO (fromPrim (mapInit f e slots rest))

||| Elementwise map in row-major slot order with zero `Index` allocation.
export
mapArray : (a -> b) -> Array s a -> Array s b
mapArray _ (Empty e empty) = Empty e empty
mapArray f (Stored e slots) = mapStored f e slots (volume e) Refl

zipRun : (a -> b -> c) -> (xs : ArrayData a) -> (ys : ArrayData b) -> (target : ArrayData c) ->
         (slot : Int) -> (left : Nat) -> PrimIO ()
zipRun _ _ _ _ _ Z w = MkIORes () w
zipRun f xs ys target slot (S left) w =
  let MkIORes x w = prim__arrayGet xs slot w
      MkIORes y w = prim__arrayGet ys slot w
      MkIORes _ w = prim__arraySet target slot (f x y) w
  in zipRun f xs ys target (slot + 1) left w

zipInit : (a -> b -> c) -> Extents s -> ArrayData a -> ArrayData b -> (rest : Nat) -> PrimIO (Array s c)
zipInit f e xs ys rest w =
  let MkIORes x0 w = prim__arrayGet xs 0 w
      MkIORes y0 w = prim__arrayGet ys 0 w
      MkIORes target w = prim__newArray (cast (S rest)) (f x0 y0) w
      MkIORes _ w = zipRun f xs ys target 1 rest w
  in MkIORes (Stored e target) w

zipStored : (a -> b -> c) -> (e : Extents s) -> ArrayData a -> ArrayData b ->
            (n : Nat) -> (0 _ : volume e = n) -> Array s c
zipStored _ e _ _ Z empty = Empty e empty
zipStored f e xs ys (S rest) _ = unsafePerformIO (fromPrim (zipInit f e xs ys rest))

||| Elementwise zip in row-major slot order with zero `Index` allocation.
export
zipArray : (a -> b -> c) -> Array s a -> Array s b -> Array s c
zipArray _ (Empty e empty) _ = Empty e empty
zipArray _ _ (Empty e empty) = Empty e empty
zipArray f (Stored e xs) (Stored _ ys) = zipStored f e xs ys (volume e) Refl

foldFrame : (b -> a -> b) -> Array f b -> Array (f :< n) a -> Extents (f :< n) -> Array f b
foldFrame _ z (Empty _ _) _ = z
foldFrame g z (Stored _ slots) (fe :< len) =
  tabulate fe (\q => unsafePerformIO (fromPrim (foldSlotsL g slots (offset fe q * cast len) len (z !! q))))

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

scanInit : (b -> a -> b) -> Extents (f :< n) -> ArrayData b -> ArrayData a -> (width, rows : Nat) ->
           PrimIO (Array (f :< n) b)
scanInit g e starts slots width rows w =
  let MkIORes z0 w = prim__arrayGet starts 0 w
      MkIORes target w = prim__newArray (cast (volume e)) z0 w
      MkIORes _ w = scanRows g starts 0 slots target 0 (cast width) width rows w
  in MkIORes (Stored e target) w

0 emptyFrameScan : (fe' : Extents f) -> (fe : Extents f) -> (n : Nat) -> volume fe' = Z -> volume (fe :< n) = Z
emptyFrameScan fe' fe n emptyF =
  trans (volumeIsCount (fe :< n))
    (rewrite sym (volumeIsCount fe') in rewrite emptyF in Refl)

scanned : (b -> a -> b) -> Array f b -> Array (f :< n) a -> Extents (f :< n) -> Array (f :< n) b
scanned _ _ (Empty e empty) _ = Empty e empty
scanned _ (Empty fe' emptyF) _ (fe :< n) = Empty (fe :< n) (emptyFrameScan fe' fe n emptyF)
scanned g (Stored _ starts) (Stored _ slots) (fe :< n) = case start (fe :< n) of
  Elementless empty => Empty (fe :< n) empty
  From _ => unsafePerformIO (fromPrim (scanInit g (fe :< n) starts slots n (volume fe)))

||| At `p :< j`, the left fold from `z !! p` over `x !! (p :< 0)` to
||| `x !! (p :< j)`, inclusive.
export
scanLast : (b -> a -> b) -> Array f b -> Array (f :< n) a -> Array (f :< n) b
scanLast g z x = scanned g z x (shape x)

copySlice : Extents c -> ArrayData a -> (from : Int) -> (len : Nat) -> PrimIO (Array c a)
copySlice ec src from len w =
  let MkIORes first w = prim__arrayGet src from w
      MkIORes target w = prim__newArray (cast len) first w
      MkIORes _ w = copyRun src (from + 1) 1 target 1 1 (pred len) w
  in MkIORes (Stored ec target) w

0 emptyCellOf : {f, c : Shape} -> (e : Extents (f ++ c)) -> (ef : Extents f) -> (ec : Extents c) ->
                Index f -> volume e = Z -> volume ec = Z
emptyCellOf {f} {c} e ef ec p empty =
  let 0 prodZ : (volume ef * volume ec = Z)
      prodZ = trans (cong2 (*) (volumeIsCount ef) (volumeIsCount ec))
                (trans (sym (countAppend f c)) (trans (sym (volumeIsCount e)) empty))
  in multSuccZeroRight (occupied ef p) prodZ

||| At each index `p` of the frame, the cell of `x` under `p`, its shape the
||| trailing axes the cell's form takes.
export
nest : Cell c -> Array (f ++ c) a -> Array f (Array c a)
nest form (Empty e empty) =
  let (ef, ec) = splitExtents form e in
  case start ef of
    Elementless emptyF => Empty ef emptyF
    From p => fillArray ef (Empty ec (emptyCellOf e ef ec p empty))
nest form (Stored e slots) =
  let (ef, ec) = splitExtents form e in
  case start ec of
    Elementless emptyC => fillArray ef (Empty ec emptyC)
    From _ =>
      let volEc = volume ec
          volEcInt : Int = cast volEc
      in tabulate ef (\p => unsafePerformIO (fromPrim (copySlice ec slots (offset ef p * volEcInt) volEc)))

copyCellRun : Array c a -> ArrayData a -> (to : Int) -> (width : Nat) -> PrimIO ()
copyCellRun (Empty _ _) _ _ _ w = MkIORes () w
copyCellRun (Stored _ slots) target to width w = copyRun slots 0 1 target to 1 width w

||| The cells of `left` slots of `cells` from `at` on, each a run of
||| `width` slots copied into `target`, the runs one after another from
||| `to` on.
mergeRuns : (cells : ArrayData (Array c a)) -> (at : Int) -> (target : ArrayData a) -> (to, width' : Int) ->
            (width, left : Nat) -> PrimIO ()
mergeRuns cells at target to width' width Z w = MkIORes () w
mergeRuns cells at target to width' width (S left) w =
  let MkIORes cell w = prim__arrayGet cells at w
      MkIORes _ w = copyCellRun cell target to width w
  in mergeRuns cells (at + 1) target (to + width') width' width left w

mergeInit : Extents (f ++ c) -> ArrayData (Array c a) -> a -> (width, rows : Nat) -> PrimIO (Array (f ++ c) a)
mergeInit e cells first width rows w =
  let MkIORes target w = prim__newArray (cast (volume e)) first w
      MkIORes _ w = mergeRuns cells 0 target 0 (cast width) width rows w
  in MkIORes (Stored e target) w

0 emptyJoinLeft : {f, c : Shape} -> (ef : Extents f) -> (ec : Extents c) -> volume ef = Z -> volume (joinExtents ef ec) = Z
emptyJoinLeft {f} {c} ef ec emptyF =
  trans (volumeIsCount (joinExtents ef ec))
    (trans (countAppend f c) (rewrite sym (volumeIsCount ef) in rewrite emptyF in Refl))

0 emptyJoinRight : {f, c : Shape} -> (e : Extents (f ++ c)) -> (ec' : Extents c) -> volume ec' = Z -> volume e = Z
emptyJoinRight {f} {c} e ec' emptyC =
  trans (volumeIsCount e)
    (trans (countAppend f c)
      (rewrite sym (volumeIsCount ec') in rewrite emptyC in multZeroRightZero (count f)))

merged : Extents c -> Array f (Array c a) -> Extents f -> Array (f ++ c) a
merged ec (Empty ef emptyF) _ = Empty (joinExtents ef ec) (emptyJoinLeft ef ec emptyF)
merged ec (Stored ef cells) _ =
  let e = joinExtents ef ec in
  case start e of
    Elementless empty => Empty e empty
    From _ => case readSlot cells 0 of
      Empty ec' emptyC => Empty e (emptyJoinRight e ec' emptyC)
      Stored _ firstSlots =>
        unsafePerformIO (fromPrim (mergeInit e cells (readSlot firstSlots 0) (volume ec) (volume ef)))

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

transposeInit : Extents (f :< n :< m) -> ArrayData a -> (rows, cols, frames : Nat) -> PrimIO (Array (f :< n :< m) a)
transposeInit e slots rows cols frames w =
  let MkIORes first w = prim__arrayGet slots 0 w
      MkIORes target w = prim__newArray (cast (volume e)) first w
      MkIORes _ w = turnFrames slots target 0 (cast (rows * cols)) rows cols frames w
  in MkIORes (Stored e target) w

0 emptyTranspose : {f : Shape} -> {m, n : Nat} -> (e0 : Extents (f :< m :< n)) -> (fe : Extents f) ->
                   volume e0 = Z -> volume (fe :< n :< m) = Z
emptyTranspose {f} {m} {n} e0 fe empty =
  let 0 swapCount : (Array.Core.count (f :< n :< m) = Array.Core.count (f :< m :< n))
      swapCount = trans (sym (multAssociative (Array.Core.count f) n m))
                    (trans (cong (Array.Core.count f *) (multCommutative n m))
                           (multAssociative (Array.Core.count f) m n))
  in trans (volumeIsCount (fe :< n :< m))
       (trans swapCount (trans (sym (volumeIsCount e0)) empty))

transposed : Array (f :< m :< n) a -> Extents (f :< m :< n) -> Array (f :< n :< m) a
transposed (Empty e0 empty) (fe :< m :< n) = Empty (fe :< n :< m) (emptyTranspose e0 fe empty)
transposed (Stored _ slots) (fe :< m :< n) = case start (fe :< n :< m) of
  Elementless empty => Empty (fe :< n :< m) empty
  From _ => unsafePerformIO (fromPrim (transposeInit (fe :< n :< m) slots m n (volume fe)))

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

takeInit : Extents (f :< k) -> ArrayData a -> (srcWidth, dstWidth, rows : Nat) -> PrimIO (Array (f :< k) a)
takeInit e slots srcWidth dstWidth rows w =
  let MkIORes first w = prim__arrayGet slots 0 w
      MkIORes target w = prim__newArray (cast (volume e)) first w
      MkIORes _ w = copyRows slots 0 (cast srcWidth) target 0 (cast dstWidth) dstWidth rows w
  in MkIORes (Stored e target) w

||| An array of one row of `n`, or of many: the first `k` elements of one
||| row are the leading slots of its own, so the result holds them as
||| they are; of many rows, each row's first `k` are copied, after one
||| another, into fresh slots.
taken : (k : Nat) -> (0 fits : LTE k n) -> Array (f :< n) a -> Extents (f :< n) -> Array (f :< k) a
taken k fits x (fe :< n) = case start (fe :< k) of
  Elementless empty => Empty (fe :< k) empty
  From i =>
    let slots = slotsOf x (leading fits i) in
    case volume fe of
      1 => Stored (fe :< k) slots
      rows => unsafePerformIO (fromPrim (takeInit (fe :< k) slots n k rows))

||| The first `k` positions of the last axis: at `p :< j`, `x !! (p :< j)`.
export
take : (k : Nat) -> {auto 0 fits : LTE k n} -> Array (f :< n) a -> Array (f :< k) a
take k @{fits} x = taken k fits x (shape x)

||| The index of `x` an index of its positions after the first `k` names:
||| `k` further on.
trailing : (k : Nat) -> (0 _ : LTE k n) -> Index (f :< minus n k) -> Index (f :< n)
trailing k fits (p :< j) = p :< past k fits j

dropInit : Extents (f :< minus n k) -> ArrayData a -> (skip, srcWidth, rows : Nat) -> PrimIO (Array (f :< minus n k) a)
dropInit e slots skip srcWidth rows w =
  let width = minus srcWidth skip
      MkIORes first w = prim__arrayGet slots (cast skip) w
      MkIORes target w = prim__newArray (cast (volume e)) first w
      MkIORes _ w = copyRows slots (cast skip) (cast srcWidth) target 0 (cast width) width rows w
  in MkIORes (Stored e target) w

dropped : (k : Nat) -> (0 fits : LTE k n) -> Array (f :< n) a -> Extents (f :< n) -> Array (f :< minus n k) a
dropped k fits x (fe :< n) = case start (fe :< minus n k) of
  Elementless empty => Empty (fe :< minus n k) empty
  From i =>
    let slots = slotsOf x (trailing k fits i) in
    unsafePerformIO (fromPrim (dropInit (fe :< minus n k) slots k n (volume fe)))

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

copyArrRows : Array s a -> (across : Int) -> ArrayData a -> (to, along : Int) -> (width, rows : Nat) -> PrimIO ()
copyArrRows (Empty _ _) _ _ _ _ _ _ w = MkIORes () w
copyArrRows (Stored _ slots) across target to along width rows w =
  copyRows slots 0 across target to along width rows w

appendInit : Extents (f :< n + m) -> a -> Array (f :< n) a -> Array (f :< m) a -> (w1, w2, rows : Nat) ->
             PrimIO (Array (f :< n + m) a)
appendInit e first x y w1 w2 rows w =
  let MkIORes target w = prim__newArray (cast (volume e)) first w
      along : Int = cast (w1 + w2)
      MkIORes _ w = copyArrRows x (cast w1) target 0 along w1 rows w
      MkIORes _ w = copyArrRows y (cast w2) target (cast w1) along w2 rows w
  in MkIORes (Stored e target) w

appended : Array (f :< n) a -> Array (f :< m) a -> Extents (f :< n) -> Extents (f :< m) -> Array (f :< n + m) a
appended x y (fe :< n) (_ :< m) = case start (fe :< n + m) of
  Elementless empty => Empty (fe :< n + m) empty
  From i => unsafePerformIO (fromPrim (appendInit (fe :< n + m) (joinedAt n x y i) x y n m (volume fe)))

||| The two arrays one after the other along the last axis: at `p :< j`,
||| `x !! (p :< j)` for `j < n`, else `y !! (p :< j - n)`.
export
(++) : Array (f :< n) a -> Array (f :< m) a -> Array (f :< n + m) a
x ++ y = appended x y (shape x) (shape y)

padInit : Extents (f :< lo + n + hi) -> a -> Array (f :< n) a -> (padLo, width, padHi, rows : Nat) ->
          PrimIO (Array (f :< lo + n + hi) a)
padInit e v x padLo width padHi rows w =
  let MkIORes target w = prim__newArray (cast (volume e)) v w
      MkIORes _ w = copyArrRows x (cast width) target (cast padLo) (cast (padLo + width + padHi)) width rows w
  in MkIORes (Stored e target) w

padded : (lo, hi : Nat) -> a -> Array (f :< n) a -> Extents (f :< n) -> Array (f :< lo + n + hi) a
padded lo hi v x (fe :< n) = case start (fe :< lo + n + hi) of
  Elementless empty => Empty (fe :< lo + n + hi) empty
  From _ => unsafePerformIO (fromPrim (padInit (fe :< lo + n + hi) v x lo n hi (volume fe)))

||| `lo` copies of `v`, the elements, then `hi` copies of `v`, along the last
||| axis.
export
pad : (lo, hi : Nat) -> a -> Array (f :< n) a -> Array (f :< lo + n + hi) a
pad lo hi v x = padded lo hi v x (shape x)

updateInit : Extents s -> ArrayData a -> (at : Int) -> a -> PrimIO (Array s a)
updateInit e slots at v w =
  let MkIORes target w = prim__newArray (cast (volume e)) v w
      MkIORes _ w = copyRun slots 0 1 target 0 1 (volume e) w
      MkIORes _ w = prim__arraySet target at v w
  in MkIORes (Stored e target) w

||| A new array equal to `x` but `v` at `i`; `x` itself is unchanged.
export
update : Array s a -> Index s -> a -> Array s a
update (Empty e empty) i v = noElement e empty i
update (Stored e slots) i v = unsafePerformIO (fromPrim (updateInit e slots (offset e i) v))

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

  ||| Read just the innermost length, keeping the extents in the array.
  export
  lastExtent : (1 _ : LArray (f :< n) a) -> Res (Singleton n) (const (LArray (f :< n) a))
  lastExtent (LEmpty e@(_ :< n) empty) = Val n # LEmpty e empty
  lastExtent (LStored e@(_ :< n) slots) = Val n # LStored e slots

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
  peek (FStored e@(_ :< m) slots) at = case choose (at < m) of
    Left more => Holds (FStored e slots) (readSlot slots (cast at)) (ltOpReflectsLT at m more)
    Right _ => End (FStored e slots)

||| Replace every slot in place with `f` of its element, in row-major order.
mapSlotsL : (a -> a) -> ArrayData a -> (slot : Int) -> (left : Nat) -> PrimIO (ArrayData a)
mapSlotsL _ slots _ Z w = MkIORes slots w
mapSlotsL f slots slot (S left) w =
  let MkIORes x w = prim__arrayGet slots slot w
      MkIORes _ w = prim__arraySet slots slot (f x) w
  in mapSlotsL f slots (slot + 1) left w

||| Left-fold every slot in row-major order, returning the accumulator and
||| linear array in one chained world action.
foldlSlots : (b -> a -> b) -> b -> Extents s -> ArrayData a -> PrimIO (Res b (const (LArray s a)))
foldlSlots g z e slots w =
  let MkIORes acc w = foldSlotsL g slots 0 (volume e) z w
  in MkIORes (acc # LStored e slots) w

traverseLoop1 : (Index [<n] -> a -> (1 _ : t) -> Res a (const t)) ->
                Extents [<n] -> ArrayData a -> (done : Nat) -> (slot : Int) -> (left : Nat) ->
                (0 _ : done + left = n) -> (1 _ : t) -> LPair t (LArray [<n] a)
traverseLoop1 _ e slots _ _ Z _ st = st # LStored e slots
traverseLoop1 f e slots done slot (S left) fits st =
  let 0 next = trans (plusSuccRightSucc done left) fits
      x = readSlot slots slot
      y # st' = f [<natToFinLT done {prf = replace {p = LTE (S done)} next (lteAddRight (S done))}] x st
      slots' = unsafePerformIO (fromPrim (writeSlot slots slot y))
  in traverseLoop1 f e slots' (S done) (slot + 1) left next st'

traverseLoop : (Index s -> a -> (1 _ : t) -> Res a (const t)) ->
               Extents s -> ArrayData a -> Index s -> (slot : Int) -> (left : Nat) ->
               (1 _ : t) -> LPair t (LArray s a)
traverseLoop _ e slots _ _ Z st = st # LStored e slots
traverseLoop f e slots i slot (S left) st =
  let x = readSlot slots slot
      y # st' = f i x st
      slots' = unsafePerformIO (fromPrim (writeSlot slots slot y))
  in case left of
       Z => st' # LStored e slots'
       S _ => traverseLoop f e slots' (following e i) (slot + 1) left st'

scatterSlots : (b -> a -> b) -> Extents t -> ArrayData b ->
               ArrayData (Index t) -> ArrayData a -> (slot : Int) -> (left : Nat) -> PrimIO ()
scatterSlots _ _ _ _ _ _ Z w = MkIORes () w
scatterSlots g te accSlots oSlots vSlots slot (S left) w =
  let MkIORes o w = prim__arrayGet oSlots slot w
      MkIORes v w = prim__arrayGet vSlots slot w
      at = offset te o
      MkIORes x w = prim__arrayGet accSlots at w
      MkIORes _ w = prim__arraySet accSlots at (g x v) w
  in scatterSlots g te accSlots oSlots vSlots (slot + 1) left w

scatterCopy : (b -> a -> b) -> Extents t -> ArrayData b ->
              ArrayData (Index t) -> ArrayData a -> (left : Nat) -> PrimIO (Array t b)
scatterCopy g te zSlots oSlots vSlots left w =
  let MkIORes first w = prim__arrayGet zSlots 0 w
      MkIORes target w = prim__newArray (cast (volume te)) first w
      MkIORes _ w = copyRun zSlots 1 1 target 1 1 (pred (volume te)) w
      MkIORes _ w = scatterSlots g te target oSlots vSlots 0 left w
  in MkIORes (Stored te target) w

||| Replace every element of a linear array in place in row-major order.
export
mapLArray : (a -> a) -> (1 _ : LArray s a) -> LArray s a
mapLArray _ (LEmpty e empty) = LEmpty e empty
mapLArray f (LStored e slots) =
  LStored e (unsafePerformIO (fromPrim (mapSlotsL f slots 0 (volume e))))

||| Left-fold every element of a linear array in row-major order, returning
||| the array unchanged.
export
foldlLArray : (b -> a -> b) -> b -> (1 _ : LArray s a) -> Res b (const (LArray s a))
foldlLArray _ z (LEmpty e empty) = z # LEmpty e empty
foldlLArray g z (LStored e slots) = unsafePerformIO (fromPrim (foldlSlots g z e slots))

||| Traverse a linear array in place in row-major order, threading linear
||| state without intermediate `LPair`/`Res` allocations or `offset` calls.
export
traverseLArray : (Index s -> a -> (1 _ : t) -> Res a (const t)) -> (1 _ : t) -> (1 _ : LArray s a) ->
                 LPair t (LArray s a)
traverseLArray _ st (LEmpty e empty) = st # LEmpty e empty
traverseLArray f st (LStored ([<] :< n) slots) = traverseLoop1 f ([<] :< n) slots 0 0 n Refl st
traverseLArray f st (LStored e slots) = case start e of
  Elementless empty => st # LEmpty e empty
  From i => traverseLoop f e slots i 0 (volume e) st

||| Scatter-fold `values` into a copy of `z` at the indices given by `owners`
||| in flat row-major slot order.
export
scatterArray : (b -> a -> b) -> Array t b -> Array s (Index t) -> Array s a -> Array t b
scatterArray _ z (Empty _ _) _ = z
scatterArray _ z _ (Empty _ _) = z
scatterArray _ (Empty te empty) _ _ = Empty te empty
scatterArray g (Stored te zSlots) (Stored _ oSlots) (Stored e vSlots) = case start te of
  Elementless empty => Empty te empty
  From _ => unsafePerformIO (fromPrim (scatterCopy g te zSlots oSlots vSlots (volume e)))

------------------------------------------------------------------------------
-- From the world
------------------------------------------------------------------------------

actAfter1 : (Index [<n] -> IO a) -> ArrayData a -> (done : Nat) -> (slot : Int) -> (left : Nat) ->
            (0 _ : done + left = n) -> PrimIO ()
actAfter1 _ _ _ _ Z _ w = MkIORes () w
actAfter1 act slots done slot (S left) fits w =
  let 0 next = trans (plusSuccRightSucc done left) fits
      MkIORes v w = toPrim (act [<natToFinLT done {prf = replace {p = LTE (S done)} next (lteAddRight (S done))}]) w
      MkIORes _ w = prim__arraySet slots slot v w
  in actAfter1 act slots (S done) (slot + 1) left next w

actFrom0 : (Index [<] -> IO a) -> PrimIO (Array [<] a)
actFrom0 act w =
  let MkIORes v w = toPrim (act [<]) w
      MkIORes slots w = prim__newArray 1 v w
  in MkIORes (Stored [<] slots) w

actFrom1 : (m : Nat) -> (Index [<S m] -> IO a) -> PrimIO (Array [<S m] a)
actFrom1 m act w =
  let MkIORes v w = toPrim (act [<FZ]) w
      MkIORes slots w = prim__newArray (cast (S m)) v w
      MkIORes _ w = actAfter1 act slots 1 1 m Refl w
  in MkIORes (Stored ([<] :< S m) slots) w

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
      MkIORes slots w = prim__newArray (cast (volume e)) v w
      MkIORes _ w = actAfter e act i slots 1 (pred (volume e)) w
  in MkIORes (Stored e slots) w

||| The array whose element at each index is the result of `act` at the
||| index: the actions run once each, in row-major order and in the
||| world's order, and none runs when the shape has no element. This is
||| how a value is taken from something the world orders (a buffer, an
||| `IOArray`) once, so that the code that reads it after is pure.
export
tabulateIO : Extents s -> (Index s -> IO a) -> IO (Array s a)
tabulateIO [<] act = fromPrim (actFrom0 act)
tabulateIO ([<] :< Z) _ = pure (Empty ([<] :< Z) Refl)
tabulateIO ([<] :< S m) act = fromPrim (actFrom1 m act)
tabulateIO e act = case start e of
  Elementless empty => pure (Empty e empty)
  From i => fromPrim (actFrom e act i)

------------------------------------------------------------------------------
-- Direct-Style Linear Region Kernel (Zero-Closure, Int-Indexed, Zero-Copy)
------------------------------------------------------------------------------

-- Zero-byte linear capability token and erased-extent flat array handles.
-- Private constructors guarantee rank-2 region confinement and prevent forging
-- or mutating arrays after `closeRegion` permanently consumes `Tok r`.

||| Zero-byte linear capability token for region `r`. Threaded at quantity 1
||| through direct-style functions so every mutation is strictly sequenced with
||| zero monadic closure allocation.
export
data Tok : (0 r : Type) -> Type where
  MkTok : Tok r

||| Witness that region `r`'s linear capability `Tok r` has been permanently
||| consumed. Because no handle in `r` can ever be written again, every `Flat`
||| in `r` may be frozen into an immutable `Vector` in O(1) with zero copy.
export
data Closed : (0 r : Type) -> Type where
  MkClosed : Closed r

||| Unboxed mutable flat array of `cap` elements scoped to erased region `r`.
||| Both `r` and `cap` are quantity-0 erased; at runtime this is a single raw
||| `ArrayData a` pointer with zero wrapper boxing.
export
data Flat : (0 r : Type) -> (0 cap : Nat) -> Type -> Type where
  MkFlat : (slots : ArrayData a) -> Flat r cap a

||| Read-only zero-wrapper view over a non-empty immutable `Vector n a`,
||| supporting O(1) `Int`-indexed reads with zero `Nat`/`Fin` overhead.
export
data ROFlat : (0 n : Nat) -> Type -> Type where
  MkROFlat : (slots : ArrayData a) -> ROFlat n a

||| Uniquely owned linear unboxed flat array of `cap` elements (`0 cap` erased),
||| supporting in-place `Int`-indexed mutation and O(1) zero-copy `freezeLFlat`.
export
data LFlat : (0 cap : Nat) -> Type -> Type where
  MkLFlat : (slots : ArrayData a) -> LFlat cap a

seqTok : Int -> (1 _ : Tok r) -> Tok r
seqTok _ tok = tok

pairTok : a -> (1 _ : Tok r) -> Res a (const (Tok r))
pairTok x tok = x # tok

writeFlatPrim : ArrayData a -> Int -> a -> PrimIO Int
writeFlatPrim slots i v w =
  let MkIORes _ w1 = prim__arraySet slots i v w
  in MkIORes 0 w1

swapFlatPrim : ArrayData a -> Int -> Int -> PrimIO Int
swapFlatPrim slots i j w =
  let MkIORes _ w1 = swapSlots slots i j w
  in MkIORes 0 w1

unwrapRegion : (1 _ : Res a (const (Tok ()))) -> a
unwrapRegion (x # MkTok) = x

||| Run a rank-2 region-polymorphic direct-style linear computation, discharging
||| the linear `Tok r` at scope exit.
export
runRegion : ((0 r : Type) -> (1 _ : Tok r) -> Res a (const (Tok r))) -> a
runRegion f = unwrapRegion (f () MkTok)

||| Run a rank-2 region-polymorphic computation that permanently closes its
||| linear `Tok r` (via `closeRegion`) before returning an unrestricted result
||| (such as zero-copy frozen `Vector`s).
export
runRegionClosed : ((0 r : Type) -> (1 _ : Tok r) -> !* a) -> a
runRegionClosed f = unrestricted (f () MkTok)

||| Permanently consume region `r`'s linear write token `Tok r`, producing an
||| unrestricted `Closed r` witness authorizing O(1) zero-copy freezing of any
||| `Flat r cap a` allocated in region `r`.
export
closeRegion : (1 _ : Tok r) -> !* (Closed r)
closeRegion MkTok = MkBang MkClosed

||| Allocate a fresh `Flat r cap a` of `cap` elements initialized to `v`.
export
newFlat : (cap : Nat) -> a -> (1 _ : Tok r) -> Res (Flat r cap a) (const (Tok r))
newFlat cap v tok =
  pairTok (MkFlat (unsafePerformIO (fromPrim (prim__newArray (cast cap) v)))) tok

public export
clampNonNegInt : Int -> Int
clampNonNegInt n = if n < 0 then 0 else n

||| Allocate a fresh `Flat r (cast (clampNonNegInt n)) a` using a machine `Int`
||| capacity (clamped to `>= 0`).
export
newFlatInt : (n : Int) -> a -> (1 _ : Tok r) -> Res (Flat r (cast (clampNonNegInt n)) a) (const (Tok r))
newFlatInt n v tok =
  pairTok (MkFlat (unsafePerformIO (fromPrim (prim__newArray (clampNonNegInt n) v)))) tok

||| Read element at machine `Int` index `i` from a region-scoped `Flat`.
export
readFlat : Flat r cap a -> Int -> (1 _ : Tok r) -> Res a (const (Tok r))
readFlat (MkFlat slots) i tok =
  pairTok (unsafePerformIO (fromPrim (prim__arrayGet slots i))) tok

||| Write `v` at machine `Int` index `i` in a region-scoped `Flat`.
export
writeFlat : Flat r cap a -> Int -> a -> (1 _ : Tok r) -> Tok r
writeFlat (MkFlat slots) i v tok =
  seqTok (unsafePerformIO (fromPrim (writeFlatPrim slots i v))) tok

||| Swap elements at machine `Int` indices `i` and `j` in place.
export
swapFlat : Flat r cap a -> Int -> Int -> (1 _ : Tok r) -> Tok r
swapFlat (MkFlat slots) i j tok =
  seqTok (unsafePerformIO (fromPrim (swapFlatPrim slots i j))) tok

||| Atomically swap `v` into index `i`, returning the previous element.
export
exchangeFlat : Flat r cap a -> Int -> a -> (1 _ : Tok r) -> Res a (const (Tok r))
exchangeFlat (MkFlat slots) i v tok =
  pairTok (unsafePerformIO (fromPrim (exchangeRaw slots i v))) tok

||| Freeze a `Flat r cap a` into an immutable `Vector k a` in O(1) with ZERO
||| copy, justified by `Closed r` (write token permanently consumed) and erased
||| length proof `LTE k cap`.
export
freezeClosed : Closed r -> (k : Nat) -> {auto 0 fits : LTE k cap} -> Flat r cap a -> Vector k a
freezeClosed _ Z _ = Empty ([<] :< Z) Refl
freezeClosed _ (S m) (MkFlat slots) = Stored ([<] :< S m) slots

||| Freeze all `cap` elements of a `Flat r cap a` into `Vector cap a` in O(1)
||| with ZERO copy.
export
freezeClosedAll : Closed r -> (cap : Nat) -> Flat r cap a -> Vector cap a
freezeClosedAll c cap arr = freezeClosed c cap {fits = reflexive} arr

||| Obtain a zero-copy, zero-wrapper `ROFlat n a` for direct `Int`-indexed reads
||| from an immutable `Vector n a`. Returns `Nothing` iff the vector is empty.
export
asROFlat : Vector n a -> Maybe (ROFlat n a)
asROFlat (Empty _ _) = Nothing
asROFlat (Stored _ slots) = Just (MkROFlat slots)

||| Direct O(1) `Int`-indexed read from a read-only `ROFlat n a`.
export
readRO : ROFlat n a -> Int -> a
readRO (MkROFlat slots) i = readSlot slots i

||| Run a linear continuation with a fresh uniquely owned `LFlat cap a`.
export
withLFlat : (cap : Nat) -> a -> (1 _ : (1 _ : LFlat cap a) -> !* b) -> !* b
withLFlat cap v k =
  k (MkLFlat (unsafePerformIO (fromPrim (prim__newArray (cast cap) v))))

||| Read element at machine `Int` index `i` from a linear `LFlat`, returning it
||| with the array.
export
readLFlat : (1 _ : LFlat cap a) -> Int -> Res a (const (LFlat cap a))
readLFlat (MkLFlat slots) i = readSlot slots i # MkLFlat slots

||| Write `v` at machine `Int` index `i` in a linear `LFlat` in place.
export
writeLFlat : (1 _ : LFlat cap a) -> Int -> a -> LFlat cap a
writeLFlat (MkLFlat slots) i v =
  MkLFlat (unsafePerformIO (fromPrim (writeSlot slots i v)))

||| Swap elements `i` and `j` in a linear `LFlat` in place.
export
swapLFlat : (1 _ : LFlat cap a) -> Int -> Int -> LFlat cap a
swapLFlat (MkLFlat slots) i j =
  MkLFlat (unsafePerformIO (fromPrim (swapSlots slots i j)))

||| Consume a linear `LFlat cap a` and freeze its leading `k <= cap` elements
||| into an immutable `Vector k a` in O(1) with ZERO copy.
export
freezeLFlat : (k : Nat) -> {auto 0 fits : LTE k cap} -> (1 _ : LFlat cap a) -> !* (Vector k a)
freezeLFlat Z (MkLFlat _) = MkBang (Empty ([<] :< Z) Refl)
freezeLFlat (S m) (MkLFlat slots) = MkBang (Stored ([<] :< S m) slots)

fillFlatPrim : ArrayData a -> Int -> Int -> a -> PrimIO Int
fillFlatPrim slots i end v w =
  if i >= end then MkIORes 0 w
  else let MkIORes _ w1 = prim__arraySet slots i v w
       in fillFlatPrim slots (assert_smaller i (i + 1)) end v w1

copyFlatPrim : ArrayData a -> Int -> ArrayData a -> Int -> Int -> PrimIO Int
copyFlatPrim src si dst di left w =
  if left <= 0 then MkIORes 0 w
  else let MkIORes x w1 = prim__arrayGet src si w
           MkIORes _ w2 = prim__arraySet dst di x w1
       in copyFlatPrim src (si + 1) dst (di + 1) (assert_smaller left (left - 1)) w2

||| Fill `[start, start + count)` of a `Flat` array with `v` in a tight unboxed
||| `Int` loop.
export
fillFlatRange : Flat r cap a -> (start, count : Int) -> a -> (1 _ : Tok r) -> Tok r
fillFlatRange (MkFlat slots) start count v tok =
  if count <= 0 then tok
  else seqTok (unsafePerformIO (fromPrim (fillFlatPrim slots start (start + count) v))) tok

||| Copy `count` elements from `src[srcOff..]` into `dst[dstOff..]` in a tight
||| unboxed `Int` loop.
export
copyFlatRange : Flat r capS a -> (srcOff : Int) -> Flat r capD a -> (dstOff, count : Int) ->
                (1 _ : Tok r) -> Tok r
copyFlatRange (MkFlat src) srcOff (MkFlat dst) dstOff count tok =
  if count <= 0 then tok
  else seqTok (unsafePerformIO (fromPrim (copyFlatPrim src srcOff dst dstOff count))) tok

||| Copy `count` elements from immutable `ROFlat` `src[srcOff..]` into `dst[dstOff..]`.
export
copyROToFlat : ROFlat capS a -> (srcOff : Int) -> Flat r capD a -> (dstOff, count : Int) ->
               (1 _ : Tok r) -> Tok r
copyROToFlat (MkROFlat src) srcOff (MkFlat dst) dstOff count tok =
  if count <= 0 then tok
  else seqTok (unsafePerformIO (fromPrim (copyFlatPrim src srcOff dst dstOff count))) tok

------------------------------------------------------------------------------
-- Direct-Style Zero-Box Linear Region Kernel (`PrimIO` / `IORes` Receipt)
------------------------------------------------------------------------------

||| Run a rank-2 region-polymorphic direct-style computation using Idris 2's
||| zero-box linear `PrimIO` / `IORes` receipt threading. Every `readFlatW`,
||| `writeFlatW`, and scalar-record return lowers directly to unboxed loads,
||| stores, and CPU registers with zero receipt cells and zero closures.
export
runFlatW : ((0 r : Type) -> PrimIO a) -> a
runFlatW f = unsafePerformIO (fromPrim (f ()))

||| Two-phase rank-2 region runner: `build` mutates region-scoped `Flat r`
||| arrays via zero-box `PrimIO`, permanently ending the mutable phase upon
||| returning `res r`, then passes `Closed r` to `freeze` for O(1) zero-copy
||| `freezeClosed` / `freezeClosedAll`.
export
runFlatWClosed : {0 res : (0 r : Type) -> Type} ->
                 ((0 r : Type) -> PrimIO (res r)) ->
                 ((0 r : Type) -> Closed r -> res r -> a) -> a
runFlatWClosed build freeze =
  let r = unsafePerformIO (fromPrim (build ()))
  in freeze () MkClosed r

||| Allocate a fresh `Flat r cap a` of `cap` elements initialized to `v`.
export
newFlatW : (cap : Nat) -> a -> PrimIO (Flat r cap a)
newFlatW cap v w0 =
  let MkIORes slots w1 = prim__newArray (cast cap) v w0
  in MkIORes (MkFlat slots) w1

||| Allocate a fresh `Flat r (cast (clampNonNegInt n)) a` using a machine `Int`
||| capacity (clamped to `>= 0`).
export
newFlatWInt : (n : Int) -> a -> PrimIO (Flat r (cast (clampNonNegInt n)) a)
newFlatWInt n v w0 =
  let MkIORes slots w1 = prim__newArray (clampNonNegInt n) v w0
  in MkIORes (MkFlat slots) w1

||| Read element at machine `Int` index `i` from a region-scoped `Flat`.
export
readFlatW : Flat r cap a -> Int -> PrimIO a
readFlatW (MkFlat slots) i w = prim__arrayGet slots i w

||| Write `v` at machine `Int` index `i` in a region-scoped `Flat`.
export
writeFlatW : Flat r cap a -> Int -> a -> PrimIO ()
writeFlatW (MkFlat slots) i v w = prim__arraySet slots i v w

||| Swap elements at machine `Int` indices `i` and `j` in place.
export
swapFlatW : Flat r cap a -> Int -> Int -> PrimIO ()
swapFlatW (MkFlat slots) i j w =
  let MkIORes _ w1 = swapSlots slots i j w
  in MkIORes () w1

||| Atomically swap `v` into index `i`, returning the previous element.
export
exchangeFlatW : Flat r cap a -> Int -> a -> PrimIO a
exchangeFlatW (MkFlat slots) i v w = exchangeRaw slots i v w

fillFlatWPrim : ArrayData a -> Int -> Int -> a -> PrimIO ()
fillFlatWPrim slots i end v w =
  if i >= end then MkIORes () w
  else let MkIORes _ w1 = prim__arraySet slots i v w
       in fillFlatWPrim slots (assert_smaller i (i + 1)) end v w1

copyFlatWPrim : ArrayData a -> Int -> ArrayData a -> Int -> Int -> PrimIO ()
copyFlatWPrim src si dst di left w =
  if left <= 0 then MkIORes () w
  else let MkIORes x w1 = prim__arrayGet src si w
           MkIORes _ w2 = prim__arraySet dst di x w1
       in copyFlatWPrim src (si + 1) dst (di + 1) (assert_smaller left (left - 1)) w2

||| Fill `[start, start + count)` of a `Flat` array with `v` in a tight unboxed
||| `Int` loop.
export
fillFlatWRange : Flat r cap a -> (start, count : Int) -> a -> PrimIO ()
fillFlatWRange (MkFlat slots) start count v w =
  if count <= 0 then MkIORes () w
  else fillFlatWPrim slots start (start + count) v w

||| Copy `count` elements from `src[srcOff..]` into `dst[dstOff..]` in a tight
||| unboxed `Int` loop.
export
copyFlatWRange : Flat r capS a -> (srcOff : Int) -> Flat r capD a -> (dstOff, count : Int) ->
                 PrimIO ()
copyFlatWRange (MkFlat src) srcOff (MkFlat dst) dstOff count w =
  if count <= 0 then MkIORes () w
  else copyFlatWPrim src srcOff dst dstOff count w

||| Copy `count` elements from immutable `ROFlat` `src[srcOff..]` into `dst[dstOff..]`.
export
copyROToFlatW : ROFlat capS a -> (srcOff : Int) -> Flat r capD a -> (dstOff, count : Int) ->
                PrimIO ()
copyROToFlatW (MkROFlat src) srcOff (MkFlat dst) dstOff count w =
  if count <= 0 then MkIORes () w
  else copyFlatWPrim src srcOff dst dstOff count w

tabIntAfter : (Int -> IO a) -> ArrayData a -> Int -> Int -> PrimIO ()
tabIntAfter act slots i end w =
  if i >= end then MkIORes () w
  else let MkIORes v w1 = toPrim (act i) w
           MkIORes _ w2 = prim__arraySet slots i v w1
       in tabIntAfter act slots (assert_smaller i (i + 1)) end w2

tabIntInit : (m : Nat) -> (Int -> IO a) -> PrimIO (Vector (S m) a)
tabIntInit m act w =
  let len : Int = cast (S m)
      MkIORes v0 w1 = toPrim (act 0) w
      MkIORes slots w2 = prim__newArray len v0 w1
      MkIORes _ w3 = tabIntAfter act slots 1 len w2
  in MkIORes (Stored ([<] :< S m) slots) w3

||| Build a 1D `Vector n a` in `IO` using a tight raw-`Int` index loop `[0..n-1]`,
||| with zero `Nat`/`Fin` index allocation and zero secondary copy.
export
tabulateIntIO : (n : Nat) -> (Int -> IO a) -> IO (Vector n a)
tabulateIntIO Z _ = pure (Empty ([<] :< Z) Refl)
tabulateIntIO (S m) act = fromPrim (tabIntInit m act)
