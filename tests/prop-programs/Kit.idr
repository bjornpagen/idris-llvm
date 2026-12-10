-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| What every program harness/Programs/Whole.idr generates imports: the
||| steps a program's chains are made of, each a function that takes its
||| subject at quantity 1 (or as a plain value), gives it back, perhaps
||| changed in place or changed in type, and says one word of what it saw.
||| A program is a list of chains of these, so it is well typed when each
||| step is, whatever order the generator draws them in.
|||
||| The subjects are the shapes where a value's claim to hold the only
||| reference to its cells meets the parts read out of it:
|||   - a linear array (`LArray`);
|||   - a record that owns one (`Owner`), and a record that owns that
|||     (`Nest`): a part, and a part of a part;
|||   - a growable vector (`Vec`, itself a record that owns a linear array),
|||     and a record that owns one (`VOwner`);
|||   - a plain record holding an immutable array (`Pack`), whose old
|||     versions a chain keeps and reads again;
|||   - a `Vect`, and a search tree of a sum type (`Tree`).
|||
||| A position is a natural that may lie outside its container. What a step
||| does there is the program's choice (`Miss`), never the harness's: it
||| says `none` and leaves the subject as it was, or it crashes, by a
||| clause that is missing. What each step gives, harness/Programs/Model.idr
||| states, and a program's run is held to it.
module Kit

import Prelude
import public Array
import public Data.Vect
import public Linear.Notation
import public Linear.Vec
import Data.Singleton
import Data.String

%default partial

------------------------------------------------------------------------------
-- Elements
------------------------------------------------------------------------------

||| What an element is to a step: made from the program's input and a
||| constant, changed, said, and ordered.
public export
interface Elem e where
  mk : Int -> Int -> e
  bump : e -> e
  say : e -> String
  before : e -> e -> Bool

||| An unboxed element.
export
Elem Int where
  mk k j = k * 10 + j
  bump x = x + 1
  say = show
  before = (<=)

||| An element that is a cell of its own, made at run time from the input.
export
Elem String where
  mk k j = "e" ++ show k ++ "." ++ show j
  bump x = x ++ "'"
  say x = x
  before = (<=)

------------------------------------------------------------------------------
-- Positions
------------------------------------------------------------------------------

||| What a step does at a position outside its container: says `none` and
||| leaves the subject as it was, or crashes.
public export
data Miss = Skip | Crash

||| The value, or a crash: the clause for `Nothing` is missing.
found : Maybe a -> a
found (Just x) = x

||| The position `i` of an axis of `n`, as the step's miss says: none when
||| it is outside and the step skips; a crash when it crashes.
export
locate : Miss -> (n : Nat) -> Nat -> Maybe (Fin n)
locate Skip n i = checkIndex n i
locate Crash n i = Just (found (checkIndex n i))

||| A step: the subject taken and given back, perhaps of another type, and
||| one word of what the step saw.
public export
Change : Type -> Type -> Type
Change s t = (1 _ : s) -> Res String (const t)

||| A step that keeps the subject's type.
public export
Step : Type -> Type
Step s = Change s s

||| Several steps of one subject, in order, their words joined by `;`.
export
steps : List (Step s) -> Step s
steps [] x = "" # x
steps [f] x = f x
steps (f :: fs) x = let r # x = f x
                        rs # x = steps fs x
                    in (r ++ ";" ++ rs) # x

||| A step twice, through a closure: the higher-order call is the test.
export
twice : Step s -> Step s
twice f x = let a # x = f x
                b # x = f x
            in (a ++ "|" ++ b) # x

------------------------------------------------------------------------------
-- Linear arrays
------------------------------------------------------------------------------

public export
Arr : Nat -> Type -> Type
Arr n e = LArray [<n] e

||| Every slot `j` written with `mk k j`, in place, from `j` on.
fillFrom : Elem e => Int -> (len : Nat) -> Nat -> (1 _ : Arr len e) -> Arr len e
fillFrom k len j arr = case checkIndex len j of
  Nothing => arr
  Just p => fillFrom k len (S j) (LArray.write arr [<p] (mk k (cast j)))

||| The array with `mk k j` in each slot `j`, written in place.
export
seeded : Elem e => Int -> (1 _ : Arr n e) -> Arr n e
seeded k arr = let [<len] # arr = LArray.shape arr in fillFrom k len 0 arr

||| The element at `i`.
export
rd : Elem e => Miss -> Nat -> Step (Arr n e)
rd m i arr = let [<len] # arr = LArray.shape arr in
  case locate m len i of
    Nothing => "none" # arr
    Just p => let x # arr = LArray.read arr [<p] in say x # arr

||| `v` written at `i`, in place.
export
wr : Elem e => Miss -> Nat -> e -> Step (Arr n e)
wr m i v arr = let [<len] # arr = LArray.shape arr in
  case locate m len i of
    Nothing => "none" # arr
    Just p => "w" # LArray.write arr [<p] v

||| The elements at `i` and `j` exchanged, in place: two reads, two writes.
export
swapAt : Elem e => Miss -> Nat -> Nat -> Step (Arr n e)
swapAt m i j arr = let [<len] # arr = LArray.shape arr in
  case (locate m len i, locate m len j) of
    (Just p, Just q) =>
      let a # arr = LArray.read arr [<p]
          b # arr = LArray.read arr [<q]
      in (say a ++ "<>" ++ say b) # LArray.write (LArray.write arr [<p] b) [<q] a
    _ => "none" # arr

||| Every element bumped, in place.
export
bumpAll : Elem e => Step (Arr n e)
bumpAll arr = "b" # LArray.map bump arr

||| The elements said, in order, by a fold that gives the array back.
export
sayAll : Elem e => Step (Arr n e)
sayAll arr = LArray.foldl (\acc, x => acc ++ say x ++ ",") "" arr

||| The element at `i` read `c` times, in a loop.
readTimes : Elem e => (len : Nat) -> Fin len -> Nat -> String -> Step (Arr len e)
readTimes len p Z acc arr = acc # arr
readTimes len p (S c) acc arr = let x # arr = LArray.read arr [<p] in readTimes len p c (acc ++ say x) arr

export
readMany : Elem e => Miss -> Nat -> Nat -> Step (Arr n e)
readMany m i c arr = let [<len] # arr = LArray.shape arr in
  case locate m len i of
    Nothing => "none" # arr
    Just p => readTimes len p c "" arr

||| The positions read through a frozen handle of a region; the array back,
||| thawed in place.
regionReads : Elem e => {0 r : Type} -> (len : Nat) -> List (Fin len) -> (1 _ : Frozen r [<len] e) ->
              Res String (const (Frozen r [<len] e))
regionReads len [] h = "" # h
regionReads len (p :: ps) h = let x # h = Frozen.read h [<p]
                                  rest # h = regionReads len ps h
                              in (say x ++ "." ++ rest) # h

export
region : Elem e => Miss -> List Nat -> Step (Arr n e)
region m is arr = let [<len] # arr = LArray.shape arr in
  case traverse (locate m len) is of
    Nothing => "none" # arr
    Just ps => LArray.withFrozen arr (regionReads len ps)

||| The element at `S j` moved left past every larger one before it, as
||| 3SUM's sift does: two reads, a comparison, two writes, and the loop.
sift : Elem e => (len : Nat) -> Nat -> (1 _ : Arr len e) -> Arr len e
sift len Z arr = arr
sift len (S j) arr = case (checkIndex len j, checkIndex len (S j)) of
  (Just p, Just q) =>
    let a # arr = LArray.read arr [<p]
        b # arr = LArray.read arr [<q]
    in if before a b then arr
       else sift len j (LArray.write (LArray.write arr [<p] b) [<q] a)
  _ => arr

sortFrom : Elem e => (len : Nat) -> Nat -> (left : Nat) -> (1 _ : Arr len e) -> Arr len e
sortFrom len j Z arr = arr
sortFrom len j (S left) arr = sortFrom len (S j) left (sift len j arr)

||| The elements sorted in place, by insertion.
export
sortAll : Elem e => Step (Arr n e)
sortAll arr = let [<len] # arr = LArray.shape arr in "s" # sortFrom len 1 len arr

||| `c` more slots on the end, each `v`: a fresh array, the old consumed.
export
grown : (c : Nat) -> e -> Change (Arr n e) (Arr (n + c) e)
grown c v arr = "g" # LArray.grow c v arr

||| The elements said, and the array spent.
export
finishArr : Elem e => List String -> (1 _ : Arr n e) -> !* (List String)
finishArr out arr = let MkBang x = LArray.freeze arr in MkBang (out ++ [joinBy "," (map say (toList x))])

------------------------------------------------------------------------------
-- A record that owns an array, and one that owns that
------------------------------------------------------------------------------

||| A tag, a plain field, beside an array the record owns.
public export
data Owner : Nat -> Type -> Type where
  MkOwner : String -> (1 _ : Arr n e) -> Owner n e

||| A step of the owned array, taken through its owner: the owner taken
||| apart and built again around the field.
export
inOwner : Change (Arr n e) (Arr m e) -> Change (Owner n e) (Owner m e)
inOwner f (MkOwner t cells) = let r # cells = f cells in r # MkOwner t cells

||| The tag read `c` times while the owner lives.
export
tagMany : Nat -> Step (Owner n e)
tagMany c (MkOwner t cells) = concat (List.replicate c t) # MkOwner t cells

||| A new tag beside the same array.
export
retag : String -> Step (Owner n e)
retag t' (MkOwner t cells) = t # MkOwner t' cells

||| The field read in a region, then written while its owner lives: the
||| element at `i` through a frozen handle, then `v` at `j`, in place.
export
regionThenWrite : Elem e => Miss -> Nat -> Nat -> e -> Step (Owner n e)
regionThenWrite m i j v (MkOwner t cells) =
  let r # cells = region m [i] cells
      w # cells = wr m j v cells
  in (r ++ "/" ++ w) # MkOwner t cells

export
finishOwner : Elem e => List String -> (1 _ : Owner n e) -> !* (List String)
finishOwner out (MkOwner t cells) = finishArr (out ++ [t]) cells

||| A label beside an owner it owns: the array is a part of a part.
public export
data Nest : Nat -> Type -> Type where
  MkNest : String -> (1 _ : Owner n e) -> Nest n e

export
inNest : Change (Owner n e) (Owner m e) -> Change (Nest n e) (Nest m e)
inNest f (MkNest l o) = let r # o = f o in r # MkNest l o

||| The label and the inner tag read `c` times each.
export
labelMany : Nat -> Step (Nest n e)
labelMany c (MkNest l (MkOwner t cells)) = concat (List.replicate c (l ++ t)) # MkNest l (MkOwner t cells)

export
finishNest : Elem e => List String -> (1 _ : Nest n e) -> !* (List String)
finishNest out (MkNest l o) = finishOwner (out ++ [l]) o

------------------------------------------------------------------------------
-- Growable vectors, and a record that owns one
------------------------------------------------------------------------------

export
pushV : e -> Change (Vec n e) (Vec (S n) e)
pushV x v = "p" # push v x

export
popV : Elem e => Change (Vec (S n) e) (Vec n e)
popV v = let x # v = pop v in say x # v

export
sizeV : Step (Vec n e)
sizeV v = let Val s # v = size v in show s # v

export
capacityV : Step (Vec n e)
capacityV v = let c # v = capacity v in show c # v

||| The vector's size is its index, which a position below it is a `Fin`
||| of, so the steps that take a position hold the index at run time.
export
readV : Elem e => {n : Nat} -> Miss -> Nat -> Step (Vec n e)
readV m i v = case locate m n i of
  Nothing => "none" # v
  Just p => let x # v = Vec.read v p in say x # v

export
writeV : Elem e => {n : Nat} -> Miss -> Nat -> e -> Step (Vec n e)
writeV m i x v = case locate m n i of
  Nothing => "none" # v
  Just p => "w" # Vec.write v p x

export
reserveV : Nat -> Step (Vec n e)
reserveV c v = "r" # reserve v c

export
finishVec : Elem e => List String -> (1 _ : Vec n e) -> !* (List String)
finishVec out v = let MkBang x = Vec.freeze v in MkBang (out ++ [joinBy "," (map say (toList x))])

public export
data VOwner : Nat -> Type -> Type where
  MkVOwner : String -> (1 _ : Vec n e) -> VOwner n e

export
inVOwner : Change (Vec n e) (Vec m e) -> Change (VOwner n e) (VOwner m e)
inVOwner f (MkVOwner t v) = let r # v = f v in r # MkVOwner t v

export
vtagMany : Nat -> Step (VOwner n e)
vtagMany c (MkVOwner t v) = concat (List.replicate c t) # MkVOwner t v

export
finishVOwner : Elem e => List String -> (1 _ : VOwner n e) -> !* (List String)
finishVOwner out (MkVOwner t v) = finishVec (out ++ [t]) v

------------------------------------------------------------------------------
-- A plain record holding an immutable array
------------------------------------------------------------------------------

public export
data Pack : Nat -> Type -> Type where
  MkPack : String -> Array [<n] e -> Pack n e

||| A step of a plain value: the value given back, perhaps a new version,
||| and one word.
public export
PStep : Type -> Type
PStep s = s -> (String, s)

export
seededPack : Elem e => Int -> (n : Nat) -> String -> Pack n e
seededPack k n name = MkPack name (tabulate [<n] (\i => case i of [<j] => mk k (cast (finToNat j))))

export
psay : Elem e => Pack n e -> String
psay (MkPack name x) = name ++ ":" ++ joinBy "," (map say (toList x))

export
pread : Elem e => Miss -> Nat -> PStep (Pack n e)
pread m i p@(MkPack _ x) = case shape x of
  [<len] => case locate m len i of
    Nothing => ("none", p)
    Just j => (say (x !! [<j]), p)

||| The element at `i` read `c` times from the record's field.
export
preadMany : Elem e => Miss -> Nat -> Nat -> PStep (Pack n e)
preadMany m i c p = (concat (map (\_ => fst (pread m i p)) (List.replicate c ())), p)

||| A new version with `v` at `i`; the old one is the caller's still.
export
pupdate : Elem e => Miss -> Nat -> e -> PStep (Pack n e)
pupdate m i v p@(MkPack name x) = case shape x of
  [<len] => case locate m len i of
    Nothing => ("none", p)
    Just j => ("u", MkPack name (update x [<j] v))

export
pmap : Elem e => PStep (Pack n e)
pmap (MkPack name x) = ("m", MkPack name (map bump x))

export
pfold : Elem e => PStep (Pack n e)
pfold p@(MkPack _ x) = (foldl (\acc, y => acc ++ say y) "" x, p)

||| `c` closures, each reading its own position of the record, applied.
export
pclosures : Elem e => Nat -> PStep (Pack n e)
pclosures c p =
  let readers = map (\j => \q => fst (pread Skip j q)) (take c [0 .. 7]) in
  (concat (map (\f => f p) readers), p)

||| A summary of the record, delayed and forced twice.
export
plazy : Elem e => PStep (Pack n e)
plazy p = let s : Lazy String = delay (psay p) in (force s ++ "=" ++ force s, p)

||| Of two sums, the one the input's parity picks: the record itself, or a
||| new version, each matched.
export
pchoose : Elem e => Int -> PStep (Pack n e)
pchoose k p =
  let h : Either (Pack n e) (Pack n e) = if mod k 2 == 0 then Left p else Right (snd (pmap p)) in
  case h of
    Left q => ("l", q)
    Right q => ("r", q)

||| The elements thawed into a fresh linear array, the steps run on it in
||| place, and frozen into a new version.
export
pthaw : Elem e => Step (Arr n e) -> PStep (Pack n e)
pthaw f (MkPack name x) =
  let MkBang (r, y) = LArray.thaw x (\arr => finished (f arr)) in (r, MkPack name y)
  where
    finished : (1 _ : Res String (const (Arr n e))) -> !* (String, Array [<n] e)
    finished (r # arr) = let MkBang y = LArray.freeze arr in MkBang (r, y)

------------------------------------------------------------------------------
-- Vect
------------------------------------------------------------------------------

export
seededVect : Elem e => Int -> (n : Nat) -> Vect n e
seededVect k n = map (\j => mk k (cast (finToNat j))) (range {len = n})

export
vsay : Elem e => Vect n e -> String
vsay xs = joinBy "," (toList (map say xs))

export
vread : Elem e => {n : Nat} -> Miss -> Nat -> PStep (Vect n e)
vread m i xs = case locate m n i of
  Nothing => ("none", xs)
  Just j => (say (index j xs), xs)

export
vupdate : Elem e => {n : Nat} -> Miss -> Nat -> e -> PStep (Vect n e)
vupdate m i v xs = case locate m n i of
  Nothing => ("none", xs)
  Just j => ("u", replaceAt j v xs)

export
vmap : Elem e => PStep (Vect n e)
vmap xs = ("m", map bump xs)

export
vzip : Elem e => PStep (Vect n e)
vzip xs = ("z", zipWith (\a, b => if before a b then a else b) xs (reverse xs))

------------------------------------------------------------------------------
-- A search tree, a sum type
------------------------------------------------------------------------------

public export
data Tree e = Leaf | Node (Tree e) e (Tree e)

export
insert : Elem e => e -> Tree e -> Tree e
insert x Leaf = Node Leaf x Leaf
insert x t@(Node l y r) =
  if before x y then (if before y x then t else Node (insert x l) y r) else Node l y (insert x r)

export
inorder : Elem e => Tree e -> List String
inorder Leaf = []
inorder (Node l x r) = inorder l ++ [say x] ++ inorder r

export
tinsert : Elem e => e -> PStep (Tree e)
tinsert x t = ("i", insert x t)

export
tmap : Elem e => PStep (Tree e)
tmap t = ("m", go t)
  where
    go : Tree e -> Tree e
    go Leaf = Leaf
    go (Node l x r) = Node (go l) (bump x) (go r)

export
tdepth : PStep (Tree e)
tdepth t = (show (depth t), t)
  where
    depth : Tree e -> Nat
    depth Leaf = 0
    depth (Node l _ r) = S (max (depth l) (depth r))

export
tsay : Elem e => Tree e -> String
tsay t = joinBy "," (inorder t)

||| The tree of `mk k j` for each `j` below `n`, inserted from the last.
export
seededTree : Elem e => Int -> Nat -> Tree e
seededTree k Z = Leaf
seededTree k (S j) = insert (mk k (cast j)) (seededTree k j)
