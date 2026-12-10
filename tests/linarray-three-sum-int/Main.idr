||| 3SUM over a linear array: every distinct triple of the input that sums
||| to zero, by sorting the array in place and then, for each element,
||| walking two pointers towards each other over the rest. O(n²) time and
||| no memory beyond the array, which is sorted and read where it lies.
|||
||| The array is linear (`LArray`, quantity 1): each read gives it back and
||| each write consumes it, so no old version is ever read again and writing
||| in place is what a write means. Every index is a `Fin n`, made from a
||| `Nat` with an erased proof that it is below `n`, so no read checks a
||| bound when the program runs.
|||
||| At `Int` a read copies an element out as a word, so the array it gives
||| back still claims to be the one owner of all it holds; where it is passed
||| on at a weaker claim, the claim is forgotten once on each path taken.
module Main

import Prelude
import Array
import Control.Relation
import Data.Nat
import Linear.Notation

%default total

------------------------------------------------------------------------------
-- The window [lo, lo + gap] inside an array of n elements
------------------------------------------------------------------------------

-- Its low end is inside.
0 loFits : (lo, gap : Nat) -> LT (lo + gap) n -> LT lo n
loFits lo gap fits = transitive (LTESucc (lteAddRight lo)) fits

-- Moving the low end up one, or the high end down one, stays inside.
0 stepLo : (lo, g : Nat) -> LT (lo + S g) n -> LT (S lo + g) n
stepLo lo g fits = rewrite plusSuccRightSucc lo g in fits

0 stepHi : (lo, g : Nat) -> LT (lo + S g) n -> LT (lo + g) n
stepHi lo g fits = lteSuccLeft (stepLo lo g fits)

Arr : Nat -> Type
Arr n = LArray [<n] Int

at : (i : Nat) -> (0 fits : LT i n) -> Index [<n]
at i fits = [< natToFinLT i {prf = fits}]

------------------------------------------------------------------------------
-- Insertion sort, in place
------------------------------------------------------------------------------

-- The value at j, moved left past every larger value before it.
sift : (j : Nat) -> (0 fits : LT j n) -> (1 _ : Arr n) -> Arr n
sift Z fits arr = arr
sift (S j) fits arr =
  let 0 fits' = lteSuccLeft fits
      a # arr = LArray.read arr (at j fits')
      b # arr = LArray.read arr (at (S j) fits)
  in case a <= b of
       True => arr
       False => sift j fits' (LArray.write (LArray.write arr (at j fits') b) (at (S j) fits) a)

-- Sift each of the indices j to j + k, in turn.
sortFrom : (j, k : Nat) -> (0 fits : LT (j + k) n) -> (1 _ : Arr n) -> Arr n
sortFrom j Z fits arr = sift j (loFits j 0 fits) arr
sortFrom j (S k) fits arr = sortFrom (S j) k (stepLo j k fits) (sift j (loFits j (S k) fits) arr)

------------------------------------------------------------------------------
-- The two-pointer scan
------------------------------------------------------------------------------

record Triple where
  constructor MkTriple
  x, y, z : Int

Show Triple where
  show t = "(" ++ show t.x ++ ", " ++ show t.y ++ ", " ++ show t.z ++ ")"

Found : Nat -> Type
Found n = Res (SnocList Triple) (const (Arr n))

-- The pairs of the sorted window [lo, lo + gap] that sum to -x. `last` is
-- the last pair found for this x: the pairs come in order, so a repeat
-- can only follow itself.
pairs : (x : Int) -> (lo, gap : Nat) -> (0 fits : LT (lo + gap) n) ->
        (last : Maybe (Int, Int)) -> (found : SnocList Triple) ->
        (1 _ : Arr n) -> Found n
pairs x lo Z fits last found arr = found # arr
pairs x lo (S g) fits last found arr =
  let a # arr = LArray.read arr (at lo (loFits lo (S g) fits))
      b # arr = LArray.read arr (at (lo + S g) fits)
  in case compare (x + a + b) 0 of
       LT => pairs x (S lo) g (stepLo lo g fits) last found arr
       GT => pairs x lo g (stepHi lo g fits) last found arr
       EQ =>
         let found' = if last == Just (a, b) then found else found :< MkTriple x a b
         in pairs x (S lo) g (stepLo lo g fits) (Just (a, b)) found' arr

-- The triples whose smallest element is x, from the window after it;
-- none new when x repeats the element before it, which found them all.
startingAt : (x : Int) -> (repeats : Bool) -> (lo, gap : Nat) -> (0 fits : LT (lo + gap) n) ->
             (found : SnocList Triple) -> (1 _ : Arr n) -> Found n
startingAt x True lo gap fits found arr = found # arr
startingAt x False lo gap fits found arr = pairs x lo gap fits Nothing found arr

-- For each i whose window [i + 1, i + 1 + k] still holds a pair, the
-- triples starting at the element at i.
triples : (i, k : Nat) -> (0 fits : LT (S i + k) n) -> (prev : Maybe Int) ->
          (found : SnocList Triple) -> (1 _ : Arr n) -> Found n
triples i Z fits prev found arr = found # arr
triples i (S k) fits prev found arr =
  let x # arr = LArray.read arr (at i (lteSuccLeft (loFits (S i) (S k) fits)))
      found # arr = startingAt x (prev == Just x) (S i) (S k) fits found arr
  in triples (S i) k (stepLo (S i) k fits) (Just x) found arr

------------------------------------------------------------------------------
-- 3SUM
------------------------------------------------------------------------------

-- What was found, and the array, which is spent.
finish : List Triple -> (1 _ : Arr n) -> !* (List Triple)
finish ts arr = let MkBang _ = LArray.freeze arr in MkBang ts

-- An array of two elements or more is sorted, then scanned; a shorter one
-- holds no triple.
threeSum : Extents [<n] -> (1 _ : Arr n) -> !* (List Triple)
threeSum [< S (S m)] arr =
  let found # arr = triples 0 m reflexive Nothing [<] (sortFrom 0 (S m) reflexive arr)
  in finish (found <>> []) arr
threeSum [< _] arr = finish [] arr

examples : List (List Int)
examples =
  [ [-1, 0, 1, 2, -1, -4]
  , [0, 0, 0, 0]
  , [1, 2, 3]
  , []
  , [3, -2, 1, 0, -1, 2, -3]
  ]

main : IO ()
main = for_ examples $ \xs => do
  let MkBang ts = LArray.thaw (fromList xs) (\arr => let e # arr = LArray.shape arr in threeSum e arr)
  putStrLn (show xs ++ " -> " ++ show ts)
