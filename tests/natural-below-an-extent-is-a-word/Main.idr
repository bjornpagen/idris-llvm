||| An insertion sort of Ints, in place, over a linear array: each element
||| moved left past every larger one before it. The index it moves at is a
||| natural that sift's premise keeps below the array's extent, and an
||| extent is at most the small top, so that index is a word wherever it
||| comes from: the loop that moves an element holds no natural and no big,
||| though the loop that counts up to it gives it a natural no range bounds.
module Main

import Prelude
import Array
import Control.Relation
import Data.Nat
import Linear.Notation

%default total

-- The low end of the window [lo, lo + gap] is inside an array of n.
0 loFits : (lo, gap : Nat) -> LT (lo + gap) n -> LT lo n
loFits lo gap fits = transitive (LTESucc (lteAddRight lo)) fits

-- Moving the low end up one stays inside.
0 stepLo : (lo, g : Nat) -> LT (lo + S g) n -> LT (S lo + g) n
stepLo lo g fits = rewrite plusSuccRightSucc lo g in fits

Arr : Nat -> Type
Arr n = LArray [<n] Int

at : (i : Nat) -> (0 fits : LT i n) -> Index [<n]
at i fits = [< natToFinLT i {prf = fits}]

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

-- The array sorted, as a list.
sorted : Extents [<n] -> (1 _ : Arr n) -> !* (List Int)
sorted [< S m] arr = let MkBang v = LArray.freeze (sortFrom 0 m reflexive arr) in MkBang (toList v)
sorted [< Z] arr = let MkBang v = LArray.freeze arr in MkBang (toList v)

examples : List (List Int)
examples = [[3, 1, 2], [], [5, -4, 9, 0, 9, -4], [7]]

main : IO ()
main = for_ examples $ \xs => do
  let MkBang ys = LArray.thaw (fromList xs) (\arr => let e # arr = LArray.shape arr in sorted e arr)
  printLn ys
