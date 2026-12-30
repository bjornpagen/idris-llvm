-- case: no-input		((0, Nothing), (0, Nothing))\n((0, Nothing), ((0, Nothing), (0, Nothing)))\n
-- case: one	x\n	((1, Just 2), (1, Just 3))\n((1, Just 5), ((1, Just 6), (1, Just 5)))\n
module Main

-- A value array whose shape a function of the program computes from a
-- value read at run time: `Wide n` is `copies 250 n`, so the program fixes
-- its rank, 250, and the run each extent, `n`. The array's type keeps the
-- call applied where its extents are cut, and the array compiles at the
-- rank the call gives, each axis dynamic.
-- It is held by an IORef and an array of mutable memory. Memory holds a
-- value array as its buffer, its cell pointer and a word per dynamic
-- extent: an element of some 2 KiB that holds a reference, so each memory
-- cell is an array of objects whose stride its own entry takes.
-- Each memory is written with a fresh array and read back, and the array
-- read is written again with its first element changed, which copies it,
-- since a read borrows the buffer its place holds, then put back and read
-- once more: the array read first keeps its element. The checked runtime
-- every program test runs on ends the run as an internal error at a cell
-- kept at exit or freed twice. Every extent is the length of the line
-- read, so an array holds one element where the line is one character and
-- none where it is empty; no loop runs over the 250 axes, since each
-- array is made and read at one axis, reshaped.

import Prelude
import Array
import Data.Fin
import Data.IORef
import Data.IOArray.Prims
import Data.Nat

-- `k` axes, each of length `n`.
copies : Nat -> Nat -> Shape
copies Z n = [<]
copies (S k) n = copies k n :< n

extentsOf : (k, n : Nat) -> Extents (copies k n)
extentsOf Z n = [<]
extentsOf (S k) n = extentsOf k n :< n

Wide : Nat -> Shape
Wide = copies 250

-- Extents count as many elements at one axis as at their own.
0 atOneAxis : (e : Extents s) -> count [<volume e] = count s
atOneAxis e = trans (multOneLeftNeutral (volume e)) (volumeIsCount e)

-- The array of 250 axes of length `n`, each element `v`, made at one axis.
wide : (n : Nat) -> Int -> Array (Wide n) Int
wide n v = let e = extentsOf 250 n in reshape e @{atOneAxis e} (fill [<volume e] v)

-- How many elements the array holds, and its first, read at one axis.
firstOf : Array s Int -> (Nat, Maybe Int)
firstOf a = let e = shape a in (volume e, reshape [<volume e] @{sym (atOneAxis e)} a !? [<0])

-- The array with its first element `v`, written at one axis.
withFirst : Array s Int -> Int -> Array s Int
withFirst a v =
  let e = shape a
      x = reshape [<volume e] @{sym (atOneAxis e)} a
  in reshape e @{atOneAxis e} (case natToFin 0 (volume e) of
                                 Just i => update x [<i] v
                                 Nothing => x)

main : IO ()
main = do
  line <- getLine
  let n = length line
  ref <- newIORef (wide n 1)
  writeIORef ref (wide n 2)
  a <- readIORef ref
  writeIORef ref (withFirst a 3)
  b <- readIORef ref
  printLn (firstOf a, firstOf b)
  slots <- primIO (prim__newArray 2 (wide n 4))
  primIO (prim__arraySet slots 1 (wide n 5))
  c <- primIO (prim__arrayGet slots 1)
  primIO (prim__arraySet slots 0 (withFirst c 6))
  d <- primIO (prim__arrayGet slots 0)
  e <- primIO (prim__arrayGet slots 1)
  printLn (firstOf c, firstOf d, firstOf e)
