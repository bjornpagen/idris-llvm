-- stdin: 5\n
-- expect-stdout: 1\n99\n
module Main

-- An array a callee captures in the closure it returns, then updated by
-- the caller: the closure, called after the update, reads the elements the
-- array had when the callee captured it. The caller is not told of the
-- closure's reads by any use of the array of its own, so the update may
-- write in place only where the call keeps nothing of the array; here the
-- callee's closure does. The callee recurses, so it is no inlined body.

import Prelude
import Array

%default total

element : Vector n Int -> Int -> Int
element xs i = case xs !? [<cast i] of
  Just v => v
  Nothing => 0

-- A reader of `xs`, built `k` steps down a recursion: the closure it
-- returns holds the array it was given.
readerOf : Nat -> Vector n Int -> Int -> Int
readerOf Z xs = \i => element xs i
readerOf (S k) xs = readerOf k xs

-- `xs` with its first element `v`, where it has one.
replaceFirst : {n : Nat} -> Vector n Int -> Int -> Vector n Int
replaceFirst xs v = case checkIndex n 0 of
  Just j => accumulate (\_, w => w) xs (fill [<1] [<j]) (fill [<1] v)
  Nothing => xs

main : IO ()
main = do
  input <- getLine
  let k : Int = cast input
      n = cast {to = Nat} k
      xs : Vector n Int = tabulate [<n] (\i => case i of [<j] => cast (finToNat j) + 1)
      c = readerOf n xs
      ys = replaceFirst xs 99
  printLn (c 0)
  printLn (element ys 0)
