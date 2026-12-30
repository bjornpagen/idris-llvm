-- stdin: 5\n
-- expect-stdout: 1\n99\n
module Main

-- An array captured by a closure and then updated: the closure, called
-- after the update, reads the elements the array had when it was
-- captured. The closure keeps the array's storage and reads it after the
-- update, where nothing the update is told of reads it, so the update may
-- write in place only where nothing else holds that storage; here the
-- closure does. The closure reaches its call through a recursion, so no
-- pass inlines the call into the code after the update.

import Prelude
import Array

%default total

element : Vector n Int -> Int -> Int
element xs i = case xs !? [<cast i] of
  Just v => v
  Nothing => 0

-- `f` applied to `x` after `k` steps of a recursion that keeps it.
applyAfter : Nat -> (Int -> Int) -> Int -> Int
applyAfter Z f x = f x
applyAfter (S k) f x = applyAfter k f x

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
      c = \i => element xs i
      ys = replaceFirst xs 99
  printLn (applyAfter n c 0)
  printLn (element ys 0)
