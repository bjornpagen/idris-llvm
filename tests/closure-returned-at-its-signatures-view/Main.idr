-- case: empty		(0, 1)\n
-- case: three	abc\n	(3, 4)\n
module Main

-- A function that returns a closure, point-free, whose input and result
-- types name the function's erased binders inside a constructor
-- (`tm (m :: xs)`), reached through an interface's method: the closure
-- its body returns, and the one each call gives, are held at the closed
-- view the function's type writes, each such position a slot its run of
-- holes names.

import Prelude

data Along : (xs, ys : List Nat) -> Type where
  Pre : Along xs xs
  Ext : Along xs ys -> Along (n :: xs) (m :: ys)

data T : List Nat -> Type where
  Leaf : Nat -> T vs
  Up : T (n :: vs) -> T vs

interface Scoped (0 tm : List Nat -> Type) where
  alongNs : Along xs ys -> tm xs -> tm ys

alongT : Along xs ys -> T xs -> T ys
alongT prf (Leaf k) = Leaf k
alongT prf (Up {n} t) = Up {n} (alongT (Ext {n} {m = n} prf) t)

Scoped T where
  alongNs = alongT

swapHead : Scoped tm => tm (m :: xs) -> tm (n :: xs)
swapHead = alongNs (Ext Pre)

value : T vs -> Nat
value (Leaf k) = k
value (Up t) = value t

main : IO ()
main = do
  s <- getLine
  let k = length s
  printLn ( value (swapHead {m = 1} {n = 2} {xs = []} (Leaf k))
          , value (swapHead {m = 1} {n = 2} {xs = []} (Up {n = 5} (Leaf (k + 1)))) )
