-- expect-stdout: 2\n
module Main

-- A case block whose scope holds a chain of run-time local definitions,
-- each `twice` the last, which Idris lifts to definitions applied to the
-- scope, and a value whose type names the last of them
-- (`Drawn (length s16)`). The normal form of that type unfolds the chain
-- into 2^16 appends of `xs` over 16 distinct applications, each named
-- twice by the one above it. Each stuck application in it is one stuck
-- symbol wherever it stands, and an argument its scope names twice is
-- read once; the program prints 2: the length of `arcs`, one, plus one.

import Prelude

data Drawn : Nat -> Type where
  MkDrawn : (n : Nat) -> Drawn n

twice : List Nat -> List Nat
twice ys = ys ++ ys

walk : List Nat -> Nat
walk xs =
  let s1 : List Nat
      s1 = twice xs
      s2 : List Nat
      s2 = twice s1
      s3 : List Nat
      s3 = twice s2
      s4 : List Nat
      s4 = twice s3
      s5 : List Nat
      s5 = twice s4
      s6 : List Nat
      s6 = twice s5
      s7 : List Nat
      s7 = twice s6
      s8 : List Nat
      s8 = twice s7
      s9 : List Nat
      s9 = twice s8
      s10 : List Nat
      s10 = twice s9
      s11 : List Nat
      s11 = twice s10
      s12 : List Nat
      s12 = twice s11
      s13 : List Nat
      s13 = twice s12
      s14 : List Nat
      s14 = twice s13
      s15 : List Nat
      s15 = twice s14
      s16 : List Nat
      s16 = twice s15
      k : Nat
      k = length xs
      arcs : List (Drawn (length s16))
      arcs = [MkDrawn (length s16)]
      vk : Drawn k
      vk = MkDrawn k
  in case xs of
       [] => length arcs
       (_ :: _) => length arcs + 1

main : IO ()
main = printLn (walk [1, 2])
