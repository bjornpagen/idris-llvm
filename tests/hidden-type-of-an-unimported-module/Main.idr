-- expect-stdout: [3, 3]\n
-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
-- `Three` unfolds to a type whose index an unknown of Hidden solves, and
-- Main does not import Hidden: the unknown is known by its name alone. Its
-- linearity (`linear`) and its type, once a delay is put round a term that
-- binds it (`waits`), are read from its solution.
module Main

import Between
import Indexed

%default total

Late : Bool -> Type
Late True = Lazy Three
Late False = Nat

data Is : Bool -> Type where
  It : (b : Bool) -> Is b

number : Three -> Nat
number (Box w _) = w

linear : (1 box : Three) -> Three
linear box = open' box

use : {b : Bool} -> Late b -> (0 which : Is b) -> Nat
use {b = True} late _ = number late
use {b = False} n _ = n

waits : Three -> Nat
waits x = use (let y = open' x in open' y) (It True)

same : Between.three = Box 3 Refl
same = Refl

main : IO ()
main = printLn [number (linear three), waits three]
