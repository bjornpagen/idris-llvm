-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
-- A place that knows less of an index than the place its value comes from has
-- another layout for the one type. A type function's Fin is its number whichever
-- Fin the other cases are and however it was made, and so are the arguments of a
-- function whose bound is open. Where only a false equation makes two types one,
-- a number past the bound it is read at ends the run.
module Main

import Data.Fin
import Data.String
import Data.Vect

data Kind = Small | Byte | Wide | Text

-- Three bounded layouts, one of them a machine integer's, and no number.
T : Kind -> Type
T Small = Fin 3
T Byte = Fin 256
T Wide = Fin 300
T Text = String

made : (k : Kind) -> Nat -> T k
made Small n = fromMaybe 0 (natToFin n 3)
made Byte n = fromMaybe 0 (natToFin n 256)
made Wide n = fromMaybe 0 (natToFin n 300)
made Text n = replicate n 'x'

number : (k : Kind) -> T k -> Nat
number Small x = finToNat x
number Byte x = finToNat x
number Wide x = finToNat x
number Text s = length s

kept : (k : Kind) -> (top : Nat) -> Bool
kept k top = all (\n => number k (made k n) == n) [0 .. top]

-- A bounded layout beside one past a word, which literals are made in.
U : Bool -> Type
U True = Fin 3
U False = Fin 100000000000000000000

computed, literal : (b : Bool) -> Fin 3 -> U b
computed True x = x
computed False _ = 299
literal True _ = 2
literal False _ = 299

third : Fin 3 -> Nat
third x = finToNat x

open', known : (b : Bool) -> U b -> Nat
open' True x = finToNat x
open' False x = finToNat x
known True x = third x
known False x = finToNat x

report : Fin 3 -> (b : Bool) -> IO ()
report x b = printLn (the (List Nat)
  [open' b (computed b x), open' b (literal b x), known b (computed b x), known b (literal b x)])

claim : (n, m : Nat) -> n = m
claim n m = claim n m

retyped : (0 _ : n = m) -> (Nat -> Fin n) -> (Nat -> Fin m)
retyped Refl f = f

covering
main : IO ()
main = do
  l <- getLine
  let b = l == ""
  let x = made Small (if b then 2 else 1)
  printLn (the (List Bool) [kept Small 2, kept Byte 255, kept Wide 299, kept Text 5])
  report x True
  report x False
  printLn (Data.Vect.Fin.tabulate {len = 4} finToNat)
  printLn (third (retyped (claim 300 3) (made Wide) (if b then 2 else 299)))
