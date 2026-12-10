-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The growth check's placing of a component's edges, at m, 2m and 4m
||| positions: a ring whose arcs weigh nothing but one that loses, so the
||| check settles its one component by heaviest walks over a graph of its
||| own, whose ends it places. The reads and writes of tables that placing
||| makes (`SettleWork.placings`) are linear in the ring: at twice the
||| positions within 2.2 times, where placing each end by comparing it
||| with the ends met before made four times as many.
module Main

import IdrisMLIR.Proof.Growth
import IdrisMLIR.Frontend.Growth.Check

import Data.Fin
import Data.Vect

%default total

||| The ring's arcs: each position to the next at no weight, the last back
||| to the first losing one.
ringArcs : (n : Nat) -> List (Arc n)
ringArcs n = mapMaybe arcAt [0 .. minus n 1]
  where
    arcAt : Nat -> Maybe (Arc n)
    arcAt j = case (natToFin j n, natToFin (S j) n) of
      (Just p, Just q) => Just (MkArc p q (Measured 0 0))
      (Just p, Nothing) => (\q => MkArc p q (Measured 0 1)) <$> natToFin 0 n
      _ => Nothing

||| The placing's reads and writes on a ring of n positions.
placingsAt : Nat -> Nat
placingsAt n = (checkSettled (MkGraph n (ringArcs n) 0 (replicate n Nothing))).work.placings

||| A count at twice the size against the count at the size: within 2.2
||| times, of a placing that read or wrote at all.
scaled : (atSize, atTwice : Nat) -> String
scaled Z _ = "no placing"
scaled a b = if b * 10 <= a * 22 then "within 2.2 times" else "more than 2.2 times"

main : IO ()
main = do
  let m = 64
      a = placingsAt m
      b = placingsAt (2 * m)
      c = placingsAt (4 * m)
  putStrLn ("a ring of m positions to 2m: " ++ scaled a b)
  putStrLn ("a ring of 2m positions to 4m: " ++ scaled b c)
