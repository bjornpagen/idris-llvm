-- stdin:
-- expect-stdout: 1\n
module Main

-- Rounds that add what a listing holds and the seen list lacks, until one
-- adds nothing (the shape of the frontend's `Growth.Heads.solve`): each
-- round that grows leaves less room in the listing, so the rounds recurse
-- on the room's accessibility, which Idris erases, and a round's result
-- says whether it grew through a field whose family reads the room by
-- nothing. The listing (`Listed`) holds 2^64 cells, given erased with the
-- proof that it lists every tag. The rounds only pass the proof on, the
-- accessibility is matched only to take apart its one constructor, and
-- the result's family reads the listing by nothing, so nothing reads the
-- listing: reading it would write out every cell, and the compile would
-- never end.

import Prelude
import Control.WellFounded
import Data.List.Elem
import Data.Nat
import Listed

-- Whether a round grew: the room left is below the round's start, or is
-- the start.
data Change : (left, start : Nat) -> Type where
  Grew : (0 _ : LT left start) -> Change left start
  Stayed : (0 _ : left = start) -> Change left start

-- The seen list after a round, whether it grew, and the tags it kept.
record Drained (0 u : List Tag) (0 room0 : Nat) where
  constructor MkDrained
  seen : List Tag
  change : Change (minus (length u) (length seen)) room0
  kept : List Tag

-- A listing that holds a tag leaves less room once one is seen.
0 shrinks : Elem x u -> LT (minus (length u) 1) (minus (length u) 0)
shrinks {u = _ :: ys} _ = rewrite minusZeroRight (length ys) in reflexive
shrinks {u = []} Here impossible
shrinks {u = []} (There _) impossible

-- A drain from one more kept tag, whose start has less room, is a drain
-- that grew, and kept it.
grown : Tag -> Drained u r' -> (0 _ : LT r' r) -> Drained u r
grown x (MkDrained seen (Grew below) kept) lt = MkDrained seen (Grew (transitive below (lteSuccLeft lt))) (x :: kept)
grown x (MkDrained seen (Stayed same) kept) lt = MkDrained seen (Grew (rewrite same in lt)) (x :: kept)

-- Keeps each candidate the seen list lacks, with less room for each.
drain : {0 u : List Tag} -> (0 complete : (x : Tag) -> Elem x u) ->
        (seen : List Tag) -> (candidates : List Tag) -> Drained u (minus (length u) (length seen))
drain complete seen [] = MkDrained seen (Stayed Refl) []
drain complete [] (Tagged :: xs) = grown Tagged (drain complete [Tagged] xs) (shrinks (complete Tagged))
drain complete (Tagged :: seen) (Tagged :: xs) = drain complete (Tagged :: seen) xs

-- Rounds until one adds nothing.
round : {0 u : List Tag} -> (0 complete : (x : Tag) -> Elem x u) -> (candidates : List Tag) ->
        (seen : List Tag) -> (0 acc : Accessible LT (minus (length u) (length seen))) -> List Tag
round complete candidates seen (Access rec) =
  case drain complete seen candidates of
    MkDrained seen' (Grew below) _ => round complete candidates seen' (rec _ below)
    MkDrained seen' (Stayed _) _ => seen'

-- The listing is a variable here: written out, the checker would reduce
-- it.
solve : {0 u : List Tag} -> (0 complete : (x : Tag) -> Elem x u) -> List Tag -> List Tag
solve complete candidates = round complete candidates [] (wellFounded _)

main : IO ()
main = printLn (length (solve {u = doubled 64} complete [Tagged, Tagged]))
