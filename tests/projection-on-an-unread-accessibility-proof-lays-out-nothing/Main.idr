-- stdin: abc\n
-- expect-stdout: 3\n
module Main

-- An erased accessibility proof over generations of chains, as the
-- frontend's own worklist takes its rounds (`Finite.worklist`): matched
-- as `Access more` and passed on, read by nothing at run time. The match
-- is a projection on a value read by nothing, so no ghost of the proof is
-- made and no family of its type laid out: neither `Accessible` nor the
-- relation its constructor's field names, which the growth check never
-- bounds, since no value of them exists.

import Prelude
import Control.Relation
import Control.WellFounded
import Data.List
import Data.List.Elem
import Data.List.Quantifiers

-- The generation `new` follows `old`, as `Proof.Generations.Follows`.
data Follows : Rel a -> List a -> List a -> Type where
  MkFollows : Follows lt new old

-- A chain extended by one key new to it, within a universe, as
-- `Finite.Extends`.
data Extends : (u : List k) -> (keyOf : a -> k) -> (longer, path : List a) -> Type where
  Extend : {0 u : List k} -> {0 keyOf : a -> k} -> {0 x : a} -> {0 path : List a} ->
           (0 _ : Not (Elem (keyOf x) (map keyOf path))) -> (0 _ : Elem (keyOf x) u) ->
           Extends u keyOf (x :: path) path

-- The universe of keys under a bound the program reads at run time.
bounded : Nat -> List Nat
bounded b = [0 .. b]

0 Fresh : Nat -> (longer, path : List Nat) -> Type
Fresh b = Extends (bounded b) id

-- Rounds of items, as `Finite.worklist`: the accessibility proof of the
-- generation erased, matched and passed on.
covering
rounds : (b : Nat) -> (0 gen : List (List Nat)) -> (0 acc : Accessible (Follows (Fresh b)) gen) ->
         (todo : List Nat) -> (next : List Nat) -> Nat
rounds b gen acc@(Access _) (x :: todo) next = x + rounds b gen acc todo next
rounds b gen (Access more) [] [] = b
rounds b gen (Access more) [] (n :: ns) =
  rounds b [n :: ns] (more [n :: ns] MkFollows) [] []

-- Every generation is accessible, which no run reads.
covering
0 anyAcc : (b : Nat) -> (g : List (List Nat)) -> Accessible (Follows (Fresh b)) g
anyAcc b g = Access (\y, _ => anyAcc b y)

main : IO ()
main = do
  line <- getLine
  printLn (rounds (length line) [] (anyAcc (length line) []) [] [1, 2])
