-- stdin:
-- expect-stdout: 9223372036854775805\n
module Main

-- A walk over at most 2^63 places, as the frontend's own walk is
-- (Frontend.Walk), its size a natural the evaluator holds by its count,
-- and a recursion over it given, erased, the proof that the walk has no
-- more places than it started with, which it passes on to itself, as the
-- frontend's `Growth.Graph.level` does. The first proof is `LTE`'s
-- `reflexive` at the size, as a value a run of 2^63 successors. `LTE`
-- numbers its values by its left index, so a call reads the proof's
-- number off its binder's type, the size, and never makes a successor of
-- the proof; reading it off the proof's value would never end.

import Prelude
import Data.Nat

-- How many places d bits hold, as `Proof.Bits.capacity` counts them.
capacity : Nat -> Nat
capacity Z = 1
capacity (S d) = 2 * capacity d

record Walk where
  constructor MkWalk
  left : Nat

size : Walk -> Nat
size w = w.left

start : Walk
start = MkWalk (capacity 63)

0 NoMore : Walk -> Walk -> Type
NoMore w' w = LTE (size w') (size w)

0 noMore : (w : Walk) -> NoMore w w
noMore w = reflexive

0 fewer : (n : Nat) -> LTE (pred n) n
fewer Z = LTEZero
fewer (S k) = lteSuccRight reflexive

-- The places left after `steps` more, each step one fewer: every other
-- step from the walk it reached, given a fresh proof, the others from the
-- walk it started with, given the proof it was given, carried on.
level : (w0 : Walk) -> (w : Walk) -> (0 _ : NoMore w w0) -> (steps : Nat) -> Nat
level w0 w p Z = size w
level w0 w p (S Z) = level w (MkWalk (pred (size w))) (fewer (size w)) Z
level w0 w p (S (S k)) = level w0 (MkWalk (pred (size w))) (transitive (fewer (size w)) p) (S k)

main : IO ()
main = printLn (level start start (noMore start) 3)
