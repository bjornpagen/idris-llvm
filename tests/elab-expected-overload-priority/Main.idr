-- expect-stdout: [Just 1, Just 2]\n
module Main

%default total

via : Applicative f => (Nat -> f Nat) -> f Nat
via k = k Z

namespace Rigid
  public export
  gatherN : Bool -> Maybe Nat
  gatherN _ = Just Z

  public export
  next : (Nat -> List Nat) -> List Nat
  next k = k Z

  public export
  both : Nat -> Maybe Nat
  both = Just

namespace General
  public export
  gatherN : Applicative f => Nat -> f Nat
  gatherN n = pure (S n)

  public export
  next : Applicative f => (Nat -> f Nat) -> f Nat
  next k = k (S Z)

  public export
  both : Nat -> Maybe Nat
  both n = Just (S n)

-- The result rules out List. It cannot choose the Bool domain or break
-- the tie between two equally viable readings in a nested lambda.
chosen : Maybe Nat
chosen = via (\n => gatherN n)

nested : Maybe Nat
nested = via (\n => next (\m => gatherN m))

failing "Ambiguous elaboration"
  bad : Maybe Nat
  bad = via (\n => next (\m => both m))

main : IO ()
main = printLn [chosen, nested]
