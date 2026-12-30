-- expect-stdout: [0, 0, 2]\n
module Main

-- `mk` is met at `List ?a`, where two meanings match and rule out the third,
-- and tried again once `?a` is known. It is narrowed from all three again:
-- where neither of the two matches any more, it is the third. (Upstream's
-- type match never takes two function types to match, so `functions` too is
-- the third.)

import Prelude

%default total

data IsList : Type -> Type where
  AList : IsList (List a)

namespace OfFunctions
  public export
  mk : Nat -> List (Nat -> Nat)
  mk n = [S]
namespace OfBools
  public export
  mk : Nat -> List Bool
  mk n = [True, False]
namespace OfAny
  public export
  mk : {auto p : IsList r} -> Nat -> r
  mk {p = AList} n = []

upTo : List a -> a -> List a
upTo xs _ = xs

functions : List (Nat -> Nat)
functions = let r : List _ = mk Z in upTo r S

chars : List Char
chars = let r : List _ = mk Z in upTo r 'c'

bools : List Bool
bools = let r : List _ = mk Z in upTo r True

failing "Ambiguous elaboration"
  unknown : Nat
  unknown = let r : List _ = mk Z in length r

main : IO ()
main = printLn [length functions, length chars, length bools]
