-- expect: elaboration, line 23
-- message: There are 0 uses of linear name tok
module Main

import Prelude

%default total

data Tok : Type where
  MkTok : Nat -> Tok

namespace A
  public export
  wrap : Nat -> Nat
  wrap n = S n

namespace B
  public export
  wrap : String -> String
  wrap s = s

badDrop : Bool -> (1 tok : Tok) -> Nat
badDrop b tok = case id b of
  True => the Nat (wrap 7)
  False => the Nat (wrap 9)

main : IO ()
main = printLn (badDrop True (MkTok 10))
