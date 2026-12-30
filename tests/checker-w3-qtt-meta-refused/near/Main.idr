-- expect-stdout: 18\n20\n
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

goodUse : Bool -> (1 tok : Tok) -> Nat
goodUse b (MkTok n) = case id b of
  True => the Nat (wrap 7) + n
  False => the Nat (wrap 9) + n

main : IO ()
main = do
  printLn (goodUse True (MkTok 10))
  printLn (goodUse False (MkTok 10))
