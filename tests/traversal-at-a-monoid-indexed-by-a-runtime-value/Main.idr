-- case: empty		[]\n
-- case: three	abc\n	[97, 98, 99]\n
module Main

-- A traversal whose applicative is `Const` at a monoid whose type is
-- indexed by a runtime value (`Fin (S n)`, `n` the input's length): the
-- implementation is fixed, its monoid's index the same index as the
-- traversal's applicative's, one ghost of the instance, so its `pure`, a
-- polymorphic function it holds, is a member keyed over that ghost.

import Prelude
import Control.Applicative.Const
import Data.Fin
import Data.SnocList

collect : (n : Nat) -> List Nat -> SnocList (Fin (S n), Nat)
collect n xs = runConst (traverse (\x => MkConst {b = Nat} [< (FZ, x)]) xs)

main : IO ()
main = do
  x <- getLine
  printLn (map snd (collect (length x) (map (cast . ord) (unpack x))) <>> [])
