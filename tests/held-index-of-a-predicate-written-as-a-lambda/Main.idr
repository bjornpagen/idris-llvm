-- case: empty		(0, (0, 2))\n
-- case: mixed	abca\n	(4, (2, 2))\n
module Main

-- Constructors applied where their family's key holds an index of a
-- predicate written as a lambda: the inner pair's `\k => Operands 0 k`,
-- and `\x => LTE Z x`. A key reads a predicate up to eta (`Operands 0`,
-- `LTE Z`), and the index it holds is a ghost binder of each constructor,
-- read off the form the key was read off, so each value built at the
-- lambda is a value of the instance.

import Prelude
import Data.List.Quantifiers
import Data.Nat

data Operands : Nat -> Nat -> Type where
  NoParameter : Operands 0 0
  NoOperand : Operands n k -> Operands (S n) k
  Operand : Operands n k -> Operands (S n) (S k)

operandsOf : List Bool -> (n : Nat ** k : Nat ** Operands n k)
operandsOf (True :: xs) = let (n ** k ** ops) = operandsOf xs in (S n ** S k ** Operand ops)
operandsOf (False :: xs) = let (n ** k ** ops) = operandsOf xs in (S n ** k ** NoOperand ops)
operandsOf [] = (0 ** MkDPair {p = \k => Operands 0 k} 0 NoParameter)

atLeastZero : (a, b : Nat) -> All (\x => LTE Z x) [a, b]
atLeastZero a b = [LTEZero, LTEZero]

proofs : All p xs -> Nat
proofs [] = 0
proofs (_ :: ps) = S (proofs ps)

main : IO ()
main = do
  x <- getLine
  let (n ** k ** _) = operandsOf (map (== 'a') (unpack x))
  printLn (n, k, proofs (atLeastZero (length x) n))
