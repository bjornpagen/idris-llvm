-- expect-stdout: 3\n
module Main

import Prelude
import Data.Nat
import Syntax.PreorderReasoning.Ops

-- Base's Syntax.PreorderReasoning.Generic's recursion, its result's type
-- computed from the derivation's shape, so each instance is keyed by that
-- shape and the derivation is a static argument the growth check
-- measures. In the last clause the point between the two steps is bound
-- once, at the outer step, and the match finds it again at the inner
-- step, three matches deep; the recursion rebuilds the inner derivation
-- around a hole Idris solves to that point, so it passes a part of the
-- derivation it was given, and the program compiles.
data Step : (leq : a -> a -> Type) -> a -> a -> Type where
  (...) : (y : a) -> x `leq` y -> Step leq x y

data Derivation : (leq : a -> a -> Type) -> (x : a) -> (y : a) -> Type where
  (|~) : (x : a) -> Derivation leq x x
  (<~) : {x, y : a} -> Derivation leq x y -> {0 z : a} -> Step leq y z -> Derivation leq x z

0 Steps : Derivation leq x y -> Type
Steps (|~ _) = ()
Steps (_ <~ _) = Nat

lengthOf : (der : Derivation LTE x y) -> Steps der
lengthOf (|~ x) = ()
lengthOf (|~ x <~ y ... step) = 1
lengthOf (der <~ _ ... step1 <~ w ... step2) = S (lengthOf (der <~ _ ... step1))

main : IO ()
main = printLn (lengthOf (|~ 1 <~ 2 ...(LTESucc LTEZero) <~ 3 ...(LTESucc (LTESucc LTEZero)) <~ 4 ...(LTESucc (LTESucc (LTESucc LTEZero)))))
