-- SPDX-License-Identifier: 0BSD
module WrongTarget

%default total

public export
data BadTag : Type -> Nat -> Type where
  BCons : {0 k : Nat} -> a -> BadTag a k -> BadTag a (S k)
  BNil  : BadTag a Z

public export
elimBad : (0 p : {0 k : Nat} -> BadTag a k -> Type) ->
          p BNil ->
          ({0 k : Nat} -> (x : a) -> (xs : BadTag a k) -> p (BCons x xs)) ->
          (xs : BadTag a n) -> p xs
elimBad _ z _ BNil = z
elimBad _ _ s (BCons x xs) = s x xs

first : BadTag Bool (S n) -> Bool
first (BCons x _) = x

main : IO ()
main = printLn (first (BCons True BNil))
