-- SPDX-License-Identifier: 0BSD
module AmbiguousPrivateElim

%default total

public export
data Boxed : Type -> Nat -> Type where
  BNil  : Boxed a Z
  BCons : {0 k : Nat} -> a -> Boxed a k -> Boxed a (S k)

private
elimOne : (0 p : {0 k : Nat} -> Boxed a k -> Type) ->
          p BNil ->
          ({0 k : Nat} -> (x : a) -> (xs : Boxed a k) -> p (BCons x xs)) ->
          (xs : Boxed a n) -> p xs
elimOne _ z _ BNil = z
elimOne _ _ s (BCons x xs) = s x xs

private
elimTwo : (0 p : {0 k : Nat} -> Boxed a k -> Type) ->
          p BNil ->
          ({0 k : Nat} -> (x : a) -> (xs : Boxed a k) -> p (BCons x xs)) ->
          (xs : Boxed a n) -> p xs
elimTwo _ z _ BNil = z
elimTwo _ _ s (BCons x xs) = s x xs

first : Boxed Bool (S n) -> Bool
first (BCons x _) = x

main : IO ()
main = printLn (first (BCons True BNil))
