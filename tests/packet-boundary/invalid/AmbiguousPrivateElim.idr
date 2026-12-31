-- SPDX-License-Identifier: 0BSD
module AmbiguousPrivateElim

%default total

public export
data Boxed : Type -> Nat -> Type where
  BNil  : Boxed a Z
  BCons : {0 k : Nat} -> a -> Boxed a k -> Boxed a (S k)

toBoxedList : Boxed a n -> List a
toBoxedList BNil = []
toBoxedList (BCons x xs) = x :: toBoxedList xs

fromBoxedList : (xs : List a) -> Boxed a (length xs)
fromBoxedList [] = BNil
fromBoxedList (x :: xs) = BCons x (fromBoxedList xs)

0 boxedLen : (xs : Boxed a n) -> length (toBoxedList xs) = n
boxedLen BNil = Refl
boxedLen (BCons _ xs) = cong S (boxedLen xs)

0 boxedRT : (ys : List a) -> (0 len : length ys = n) ->
            toBoxedList (replace {p = Boxed a} len (fromBoxedList ys)) = ys
boxedRT [] Refl = Refl
boxedRT (x :: xs) Refl = cong (x ::) (boxedRT xs Refl)

record BoxedRep (a : Type) (n : Nat) where
  constructor MkBoxedRep
  toRep    : Boxed a n -> List a
  fromRep  : (xs : List a) -> Boxed a (length xs)
  0 fromTo : (xs : Boxed a n) -> length (toRep xs) = n
  0 toFrom : (ys : List a) -> (0 len : length ys = n) ->
             toRep (replace {p = Boxed a} len (fromRep ys)) = ys

private
repOne : (0 a : Type) -> (0 n : Nat) -> BoxedRep a n
repOne _ _ = MkBoxedRep toBoxedList fromBoxedList boxedLen boxedRT

private
repTwo : (0 a : Type) -> (0 n : Nat) -> BoxedRep a n
repTwo _ _ = MkBoxedRep toBoxedList fromBoxedList boxedLen boxedRT

first : Boxed Bool (S n) -> Bool
first (BCons x _) = x

main : IO ()
main = printLn (first (BCons True BNil))
