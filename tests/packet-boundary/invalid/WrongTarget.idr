-- SPDX-License-Identifier: 0BSD
module WrongTarget

%default total

public export
data BadTag : Type -> Nat -> Type where
  BCons : {0 k : Nat} -> a -> BadTag a k -> BadTag a (S k)
  BNil  : BadTag a Z

toBadList : BadTag a n -> List a
toBadList BNil = []
toBadList (BCons x xs) = x :: toBadList xs

fromBadList : (xs : List a) -> BadTag a (length xs)
fromBadList [] = BNil
fromBadList (x :: xs) = BCons x (fromBadList xs)

0 badLen : (xs : BadTag a n) -> length (toBadList xs) = n
badLen BNil = Refl
badLen (BCons _ xs) = cong S (badLen xs)

0 badRT : (ys : List a) -> (0 len : length ys = n) ->
          toBadList (replace {p = BadTag a} len (fromBadList ys)) = ys
badRT [] Refl = Refl
badRT (x :: xs) Refl = cong (x ::) (badRT xs Refl)

record BadTagRep (a : Type) (n : Nat) where
  constructor MkBadTagRep
  toRep    : BadTag a n -> List a
  fromRep  : (xs : List a) -> BadTag a (length xs)
  0 fromTo : (xs : BadTag a n) -> length (toRep xs) = n
  0 toFrom : (ys : List a) -> (0 len : length ys = n) ->
             toRep (replace {p = BadTag a} len (fromRep ys)) = ys

public export
badRep : (0 a : Type) -> (0 n : Nat) -> BadTagRep a n
badRep _ _ = MkBadTagRep toBadList fromBadList badLen badRT

first : BadTag Bool (S n) -> Bool
first (BCons x _) = x

main : IO ()
main = printLn (first (BCons True BNil))
