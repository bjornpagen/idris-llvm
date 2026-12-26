module Main

-- A vector forged one longer than it is by an unproved equation of
-- lengths, stored in a list and read back: the vector read out of the
-- list's cell is derived from the presumption, at a type whose length is a
-- successor, which leaves one constructor while a vector of that type is
-- laid out as one of any length is. The match that takes its head relies
-- on that one constructor, so where the vector read back is empty the run
-- ends with the premise's crash where the match meets it, never reading a
-- head that is not there.

import Prelude

data V : Nat -> Type where
  VNil : V 0
  VCons : Int -> V n -> V (S n)

claim : (n, m : Nat) -> n = m
claim n m = claim n m

forged : {n : Nat} -> V n -> V (S n)
forged v = rewrite claim (S n) n in v

stored : {n : Nat} -> V n -> List (V (S n))
stored v = [forged v]

headOf : V (S k) -> Int
headOf (VCons x _) = x

twoLonger : {n : Nat} -> V n -> V (S (S n))
twoLonger v = rewrite claim (S (S n)) n in v

-- Only the match on the first cell gives the type of the second.
firstTwo : V (S (S k)) -> Int
firstTwo (VCons x (VCons y _)) = x + y

fromChars : (cs : List Char) -> V (length cs)
fromChars [] = VNil
fromChars (c :: cs) = VCons (cast (ord c)) (fromChars cs)

main : IO ()
main = do
  line <- getLine
  if length line > 1 then printLn (firstTwo (twoLonger (fromChars (unpack (substr 2 9 line))))) else
    case stored (fromChars (unpack line)) of
      [w] => printLn (headOf w)
      _ => putStrLn "none"
