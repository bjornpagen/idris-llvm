-- case: high	7\n	0\n2\n
-- case: low	2\n	1\n1\n
module Main

-- An erased listing passed to a decision whose evidence is erased, as the
-- growth check's `within` decides a link inside the universe: the listing
-- is read by nothing that runs and by no index, so no reader of the call
-- unfolds it. A refutation the decision returns builds its proof through
-- the record's erased projection, which reads the listing at an implicit
-- position its body never reads. Elsewhere a refutation of the same
-- decision type is kept in an erased list a later argument's type counts,
-- so every refutation is a ghost something reads; the listing is still
-- read by nothing.

import Prelude
import Data.So
import Data.Nat
import Data.List.Elem
import Listed

data Decided : Type -> Type where
  Yes : (0 _ : p) -> Decided p
  No : (0 _ : Not p) -> Decided p

record InUniverse (0 l : Listing) (n : Nat) where
  constructor MkIn
  0 short : LTE n 3
  0 member : Elem Tagged l.values

lteSo : {b, a : Nat} -> So (b <= a) -> LTE b a
lteSo {b = Z} _ = LTEZero
lteSo {b = S b} {a = S a} so = LTESucc (lteSo so)
lteSo {b = S _} {a = Z} so = absurd so

notLteSo : {b, a : Nat} -> So (not (b <= a)) -> Not (LTE b a)
notLteSo {b = Z} {a = Z} so _ = absurd so
notLteSo {b = Z} {a = S _} so _ = absurd so
notLteSo {b = S b} {a = S a} so (LTESucc le) = notLteSo so le
notLteSo {b = S _} {a = Z} _ le = absurd le

within : (0 l : Listing) -> (n : Nat) -> Decided (InUniverse l n)
within l n = case choose (n <= 3) of
  Left fits => Yes (MkIn (lteSo fits) (l.complete Tagged))
  Right long => No (\inside => notLteSo long inside.short)

decide : (n : Nat) -> Decided (LTE n 3)
decide n = case choose (n <= 3) of
  Left fits => Yes (lteSo fits)
  Right long => No (notLteSo long)

data Over : List Nat -> Type where
  Nil : Over []
  (::) : Not (LTE n 3) -> Over ns -> Over (n :: ns)

0 count : Over ns -> Nat
count [] = 0
count (_ :: o) = S (count o)

data Counted : Nat -> Type where
  MkCounted : List Nat -> Counted k

overs : (ns : List Nat) -> (0 o : Over ns) -> Counted (count o) -> List Nat -> List Nat
overs ns o c [] = ns
overs ns o c (x :: xs) = case decide x of
  Yes _ => overs ns o c xs
  No out => overs (x :: ns) (out :: o) (MkCounted []) xs

main : IO ()
main = do
  c <- getChar
  let n = cast {to = Nat} (ord c - ord '0')
  printLn (the Nat (case within every n of
                      Yes _ => 1
                      No _ => 0))
  printLn (length (overs [] [] (MkCounted []) [n, 5]))
