-- case: some	x\n	13\n
module Main

-- A representation map that swaps two fields is no identity: the packet is
-- made from its carrier, changed in its first field and turned back, so the
-- change must land in the second field of the carrier.

%default total

public export
data M = N | J Int Int

public export
data Opt : Bool -> Type where
  None : Opt False
  Some : Int -> Int -> Opt True

public export
full : M -> Bool
full N = False
full (J x y) = True

public export
to : Opt n -> M
to None = N
to (Some x y) = J y x

public export
from : (m : M) -> Opt (full m)
from N = None
from (J x y) = Some y x

0 toFull : (o : Opt n) -> full (to o) = n
toFull None = Refl
toFull (Some x y) = Refl

0 back : (m : M) -> (0 p : full m = n) -> to (replace {p = Opt} p (from m)) = m
back N Refl = Refl
back (J x y) Refl = Refl

public export
record OptRep (n : Bool) where
  constructor MkOptRep
  toRep : Opt n -> M
  fromRep : (m : M) -> Opt (full m)
  0 fromTo : (o : Opt n) -> full (toRep o) = n
  0 toFrom : (m : M) -> (0 p : full m = n) -> toRep (replace {p = Opt} p (fromRep m)) = m

export
optRep : (0 n : Bool) -> OptRep n
optRep _ = MkOptRep to from toFull back

bump : Opt n -> Opt n
bump None = None
bump (Some x y) = Some (x + 1) y

out : M -> Int
out N = 0
out (J x y) = 10 * x + y

main : IO ()
main = do
  c <- getLine
  let m = if c == "" then N else J 1 2
  printLn (out (to (bump (from m))))
