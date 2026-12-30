-- stdin: 3\n
-- expect-stdout: g\n30.30.\n31+30\n31,32\n
module Main

-- A linear array read through a frozen handle and given back as unshared
-- as it was lent, so what follows it may take the array as its own: write
-- it in place, then freeze it. The array grows first, so the regions'
-- positions are ones it has. The first region reads through the handle in
-- a recursion (regionReads), each read giving the handle back: the handle
-- is a value that crosses calls, which no inlining dissolves, so what it
-- holds is what the handle's type says. The second reads twice in one body
-- (bothAt), where inlining may dissolve the handle. A write follows each.
-- prop-programs found the refusal this checks (its sweep's seed 1, shrunk
-- in 124 compiles, here without its kit): taking the array the recursive
-- region gave back was refused as taking a shared one.

import Prelude
import Array
import Linear.Notation
import Data.String

%default partial

mk : Int -> Int -> Int
mk k j = k * 10 + j

say : Int -> String
say = show

Arr : Nat -> Type -> Type
Arr n e = LArray [<n] e

fillFrom : Int -> (len : Nat) -> Nat -> (1 _ : Arr len Int) -> Arr len Int
fillFrom k len j arr = case checkIndex len j of
  Nothing => arr
  Just p => fillFrom k len (S j) (LArray.write arr [<p] (mk k (cast j)))

seeded : Int -> (1 _ : Arr n Int) -> Arr n Int
seeded k arr = let [<len] # arr = LArray.shape arr in fillFrom k len 0 arr

regionReads : {0 r : Type} -> (len : Nat) -> List (Fin len) -> (1 _ : Frozen r [<len] Int) ->
              Res String (const (Frozen r [<len] Int))
regionReads len [] h = "" # h
regionReads len (p :: ps) h = let x # h = Frozen.read h [<p]
                                  rest # h = regionReads len ps h
                              in (say x ++ "." ++ rest) # h

region : List Nat -> (1 _ : Arr n Int) -> Res String (const (Arr n Int))
region is arr = let [<len] # arr = LArray.shape arr in
  case traverse (checkIndex len) is of
    Nothing => "none" # arr
    Just ps => LArray.withFrozen arr (regionReads len ps)

bothAt : {0 r : Type} -> Fin len -> Fin len -> (1 _ : Frozen r [<len] Int) ->
         Res String (const (Frozen r [<len] Int))
bothAt p q h = let x # h = Frozen.read h [<p]
                   y # h = Frozen.read h [<q]
               in (say x ++ "+" ++ say y) # h

both : Nat -> Nat -> (1 _ : Arr n Int) -> Res String (const (Arr n Int))
both i j arr = let [<len] # arr = LArray.shape arr in
  case (checkIndex len i, checkIndex len j) of
    (Just p, Just q) => LArray.withFrozen arr (bothAt p q)
    _ => "none" # arr

writeAt : Nat -> Int -> (1 _ : Arr n Int) -> Arr n Int
writeAt i v arr = let [<len] # arr = LArray.shape arr in
  case checkIndex len i of
    Nothing => arr
    Just p => LArray.write arr [<p] v

grown : (c : Nat) -> Int -> (1 _ : Arr n Int) -> Res String (const (Arr (n + c) Int))
grown c v arr = "g" # LArray.grow c v arr

finishArr : List String -> (1 _ : Arr n Int) -> !* (List String)
finishArr out arr = let MkBang x = LArray.freeze arr in MkBang (out ++ [joinBy "," (map say (toList x))])

chain1 : Int -> (1 _ : Arr n Int) -> !* (List String)
chain1 k s0 =
  let r1 # s1 = grown 2 (mk k 0) s0
      r2 # s2 = region [0, 1] s1
      s3 = writeAt 0 (mk k 1) s2
      r3 # s4 = both 0 1 s3
      s5 = writeAt 1 (mk k 2) s4
  in finishArr [r1, r2, r3] s5

main : IO ()
main = do
  input <- getLine
  let k : Int = cast input
  traverse_ putStrLn (unrestricted (withArray [<0] (mk k 0) (\s => chain1 k (seeded k s))))
