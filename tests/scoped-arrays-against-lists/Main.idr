-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
-- expect-stdout: ok\n
||| Random operations on the scoped mutable vector, table, bit set and array,
||| each beside a list that says what they must hold.
module Main

import Array
import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Data.Vect
import Linear.ST

%default total

randBound : Bits64 -> Nat -> (Nat, Bits64)
randBound s Z = (0, s)
randBound s (S k) =
  let s1 = s + 0x9E3779B97F4A7C15
      z1 = (s1 `xor` shiftR s1 30) * 0xBF58476D1CE4E5B9
      z2 = (z1 `xor` shiftR z1 27) * 0x94D049BB133111EB
      r  = z2 `xor` shiftR z2 31
  in (cast {to = Nat} (r `mod` cast (S k)), s1)

listAt : Nat -> List a -> Maybe a
listAt _     []        = Nothing
listAt Z     (x :: _)  = Just x
listAt (S k) (_ :: xs) = listAt k xs

listSet : Nat -> a -> List a -> List a
listSet _     _ []        = []
listSet Z     v (_ :: xs) = v :: xs
listSet (S k) v (x :: xs) = x :: listSet k v xs

listPop : List a -> Maybe (List a, a)
listPop []        = Nothing
listPop [x]       = Just ([], x)
listPop (x :: xs) = map (\(ys, z) => (x :: ys, z)) (listPop xs)

assocPut : Nat -> a -> List (Nat, a) -> List (Nat, a)
assocPut k v [] = [(k, v)]
assocPut k v ((k', v') :: rest) = case compare k k' of
  LT => (k, v) :: (k', v') :: rest; EQ => (k, v) :: rest; GT => (k', v') :: assocPut k v rest

assocDel : Nat -> List (Nat, a) -> List (Nat, a)
assocDel _ [] = []
assocDel k ((k', v) :: rest) = if k == k' then rest else (k', v) :: assocDel k rest

setIns : Nat -> List Nat -> List Nat
setIns x [] = [x]
setIns x (y :: ys) = case compare x y of LT => x :: y :: ys; EQ => y :: ys; GT => y :: setIns x ys

setDel : Nat -> List Nat -> List Nat
setDel _ [] = []
setDel x (y :: ys) = case compare x y of LT => y :: ys; EQ => ys; GT => y :: setDel x ys

stepChk : Bool -> String -> ST s (Either String ()) -> ST s (Either String ())
stepChk True  _   next = next
stepChk False msg _    = pure (Left msg)

mkPayload : Nat -> String
mkPayload n = "cell-" ++ show n ++ "-" ++ show (n * 31 + 7)

pickIdx : List String -> Nat -> Nat
pickIdx []        arg = arg
pickIdx (_ :: tl) arg = if arg < 25 then modNatNZ arg (S (length tl)) ItIsSucc else S (length tl) + arg

runVecCase : Bits64 -> Nat -> Either String ()
runVecCase seed0 steps = runST (\s => newSTVec 4 >>= \v => go seed0 steps v [])
  where
    go : Bits64 -> Nat -> STVec s String -> List String -> ST s (Either String ())
    go _ Z v mdl = do
      xs <- toListSTVec v; n <- lenSTVec v
      pure $ if n == length mdl && xs == mdl then Right () else Left "vec final mismatch"
    go sd (S left) v mdl =
      let (op, sd1) = randBound sd 6; (arg, sd2) = randBound sd1 40; i = pickIdx mdl arg
      in case op of
           0 => let val = mkPayload arg in do idx <- pushSTVec v val; stepChk (idx == length mdl) "vec push" (go sd2 left v (mdl ++ [val]))
           1 => do got <- popSTVec v
                   case (listPop mdl, got) of
                     (Nothing, Nothing) => go sd2 left v []
                     (Just (rest, exp), Just act) => stepChk (act == exp) "vec pop" (go sd2 left v rest)
                     _ => pure (Left "vec pop empty")
           2 => do got <- readSTVec v i; stepChk (got == listAt i mdl) "vec read" (go sd2 left v mdl)
           3 => let val = mkPayload (arg + 100); mdl1 = if i < length mdl then listSet i val mdl else mdl
                in do old <- replaceSTVec v i val; got <- readSTVec v i
                      stepChk (old == listAt i mdl && got == listAt i mdl1) "vec write" (go sd2 left v mdl1)
           4 => do _ <- clearSTVec v; n <- lenSTVec v; stepChk (n == 0) "vec clear" (go sd2 left v [])
           _ => do n <- lenSTVec v; xs <- toListSTVec v; stepChk (n == length mdl && xs == mdl) "vec toList" (go sd2 left v mdl)

runTableCase : Bits64 -> Nat -> Either String ()
runTableCase seed0 steps = runST (\s => newSTTable 4 >>= \tbl => go seed0 steps tbl [])
  where
    go : Bits64 -> Nat -> STTable s String -> List (Nat, String) -> ST s (Either String ())
    go _ Z tbl mdl = map (\g => if g == mdl then Right () else Left "table final mismatch") (toListST tbl)
    go sd (S left) tbl mdl =
      let (op, sd1) = randBound sd 6; (k, sd2) = randBound sd1 24; (vId, sd3) = randBound sd2 100
      in case op of
           0 => let val = mkPayload vId in do _ <- insertST tbl k val; got <- lookupST tbl k; stepChk (got == Just val) "table insert" (go sd3 left tbl (assocPut k val mdl))
           1 => do _ <- deleteST tbl k; has <- containsST tbl k; stepChk (not has) "table delete" (go sd3 left tbl (assocDel k mdl))
           2 => do got <- lookupST tbl k; has <- containsST tbl k; stepChk (got == lookup k mdl && has == isJust (lookup k mdl)) "table lookup" (go sd3 left tbl mdl)
           3 => let mv = if modNatNZ vId 2 ItIsSucc == 0 then Nothing else Just (mkPayload vId)
                    mdl1 = maybe (assocDel k mdl) (\x => assocPut k x mdl) mv
                in do _ <- modifyST tbl k (const mv); got <- lookupST tbl k; stepChk (got == mv) "table modify" (go sd3 left tbl mdl1)
           4 => do _ <- clearST tbl; xs <- toListST tbl; stepChk (null xs) "table clear" (go sd3 left tbl [])
           _ => do xs <- toListST tbl; cnt <- foldST (\acc, _, _ => S acc) Z tbl; stepChk (xs == mdl && cnt == length mdl) "table size" (go sd3 left tbl mdl)

-- Sizes on both sides of a word's end, and a second set larger, smaller and equal.
runBitSetCase : Bits64 -> Nat -> Either String ()
runBitSetCase seed0 steps =
  let sizes : Vect 5 Nat = [1, 64, 65, 128, 260]
      (c, sd1) = randBound seed0 5; (d, sd2) = randBound sd1 5
      size = \i => maybe 260 (\fi => index fi sizes) (natToFin i 5)
  in runST (\s => newSTBitSet (size c) >>= \bs => go (size c) (size d) sd2 steps bs [])
  where
    go : (cap, other : Nat) -> Bits64 -> Nat -> STBitSet s -> List Nat -> ST s (Either String ())
    go _ _ _ Z bs mdl = do cnt <- countBitsST bs; emp <- isEmptyST bs; pure $ if cnt == length mdl && emp == null mdl then Right () else Left "bitset final"
    go cap other sd (S left) bs mdl =
      let (op, sd1) = randBound sd 8; (sel, sd2) = randBound sd1 20
          edges : Vect 13 Nat = [0, 63, 64, 65, 127, 128, 191, 192, 255, 256, 259, 260, 319]
          b = maybe (modNatNZ (sel * 19 + 7) 270 ItIsSucc) (\fi => index fi edges) (natToFin sel 13)
          same = \set => map (== set) (members bs)
          second = filter (< other) [0, 62, 63, 64, 127, 255, 259]
          joined = foldl (flip setIns) mdl (filter (< cap) second)
      in case op of
           0 => do _ <- setBitST bs b; got <- testBitST bs b; stepChk (got == (b < cap)) "bitset set" (go cap other sd2 left bs (if b < cap then setIns b mdl else mdl))
           1 => do _ <- clearBitST bs b; got <- testBitST bs b; stepChk (not got) "bitset clear" (go cap other sd2 left bs (setDel b mdl))
           2 => do got <- testBitST bs b; stepChk (got == elem b mdl) "bitset test" (go cap other sd2 left bs mdl)
           3 => do _ <- clearAllST bs; emp <- isEmptyST bs; cnt <- countBitsST bs; stepChk (emp && cnt == 0) "bitset clearAll" (go cap other sd2 left bs [])
           4 => do src <- newSTBitSet other; _ <- forEachST second (setBitST src); changed <- unionInPlaceChangedST bs src
                   stepChk (changed == (joined /= mdl) && !(same joined)) "bitset changing union" (go cap other sd2 left bs joined)
           5 => do src <- newSTBitSet other; _ <- forEachST second (setBitST src); _ <- unionInPlaceST bs src
                   stepChk !(same joined) "bitset union" (go cap other sd2 left bs joined)
           6 => do src <- newSTBitSet other; _ <- forEachST second (setBitST src); _ <- intersectInPlaceST bs src
                   let both = filter (\x => elem x second) mdl
                   stepChk !(same both) "bitset intersection" (go cap other sd2 left bs both)
           _ => do cnt <- countBitsST bs; stepChk (cnt == length mdl && !(same mdl)) "bitset count" (go cap other sd2 left bs mdl)
      where
        members : STBitSet s -> ST s (List Nat)
        members set = do acc <- newSTRef (the (SnocList Nat) [<]); _ <- forEachBitST set (\x => modifySTRef acc (:< x)); map (<>> []) (readSTRef acc)

runArrayCase : Bits64 -> Either String ()
runArrayCase seed0 =
  runST (\s => newSTArray 8 (the String "init") >>= \arr => goArr seed0 32 arr (replicate 8 "init"))
  where
    goArr : Bits64 -> Nat -> STArray s 8 String -> List String -> ST s (Either String ())
    goArr _ Z arr mdl = do fr <- freezeSTArray arr; pure $ if map (index1 fr) (toList (Vect.allFins 8)) == mdl then Right () else Left "STArray final"
    goArr sd (S left) arr mdl =
      let (idx, sd1) = randBound sd 10; (v, sd2) = randBound sd1 50; sVal = mkPayload v
          mdl1 = if idx < 8 then listSet idx sVal mdl else mdl
          (to, sd3) = randBound sd2 10
          mdl2 = case (listAt idx mdl1, listAt to mdl1) of
            (Just x, Just y) => listSet to x (listSet idx y mdl1)
            _ => mdl1
      in do _ <- writeSTArrayNat arr idx sVal; got <- readSTArrayNat arr idx
            _ <- swapSTArrayNat arr idx to; moved <- readSTArrayNat arr to
            stepChk (got == listAt idx mdl1 && moved == listAt to mdl2) "STArray mismatch" (goArr sd3 left arr mdl2)

runBatch : Bits64 -> Nat -> Either String ()
runBatch _ Z = Right ()
runBatch base (S k) = do
  let sd = cast (S k) * 0x9E3779B97F4A7C15 + base
  runVecCase sd 40; runTableCase sd 40; runBitSetCase sd 40; runArrayCase sd
  runBatch base k

main : IO ()
main = putStrLn (either (++ " disagrees with its model") (const "ok") (runBatch 17 160))
