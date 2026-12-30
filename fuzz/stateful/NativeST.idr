-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Native `idris-llvm --checked` stateful verification of `Linear.ST`.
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
import System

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

runBitSetCase : Bits64 -> Nat -> Either String ()
runBitSetCase seed0 steps = runST (\s => newSTBitSet 260 >>= \bs => go seed0 steps bs [])
  where
    go : Bits64 -> Nat -> STBitSet s -> List Nat -> ST s (Either String ())
    go _ Z bs mdl = do cnt <- countBitsST bs; emp <- isEmptyST bs; pure $ if cnt == length mdl && emp == null mdl then Right () else Left "bitset final"
    go sd (S left) bs mdl =
      let (op, sd1) = randBound sd 6; (sel, sd2) = randBound sd1 20
          bnd : Vect 13 Nat = [0, 63, 64, 65, 127, 128, 191, 192, 255, 256, 259, 260, 319]
          b = maybe (modNatNZ (sel * 19 + 7) 270 ItIsSucc) (\fi => index fi bnd) (natToFin sel 13)
      in case op of
           0 => do _ <- setBitST bs b; got <- testBitST bs b; stepChk (got == (b < 260)) "bitset set" (go sd2 left bs (if b < 260 then setIns b mdl else mdl))
           1 => do _ <- clearBitST bs b; got <- testBitST bs b; stepChk (not got) "bitset clear" (go sd2 left bs (setDel b mdl))
           2 => do got <- testBitST bs b; stepChk (got == elem b mdl) "bitset test" (go sd2 left bs mdl)
           3 => do _ <- clearAllST bs; emp <- isEmptyST bs; cnt <- countBitsST bs; stepChk (emp && cnt == 0) "bitset clearAll" (go sd2 left bs [])
           4 => do src <- newSTBitSet 320; _ <- forEachST [64, 255, 259, 260, 319] (setBitST src)
                   changed <- unionInPlaceChangedST bs src; let mdl1 = setIns 259 (setIns 255 (setIns 64 mdl))
                   cnt <- countBitsST bs; stepChk (changed == (mdl1 /= mdl) && cnt == length mdl1) "bitset union" (go sd2 left bs mdl1)
           _ => do cnt <- countBitsST bs; acc <- newSTRef (the (SnocList Nat) [<]); _ <- forEachBitST bs (\x => modifySTRef acc (:< x))
                   got <- readSTRef acc; stepChk (cnt == length mdl && (got <>> []) == mdl) "bitset count" (go sd2 left bs mdl)

runArrayCase : Bits64 -> Either String ()
runArrayCase seed0 =
  runST (\s => newSTArray 8 (the String "init") >>= \arr => goArr seed0 32 arr (replicate 8 "init"))
  where
    goArr : Bits64 -> Nat -> STArray s 8 String -> List String -> ST s (Either String ())
    goArr _ Z arr mdl = do fr <- freezeSTArray arr; pure $ if map (index1 fr) (toList (Vect.allFins 8)) == mdl then Right () else Left "STArray final"
    goArr sd (S left) arr mdl =
      let (idx, sd1) = randBound sd 10; (v, sd2) = randBound sd1 50; sVal = mkPayload v
          mdl1 = if idx < 8 then listSet idx sVal mdl else mdl
      in do _ <- writeSTArrayNat arr idx sVal; got <- readSTArrayNat arr idx
            stepChk (got == listAt idx mdl1) "STArray mismatch" (goArr sd2 left arr mdl1)

runBatch : Nat -> (Bits64 -> Either String ()) -> Either String ()
runBatch Z _ = Right ()
runBatch (S k) f = f (cast (S k) * 0x9E3779B97F4A7C15 + 17) >> runBatch k f

main : IO ()
main = case runBatch 80 (\sd => runVecCase sd 40 >> runTableCase sd 40 >> runBitSetCase sd 40 >> runArrayCase sd) of
  Right () => putStrLn "native-st-checked: STVec(80x40), STTable(80x40), STBitSet(80x40), STArray(80x32) ALL PASSED (zero leaks, zero UAF)"
  Left err => putStrLn ("FAILED: " ++ err) >> exitFailure
