-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure `%default total` exact mathematical reference models for `PrimProg`, `AdtProg`, and `STProg`.
module FuzzWhole.Model

import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.String
import FuzzWhole.IR

%default total

pow2Int : Nat -> Integer
pow2Int Z     = 1
pow2Int (S k) = 2 * pow2Int k

public export
wrapU : (w : Nat) -> Integer -> Integer
wrapU w x = let m = pow2Int w; r = mod x m in if r < 0 then r + m else r

public export
wrapS : (w : Nat) -> Integer -> Integer
wrapS Z     _ = 0
wrapS (S k) x = let u = wrapU (S k) x; h = pow2Int k in if u >= h then u - 2 * h else u

public export
euclidDivMod : Integer -> Integer -> (Integer, Integer)
euclidDivMod a b =
  if b == 0 then (0, 0)
  else let absB = if b < 0 then -b else b
           r0 = mod a absB
           r = if r0 < 0 then r0 + absB else r0
       in (div (a - r) b, r)

bitBinU : (Bool -> Bool -> Bool) -> (w : Nat) -> Integer -> Integer -> Integer
bitBinU f w a0 b0 = go w 1 (wrapU w a0) (wrapU w b0) 0
  where
    go : Nat -> Integer -> Integer -> Integer -> Integer -> Integer
    go Z     _   _ _ acc = acc
    go (S k) bit a b acc =
      let acc1 = if f (mod a 2 /= 0) (mod b 2 /= 0) then acc + bit else acc
      in go k (bit * 2) (div a 2) (div b 2) acc1

shiftLU, shiftRU, shiftRSArith, shiftLS, shiftRS : (w : Nat) -> Integer -> Integer -> Integer
shiftLU w a0 sh0 = let a = wrapU w a0; p = wrapU w sh0 in if p >= cast w then 0 else wrapU w (a * pow2Int (cast p))
shiftRU w a0 sh0 = let a = wrapU w a0; p = wrapU w sh0 in if p >= cast w then 0 else div a (pow2Int (cast p))
shiftRSArith w a0 places =
  let a = wrapS w a0
  in if places >= cast w then if a < 0 then -1 else 0 else wrapS w (fst (euclidDivMod a (pow2Int (cast places))))
shiftLS w a0 amt0 =
  let amt = wrapS w amt0
  in if amt < 0 then shiftRSArith w a0 (wrapU w (-amt)) else if amt >= cast w then 0 else wrapS w (wrapS w a0 * pow2Int (cast amt))
shiftRS w a0 amt0 =
  let amt = wrapS w amt0
  in if amt < 0 then let p = wrapU w (-amt) in if p >= cast w then 0 else wrapS w (wrapS w a0 * pow2Int (cast p)) else shiftRSArith w a0 amt

public export
toUnicodeScalar : Integer -> Integer
toUnicodeScalar c = if (c >= 0 && c <= 0xD7FF) || (c >= 0xE000 && c <= 0x10FFFF) then c else 0

nzOrOne : Integer -> Integer
nzOrOne b = if b == 0 then 1 else b

bool01 : Bool -> String
bool01 True = "1"; bool01 False = "0"

evalSigned64 : Bool -> SignedOp -> Integer -> Integer -> String
evalSigned64 badArith op a0 b0 =
  let a = wrapS 64 a0; b = wrapS 64 b0; d = nzOrOne b
  in case op of
       SAdd => show (wrapS 64 (a + b + (if badArith then 1 else 0)))
       SSub => show (wrapS 64 (a - b)); SMul => show (wrapS 64 (a * b))
       SDiv => show (wrapS 64 (if badArith then div a d + 1 else fst (euclidDivMod a d)))
       SMod => show (wrapS 64 (snd (euclidDivMod a d)))
       SShl => show (shiftLS 64 a b); SShr => show (shiftRS 64 a b)
       SLt  => bool01 (a < b);        SEq  => bool01 (a == b)

evalUnsigned : (w : Nat) -> UnsignedOp -> Integer -> Integer -> String
evalUnsigned w op a0 b0 =
  let a = wrapU w a0; b = wrapU w b0; d = nzOrOne b
  in case op of
       UAdd => show (wrapU w (a + b)); USub => show (wrapU w (a - b)); UMul => show (wrapU w (a * b))
       UDiv => show (div a d); UMod => show (mod a d)
       UAnd => show (bitBinU (&&) w a b); UOr => show (bitBinU (||) w a b); UXor => show (bitBinU (/=) w a b)
       UShl => show (shiftLU w a b); UShr => show (shiftRU w a b)
       ULt  => bool01 (a < b); UEq => bool01 (a == b); UAsInteger => show a ++ "," ++ show b

evalBig : BigOp -> Integer -> Integer -> String
evalBig op a b = let d = nzOrOne b in case op of
  BAdd => show (a + b); BSub => show (a - b); BMul => show (a * b)
  BDiv => show (fst (euclidDivMod a d)); BMod => show (snd (euclidDivMod a d))
  BLt  => bool01 (a < b); BEq => bool01 (a == b)

evalNat : NatOp -> Nat -> Nat -> String
evalNat op a b = case op of
  NAdd => show (a + b); NSub => show (minus a b); NMul => show (a * b)
  NDiv => case b of Z => show a; S k => show (divNatNZ a (S k) ItIsSucc)
  NMod => case b of Z => "0";    S k => show (modNatNZ a (S k) ItIsSucc)
  NCmp => case compare a b of LT => "LT"; EQ => "EQ"; GT => "GT"

evalDouble : DblOp -> Integer -> Integer -> String
evalDouble op a b = case op of
  DAdd   => show (4 * (a + b)); DSub => show (4 * (a - b))
  DMul   => show (a * b);       DHalf => show (2 * a)
  DFloor => show (fst (euclidDivMod a 4))
  DCeil  => show (-(fst (euclidDivMod (-a) 4)))
  DTrunc => show (if a >= 0 then div a 4 else -(div (-a) 4))
  DLt    => if a < b then "1" else "0"; DEq => if a == b then "1" else "0"

atomsToString : List Utf8Atom -> String
atomsToString = pack . map atomChar

atomsByteLen : List Utf8Atom -> Nat
atomsByteLen = foldl (\acc, a => acc + atomUtf8Bytes a) 0

evalStr : Bool -> StrOp -> List Utf8Atom -> List Utf8Atom -> String
evalStr badUtf8 op xs ys = case op of
  SLen => show (if badUtf8 then atomsByteLen xs else length xs)
  SByteLen => show (atomsByteLen xs)
  SAppend => let zs = xs ++ ys in show (length zs) ++ ":" ++ show (atomsByteLen zs) ++ ":" ++ atomsToString zs
  SReverse => let rs = reverse xs in show (length rs) ++ ":" ++ atomsToString rs
  SSubstr off len => let sl = take len (drop off xs) in show (length sl) ++ ":" ++ atomsToString sl
  SIndex i => case xs of
    [] => "empty"
    (h :: tl) => show (atomCodepoint (fromMaybe h (getAt (modNatNZ i (S (length tl)) ItIsSucc) xs)))
  SCons a => let zs = a :: xs in show (length zs) ++ ":" ++ atomsToString zs
  SHeadTail => case xs of [] => "empty"; (h :: tl) => show (atomCodepoint h) ++ ":" ++ atomsToString tl
  SCmp => case cmpAtoms xs ys of LT => "LT"; EQ => "EQ"; GT => "GT"
  where
    cmpAtoms : List Utf8Atom -> List Utf8Atom -> Ordering
    cmpAtoms [] [] = EQ; cmpAtoms [] (_ :: _) = LT; cmpAtoms (_ :: _) [] = GT
    cmpAtoms (x :: as) (y :: bs) = case compare (atomCodepoint x) (atomCodepoint y) of EQ => cmpAtoms as bs; o => o

evalPrimItem : (badArith, badUtf8 : Bool) -> PrimItem -> String
evalPrimItem badA _    (ItemSigned _ op a b)  = evalSigned64 badA op a b
evalPrimItem _    _    (ItemUnsigned w op a b) = evalUnsigned (bitsWidthNat w) op a b
evalPrimItem _    _    (ItemInteger op a b)    = evalBig op a b
evalPrimItem _    _    (ItemNat op a b)        = evalNat op a b
evalPrimItem _    _    (ItemDouble op a b)     = evalDouble op a b
evalPrimItem _    _    (ItemChar a b)          =
  let sa = toUnicodeScalar a; sb = toUnicodeScalar b
  in show sa ++ "," ++ show sb ++ "," ++ bool01 (sa < sb) ++ "," ++ bool01 (sa == sb)
evalPrimItem _    badU (ItemString op a b)     = evalStr badU op a b

renderPrimModel : Bool -> Bool -> PrimProg -> String
renderPrimModel badA badU prog = fastUnlines (concat (go 0 prog.items))
  where
    go : Nat -> List PrimItem -> List (List String)
    go _ [] = []
    go i (it :: rest) = let ans = evalPrimItem badA badU it in ["C:" ++ show i ++ ":" ++ ans, "R:" ++ show i ++ ":" ++ ans] :: go (S i) rest

public export evalPrimProg : PrimProg -> String
evalPrimProg = renderPrimModel False False

public export evalPrimProgBadArith : PrimProg -> String
evalPrimProgBadArith = renderPrimModel True False

public export evalPrimProgBadUtf8Len : PrimProg -> String
evalPrimProgBadUtf8Len = renderPrimModel False True

public export
primProgStdin : PrimProg -> String
primProgStdin prog = fastUnlines (concatMap itemInputs prog.items)
  where
    itemInputs : PrimItem -> List String
    itemInputs (ItemSigned _ _ a b)   = [show (wrapS 64 a), show (wrapS 64 b)]
    itemInputs (ItemUnsigned w _ a b) = [show (wrapU (bitsWidthNat w) a), show (wrapU (bitsWidthNat w) b)]
    itemInputs (ItemInteger _ a b)    = [show a, show b]
    itemInputs (ItemNat _ a b)        = [show a, show b]
    itemInputs (ItemDouble _ a b)     = [show a, show b]
    itemInputs (ItemChar a b)         = [show a, show b]
    itemInputs (ItemString _ a b)     = [atomsToString a, atomsToString b]

------------------------------------------------------------------------------
-- 2. Pure Exact Model for `AdtProg`
------------------------------------------------------------------------------

evalTreeModel : Int -> TreeSpec -> (Int, String)
evalTreeModel seed (TLeaf v k) = let x = v + seed in (x, "L" ++ show k ++ ":" ++ show x)
evalTreeModel seed (TUnary k t) = let (s, str) = evalTreeModel seed t in (s + cast k, "U" ++ show k ++ "(" ++ str ++ ")")
evalTreeModel seed (TBranch v k l r) =
  let (sl, strL) = evalTreeModel seed l; (sr, strR) = evalTreeModel seed r
  in (v + sl + sr, "B" ++ show k ++ "[" ++ strL ++ "|" ++ strR ++ "]")

mapMirrorTree : Int -> TreeSpec -> TreeSpec
mapMirrorTree d (TLeaf v k)       = TLeaf (v + d) k
mapMirrorTree d (TUnary k t)      = TUnary k (mapMirrorTree d t)
mapMirrorTree d (TBranch v k l r) = TBranch (v + d) k (mapMirrorTree d r) (mapMirrorTree d l)

evalAdtScene : Bool -> Int -> AdtScene -> String
evalAdtScene _ seed (SceneSumTree t delta) =
  let (s1, str1) = evalTreeModel seed t
      (s2, str2) = evalTreeModel seed (mapMirrorTree delta t)
  in "tree:" ++ show s1 ++ ":" ++ show s2 ++ ":" ++ str1 ++ ":" ++ str2
evalAdtScene _ seed (SceneWideRec a b c flag) =
  let f0 = a + seed; f1 = "w" ++ show f0; f2 = b * 3 + seed; f4 = c - seed
      f5 = "t" ++ show c ++ "_" ++ show seed; f6 = a + b + c
      chosen = if flag then f0 + f2 + (f4 + 7) + f6 + cast (length [a, b, c]) else f0 + f2 + f4 + f6
      chosenStr = if flag then f1 ++ "!/" ++ f5 ++ "+" else f1 ++ "/" ++ f5
  in "wrec:" ++ show chosen ++ ":" ++ chosenStr
evalAdtScene badClo seed (SceneClosure a b calls) =
  let tag = "c" ++ show (a + seed) ++ ":" ++ show b
      outs = case calls of
        Z   => ["unused:" ++ show (a + seed)]
        S k => map (\i => tag ++ "=" ++ show ((a + seed) + b * cast i + (if badClo then 1 else 0))) [1 .. S k]
  in "clo:" ++ fastConcat (intersperse "," outs)
evalAdtScene _ seed (SceneTRMCList xs delta doFilter) =
  let mapped = map (\x => let v = x + seed + delta in (v, "m" ++ show v)) xs
      revd = reverse (if doFilter then filter (\(v, _) => mod v 2 == 0) mapped else mapped)
  in "list:" ++ show (length revd) ++ ":" ++ show (foldl (\acc, (v, _) => acc + v) 0 revd) ++ ":"
     ++ fastConcat (intersperse "|" (map snd revd))
evalAdtScene _ seed (SceneSharedUnique xs a b) =
  let base = map (+ seed) xs
  in "reuse:" ++ show (foldl (+) 0 base) ++ ":" ++ show (foldl (+) 0 (map (+ a) base))
     ++ ":" ++ show (foldl (+) 0 (map (\x => x * 2 + b) base))

public export evalAdtProg : AdtProg -> String
evalAdtProg p = fastUnlines (map (evalAdtScene False p.seedInput) p.scenes)

public export evalAdtProgBadClosure : AdtProg -> String
evalAdtProgBadClosure p = fastUnlines (map (evalAdtScene True p.seedInput) p.scenes)

------------------------------------------------------------------------------
-- 3. Pure Exact Model for `STProg`
------------------------------------------------------------------------------

record STModelState where
  constructor MkSTModelState
  refInt : Int
  arrInt : List Int
  arrStr : List String
  vecInt : List Int
  vecStr : List String
  tblInt : SM.SortedMap Nat Int
  tblStr : SM.SortedMap Nat String
  bsA, bsB : SS.SortedSet Nat

setAtList : Nat -> a -> List a -> List a
setAtList _     _ []        = []
setAtList Z     v (_ :: xs) = v :: xs
setAtList (S k) v (x :: xs) = x :: setAtList k v xs

updBs : Bool -> (SS.SortedSet Nat -> SS.SortedSet Nat) -> STModelState -> STModelState
updBs False f = { bsA $= f }
updBs True  f = { bsB $= f }

stepSTModel : Bool -> STProg -> STModelState -> STCmd -> (STModelState, Maybe String)
stepSTModel badArr p st cmd = case cmd of
  CmdRefWrite v    => ({ refInt := v + p.seedInput } st, Nothing)
  CmdRefMod d      => ({ refInt $= (+ d) } st, Nothing)
  CmdRefRead       => (st, Just ("ref=" ++ show st.refInt))
  CmdArrWrite i v  => (if not badArr && i < p.arrLen then { arrInt $= setAtList i (v + p.seedInput) } st else st, Nothing)
  CmdArrMod i d    => (if badArr then st else maybe st (\cur => { arrInt $= setAtList i (cur + d) } st) (getAt i st.arrInt), Nothing)
  CmdArrSwap i j   => (if badArr then st else maybe st (\(a, b) => { arrInt $= (setAtList j a . setAtList i b) } st) [| MkPair (getAt i st.arrInt) (getAt j st.arrInt) |], Nothing)
  CmdArrRead i     => (st, Just ("arr[" ++ show i ++ "]=" ++ maybe "none" show (getAt i st.arrInt)))
  CmdArrStrWr i v  => (if i < p.arrLen then { arrStr $= setAtList i ("s" ++ show (v + p.seedInput)) } st else st, Nothing)
  CmdArrStrRd i    => (st, Just ("sarr[" ++ show i ++ "]=" ++ fromMaybe "none" (getAt i st.arrStr)))
  CmdVecPush v     => ({ vecInt $= (++ [v + p.seedInput]) } st, Just ("vpush=" ++ show (length st.vecInt)))
  CmdVecPop        => case reverse st.vecInt of [] => (st, Just "vpop=none"); h :: tl => ({ vecInt := reverse tl } st, Just ("vpop=" ++ show h))
  CmdVecWrite i v  => (if i < length st.vecInt then { vecInt $= setAtList i (v + p.seedInput) } st else st, Nothing)
  CmdVecRead i     => (st, Just ("vec[" ++ show i ++ "]=" ++ maybe "none" show (getAt i st.vecInt)))
  CmdVecClear      => ({ vecInt := [] } st, Just "vclr")
  CmdVecStrPush v  => ({ vecStr $= (++ ["vs" ++ show (v + p.seedInput)]) } st, Just ("svpush=" ++ show (length st.vecStr)))
  CmdVecStrPop     => case reverse st.vecStr of [] => (st, Just "svpop=none"); h :: tl => ({ vecStr := reverse tl } st, Just ("svpop=" ++ h))
  CmdTblInsert k v => ({ tblInt $= SM.insert k (v + p.seedInput) } st, Nothing)
  CmdTblDelete k   => ({ tblInt $= SM.delete k } st, Nothing)
  CmdTblLookup k   => (st, Just ("tbl[" ++ show k ++ "]=" ++ maybe "none" show (SM.lookup k st.tblInt)))
  CmdTblMod k mv   => ({ tblInt $= maybe (SM.delete k) (\d, m => SM.insert k (maybe (d + p.seedInput) (+ d) (SM.lookup k m)) m) mv } st, Nothing)
  CmdTblClear      => ({ tblInt := SM.empty } st, Just "tclr")
  CmdTblStrIns k v => ({ tblStr $= SM.insert k ("ts" ++ show (v + p.seedInput)) } st, Nothing)
  CmdTblStrDel k   => ({ tblStr $= SM.delete k } st, Nothing)
  CmdBsSet b bit   => (if bit < p.bsBits then updBs b (SS.insert bit) st else st, Nothing)
  CmdBsClear b bit => (if bit < p.bsBits then updBs b (SS.delete bit) st else st, Nothing)
  CmdBsTest b bit  => (st, Just ("btst=" ++ bool01 (bit < p.bsBits && SS.contains bit (if b then st.bsB else st.bsA))))
  CmdBsUnion       => let merged = SS.union st.bsA st.bsB; chg = length (Prelude.toList merged) /= length (Prelude.toList st.bsA)
                      in ({ bsA := merged } st, Just ("bunion=" ++ bool01 chg ++ ":" ++ show (length (Prelude.toList merged))))
  CmdBsIntersect   => let inter = SS.intersection st.bsA st.bsB; cnt = length (Prelude.toList inter)
                      in ({ bsA := inter } st, Just ("binter=" ++ show cnt ++ ":" ++ bool01 (cnt == 0)))

runSTModel : Bool -> STProg -> String
runSTModel badArr p =
  let init = MkSTModelState p.seedInput (replicate p.arrLen 0) (replicate p.arrLen ("init" ++ show p.seedInput))
                            [] [] SM.empty SM.empty SS.empty SS.empty
      (stEnd, revLogs) = foldl (\(s, acc), c => let (s1, m) = stepSTModel badArr p s c in (s1, maybe acc (:: acc) m)) (init, []) p.cmds
      joinCsv = fastConcat . intersperse ","
  in fastUnlines $ reverse revLogs ++
       [ "final-arr:"  ++ joinCsv (map show stEnd.arrInt)
       , "final-sarr:" ++ joinCsv stEnd.arrStr
       , "final-vec:"  ++ joinCsv (map show stEnd.vecInt)
       , "final-svec:" ++ joinCsv stEnd.vecStr
       , "final-tbl:"  ++ joinCsv (map (\(k, v) => show k ++ "=" ++ show v) (SM.toList stEnd.tblInt))
       , "final-stbl:" ++ joinCsv (map (\(k, v) => show k ++ "=" ++ v) (SM.toList stEnd.tblStr))
       , "final-bs:"   ++ joinCsv (map show (Prelude.toList stEnd.bsA)) ]

public export evalSTProg : STProg -> String
evalSTProg = runSTModel False

public export evalSTProgBadArray : STProg -> String
evalSTProgBadArray = runSTModel True
