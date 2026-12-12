-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure `%default total` exact mathematical reference models for `PrimProg`,
||| `AdtProg`, and `STProg` — zero Chez oracle! Every numeric width, Euclidean
||| div/mod, total shift, Unicode scalar bound, UTF-8 byte count, exact dyadic
||| rational, ADT/TRMC/closure result, and `Linear.ST` state transition is
||| computed directly from explicit mathematical definitions.
module FuzzWhole.Model

import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.String
import FuzzWhole.IR

%default total

------------------------------------------------------------------------------
-- Pure Mathematical Specification of Fixed-Width Arithmetic & Shifts
------------------------------------------------------------------------------

pow2Int : Nat -> Integer
pow2Int Z     = 1
pow2Int (S k) = 2 * pow2Int k

||| Wrap arbitrary `Integer` into `[0, 2^w)` (exact unsigned modular arithmetic).
public export
wrapU : (w : Nat) -> Integer -> Integer
wrapU w x =
  let m = pow2Int w
      r = mod x m
  in if r < 0 then r + m else r

||| Wrap arbitrary `Integer` into `[-2^(w-1), 2^(w-1) - 1]` (exact 2's complement).
public export
wrapS : (w : Nat) -> Integer -> Integer
wrapS Z     _ = 0
wrapS (S k) x =
  let u = wrapU (S k) x
      h = pow2Int k
  in if u >= h then u - 2 * h else u

||| Exact Euclidean division & remainder on `Integer` matching `runtime/Numeric/Inline.h`:
||| remainder `r` satisfies `0 <= r < |b|` and `a = q * b + r`.
public export
euclidDivMod : Integer -> Integer -> (Integer, Integer)
euclidDivMod a b =
  if b == 0 then (0, 0)
  else
    let absB = if b < 0 then -b else b
        r0 = mod a absB
        r  = if r0 < 0 then r0 + absB else r0
        q  = div (a - r) b
    in (q, r)

||| Exact unsigned bitwise binary op computed bit-by-bit over `w` bits.
bitBinU : (Bool -> Bool -> Bool) -> (w : Nat) -> Integer -> Integer -> Integer
bitBinU f w a0 b0 = go w 1 (wrapU w a0) (wrapU w b0) 0
  where
    go : Nat -> Integer -> Integer -> Integer -> Integer -> Integer
    go Z     _   _ _ acc = acc
    go (S k) bit a b acc =
      let ba = mod a 2 /= 0
          bb = mod b 2 /= 0
          acc1 = if f ba bb then acc + bit else acc
      in go k (bit * 2) (div a 2) (div b 2) acc1

||| Exact unsigned shift matching `runtime/Numeric/Inline.h` (`places >= w -> 0`).
shiftLU : (w : Nat) -> Integer -> Integer -> Integer
shiftLU w a0 sh0 =
  let a = wrapU w a0
      p = wrapU w sh0
  in if p >= cast w then 0 else wrapU w (a * pow2Int (cast p))

shiftRU : (w : Nat) -> Integer -> Integer -> Integer
shiftRU w a0 sh0 =
  let a = wrapU w a0
      p = wrapU w sh0
  in if p >= cast w then 0 else div a (pow2Int (cast p))

||| Exact arithmetic right shift on signed `w`-bit value (`places >= w -> sign fill`).
shiftRSArith : (w : Nat) -> Integer -> Integer -> Integer
shiftRSArith w a0 places =
  let a = wrapS w a0
  in if places >= cast w
       then if a < 0 then -1 else 0
       else let d = pow2Int (cast places)
                (q, _) = euclidDivMod a d
            in wrapS w q

||| Exact signed shift matching `runtime/Numeric/Inline.h` (negative amount reverses dir).
shiftLS : (w : Nat) -> Integer -> Integer -> Integer
shiftLS w a0 amt0 =
  let amt = wrapS w amt0
  in if amt < 0
       then shiftRSArith w a0 (wrapU w (-amt))
       else if amt >= cast w then 0 else wrapS w (wrapS w a0 * pow2Int (cast amt))

shiftRS : (w : Nat) -> Integer -> Integer -> Integer
shiftRS w a0 amt0 =
  let amt = wrapS w amt0
  in if amt < 0
       then let p = wrapU w (-amt)
            in if p >= cast w then 0 else wrapS w (wrapS w a0 * pow2Int (cast p))
       else shiftRSArith w a0 amt

||| Exact Unicode scalar check matching `runtime/Numeric/Inline.h`:
||| `[0, 0xD7FF] U [0xE000, 0x10FFFF]`, else `0`.
public export
toUnicodeScalar : Integer -> Integer
toUnicodeScalar c =
  if (c >= 0 && c <= 0xD7FF) || (c >= 0xE000 && c <= 0x10FFFF) then c else 0

------------------------------------------------------------------------------
-- 1. Pure Exact Model for `PrimProg` (and Mutant Models for Kills)
------------------------------------------------------------------------------

evalSigned64 : Bool -> SignedOp -> Integer -> Integer -> String
evalSigned64 badArith op a0 b0 =
  let a = wrapS 64 a0
      b = wrapS 64 b0
      bNz = if b == 0 then 1 else b
  in case op of
       SAdd => show (wrapS 64 (a + b + (if badArith then 1 else 0)))
       SSub => show (wrapS 64 (a - b))
       SMul => show (wrapS 64 (a * b))
       SDiv =>
         if badArith
           then show (wrapS 64 (div a bNz + 1))
           else show (wrapS 64 (fst (euclidDivMod a bNz)))
       SMod => show (wrapS 64 (snd (euclidDivMod a bNz)))
       SShl => show (shiftLS 64 a b)
       SShr => show (shiftRS 64 a b)
       SLt  => if a < b then "1" else "0"
       SEq  => if a == b then "1" else "0"

evalUnsigned : (w : Nat) -> UnsignedOp -> Integer -> Integer -> String
evalUnsigned w op a0 b0 =
  let a = wrapU w a0
      b = wrapU w b0
      bNz = if b == 0 then 1 else b
  in case op of
       UAdd => show (wrapU w (a + b))
       USub => show (wrapU w (a - b))
       UMul => show (wrapU w (a * b))
       UDiv => show (div a bNz)
       UMod => show (mod a bNz)
       UAnd => show (bitBinU (\x, y => x && y) w a b)
       UOr  => show (bitBinU (\x, y => x || y) w a b)
       UXor => show (bitBinU (\x, y => x /= y) w a b)
       UShl => show (shiftLU w a b)
       UShr => show (shiftRU w a b)
       ULt        => if a < b then "1" else "0"
       UEq        => if a == b then "1" else "0"
       UAsInteger => show a ++ "," ++ show b

evalBig : BigOp -> Integer -> Integer -> String
evalBig op a b =
  let bNz = if b == 0 then 1 else b
  in case op of
       BAdd => show (a + b)
       BSub => show (a - b)
       BMul => show (a * b)
       BDiv => show (fst (euclidDivMod a bNz))
       BMod => show (snd (euclidDivMod a bNz))
       BLt  => if a < b then "1" else "0"
       BEq  => if a == b then "1" else "0"

evalNat : NatOp -> Nat -> Nat -> String
evalNat op a b = case op of
  NAdd => show (a + b)
  NSub => show (minus a b)
  NMul => show (a * b)
  NDiv => case b of Z => show a; S k => show (divNatNZ a (S k) ItIsSucc)
  NMod => case b of Z => "0";    S k => show (modNatNZ a (S k) ItIsSucc)
  NCmp => case compare a b of LT => "LT"; EQ => "EQ"; GT => "GT"

||| Exact model of dyadic `Double` arithmetic where inputs are `a/4` and `b/4`
||| (exact binary64 numbers!). Outputs are exact integers (`* 16` scaled for
||| arithmetic ops, exact floor/ceil/trunc/cmp for unary/cmp ops).
evalDouble : DblOp -> Integer -> Integer -> String
evalDouble op a b = case op of
  -- (a/4 + b/4) * 16 = 4 * (a + b)
  DAdd   => show (4 * (a + b))
  DSub   => show (4 * (a - b))
  -- (a/4 * b/4) * 16 = a * b
  DMul   => show (a * b)
  -- ((a/4) / 2) * 16 = 2 * a
  DHalf  => show (2 * a)
  -- floor(a / 4) = Euclidean quotient of a by 4
  DFloor => show (fst (euclidDivMod a 4))
  -- ceil(a / 4) = -floor(-a / 4)
  DCeil  => show (-(fst (euclidDivMod (-a) 4)))
  -- trunc(a / 4) toward zero
  DTrunc => show (if a >= 0 then div a 4 else -(div (-a) 4))
  DLt    => if a < b then "1" else "0"
  DEq    => if a == b then "1" else "0"

evalChar : Integer -> Integer -> String
evalChar a b =
  let sa = toUnicodeScalar a
      sb = toUnicodeScalar b
      lt = if sa < sb then "1" else "0"
      eq = if sa == sb then "1" else "0"
  in show sa ++ "," ++ show sb ++ "," ++ lt ++ "," ++ eq

cmpAtoms : List Utf8Atom -> List Utf8Atom -> Ordering
cmpAtoms [] [] = EQ
cmpAtoms [] (_ :: _) = LT
cmpAtoms (_ :: _) [] = GT
cmpAtoms (x :: xs) (y :: ys) =
  case compare (atomCodepoint x) (atomCodepoint y) of
    EQ  => cmpAtoms xs ys
    ord => ord

atomsToString : List Utf8Atom -> String
atomsToString = pack . map atomChar

atomsByteLen : List Utf8Atom -> Nat
atomsByteLen = foldl (\acc, a => acc + atomUtf8Bytes a) 0

evalStr : Bool -> StrOp -> List Utf8Atom -> List Utf8Atom -> String
evalStr badUtf8 op xs ys = case op of
  SLen => show (if badUtf8 then atomsByteLen xs else length xs)
  SByteLen => show (atomsByteLen xs)
  SAppend =>
    let zs = xs ++ ys
    in show (length zs) ++ ":" ++ show (atomsByteLen zs) ++ ":" ++ atomsToString zs
  SReverse =>
    let rs = reverse xs
    in show (length rs) ++ ":" ++ atomsToString rs
  SSubstr off len =>
    let sl = take len (drop off xs)
    in show (length sl) ++ ":" ++ atomsToString sl
  SIndex i => case xs of
    [] => "empty"
    (h :: _) =>
      let idx = modNatNZ i (S (length (drop 1 xs))) ItIsSucc
          ch  = fromMaybe h (getAtAtom idx xs)
      in show (atomCodepoint ch)
  SCons a =>
    let zs = a :: xs
    in show (length zs) ++ ":" ++ atomsToString zs
  SHeadTail => case xs of
    []        => "empty"
    (h :: tl) => show (atomCodepoint h) ++ ":" ++ atomsToString tl
  SCmp => case cmpAtoms xs ys of LT => "LT"; EQ => "EQ"; GT => "GT"
  where
    getAtAtom : Nat -> List Utf8Atom -> Maybe Utf8Atom
    getAtAtom _ [] = Nothing
    getAtAtom Z (z :: _) = Just z
    getAtAtom (S k) (_ :: zs) = getAtAtom k zs

evalPrimItem : (badArith : Bool) -> (badUtf8 : Bool) -> PrimItem -> String
evalPrimItem badA _    (ItemInt op a b)     = evalSigned64 badA op a b
evalPrimItem badA _    (ItemInt64 op a b)   = evalSigned64 badA op a b
evalPrimItem _    _    (ItemBits8 op a b)   = evalUnsigned 8  op a b
evalPrimItem _    _    (ItemBits32 op a b)  = evalUnsigned 32 op a b
evalPrimItem _    _    (ItemBits64 op a b)  = evalUnsigned 64 op a b
evalPrimItem _    _    (ItemInteger op a b) = evalBig op a b
evalPrimItem _    _    (ItemNat op a b)     = evalNat op a b
evalPrimItem _    _    (ItemDouble op a b)  = evalDouble op a b
evalPrimItem _    _    (ItemChar a b)       = evalChar a b
evalPrimItem _    badU (ItemString op a b)  = evalStr badU op a b

renderPrimModel : Bool -> Bool -> PrimProg -> String
renderPrimModel badA badU prog =
  fastUnlines (concat (go 0 prog.items))
  where
    go : Nat -> List PrimItem -> List (List String)
    go _ [] = []
    go i (it :: rest) =
      let ans = evalPrimItem badA badU it
      in ["C:" ++ show i ++ ":" ++ ans, "R:" ++ show i ++ ":" ++ ans] :: go (S i) rest

||| Exact stdout predicted by our pure model (asserting `C:i:v` == `R:i:v`).
public export
evalPrimProg : PrimProg -> String
evalPrimProg = renderPrimModel False False

||| Mutant model for Kill 1 (`wrong-model-arith`).
public export
evalPrimProgBadArith : PrimProg -> String
evalPrimProgBadArith = renderPrimModel True False

||| Mutant model for Kill 2 (`wrong-string-utf8-len`).
public export
evalPrimProgBadUtf8Len : PrimProg -> String
evalPrimProgBadUtf8Len = renderPrimModel False True

||| Exact stdin lines fed to the runtime-driven side of a `PrimProg`.
public export
primProgStdin : PrimProg -> String
primProgStdin prog = fastUnlines (concatMap itemInputs prog.items)
  where
    itemInputs : PrimItem -> List String
    itemInputs (ItemInt _ a b)     = [show (wrapS 64 a), show (wrapS 64 b)]
    itemInputs (ItemInt64 _ a b)   = [show (wrapS 64 a), show (wrapS 64 b)]
    itemInputs (ItemBits8 _ a b)   = [show (wrapU 8 a), show (wrapU 8 b)]
    itemInputs (ItemBits32 _ a b)  = [show (wrapU 32 a), show (wrapU 32 b)]
    itemInputs (ItemBits64 _ a b)  = [show (wrapU 64 a), show (wrapU 64 b)]
    itemInputs (ItemInteger _ a b) = [show a, show b]
    itemInputs (ItemNat _ a b)     = [show a, show b]
    itemInputs (ItemDouble _ a b)  = [show a, show b]
    itemInputs (ItemChar a b)      = [show a, show b]
    itemInputs (ItemString _ a b)  = [atomsToString a, atomsToString b]

------------------------------------------------------------------------------
-- 2. Pure Exact Model for `AdtProg` (ADTs, Wide Records, Closures, TRMC, Reuse)
------------------------------------------------------------------------------

evalTreeModel : Int -> TreeSpec -> (Int, String)
evalTreeModel seed (TLeaf v k) =
  let x = v + seed
  in (x, "L" ++ show k ++ ":" ++ show x)
evalTreeModel seed (TUnary k t) =
  let (s, str) = evalTreeModel seed t
  in (s + cast k, "U" ++ show k ++ "(" ++ str ++ ")")
evalTreeModel seed (TBranch v k l r) =
  let (sl, strL) = evalTreeModel seed l
      (sr, strR) = evalTreeModel seed r
  in (v + sl + sr, "B" ++ show k ++ "[" ++ strL ++ "|" ++ strR ++ "]")

mapTreeModel : Int -> TreeSpec -> TreeSpec
mapTreeModel d (TLeaf v k)       = TLeaf (v + d) k
mapTreeModel d (TUnary k t)      = TUnary k (mapTreeModel d t)
mapTreeModel d (TBranch v k l r) = TBranch (v + d) k (mapTreeModel d l) (mapTreeModel d r)

mirrorTreeModel : TreeSpec -> TreeSpec
mirrorTreeModel (TLeaf v k)       = TLeaf v k
mirrorTreeModel (TUnary k t)      = TUnary k (mirrorTreeModel t)
mirrorTreeModel (TBranch v k l r) = TBranch v k (mirrorTreeModel r) (mirrorTreeModel l)

evalAdtScene : Bool -> Int -> AdtScene -> String
evalAdtScene badClo seed (SceneSumTree t delta) =
  let (s1, str1) = evalTreeModel seed t
      mapped     = mapTreeModel delta t
      mirrored   = mirrorTreeModel mapped
      (s2, str2) = evalTreeModel seed mirrored
  in "tree:" ++ show s1 ++ ":" ++ show s2 ++ ":" ++ str1 ++ ":" ++ str2
evalAdtScene _ seed (SceneWideRec a b c flag) =
  let f0 = a + seed
      f1 = "w" ++ show f0
      f2 = b * 3 + seed
      f3 = [a, b, c]
      f4 = c - seed
      f5 = "t" ++ show c ++ "_" ++ show seed
      f6 = a + b + c
      -- Record update on fields f1, f4, f5
      f1' = f1 ++ "!"
      f4' = f4 + 7
      f5' = f5 ++ "+"
      chosen = if flag
                 then f0 + f2 + f4' + f6 + cast (length f3)
                 else f0 + f2 + f4 + f6
      chosenStr = if flag then f1' ++ "/" ++ f5' else f1 ++ "/" ++ f5
  in "wrec:" ++ show chosen ++ ":" ++ chosenStr
evalAdtScene badClo seed (SceneClosure a b calls) =
  let tag = "c" ++ show (a + seed) ++ ":" ++ show b
      callAt : Nat -> String
      callAt i =
        let res = (a + seed) + b * cast i + (if badClo then 1 else 0)
        in tag ++ "=" ++ show res
      outs = case calls of
        Z   => ["unused:" ++ show (a + seed)]
        S k => map callAt [1 .. S k]
  in "clo:" ++ fastConcat (intersperse "," outs)
evalAdtScene _ seed (SceneTRMCList xs delta doFilter) =
  let xs1 = map (\x => x + seed) xs
      mapped = map (\x => (x + delta, "m" ++ show (x + delta))) xs1
      filtered = if doFilter
                   then filter (\(v, _) => mod v 2 == 0) mapped
                   else mapped
      revd = reverse filtered
      totalVal = foldl (\acc, (v, _) => acc + v) 0 revd
      txt = fastConcat (intersperse "|" (map snd revd))
  in "list:" ++ show (length revd) ++ ":" ++ show totalVal ++ ":" ++ txt
evalAdtScene _ seed (SceneSharedUnique xs a b) =
  -- Shared list: bump head on one branch while keeping original intact!
  let base = map (\x => x + seed) xs
      origSum = foldl (+) 0 base
      updShared = map (\x => x + a) base
      shSum = foldl (+) 0 updShared
      -- Unique chain: transformed once (eligible for FBIP reuse)
      uniq1 = map (\x => x * 2 + b) (map (\x => x + seed) xs)
      uniqSum = foldl (+) 0 uniq1
  in "reuse:" ++ show origSum ++ ":" ++ show shSum ++ ":" ++ show uniqSum

public export
evalAdtProg : AdtProg -> String
evalAdtProg p = fastUnlines (map (evalAdtScene False p.seedInput) p.scenes)

||| Mutant model for Kill 3 (`wrong-adt-closure`).
public export
evalAdtProgBadClosure : AdtProg -> String
evalAdtProgBadClosure p = fastUnlines (map (evalAdtScene True p.seedInput) p.scenes)

------------------------------------------------------------------------------
-- 3. Pure Exact Model for `STProg` (`Linear.ST` State Machine Simulator)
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
  bsA    : SS.SortedSet Nat
  bsB    : SS.SortedSet Nat

setAtList : Nat -> a -> List a -> List a
setAtList _     _ []        = []
setAtList Z     v (_ :: xs) = v :: xs
setAtList (S k) v (x :: xs) = x :: setAtList k v xs

getAtList : Nat -> List a -> Maybe a
getAtList _     []        = Nothing
getAtList Z     (x :: _)  = Just x
getAtList (S k) (_ :: xs) = getAtList k xs

initSTModel : STProg -> STModelState
initSTModel p = MkSTModelState
  p.seedInput
  (replicate p.arrLen 0)
  (replicate p.arrLen ("init" ++ show p.seedInput))
  []
  []
  SM.empty
  SM.empty
  SS.empty
  SS.empty

stepSTModel : Bool -> STProg -> STModelState -> STCmd -> (STModelState, Maybe String)
stepSTModel badArr p st cmd = case cmd of
  CmdRefWrite v => ({ refInt := v + p.seedInput } st, Nothing)
  CmdRefMod d   => ({ refInt $= (+ d) } st, Nothing)
  CmdRefRead    => (st, Just ("ref=" ++ show st.refInt))
  CmdArrWrite i v =>
    if badArr then (st, Nothing)
    else if i < p.arrLen
      then ({ arrInt $= setAtList i (v + p.seedInput) } st, Nothing)
      else (st, Nothing)
  CmdArrMod i d =>
    if badArr then (st, Nothing)
    else case getAtList i st.arrInt of
      Nothing => (st, Nothing)
      Just cur => ({ arrInt $= setAtList i (cur + d) } st, Nothing)
  CmdArrSwap i j =>
    if badArr then (st, Nothing)
    else case (getAtList i st.arrInt, getAtList j st.arrInt) of
      (Just a, Just b) => ({ arrInt $= (setAtList j a . setAtList i b) } st, Nothing)
      _                => (st, Nothing)
  CmdArrRead i =>
    (st, Just ("arr[" ++ show i ++ "]=" ++ maybe "none" show (getAtList i st.arrInt)))
  CmdArrStrWr i v =>
    if i < p.arrLen
      then ({ arrStr $= setAtList i ("s" ++ show (v + p.seedInput)) } st, Nothing)
      else (st, Nothing)
  CmdArrStrRd i =>
    (st, Just ("sarr[" ++ show i ++ "]=" ++ fromMaybe "none" (getAtList i st.arrStr)))
  CmdVecPush v =>
    let idx = length st.vecInt
    in ({ vecInt $= (++ [v + p.seedInput]) } st, Just ("vpush=" ++ show idx))
  CmdVecPop => case reverse st.vecInt of
    []        => (st, Just "vpop=none")
    (h :: tl) => ({ vecInt := reverse tl } st, Just ("vpop=" ++ show h))
  CmdVecWrite i v =>
    if i < length st.vecInt
      then ({ vecInt $= setAtList i (v + p.seedInput) } st, Nothing)
      else (st, Nothing)
  CmdVecRead i =>
    (st, Just ("vec[" ++ show i ++ "]=" ++ maybe "none" show (getAtList i st.vecInt)))
  CmdVecClear =>
    ({ vecInt := [] } st, Just "vclr")
  CmdVecStrPush v =>
    let idx = length st.vecStr
    in ({ vecStr $= (++ ["vs" ++ show (v + p.seedInput)]) } st, Just ("svpush=" ++ show idx))
  CmdVecStrPop => case reverse st.vecStr of
    []        => (st, Just "svpop=none")
    (h :: tl) => ({ vecStr := reverse tl } st, Just ("svpop=" ++ h))
  CmdTblInsert k v =>
    ({ tblInt $= SM.insert k (v + p.seedInput) } st, Nothing)
  CmdTblDelete k =>
    ({ tblInt $= SM.delete k } st, Nothing)
  CmdTblLookup k =>
    (st, Just ("tbl[" ++ show k ++ "]=" ++ maybe "none" show (SM.lookup k st.tblInt)))
  CmdTblMod k mv =>
    let tbl' = case mv of
          Nothing => SM.delete k st.tblInt
          Just d  => case SM.lookup k st.tblInt of
                       Nothing  => SM.insert k (d + p.seedInput) st.tblInt
                       Just cur => SM.insert k (cur + d) st.tblInt
    in ({ tblInt := tbl' } st, Nothing)
  CmdTblClear =>
    ({ tblInt := SM.empty } st, Just "tclr")
  CmdTblStrIns k v =>
    ({ tblStr $= SM.insert k ("ts" ++ show (v + p.seedInput)) } st, Nothing)
  CmdTblStrDel k =>
    ({ tblStr $= SM.delete k } st, Nothing)
  CmdBsSet isB bit =>
    if bit < p.bsBits
      then if isB then ({ bsB $= SS.insert bit } st, Nothing)
                  else ({ bsA $= SS.insert bit } st, Nothing)
      else (st, Nothing)
  CmdBsClear isB bit =>
    if bit < p.bsBits
      then if isB then ({ bsB $= SS.delete bit } st, Nothing)
                  else ({ bsA $= SS.delete bit } st, Nothing)
      else (st, Nothing)
  CmdBsTest isB bit =>
    let hit = bit < p.bsBits && SS.contains bit (if isB then st.bsB else st.bsA)
    in (st, Just ("btst=" ++ (if hit then "1" else "0")))
  CmdBsUnion =>
    let merged = SS.union st.bsA st.bsB
        changed = length (Prelude.toList merged) /= length (Prelude.toList st.bsA)
    in ({ bsA := merged } st, Just ("bunion=" ++ (if changed then "1" else "0") ++ ":" ++ show (length (Prelude.toList merged))))
  CmdBsIntersect =>
    let inter = SS.intersection st.bsA st.bsB
        cnt = length (Prelude.toList inter)
    in ({ bsA := inter } st, Just ("binter=" ++ show cnt ++ ":" ++ (if cnt == 0 then "1" else "0")))

runSTModel : Bool -> STProg -> String
runSTModel badArr p =
  let (stEnd, revLogs) = foldl step (initSTModel p, []) p.cmds
      logs = reverse revLogs
      arrSnap = "final-arr:" ++ fastConcat (intersperse "," (map show stEnd.arrInt))
      sarrSnap = "final-sarr:" ++ fastConcat (intersperse "," stEnd.arrStr)
      vecSnap  = "final-vec:" ++ fastConcat (intersperse "," (map show stEnd.vecInt))
      svecSnap = "final-svec:" ++ fastConcat (intersperse "," stEnd.vecStr)
      tblSnap  = "final-tbl:" ++ fastConcat (intersperse "," (map (\(k, v) => show k ++ "=" ++ show v) (SM.toList stEnd.tblInt)))
      stblSnap = "final-stbl:" ++ fastConcat (intersperse "," (map (\(k, v) => show k ++ "=" ++ v) (SM.toList stEnd.tblStr)))
      bsSnap   = "final-bs:" ++ fastConcat (intersperse "," (map show (Prelude.toList stEnd.bsA)))
  in fastUnlines (logs ++ [arrSnap, sarrSnap, vecSnap, svecSnap, tblSnap, stblSnap, bsSnap])
  where
    step : (STModelState, List String) -> STCmd -> (STModelState, List String)
    step (s, acc) c =
      let (s1, mLog) = stepSTModel badArr p s c
      in (s1, maybe acc (:: acc) mLog)

public export
evalSTProg : STProg -> String
evalSTProg = runSTModel False

||| Mutant model for Kill 4 (`wrong-starray-update`).
public export
evalSTProgBadArray : STProg -> String
evalSTProgBadArray = runSTModel True
