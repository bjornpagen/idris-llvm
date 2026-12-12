-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
||| Size-change termination checking for Idris 2 definitions.
|||
||| Mathematical criterion (Lee, Jones, Ben-Amram, POPL 2001):
|||   A call graph G = (V, E) labels each call edge e : f -> g with a matrix M_e
|||   over the semiring ({Unknown < Same < Smaller}, max, ·), where M_e[i, j]
|||   records how callee argument y_i relates to caller argument x_j:
|||     Smaller  if y_i <  x_j
|||     Same     if y_i <= x_j
|||     Unknown  otherwise.
|||   Diagrammatic composition of a : f -> g followed by b : g -> h is
|||     (a ; b)[i, k] = max_j (b[i, j] · a[j, k])   (i.e. matrix product M_b · M_a).
|||   Let S = { (f, g, M_pi) | pi is a non-empty directed walk f ->* g in G } be
|||   the transitive closure of E under (;). Then G satisfies the size-change
|||   termination (SCT) principle iff:
|||     For every idempotent self-loop (f, f, M) in S (M ; M = M),
|||     there exists an argument position i with M[i, i] = Smaller.
|||
||| Exactness of every optimization separating execution from the criterion:
|||   1. Tarjan SCC partitioning (`components`): Every closed walk f ->* f stays
|||      inside SCC(f), and a singleton SCC without a self-loop has no non-empty
|||      closed walks. Dropping inter-SCC edges and loopless singletons leaves
|||      the set of closed walks — and hence every idempotent in S — identical.
|||   2. Cyclic idempotent check (`roundTrip`): Every closed walk g in S_{f,f}
|||      generates a finite cyclic subsemigroup <g> containing a unique
|||      idempotent g^k (k >= 1, met strictly before the first repeated power).
|||      Testing g^k immediately witnesses failure when g^k has no decreasing
|||      diagonal; when g^k decreases, g is still kept and extended normally.
|||   3. Dominance antichain pruning (`anyWeaker`, `dropCovered`): Under the
|||      entrywise information order A <= B (Unknown < Same < Smaller),
|||      composition is monotone (A1 <= A2 /\ B1 <= B2 => A1;B1 <= A2;B2) and
|||      cyclic idempotents are monotone (if A^a, B^b are idempotent, then
|||      A^a = A^(ab) <= B^(ab) = B^b). Thus whenever a walk w : f ->* h is
|||      covered by an already-kept walk e <= w, every completion w;u is covered
|||      by e;u, which is strictly harder to terminate. By induction on walk
|||      length, if `search` finishes without returning `Endless`, every closed
|||      walk pi : f ->* f is covered by some kept g <= M_pi whose cyclic
|||      idempotent decreases — so M_pi cannot be a non-decreasing idempotent.
|||      Conversely, `Endless` is returned only on a real composed closed walk p
|||      satisfying `isIdempotentGraph w p && not (decreasesGraph w p)`.
|||   4. Shared `CallPath` and `settle`: `CallPath` shares walk prefixes as a
|||      binary tree and flattens to `CallSeq` only when reporting failure.
|||      `settle` marks visited functions `IsTerminating` only when every
|||      transitive reference and call dependency is already terminating,
|||      primitive, or itself settled in this check.
module Core.Termination.SizeChange

import Array

import Core.Context.Log
import Core.Termination.References

import Libraries.Data.List.Finite
import Libraries.Data.NameMap
import Libraries.Data.SparseMatrix

import Control.WellFounded

import Data.Fin
import Data.List
import Data.List.Elem
import Data.List1
import Data.Nat
import Data.So
import Data.SortedMap
import Data.Vect

import Decidable.Equality

import Linear.Notation

%default covering

------------------------------------------------------------------------
-- 1. Public types and shared call paths
------------------------------------------------------------------------

||| A change in (g y₀ ⋯ yₙ) with respect to (f x₀ ⋯ xₙ): row `i` is callee
||| argument `yᵢ`, column `j` is caller argument `xⱼ`.
Change : Type
Change = Libraries.Data.SparseMatrix.Matrix SizeChange

||| A call sequence listing each call's source location and callee name.
public export
CallSeq : Type
CallSeq = List (FC, Name)

||| Structure-shared path of a walk: one call, or two walks joined. Flattened
||| to `CallSeq` only when reporting an endless loop.
export
data CallPath = Call FC Name | Then CallPath CallPath

||| The calls of a path, in order.
export total
callSeq : CallPath -> CallSeq
callSeq p = go p []
  where
    go : CallPath -> CallSeq -> CallSeq
    go (Call l g) seq = (l, g) :: seq
    go (Then p1 p2) seq = go p1 (go p2 seq)

||| Verdict for the loops through a function: every idempotent loop decreases
||| some argument, or `Endless` exhibits an idempotent non-decreasing loop.
public export
data Loops = Decreasing | Endless CallPath

||| Deduplicated reachable unchecked calls `(caller, callee, matrix) -> FC`.
Work : Type
Work = SortedMap (Name, Name, Change) FC

------------------------------------------------------------------------
-- Dense indexing helpers (shared by Tarjan SCC, search, and settling)
------------------------------------------------------------------------

total
finAt : {n : Nat} -> (done, left : Nat) -> (0 _ : done + S left = n) -> Fin n
finAt done left fits =
  let 0 next = trans (plusSuccRightSucc done left) fits in
  natToFinLT done {prf = replace {p = LTE (S done)} next (lteAddRight (S done))}

||| Map `keyOf x` for each element of `xs` to its first dense `Fin (length xs)`.
total
indexBy : (a -> Name) -> (xs : List a) -> NameMap (Fin (length xs))
indexBy keyOf xs = go 0 xs Refl empty
  where
    go : (done : Nat) -> (ys : List a) -> (0 _ : done + length ys = length xs) ->
         NameMap (Fin (length xs)) -> NameMap (Fin (length xs))
    go _ [] _ acc = acc
    go done (y :: ys) fits acc =
      let 0 next = trans (plusSuccRightSucc done (length ys)) fits
          k = keyOf y
          acc' = case lookup k acc of
                   Just _ => acc
                   Nothing => insert k (finAt done (length ys) fits) acc
      in go (S done) ys next acc'

total
dropLArray : (1 _ : LArray s a) -> b -> !* b
dropLArray arr res = let MkBang _ = LArray.freeze arr in MkBang res

------------------------------------------------------------------------
-- 2. Bit-parallel size-change matrices & exact criterion predicates
------------------------------------------------------------------------

%inline bAnd : Bits64 -> Bits64 -> Bits64
bAnd = prim__and_Bits64

%inline bOr : Bits64 -> Bits64 -> Bits64
bOr = prim__or_Bits64

%inline bXor : Bits64 -> Bits64 -> Bits64
bXor = prim__xor_Bits64

%inline bLsb : Bits64 -> Bits64
bLsb x = prim__and_Bits64 x (prim__sub_Bits64 0 x)

||| One 64-column slice of a size-change row:
|||   bit `j` of `le` is 1 iff `y_i <= x_j` (`Same` or `Smaller`)
|||   bit `j` of `lt` is 1 iff `y_i <  x_j` (`Smaller`)
||| Invariant: `(lt .&. complement le) == 0`.
record BitRow where
  constructor MkBitRow
  le : Bits64
  lt : Bits64

bitZero : BitRow
bitZero = MkBitRow 0 0

||| Exact entrywise information order `a <= b` (`Unknown < Same < Smaller`) on
||| one 64-column row slice, avoiding 64-bit all-ones complements.
%inline total
weakerBitRow : BitRow -> BitRow -> Bool
weakerBitRow a b = bAnd a.le b.le == a.le && bAnd a.lt b.lt == a.lt

||| Trailing zero count of a single-bit power of two `lsb = rem & (0 - rem)`
||| via 64-bit De Bruijn multiplication.
total
ctz64 : Bits64 -> Nat
ctz64 lsb = case prim__shr_Bits64 (prim__mul_Bits64 lsb 0x03f79d71b4cb0a89) 58 of
  0  => 0 ; 1  => 1 ; 2  => 48; 3  => 2 ; 4  => 57; 5  => 49; 6  => 28; 7  => 3
  8  => 61; 9  => 58; 10 => 50; 11 => 42; 12 => 38; 13 => 29; 14 => 17; 15 => 4
  16 => 62; 17 => 55; 18 => 59; 19 => 36; 20 => 53; 21 => 51; 22 => 43; 23 => 22
  24 => 45; 25 => 39; 26 => 33; 27 => 30; 28 => 24; 29 => 18; 30 => 12; 31 => 5
  32 => 63; 33 => 47; 34 => 56; 35 => 27; 36 => 60; 37 => 41; 38 => 37; 39 => 16
  40 => 54; 41 => 35; 42 => 52; 43 => 21; 44 => 44; 45 => 32; 46 => 23; 47 => 11
  48 => 46; 49 => 26; 50 => 40; 51 => 15; 52 => 34; 53 => 20; 54 => 31; 55 => 10
  56 => 25; 57 => 14; 58 => 19; 59 => 9 ; 60 => 13; 61 => 8 ; 62 => 7 ; 63 => 6
  _  => 0

||| Flat array of `len` 64-column `BitRow`s: `len = n` for `n <= 64`,
||| and `len = n * w` (`w = ceil(n / 64)` words per row) for `n > 64`.
BitGraph : Nat -> Type
BitGraph len = Array.Core.Vector len BitRow

||| Parsed matrix width: `Narrow n` (`n <= 64`) or `Wide n w` (`n > 64`).
data Width : Nat -> Type where
  Narrow : (n : Nat) -> Width n
  Wide   : (n, w : Nat) -> Width (n * w)

total
wordsFor : Nat -> Nat
wordsFor Z = 1
wordsFor (S k) = S (cast (prim__shr_Bits64 (cast k) 6))

total
weakerBitGraph : (len : Nat) -> BitGraph len -> BitGraph len -> Bool
weakerBitGraph len a b = go 0 len Refl
  where
    go : (done, left : Nat) -> (0 _ : done + left = len) -> Bool
    go _ Z _ = True
    go done (S left) fits =
      let 0 next = trans (plusSuccRightSucc done left) fits
          i = finAt done left fits
      in weakerBitRow (index1 a i) (index1 b i) && go (S done) left next

total
sameBitGraph : (len : Nat) -> BitGraph len -> BitGraph len -> Bool
sameBitGraph len a b = go 0 len Refl
  where
    go : (done, left : Nat) -> (0 _ : done + left = len) -> Bool
    go _ Z _ = True
    go done (S left) fits =
      let 0 next = trans (plusSuccRightSucc done left) fits
          i = finAt done left fits
          ra = index1 a i
          rb = index1 b i
      in ra.le == rb.le && ra.lt == rb.lt && go (S done) left next

||| Exact SCT diagonal test: does `g[i, i] == Smaller` for some `i < n`?
total
decreasesGraph : {len : Nat} -> Width len -> BitGraph len -> Bool
decreasesGraph (Narrow n) g = goNarrow 0 n Refl
  where
    goNarrow : (done, left : Nat) -> (0 _ : done + left = n) -> Bool
    goNarrow _ Z _ = False
    goNarrow done (S left) fits =
      let 0 next = trans (plusSuccRightSucc done left) fits
          i = finAt done left fits
      in bAnd (index1 g i).lt (prim__shl_Bits64 1 (cast done)) /= 0
         || goNarrow (S done) left next
decreasesGraph (Wide n w) g = goWide 0 0 0 n
  where
    goWide : Nat -> Nat -> Nat -> Nat -> Bool
    goWide _ _ _ Z = False
    goWide rowBase wordOff bitOff (S left) =
      let hit = case Array.checkIndex (n * w) (rowBase + wordOff) of
                  Just idx => bAnd (index1 g idx).lt (prim__shl_Bits64 1 (cast bitOff)) /= 0
                  Nothing  => False
      in hit || (if bitOff == 63
                   then goWide (rowBase + w) (S wordOff) 0 left
                   else goWide (rowBase + w) wordOff (S bitOff) left)

||| Compose one `n <= 64` row `bc[i]` against `ab` by scanning set bits of
||| `bc[i].le` via `ctz64`. Because `r.lt ⊆ r.le`, a strict step promotes
||| `r.le` directly into `accLt`.
total
composeRowBit : {n : Nat} -> BitGraph n -> Bits64 -> Bits64 -> Nat -> Bits64 -> Bits64 -> BitRow
composeRowBit _ _ _ Z accLe accLt = MkBitRow accLe accLt
composeRowBit ab rem ltMask (S left) accLe accLt =
  let lsb = bLsb rem
      rem' = bXor rem lsb
      j = ctz64 lsb
  in case choose (j < n) of
       Right _ => if rem' == 0 then MkBitRow accLe accLt else composeRowBit ab rem' ltMask left accLe accLt
       Left below =>
         let r = index1 ab (natToFinLt j @{below})
             accLe' = bOr accLe r.le
             accLt' = if bAnd ltMask lsb /= 0 then bOr accLt r.le else bOr accLt r.lt
         in if rem' == 0 then MkBitRow accLe' accLt' else composeRowBit ab rem' ltMask left accLe' accLt'

total
composeRowStart : {n : Nat} -> BitGraph n -> BitRow -> BitRow
composeRowStart _ (MkBitRow 0 _) = bitZero
composeRowStart ab (MkBitRow rem ltMask) =
  let lsb = bLsb rem
      rem' = bXor rem lsb
      j = ctz64 lsb
  in case choose (j < n) of
       Right _ => if rem' == 0 then bitZero else composeRowBit ab rem' ltMask n 0 0
       Left below =>
         let r = index1 ab (natToFinLt j @{below})
             strict = bAnd ltMask lsb /= 0
         in if rem' == 0
              then if strict then MkBitRow r.le r.le else r
              else composeRowBit ab rem' ltMask n r.le (if strict then r.le else r.lt)

total
composeWideGraph : (n, w : Nat) -> BitGraph (n * w) -> BitGraph (n * w) -> BitGraph (n * w)
composeWideGraph n w ab bc =
  unrestricted (LArray.withArray [<n * w] bitZero (\arr => LArray.freeze (fillRows 0 n arr)))
  where
    orWords : Nat -> Nat -> Bool -> Nat -> Nat -> (1 _ : LArray [<n * w] BitRow) -> LArray [<n * w] BitRow
    orWords _ _ _ _ Z arr = arr
    orWords dstBase srcBase strict d (S left) arr =
      let arr1 = case (Array.checkIndex (n * w) (dstBase + d), Array.checkIndex (n * w) (srcBase + d)) of
                   (Just di, Just si) =>
                     let r = index1 ab si in
                     if r.le == 0
                       then arr
                       else LArray.modify1 arr di (\cur =>
                              MkBitRow (bOr cur.le r.le) (bOr cur.lt (if strict then r.le else r.lt)))
                   _ => arr
      in orWords dstBase srcBase strict (S d) left arr1

    scanBits : Nat -> Nat -> Bits64 -> Bits64 -> Nat ->
               (1 _ : LArray [<n * w] BitRow) -> LArray [<n * w] BitRow
    scanBits _ _ _ _ Z arr = arr
    scanBits dstBase colBase rem ltMask (S left) arr =
      if rem == 0 then arr
      else
        let lsb = bLsb rem
            rem' = bXor rem lsb
            j = colBase + ctz64 lsb
            strict = bAnd ltMask lsb /= 0
            arr1 = if j < n then orWords dstBase (j * w) strict 0 w arr else arr
        in scanBits dstBase colBase rem' ltMask left arr1

    fillWords : Nat -> Nat -> Nat -> (1 _ : LArray [<n * w] BitRow) -> LArray [<n * w] BitRow
    fillWords _ _ Z arr = arr
    fillWords rowBase c (S left) arr =
      let arr1 = case Array.checkIndex (n * w) (rowBase + c) of
                   Just bi =>
                     let bcWord = index1 bc bi in
                     if bcWord.le == 0 then arr else scanBits rowBase (c * 64) bcWord.le bcWord.lt 64 arr
                   Nothing => arr
      in fillWords rowBase (S c) left arr1

    fillRows : Nat -> Nat -> (1 _ : LArray [<n * w] BitRow) -> LArray [<n * w] BitRow
    fillRows _ Z arr = arr
    fillRows rowBase (S left) arr = fillRows (rowBase + w) left (fillWords rowBase 0 w arr)

||| Exact diagrammatic composition `ab ; bc` (`M_bc · M_ab`).
total
composeGraph : {len : Nat} -> Width len -> BitGraph len -> BitGraph len -> BitGraph len
composeGraph (Narrow n) ab bc =
  unrestricted (LArray.withArray [<n] bitZero (\arr => LArray.freeze (fill 0 n Refl arr)))
  where
    fill : (done, left : Nat) -> (0 _ : done + left = n) ->
           (1 _ : LArray [<n] BitRow) -> LArray [<n] BitRow
    fill _ Z _ arr = arr
    fill done (S left) fits arr =
      let 0 next = trans (plusSuccRightSucc done left) fits
          i = finAt done left fits
      in fill (S done) left next (LArray.write1 arr i (composeRowStart ab (index1 bc i)))
composeGraph (Wide n w) ab bc = composeWideGraph n w ab bc

||| Exact SCT idempotence test `g ; g == g`, checking row-by-row with zero
||| allocation for `n <= 64`.
total
isIdempotentGraph : {len : Nat} -> Width len -> BitGraph len -> Bool
isIdempotentGraph (Narrow n) g = go 0 n Refl
  where
    go : (done, left : Nat) -> (0 _ : done + left = n) -> Bool
    go _ Z _ = True
    go done (S left) fits =
      let 0 next = trans (plusSuccRightSucc done left) fits
          i = finAt done left fits
          row = index1 g i
          sq = composeRowStart g row
      in sq.le == row.le && sq.lt == row.lt && go (S done) left next
isIdempotentGraph (Wide n w) g = sameBitGraph (n * w) (composeWideGraph n w g g) g

total
graphOfChange : {len : Nat} -> Width len -> Change -> BitGraph len
graphOfChange (Narrow n) ch =
  unrestricted (LArray.withArray [<n] bitZero (\arr => LArray.freeze (fill ch arr)))
  where
    addBit : BitRow -> (Nat, SizeChange) -> BitRow
    addBit r (j, sc) =
      if j < n then
        let mask = prim__shl_Bits64 1 (cast j) in
        case sc of
          Smaller => MkBitRow (bOr r.le mask) (bOr r.lt mask)
          Same    => MkBitRow (bOr r.le mask) r.lt
          Unknown => r
      else r

    fill : Change -> (1 _ : LArray [<n] BitRow) -> LArray [<n] BitRow
    fill [] arr = arr
    fill ((i, e ::: es) :: rows) arr =
      case Array.checkIndex n i of
        Nothing => fill rows arr
        Just ri => fill rows (LArray.write1 arr ri (foldl addBit (addBit bitZero e) es))
graphOfChange (Wide n w) ch =
  unrestricted (LArray.withArray [<n * w] bitZero (\arr => LArray.freeze (fillRows ch arr)))
  where
    addWideEntry : Nat -> (Nat, SizeChange) ->
                   (1 _ : LArray [<n * w] BitRow) -> LArray [<n * w] BitRow
    addWideEntry rowBase (j, sc) arr =
      if j < n then
        let jBits : Bits64 = cast j
            c : Nat = cast (prim__shr_Bits64 jBits 6)
            mask = prim__shl_Bits64 1 (bAnd jBits 63)
        in case Array.checkIndex (n * w) (rowBase + c) of
             Nothing => arr
             Just slot =>
               case sc of
                 Smaller => LArray.modify1 arr slot (\r => MkBitRow (bOr r.le mask) (bOr r.lt mask))
                 Same    => LArray.modify1 arr slot (\r => MkBitRow (bOr r.le mask) r.lt)
                 Unknown => arr
      else arr

    fillRow : Nat -> List (Nat, SizeChange) ->
              (1 _ : LArray [<n * w] BitRow) -> LArray [<n * w] BitRow
    fillRow _ [] arr = arr
    fillRow rowBase (e :: es) arr = fillRow rowBase es (addWideEntry rowBase e arr)

    fillRows : Change -> (1 _ : LArray [<n * w] BitRow) -> LArray [<n * w] BitRow
    fillRows [] arr = arr
    fillRows ((i, e ::: es) :: rows) arr =
      if i < n
        then fillRows rows (fillRow (i * w) es (addWideEntry (i * w) e arr))
        else fillRows rows arr

------------------------------------------------------------------------
-- 3. Erased finiteness witness trie (`WordTrie`, `RowTrie`)
------------------------------------------------------------------------
-- `BWord` and `RowKey` live solely at quantity 0. One generic `Ins` outcome
-- and one generic `insertWord` drive both `RowTrie` (matrix rows) and `search`
-- (function-id + matrix pairs), supplying the erased `Not (Elem key seen)`
-- witness for `Accessible LT room` termination without `assert_total`.

data BWord : Nat -> Type where
  BZero : BWord k
  B0    : BWord k -> BWord (S k)
  B1    : BWord k -> BWord (S k)

total
0 bwordStep : Bool -> Bool -> BWord k -> BWord (S k)
bwordStep True _ _ = BZero
bwordStep False True w = B0 w
bwordStep False False w = B1 w

total
0 toBWord : (k : Nat) -> Bits64 -> BWord k
toBWord Z _ = BZero
toBWord (S k) w = bwordStep (w == 0) (bAnd w 1 == 0) (toBWord k (prim__shr_Bits64 w 1))

total
0 bwords : (k : Nat) -> List (BWord k)
bwords Z = [BZero]
bwords (S k) = let ws = bwords k in BZero :: map B0 ws ++ map B1 ws

total
0 bwordsComplete : {k : Nat} -> (x : BWord k) -> Elem x (bwords k)
bwordsComplete {k = Z} BZero = Here
bwordsComplete {k = S k} BZero = Here
bwordsComplete {k = S k} (B0 w) = There (elemAppendLeft (elemMap B0 (bwordsComplete w)))
bwordsComplete {k = S k} (B1 w) = There (elemAppendRight (elemMap B1 (bwordsComplete w)))

{k : Nat} -> Finite (BWord k) where
  values = bwords k
  complete = bwordsComplete

0 RowKey : (cap, len : Nat) -> Type
RowKey cap len = Vect len (BWord cap, BWord cap)

total
0 rowsFrom : {cap, len : Nat} -> (done, left : Nat) -> (0 _ : done + left = len) ->
             BitGraph len -> RowKey cap left
rowsFrom _ Z _ _ = []
rowsFrom done (S left) fits g =
  let 0 next = trans (plusSuccRightSucc done left) fits
      r = index1 g (finAt done left fits)
  in (toBWord cap r.le, toBWord cap r.lt) :: rowsFrom (S done) left next g

data Ins : {0 a, t : Type} -> (0 mem : a -> t -> Type) -> (0 x : a) -> t -> Type where
  Has : {0 a, t : Type} -> {0 mem : a -> t -> Type} -> {0 x : a} -> {0 tr : t} ->
        (0 prf : mem x tr) -> Ins mem x tr
  New : {0 a, t : Type} -> {0 mem : a -> t -> Type} -> {0 x : a} -> {0 tr : t} ->
        (0 absent : Not (mem x tr)) ->
        (trie : t) ->
        (0 added : mem x trie) ->
        (0 kept : (y : a) -> mem y tr -> mem y trie) ->
        Ins mem x tr

0 Covered : {0 a, t : Type} -> (0 mem : a -> t -> Type) -> List a -> t -> Type
Covered mem seen tr = (x : a) -> Elem x seen -> mem x tr

total
0 coveredStep : {0 a, t : Type} -> {0 mem : a -> t -> Type} ->
                (0 x : a) -> {0 tr, tr' : t} ->
                (0 added : mem x tr') ->
                (0 kept : (y : a) -> mem y tr -> mem y tr') ->
                {0 seen : List a} -> Covered mem seen tr ->
                Covered mem (x :: seen) tr'
coveredStep _ added _ _ _ Here = added
coveredStep _ _ kept cov y (There e) = kept y (cov y e)

data WordTrie : (0 k : Nat) -> Type -> Type where
  WEmpty : WordTrie k v
  WLeaf  : Bits64 -> v -> WordTrie k v
  WNode  : Maybe v -> WordTrie k v -> WordTrie k v -> WordTrie (S k) v

total
0 InW : {k : Nat} -> (b -> v -> Type) -> (BWord k, b) -> WordTrie k v -> Type
InW _ _ WEmpty = Void
InW mem (w, y) (WLeaf x val) = (w = toBWord k x, mem y val)
InW mem (BZero, y) (WNode mv _ _) = maybe Void (mem y) mv
InW mem (B0 w, y) (WNode _ l _) = InW mem (w, y) l
InW mem (B1 w, y) (WNode _ _ r) = InW mem (w, y) r

total
0 keepZero : {0 k : Nat} -> {0 b, v : Type} -> {0 mem : b -> v -> Type} ->
             {0 mv : Maybe v} -> {0 val : v} -> {0 l, r : WordTrie k v} ->
             (0 f : (y : b) -> maybe Void (mem y) mv -> mem y val) ->
             (p : (BWord (S k), b)) -> InW mem p (WNode mv l r) -> InW mem p (WNode (Just val) l r)
keepZero f (BZero, y) e = f y e
keepZero _ (B0 _, _) e = e
keepZero _ (B1 _, _) e = e

total
0 keepLeft : {0 k : Nat} -> {0 b, v : Type} -> {0 mem : b -> v -> Type} ->
             {0 mv : Maybe v} -> {0 l, l', r : WordTrie k v} ->
             (0 f : (p : (BWord k, b)) -> InW mem p l -> InW mem p l') ->
             (p : (BWord (S k), b)) -> InW mem p (WNode mv l r) -> InW mem p (WNode mv l' r)
keepLeft _ (BZero, _) e = e
keepLeft f (B0 w, y) e = f (w, y) e
keepLeft _ (B1 _, _) e = e

total
0 keepRight : {0 k : Nat} -> {0 b, v : Type} -> {0 mem : b -> v -> Type} ->
              {0 mv : Maybe v} -> {0 l, r, r' : WordTrie k v} ->
              (0 f : (p : (BWord k, b)) -> InW mem p r -> InW mem p r') ->
              (p : (BWord (S k), b)) -> InW mem p (WNode mv l r) -> InW mem p (WNode mv l r')
keepRight _ (BZero, _) e = e
keepRight _ (B0 _, _) e = e
keepRight f (B1 w, y) e = f (w, y) e

total
0 leafEqZero : {0 k : Nat} -> {0 x : Bits64} -> (0 _ : (x == 0) = True) -> BZero = toBWord (S k) x
leafEqZero eq0 = rewrite eq0 in Refl

total
0 leafEqLeft : {0 k : Nat} -> {0 x : Bits64} -> (0 _ : (x == 0) = False) -> (0 _ : (bAnd x 1 == 0) = True) ->
               B0 (toBWord k (prim__shr_Bits64 x 1)) = toBWord (S k) x
leafEqLeft eq0 eqb = rewrite eq0 in rewrite eqb in Refl

total
0 leafEqRight : {0 k : Nat} -> {0 x : Bits64} -> (0 _ : (x == 0) = False) -> (0 _ : (bAnd x 1 == 0) = False) ->
                B1 (toBWord k (prim__shr_Bits64 x 1)) = toBWord (S k) x
leafEqRight eq0 eqb = rewrite eq0 in rewrite eqb in Refl

data SplitLeaf : (0 k : Nat) -> (0 x : Bits64) -> (0 val : v) -> Type where
  MkSplit : {0 k : Nat} -> {0 v : Type} -> {0 x : Bits64} -> {0 val : v} ->
            (mv : Maybe v) -> (l, r : WordTrie k v) ->
            (0 toNode : {0 b : Type} -> {0 mem : b -> v -> Type} -> (p : (BWord (S k), b)) ->
                        InW mem p (WLeaf x val) -> InW mem p (WNode mv l r)) ->
            (0 fromNode : {0 b : Type} -> {0 mem : b -> v -> Type} -> (p : (BWord (S k), b)) ->
                          InW mem p (WNode mv l r) -> InW mem p (WLeaf x val)) ->
            SplitLeaf k x val

total
expandLeaf : {k : Nat} -> (x : Bits64) -> (val : v) -> SplitLeaf k x val
expandLeaf x val with (x == 0) proof eq0
  _ | True = MkSplit (Just val) WEmpty WEmpty
               (\(_, _), (eq, pv) => rewrite trans eq (sym (leafEqZero eq0)) in pv)
               (\p, e => case p of
                  (BZero, _) => (leafEqZero eq0, e)
                  (B0 _, _)  => absurd e
                  (B1 _, _)  => absurd e)
  _ | False with (bAnd x 1 == 0) proof eqb
    _ | True = MkSplit Nothing (WLeaf (prim__shr_Bits64 x 1) val) WEmpty
                 (\(_, _), (eq, pv) => rewrite trans eq (sym (leafEqLeft eq0 eqb)) in (Refl, pv))
                 (\p, e => case p of
                    (BZero, _) => absurd e
                    (B0 _, _)  => let (eq', pv) = e in (trans (cong B0 eq') (leafEqLeft eq0 eqb), pv)
                    (B1 _, _)  => absurd e)
    _ | False = MkSplit Nothing WEmpty (WLeaf (prim__shr_Bits64 x 1) val)
                  (\(_, _), (eq, pv) => rewrite trans eq (sym (leafEqRight eq0 eqb)) in (Refl, pv))
                  (\p, e => case p of
                     (BZero, _) => absurd e
                     (B0 _, _)  => absurd e
                     (B1 _, _)  => let (eq', pv) = e in (trans (cong B1 eq') (leafEqRight eq0 eqb), pv))

mutual
  total
  insertWNode : {0 b, v : Type} -> {0 mem : b -> v -> Type} -> {0 y : b} ->
                (k : Nat) -> (x : Bits64) ->
                (fresh : v) -> (0 freshPrf : mem y fresh) ->
                (step : (val : v) -> Ins mem y val) ->
                (mv : Maybe v) -> (l, r : WordTrie k v) ->
                Ins (InW mem) (toBWord (S k) x, y) (WNode mv l r)
  insertWNode k x fresh freshPrf step mv l r with (x == 0)
    _ | True = case mv of
      Nothing => New id (WNode (Just fresh) l r) freshPrf (keepZero (\_, e => absurd e))
      Just sub => case step sub of
        Has prf => Has prf
        New absent sub' added kept => New absent (WNode (Just sub') l r) added (keepZero kept)
    _ | False with (bAnd x 1 == 0)
      _ | True = case insertWord k (prim__shr_Bits64 x 1) fresh freshPrf step l of
        Has prf => Has prf
        New absent l' added kept => New absent (WNode mv l' r) added (keepLeft kept)
      _ | False = case insertWord k (prim__shr_Bits64 x 1) fresh freshPrf step r of
        Has prf => Has prf
        New absent r' added kept => New absent (WNode mv l r') added (keepRight kept)

  total
  insertWord : {0 b, v : Type} -> {0 mem : b -> v -> Type} -> {0 y : b} ->
               (k : Nat) -> (x : Bits64) ->
               (fresh : v) -> (0 freshPrf : mem y fresh) ->
               (step : (val : v) -> Ins mem y val) ->
               (t : WordTrie k v) ->
               Ins (InW mem) (toBWord k x, y) t
  insertWord _ x fresh freshPrf _ WEmpty =
    New id (WLeaf x fresh) (Refl, freshPrf) (\_, e => absurd e)
  insertWord Z _ _ _ step (WLeaf x1 sub1) = case step sub1 of
    Has prf => Has (Refl, prf)
    New absent sub' added kept =>
      New (\(_, p) => absent p) (WLeaf x1 sub') (Refl, added) (\(w', y'), (eq, p) => (eq, kept y' p))
  insertWord (S k) x fresh freshPrf step (WLeaf x1 sub1) =
    let MkSplit mv l r toN fromN = expandLeaf x1 sub1 in
    case insertWNode k x fresh freshPrf step mv l r of
      Has prf => Has (fromN _ prf)
      New absent t' added kept =>
        New (\e => absent (toN _ e)) t' added (\p, e => kept p (toN p e))
  insertWord (S k) x fresh freshPrf step (WNode mv l r) =
    insertWNode k x fresh freshPrf step mv l r

data RowTrie : (0 cap, len, r : Nat) -> Type where
  REmpty : RowTrie cap len r
  RHere  : RowTrie cap len Z
  RLazy  : (done : Nat) -> (0 fits : done + r = len) -> BitGraph len -> RowTrie cap len r
  RStep  : WordTrie cap (WordTrie cap (RowTrie cap len r)) -> RowTrie cap len (S r)

total
0 InRows : {cap, len, r : Nat} -> RowKey cap r -> RowTrie cap len r -> Type
InRows _ REmpty = Void
InRows rs (RLazy done fits g) = (rs = rowsFrom done r fits g)
InRows [] RHere = ()
InRows ((wLe, wLt) :: rs) (RStep t) = InW (InW InRows) (wLe, (wLt, rs)) t

total
0 lazyToStep : {0 cap, len, r : Nat} -> (done1 : Nat) -> (0 fits1 : done1 + S r = len) ->
               (g1 : BitGraph len) -> (rs' : RowKey cap (S r)) ->
               InRows rs' (RLazy done1 fits1 g1) ->
               InRows rs' (RStep (WLeaf (index1 g1 (finAt done1 r fits1)).le
                                        (WLeaf (index1 g1 (finAt done1 r fits1)).lt
                                               (RLazy (S done1) (trans (plusSuccRightSucc done1 r) fits1) g1))))
lazyToStep done1 fits1 g1 rs' eq = rewrite eq in (Refl, (Refl, Refl))

total
0 stepToLazy : {0 cap, len, r : Nat} -> (done1 : Nat) -> (0 fits1 : done1 + S r = len) ->
               (g1 : BitGraph len) -> (rs' : RowKey cap (S r)) ->
               InRows rs' (RStep (WLeaf (index1 g1 (finAt done1 r fits1)).le
                                        (WLeaf (index1 g1 (finAt done1 r fits1)).lt
                                               (RLazy (S done1) (trans (plusSuccRightSucc done1 r) fits1) g1)))) ->
               InRows rs' (RLazy done1 fits1 g1)
stepToLazy done1 fits1 g1 ((_, _) :: _) (eqLe, (eqLt, eqRest)) =
  rewrite eqLe in rewrite eqLt in rewrite eqRest in Refl

total
insertRows : {cap, len : Nat} -> (done, left : Nat) -> (0 fits : done + left = len) ->
             (g : BitGraph len) -> (t : RowTrie cap len left) ->
             Ins (InRows {cap} {len} {r = left}) (rowsFrom done left fits g) t
insertRows _ Z _ _ REmpty = New id RHere () (\_, e => absurd e)
insertRows _ Z _ _ RHere = Has ()
insertRows _ Z _ _ (RLazy _ _ _) = Has Refl
insertRows done (S left) fits g REmpty = New id (RLazy done fits g) Refl (\_, e => absurd e)
insertRows done (S left) fits g (RLazy done1 fits1 g1) with (index1 g (finAt done left fits))
  _ | r2 with (index1 g1 (finAt done1 left fits1)) proof eqr1
    _ | r1 =
      case insertWord cap r2.le
             (WLeaf r2.lt (RLazy (S done) (trans (plusSuccRightSucc done left) fits) g)) (Refl, Refl)
             (\sub => insertWord cap r2.lt (RLazy (S done) (trans (plusSuccRightSucc done left) fits) g) Refl
                        (insertRows (S done) left (trans (plusSuccRightSucc done left) fits) g) sub)
             (WLeaf r1.le (WLeaf r1.lt (RLazy (S done1) (trans (plusSuccRightSucc done1 left) fits1) g1))) of
        Has prf =>
          Has (stepToLazy done1 fits1 g1
                 ((toBWord cap r2.le, toBWord cap r2.lt) :: rowsFrom (S done) left (trans (plusSuccRightSucc done left) fits) g)
                 (rewrite eqr1 in prf))
        New absent t' added kept =>
          New (\e => absent (rewrite sym eqr1 in lazyToStep done1 fits1 g1
                                       ((toBWord cap r2.le, toBWord cap r2.lt) :: rowsFrom (S done) left (trans (plusSuccRightSucc done left) fits) g) e))
              (RStep t') added
              (\rs', e => case rs' of
                 ((be', bw') :: rest) =>
                   kept (be', (bw', rest)) (rewrite sym eqr1 in lazyToStep done1 fits1 g1 ((be', bw') :: rest) e))
insertRows done (S left) fits g (RStep t) with (index1 g (finAt done left fits))
  _ | r2 =
    case insertWord cap r2.le
           (WLeaf r2.lt (RLazy (S done) (trans (plusSuccRightSucc done left) fits) g)) (Refl, Refl)
           (\sub => insertWord cap r2.lt (RLazy (S done) (trans (plusSuccRightSucc done left) fits) g) Refl
                      (insertRows (S done) left (trans (plusSuccRightSucc done left) fits) g) sub)
           t of
      Has prf => Has prf
      New absent t' added kept =>
        New absent (RStep t') added (\rs', e => case rs' of ((be', bw') :: rest) => kept (be', (bw', rest)) e)

0 SeenKey : (m, cap, len : Nat) -> Type
SeenKey m cap len = (BWord m, RowKey cap len)

------------------------------------------------------------------------
-- 4. Component search (cyclic idempotents + dominance antichain)
------------------------------------------------------------------------

||| A composed walk from `from` to `to` inside an SCC: its bit-parallel matrix
||| and shared `CallPath`. Endpoints live in the type so `andThen` only composes
||| adjacent walks.
data Walk : (len : Nat) -> (from, to : Fin m) -> Type where
  MkWalk : (graph : BitGraph len) -> (path : CallPath) -> Walk len from to

total
pathOf : Walk len from to -> CallPath
pathOf (MkWalk _ p) = p

total
graphOf : Walk len from to -> BitGraph len
graphOf (MkWalk g _) = g

total
andThen : {len : Nat} -> Width len -> Walk len a b -> Walk len b c -> Walk len a c
andThen w (MkWalk ab p) (MkWalk bc q) = MkWalk (composeGraph w ab bc) (Then p q)

||| Walk powers `g^2, g^3, ...` until the unique idempotent `g^k` of `<g>`
||| (which appears strictly before the first repeated power, so `Has` is
||| unreachable and exists solely to supply the finite-universe termination
||| proof).
total
powers : {len : Nat} -> (cap : Nat) -> (w : Width len) -> (g : Walk len f f) ->
         (0 seen : List (RowKey cap len)) -> (0 nd : NoDup seen) ->
         (trie : RowTrie cap len len) -> (0 cov : Covered (InRows {cap} {len} {r = len}) seen trie) ->
         (0 room : Nat) ->
         (0 fits : length seen + room = length (values {a = RowKey cap len})) ->
         (0 acc : Accessible LT room) ->
         (p : Walk len f f) -> Loops
powers cap w g seen nd trie cov room fits (Access rec) p =
  if isIdempotentGraph w (graphOf p)
    then if decreasesGraph w (graphOf p) then Decreasing else Endless (pathOf p)
    else
      case insertRows 0 len Refl (graphOf p) trie of
        Has _ => Decreasing
        New absent trie' added kept =>
          let 0 notIn : Not (Elem (rowsFrom {cap} 0 len Refl (graphOf p)) seen) = \e => absent (cov _ e)
              0 next = roomAfter nd notIn room fits
          in powers cap w g (rowsFrom {cap} 0 len Refl (graphOf p) :: seen) (notIn :: nd)
                    trie' (coveredStep {mem = InRows {cap} {len} {r = len}} (rowsFrom {cap} 0 len Refl (graphOf p)) added kept cov)
                    (fst next) (snd (snd next))
                    (rec (fst next) (rewrite fst (snd next) in reflexive))
                    (andThen w p g)

||| Exact SCT verdict for the cyclic subsemigroup `<g>` generated by a closed
||| walk `g : Walk len f f`.
total
roundTrip : {len : Nat} -> (cap : Nat) -> Width len -> Walk len f f -> Loops
roundTrip cap w g =
  if isIdempotentGraph w (graphOf g)
    then if decreasesGraph w (graphOf g) then Decreasing else Endless (pathOf g)
    else
      let g2 = composeGraph w (graphOf g) (graphOf g)
          0 notInNil : Not (Elem (rowsFrom {cap} 0 len Refl (graphOf g)) []) = \case _ impossible
          0 next = roomAfter {a = RowKey cap len} {xs = []} [] notInNil (length (values {a = RowKey cap len})) Refl
          0 cov1 : Covered (InRows {cap} {len} {r = len}) [rowsFrom {cap} 0 len Refl (graphOf g)] (RLazy 0 Refl (graphOf g)) = \_, Here => Refl
      in powers cap w g [rowsFrom {cap} 0 len Refl (graphOf g)] (notInNil :: [])
                (RLazy 0 Refl (graphOf g)) cov1
                (fst next) (snd (snd next)) (wellFounded _)
                (MkWalk g2 (Then (pathOf g) (pathOf g)))

total
closes : {m, len : Nat} -> (cap : Nat) -> Width len -> (f, h : Fin m) -> Walk len f h -> Loops
closes cap w f h x =
  if finToNat h == finToNat f
    then case decEq h f of
           Yes back => roundTrip cap w (replace {p = Walk len f} back x)
           No _     => Decreasing
    else Decreasing

total
anyWeaker : (len : Nat) -> BitGraph len -> List (BitGraph len, CallPath) -> Bool
anyWeaker _ _ [] = False
anyWeaker len g ((eg, _) :: es) = weakerBitGraph len eg g || anyWeaker len g es

total
dropCovered : (len : Nat) -> BitGraph len -> List (BitGraph len, CallPath) -> List (BitGraph len, CallPath)
dropCovered _ _ [] = []
dropCovered len g (e :: es) =
  if weakerBitGraph len g (fst e) then dropCovered len g es else e :: dropCovered len g es

total
prependCalls : {m, len : Nat} -> {f, h : Fin m} -> Width len -> Walk len f h ->
               List (Fin m, BitGraph len, CallPath) ->
               List (k : Fin m ** Walk len f k) ->
               List (k : Fin m ** Walk len f k)
prependCalls _ _ [] todo = todo
prependCalls w walk ((k, cg, cp) :: cs) todo =
  (k ** andThen w walk (MkWalk cg cp)) :: prependCalls w walk cs todo

total
initialTodo : {m, len : Nat} -> {f : Fin m} ->
              List (Fin m, BitGraph len, CallPath) -> List (k : Fin m ** Walk len f k)
initialTodo [] = []
initialTodo ((k, cg, cp) :: cs) = (k ** MkWalk cg cp) :: initialTodo cs

||| Explore all walks from `f` inside its SCC, keeping at each reachable `h`
||| the dominance antichain of weakest walks (`kept[h]`). See module header for
||| the proof that dominance pruning preserves the exact Lee-Jones-Ben-Amram
||| verdict. Only uncovered walks enter `trie` to witness well-founded descent.
total
search : {m, len : Nat} -> (cap : Nat) -> (w : Width len) -> (f : Fin m) ->
         (out : Array.Core.Vector m (List (Fin m, BitGraph len, CallPath))) ->
         (0 seen : List (SeenKey m cap len)) -> (0 nd : NoDup seen) ->
         (trie : WordTrie m (RowTrie cap len len)) ->
         (0 cov : Covered (InW (InRows {cap} {len} {r = len})) seen trie) ->
         (1 kept : LArray [<m] (List (BitGraph len, CallPath))) ->
         (0 room : Nat) ->
         (0 fits : length seen + room = length (values {a = SeenKey m cap len})) ->
         (0 acc : Accessible LT room) ->
         (todo : List (h : Fin m ** Walk len f h)) -> !* Loops
search _ _ _ _ _ _ _ _ kept _ _ _ [] = dropLArray kept Decreasing
search cap w f out seen nd trie cov kept room fits (Access rec) ((h ** walk@(MkWalk g p)) :: todo) =
  let es # kept1 = LArray.read1 kept h in
  if anyWeaker len g es
    then search cap w f out seen nd trie cov kept1 room fits (Access rec) todo
    else case closes cap w f h walk of
           Endless loop => dropLArray kept1 (Endless loop)
           Decreasing =>
             let hBits : Bits64 = cast (finToNat h) in
             case insertWord m hBits (RLazy 0 Refl g) Refl (insertRows 0 len Refl g) trie of
               Has _ => search cap w f out seen nd trie cov kept1 room fits (Access rec) todo
               New absent trie' added keepOld =>
                 let 0 notIn : Not (Elem (toBWord m hBits, rowsFrom {cap} 0 len Refl g) seen) = \e => absent (cov _ e)
                     0 next = roomAfter nd notIn room fits
                     kept2 = LArray.write1 kept1 h ((g, p) :: dropCovered len g es)
                     nextTodo = prependCalls w walk (index1 out h) todo
                 in search cap w f out ((toBWord m hBits, rowsFrom {cap} 0 len Refl g) :: seen) (notIn :: nd)
                           trie' (coveredStep {mem = InW (InRows {cap} {len} {r = len})} (toBWord m hBits, rowsFrom {cap} 0 len Refl g) added keepOld cov)
                           kept2 (fst next) (snd (snd next))
                           (rec (fst next) (rewrite fst (snd next) in reflexive))
                           nextTodo

total
argCountResolved : List (Fin m, Fin m, Change, FC) -> Nat
argCountResolved = foldl (\acc, (_, _, ch, _) => max acc (width ch)) 0
  where
    width : Change -> Nat
    width = foldl (\acc, (i, row) => max acc (max (S i) (S (Vector1.maxIndex row)))) 0

total
buildCalls : {m, len : Nat} -> Width len -> Array.Core.Vector m Name ->
             List (Fin m, Fin m, Change, FC) ->
             Array.Core.Vector m (List (Fin m, BitGraph len, CallPath))
buildCalls w names revResolved =
  unrestricted (LArray.withArray [<m] [] (\arr => LArray.freeze (fill revResolved arr)))
  where
    fill : List (Fin m, Fin m, Change, FC) ->
           (1 _ : LArray [<m] (List (Fin m, BitGraph len, CallPath))) ->
           LArray [<m] (List (Fin m, BitGraph len, CallPath))
    fill [] arr = arr
    fill ((i, j, ch, loc) :: rest) arr =
      fill rest (LArray.modify1 arr i ((j, graphOfChange w ch, Call loc (index1 names j)) ::))

total
searchAll : {m, len : Nat} -> (cap : Nat) -> Width len ->
            Array.Core.Vector m (List (Fin m, BitGraph len, CallPath)) ->
            (done, left : Nat) -> (0 _ : done + left = m) ->
            List Name -> List (Name, Loops)
searchAll _ _ _ _ Z _ _ = []
searchAll _ _ _ _ (S _) _ [] = []
searchAll cap w out done (S left) fits (nm :: nms) =
  let 0 next = trans (plusSuccRightSucc done left) fits
      f = finAt done left fits
      startCalls = index1 out f
      res = case startCalls of
              [] => Decreasing
              _  => unrestricted (LArray.withArray [<m] [] (\kept =>
                      search cap w f out [] [] WEmpty (\_, e => absurd e) kept _ Refl (wellFounded _)
                             (initialTodo startCalls)))
  in (nm, res) :: searchAll cap w out (S done) left next nms

||| Decide the Lee-Jones-Ben-Amram criterion for each function of an SCC,
||| dropping calls that leave the component (they lie on no closed walk).
export total
loopsTerminate : List (Name, SCCall) -> List Name -> List (Name, Loops)
loopsTerminate calls mems = runFor (length mems) Refl
  where
    resolve : {m : Nat} -> NameMap (Fin m) ->
              List (Fin m, Fin m, Change, FC) -> (Name, SCCall) ->
              List (Fin m, Fin m, Change, FC)
    resolve idOf acc (caller, call) =
      case (lookup caller idOf, lookup (fnCall call) idOf) of
        (Just i, Just j) => (i, j, fnArgs call, fnLoc call) :: acc
        _ => acc

    runFor : (m : Nat) -> (0 _ : length mems = m) -> List (Name, Loops)
    runFor m eq =
      let idOf = replace {p = \k => NameMap (Fin k)} eq (indexBy id mems)
          names = replace {p = \k => Array.Core.Vector k Name} eq (Array.fromList mems)
          revResolved = foldl (resolve idOf) [] calls
          n = argCountResolved revResolved
      in if n <= 64
           then let w = Narrow n in searchAll n w (buildCalls w names revResolved) 0 m Refl mems
           else let w = Wide n (wordsFor n) in searchAll 64 w (buildCalls w names revResolved) 0 m Refl mems

||| Pick the greatest failing function by `contentOrder` so diagnostics are
||| independent of SCC discovery order and session interning IDs.
reported : List (Name, Loops) -> Maybe (Name, CallPath)
reported = foldl pick Nothing
  where
    pick : Maybe (Name, CallPath) -> (Name, Loops) -> Maybe (Name, CallPath)
    pick found (_, Decreasing) = found
    pick Nothing (g, Endless loop) = Just (g, loop)
    pick (Just (h, other)) (g, Endless loop) =
      case contentOrder g h of
        GT => Just (g, loop)
        _  => Just (h, other)

------------------------------------------------------------------------
-- 5. Reachability, dense-ID Tarjan SCC partitioning, and settling
------------------------------------------------------------------------

prefixCallSeq : NameMap (FC, Name) -> Name -> CallSeq
prefixCallSeq pred g = go g []
  where
    go : Name -> CallSeq -> CallSeq
    go cur seq =
      let Just (l, f) = lookup cur pred | Nothing => seq in
      if f == cur then seq else go f ((l, cur) :: seq)

setPrefixTerminating : {auto c : Ref Ctxt Defs} -> CallSeq -> Name -> Core ()
setPrefixTerminating [] _ = pure ()
setPrefixTerminating [_] _ = pure ()
setPrefixTerminating ((l, f) :: p) g = do
  setReachedTerminating l f (NotTerminating (BadPath p g))
  setPrefixTerminating p g

addFunctions : {auto c : Ref Ctxt Defs} ->
               List GlobalDef -> NameMap (FC, Name) -> Work ->
               Core (Either Terminating (Work, NameMap (FC, Name)))
addFunctions [] pred work = pure $ Right (work, pred)
addFunctions (d1 :: ds) pred work = do
  calls <- foldlC resolveCall [] d1.sizeChange
  let Nothing = find isNonTerminating calls
     | Just (d2, l, _) => do
         let g = d2.fullname
         let init = prefixCallSeq pred d1.fullname ++ [(l, g)]
         setPrefixTerminating init g
         pure $ Left (NotTerminating (BadPath init g))
  let (ds', pred', work') = foldl addCall (ds, pred, work) (filter isUnchecked calls)
  addFunctions ds' pred' work'
  where
    resolveCall : List (GlobalDef, FC, Change) -> SCCall -> Core (List (GlobalDef, FC, Change))
    resolveCall acc (MkSCCall g ch l) = do
      Just d2 <- lookupReached g | Nothing => throw (UndefinedName l g)
      pure ((d2, l, ch) :: acc)

    addCall : (List GlobalDef, NameMap (FC, Name), Work) -> (GlobalDef, FC, Change) ->
              (List GlobalDef, NameMap (FC, Name), Work)
    addCall (q, p, w) (d2, l, ch) =
      let w' = insert (d1.fullname, d2.fullname, ch) l w in
      case lookup d2.fullname p of
        Just _  => (q, p, w')
        Nothing => (d2 :: q, insert d2.fullname (l, d1.fullname) p, w')

    isNonTerminating : (GlobalDef, _, _) -> Bool
    isNonTerminating (d2, _, _) = case d2.totality.isTerminating of
      NotTerminating _ => True
      _                => False

    isUnchecked : (GlobalDef, _, _) -> Bool
    isUnchecked (d2, _, _) = case d2.totality.isTerminating of
      Unchecked => True
      _         => False

initWork : {auto c : Ref Ctxt Defs} -> GlobalDef ->
           Core (Either Terminating (Work, NameMap (FC, Name)))
initWork def = addFunctions [def] (insert def.fullname (def.location, def.fullname) empty) empty

record Component where
  constructor MkComponent
  members : List Name
  calls   : List (Name, SCCall)

record TarjanMeta (m : Nat) where
  constructor MkTarjanMeta
  next  : Int
  stack : List (Fin m)
  found : List (List (Fin m))

data TarjanSt : (m : Nat) -> Type where
  MkTarjanSt : TarjanMeta m ->
               (1 idxArr : LArray [<m] Int) ->
               (1 lowArr : LArray [<m] Int) ->
               (1 onStk  : LArray [<m] Bool) ->
               TarjanSt m

popComp : Fin m -> List (Fin m) -> (1 _ : TarjanSt m) -> TarjanSt m
popComp v members (MkTarjanSt meta idxArr lowArr onStk) =
  case meta.stack of
    [] => MkTarjanSt ({ stack := [], found $= (members ::) } meta) idxArr lowArr onStk
    (w :: ws) =>
      let onStk' = LArray.write1 onStk w False in
      if finToNat w == finToNat v
        then MkTarjanSt ({ stack := ws, found $= ((w :: members) ::) } meta) idxArr lowArr onStk'
        else popComp v (w :: members) (MkTarjanSt ({ stack := ws } meta) idxArr lowArr onStk')

mutual
  connect : Array.Core.Vector m (List (Fin m, SCCall)) -> (1 _ : TarjanSt m) -> Fin m -> TarjanSt m
  connect adj (MkTarjanSt meta idxArr lowArr onStk) v =
    let i = meta.next
        st1 = MkTarjanSt ({ next := i + 1, stack $= (v ::) } meta)
                         (LArray.write1 idxArr v i)
                         (LArray.write1 lowArr v i)
                         (LArray.write1 onStk v True)
        MkTarjanSt meta2 idx2 low2 on2 = connectCalls adj v st1 (index1 adj v)
        lv # low3 = LArray.read1 low2 v
    in if lv == i
         then popComp v [] (MkTarjanSt meta2 idx2 low3 on2)
         else MkTarjanSt meta2 idx2 low3 on2

  connectCalls : Array.Core.Vector m (List (Fin m, SCCall)) -> Fin m ->
                 (1 _ : TarjanSt m) -> List (Fin m, SCCall) -> TarjanSt m
  connectCalls _ _ st [] = st
  connectCalls adj v st ((w, _) :: cs) = connectCalls adj v (connectEdge adj v st w) cs

  connectEdge : Array.Core.Vector m (List (Fin m, SCCall)) -> Fin m ->
                (1 _ : TarjanSt m) -> Fin m -> TarjanSt m
  connectEdge adj v (MkTarjanSt meta idxArr lowArr onStk) w =
    let wi # idxArr1 = LArray.read1 idxArr w in
    if wi < 0
      then let MkTarjanSt m' i' l' o' = connect adj (MkTarjanSt meta idxArr1 lowArr onStk) w
               lv # l1 = LArray.read1 l' v
               lw # l2 = LArray.read1 l1 w
               l3 = if lw < lv then LArray.write1 l2 v lw else l2
           in MkTarjanSt m' i' l3 o'
      else let on # onStk1 = LArray.read1 onStk w in
           if on
             then let lv # lowArr1 = LArray.read1 lowArr v
                      lowArr2 = if wi < lv then LArray.write1 lowArr1 v wi else lowArr1
                  in MkTarjanSt meta idxArr1 lowArr2 onStk1
             else MkTarjanSt meta idxArr1 lowArr onStk1

visitTarjan : {m : Nat} -> Array.Core.Vector m (List (Fin m, SCCall)) ->
              (done, left : Nat) -> (0 _ : done + left = m) ->
              (1 _ : TarjanSt m) -> TarjanSt m
visitTarjan _ _ Z _ st = st
visitTarjan adj done (S left) fits (MkTarjanSt meta idxArr lowArr onStk) =
  let 0 next = trans (plusSuccRightSucc done left) fits
      v = finAt done left fits
      vi # idxArr1 = LArray.read1 idxArr v
      st1 = if vi < 0
              then connect adj (MkTarjanSt meta idxArr1 lowArr onStk) v
              else MkTarjanSt meta idxArr1 lowArr onStk
  in visitTarjan adj (S done) left next st1

tarjanSCC : {m : Nat} -> Array.Core.Vector m (List (Fin m, SCCall)) -> List (List (Fin m))
tarjanSCC adj =
  unrestricted $
    LArray.withArray [<m] (-1) $ \idxArr =>
      LArray.withArray [<m] 0 $ \lowArr =>
        LArray.withArray [<m] False $ \onStk =>
          let MkTarjanSt meta i' l' o' =
                visitTarjan adj 0 m Refl (MkTarjanSt (MkTarjanMeta 0 [] []) idxArr lowArr onStk)
              MkBang _ = LArray.freeze i'
              MkBang _ = LArray.freeze l'
              MkBang _ = LArray.freeze o'
          in MkBang meta.found

||| Exact Tarjan SCC decomposition of `work`, preserving `byContent` edge order
||| per vertex and dropping singleton SCCs with no self-loop.
components : Work -> List Component
components work =
  case sortBy byContent (SortedMap.toList work) of
    [] => []
    sorted =>
      let ns = NameMap.keys (foldl (\acc, ((f, g, _), _) => NameMap.insert g () (NameMap.insert f () acc)) NameMap.empty sorted)
          names = Array.fromList ns
          idOf = indexBy id ns
          adj = buildAdj idOf (reverse sorted)
      in mapMaybe (toComponent names adj) (tarjanSCC adj)
  where
    byContent : ((Name, Name, Change), FC) -> ((Name, Name, Change), FC) -> Ordering
    byContent ((f, g, ch), _) ((f', g', ch'), _) =
      case contentOrder f f' of
        EQ => case contentOrder g g' of
                EQ => compare ch ch'
                o  => o
        o  => o

    fillAdj : {m : Nat} -> NameMap (Fin m) -> List ((Name, Name, Change), FC) ->
              (1 _ : LArray [<m] (List (Fin m, SCCall))) -> LArray [<m] (List (Fin m, SCCall))
    fillAdj _ [] arr = arr
    fillAdj idOf (((f, g, ch), l) :: rest) arr =
      case (lookup f idOf, lookup g idOf) of
        (Just i, Just j) => fillAdj idOf rest (LArray.modify1 arr i ((j, MkSCCall g ch l) ::))
        _ => fillAdj idOf rest arr

    buildAdj : {m : Nat} -> NameMap (Fin m) -> List ((Name, Name, Change), FC) ->
               Array.Core.Vector m (List (Fin m, SCCall))
    buildAdj idOf revEdges =
      unrestricted (LArray.withArray [<m] [] (\arr => LArray.freeze (fillAdj idOf revEdges arr)))

    hasSelfLoop : {m : Nat} -> Fin m -> List (Fin m, SCCall) -> Bool
    hasSelfLoop _ [] = False
    hasSelfLoop v ((w, _) :: cs) = finToNat w == finToNat v || hasSelfLoop v cs

    toComponent : {m : Nat} -> Array.Core.Vector m Name ->
                  Array.Core.Vector m (List (Fin m, SCCall)) ->
                  List (Fin m) -> Maybe Component
    toComponent _ _ [] = Nothing
    toComponent names adj [v] =
      let cs = index1 adj v in
      if hasSelfLoop v cs
        then let nv = index1 names v in Just (MkComponent [nv] (map (\(_, sc) => (nv, sc)) cs))
        else Nothing
    toComponent names adj fs =
      Just (MkComponent (map (index1 names) fs)
                        (fs >>= \u => let nu = index1 names u in map (\(_, sc) => (nu, sc)) (index1 adj u)))

||| References outside `assert_total`.
unasserted : NameMap Bool -> List Name
unasserted = foldlNames (\acc, n, underAssert => if underAssert then acc else n :: acc) []

||| Names referred to outside `assert_total`, including nested case blocks.
addCases : {auto c : Ref Ctxt Defs} -> List Name -> Core (List Name)
addCases ns = go empty ns
  where
    go : NameMap () -> List Name -> Core (List Name)
    go all [] = pure (keys all)
    go all (n :: rest) =
      case lookup n all of
        Just _  => go all rest
        Nothing =>
          if caseFn !(getFullName n)
            then case !(lookupReached n) of
                   Just def => go (insert n () all) (unasserted (refersTo def) ++ rest)
                   Nothing  => go (insert n () all) rest
            else go (insert n () all) rest

||| Mark as `IsTerminating` every function visited by a passing check whose
||| transitive reference and call dependencies are already terminating,
||| primitive, or settled in this pass, so later checks do not re-traverse them.
settle : {auto c : Ref Ctxt Defs} -> List Name -> Core ()
settle visited = do
  let seen = Libraries.Data.NameMap.fromList (map (\n => (n, ())) visited)
  deps <- explore seen visited empty
  let entries = NameMap.toList deps
  let idOf = indexBy fst entries
  let unsettledVec = propagateUnsettled entries idOf
  markSettled 0 (length entries) Refl entries unsettledVec
  where
    primitive : Def -> Bool
    primitive (Builtin _)      = True
    primitive (ExternDef _)    = True
    primitive (ForeignDef _ _) = True
    primitive _                = False

    callFree : GlobalDef -> Bool
    callFree d = case definition d of
      PMDef {} => isNil d.sizeChange
      _        => False

    dependencies : NameMap () -> Name -> Core (Maybe (List Name))
    dependencies seen n = do
      Just def <- lookupReached n | Nothing => pure Nothing
      let PMDef {} = definition def
        | d => pure (if primitive d then Just [] else Nothing)
      go (keys (refersTo def) ++ map (\(MkSCCall g _ _) => g) def.sizeChange) []
      where
        go : List Name -> List Name -> Core (Maybe (List Name))
        go [] acc = pure (Just acc)
        go (r :: rs) acc = do
          Just d <- lookupReached r | Nothing => go rs acc
          case isTerminating (totality d) of
            IsTerminating    => go rs acc
            NotTerminating _ => pure Nothing
            Unchecked =>
              if isJust (lookup d.fullname seen) || callFree d
                then go rs (d.fullname :: acc)
                else if primitive (definition d)
                       then go rs acc
                       else pure Nothing

    explore : NameMap () -> List Name -> NameMap (Maybe (List Name)) ->
              Core (NameMap (Maybe (List Name)))
    explore _ [] acc = pure acc
    explore seen (n :: ns) acc =
      case lookup n acc of
        Just _  => explore seen ns acc
        Nothing => do
          ds <- dependencies seen n
          explore seen (fromMaybe [] ds ++ ns) (insert n ds acc)

    addUsers : {m : Nat} -> NameMap (Fin m) -> Fin m -> List Name ->
               (1 _ : LArray [<m] (List (Fin m))) -> LArray [<m] (List (Fin m))
    addUsers _ _ [] arr = arr
    addUsers idOf user (d :: ds) arr =
      case lookup d idOf of
        Just di => addUsers idOf user ds (LArray.modify1 arr di (user ::))
        Nothing => addUsers idOf user ds arr

    buildUsers : {m : Nat} -> NameMap (Fin m) ->
                 (done : Nat) -> (es : List (Name, Maybe (List Name))) ->
                 (0 _ : done + length es = m) ->
                 List (Fin m) ->
                 (1 _ : LArray [<m] (List (Fin m))) ->
                 Res (List (Fin m)) (const (LArray [<m] (List (Fin m))))
    buildUsers _ _ [] _ seeds arr = seeds # arr
    buildUsers idOf done ((_, Nothing) :: es) fits seeds arr =
      let 0 next = trans (plusSuccRightSucc done (length es)) fits
      in buildUsers idOf (S done) es next (finAt done (length es) fits :: seeds) arr
    buildUsers idOf done ((_, Just ds) :: es) fits seeds arr =
      let 0 next = trans (plusSuccRightSucc done (length es)) fits
      in buildUsers idOf (S done) es next seeds (addUsers idOf (finAt done (length es) fits) ds arr)

    spreadDense : {m : Nat} -> List (Fin m) ->
                  (1 _ : LArray [<m] (List (Fin m))) ->
                  (1 _ : LArray [<m] Bool) -> !* (Array.Core.Vector m Bool)
    spreadDense [] users unsettled =
      let MkBang _ = LArray.freeze users in LArray.freeze unsettled
    spreadDense (i :: rest) users unsettled =
      let already # unsettled1 = LArray.read1 unsettled i in
      if already
        then spreadDense rest users unsettled1
        else let unsettled2 = LArray.write1 unsettled1 i True
                 us # users1 = LArray.read1 users i
             in spreadDense (us ++ rest) users1 unsettled2

    propagateUnsettled : (es : List (Name, Maybe (List Name))) ->
                         NameMap (Fin (length es)) ->
                         Array.Core.Vector (length es) Bool
    propagateUnsettled es idOf =
      unrestricted $ LArray.withArray [<length es] (the (List (Fin (length es))) []) $ \users0 =>
        let seeds # users1 = buildUsers idOf 0 es Refl [] users0 in
        LArray.withArray [<length es] False (\unsettled0 => spreadDense seeds users1 unsettled0)

    markSettled : {m : Nat} -> (done, left : Nat) -> (0 _ : done + left = m) ->
                  List (Name, Maybe (List Name)) -> Array.Core.Vector m Bool -> Core ()
    markSettled _ Z _ _ _ = pure ()
    markSettled _ (S _) _ [] _ = pure ()
    markSettled done (S left) fits ((n, _) :: rest) unsettledVec = do
      let 0 next = trans (plusSuccRightSucc done left) fits
      when (not (index1 unsettledVec (finAt done left fits))) $
        setReachedTerminating EmptyFC n IsTerminating
      markSettled (S done) left next rest unsettledVec

||| Check whether `n` terminates under the Lee-Jones-Ben-Amram criterion across
||| every unchecked function reachable from it.
export
calcTerminating : {auto c : Ref Ctxt Defs} -> FC -> Name -> Core Terminating
calcTerminating loc n = do
  defs <- get Ctxt
  logC "totality.termination.calc" 7 $ do pure $ "Calculating termination: " ++ show !(toFullNames n)
  Just def <- lookupCtxtExact n (gamma defs)
    | Nothing => throw (UndefinedName loc n)
  IsTerminating <- totRefs !(addCases (unasserted (refersTo def)))
    | bad => pure bad
  Right (work, pred) <- initWork def
    | Left bad => pure bad
  let Nothing = reported (components work >>= \c => loopsTerminate c.calls c.members)
    | Just (g, loop) =>
        let loopSeq = callSeq loop in
        ifThenElse (def.fullname == g)
          (pure $ NotTerminating (RecPath loopSeq))
          (do setReachedTerminating EmptyFC g (NotTerminating (RecPath loopSeq))
              let init = prefixCallSeq pred g
              setPrefixTerminating init g
              pure $ NotTerminating (BadPath init g))
  settle (keys pred)
  pure IsTerminating
