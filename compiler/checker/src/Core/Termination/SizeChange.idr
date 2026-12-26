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
|||   2. Calls that every loop decreases by (`contested`): let each function of
|||      a component have some arguments that each call hands on, each to one
|||      of the callee's no larger and no two to the same. No function then has
|||      fewer than its caller, so round a loop all have as many, and a call
|||      permutes them. Some power of a loop hands each on to itself, and
|||      decreases one if a call in it does: no loop with that call is endless.
|||      Such calls go, as those between components do. A function whose n
|||      arguments come back in any order took n! graphs to say so.
|||   3. Powers of a closed walk (`decreases`): some power of g : f ->* f has
|||      a decreasing diagonal iff a Smaller arc of g lies on a cycle of
|||      arguments, so on one through each argument at most once. The first n
|||      powers therefore tell, where the idempotent among them may be the
|||      least common multiple of the cycles' lengths away.
|||   4. Dominance pruning (`search`): Under the
|||      entrywise information order A <= B (Unknown < Same < Smaller),
|||      composition is monotone (A1 <= A2 /\ B1 <= B2 => A1;B1 <= A2;B2), and
|||      so are powers. Thus whenever a walk w : f ->* h is
|||      covered by an already-kept walk e <= w, every completion w;u is covered
|||      by e;u, which is strictly harder to terminate. By induction on walk
|||      length, if `search` finishes without returning `Endless`, every closed
|||      walk pi : f ->* f is covered by some kept g <= M_pi a power of which
|||      decreases — so M_pi cannot be a non-decreasing idempotent. Conversely,
|||      `Endless` is returned only on a real closed walk, whose idempotent
|||      power does not decrease. Shorter walks come first, since a walk mostly
|||      covers longer ones: taken depth first, a function whose n calls each
|||      decrease another argument and pass it once more took over 2^n walks
|||      to keep n.
|||   5. Shared `CallPath`: it shares walk prefixes as a binary tree and
|||      flattens to `CallSeq` only when reporting failure.
|||   6. One walk settles all it visits (`unjudged`): it visits whatever
|||      its functions refer to, so where none of them refers to what may not
|||      end and no loop of theirs fails, each one's own walk, a part of this
|||      one, says the same.
module Core.Termination.SizeChange

import Array

import Core.Context.Log
import Core.Termination.References

import Libraries.Data.List.Finite
import Libraries.Data.NameMap
import Libraries.Data.SparseMatrix

import Control.WellFounded

import Data.DPair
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

||| A change in (g y₁ ⋯ yₙ) with respect to (f x₁ ⋯ xₙ): row `i` is callee
||| argument `yᵢ`, column `j` is caller argument `xⱼ`. Row and column 0 are how
||| many Delays deep the result is asked for, one more argument that decreases.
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

||| Verdict for the loops through a function: going round any of them often
||| enough decreases some argument, or `Endless` exhibits one where it never does.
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
arity : Width len -> Nat
arity (Narrow n) = n
arity (Wide n _) = n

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
-- 3. The graphs a search has met, and why it ends
------------------------------------------------------------------------

-- What a graph is told apart by, a value of a finite type: the lowest `cap`
-- bits of each of its words.
total
bits : (cap : Nat) -> Bits64 -> Vect cap Bool
bits Z _ = []
bits (S k) x = (bAnd x 1 == 0) :: bits k (prim__shr_Bits64 x 1)

total
0 Key : (cap, len : Nat) -> Type
Key cap len = Vect len (Vect cap Bool, Vect cap Bool)

total
0 rowsFrom : (cap, done, left : Nat) -> (0 _ : done + left = len) -> BitGraph len -> Key cap left
rowsFrom _ _ Z _ _ = []
rowsFrom cap done (S left) fits g =
  let r = index1 g (finAt done left fits)
  in (bits cap r.le, bits cap r.lt) :: rowsFrom cap (S done) left (trans (plusSuccRightSucc done left) fits) g

total
0 key : (cap, len : Nat) -> BitGraph len -> Key cap len
key cap len = rowsFrom cap 0 len Refl

data Apart : a -> a -> Type where
  Differ : (0 _ : Not (x = y)) -> Apart x y

total
within : (0 f : a -> b) -> {0 x, y : a} -> Maybe (Apart (f x) (f y)) -> Maybe (Apart x y)
within f = map (\(Differ no) => Differ (\eq => no (cong f eq)))

total
apartBits : (cap : Nat) -> (x, y : Bits64) -> Maybe (Apart (bits cap x) (bits cap y))
apartBits Z _ _ = Nothing
apartBits (S k) x y =
  if x == y then Nothing else case decEq (bAnd x 1 == 0) (bAnd y 1 == 0) of
    No no => Just (Differ (\eq => no (cong head eq)))
    Yes _ => within tail (apartBits k (prim__shr_Bits64 x 1) (prim__shr_Bits64 y 1))

total
apartRow : (cap : Nat) -> (x, y : BitRow) -> Maybe (Apart (bits cap x.le, bits cap x.lt) (bits cap y.le, bits cap y.lt))
apartRow cap x y = within fst (apartBits cap x.le y.le) <|> within snd (apartBits cap x.lt y.lt)

total
apartRows : {len : Nat} -> (cap, done, left : Nat) -> (0 fits : done + left = len) -> (g, e : BitGraph len) ->
            Maybe (Apart (rowsFrom cap done left fits g) (rowsFrom cap done left fits e))
apartRows _ _ Z _ _ _ = Nothing
apartRows cap done (S left) fits g e =
  within head (apartRow cap (index1 g (finAt done left fits)) (index1 e (finAt done left fits)))
    <|> within tail (apartRows cap (S done) left (trans (plusSuccRightSucc done left) fits) g e)

data Fewer : (Nat -> Type) -> Nat -> Type where
  OneFewer : {0 room : Nat} -> p room -> Fewer p (S room)

||| The graphs met at each of `m` functions, and how many more there is `room`
||| for: no two of a function's are one, and they are of a finite type.
data Met : (cap, len, m, room : Nat) -> Type where
  None : Met cap len Z Z
  At   : {0 cap, len, here, room : Nat} -> (gs : List (BitGraph len)) -> (0 distinct : NoDup (map (key cap len) gs)) ->
         (0 fits : length (map (key cap len) gs) + here = length (values {a = Vect len (Vect cap Bool, Vect cap Bool)})) ->
         Met cap len m room -> Met cap len (S m) (here + room)

total
nothingMet : (m : Nat) -> Exists (Met cap len m)
nothingMet Z = Evidence _ None
nothingMet (S m) = let Evidence _ met = nothingMet m in Evidence _ (At [] [] Refl met)

||| `g` met at `h`, unless it covers one met there: then every walk on from it
||| covers one on from that.
total
meet : (cap : Nat) -> {len : Nat} -> (h : Fin m) -> BitGraph len -> Met cap len m room ->
       Maybe (Fewer (Met cap len m) room)
meet cap FZ g (At {here} gs distinct fits met) =
  if any (\e => weakerBitGraph len e g) gs then Nothing else do
    Element _ notIn <- new gs
    let 0 next = roomAfter distinct notIn here fits
    Just (rewrite fst (snd next) in OneFewer (At (g :: gs) (notIn :: distinct) (snd (snd next)) met))
  where
    new : (es : List (BitGraph len)) -> Maybe (Subset () (\_ => Not (Elem (key cap len g) (map (key cap len) es))))
    new [] = Just (Element () absurd)
    new (e :: es) = do
      Differ no <- apartRows cap 0 len Refl g e
      Element _ notIn <- new es
      Just (Element () (neitherHereNorThere no notIn))
meet cap (FS h) g (At {here} gs distinct fits met) = case meet cap h g met of
  Nothing => Nothing
  Just (OneFewer {room = rest} met') => Just (rewrite sym (plusSuccRightSucc here rest) in OneFewer (At gs distinct fits met'))

------------------------------------------------------------------------
-- 4. Component search (powers of closed walks + dominance antichain)
------------------------------------------------------------------------

||| A composed walk from `from` to `to` inside an SCC: its bit-parallel matrix
||| and shared `CallPath`. Endpoints live in the type so `andThen` only composes
||| adjacent walks.
data Walk : (len : Nat) -> (from, to : Fin m) -> Type where
  MkWalk : (graph : BitGraph len) -> (path : CallPath) -> Walk len from to

total
andThen : {len : Nat} -> Width len -> Walk len a b -> Walk len b c -> Walk len a c
andThen w (MkWalk ab p) (MkWalk bc q) = MkWalk (composeGraph w ab bc) (Then p q)

||| Does `p`, a power of the closed walk `g`, or one of the `left - 1` powers
||| after it decrease an argument?
total
decreases : {len : Nat} -> Width len -> (g : BitGraph len) -> (left : Nat) -> (p : BitGraph len) -> Bool
decreases _ _ Z _ = False
decreases w g (S left) p = decreasesGraph w p || decreases w g left (composeGraph w p g)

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

||| Explore all walks from `f` inside its SCC, shorter ones first, passing over
||| each that covers one met at the same function. See module header for the
||| proof that this preserves the exact Lee-Jones-Ben-Amram verdict. The walks
||| met wait in `fresh`, to be extended once `todo` is done; each takes a place
||| of `room`, so the two together only shrink.
total
search : {m, len : Nat} -> (cap : Nat) -> (w : Width len) -> (f : Fin m) ->
         (out : Array.Core.Vector m (List (Fin m, BitGraph len, CallPath))) -> {0 room : Nat} ->
         (met : Met cap len m room) -> (fresh : List (h : Fin m ** Walk len f h)) ->
         {0 start : Nat} -> (0 since : length fresh + room = start) -> (0 acc : Accessible LT start) ->
         (todo : List (h : Fin m ** Walk len f h)) -> Loops
search _ _ _ _ _ [] _ _ [] = Decreasing
search {room} cap w f out met fresh@(_ :: more) since (Access rec) [] =
  search cap w f out met [] Refl
         (rec room (rewrite sym since in LTESucc (rewrite plusCommutative (length more) room in lteAddRight room)))
         (foldl (\todo, (h ** walk) => prependCalls w walk (index1 out h) todo) [] fresh)
search cap w f out met fresh since (Access rec) ((h ** walk@(MkWalk g p)) :: todo) =
  case meet cap h g met of
    Nothing => search cap w f out met fresh since (Access rec) todo
    Just (OneFewer met') =>
      if finToNat h == finToNat f && not (decreases w g (arity w) g) then Endless p
        else search cap w f out met' ((h ** walk) :: fresh) (trans (plusSuccRightSucc _ _) since) (Access rec) todo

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
      Evidence _ met = nothingMet {cap, len} m
      res = search cap w f out met [] Refl (wellFounded _) (initialTodo (index1 out f))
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
                   Just def => go (insert n () all) (unasserted def ++ rest)
                   Nothing  => go (insert n () all) rest
            else go (insert n () all) rest

||| Every function with no verdict yet that those of `todo` call or refer to
||| outside `assert_total`, in however many steps: each visited once, with the
||| one it was met from, and the calls among them. Or, where one refers to what
||| may not end, that one and why.
unjudged : {auto c : Ref Ctxt Defs} ->
           (todo : List GlobalDef) -> NameMap (FC, Name) -> Work ->
           Core (NameMap (FC, Name), Either (Name, Terminating) Work)
unjudged [] pred work = pure (pred, Right work)
unjudged (d :: ds) pred work = do
  names <- addCases (map fnCall d.sizeChange ++ unasserted d)
  IsTerminating <- totRefs names
    | bad => pure (pred, Left (d.fullname, bad))
  new <- mapMaybe (>>= unmet) <$> traverse lookupReached names
  let pred' = foldl (\met, u => insert u.fullname (d.location, d.fullname) met) pred new
  work' <- foldlC (addCall pred') work d.sizeChange
  unjudged (new ++ ds) pred' work'
  where
    unmet : GlobalDef -> Maybe GlobalDef
    unmet u = case (definition u, terminates u, lookup u.fullname pred) of
      (PMDef {}, Unchecked, Nothing) => if caseFn u.fullname then Nothing else Just u
      _ => Nothing

    addCall : NameMap (FC, Name) -> Work -> SCCall -> Core Work
    addCall met acc (MkSCCall g_in ch l) = do
      Just g <- map fullname <$> lookupReached g_in | Nothing => throw (UndefinedName l g_in)
      pure (if isJust (lookup g met) then insert (d.fullname, g, ch) l acc else acc)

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

||| The arguments of each function that go on for ever: of all of them, those
||| each call hands on to one of the callee's such, no larger.
threads : List (Name, SCCall) -> NameMap (List Nat) -> NameMap (List Nat)
threads calls held =
  let held' = foldl narrow held calls
  in if map length (values held') == map length (values held) then held else threads calls held'
  where
    narrow : NameMap (List Nat) -> (Name, SCCall) -> NameMap (List Nat)
    narrow held (f, call) =
      let on = [ j | (i, row) <- fnArgs call, maybe True (elem i) (lookup (fnCall call) held), (j, _) <- forget row ]
      in insert f (maybe on (filter (`elem` on)) (lookup f held)) held

||| What is left of a component to search, without the calls no endless loop
||| makes: they decrease one of the `threads`, and no call brings two together.
contested : Component -> List Component
contested c =
  let held = threads c.calls empty
      arcs = map (among held) c.calls
      left = [ ((f, fnCall call, fnArgs call), fnLoc call)
             | ((f, call), rows) <- zip c.calls arcs, not (any (elem Smaller) rows) ]
  in if any (any ((> 1) . Prelude.List.length)) arcs || length left == length c.calls then [c]
       else components (fromList left) >>= contested
  where
    among : NameMap (List Nat) -> (Name, SCCall) -> List (List SizeChange)
    among held (f, call) =
      let on = \g, i => maybe False (elem i) (lookup g held)
      in [ [ s | (j, s) <- forget row, on f j ] | (i, row) <- fnArgs call, on (fnCall call) i ]

||| Check whether `n` terminates under the Lee-Jones-Ben-Amram criterion across
||| every unchecked function reachable from it, each of which it settles where
||| it does.
export
calcTerminating : {auto c : Ref Ctxt Defs} -> FC -> Name -> Core Terminating
calcTerminating loc n = do
  defs <- get Ctxt
  logC "totality.termination.calc" 7 $ do pure $ "Calculating termination: " ++ show !(toFullNames n)
  Just def <- lookupCtxtExact n (gamma defs)
    | Nothing => throw (UndefinedName loc n)
  let Unchecked = terminates def
    | promised => pure promised
  (pred, walked) <- unjudged [def] (insert def.fullname (def.location, def.fullname) empty) empty
  let Just (g, why) = either Just endless walked
    | Nothing => do traverse_ (\m => setReachedTerminating EmptyFC m IsTerminating) (keys pred)
                    pure IsTerminating
  if def.fullname == g then pure why else do
    setReachedTerminating EmptyFC g why
    let init = prefixCallSeq pred g
    setPrefixTerminating init g
    pure $ NotTerminating (BadPath init g)
  where
    endless : Work -> Maybe (Name, Terminating)
    endless work = map (NotTerminating . RecPath . callSeq) <$>
      reported (components work >>= contested >>= \c => loopsTerminate c.calls c.members)
