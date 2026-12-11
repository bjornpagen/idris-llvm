-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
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

-- Based on:
-- The Size-Change Principle for Termination
-- by Chin Soon Lee, Neil D. Jones, Amir M. Ben-Amram
-- https://doi.org/10.1145/360204.360210

------------------------------------------------------------------------
-- Basic types

||| A change in (g y₀ ⋯ yₙ) with respect to (f x₀ ⋯ xₙ) is
||| for argument yᵢ in g and xⱼ in f:
|||   Smaller        if yᵢ < xⱼ
|||   Same           if yᵢ <= xⱼ
|||   Unknown        if yᵢ is not related to xⱼ
Change : {- f g -} Type
Change = Libraries.Data.SparseMatrix.Matrix SizeChange

||| A sequence in the call graph lists the source location of the successive
||| calls and the name of each of the functions being called
public export
CallSeq : {- f g -} Type
CallSeq = List (FC, Name)

||| How the path of a walk was made: one call, or the paths of two walks
||| joined, the first's calls then the second's. Joining two walks makes one
||| step of a path, which shares the two it is made of; listing the calls
||| copies them, and a search joins paths of paths, whose calls can double
||| at each step. Only the loop a failed check reports has its calls listed.
export
data CallPath {- f g -} = Call FC Name | Then CallPath CallPath

||| The calls of a path, in order.
export total
callSeq : CallPath {- f g -} -> CallSeq {- f g -}
callSeq p = go p []
  where
    go : CallPath -> CallSeq -> CallSeq
    go (Call l g) seq = (l, g) :: seq
    go (Then p1 p2) seq = go p1 (go p2 seq)

||| What a search finds of the loops through a function: each decreases
||| some argument every time round, or this one, by the calls it makes from
||| the function, goes round for ever without decreasing any.
public export
data Loops = Decreasing | Endless CallPath

||| The calls a check has found, each from a caller to a callee with its
||| graph, once, with the place it is made.
Work : Type
Work = SortedMap (Name, Name, Change) FC

------------------------------------------------------------------------
-- The calls a check reaches

-- find (potential) chain of calls to given function (inclusive)
prefixCallSeq : NameMap (FC, Name) -> (g : Name) -> {- Exists \ f => -} CallSeq {- f g -}
prefixCallSeq pred g = go g []
  where
    go : Name -> CallSeq -> CallSeq
    go g seq
        = let Just (l, f) = lookup g pred
             | Nothing => seq in
          if f == g then -- we've reached the entry point!
            seq
          else
            go f ((l, g) :: seq)

||| Steps in a call sequence leading to a loop are also problematic
setPrefixTerminating : {auto c : Ref Ctxt Defs} ->
                       CallSeq -> Name -> Core ()
setPrefixTerminating [] g = pure ()
setPrefixTerminating (_ :: []) g = pure ()
setPrefixTerminating ((l, f) :: p) g
    = do setReachedTerminating l f (NotTerminating (BadPath p g))
         setPrefixTerminating p g

addFunctions : {auto c : Ref Ctxt Defs} ->
              List GlobalDef -> -- functions we're adding
              NameMap (FC, Name) -> -- functions we've already seen (and their predecessor)
              Work ->
              Core (Either Terminating (Work, NameMap (FC, Name)))
addFunctions [] pred work
    = pure $ Right (work, pred)
addFunctions (d1 :: ds) pred work
    = do calls <- foldlC resolveCall [] d1.sizeChange
         let Nothing = find isNonTerminating calls
            | Just (d2, l, _) =>
              do let g = d2.fullname
                 let init = prefixCallSeq pred d1.fullname ++ [(l, g)]
                 setPrefixTerminating init g
                 pure $ Left (NotTerminating (BadPath init g))
         let (ds, pred, work) = foldl addCall (ds, pred, work) (filter isUnchecked calls)
         addFunctions ds pred work
  where
    -- A call is to a definition, a function, a constructor or a case block,
    -- and the context and the modules its imports reach hold every one a
    -- loaded definition calls: a call to a name neither holds is a context
    -- out of step with its TTCs, and is refused.
    resolveCall : List (GlobalDef, FC, Change) ->
                  SCCall ->
                  Core (List (GlobalDef, FC, Change))
    resolveCall calls (MkSCCall g ch l)
        = do Just d2 <- lookupReached g
                | Nothing => throw (UndefinedName l g)
             pure ((d2, l, ch) :: calls)

    addCall : (List GlobalDef, NameMap (FC, Name), Work) ->
              (GlobalDef, FC, Change) ->
              (List GlobalDef, NameMap (FC, Name), Work)
    addCall (ds, pred, work_in) (d2, l, ch)
        = let work = insert (d1.fullname, d2.fullname, ch) l work_in in
          case lookup d2.fullname pred of
               Just _ =>
                 (ds, pred, work)
               Nothing =>
                 (d2 :: ds, insert d2.fullname (l, d1.fullname) pred, work)

    isNonTerminating : (GlobalDef, _, _) -> Bool
    isNonTerminating (d2, _, _)
        = case d2.totality.isTerminating of
               NotTerminating _ => True
               _ => False

    isUnchecked : (GlobalDef, _, _) -> Bool
    isUnchecked (d2, _, _)
        = case d2.totality.isTerminating of
               Unchecked => True
               _ => False

initWork : {auto c : Ref Ctxt Defs} ->
           GlobalDef -> -- entry
           Core (Either Terminating (Work, NameMap (FC, Name)))
initWork def = addFunctions [def] (insert def.fullname (def.location, def.fullname) empty) empty

------------------------------------------------------------------------
-- Dense name indexing and linear-array helpers

total
finAt : {n : Nat} -> (done, left : Nat) -> (0 _ : done + S left = n) -> Fin n
finAt done left fits =
  let 0 next = trans (plusSuccRightSucc done left) fits in
  natToFinLT done {prf = replace {p = LTE (S done)} next (lteAddRight (S done))}

||| Map each name in `xs` to its first dense `Fin (length xs)` position.
total
indexNames : (xs : List Name) -> NameMap (Fin (length xs))
indexNames xs = go 0 xs Refl empty
  where
    go : (done : Nat) -> (ys : List Name) -> (0 _ : done + length ys = length xs) ->
         NameMap (Fin (length xs)) -> NameMap (Fin (length xs))
    go _ [] _ acc = acc
    go done (y :: ys) fits acc =
      let 0 next = trans (plusSuccRightSucc done (length ys)) fits
          i = finAt done (length ys) fits
          acc' = case lookup y acc of
                   Just _ => acc
                   Nothing => insert y i acc
      in go (S done) ys next acc'

total
dropLArray : (1 _ : LArray s a) -> b -> !* b
dropLArray arr res = let MkBang _ = LArray.freeze arr in MkBang res

------------------------------------------------------------------------
-- Components (dense-ID Tarjan SCC over flat linear arrays)

||| A strongly connected component of the call graph: its functions, and
||| the calls each makes, in the work list's order.
record Component where
  constructor MkComponent
  members : List Name
  calls : List (Name, SCCall)

record TarjanMeta (m : Nat) where
  constructor MkTarjanMeta
  next : Int
  stack : List (Fin m)
  found : List (List (Fin m))

data TarjanSt : (m : Nat) -> Type where
  MkTarjanSt : TarjanMeta m ->
               (1 idxArr : LArray [<m] Int) ->
               (1 lowArr : LArray [<m] Int) ->
               (1 onStk : LArray [<m] Bool) ->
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
        idxArr1 = LArray.write1 idxArr v i
        lowArr1 = LArray.write1 lowArr v i
        onStk1 = LArray.write1 onStk v True
        meta1 = { next := i + 1, stack $= (v ::) } meta
        st2 = connectCalls adj v (MkTarjanSt meta1 idxArr1 lowArr1 onStk1) (index1 adj v)
    in checkRoot v i st2

  checkRoot : Fin m -> Int -> (1 _ : TarjanSt m) -> TarjanSt m
  checkRoot v i (MkTarjanSt meta idxArr lowArr onStk) =
    let lv # lowArr1 = LArray.read1 lowArr v in
    if lv == i
      then popComp v [] (MkTarjanSt meta idxArr lowArr1 onStk)
      else MkTarjanSt meta idxArr lowArr1 onStk

  connectCalls : Array.Core.Vector m (List (Fin m, SCCall)) -> Fin m ->
                 (1 _ : TarjanSt m) -> List (Fin m, SCCall) -> TarjanSt m
  connectCalls _ _ st [] = st
  connectCalls adj v st ((w, _) :: cs) = connectCalls adj v (connectEdge adj v st w) cs

  connectEdge : Array.Core.Vector m (List (Fin m, SCCall)) -> Fin m ->
                (1 _ : TarjanSt m) -> Fin m -> TarjanSt m
  connectEdge adj v (MkTarjanSt meta idxArr lowArr onStk) w =
    let wi # idxArr1 = LArray.read1 idxArr w in
    if wi < 0
      then updateLowAfter v w (connect adj (MkTarjanSt meta idxArr1 lowArr onStk) w)
      else let on # onStk1 = LArray.read1 onStk w in
           if on
             then let lv # lowArr1 = LArray.read1 lowArr v
                      lowArr2 = if wi < lv then LArray.write1 lowArr1 v wi else lowArr1
                  in MkTarjanSt meta idxArr1 lowArr2 onStk1
             else MkTarjanSt meta idxArr1 lowArr onStk1

  updateLowAfter : Fin m -> Fin m -> (1 _ : TarjanSt m) -> TarjanSt m
  updateLowAfter v w (MkTarjanSt meta idxArr lowArr onStk) =
    let lv # lowArr1 = LArray.read1 lowArr v
        lw # lowArr2 = LArray.read1 lowArr1 w
        lowArr3 = if lw < lv then LArray.write1 lowArr2 v lw else lowArr2
    in MkTarjanSt meta idxArr lowArr3 onStk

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

finishTarjan : (1 _ : TarjanSt m) -> !* (List (List (Fin m)))
finishTarjan (MkTarjanSt meta idxArr lowArr onStk) =
  let MkBang _ = LArray.freeze idxArr
      MkBang _ = LArray.freeze lowArr
      MkBang _ = LArray.freeze onStk
  in MkBang meta.found

tarjanSCC : {m : Nat} -> Array.Core.Vector m (List (Fin m, SCCall)) -> List (List (Fin m))
tarjanSCC adj =
  unrestricted $
    LArray.withArray [<m] (-1) $ \idxArr =>
      LArray.withArray [<m] 0 $ \lowArr =>
        LArray.withArray [<m] False $ \onStk =>
          finishTarjan (visitTarjan adj 0 m Refl (MkTarjanSt (MkTarjanMeta 0 [] []) idxArr lowArr onStk))

||| The components of the graph of a work list's calls. A path from a
||| function back to itself never leaves its component, so the loops of
||| each are searched on its own; a call out of a component is on no loop,
||| and the search drops it.
components : Work -> List Component
components work =
  case sortBy byContent (SortedMap.toList work) of
    [] => []
    sorted =>
      let ns = keys (foldl collectNames empty sorted)
          names = Array.fromList ns
          idOf = indexNames ns
          adj = buildAdj idOf (reverse sorted)
          sccs = tarjanSCC adj
      in mapMaybe (toComponent names adj) sccs
  where
    -- The calls in the order of their callers' and callees' content, then
    -- of their graphs: the order a function's calls are searched in, and so
    -- which of its loops a failed check reports, the same in every session.
    byContent : ((Name, Name, Change), FC) -> ((Name, Name, Change), FC) -> Ordering
    byContent ((f, g, ch), _) ((f', g', ch'), _)
        = case contentOrder f f' of
               EQ => case contentOrder g g' of
                          EQ => compare ch ch'
                          o => o
               o => o

    collectNames : NameMap () -> ((Name, Name, Change), FC) -> NameMap ()
    collectNames acc ((f, g, _), _) = insert g () (insert f () acc)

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
    hasSelfLoop v [] = False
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

------------------------------------------------------------------------
-- Bit-parallel dual-mask size-change graphs

%inline bAnd : Bits64 -> Bits64 -> Bits64
bAnd = prim__and_Bits64

%inline bOr : Bits64 -> Bits64 -> Bits64
bOr = prim__or_Bits64

%inline bXor : Bits64 -> Bits64 -> Bits64
bXor = prim__xor_Bits64

%inline bLsb : Bits64 -> Bits64
bLsb x = prim__and_Bits64 x (prim__sub_Bits64 0 x)

||| One 64-column bit-parallel row of a size-change graph:
||| bit `j` of `le` is set when `y_i <= x_j` (`Same` or `Smaller`),
||| bit `j` of `lt` is set when `y_i < x_j` (`Smaller`).
||| Maintained invariant: `(lt .&. complement le) == 0`.
record BitRow where
  constructor MkBitRow
  le : Bits64
  lt : Bits64

bitZero : BitRow
bitZero = MkBitRow 0 0

||| Does `a` say no more than `b` on every column in this 64-bit word?
||| Equivalent to `(a.le .&. complement b.le) == 0 && (a.lt .&. complement b.lt) == 0`
||| while avoiding 64-bit all-ones masks (keeps Chez in fixnums for `n <= 60`
||| and lowers to `bic`/`tst` on arm64/x86_64 LLVM).
%inline total
weakerBitRow : BitRow -> BitRow -> Bool
weakerBitRow a b = bAnd a.le b.le == a.le && bAnd a.lt b.lt == a.lt

||| Trailing zero count of a single-bit power of two `lsb = rem .&. (0 - rem)`
||| via 64-bit De Bruijn multiplication and a dense 64-way switch (no heap
||| allocation or array indirection on either host).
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
||| and `len = n * w` (`w` words per row) for `n > 64`.
BitGraph : Nat -> Type
BitGraph len = Array.Core.Vector len BitRow

||| Parsed width representation: `Narrow n` holds one `BitRow` per row
||| (`n <= 64`), while `Wide n w` holds `w` words per row (`n > 64`).
data Width : Nat -> Type where
  Narrow : (n : Nat) -> Width n
  Wide : (n, w : Nat) -> Width (n * w)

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

total
decreasesBit : (n : Nat) -> BitGraph n -> Bool
decreasesBit n g = go 0 n Refl
  where
    go : (done, left : Nat) -> (0 _ : done + left = n) -> Bool
    go _ Z _ = False
    go done (S left) fits =
      let 0 next = trans (plusSuccRightSucc done left) fits
          i = finAt done left fits
          mask = prim__shl_Bits64 1 (cast done)
      in bAnd (index1 g i).lt mask /= 0 || go (S done) left next

total
decreasesWide : (n, w : Nat) -> BitGraph (n * w) -> Bool
decreasesWide n w g = go 0 0 0 n
  where
    go : Nat -> Nat -> Nat -> Nat -> Bool
    go _ _ _ Z = False
    go rowBase wordOff bitOff (S left) =
      let hit = case Array.checkIndex (n * w) (rowBase + wordOff) of
                  Just idx => bAnd (index1 g idx).lt (prim__shl_Bits64 1 (cast bitOff)) /= 0
                  Nothing => False
      in hit || (if bitOff == 63
                   then go (rowBase + w) (S wordOff) 0 left
                   else go (rowBase + w) wordOff (S bitOff) left)

total
decreasesGraph : {len : Nat} -> Width len -> BitGraph len -> Bool
decreasesGraph (Narrow n) g = decreasesBit n g
decreasesGraph (Wide n w) g = decreasesWide n w g

||| Compose one `n <= 64` row `bc[i]` against `ab` by scanning only set bits
||| of `bc[i].le` via `ctz64`. Since `r.lt` is a subset of `r.le`, a strict
||| step (`ltMask .&. lsb /= 0`) promotes `r.le` directly into `outLt`.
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
composeBitGraph : (n : Nat) -> BitGraph n -> BitGraph n -> BitGraph n
composeBitGraph n ab bc =
  unrestricted (LArray.withArray [<n] bitZero (\arr => LArray.freeze (fill 0 n Refl arr)))
  where
    fill : (done, left : Nat) -> (0 _ : done + left = n) ->
           (1 _ : LArray [<n] BitRow) -> LArray [<n] BitRow
    fill _ Z _ arr = arr
    fill done (S left) fits arr =
      let 0 next = trans (plusSuccRightSucc done left) fits
          i = finAt done left fits
          out = composeRowStart ab (index1 bc i)
      in fill (S done) left next (LArray.write1 arr i out)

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

||| Check whether `g * g == g` row by row without allocating a product array,
||| short-circuiting on the first row where `(g * g)[i] /= g[i]`.
total
isIdempotentBit : (n : Nat) -> BitGraph n -> Bool
isIdempotentBit n g = go 0 n Refl
  where
    go : (done, left : Nat) -> (0 _ : done + left = n) -> Bool
    go _ Z _ = True
    go done (S left) fits =
      let 0 next = trans (plusSuccRightSucc done left) fits
          i = finAt done left fits
          row = index1 g i
          sq = composeRowStart g row
      in sq.le == row.le && sq.lt == row.lt && go (S done) left next

total
isIdempotentGraph : {len : Nat} -> Width len -> BitGraph len -> Bool
isIdempotentGraph (Narrow n) g = isIdempotentBit n g
isIdempotentGraph (Wide n w) g = sameBitGraph (n * w) (composeWideGraph n w g g) g

total
composeGraph : {len : Nat} -> Width len -> BitGraph len -> BitGraph len -> BitGraph len
composeGraph (Narrow n) ab bc = composeBitGraph n ab bc
composeGraph (Wide n w) ab bc = composeWideGraph n w ab bc

total
addBitEntry : Nat -> BitRow -> (Nat, SizeChange) -> BitRow
addBitEntry n r (j, sc) =
  if j < n then
    let mask = prim__shl_Bits64 1 (cast j) in
    case sc of
      Smaller => MkBitRow (bOr r.le mask) (bOr r.lt mask)
      Same => MkBitRow (bOr r.le mask) r.lt
      Unknown => r
  else r

total
bitGraphOf : (n : Nat) -> Change -> BitGraph n
bitGraphOf n ch =
  unrestricted (LArray.withArray [<n] bitZero (\arr => LArray.freeze (fill ch arr)))
  where
    fill : Change -> (1 _ : LArray [<n] BitRow) -> LArray [<n] BitRow
    fill [] arr = arr
    fill ((i, e ::: es) :: rows) arr =
      case Array.checkIndex n i of
        Nothing => fill rows arr
        Just ri =>
          let r0 = addBitEntry n bitZero e
              r1 = foldl (addBitEntry n) r0 es
          in fill rows (LArray.write1 arr ri r1)

total
wideGraphOf : (n, w : Nat) -> Change -> BitGraph (n * w)
wideGraphOf n w ch =
  unrestricted (LArray.withArray [<n * w] bitZero (\arr => LArray.freeze (fillRows ch arr)))
  where
    addWideEntry : Nat -> (Nat, SizeChange) ->
                   (1 _ : LArray [<n * w] BitRow) -> LArray [<n * w] BitRow
    addWideEntry rowBase (j, sc) arr =
      if j < n then
        let jBits : Bits64 = cast j
            c : Nat = cast (prim__shr_Bits64 jBits 6)
            b : Bits64 = bAnd jBits 63
            mask = prim__shl_Bits64 1 b
        in case Array.checkIndex (n * w) (rowBase + c) of
             Nothing => arr
             Just slot =>
               case sc of
                 Smaller => LArray.modify1 arr slot (\r => MkBitRow (bOr r.le mask) (bOr r.lt mask))
                 Same => LArray.modify1 arr slot (\r => MkBitRow (bOr r.le mask) r.lt)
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

total
graphOfChange : {len : Nat} -> Width len -> Change -> BitGraph len
graphOfChange (Narrow n) ch = bitGraphOf n ch
graphOfChange (Wide n w) ch = wideGraphOf n w ch

------------------------------------------------------------------------
-- Lazy leaf-collapsed witness trie (`WordTrie`, `RowTrie`)
--
-- `BWord` and `RowKey` live solely at quantity 0 (completely erased at run
-- time). The runtime trie inspects raw `Bits64` words in registers, stores
-- single entries in `WLeaf`/`RLazy` without expanding untouched rows or
-- higher bits, and only splits along the first differing bit of the first
-- differing row. It is touched only on uncovered walks, supplying the erased
-- `Not (Elem key seen)` witness that drives `Accessible LT room` termination.

data BWord : Nat -> Type where
  BZero : BWord k
  B0 : BWord k -> BWord (S k)
  B1 : BWord k -> BWord (S k)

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

data WordTrie : (0 k : Nat) -> Type -> Type where
  WEmpty : WordTrie k v
  WLeaf : Bits64 -> v -> WordTrie k v
  WNode : Maybe v -> WordTrie k v -> WordTrie k v -> WordTrie (S k) v

total
0 InWord : {k : Nat} -> BWord k -> (v -> Type) -> WordTrie k v -> Type
InWord _ _ WEmpty = Void
InWord w p (WLeaf x val) = (w = toBWord k x, p val)
InWord BZero p (WNode mv _ _) = maybe Void p mv
InWord (B0 w) p (WNode _ l _) = InWord w p l
InWord (B1 w) p (WNode _ _ r) = InWord w p r

total
0 keepAtZero : {0 k : Nat} -> {0 v : Type} -> {0 p : v -> Type} ->
               {0 mv : Maybe v} -> {0 val : v} -> {0 l, r : WordTrie k v} ->
               (0 f : maybe Void p mv -> p val) ->
               (w' : BWord (S k)) -> InWord w' p (WNode mv l r) -> InWord w' p (WNode (Just val) l r)
keepAtZero f BZero e = f e
keepAtZero _ (B0 _) e = e
keepAtZero _ (B1 _) e = e

total
0 keepAtLeft : {0 k : Nat} -> {0 v : Type} -> {0 p : v -> Type} ->
               {0 mv : Maybe v} -> {0 l, l', r : WordTrie k v} ->
               (0 f : (w : BWord k) -> InWord w p l -> InWord w p l') ->
               (w' : BWord (S k)) -> InWord w' p (WNode mv l r) -> InWord w' p (WNode mv l' r)
keepAtLeft _ BZero e = e
keepAtLeft f (B0 w) e = f w e
keepAtLeft _ (B1 _) e = e

total
0 keepAtRight : {0 k : Nat} -> {0 v : Type} -> {0 p : v -> Type} ->
                {0 mv : Maybe v} -> {0 l, r, r' : WordTrie k v} ->
                (0 f : (w : BWord k) -> InWord w p r -> InWord w p r') ->
                (w' : BWord (S k)) -> InWord w' p (WNode mv l r) -> InWord w' p (WNode mv l r')
keepAtRight _ BZero e = e
keepAtRight _ (B0 _) e = e
keepAtRight f (B1 w) e = f w e

total
0 leafEqZero : {0 k : Nat} -> {0 x : Bits64} -> (0 eq0 : (x == 0) = True) ->
               BZero = toBWord (S k) x
leafEqZero eq0 = rewrite eq0 in Refl

total
0 leafEqLeft : {0 k : Nat} -> {0 x : Bits64} -> (0 eq0 : (x == 0) = False) -> (0 eqb : (bAnd x 1 == 0) = True) ->
               B0 (toBWord k (prim__shr_Bits64 x 1)) = toBWord (S k) x
leafEqLeft eq0 eqb = rewrite eq0 in rewrite eqb in Refl

total
0 leafEqRight : {0 k : Nat} -> {0 x : Bits64} -> (0 eq0 : (x == 0) = False) -> (0 eqb : (bAnd x 1 == 0) = False) ->
                B1 (toBWord k (prim__shr_Bits64 x 1)) = toBWord (S k) x
leafEqRight eq0 eqb = rewrite eq0 in rewrite eqb in Refl

total
0 leafAtZero : {0 k : Nat} -> {0 v : Type} -> {0 p : v -> Type} ->
               {0 x : Bits64} -> {0 val : v} ->
               (0 eq0 : (x == 0) = True) ->
               (w' : BWord (S k)) -> InWord w' p (WLeaf x val) ->
               InWord w' p (WNode (Just val) WEmpty WEmpty)
leafAtZero eq0 w' (eq, pv) = rewrite trans eq (sym (leafEqZero eq0)) in pv

total
0 leafFromZero : {0 k : Nat} -> {0 v : Type} -> {0 p : v -> Type} ->
                 {0 x : Bits64} -> {0 val : v} ->
                 (0 eq0 : (x == 0) = True) ->
                 (w' : BWord (S k)) -> InWord w' p (WNode (Just val) WEmpty WEmpty) ->
                 InWord w' p (WLeaf x val)
leafFromZero eq0 BZero pv = (leafEqZero eq0, pv)
leafFromZero _ (B0 _) e = absurd e
leafFromZero _ (B1 _) e = absurd e

total
0 leafAtLeft : {0 k : Nat} -> {0 v : Type} -> {0 p : v -> Type} ->
               {0 x : Bits64} -> {0 val : v} ->
               (0 eq0 : (x == 0) = False) -> (0 eqb : (bAnd x 1 == 0) = True) ->
               (w' : BWord (S k)) -> InWord w' p (WLeaf x val) ->
               InWord w' p (WNode Nothing (WLeaf (prim__shr_Bits64 x 1) val) WEmpty)
leafAtLeft eq0 eqb w' (eq, pv) = rewrite trans eq (sym (leafEqLeft eq0 eqb)) in (Refl, pv)

total
0 leafFromLeft : {0 k : Nat} -> {0 v : Type} -> {0 p : v -> Type} ->
                 {0 x : Bits64} -> {0 val : v} ->
                 (0 eq0 : (x == 0) = False) -> (0 eqb : (bAnd x 1 == 0) = True) ->
                 (w' : BWord (S k)) ->
                 InWord w' p (WNode Nothing (WLeaf (prim__shr_Bits64 x 1) val) WEmpty) ->
                 InWord w' p (WLeaf x val)
leafFromLeft _ _ BZero e = absurd e
leafFromLeft eq0 eqb (B0 _) (eq', pv) = (trans (cong B0 eq') (leafEqLeft eq0 eqb), pv)
leafFromLeft _ _ (B1 _) e = absurd e

total
0 leafAtRight : {0 k : Nat} -> {0 v : Type} -> {0 p : v -> Type} ->
                {0 x : Bits64} -> {0 val : v} ->
                (0 eq0 : (x == 0) = False) -> (0 eqb : (bAnd x 1 == 0) = False) ->
                (w' : BWord (S k)) -> InWord w' p (WLeaf x val) ->
                InWord w' p (WNode Nothing WEmpty (WLeaf (prim__shr_Bits64 x 1) val))
leafAtRight eq0 eqb w' (eq, pv) = rewrite trans eq (sym (leafEqRight eq0 eqb)) in (Refl, pv)

total
0 leafFromRight : {0 k : Nat} -> {0 v : Type} -> {0 p : v -> Type} ->
                  {0 x : Bits64} -> {0 val : v} ->
                  (0 eq0 : (x == 0) = False) -> (0 eqb : (bAnd x 1 == 0) = False) ->
                  (w' : BWord (S k)) ->
                  InWord w' p (WNode Nothing WEmpty (WLeaf (prim__shr_Bits64 x 1) val)) ->
                  InWord w' p (WLeaf x val)
leafFromRight _ _ BZero e = absurd e
leafFromRight _ _ (B0 _) e = absurd e
leafFromRight eq0 eqb (B1 _) (eq', pv) = (trans (cong B1 eq') (leafEqRight eq0 eqb), pv)

data SplitLeaf : (0 k : Nat) -> (0 x : Bits64) -> (0 val : v) -> Type where
  MkSplit : {0 k : Nat} -> {0 v : Type} -> {0 x : Bits64} -> {0 val : v} ->
            (mv : Maybe v) -> (l, r : WordTrie k v) ->
            (0 toNode : {0 p : v -> Type} -> (w' : BWord (S k)) ->
                        InWord w' p (WLeaf x val) -> InWord w' p (WNode mv l r)) ->
            (0 fromNode : {0 p : v -> Type} -> (w' : BWord (S k)) ->
                          InWord w' p (WNode mv l r) -> InWord w' p (WLeaf x val)) ->
            SplitLeaf k x val

total
expandLeaf : {k : Nat} -> (x : Bits64) -> (val : v) -> SplitLeaf k x val
expandLeaf x val with (x == 0) proof eq0
  _ | True = MkSplit (Just val) WEmpty WEmpty (leafAtZero eq0) (leafFromZero eq0)
  _ | False with (bAnd x 1 == 0) proof eqb
    _ | True = MkSplit Nothing (WLeaf (prim__shr_Bits64 x 1) val) WEmpty
                       (leafAtLeft eq0 eqb) (leafFromLeft eq0 eqb)
    _ | False = MkSplit Nothing WEmpty (WLeaf (prim__shr_Bits64 x 1) val)
                        (leafAtRight eq0 eqb) (leafFromRight eq0 eqb)

data RowTrie : (0 cap, len, r : Nat) -> Type where
  REmpty : RowTrie cap len r
  RHere : RowTrie cap len Z
  RLazy : (done : Nat) -> (0 fits : done + r = len) -> BitGraph len -> RowTrie cap len r
  RStep : WordTrie cap (WordTrie cap (RowTrie cap len r)) -> RowTrie cap len (S r)

total
0 InRows : {cap, len, r : Nat} -> RowKey cap r -> RowTrie cap len r -> Type
InRows _ REmpty = Void
InRows rs (RLazy done fits g) = (rs = rowsFrom done r fits g)
InRows [] RHere = ()
InRows ((wLe, wLt) :: rs) (RStep t) = InWord wLe (InWord wLt (InRows rs)) t

data RowsIns : {0 cap, len, r : Nat} -> (0 rs : RowKey cap r) -> RowTrie cap len r -> Type where
  RowsHas : {0 cap, len, r : Nat} -> {0 rs : RowKey cap r} -> {0 t : RowTrie cap len r} ->
            (0 prf : InRows rs t) -> RowsIns {cap} {len} {r} rs t
  RowsNew : {0 cap, len, r : Nat} -> {0 rs : RowKey cap r} -> {0 t : RowTrie cap len r} ->
            (0 absent : Not (InRows rs t)) ->
            (trie : RowTrie cap len r) ->
            (0 added : InRows rs trie) ->
            (0 kept : (rs' : RowKey cap r) -> InRows rs' t -> InRows rs' trie) ->
            RowsIns {cap} {len} {r} rs t

data LtIns : {0 cap, len, r, k : Nat} -> (0 bw : BWord k) -> (0 rs : RowKey cap r) ->
             WordTrie k (RowTrie cap len r) -> Type where
  LtHas : {0 cap, len, r, k : Nat} -> {0 bw : BWord k} -> {0 rs : RowKey cap r} ->
          {0 t : WordTrie k (RowTrie cap len r)} ->
          (0 prf : InWord bw (InRows rs) t) -> LtIns {cap} {len} {r} {k} bw rs t
  LtNew : {0 cap, len, r, k : Nat} -> {0 bw : BWord k} -> {0 rs : RowKey cap r} ->
          {0 t : WordTrie k (RowTrie cap len r)} ->
          (0 absent : Not (InWord bw (InRows rs) t)) ->
          (trie : WordTrie k (RowTrie cap len r)) ->
          (0 added : InWord bw (InRows rs) trie) ->
          (0 kept : (bw' : BWord k) -> (rs' : RowKey cap r) ->
                    InWord bw' (InRows rs') t -> InWord bw' (InRows rs') trie) ->
          LtIns {cap} {len} {r} {k} bw rs t

data LeIns : {0 cap, len, r, k : Nat} -> (0 be : BWord k) -> (0 bw : BWord cap) -> (0 rs : RowKey cap r) ->
             WordTrie k (WordTrie cap (RowTrie cap len r)) -> Type where
  LeHas : {0 cap, len, r, k : Nat} -> {0 be : BWord k} -> {0 bw : BWord cap} -> {0 rs : RowKey cap r} ->
          {0 t : WordTrie k (WordTrie cap (RowTrie cap len r))} ->
          (0 prf : InWord be (InWord bw (InRows rs)) t) -> LeIns {cap} {len} {r} {k} be bw rs t
  LeNew : {0 cap, len, r, k : Nat} -> {0 be : BWord k} -> {0 bw : BWord cap} -> {0 rs : RowKey cap r} ->
          {0 t : WordTrie k (WordTrie cap (RowTrie cap len r))} ->
          (0 absent : Not (InWord be (InWord bw (InRows rs)) t)) ->
          (trie : WordTrie k (WordTrie cap (RowTrie cap len r))) ->
          (0 added : InWord be (InWord bw (InRows rs)) trie) ->
          (0 kept : (be' : BWord k) -> (bw' : BWord cap) -> (rs' : RowKey cap r) ->
                    InWord be' (InWord bw' (InRows rs')) t -> InWord be' (InWord bw' (InRows rs')) trie) ->
          LeIns {cap} {len} {r} {k} be bw rs t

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

mutual
  total
  insertRows : {cap, len : Nat} -> (done, left : Nat) -> (0 fits : done + left = len) ->
               (g : BitGraph len) -> (t : RowTrie cap len left) ->
               RowsIns {cap} {len} {r = left} (rowsFrom done left fits g) t
  insertRows _ Z _ _ REmpty = RowsNew id RHere () (\_, e => absurd e)
  insertRows _ Z _ _ RHere = RowsHas ()
  insertRows _ Z _ _ (RLazy _ _ _) = RowsHas Refl
  insertRows done (S left) fits g REmpty =
    RowsNew id (RLazy done fits g) Refl (\_, e => absurd e)
  insertRows done (S left) fits g (RLazy done1 fits1 g1) with (index1 g (finAt done left fits))
    _ | r2 with (index1 g1 (finAt done1 left fits1)) proof eqr1
      _ | r1 =
        case insertRowLe cap r2.le r2.lt (S done) left (trans (plusSuccRightSucc done left) fits) g
                         (WLeaf r1.le (WLeaf r1.lt (RLazy (S done1) (trans (plusSuccRightSucc done1 left) fits1) g1))) of
          LeHas prf =>
            RowsHas (stepToLazy done1 fits1 g1 ((toBWord cap r2.le, toBWord cap r2.lt) :: rowsFrom (S done) left (trans (plusSuccRightSucc done left) fits) g)
                                (rewrite eqr1 in prf))
          LeNew absent t' added kept =>
            RowsNew (\e => absent (rewrite sym eqr1 in lazyToStep done1 fits1 g1
                                             ((toBWord cap r2.le, toBWord cap r2.lt) :: rowsFrom (S done) left (trans (plusSuccRightSucc done left) fits) g) e))
                    (RStep t') added
                    (\rs', e => case rs' of
                       ((be', bw') :: rest) =>
                         kept be' bw' rest (rewrite sym eqr1 in lazyToStep done1 fits1 g1 ((be', bw') :: rest) e))
  insertRows done (S left) fits g (RStep t) with (index1 g (finAt done left fits))
    _ | r2 =
      case insertRowLe cap r2.le r2.lt (S done) left (trans (plusSuccRightSucc done left) fits) g t of
        LeHas prf => RowsHas prf
        LeNew absent t' added kept =>
          RowsNew absent (RStep t') added
                  (\rs', e => case rs' of ((be', bw') :: rest) => kept be' bw' rest e)

  total
  insertLeNode : {cap, len : Nat} -> (k : Nat) -> (xLe, xLt : Bits64) ->
                 (done, left : Nat) -> (0 fits : done + left = len) ->
                 (g : BitGraph len) ->
                 (mv : Maybe (WordTrie cap (RowTrie cap len left))) ->
                 (l, r : WordTrie k (WordTrie cap (RowTrie cap len left))) ->
                 LeIns {cap} {len} {r = left} {k = S k}
                       (toBWord (S k) xLe) (toBWord cap xLt) (rowsFrom done left fits g) (WNode mv l r)
  insertLeNode k xLe xLt done left fits g mv l r with (xLe == 0)
    _ | True = case mv of
      Nothing =>
        LeNew id (WNode (Just (WLeaf xLt (RLazy done fits g))) l r) (Refl, Refl)
              (\be', _, _, e => keepAtZero absurd be' e)
      Just sub =>
        case insertRowLt cap xLt done left fits g sub of
          LtHas prf => LeHas prf
          LtNew absent sub' added kept =>
            LeNew absent (WNode (Just sub') l r) added
                  (\be', bw', rs', e => keepAtZero (kept bw' rs') be' e)
    _ | False with (bAnd xLe 1 == 0)
      _ | True =
        case insertRowLe k (prim__shr_Bits64 xLe 1) xLt done left fits g l of
          LeHas prf => LeHas prf
          LeNew absent l' added kept =>
            LeNew absent (WNode mv l' r) added
                  (\be', bw', rs', e => keepAtLeft (\w', ev => kept w' bw' rs' ev) be' e)
      _ | False =
        case insertRowLe k (prim__shr_Bits64 xLe 1) xLt done left fits g r of
          LeHas prf => LeHas prf
          LeNew absent r' added kept =>
            LeNew absent (WNode mv l r') added
                  (\be', bw', rs', e => keepAtRight (\w', ev => kept w' bw' rs' ev) be' e)

  total
  insertRowLe : {cap, len : Nat} -> (k : Nat) -> (xLe, xLt : Bits64) ->
                (done, left : Nat) -> (0 fits : done + left = len) ->
                (g : BitGraph len) ->
                (t : WordTrie k (WordTrie cap (RowTrie cap len left))) ->
                LeIns {cap} {len} {r = left} {k} (toBWord k xLe) (toBWord cap xLt) (rowsFrom done left fits g) t
  insertRowLe _ xLe xLt done left fits g WEmpty =
    LeNew id (WLeaf xLe (WLeaf xLt (RLazy done fits g))) (Refl, (Refl, Refl)) (\_, _, _, e => absurd e)
  insertRowLe Z _ xLt done left fits g (WLeaf x1 sub1) =
    case insertRowLt cap xLt done left fits g sub1 of
      LtHas prf => LeHas (Refl, prf)
      LtNew absent sub' added kept =>
        LeNew (\(_, p) => absent p) (WLeaf x1 sub') (Refl, added)
              (\be', bw', rs', (eq, p) => (eq, kept bw' rs' p))
  insertRowLe (S k) xLe xLt done left fits g (WLeaf x1 sub1) =
    let MkSplit mv l r toN fromN = expandLeaf x1 sub1 in
    case insertLeNode k xLe xLt done left fits g mv l r of
      LeHas prf => LeHas (fromN _ prf)
      LeNew absent t' added kept =>
        LeNew (\e => absent (toN _ e)) t' added
              (\be', bw', rs', e => kept be' bw' rs' (toN be' e))
  insertRowLe (S k) xLe xLt done left fits g (WNode mv l r) =
    insertLeNode k xLe xLt done left fits g mv l r

  total
  insertLtNode : {cap, len : Nat} -> (k : Nat) -> (xLt : Bits64) ->
                 (done, left : Nat) -> (0 fits : done + left = len) ->
                 (g : BitGraph len) ->
                 (mv : Maybe (RowTrie cap len left)) ->
                 (l, r : WordTrie k (RowTrie cap len left)) ->
                 LtIns {cap} {len} {r = left} {k = S k}
                       (toBWord (S k) xLt) (rowsFrom done left fits g) (WNode mv l r)
  insertLtNode k xLt done left fits g mv l r with (xLt == 0)
    _ | True = case mv of
      Nothing =>
        LtNew id (WNode (Just (RLazy done fits g)) l r) Refl
              (\bw', _, e => keepAtZero absurd bw' e)
      Just sub =>
        case insertRows done left fits g sub of
          RowsHas prf => LtHas prf
          RowsNew absent sub' added kept =>
            LtNew absent (WNode (Just sub') l r) added
                  (\bw', rs', e => keepAtZero (kept rs') bw' e)
    _ | False with (bAnd xLt 1 == 0)
      _ | True =
        case insertRowLt k (prim__shr_Bits64 xLt 1) done left fits g l of
          LtHas prf => LtHas prf
          LtNew absent l' added kept =>
            LtNew absent (WNode mv l' r) added
                  (\bw', rs', e => keepAtLeft (\w', ev => kept w' rs' ev) bw' e)
      _ | False =
        case insertRowLt k (prim__shr_Bits64 xLt 1) done left fits g r of
          LtHas prf => LtHas prf
          LtNew absent r' added kept =>
            LtNew absent (WNode mv l r') added
                  (\bw', rs', e => keepAtRight (\w', ev => kept w' rs' ev) bw' e)

  total
  insertRowLt : {cap, len : Nat} -> (k : Nat) -> (xLt : Bits64) ->
                (done, left : Nat) -> (0 fits : done + left = len) ->
                (g : BitGraph len) ->
                (t : WordTrie k (RowTrie cap len left)) ->
                LtIns {cap} {len} {r = left} {k} (toBWord k xLt) (rowsFrom done left fits g) t
  insertRowLt _ xLt done left fits g WEmpty =
    LtNew id (WLeaf xLt (RLazy done fits g)) (Refl, Refl) (\_, _, e => absurd e)
  insertRowLt Z _ done left fits g (WLeaf x1 sub1) =
    case insertRows done left fits g sub1 of
      RowsHas prf => LtHas (Refl, prf)
      RowsNew absent sub' added kept =>
        LtNew (\(_, p) => absent p) (WLeaf x1 sub') (Refl, added)
              (\bw', rs', (eq, p) => (eq, kept rs' p))
  insertRowLt (S k) xLt done left fits g (WLeaf x1 sub1) =
    let MkSplit mv l r toN fromN = expandLeaf x1 sub1 in
    case insertLtNode k xLt done left fits g mv l r of
      LtHas prf => LtHas (fromN _ prf)
      LtNew absent t' added kept =>
        LtNew (\e => absent (toN _ e)) t' added
              (\bw', rs', e => kept bw' rs' (toN bw' e))
  insertRowLt (S k) xLt done left fits g (WNode mv l r) =
    insertLtNode k xLt done left fits g mv l r

0 SeenKey : (m, cap, len : Nat) -> Type
SeenKey m cap len = (BWord m, RowKey cap len)

0 RowsCovered : {cap, len : Nat} -> List (RowKey cap len) -> RowTrie cap len len -> Type
RowsCovered seen trie = (gk : RowKey cap len) -> Elem gk seen -> InRows gk trie

0 rowsCoveredStep : {cap, len : Nat} -> (0 gk : RowKey cap len) -> {0 t, t' : RowTrie cap len len} ->
                    (0 added : InRows gk t') ->
                    (0 kept : (gk' : RowKey cap len) -> InRows gk' t -> InRows gk' t') ->
                    {0 seen : List (RowKey cap len)} -> RowsCovered seen t ->
                    RowsCovered (gk :: seen) t'
rowsCoveredStep _ added _ _ _ Here = added
rowsCoveredStep _ _ kept cov gk' (There e) = kept gk' (cov gk' e)

0 SeenCovered : {m, cap, len : Nat} -> List (SeenKey m cap len) -> WordTrie m (RowTrie cap len len) -> Type
SeenCovered seen trie = (k : SeenKey m cap len) -> Elem k seen -> InWord (fst k) (InRows (snd k)) trie

0 seenCoveredStep : {m, cap, len : Nat} -> (0 hk : BWord m) -> (0 gk : RowKey cap len) ->
                    {0 t, t' : WordTrie m (RowTrie cap len len)} ->
                    (0 added : InWord hk (InRows gk) t') ->
                    (0 kept : (hk' : BWord m) -> (gk' : RowKey cap len) ->
                              InWord hk' (InRows gk') t -> InWord hk' (InRows gk') t') ->
                    {0 seen : List (SeenKey m cap len)} -> SeenCovered seen t ->
                    SeenCovered ((hk, gk) :: seen) t'
seenCoveredStep _ _ added _ _ _ Here = added
seenCoveredStep _ _ _ kept cov (hk', gk') (There e) = kept hk' gk' (cov (hk', gk') e)

------------------------------------------------------------------------
-- The loops of a component

||| A walk of calls from the function `from` to the function `to`, over a
||| graph of `len` bit-rows: its graph, and the calls it makes. The ends are
||| in the type, so that walks join only end to start (`andThen`).
data Walk : (len : Nat) -> (from, to : Fin m) -> Type where
  MkWalk : (graph : BitGraph len) -> (path : CallPath) -> Walk len from to

total
pathOf : Walk len from to -> CallPath
pathOf (MkWalk _ p) = p

total
graphOf : Walk len from to -> BitGraph len
graphOf (MkWalk g _) = g

||| A walk from `a` to `b`, then one from `b` to `c`: the walk from `a` to `c`.
total
andThen : {len : Nat} -> Width len -> Walk len a b -> Walk len b c -> Walk len a c
andThen w (MkWalk ab p) (MkWalk bc q) = MkWalk (composeGraph w ab bc) (Then p q)

||| What going round a loop with the walk `g` does, judged by its powers from
||| `p` on. Since the cyclic subsemigroup `<g>` has a unique idempotent, any
||| idempotent power (`p * p == p`) settles the loop immediately: if it
||| decreases some argument, the loop terminates; otherwise it is endless.
total
powers : {len : Nat} -> (cap : Nat) -> (w : Width len) -> (g : Walk len f f) ->
         (0 seen : List (RowKey cap len)) -> (0 nd : NoDup seen) ->
         (trie : RowTrie cap len len) -> (0 cov : RowsCovered seen trie) ->
         (0 room : Nat) ->
         (0 fits : length seen + room = length (values {a = RowKey cap len})) ->
         (0 acc : Accessible LT room) ->
         (p : Walk len f f) -> Loops
powers cap w g seen nd trie cov room fits (Access rec) p =
  if isIdempotentGraph w (graphOf p)
    then if decreasesGraph w (graphOf p) then Decreasing else Endless (pathOf p)
    else
      case insertRows 0 len Refl (graphOf p) trie of
        RowsHas _ => Decreasing
        RowsNew absent trie' added kept =>
          let 0 notIn : Not (Elem (rowsFrom {cap} 0 len Refl (graphOf p)) seen) = \e => absent (cov _ e)
              0 next = roomAfter nd notIn room fits
          in powers cap w g (rowsFrom {cap} 0 len Refl (graphOf p) :: seen) (notIn :: nd)
                    trie' (rowsCoveredStep (rowsFrom {cap} 0 len Refl (graphOf p)) added kept cov)
                    (fst next) (snd (snd next))
                    (rec (fst next) (rewrite fst (snd next) in reflexive))
                    (andThen w p g)

||| What going round a loop with this walk, from a function to itself, does.
total
roundTrip : {len : Nat} -> (cap : Nat) -> Width len -> Walk len f f -> Loops
roundTrip cap w g =
  if isIdempotentGraph w (graphOf g)
    then if decreasesGraph w (graphOf g) then Decreasing else Endless (pathOf g)
    else
      let g2 = composeGraph w (graphOf g) (graphOf g)
          0 notInNil : Not (Elem (rowsFrom {cap} 0 len Refl (graphOf g)) []) = \case _ impossible
          0 next = roomAfter {a = RowKey cap len} {xs = []} [] notInNil (length (values {a = RowKey cap len})) Refl
          0 cov1 : RowsCovered [rowsFrom {cap} 0 len Refl (graphOf g)] (RLazy 0 Refl (graphOf g)) = \_, Here => Refl
      in powers cap w g [rowsFrom {cap} 0 len Refl (graphOf g)] (notInNil :: [])
                (RLazy 0 Refl (graphOf g)) cov1
                (fst next) (snd (snd next)) (wellFounded _)
                (MkWalk g2 (Then (pathOf g) (pathOf g)))

||| What the loop a walk from `f` to `h` closes does.
total
closes : {m, len : Nat} -> (cap : Nat) -> Width len -> (f, h : Fin m) -> Walk len f h -> Loops
closes cap w f h x =
  if finToNat h == finToNat f
    then case decEq h f of
           Yes back => roundTrip cap w (replace {p = Walk len f} back x)
           No _ => Decreasing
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

||| What the loops through `f` do, given the calls of its component.
||| Each function keeps only its weakest walks in a flat linear array
||| (`LArray [<m]`), queried and updated in O(1) via bit-parallel dominance.
||| Only walks that pass dominance enter `trie`, supplying the erased
||| `Not (Elem key seen)` proof for well-founded termination.
total
search : {m, len : Nat} -> (cap : Nat) -> (w : Width len) -> (f : Fin m) ->
         (out : Array.Core.Vector m (List (Fin m, BitGraph len, CallPath))) ->
         (0 seen : List (SeenKey m cap len)) -> (0 nd : NoDup seen) ->
         (trie : WordTrie m (RowTrie cap len len)) -> (0 cov : SeenCovered seen trie) ->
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
             let hBits : Bits64 = cast (finToNat h)
             in case insertRowLt m hBits 0 len Refl g trie of
                  LtHas _ => search cap w f out seen nd trie cov kept1 room fits (Access rec) todo
                  LtNew absent trie' added keepOld =>
                    let 0 notIn : Not (Elem (toBWord m hBits, rowsFrom {cap} 0 len Refl g) seen) = \e => absent (cov _ e)
                        0 next = roomAfter nd notIn room fits
                        kept2 = LArray.write1 kept1 h ((g, p) :: dropCovered len g es)
                        nextTodo = prependCalls w walk (index1 out h) todo
                    in search cap w f out ((toBWord m hBits, rowsFrom {cap} 0 len Refl g) :: seen) (notIn :: nd)
                              trie' (seenCoveredStep (toBWord m hBits) (rowsFrom {cap} 0 len Refl g) added keepOld cov)
                              kept2 (fst next) (snd (snd next))
                              (rec (fst next) (rewrite fst (snd next) in reflexive))
                              nextTodo

||| The arguments the resolved internal calls of a component speak of: one
||| past the largest position any of them names.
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
      let entry = (j, graphOfChange w ch, Call loc (index1 names j)) in
      fill rest (LArray.modify1 arr i (entry ::))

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
              _ => unrestricted (LArray.withArray [<m] [] (\kept =>
                     search cap w f out [] [] WEmpty (\_, e => absurd e) kept _ Refl (wellFounded _)
                            (initialTodo startCalls)))
  in (nm, res) :: searchAll cap w out (S done) left next nms

||| For each function of a strongly connected component of the call graph,
||| given the calls its functions make (the caller, and the call: the
||| callee, how each argument of the callee relates to the caller's, and
||| where it is made), what the loops through it do. A loop never leaves
||| its component, so a call out of it is no part of the answer.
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
      let idOf = replace {p = \k => NameMap (Fin k)} eq (indexNames mems)
          names = replace {p = \k => Array.Core.Vector k Name} eq (Array.fromList mems)
          revResolved = foldl (resolve idOf) [] calls
          n = argCountResolved revResolved
      in if n <= 64
           then let w = Narrow n
                    out = buildCalls w names revResolved
                in searchAll n w out 0 m Refl mems
           else let w = Wide n (wordsFor n)
                    out = buildCalls w names revResolved
                in searchAll 64 w out 0 m Refl mems

||| What the search finds of the loops through each function of a
||| component.
componentLoops : Component -> List (Name, Loops)
componentLoops comp = loopsTerminate comp.calls comp.members

||| The function a failed check reports, and its loop that goes round for
||| ever: of every function with such a loop, the greatest by its name's
||| content, so that the report depends neither on the order the components
||| are searched in nor on the session.
reported : List (Name, Loops) -> Maybe (Name, CallPath)
reported = foldl pick Nothing
  where
    pick : Maybe (Name, CallPath) -> (Name, Loops) -> Maybe (Name, CallPath)
    pick found (_, Decreasing) = found
    pick Nothing (g, Endless loop) = Just (g, loop)
    pick (Just (h, other)) (g, Endless loop)
        = case contentOrder g h of
               GT => Just (g, loop)
               _ => Just (h, other)

------------------------------------------------------------------------
-- The check

||| The names references hold outside `assert_total`. An expression under
||| it is asserted to terminate, so what it names is no reason for its
||| function not to, as a call there is none (`findSC`), and as the
||| coverage check reads references (`Coverage.getNonCoveringRefs`).
unasserted : NameMap Bool -> List Name
unasserted = foldlNames (\acc, n, underAssert => if underAssert then acc else n :: acc) []

||| The names a definition refers to outside `assert_total`, with those of
||| its case blocks, which are checked as part of it.
addCases : {auto c : Ref Ctxt Defs} -> List Name -> Core (List Name)
addCases ns = go empty ns
  where
    go : NameMap () -> List Name -> Core (List Name)
    go all [] = pure (keys all)
    go all (n :: ns)
        = case lookup n all of
             Just _ => go all ns
             Nothing =>
               if caseFn !(getFullName n)
                  then case !(lookupReached n) of
                            Just def => go (insert n () all) (unasserted (refersTo def) ++ ns)
                            Nothing => go (insert n () all) ns
                  else go (insert n () all) ns

||| Records as terminating the functions a successful search visited whose
||| verdict no later check could change, so that no later check searches
||| them again. A visited function's own check would search a part of this
||| search's graph, which has no loop, and would find each name it refers
||| to as it is then. That is the same verdict when every such name is
||| settled: terminating already, a primitive, which has no body to call
||| from, or settled here. Settled here are the visited functions, and the
||| functions they refer to that make no call of their own, whose names are
||| all settled: a function no call leaves has its own check follow none,
||| so that check meets no loop and no path, and finds it terminating
||| exactly when what it refers to is. Such are a case block, which is
||| checked inline, as part of the function that matches, and a solved
||| metavariable, whose solution is read where its term stands. A function
||| that is not defined yet, a constructor whose type's positivity is not
||| checked yet, or a reference to an unchecked function that makes calls,
||| outside the search (in a binder's type, under `assert_total`, or a
||| guarded `Delay`) may still become non-terminating, and so does
||| everything that refers to one.
settle : {auto c : Ref Ctxt Defs} -> List Name -> Core ()
settle visited
    = do let seen = Libraries.Data.NameMap.fromList (map (\n => (n, ())) visited)
         deps <- explore seen visited empty
         let entries = NameMap.toList deps
         let idOf = indexEntries entries
         let unsettledVec = propagateUnsettled entries idOf
         markSettled 0 (length entries) Refl entries unsettledVec
  where
    -- A definition outside Idris: a builtin, an `%extern` or a `%foreign`
    -- one. It is that from its declaration on, and has no body, so its own
    -- check reads no call and no reference.
    primitive : Def -> Bool
    primitive (Builtin _) = True
    primitive (ExternDef _) = True
    primitive (ForeignDef _ _) = True
    primitive _ = False

    -- A function whose own check follows no call: one whose size-change
    -- graph holds none. A case block's calls are its parent's, read into
    -- the parent's graph, and a metavariable's are never read into one, so
    -- neither has a graph of its own.
    callFree : GlobalDef -> Bool
    callFree d = case definition d of
      PMDef {} => isNil d.sizeChange
      _ => False

    -- The functions and case blocks a function's verdict depends on, or
    -- Nothing when it depends on a name that is not settled: those it
    -- names itself. A case block it names is one of them, explored with
    -- its own (`explore`), so what a nest of blocks reaches is read once,
    -- a block at a time, and is unsettled for the function through the
    -- block (`spread`), however deep the nest.
    dependencies : NameMap () -> Name -> Core (Maybe (List Name))
    dependencies seen n
        = do Just def <- lookupReached n
               | Nothing => pure Nothing
             let PMDef {} = definition def
               | d => pure (if primitive d then Just [] else Nothing)
             go (keys (refersTo def) ++ map (\(MkSCCall g _ _) => g) def.sizeChange) []
      where
        go : List Name -> List Name -> Core (Maybe (List Name))
        go [] acc = pure (Just acc)
        go (r :: rs) acc
            = do -- A name that is no definition, a variable, waits on
                 -- nothing.
                 Just d <- lookupReached r
                   | Nothing => go rs acc
                 case isTerminating (totality d) of
                      IsTerminating => go rs acc
                      NotTerminating _ => pure Nothing
                      Unchecked =>
                        if isJust (lookup d.fullname seen) || callFree d
                           then go rs (d.fullname :: acc)
                           else if primitive (definition d)
                                   then go rs acc
                                   else pure Nothing

    -- Every function and case block reached, with what it depends on.
    explore : NameMap () -> List Name -> NameMap (Maybe (List Name)) ->
              Core (NameMap (Maybe (List Name)))
    explore seen [] acc = pure acc
    explore seen (n :: ns) acc
        = case lookup n acc of
               Just _ => explore seen ns acc
               Nothing => do
                 ds <- dependencies seen n
                 explore seen (fromMaybe [] ds ++ ns) (insert n ds acc)

    indexEntries : (es : List (Name, Maybe (List Name))) -> NameMap (Fin (length es))
    indexEntries es = go 0 es Refl empty
      where
        go : (done : Nat) -> (ys : List (Name, Maybe (List Name))) ->
             (0 _ : done + length ys = length es) ->
             NameMap (Fin (length es)) -> NameMap (Fin (length es))
        go _ [] _ acc = acc
        go done ((n, _) :: ys) fits acc =
          let 0 next = trans (plusSuccRightSucc done (length ys)) fits
              i = finAt done (length ys) fits
          in go (S done) ys next (insert n i acc)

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
          i = finAt done (length es) fits
      in buildUsers idOf (S done) es next (i :: seeds) arr
    buildUsers idOf done ((_, Just ds) :: es) fits seeds arr =
      let 0 next = trans (plusSuccRightSucc done (length es)) fits
          i = finAt done (length es) fits
      in buildUsers idOf (S done) es next seeds (addUsers idOf i ds arr)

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

    spreadFrom : {m : Nat} ->
                 (1 _ : Res (List (Fin m)) (const (LArray [<m] (List (Fin m))))) ->
                 !* (Array.Core.Vector m Bool)
    spreadFrom (seeds # users1) =
      LArray.withArray [<m] False (\unsettled0 => spreadDense seeds users1 unsettled0)

    propagateUnsettled : (es : List (Name, Maybe (List Name))) ->
                         NameMap (Fin (length es)) ->
                         Array.Core.Vector (length es) Bool
    propagateUnsettled es idOf =
      unrestricted (LArray.withArray [<length es] (the (List (Fin (length es))) []) (\users0 =>
        spreadFrom (buildUsers idOf 0 es Refl [] users0)))

    markSettled : {m : Nat} -> (done, left : Nat) -> (0 _ : done + left = m) ->
                  List (Name, Maybe (List Name)) -> Array.Core.Vector m Bool -> Core ()
    markSettled _ Z _ _ _ = pure ()
    markSettled _ (S _) _ [] _ = pure ()
    markSettled done (S left) fits ((n, _) :: rest) unsettledVec = do
      let 0 next = trans (plusSuccRightSucc done left) fits
          i = finAt done left fits
      when (not (index1 unsettledVec i)) $
        setReachedTerminating EmptyFC n IsTerminating
      markSettled (S done) left next rest unsettledVec

||| Whether a function terminates: every function it reaches that is not
||| checked yet is searched, each component on its own, for a loop that
||| goes round for ever. One through the function itself is its own; one
||| elsewhere is that function's, and the function is not terminating for
||| reaching it.
export
calcTerminating : {auto c : Ref Ctxt Defs} ->
                  FC -> Name -> Core Terminating
calcTerminating loc n
    = do defs <- get Ctxt
         logC "totality.termination.calc" 7 $ do pure $ "Calculating termination: " ++ show !(toFullNames n)
         Just def <- lookupCtxtExact n (gamma defs)
           | Nothing => throw (UndefinedName loc n)
         -- The names a map holds, so each once; those outside
         -- `assert_total`, whose expression is asserted to terminate.
         IsTerminating <- totRefs !(addCases (unasserted (refersTo def)))
           | bad => pure bad
         Right (work, pred) <- initWork def
           | Left bad => pure bad
         let Nothing = reported (components work >>= componentLoops)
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
