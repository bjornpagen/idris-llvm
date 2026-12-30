-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The reverse-edge worklist computes that maximal table for each declaration set.
module UOp.Proofs.Value.Propagation

import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Proofs.Value.Immutable
import UOp.Proofs.Value.Visit
import UOp.Typed
import UOp.Types

%default total

0 notHeadFalse : (a, b : Nat) -> (rest : List Nat) -> (a = b -> Void) ->
                 elem a (b :: rest) = False -> elem a rest = False
notHeadFalse a b rest neq h with (a == b) proof eq
  _ | True  = absurd (neq (natEqSound a b eq))
  _ | False = h

0 isJustMap : (f : a -> b) -> (m : Maybe a) -> isJust (map f m) = isJust m
isJustMap _ Nothing  = Refl
isJustMap _ (Just _) = Refl

0 isJustTrueSome : {0 a : Type} -> (m : Maybe a) -> isJust m = True -> (x : a ** m = Just x)
isJustTrueSome Nothing  h = absurd h
isJustTrueSome (Just x) _ = (x ** Refl)

0 isNothingOfFalse : (m : Maybe a) -> isJust m = False -> m = Nothing
isNothingOfFalse Nothing  _ = Refl
isNothingOfFalse (Just _) h = absurd h

-- Single indexed source-table parity, soundness, completeness, and uniqueness
-- reusing `UOp.SumIndex.{lookupRow, stBuildUnique, stLookupBuildUnique, stBuildUniqueLookupElem, stLookupBuildUniqueElem, stBuildUniqueUnique}`.
public export
0 sumsTypeEnv : List (Nat, List (List Ty)) -> TypeEnv
sumsTypeEnv = MkTypeEnv . map (\(sid, cs) => MkSumMeta sid cs False)

0 mapJustInv : {0 f : a -> b} -> (m : Maybe a) -> {0 y : b} ->
               map f m = Just y -> (x : a ** (m = Just x, f x = y))
mapJustInv Nothing  h = absurd h
mapJustInv (Just x) h = (x ** (Refl, justEqInj h))

0 lookupSumMapMeta : (q : Nat) -> (f : (Nat, List (List Ty)) -> SumMeta) ->
                     ((k : Nat) -> (cs : List (List Ty)) -> f (k, cs) = MkSumMeta k cs False) ->
                     (ss : List (Nat, List (List Ty))) ->
                     lookupSum q (map f ss) = map (\cs => MkSumMeta q cs False) (lookupRow q ss)
lookupSumMapMeta _ _ _ [] = Refl
lookupSumMapMeta q f hf ((k, cs) :: rest) =
  rewrite hf k cs in case decEq k q of
    Yes Refl => rewrite natEqSelf k in Refl
    No neq   => rewrite natNeqBoolFalse k q neq in lookupSumMapMeta q f hf rest

0 lookupSumRowEq : (q : Nat) -> (ss : List (Nat, List (List Ty))) ->
                   lookupSum q (sumsTypeEnv ss).sums = map (\cs => MkSumMeta q cs False) (lookupRow q ss)
lookupSumRowEq q ss = lookupSumMapMeta q (\(sid, cs) => MkSumMeta sid cs False) (\_, _ => Refl) ss

public export
record SourceSumTable (0 ss : List (Nat, List (List Ty))) (0 base : SumTree (List (List Ty))) where
  constructor MkSourceSumTable
  0 built : stBuildUnique ss = Right base
  0 baseEq : (q : Nat) -> stLookup q base = lookupRow q ss
  0 envParity : (q : Nat) ->
    lookupSum q (sumsTypeEnv ss).sums = map (\cs => MkSumMeta q cs False) (stLookup q base)
  0 rowSound : (sid : Nat) -> (cs : List (List Ty)) -> Elem (sid, cs) ss ->
    stLookup sid base = Just cs
  0 rowComplete : (sid : Nat) -> (cs : List (List Ty)) ->
    stLookup sid base = Just cs -> Elem (sid, cs) ss
  0 rowUnique : (sid : Nat) -> (c1, c2 : List (List Ty)) ->
    Elem (sid, c1) ss -> Elem (sid, c2) ss -> c1 = c2

public export
0 indexSourceSums : (ss : List (Nat, List (List Ty))) ->
                    (0 base : SumTree (List (List Ty))) ->
                    (0 built : stBuildUnique ss = Right base) ->
                    SourceSumTable ss base
indexSourceSums ss base built =
  MkSourceSumTable built bEq ePar
    (stBuildUniqueLookupElem ss base built)
    (stLookupBuildUniqueElem ss base built)
    (stBuildUniqueUnique ss base built)
  where
    0 bEq : (q : Nat) -> stLookup q base = lookupRow q ss
    bEq q = stLookupBuildUnique ss base built q
    0 ePar : (q : Nat) ->
      lookupSum q (sumsTypeEnv ss).sums = map (\cs => MkSumMeta q cs False) (stLookup q base)
    ePar q = rewrite bEq q in lookupSumRowEq q ss

0 srcBaseJustEnv : {0 ss : List (Nat, List (List Ty))} -> {0 base : SumTree (List (List Ty))} ->
                   SourceSumTable ss base -> (q : Nat) -> (cs : List (List Ty)) ->
                   stLookup q base = Just cs ->
                   lookupSum q (sumsTypeEnv ss).sums = Just (MkSumMeta q cs False)
srcBaseJustEnv src q cs h = rewrite src.envParity q in rewrite h in Refl

-- Direct `ForcedBad` over `lookupRow` (zero redundant `RevEdgeFixedPoint` layer)
public export
data ForcedBad : List (Nat, List (List Ty)) -> Nat -> Type where
  FBDirect :
    lookupRow sid ss = Just cs ->
    inspectCtors ImmutableResult (\d, xs => Just (d :: xs)) cs Prelude.Nil = Nothing ->
    ForcedBad ss sid
  FBUndeclared :
    lookupRow sid ss = Just cs ->
    inspectCtors ImmutableResult (\d, xs => Just (d :: xs)) cs Prelude.Nil = Just deps ->
    elem d deps = True ->
    lookupRow d ss = Nothing ->
    ForcedBad ss sid
  FBDep :
    lookupRow sid ss = Just cs ->
    inspectCtors ImmutableResult (\d, xs => Just (d :: xs)) cs Prelude.Nil = Just deps ->
    elem d deps = True ->
    ForcedBad ss d ->
    ForcedBad ss sid

0 closedLookupOk :
  {0 ss : List (Nat, List (List Ty))} -> {0 base : SumTree (List (List Ty))} ->
  SourceSumTable ss base ->
  (cand : Nat -> Bool) -> ClosedSumTable ImmutableResult (sumsTypeEnv ss) cand ->
  (sid : Nat) -> (cs : List (List Ty)) ->
  cand sid = True -> lookupRow sid ss = Just cs ->
  inspectCtors ImmutableResult (sumTableVisit cand) cs () = Just ()
closedLookupOk _ cand cl sid cs hc lk =
  let (sm ** (lkC, okSm)) = cl sid hc
      eqSm = justEqInj (trans (sym lkC) (rewrite lookupSumRowEq sid ss in rewrite lk in Refl))
  in replace {p = \m => inspectCtors ImmutableResult (sumTableVisit cand) m.ctors () = Just ()} eqSm okSm

public export
0 forcedBadNotInClosed :
  (ss : List (Nat, List (List Ty))) -> {0 base : SumTree (List (List Ty))} ->
  (0 src : SourceSumTable ss base) ->
  (cand : Nat -> Bool) -> ClosedSumTable ImmutableResult (sumsTypeEnv ss) cand ->
  (sid : Nat) -> ForcedBad ss sid -> cand sid = False
forcedBadNotInClosed ss src cand cl sid fb with (cand sid) proof hc
  _ | False = Refl
  _ | True = case fb of
    FBDirect lkF hNone =>
      absurd (trans (sym (closedLookupOk src cand cl sid _ hc lkF))
                    (inspectCtorsImmDepsNone _ hNone (sumTableVisit cand) ()))
    FBUndeclared {d} lkF hDeps elD lkNone =>
      let okD = fst (inspectCtorsImmDepsTable _ _ hDeps cand) (closedLookupOk src cand cl sid _ hc lkF) d elD
          (_ ** (lkDC, _)) = cl d okD
      in absurd (trans (sym lkDC) (rewrite lookupSumRowEq d ss in rewrite lkNone in Refl))
    FBDep lkF hDeps elD fbD =>
      let okD = fst (inspectCtorsImmDepsTable _ _ hDeps cand) (closedLookupOk src cand cl sid _ hc lkF) _ elD
      in absurd (trans (sym okD) (forcedBadNotInClosed ss src cand cl _ fbD))

-- Concrete `SumTree` BFS invariant proof directly discharging `immutableTableExact`
0 GoodDomEq : SumTree (List (List Ty)) -> SumTree Bool -> Type
GoodDomEq base gd = (k : Nat) -> isJust (stLookup k gd) = isJust (stLookup k base)

0 RevSound : List (Nat, List (List Ty)) -> SumTree (List Nat) -> Type
RevSound ss rv =
  (u, p : Nat) -> elem p (fromMaybe [] (stLookup u rv)) = True ->
  (cs : List (List Ty) **
   (deps : List Nat **
    (lookupRow p ss = Just cs,
     inspectCtors ImmutableResult (\d, xs => Just (d :: xs)) cs Prelude.Nil = Just deps,
     elem u deps = True)))

0 RowChecked : SumTree (List (List Ty)) -> SumTree Bool -> SumTree (List Nat) -> (Nat, List (List Ty)) -> Type
RowChecked base gd rv (sid, cs) =
  stLookup sid gd = Just True ->
  (deps : List Nat **
   (inspectCtors ImmutableResult (\d, xs => Just (d :: xs)) cs Prelude.Nil = Just deps,
    (d : Nat) -> elem d deps = True ->
      (isJust (stLookup d base) = True,
       elem sid (fromMaybe [] (stLookup d rv)) = True)))

0 rowCheckedMono :
  {0 base : SumTree (List (List Ty))} -> {0 gd, gd' : SumTree Bool} -> {0 rv, rv' : SumTree (List Nat)} ->
  {0 row : (Nat, List (List Ty))} ->
  ((x : Nat) -> stLookup x gd' = Just True -> stLookup x gd = Just True) ->
  ((u, p : Nat) -> elem p (fromMaybe [] (stLookup u rv)) = True -> elem p (fromMaybe [] (stLookup u rv')) = True) ->
  RowChecked base gd rv row -> RowChecked base gd' rv' row
rowCheckedMono {row = (sid, cs)} tBack rMono rc hTrue =
  let (deps ** (hInsp, hDeps)) = rc (tBack sid hTrue)
  in (deps ** (hInsp, \d, el => let (decl, inR) = hDeps d el in (decl, rMono d sid inR)))

record DrainInv (0 ss : List (Nat, List (List Ty))) (0 base : SumTree (List (List Ty))) (0 rv : SumTree (List Nat)) (0 gd : SumTree Bool) (0 q : List Nat) where
  constructor MkDrainInv
  0 domEq : GoodDomEq base gd
  0 badSound : (u : Nat) -> stLookup u gd = Just False -> ForcedBad ss u
  0 queueBad : (u : Nat) -> elem u q = True -> stLookup u gd = Just False
  0 offQueueClosed : (u, p : Nat) -> stLookup u gd = Just False -> elem u q = False ->
                     elem p (fromMaybe [] (stLookup u rv)) = True -> stLookup p gd = Just False

record EnqueueBadRes (0 ss : List (Nat, List (List Ty))) (0 base : SumTree (List (List Ty))) (0 gd : SumTree Bool) (0 q : List Nat) (0 ps : List Nat) (0 gd' : SumTree Bool) (0 q' : List Nat) where
  constructor MkEnqueueBadRes
  0 domEq' : GoodDomEq base gd'
  0 falseMono : (x : Nat) -> stLookup x gd = Just False -> stLookup x gd' = Just False
  0 trueBack : (x : Nat) -> stLookup x gd' = Just True -> stLookup x gd = Just True
  0 queueSub : Subset q q'
  0 badSound' : (x : Nat) -> stLookup x gd' = Just False -> ForcedBad ss x
  0 queueBad' : (x : Nat) -> elem x q' = True -> stLookup x gd' = Just False
  0 newBadInQueue : (x : Nat) -> stLookup x gd' = Just False -> elem x q' = False ->
                    (stLookup x gd = Just False, elem x q = False)
  0 psMarked : (p : Nat) -> elem p ps = True -> stLookup p gd' = Just False

0 markFalseDomEq : (base : SumTree (List (List Ty))) -> (p : Nat) -> (gd : SumTree Bool) ->
                   GoodDomEq base gd -> GoodDomEq base (snd (stMarkFalse p gd))
markFalseDomEq _ p gd dom k = case decEq k p of
  Yes eq => rewrite eq in rewrite stLookupMarkFalseSame p gd in trans (isJustMap (\_ => False) (stLookup p gd)) (dom p)
  No neq => rewrite stLookupMarkFalseOther k p neq gd in dom k

0 eqTrueFromBoolEq : (m : Maybe Bool) -> (m == Just True) = True -> m = Just True
eqTrueFromBoolEq (Just True)  _ = Refl
eqTrueFromBoolEq (Just False) h = absurd h
eqTrueFromBoolEq Nothing      h = absurd h

0 mapConstFalseEq : (m : Maybe Bool) -> (m == Just True) = False -> map (\_ => False) m = m
mapConstFalseEq Nothing      _ = Refl
mapConstFalseEq (Just False) _ = Refl
mapConstFalseEq (Just True)  h = absurd h

0 mapConstTrueNotFalse : (m : Maybe a) -> map (\_ => True) m = Just False -> Void
mapConstTrueNotFalse Nothing  h = absurd h
mapConstTrueNotFalse (Just _) h = case h of {}

0 mapConstFalseNotTrue : (m : Maybe a) -> map (\_ => False) m = Just True -> Void
mapConstFalseNotTrue Nothing  h = absurd h
mapConstFalseNotTrue (Just _) h = case h of {}

0 elemFromMaybeMapConstNil : (m : Maybe a) -> (p : Nat) ->
                             elem p (fromMaybe (the (List Nat) []) (map (\_ => the (List Nat) []) m)) = True -> Void
elemFromMaybeMapConstNil Nothing  _ h = absurd h
elemFromMaybeMapConstNil (Just _) _ h = absurd h

0 finishEnqueueStep :
  {0 ss : List (Nat, List (List Ty))} -> {0 base : SumTree (List (List Ty))} ->
  {0 gd, gd1, gdF : SumTree Bool} -> {0 q, q1, qF, ps : List Nat} -> {0 p : Nat} ->
  (0 pNowFalse : stLookup p gd1 = Just False) ->
  (0 mono1 : (x : Nat) -> stLookup x gd = Just False -> stLookup x gd1 = Just False) ->
  (0 back1 : (x : Nat) -> stLookup x gd1 = Just True -> stLookup x gd = Just True) ->
  (0 qSub1 : Subset q q1) ->
  (0 newBad1 : (x : Nat) -> stLookup x gd1 = Just False -> elem x q1 = False -> (stLookup x gd = Just False, elem x q = False)) ->
  (0 ih : EnqueueBadRes ss base gd1 q1 ps gdF qF) ->
  EnqueueBadRes ss base gd q (p :: ps) gdF qF
finishEnqueueStep pNowFalse mono1 back1 qSub1 newBad1 ih =
  MkEnqueueBadRes ih.domEq' (\x, hx => ih.falseMono x (mono1 x hx)) (\x, hx => back1 x (ih.trueBack x hx))
    (subTrans qSub1 ih.queueSub) ih.badSound' ih.queueBad'
    (\x, hx, notIn => let (hx1, notQ1) = ih.newBadInQueue x hx notIn in newBad1 x hx1 notQ1)
    (\r, el => case decEq r p of
      Yes eq => rewrite eq in ih.falseMono p pNowFalse
      No neq => ih.psMarked r (notHeadEl r p ps neq el))

0 enqueueBadSpec :
  (ss : List (Nat, List (List Ty))) -> {0 base : SumTree (List (List Ty))} ->
  (gd : SumTree Bool) -> (q, ps : List Nat) ->
  (0 dom : GoodDomEq base gd) ->
  (0 bSnd : (u : Nat) -> stLookup u gd = Just False -> ForcedBad ss u) ->
  (0 qBad : (u : Nat) -> elem u q = True -> stLookup u gd = Just False) ->
  (0 psDecl : (p : Nat) -> elem p ps = True -> isJust (stLookup p base) = True) ->
  (0 psSnd : (p : Nat) -> elem p ps = True -> ForcedBad ss p) ->
  EnqueueBadRes ss base gd q ps (fst (enqueueBad gd q ps)) (snd (enqueueBad gd q ps))
enqueueBadSpec _ gd q [] dom bSnd qBad _ _ =
  MkEnqueueBadRes dom (\_, h => h) (\_, h => h) subRefl bSnd qBad (\_, h, e => (h, e)) (\_, el => absurd el)
enqueueBadSpec ss {base} gd q (p :: ps) dom bSnd qBad psDecl psSnd with (stMarkFalse p gd) proof hp
  _ | (True, gd1) =
    let gd1Eq = cong snd hp
        pWasTrue = eqTrueFromBoolEq (stLookup p gd) (trans (sym (stMarkFalseTrueIff p gd)) (cong fst hp))
        pNowFalse = replace {p = \t => stLookup p t = Just False} gd1Eq
                      (rewrite stLookupMarkFalseSame p gd in rewrite pWasTrue in Refl)
        mono1 : (x : Nat) -> stLookup x gd = Just False -> stLookup x gd1 = Just False
        mono1 x hx = case decEq x p of
          Yes eq => rewrite eq in pNowFalse
          No neq => replace {p = \t => stLookup x t = Just False} gd1Eq
                      (rewrite stLookupMarkFalseOther x p neq gd in hx)
        back1 : (x : Nat) -> stLookup x gd1 = Just True -> stLookup x gd = Just True
        back1 x hx = case decEq x p of
          Yes eq => void (mapConstFalseNotTrue (stLookup p gd)
                      (rewrite sym (stLookupMarkFalseSame p gd) in rewrite gd1Eq in rewrite sym eq in hx))
          No neq => rewrite sym (stLookupMarkFalseOther x p neq gd) in rewrite gd1Eq in hx
    in finishEnqueueStep pNowFalse mono1 back1 (subCons p)
         (\x, hx1, notPQ => case decEq x p of
           Yes eq => absurd (trans (sym notPQ) (rewrite eq in elemConsHead p q))
           No neq => (rewrite sym (stLookupMarkFalseOther x p neq gd) in rewrite gd1Eq in hx1,
                      notHeadFalse x p q neq notPQ))
         (enqueueBadSpec ss {base} gd1 (p :: q) ps
            (replace {p = \t => GoodDomEq base t} gd1Eq (markFalseDomEq base p gd dom))
            (\x, hx => case decEq x p of
              Yes eq => rewrite eq in psSnd p (elemConsHead p ps)
              No neq => bSnd x (rewrite sym (stLookupMarkFalseOther x p neq gd) in rewrite gd1Eq in hx))
            (\x, el => case decEq x p of
              Yes eq => rewrite eq in pNowFalse
              No neq => mono1 x (qBad x (notHeadEl x p q neq el)))
            (\r, er => psDecl r (elemConsTail r p ps er))
            (\r, er => psSnd r (elemConsTail r p ps er)))
  _ | (False, gd1) =
    let gd1Eq = cong snd hp
        chEq = trans (sym (stMarkFalseTrueIff p gd)) (cong fst hp)
        (_ ** hb) = isJustTrueSome (stLookup p gd) (rewrite dom p in psDecl p (elemConsHead p ps))
        pNowFalse = replace {p = \t => stLookup p t = Just False} gd1Eq
                      (rewrite stLookupMarkFalseSame p gd in rewrite hb in Refl)
        sameGood : (x : Nat) -> stLookup x gd1 = stLookup x gd
        sameGood x = case decEq x p of
          Yes eq => rewrite eq in replace {p = \t => stLookup p t = stLookup p gd} gd1Eq
                      (rewrite stLookupMarkFalseSame p gd in mapConstFalseEq (stLookup p gd) chEq)
          No neq => replace {p = \t => stLookup x t = stLookup x gd} gd1Eq
                      (stLookupMarkFalseOther x p neq gd)
    in finishEnqueueStep pNowFalse (\x, hx => rewrite sameGood x in hx) (\x, hx => rewrite sym (sameGood x) in hx)
         subRefl (\x, hx1, notQ => (rewrite sym (sameGood x) in hx1, notQ))
         (enqueueBadSpec ss {base} gd1 q ps
            (replace {p = \t => GoodDomEq base t} gd1Eq (markFalseDomEq base p gd dom))
            (\x, hx => bSnd x (rewrite sym (sameGood x) in hx))
            (\x, el => rewrite sameGood x in qBad x el)
            (\r, er => psDecl r (elemConsTail r p ps er))
            (\r, er => psSnd r (elemConsTail r p ps er)))

record DrainOut (0 ss : List (Nat, List (List Ty))) (0 base : SumTree (List (List Ty))) (0 rv : SumTree (List Nat)) (0 gd : SumTree Bool) (0 final : SumTree Bool) where
  constructor MkDrainOut
  0 domEqF : GoodDomEq base final
  0 trueBackF : (x : Nat) -> stLookup x final = Just True -> stLookup x gd = Just True
  0 badSoundF : (u : Nat) -> stLookup u final = Just False -> ForcedBad ss u
  0 badRevClosedF : (u, p : Nat) -> stLookup u final = Just False ->
                      elem p (fromMaybe [] (stLookup u rv)) = True -> stLookup p final = Just False

0 propagateBadDrain :
  (ss : List (Nat, List (List Ty))) -> {0 base : SumTree (List (List Ty))} -> (0 src : SourceSumTable ss base) ->
  (rv : SumTree (List Nat)) -> (0 rSnd : RevSound ss rv) ->
  (budget : Nat) -> (gd : SumTree Bool) -> (q : List Nat) ->
  (0 ok : LTE (countTrue gd + length q) budget) ->
  (0 inv : DrainInv ss base rv gd q) ->
  DrainOut ss base rv gd (propagateBad budget gd q rv ok)
propagateBadDrain _ _ _ _ _ gd [] _ inv =
  MkDrainOut inv.domEq (\_, h => h) inv.badSound (\u, p, hb, he => inv.offQueueClosed u p hb Refl he)
propagateBadDrain _ _ _ _ Z gd (_ :: rest) ok _ =
  void (uninhabited (replace {p = \n => LTE n Z} (sym (plusSuccRightSucc (countTrue gd) (length rest))) ok))
propagateBadDrain ss {base} src rv rSnd (S k) gd (u :: rest) budgetOk inv =
  stepEnq (enqueueBadSpec ss {base} gd rest (fromMaybe [] (stLookup u rv)) inv.domEq inv.badSound
            (\x, el => inv.queueBad x (elemConsTail x u rest el)) psDecl psSnd)
  where
    0 uFb : ForcedBad ss u
    uFb = inv.badSound u (inv.queueBad u (elemConsHead u rest))
    0 psDecl : (p : Nat) -> elem p (fromMaybe [] (stLookup u rv)) = True -> isJust (stLookup p base) = True
    psDecl p el =
      let (_ ** (_ ** (lkP, _, _))) = rSnd u p el
      in rewrite src.baseEq p in rewrite lkP in Refl
    0 psSnd : (p : Nat) -> elem p (fromMaybe [] (stLookup u rv)) = True -> ForcedBad ss p
    psSnd p el = let (_ ** (_ ** (lkP, hD, elU))) = rSnd u p el in FBDep lkP hD elU uFb
    0 stepEnq : EnqueueBadRes ss base gd rest (fromMaybe [] (stLookup u rv))
                  (fst (enqueueBad gd rest (fromMaybe [] (stLookup u rv))))
                  (snd (enqueueBad gd rest (fromMaybe [] (stLookup u rv)))) ->
                DrainOut ss base rv gd
                  (propagateBad k (fst (enqueueBad gd rest (fromMaybe [] (stLookup u rv))))
                                  (snd (enqueueBad gd rest (fromMaybe [] (stLookup u rv)))) rv
                                  (fromLteSucc (replace {p = \n => LTE n (S k)}
                                    (trans (sym (plusSuccRightSucc (countTrue gd) (length rest)))
                                           (cong S (sym (enqueueBadMeasure gd rest (fromMaybe [] (stLookup u rv)))))) budgetOk)))
    stepEnq enq =
      let inv1 = MkDrainInv enq.domEq' enq.badSound' enq.queueBad' $
            \x, p, hxBad, notQ1, hEdge => case decEq x u of
              Yes eq => enq.psMarked p (replace {p = \y => elem p (fromMaybe [] (stLookup y rv)) = True} eq hEdge)
              No neq =>
                let (hxOld, notRest) = enq.newBadInQueue x hxBad notQ1
                in enq.falseMono p (inv.offQueueClosed x p hxOld (elemConsFalse x u rest neq notRest) hEdge)
          out = propagateBadDrain ss src rv rSnd k
                  (fst (enqueueBad gd rest (fromMaybe [] (stLookup u rv))))
                  (snd (enqueueBad gd rest (fromMaybe [] (stLookup u rv))))
                  (fromLteSucc (replace {p = \n => LTE n (S k)}
                    (trans (sym (plusSuccRightSucc (countTrue gd) (length rest)))
                           (cong S (sym (enqueueBadMeasure gd rest (fromMaybe [] (stLookup u rv)))))) budgetOk))
                  inv1
      in MkDrainOut out.domEqF (\x, hx => enq.trueBack x (out.trueBackF x hx)) out.badSoundF out.badRevClosedF

0 elemFromMaybeJust : (m : Maybe (List Nat)) -> (p : Nat) ->
                      elem p (fromMaybe [] m) = True -> (ys : List Nat ** m = Just ys)
elemFromMaybeJust Nothing  _ h = absurd h
elemFromMaybeJust (Just ys) _ _ = (ys ** Refl)

0 stLookupAddRevMono : (sid : Nat) -> (ds : List Nat) -> (rv : SumTree (List Nat)) ->
                       (u, p : Nat) ->
                       elem p (fromMaybe [] (stLookup u rv)) = True ->
                       elem p (fromMaybe [] (stLookup u (addRevEdges sid ds rv))) = True
stLookupAddRevMono _ [] _ _ _ h = h
stLookupAddRevMono sid (d :: ds) rv u p h =
  stLookupAddRevMono sid ds (stModify d (sid ::) rv) u p $ case decEq u d of
    Yes eq =>
      let h' = replace {p = \y => elem p (fromMaybe [] (stLookup y rv)) = True} eq h
          (ys ** hm) = elemFromMaybeJust (stLookup d rv) p h'
          eqM = the (stLookup u (stModify d (sid ::) rv) = Just (sid :: ys))
                  (trans (rewrite eq in stLookupModifySame d (sid ::) rv) (cong (map (sid ::)) hm))
      in rewrite eqM in elemConsTail p sid ys (replace {p = \m => elem p (fromMaybe [] m) = True} hm h')
    No neq =>
      replace {p = \m => elem p (fromMaybe [] m) = True} (sym (stLookupModifyOther u d neq (sid ::) rv)) h

record InitStateInv (0 ss : List (Nat, List (List Ty))) (0 base : SumTree (List (List Ty))) (0 st : ImmWork) where
  constructor MkInitStateInv
  0 goodDom : GoodDomEq base st.good
  0 revDom : (k : Nat) -> isJust (stLookup k st.rev) = isJust (stLookup k base)
  0 revSound : RevSound ss st.rev
  0 badSound : (u : Nat) -> stLookup u st.good = Just False -> ForcedBad ss u
  0 queueBad : (u : Nat) -> elem u st.queue = True -> stLookup u st.good = Just False
  0 badInQueue : (u : Nat) -> stLookup u st.good = Just False -> elem u st.queue = True

0 initBaseInv : (ss : List (Nat, List (List Ty))) -> (base : SumTree (List (List Ty))) ->
                InitStateInv ss base
                  (MkImmWork (stMap (\_ => True) base) [] (stMap (\_ => []) base))
initBaseInv ss base =
  MkInitStateInv
    (\k => trans (cong isJust (stLookupMap (\_ => True) base k)) (isJustMap (\_ => True) (stLookup k base)))
    (\k => trans (cong isJust (stLookupMap (\_ => the (List Nat) []) base k)) (isJustMap (\_ => the (List Nat) []) (stLookup k base)))
    (\u, p, el => void (elemFromMaybeMapConstNil (stLookup u base) p
                    (replace {p = \m => elem p (fromMaybe [] m) = True} (stLookupMap (\_ => []) base u) el)))
    (\u, h => void (noFalse u h))
    (\_, el => absurd el)
    (\u, h => void (noFalse u h))
  where
    0 noFalse : (u : Nat) -> stLookup u (stMap (\_ => True) base) = Just False -> Void
    noFalse u h = mapConstTrueNotFalse (stLookup u base) (trans (sym (stLookupMap (\_ => True) base u)) h)

0 allNatFalse : (p : Nat -> Bool) -> (xs : List Nat) -> (d : Nat) ->
                elem d xs = True -> p d = False -> all p xs = False
allNatFalse _ [] _ el _ = absurd el
allNatFalse p (x :: xs) d el pd with (p x) proof px
  _ | False = Refl
  _ | True  = case decEq d x of
    Yes eq => absurd (trans (sym pd) (rewrite eq in px))
    No neq => allNatFalse p xs d (notHeadEl d x xs neq el) pd

0 allNatFalseWitness : (p : Nat -> Bool) -> (xs : List Nat) ->
                       all p xs = False -> (d : Nat ** (elem d xs = True, p d = False))
allNatFalseWitness _ [] h = absurd h
allNatFalseWitness p (x :: xs) h with (p x) proof px
  _ | False = (x ** (elemConsHead x xs, px))
  _ | True  = let (d ** (el, pd)) = allNatFalseWitness p xs h in (d ** (elemConsTail d x xs el, pd))

record StepRes (0 ss : List (Nat, List (List Ty))) (0 base : SumTree (List (List Ty))) (0 st : ImmWork) (0 row : (Nat, List (List Ty))) (0 st' : ImmWork) where
  constructor MkStepRes
  0 inv' : InitStateInv ss base st'
  0 trueBack : (x : Nat) -> stLookup x st'.good = Just True -> stLookup x st.good = Just True
  0 revMono : (u, p : Nat) -> elem p (fromMaybe [] (stLookup u st.rev)) = True -> elem p (fromMaybe [] (stLookup u st'.rev)) = True
  0 rowOk : RowChecked base st'.good st'.rev row

0 markSidBad :
  (ss : List (Nat, List (List Ty))) -> {0 base : SumTree (List (List Ty))} -> (0 src : SourceSumTable ss base) ->
  (gd : SumTree Bool) -> (q : List Nat) -> (rv : SumTree (List Nat)) ->
  (sid : Nat) -> (cs : List (List Ty)) ->
  (0 inv : InitStateInv ss base (MkImmWork gd q rv)) ->
  (0 rowLk : lookupRow sid ss = Just cs) ->
  (0 fbSid : ForcedBad ss sid) ->
  StepRes ss base (MkImmWork gd q rv) (sid, cs)
    (MkImmWork (fst (enqueueBad gd q [sid])) (snd (enqueueBad gd q [sid])) rv)
markSidBad ss {base} src gd q rv sid cs inv rowLk fbSid =
  go (enqueueBadSpec ss {base} gd q [sid] inv.goodDom inv.badSound inv.queueBad psDecl psSnd)
  where
    0 psDecl : (p : Nat) -> elem p [sid] = True -> isJust (stLookup p base) = True
    psDecl p el = case decEq p sid of
      Yes eq => rewrite eq in rewrite src.baseEq sid in rewrite rowLk in Refl
      No neq => absurd (notHeadEl p sid [] neq el)
    0 psSnd : (p : Nat) -> elem p [sid] = True -> ForcedBad ss p
    psSnd p el = case decEq p sid of
      Yes eq => rewrite eq in fbSid
      No neq => absurd (notHeadEl p sid [] neq el)
    0 go : EnqueueBadRes ss base gd q [sid] (fst (enqueueBad gd q [sid])) (snd (enqueueBad gd q [sid])) ->
           StepRes ss base (MkImmWork gd q rv) (sid, cs)
             (MkImmWork (fst (enqueueBad gd q [sid])) (snd (enqueueBad gd q [sid])) rv)
    go enq =
      let inv' = MkInitStateInv enq.domEq' inv.revDom inv.revSound enq.badSound' enq.queueBad' $
            \u, hu => case decBoolVal (elem u (snd (enqueueBad gd q [sid]))) of
              Left yes => yes
              Right no => enq.queueSub u (inv.badInQueue u (fst (enq.newBadInQueue u hu no)))
      in MkStepRes inv' enq.trueBack (\_, _, h => h)
           (\hTrue => case trans (sym (enq.psMarked sid (elemConsHead sid []))) hTrue of Refl impossible)

0 stepImmutableSpec :
  (ss : List (Nat, List (List Ty))) -> (base : SumTree (List (List Ty))) -> (0 src : SourceSumTable ss base) ->
  (st : ImmWork) -> (row : (Nat, List (List Ty))) ->
  (0 inv : InitStateInv ss base st) ->
  (0 rowLk : lookupRow (fst row) ss = Just (snd row)) ->
  StepRes ss base st row (stepImmutable base st row)
stepImmutableSpec ss base src (MkImmWork gd q rv) (sid, cs) inv rowLk
  with (inspectCtors ImmutableResult (\d, ds => Just (d :: ds)) cs (the (List Nat) [])) proof hInsp
  _ | Nothing = markSidBad ss src gd q rv sid cs inv rowLk (FBDirect rowLk hInsp)
  _ | Just deps with (all (\d => isJust (stLookup d base)) deps) proof hAll
    _ | True =
      MkStepRes inv' (\_, h => h) (stLookupAddRevMono sid deps rv) $
        \_ => (deps ** (hInsp, \d, elD =>
          let declD = case decBoolVal (isJust (stLookup d base)) of
                Left y => y
                Right n => absurd (trans (sym hAll) (allNatFalse (\x => isJust (stLookup x base)) deps d elD n))
          in (declD, stLookupAddRevHit sid deps rv d elD (rewrite inv.revDom d in declD))))
      where
        0 revDom' : (k : Nat) -> isJust (stLookup k (addRevEdges sid deps rv)) = isJust (stLookup k base)
        revDom' k = trans (stLookupAddRevDom sid deps rv k) (inv.revDom k)
        0 revSnd' : RevSound ss (addRevEdges sid deps rv)
        revSnd' u p el = case stLookupAddRevFrom sid deps rv u p el of
          Left old => inv.revSound u p old
          Right (eqP, elU) => rewrite eqP in (cs ** (deps ** (rowLk, hInsp, elU)))
        0 inv' : InitStateInv ss base (MkImmWork gd q (addRevEdges sid deps rv))
        inv' = MkInitStateInv inv.goodDom revDom' revSnd' inv.badSound inv.queueBad inv.badInQueue
    _ | False =
      let (dBad ** (elBad, dMiss)) = allNatFalseWitness (\d => isJust (stLookup d base)) deps hAll
          lkNone = trans (sym (src.baseEq dBad)) (isNothingOfFalse (stLookup dBad base) dMiss)
      in markSidBad ss src gd q rv sid cs inv rowLk (FBUndeclared rowLk hInsp elBad lkNone)

record InitRowsRes (0 ss : List (Nat, List (List Ty))) (0 base : SumTree (List (List Ty))) (0 rows : List (Nat, List (List Ty))) (0 st, st' : ImmWork) where
  constructor MkInitRowsRes
  0 inv' : InitStateInv ss base st'
  0 trueBack : (x : Nat) -> stLookup x st'.good = Just True -> stLookup x st.good = Just True
  0 revMono : (u, p : Nat) -> elem p (fromMaybe [] (stLookup u st.rev)) = True -> elem p (fromMaybe [] (stLookup u st'.rev)) = True
  0 rowsOk : (row : (Nat, List (List Ty))) -> Elem row rows -> RowChecked base st'.good st'.rev row

0 initImmutableSpec :
  (ss : List (Nat, List (List Ty))) -> (base : SumTree (List (List Ty))) -> (0 src : SourceSumTable ss base) ->
  (rows : List (Nat, List (List Ty))) -> (st : ImmWork) ->
  (0 inv : InitStateInv ss base st) ->
  (0 allLk : (row : (Nat, List (List Ty))) -> Elem row rows -> lookupRow (fst row) ss = Just (snd row)) ->
  InitRowsRes ss base rows st (initImmutable base rows st)
initImmutableSpec _ _ _ [] _ inv _ =
  MkInitRowsRes inv (\_, h => h) (\_, _, h => h) (\_, el => absurd el)
initImmutableSpec ss base src ((sid, cs) :: rest) st inv allLk =
  stepCons (stepImmutableSpec ss base src st (sid, cs) inv (allLk (sid, cs) Here))
  where
    0 stepCons : StepRes ss base st (sid, cs) (stepImmutable base st (sid, cs)) ->
                 InitRowsRes ss base ((sid, cs) :: rest) st
                   (initImmutable base rest (stepImmutable base st (sid, cs)))
    stepCons sr =
      let ih = initImmutableSpec ss base src rest (stepImmutable base st (sid, cs)) sr.inv'
                 (\r, el => allLk r (There el))
      in MkInitRowsRes ih.inv' (\x, hx => sr.trueBack x (ih.trueBack x hx))
           (\u, p, he => ih.revMono u p (sr.revMono u p he))
           (\r, el => case el of
             Here => rowCheckedMono {row = (sid, cs)} ih.trueBack ih.revMono sr.rowOk
             There q => ih.rowsOk r q)

0 drainedTableExact :
  (ss : List (Nat, List (List Ty))) -> (base : SumTree (List (List Ty))) -> (0 src : SourceSumTable ss base) ->
  (0 initRes : InitRowsRes ss base ss
                 (MkImmWork (stMap (\_ => True) base) [] (stMap (\_ => []) base))
                 (initImmState base ss)) ->
  (res : SumTree Bool) ->
  (0 drain : DrainOut ss base (initImmState base ss).rev (initImmState base ss).good res) ->
  (t : Ty) ->
  immutableResultTyIn res t = isImmutableResultTy (sumsTypeEnv ss) t
drainedTableExact ss base src initRes res drain t =
  let clTbl : ClosedSumTable ImmutableResult (sumsTypeEnv ss) (sumTreeOk res)
      clTbl sid okSid with (stLookup sid res) proof hLk
        _ | Nothing    = absurd okSid
        _ | Just False = absurd okSid
        _ | Just True  =
          let (cs ** hBase) = isJustTrueSome (stLookup sid base) (trans (sym (drain.domEqF sid)) (cong isJust hLk))
              (deps ** (hInsp, hDeps)) = initRes.rowsOk (sid, cs) (src.rowComplete sid cs hBase) (drain.trueBackF sid hLk)
              allOk : (d : Nat) -> elem d deps = True -> sumTreeOk res d = True
              allOk d elD =
                let (declD, inRev) = hDeps d elD
                    (b ** hb) = isJustTrueSome (stLookup d res) (trans (drain.domEqF d) declD)
                in case b of
                     True  => rewrite hb in Refl
                     False => case trans (sym hLk) (drain.badRevClosedF d sid hb inRev) of Refl impossible
          in (MkSumMeta sid cs False ** (srcBaseJustEnv src sid cs hBase, snd (inspectCtorsImmDepsTable cs deps hInsp (sumTreeOk res)) allOk))
      mxTbl : MaximalSumTable ImmutableResult (sumsTypeEnv ss) (sumTreeOk res)
      mxTbl cand clC sid okC =
        let (_ ** (lkC, _)) = clC sid okC
            (cs ** (hBase, _)) = mapJustInv (stLookup sid base) (trans (sym (src.envParity sid)) lkC)
            (b ** hb) = isJustTrueSome (stLookup sid res) (trans (drain.domEqF sid) (cong isJust hBase))
        in case b of
             True  => rewrite hb in Refl
             False => absurd (trans (sym okC) (forcedBadNotInClosed ss src cand clC sid (drain.badSoundF sid hb)))
  in immutableVisitExact (sumsTypeEnv ss) (sumTreeOk res) clTbl mxTbl (sumTreeVisit res)
       (\sid, () => case sumTreeOk res sid of
         True  => Refl
         False => Refl) t

public export
0 concretePropagateExact :
  (ss : List (Nat, List (List Ty))) -> (base : SumTree (List (List Ty))) ->
  (0 built : stBuildUnique ss = Right base) ->
  (t : Ty) ->
  immutableResultTyIn (finishImmutableBase base ss) t = isImmutableResultTy (sumsTypeEnv ss) t
concretePropagateExact ss base built t =
  let src = indexSourceSums ss base built
      initRes = initImmutableSpec ss base src ss
          (MkImmWork (stMap (\_ => True) base) [] (stMap (\_ => []) base))
          (initBaseInv ss base)
          (\(sid, cs), el => trans (sym (src.baseEq sid)) (src.rowSound sid cs el))
      inv = initRes.inv'
      drain = propagateBadDrain ss src (initImmState base ss).rev inv.revSound
                (stSize base) (initImmState base ss).good (initImmState base ss).queue
                (initImmutableBudget base ss)
                (MkDrainInv inv.goodDom inv.badSound inv.queueBad
                   (\u, _, hu, notQ, _ => absurd (trans (sym (inv.badInQueue u hu)) notQ)))
  in drainedTableExact ss base src initRes (finishImmutableBase base ss) drain t

public export
0 immutableSumTableExact :
  {0 ss : List (Nat, List (List Ty))} ->
  (tbl : ImmutableSumTable ss) ->
  (t : Ty) ->
  immutableResultTyIn (immutableTree tbl) t = isImmutableResultTy (sumsTypeEnv ss) t
immutableSumTableExact {ss} tbl t =
  rewrite immutableTableEq tbl in concretePropagateExact ss (sumBaseTree tbl) (sumBaseTreeBuilt tbl) t

public export
0 declarationsImmutableResultExact :
  (ds : Declarations) ->
  (t : Ty) ->
  immutableResultTy ds t = isImmutableResultTy (sumsTypeEnv (declaredSums ds)) t
declarationsImmutableResultExact ds t =
  trans (immutableResultTyDef ds t) (immutableSumTableExact (sumImmutableTable ds) t)

public export
0 linkedImmutableResultExact :
  {0 ph : Phase} -> {0 imports : RustRegistry} -> {0 m : UIRModule} ->
  (lp : LinkedProof ph imports m) ->
  (t : Ty) ->
  immutableResultTy (linkedDeclarations lp) t = isImmutableResultTy (sumsTypeEnv m.sums) t
linkedImmutableResultExact lp t =
  rewrite sym (linkedDeclaredSums lp) in declarationsImmutableResultExact (linkedDeclarations lp) t

public export
0 declarationsSumTreeParity :
  (ds : Declarations) ->
  (q : Nat) ->
  lookupSum q (sumsTypeEnv (declaredSums ds)).sums =
  map (\cs => MkSumMeta q cs False) (stLookup q (declaredSumTree ds))
declarationsSumTreeParity ds q =
  (indexSourceSums (declaredSums ds) (declaredSumTree ds) (declaredSumTreeBuilt ds)).envParity q

-- Concrete controls directly over production Red-Black `stBuildUnique` +
-- `finishImmutableBase`, plus `indexSourceSums` parity/uniqueness and duplicate refusal.
public export
0 concreteBridgeControls :
  let sparsePerm : List (Nat, List (List Ty))
      sparsePerm = [(50000, [[], [TInt W64 Signed, TSum 1000]]), (7, [[TIORef TBool]]), (1000, [[TBool, TSum 50000]])]
      dupEdges : List (Nat, List (List Ty))
      dupEdges = [(10, [[TSum 20, TSum 20], [TSum 20]]), (20, [[TBool]]), (30, [[TSum 20, TSum 40, TSum 40]]), (40, [[TSum 40, TIORef TBool]])]
      safeCycle : List (Nat, List (List Ty))
      safeCycle = [(300, [[], [TSum 100]]), (100, [[TSum 200]]), (200, [[TSum 300]])]
      badCycle : List (Nat, List (List Ty))
      badCycle = [(200, [[TSum 300]]), (300, [[TSum 100, TIORef TBool]]), (100, [[TSum 200]])]
      missing : List (Nat, List (List Ty))
      missing = [(50, [[TSum 9999]]), (20, [[TSum 10, TSum 9999]]), (10, [[TSum 20]]), (5, [[TBool]])]
      dupSum : List (Nat, List (List Ty))
      dupSum = [(7, [[TBool]]), (10, [[TInt W64 Signed]]), (7, [[TUnit]])]
      run : List (Nat, List (List Ty)) -> Maybe (SumTree Bool)
      run ss = case stBuildUnique ss of
        Left _     => Nothing
        Right base => Just (finishImmutableBase base ss)
      ok : Maybe (SumTree Bool) -> Ty -> Bool
      ok m t = maybe False (\tbl => immutableResultTyIn tbl t) m
  in (ok (run sparsePerm) (TSum 1000) = True,
      ok (run sparsePerm) (TSum 50000) = True,
      ok (run sparsePerm) (TSum 7) = False,
      ok (run sparsePerm) (TProd [TSum 1000, TSum 50000]) = True,
      ok (run dupEdges) (TSum 10) = True,
      ok (run dupEdges) (TSum 30) = False,
      ok (run dupEdges) (TSum 40) = False,
      ok (run safeCycle) (TSum 100) = True,
      ok (run safeCycle) (TSum 200) = True,
      ok (run safeCycle) (TSum 300) = True,
      ok (run badCycle) (TSum 100) = False,
      ok (run badCycle) (TSum 200) = False,
      ok (run badCycle) (TSum 300) = False,
      ok (run missing) (TSum 5) = True,
      ok (run missing) (TSum 50) = False,
      ok (run missing) (TSum 20) = False,
      ok (run missing) (TSum 10) = False,
      ok (run missing) (TSum 9999) = False,
      ok (run sparsePerm) (TSum 1000) = isImmutableResultTy (sumsTypeEnv sparsePerm) (TSum 1000),
      stBuildUnique dupSum = Left 7)
concreteBridgeControls =
  (Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl,
   Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl, Refl)
