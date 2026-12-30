-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Deterministic candidate-budgeted choice-stream shrinker in `shortlex` order.
module Test.Search.Shrink

import Array
import Data.Bits
import Data.List
import Data.Nat
import Test.Search.Gen
import Test.Search.Tape

%default total

public export
data ShrinkBudget = Complete | Bounded Nat
public export
data ShrinkEnd = Minimal | BudgetExhausted
public export
Eq ShrinkEnd where
  Minimal == Minimal = True
  BudgetExhausted == BudgetExhausted = True
  _ == _ = False
public export
Show ShrinkEnd where
  show Minimal = "minimal"
  show BudgetExhausted = "budget"

public export
record Failing (x : Type) where
  constructor MkFailing
  tape : Tape
  failure : x
public export
data Attempt : Type -> Type where
  StillFails : Tape -> x -> Attempt x
  Holds : Tape -> Attempt x
public export
record Shrunk (x : Type) where
  constructor MkShrunk
  best : Failing x
  candidates : Nat
  ended : ShrinkEnd

record Collection where
  constructor MkCollection
  countStart : Nat
  bounds : List Nat
record Item where
  constructor MkItem
  countStart, firstStart, itemStart, itemEnd : Nat

spanAt : Tape -> Nat -> Maybe Span
spanAt t i = map (index1 t.spans) (checkIndex t.spanCount i)

parseCollections : Tape -> (List Item, List Collection)
parseCollections t = go 0 t.spanCount [] [<] [<]
  where
    chain : Nat -> Nat -> Nat -> List Nat -> List Nat
    chain _ _ Z acc = reverse acc
    chain d ep (S l) acc = case acc of
      [] => []
      (lastIdx :: _) => case find (\i => case spanAt t i of
          Just sp => sp.depth == d && sp.label == ElementSpan && sp.start == ep
          Nothing => False) [S lastIdx .. t.spanCount] of
        Nothing => reverse acc
        Just nx => maybe (reverse acc) (\sp => chain d sp.end l (nx :: acc)) (spanAt t nx)

    cntStart : Nat -> Nat -> Nat -> Nat
    cntStart _ fs Z = fs
    cntStart fsIdx fs (S pd) = maybe fs (\i => maybe fs (.start) (spanAt t i)) $
      find (\i => maybe False (\sp => sp.depth == pd && sp.label == ArraySpan) (spanAt t i))
           (reverse [0 .. minus fsIdx 1])

    mkItems : Nat -> Nat -> List Nat -> SnocList Item -> SnocList Item
    mkItems cs fs (b0 :: b1 :: bs) acc = mkItems cs fs (b1 :: bs) (acc :< MkItem cs fs b0 b1)
    mkItems _  _  _                acc = acc

    go : Nat -> Nat -> List Nat -> SnocList Item -> SnocList Collection -> (List Item, List Collection)
    go _ Z _ items cols = (items <>> [], cols <>> [])
    go i (S left) claimed items cols = case spanAt t i of
      Nothing => (items <>> [], cols <>> [])
      Just sp => if sp.label /= ElementSpan || elem i claimed then go (S i) left claimed items cols else
        let mems = chain sp.depth sp.end t.spanCount [i]
            bnds = sp.start :: mapMaybe (\m => map (.end) (spanAt t m)) mems
            cs = cntStart i sp.start sp.depth
        in go (S i) left (mems ++ claimed) (mkItems cs sp.start bnds items) (cols :< MkCollection cs bnds)

withoutSlice : List Bits64 -> Nat -> Nat -> List Bits64
withoutSlice as s e = take s as ++ drop e as

decPrefix : Nat -> Nat -> List Bits64 -> List Bits64
decPrefix s e = go 0
  where
    go : Nat -> List Bits64 -> List Bits64
    go _ []        = []
    go i (v :: vs) = (if i >= s && i < e && v > 0 then v - 1 else v) :: go (S i) vs

replaceAt : Nat -> Bits64 -> List Bits64 -> List Bits64
replaceAt _     _ []        = []
replaceAt Z     v (_ :: bs) = v :: bs
replaceAt (S k) v (a :: bs) = a :: replaceAt k v bs

sortConcat : List (List Bits64) -> List (List Bits64)
sortConcat = foldr insert []
  where
    insert : List Bits64 -> List (List Bits64) -> List (List Bits64)
    insert x [] = [x]
    insert x (y :: ys) = if shortlexVals (x ++ y) (y ++ x) == GT then y :: insert x ys else x :: y :: ys

sortedRun : List Bits64 -> Collection -> Nat -> Nat -> List Bits64
sortedRun vals col at runLen =
  let sub = take (S runLen) (drop at col.bounds)
      runs : List Nat -> List (List Bits64)
      runs (b0 :: b1 :: bs) = take (minus b1 b0) (drop b0 vals) :: runs (b1 :: bs)
      runs _ = []
  in case (head' sub, last' sub) of
       (Just s, Just e) => take s vals ++ concat (sortConcat (runs sub)) ++ drop e vals
       _                => vals

record ShrinkState (x : Type) where
  constructor MkShrinkState
  best       : Failing x
  bestVals   : List Bits64
  tried      : List (Bits64, List Bits64)
  candidates : Nat
  budgetLeft : Maybe Nat
  progressed : Bool

hasRoom : ShrinkState x -> Bool
hasRoom st = maybe True (> 0) st.budgetLeft

tryCand : (List Bits64 -> Attempt x) -> List Bits64 -> ShrinkState x -> (Bool, ShrinkState x)
tryCand attempt cand st =
  let dig = digestValues cand in
  if not (hasRoom st) || shortlexVals cand st.bestVals /= LT || any (\(d, v) => d == dig && v == cand) st.tried
    then (False, st)
    else let stC = { candidates := S st.candidates, budgetLeft := map pred st.budgetLeft, tried := (dig, cand) :: st.tried } st in
      case attempt cand of
        Holds _ => (False, stC)
        StillFails newTape newFail =>
          if shortlex newTape st.best.tape /= LT then (False, stC)
          else let newVals = tapeValuesList newTape in
            (True, MkShrinkState (MkFailing newTape newFail) newVals
              (filter (\(_, v) => shortlexVals v newVals == LT) stC.tried) stC.candidates stC.budgetLeft True)

tryList : (ShrinkState x -> a -> List Bits64) -> List a -> (List Bits64 -> Attempt x) -> ShrinkState x -> ShrinkState x
tryList _ [] _ st = st
tryList mk (x :: xs) attempt st =
  if not (hasRoom st) then st
  else let (acc, st1) = tryCand attempt (mk st x) st in if acc then st1 else tryList mk xs attempt st1

passSortCol : (List Bits64 -> Attempt x) -> Collection -> Nat -> Nat -> ShrinkState x -> ShrinkState x
passSortCol _ _ _ Z st = st
passSortCol attempt col at (S left) st =
  let rem = minus (minus (length col.bounds) 1) at in
  if not (hasRoom st) || rem < 2 then st else
    let cand = sortedRun st.bestVals col at rem in
    if cand == st.bestVals then passSortCol attempt col (S at) left st else
      let (acc, st1) = tryCand attempt cand st in
      if acc then st1 else
        let (acc2, st2) = tryCand attempt (sortedRun st1.bestVals col at 2) st1 in
        if acc2 then st2 else passSortCol attempt col (S at) left st2

bisectLower : (List Bits64 -> Attempt x) -> Nat -> Nat -> Bits64 -> Bits64 -> ShrinkState x -> ShrinkState x
bisectLower _ _ Z _ _ st = st
bisectLower attempt at (S left) lo hi st =
  if not (hasRoom st) || lo + 1 >= hi then st else
    let mid = lo + shiftR (hi - lo) 1
        (acc, st1) = tryCand attempt (replaceAt at mid st.bestVals) st
    in bisectLower attempt at left (if acc then lo else mid) (if acc then mid else hi) st1

lowerChoiceAt : (List Bits64 -> Attempt x) -> Nat -> ShrinkState x -> ShrinkState x
lowerChoiceAt attempt at st = case checkIndex st.best.tape.len at of
  Nothing => st
  Just fi =>
    let dec = index1 st.best.tape.decisions fi
        (lo, val) = (dec.range.lo, dec.val)
    in if val <= lo || not (hasRoom st) then st else
         let (accLo, st1) = tryCand attempt (replaceAt at lo st.bestVals) st in
         if accLo || val - 1 <= lo then st1 else
           let (accB, st2) = tryCand attempt (replaceAt at (val - 1) st1.bestVals) st1 in
           if accB then bisectLower attempt at 64 lo (val - 1) st2 else st2

runRound : (List Bits64 -> Attempt x) -> ShrinkState x -> ShrinkState x
runRound attempt st0 =
  let st = { progressed := False } st0
      (items, cols) = parseCollections st.best.tape
      spans = filter (\sp => sp.end > sp.start) (reverse (toList st.best.tape.spans))
      st1 = tryList (\s, it => decPrefix it.countStart it.firstStart (withoutSlice s.bestVals it.itemStart it.itemEnd)) (reverse items) attempt st
      st2 = if st1.progressed then st1 else tryList (\s, sp => withoutSlice s.bestVals sp.start sp.end) spans attempt st1
      st3 = if st2.progressed then st2 else tryList (\s, sp =>
              let los = map decisionLo (take (minus sp.end sp.start) (drop sp.start (toList s.best.tape.decisions)))
              in take sp.start s.bestVals ++ los ++ drop sp.end s.bestVals) spans attempt st2
      st4 = if st3.progressed then st3 else foldl (\s, c => if not (hasRoom s) || s.progressed then s else passSortCol attempt c 0 (length c.bounds) s) st3 cols
  in if st4.progressed then st4 else foldl (\s, i => if not (hasRoom s) then s else lowerChoiceAt attempt i s) st4 (if st4.best.tape.len == 0 then [] else [0 .. minus st4.best.tape.len 1])

shrinkLoop : Nat -> (List Bits64 -> Attempt x) -> ShrinkState x -> Shrunk x
shrinkLoop Z _ st = MkShrunk st.best st.candidates (if hasRoom st then Minimal else BudgetExhausted)
shrinkLoop (S fuel) attempt st =
  if not (hasRoom st) then MkShrunk st.best st.candidates BudgetExhausted else
    let st1 = runRound attempt st in
    if not st1.progressed || shortlex st1.best.tape st.best.tape /= LT
      then MkShrunk st1.best st1.candidates (if hasRoom st1 then Minimal else BudgetExhausted)
      else shrinkLoop fuel attempt st1

public export
shrinkAttempt : Failing x -> (List Bits64 -> Attempt x) -> ShrinkBudget -> Shrunk x
shrinkAttempt failCase attempt budget =
  let (bLeft, fuel) : (Maybe Nat, Nat) = case budget of Complete => (Nothing, 1000000); Bounded n => (Just n, S n)
  in shrinkLoop fuel attempt (MkShrinkState failCase (tapeValuesList failCase.tape) [] 0 bLeft False)

public export
shrinkTape : Gen a -> Failing (a, err) -> (a -> Maybe err) -> ShrinkBudget -> Shrunk (a, err)
shrinkTape gen failCase check budget =
  shrinkAttempt failCase (\cand => let (v, t) = replayGen gen cand in maybe (Holds t) (\e => StillFails t (v, e)) (check v)) budget

public export
shrinkIfFailing : Gen a -> (a, Tape) -> (a -> Maybe err) -> ShrinkBudget -> Maybe (Shrunk (a, err))
shrinkIfFailing gen (val0, tape0) check budget =
  map (\err => shrinkTape gen (MkFailing tape0 (val0, err)) check budget) (check val0)
