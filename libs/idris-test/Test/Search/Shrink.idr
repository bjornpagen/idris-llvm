-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Deterministic candidate-budgeted choice-stream shrinker descending the
||| machine-checked well-founded `shortlex` order.
|||
||| Five passes per round until a round makes no progress (`Minimal`) or budget
||| runs out (`BudgetExhausted`): delete `ElementSpan` items (decrementing
||| enclosing `ArraySpan` counts), delete spans, simplify spans to `lo`, sort
||| runs of items by least-concatenation order, and lower choices via bisection.
module Test.Search.Shrink

import Array
import Control.WellFounded
import Data.Bits
import Data.List
import Data.Nat
import Data.Nat.Order.Properties
import Data.So
import Data.Vect
import Decidable.Equality
import Test.Search.Gen
import Test.Search.Tape

%default total

------------------------------------------------------------------------------
-- Machine-Checked Well-Foundedness of Shortlex on Tapes (Erased at Runtime)
------------------------------------------------------------------------------

||| Erased witness wrapper costing zero bytes at runtime.
public export
data Erased : (0 p : Type) -> Type where
  MkErased : (0 prf : p) -> Erased p

||| Strict lexicographic order on fixed-length `Vect n Nat`.
public export
data LexVectLT : {0 n : Nat} -> Vect n Nat -> Vect n Nat -> Type where
  LexHead : {0 as, bs : Vect n Nat} -> LT a b -> LexVectLT (a :: as) (b :: bs)
  LexTail : {0 as, bs : Vect n Nat} -> LexVectLT as bs -> LexVectLT (a :: as) (a :: bs)

0 lexAccStep : {0 k : Nat}
            -> ((ys : Vect k Nat) -> Accessible LexVectLT ys)
            -> (a : Nat) -> Accessible LT a
            -> (as : Vect k Nat) -> Accessible LexVectLT as
            -> Accessible LexVectLT (a :: as)
lexAccStep wfTail a accA@(Access recA) as (Access recAs) = Access step
  where
    step : (zs : Vect (S k) Nat) -> LexVectLT zs (a :: as) -> Accessible LexVectLT zs
    step (b :: bs) (LexHead bLtA)  = lexAccStep wfTail b (recA b bLtA) bs (wfTail bs)
    step (_ :: bs) (LexTail bsLt)  = lexAccStep wfTail a accA bs (recAs bs bsLt)

0 noEmptyLex : (ys : Vect 0 Nat) -> LexVectLT ys [] -> Accessible LexVectLT ys
noEmptyLex [] (LexHead _) impossible
noEmptyLex [] (LexTail _) impossible

0 lexVectWF : {n : Nat} -> (as : Vect n Nat) -> Accessible LexVectLT as
lexVectWF {n = Z} []        = Access noEmptyLex
lexVectWF {n = S k} (a :: as) =
  lexAccStep (\ys => lexVectWF {n = k} ys) a (wellFounded a) as (lexVectWF {n = k} as)

0 decsSuffix : (k, start : Nat) -> (0 fits : start + k = n) -> Array [<n] Decision -> Vect k Nat
decsSuffix Z _ _ _ = []
decsSuffix (S r) start fits arr =
  let 0 ltStart : LT start n
      ltStart = replace {p = LTE (S start)} (trans (plusSuccRightSucc start r) fits) (lteAddRight (S start))
      v = cast {to = Nat} (index1 arr (natToFinLT start {prf = ltStart})).val
      0 nextFits : S start + r = n
      nextFits = trans (plusSuccRightSucc start r) fits
  in v :: decsSuffix r (S start) nextFits arr

public export
0 tapeKey : Tape -> (n : Nat ** Vect n Nat)
tapeKey t = (t.len ** decsSuffix t.len 0 Refl t.decisions)

public export
data ShortlexKeyLT : (n : Nat ** Vect n Nat) -> (m : Nat ** Vect m Nat) -> Type where
  ShorterKey : LT n m -> ShortlexKeyLT (n ** as) (m ** bs)
  SameLenKey : LexVectLT as bs -> ShortlexKeyLT (n ** as) (n ** bs)

0 keyAccStep : (n : Nat) -> Accessible LT n -> (as : Vect n Nat) -> Accessible LexVectLT as
            -> Accessible ShortlexKeyLT (n ** as)
keyAccStep n accLen@(Access recLen) as (Access recLex) = Access step
  where
    step : (k : (m : Nat ** Vect m Nat)) -> ShortlexKeyLT k (n ** as) -> Accessible ShortlexKeyLT k
    step (m ** bs) (ShorterKey mLtN) = keyAccStep m (recLen m mLtN) bs (lexVectWF bs)
    step (_ ** bs) (SameLenKey bsLt) = keyAccStep n accLen bs (recLex bs bsLt)

||| Well-foundedness of `shortlex` on tapes: `Complete` shrinking needs no cap.
public export
0 shortlexKeyWF : (k : (n : Nat ** Vect n Nat)) -> Accessible ShortlexKeyLT k
shortlexKeyWF (n ** as) = keyAccStep n (wellFounded n) as (lexVectWF as)

0 notLtOpGte : (x, y : Nat) -> So (not (x < y)) -> LTE y x
notLtOpGte _ Z _ = LTEZero
notLtOpGte Z (S _) p = absurd p
notLtOpGte (S x) (S y) p = LTESucc (notLtOpGte x y p)

0 lteAntisym : {0 x, y : Nat} -> LTE x y -> LTE y x -> x = y
lteAntisym LTEZero LTEZero = Refl
lteAntisym (LTESucc p) (LTESucc q) = cong S (lteAntisym p q)

checkLexSuffix : (n : Nat) -> (a, b : Array [<n] Decision) -> (k, start : Nat)
              -> (0 fits : start + k = n)
              -> Maybe (Erased (LexVectLT (decsSuffix k start fits a) (decsSuffix k start fits b)))
checkLexSuffix _ _ _ Z _ _ = Nothing
checkLexSuffix n a b (S r) start fits =
  let 0 ltStart : LT start n
      ltStart = replace {p = LTE (S start)} (trans (plusSuccRightSucc start r) fits) (lteAddRight (S start))
      fi = natToFinLT start {prf = ltStart}
      va = cast {to = Nat} (index1 a fi).val
      vb = cast {to = Nat} (index1 b fi).val
      0 nextFits : S start + r = n
      nextFits = trans (plusSuccRightSucc start r) fits
  in case choose (va < vb) of
       Left lt => Just (MkErased (LexHead (ltOpReflectsLT va vb lt)))
       Right notLt1 => case choose (vb < va) of
         Left _ => Nothing
         Right notLt2 =>
           let 0 eq = lteAntisym (notLtOpGte vb va notLt2) (notLtOpGte va vb notLt1)
           in case checkLexSuffix n a b r (S start) nextFits of
             Just (MkErased tailLt) => Just (MkErased (rewrite eq in LexTail tailLt))
             Nothing                => Nothing

||| Runtime O(len) comparison producing an erased `ShortlexKeyLT` witness.
public export
checkShortlexLT : (a, b : Tape) -> Maybe (Erased (ShortlexKeyLT (tapeKey a) (tapeKey b)))
checkShortlexLT (MkTape la da _ _ _) (MkTape lb db _ _ _) =
  case choose (la < lb) of
    Left lt => Just (MkErased (ShorterKey (ltOpReflectsLT la lb lt)))
    Right _ => case decEq la lb of
      No _     => Nothing
      Yes Refl => case checkLexSuffix la da db la 0 Refl of
        Just (MkErased lex) => Just (MkErased (SameLenKey lex))
        Nothing             => Nothing

------------------------------------------------------------------------------
-- Shrinker Types and Collection Parsing
------------------------------------------------------------------------------

public export
data ShrinkBudget = Complete | Bounded Nat

public export
data ShrinkEnd = Minimal | BudgetExhausted

public export
Eq ShrinkEnd where
  Minimal         == Minimal         = True
  BudgetExhausted == BudgetExhausted = True
  _               == _               = False

public export
Show ShrinkEnd where
  show Minimal         = "minimal"
  show BudgetExhausted = "budget"

public export
record Failing (x : Type) where
  constructor MkFailing
  tape    : Tape
  failure : x

public export
data Attempt : Type -> Type where
  StillFails : Tape -> x -> Attempt x
  Holds      : Tape -> Attempt x

public export
record Shrunk (x : Type) where
  constructor MkShrunk
  best       : Failing x
  candidates : Nat
  ended      : ShrinkEnd

record Collection where
  constructor MkCollection
  countStart : Nat
  bounds     : List Nat

record Item where
  constructor MkItem
  countStart, firstStart, itemStart, itemEnd : Nat

spanAt : Tape -> Nat -> Maybe Span
spanAt t i = map (index1 t.spans) (checkIndex t.spanCount i)

nextElementSpan : Tape -> Nat -> Nat -> Nat -> Maybe Nat
nextElementSpan t depth endPos idx = go idx (minus t.spanCount idx)
  where
    go : Nat -> Nat -> Maybe Nat
    go _ Z = Nothing
    go i (S left) = case spanAt t i of
      Nothing => Nothing
      Just sp =>
        if sp.depth < depth then Nothing
        else if sp.depth == depth && sp.label == ElementSpan
          then if sp.start == endPos then Just i else Nothing
          else go (S i) left

countStartOf : Tape -> Nat -> Nat -> Nat -> Nat
countStartOf t firstSpan firstStart Z = firstStart
countStartOf t firstSpan firstStart (S pd) = go firstSpan
  where
    go : Nat -> Nat
    go Z = firstStart
    go (S k) = case spanAt t k of
      Nothing => firstStart
      Just sp => if sp.depth == pd then (if sp.label == ArraySpan then sp.start else firstStart) else go k

collectChain : Tape -> Nat -> Nat -> Nat -> List Nat -> List Nat
collectChain _ _ _ Z acc = reverse acc
collectChain t depth endPos (S left) acc = case acc of
  [] => []
  (lastIdx :: _) => case nextElementSpan t depth endPos (S lastIdx) of
    Nothing   => reverse acc
    Just next => case spanAt t next of
      Nothing => reverse acc
      Just sp => collectChain t depth sp.end left (next :: acc)

parseCollections : Tape -> (List Item, List Collection)
parseCollections t = go 0 t.spanCount [] [<] [<]
  where
    buildItems : Nat -> Nat -> List Nat -> SnocList Item -> SnocList Item
    buildItems cs fs (b0 :: b1 :: bs) acc = buildItems cs fs (b1 :: bs) (acc :< MkItem cs fs b0 b1)
    buildItems _  _  _                acc = acc

    go : Nat -> Nat -> List Nat -> SnocList Item -> SnocList Collection -> (List Item, List Collection)
    go _ Z _ items cols = (items <>> [], cols <>> [])
    go i (S left) claimed items cols = case spanAt t i of
      Nothing => (items <>> [], cols <>> [])
      Just sp =>
        if sp.label /= ElementSpan || elem i claimed then go (S i) left claimed items cols
        else
          let members = collectChain t sp.depth sp.end t.spanCount [i]
              bounds = sp.start :: mapMaybe (\m => map end (spanAt t m)) members
              cs = countStartOf t i sp.start sp.depth
          in go (S i) left (members ++ claimed) (buildItems cs sp.start bounds items) (cols :< MkCollection cs bounds)

------------------------------------------------------------------------------
-- Candidate Edits and Least-Concatenation Item Sorting
------------------------------------------------------------------------------

withoutSlice : List Bits64 -> Nat -> Nat -> List Bits64
withoutSlice as start end = take start as ++ drop end as

decPrefix : Nat -> Nat -> List Bits64 -> List Bits64
decPrefix start end = go 0
  where
    go : Nat -> List Bits64 -> List Bits64
    go _ [] = []
    go i (v :: vs) = (if i >= start && i < end && v > 0 then v - 1 else v) :: go (S i) vs

withoutItem : List Bits64 -> Item -> List Bits64
withoutItem vals it = decPrefix it.countStart it.firstStart (withoutSlice vals it.itemStart it.itemEnd)

replaceAt : Nat -> Bits64 -> List Bits64 -> List Bits64
replaceAt _     _ []        = []
replaceAt Z     v (_ :: bs) = v :: bs
replaceAt (S k) v (a :: bs) = a :: replaceAt k v bs

simplifySlice : Tape -> Nat -> Nat -> List Bits64
simplifySlice t start end =
  let vals = tapeValuesList t
      los = map decisionLo (take (minus end start) (drop start (toList t.decisions)))
  in take start vals ++ los ++ drop end vals

insertConcat : List Bits64 -> List (List Bits64) -> List (List Bits64)
insertConcat x [] = [x]
insertConcat x (y :: ys) = case shortlexVals (x ++ y) (y ++ x) of
  GT => y :: insertConcat x ys
  _  => x :: y :: ys

sortConcat : List (List Bits64) -> List (List Bits64)
sortConcat [] = []
sortConcat (x :: rest) = insertConcat x (sortConcat rest)

extractRuns : List Bits64 -> List Nat -> List (List Bits64)
extractRuns vals (b0 :: b1 :: bs) = take (minus b1 b0) (drop b0 vals) :: extractRuns vals (b1 :: bs)
extractRuns _    _                = []

sortedRunCandidate : List Bits64 -> Collection -> Nat -> Nat -> List Bits64
sortedRunCandidate vals col at runLen =
  let subBounds = take (S runLen) (drop at col.bounds)
  in case (head' subBounds, last' subBounds) of
       (Just s, Just e) => take s vals ++ concat (sortConcat (extractRuns vals subBounds)) ++ drop e vals
       _                => vals

------------------------------------------------------------------------------
-- Deterministic Shrink Engine
------------------------------------------------------------------------------

record ShrinkState (x : Type) where
  constructor MkShrinkState
  best       : Failing x
  bestVals   : List Bits64
  tried      : List (Bits64, List Bits64)
  candidates : Nat
  budgetLeft : Maybe Nat
  progressed : Bool

hasRoom : ShrinkState x -> Bool
hasRoom st = case st.budgetLeft of Nothing => True; Just Z => False; Just _ => True

wasTried : List (Bits64, List Bits64) -> Bits64 -> List Bits64 -> Bool
wasTried [] _ _ = False
wasTried ((d, v) :: rest) dig cand = (d == dig && v == cand) || wasTried rest dig cand

tryCand : (List Bits64 -> Attempt x) -> List Bits64 -> ShrinkState x -> (Bool, ShrinkState x)
tryCand attempt cand st =
  if not (hasRoom st) || shortlexVals cand st.bestVals /= LT then (False, st)
  else
    let dig = digestValues cand
    in if wasTried st.tried dig cand then (False, st)
       else
         let stC = { candidates := S st.candidates
                   , budgetLeft := map pred st.budgetLeft
                   , tried := (dig, cand) :: st.tried } st
         in case attempt cand of
              Holds _ => (False, stC)
              StillFails newTape newFail =>
                if shortlex newTape st.best.tape == LT
                  then
                    let newVals = tapeValuesList newTape
                        kept = filter (\(_, v) => shortlexVals v newVals == LT) stC.tried
                    in (True, MkShrinkState (MkFailing newTape newFail) newVals kept stC.candidates stC.budgetLeft True)
                  else (False, stC)

passDeleteItems : (List Bits64 -> Attempt x) -> List Item -> ShrinkState x -> ShrinkState x
passDeleteItems _ [] st = st
passDeleteItems attempt (it :: rest) st =
  if not (hasRoom st) then st
  else let (acc, st1) = tryCand attempt (withoutItem st.bestVals it) st
       in if acc then st1 else passDeleteItems attempt rest st1

passSpans : Bool -> (List Bits64 -> Attempt x) -> List Span -> ShrinkState x -> ShrinkState x
passSpans _ _ [] st = st
passSpans del attempt (sp :: rest) st =
  if not (hasRoom st) then st
  else if sp.end <= sp.start then passSpans del attempt rest st
  else
    let cand = if del then withoutSlice st.bestVals sp.start sp.end else simplifySlice st.best.tape sp.start sp.end
        (acc, st1) = tryCand attempt cand st
    in if acc then st1 else passSpans del attempt rest st1

passSortCol : (List Bits64 -> Attempt x) -> Collection -> Nat -> Nat -> ShrinkState x -> ShrinkState x
passSortCol _ _ _ Z st = st
passSortCol attempt col at (S left) st =
  if not (hasRoom st) then st
  else
    let rem = minus (minus (length col.bounds) 1) at
    in if rem < 2 then st
       else
         let cand = sortedRunCandidate st.bestVals col at rem
         in if cand == st.bestVals then passSortCol attempt col (S at) left st
            else
              let (acc, st1) = tryCand attempt cand st
              in if acc then st1
                 else let (acc2, st2) = tryCand attempt (sortedRunCandidate st1.bestVals col at 2) st1
                      in if acc2 then st2 else passSortCol attempt col (S at) left st2

passSortCollections : (List Bits64 -> Attempt x) -> List Collection -> ShrinkState x -> ShrinkState x
passSortCollections _ [] st = st
passSortCollections attempt (c :: cs) st =
  if not (hasRoom st) then st
  else let st1 = passSortCol attempt c 0 (length c.bounds) st
       in if st1.progressed then st1 else passSortCollections attempt cs st1

bisectLower : (List Bits64 -> Attempt x) -> Nat -> Nat -> Bits64 -> Bits64 -> ShrinkState x -> ShrinkState x
bisectLower _ _ Z _ _ st = st
bisectLower attempt at (S left) lo hi st =
  if not (hasRoom st) || lo + 1 >= hi then st
  else
    let mid = lo + shiftR (hi - lo) 1
        (acc, st1) = tryCand attempt (replaceAt at mid st.bestVals) st
    in if acc then bisectLower attempt at left lo mid st1 else bisectLower attempt at left mid hi st1

lowerChoiceAt : (List Bits64 -> Attempt x) -> Nat -> ShrinkState x -> ShrinkState x
lowerChoiceAt attempt at st = case checkIndex st.best.tape.len at of
  Nothing => st
  Just fi =>
    let dec = index1 st.best.tape.decisions fi
        lo = dec.range.lo
        val = dec.val
    in if val <= lo || not (hasRoom st) then st
       else
         let (accLo, st1) = tryCand attempt (replaceAt at lo st.bestVals) st
         in if accLo || val - 1 <= lo then st1
            else let (accB, st2) = tryCand attempt (replaceAt at (val - 1) st1.bestVals) st1
                 in if accB then bisectLower attempt at 64 lo (val - 1) st2 else st2

passLowerChoices : (List Bits64 -> Attempt x) -> Nat -> Nat -> ShrinkState x -> ShrinkState x
passLowerChoices _ _ Z st = st
passLowerChoices attempt at (S left) st =
  if not (hasRoom st) then st else passLowerChoices attempt (S at) left (lowerChoiceAt attempt at st)

runRound : (List Bits64 -> Attempt x) -> ShrinkState x -> ShrinkState x
runRound attempt st0 =
  let st = { progressed := False } st0
      (items, cols) = parseCollections st.best.tape
      spansRev = reverse (toList st.best.tape.spans)
      st1 = passDeleteItems attempt (reverse items) st
      st2 = if st1.progressed then st1 else passSpans True attempt spansRev st1
      st3 = if st2.progressed then st2 else passSpans False attempt spansRev st2
      st4 = if st3.progressed then st3 else passSortCollections attempt cols st3
  in if st4.progressed then st4 else passLowerChoices attempt 0 st4.best.tape.len st4

shrinkLoop : (List Bits64 -> Attempt x) -> (st : ShrinkState x)
          -> (0 acc : Accessible ShortlexKeyLT (tapeKey st.best.tape)) -> Shrunk x
shrinkLoop attempt st (Access rec) =
  if not (hasRoom st) then MkShrunk st.best st.candidates BudgetExhausted
  else
    let st1 = runRound attempt st
    in if not st1.progressed
         then MkShrunk st1.best st1.candidates (if hasRoom st1 then Minimal else BudgetExhausted)
         else case checkShortlexLT st1.best.tape st.best.tape of
           Just (MkErased lt) => shrinkLoop attempt st1 (rec (tapeKey st1.best.tape) lt)
           Nothing            => MkShrunk st1.best st1.candidates Minimal

||| Shrink a failing attempt deterministically in well-founded `shortlex` order.
public export
shrinkAttempt : Failing x -> (List Bits64 -> Attempt x) -> ShrinkBudget -> Shrunk x
shrinkAttempt failCase attempt budget =
  let bLeft = case budget of
        Complete  => Nothing
        Bounded n => Just n
      init = MkShrinkState failCase (tapeValuesList failCase.tape) [] 0 bLeft False
  in shrinkLoop attempt init (shortlexKeyWF (tapeKey init.best.tape))

||| Shrink an already-failing generated value against `check : a -> Maybe err`.
public export
shrinkTape : Gen a -> Failing (a, err) -> (a -> Maybe err) -> ShrinkBudget -> Shrunk (a, err)
shrinkTape gen failCase check budget =
  shrinkAttempt failCase
    (\cand =>
      let (v, t) = replayGen gen cand
      in case check v of
           Just e  => StillFails t (v, e)
           Nothing => Holds t)
    budget

||| Check a generated case and shrink it iff it fails.
public export
shrinkIfFailing : Gen a -> (a, Tape) -> (a -> Maybe err) -> ShrinkBudget -> Maybe (Shrunk (a, err))
shrinkIfFailing gen (val0, tape0) check budget =
  map (\err => shrinkTape gen (MkFailing tape0 (val0, err)) check budget) (check val0)
