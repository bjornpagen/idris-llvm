-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Dependent state-indexed state-machine testing.
module Test.Search.Machine

import Data.Fin
import Data.List
import Data.Nat
import Data.Vect
import Test.Search.Finite
import Test.Search.Gen
import Test.Search.Swarm
import Test.Search.Tape

%default total

public export
data Verdict : (st : Type) -> (refusal : Type) -> Type where
  Accepted : (next : st) -> Verdict st refusal
  Refused  : (why : refusal) -> Verdict st refusal

public export nextState : (s : st) -> Verdict st refusal -> st
nextState _ (Accepted next) = next
nextState s (Refused _)     = s

public export
data StepOutcome : Type -> Type where
  StepAccepted : StepOutcome r
  StepRefused  : r -> StepOutcome r

public export
Eq r => Eq (StepOutcome r) where
  StepAccepted    == StepAccepted    = True
  (StepRefused a) == (StepRefused b) = a == b
  _               == _               = False

public export
Show r => Show (StepOutcome r) where
  show StepAccepted    = "accepted"
  show (StepRefused r) = "refused " ++ show r

public export verdictOutcome : Verdict st r -> StepOutcome r
verdictOutcome (Accepted _) = StepAccepted
verdictOutcome (Refused r)  = StepRefused r

public export
{0 r : Type} -> Finite r => Finite (StepOutcome r) where
  count = S (Finite.count {a = r})
  toFin StepAccepted = FZ; toFin (StepRefused x) = FS (toFin x)
  fromFin FZ = StepAccepted; fromFin (FS i) = StepRefused (fromFin i)
  toFrom StepAccepted = Refl; toFrom (StepRefused x) = cong StepRefused (toFrom x)
  fromTo FZ = Refl; fromTo (FS i) = cong FS (fromTo i)

public export
record StepFeature (k : Type) (r : Type) where
  constructor MkStepFeature
  cmdKind : k
  outcome : StepOutcome r

public export (Eq k, Eq r) => Eq (StepFeature k r) where a == b = a.cmdKind == b.cmdKind && a.outcome == b.outcome
public export (Show k, Show r) => Show (StepFeature k r) where show f = show f.cmdKind ++ " " ++ show f.outcome

sfToPair : StepFeature k r -> (k, StepOutcome r); sfToPair (MkStepFeature k o) = (k, o)
pairToSf : (k, StepOutcome r) -> StepFeature k r; pairToSf (k, o) = MkStepFeature k o
0 sfRound : (x : StepFeature k r) -> pairToSf (sfToPair x) = x; sfRound (MkStepFeature _ _) = Refl
0 pairSfRound : (p : (k, StepOutcome r)) -> sfToPair (pairToSf p) = p; pairSfRound (_, _) = Refl

public export
{0 k, r : Type} -> (Finite k, Finite r) => Finite (StepFeature k r) where
  count = Finite.count {a = (k, StepOutcome r)}
  toFin = toFin . sfToPair
  fromFin = pairToSf . fromFin
  toFrom x = rewrite toFrom (sfToPair x) in sfRound x
  fromTo i = rewrite pairSfRound (fromFin {a = (k, StepOutcome r)} i) in fromTo {a = (k, StepOutcome r)} i

public export
data Steps : {0 st, r : Type} -> (cmd : st -> Type) -> (judge : (s0 : st) -> cmd s0 -> Verdict st r) -> st -> Type where
  Done : {0 st, r : Type} -> {0 cmd : st -> Type} -> {0 judge : (s0 : st) -> cmd s0 -> Verdict st r} -> {0 s : st} -> Steps cmd judge s
  Step : {0 st, r : Type} -> {0 cmd : st -> Type} -> {0 judge : (s0 : st) -> cmd s0 -> Verdict st r} -> {0 s : st}
      -> (c : cmd s) -> Steps cmd judge (nextState s (judge s c)) -> Steps cmd judge s

public export
stepsLength : {0 st, r : Type} -> {0 cmd : st -> Type} -> {0 judge : (s0 : st) -> cmd s0 -> Verdict st r} -> {0 s : st} -> Steps cmd judge s -> Nat
stepsLength Done        = 0
stepsLength (Step _ xs) = S (stepsLength xs)

public export
record Machine (st : Type) (cmd : st -> Type) (k : Type) (r : Type) where
  constructor MkMachine
  initial      : st
  weightOfKind : k -> Nat
  kindOf       : {0 s : st} -> cmd s -> k
  genCmd       : (kind : k) -> (s : st) -> Maybe (Gen (cmd s))
  judge        : (s : st) -> cmd s -> Verdict st r
  showCmd      : {0 s : st} -> cmd s -> String

public export
showSteps : {0 st, k, r : Type} -> {0 cmd : st -> Type} -> (mac : Machine st cmd k r) -> {0 s : st} -> Steps cmd mac.judge s -> List String
showSteps mac steps = go steps [<]
  where
    go : {0 s' : st} -> Steps cmd mac.judge s' -> SnocList String -> List String
    go Done acc        = acc <>> []
    go (Step c xs) acc = go xs (acc :< mac.showCmd c)

pickNonEmpty : List (a, Nat) -> Maybe (Gen a)
pickNonEmpty []               = Nothing
pickNonEmpty [(x, _)]         = Just (pure x)
pickNonEmpty ((x, Z) :: xs)   = pickNonEmpty xs
pickNonEmpty ((x, S m) :: xs) = Just (pickWeighted x (S m) ItIsSucc xs)

genStepsFrom : {0 st, k, r : Type} -> {0 cmd : st -> Type} -> Finite k
            => (mac : Machine st cmd k r) -> List (k, Nat) -> (s : st) -> Nat -> Gen (Steps cmd mac.judge s)
genStepsFrom _ _ _ Z = pure Done
genStepsFrom mac on s (S left) =
  let app = mapMaybe (\(kind, w) => map (\g => (g, w)) (mac.genCmd kind s)) on in
  case (pickNonEmpty on, pickNonEmpty app) of
    (Just pickAny, Just pickApp) => do
      c <- withSpan ElementSpan (pickAny >>= \named => maybe (join pickApp) id (mac.genCmd named s))
      map (Step c) (genStepsFrom mac on (nextState s (mac.judge s c)) left)
    _ => pure Done

public export
genSteps : {0 st, k, r : Type} -> {0 cmd : st -> Type} -> Finite k
        => (mac : Machine st cmd k r) -> (minSteps, maxSteps : Nat) -> {auto 0 ok : LTE minSteps maxSteps}
        -> Swarm k -> Gen (Steps cmd mac.judge mac.initial)
genSteps {k} @{_} mac minS maxS @{ok} sw = withSpan ArraySpan $ do
  len <- pickNatRange minS maxS @{ok}
  let active = mapMaybe (\kind => let w = mac.weightOfKind kind * weightNat (weightOf sw kind)
                                  in if w > 0 then Just (kind, w) else Nothing) (allFiniteList k)
  genStepsFrom mac active mac.initial len

public export
genStepsSwarm : {0 st, k, r : Type} -> {0 cmd : st -> Type} -> Finite k
             => {auto 0 nz : NonZero (Finite.count {a = k})}
             -> (mac : Machine st cmd k r) -> (minSteps, maxSteps : Nat) -> {auto 0 ok : LTE minSteps maxSteps}
             -> Gen (Steps cmd mac.judge mac.initial)
genStepsSwarm {k} @{fin} @{nz} mac minS maxS @{ok} =
  genSwarm {f = k} @{fin} @{nz} >>= genSteps @{fin} mac minS maxS @{ok}

public export
data MachineError : Type -> Type -> Type where
  VerdictDiverged : (stepIdx : Nat) -> k -> (expected, actual : StepOutcome r) -> MachineError k r
  RealError       : (stepIdx : Nat) -> k -> String -> MachineError k r

public export
(Show k, Show r) => Show (MachineError k r) where
  show (VerdictDiverged i k exp act) = "step " ++ show i ++ " (" ++ show k ++ "): model predicted " ++ show exp ++ ", SUT answered " ++ show act
  show (RealError i k msg)           = "step " ++ show i ++ " (" ++ show k ++ "): " ++ msg

runStepsGo : {0 st, k, r : Type} -> {0 cmd : st -> Type} -> Monad m => Eq r
          => (mac : Machine st cmd k r)
          -> (sut -> (s : st) -> (c : cmd s) -> (after : st) -> Verdict st r -> m (Either String (sut, StepOutcome r)))
          -> Nat -> sut -> (s : st) -> Steps cmd mac.judge s -> SnocList (StepFeature k r)
          -> m (Either (MachineError k r) (sut, st, List (StepFeature k r)))
runStepsGo _ _ _ cur s Done acc = pure (Right (cur, s, acc <>> []))
runStepsGo mac exec idx cur s (Step c rest) acc = do
  let expected = verdictOutcome (mac.judge s c)
      kind = mac.kindOf c
  res <- exec cur s c (nextState s (mac.judge s c)) (mac.judge s c)
  case res of
    Left msg => pure (Left (RealError idx kind msg))
    Right (cur', actual) =>
      if actual /= expected then pure (Left (VerdictDiverged idx kind expected actual))
      else runStepsGo mac exec (S idx) cur' (nextState s (mac.judge s c)) rest (acc :< MkStepFeature kind actual)

public export
runStepsM : {0 st, k, r : Type} -> {0 cmd : st -> Type} -> Monad m => Eq r
         => (mac : Machine st cmd k r)
         -> ((s : st) -> (c : cmd s) -> (after : st) -> Verdict st r -> m (Either String (StepOutcome r)))
         -> Steps cmd mac.judge mac.initial -> m (Either (MachineError k r) (st, List (StepFeature k r)))
runStepsM mac exec steps =
  map (map (\(_, stEnd, feats) => (stEnd, feats)))
      (runStepsGo mac (\_, s, c, after, v => map (map (\o => ((), o))) (exec s c after v)) 0 () mac.initial steps [<])

record BoxId (a : Type) where
  constructor MkBoxId
  unBoxId : a

Functor BoxId where map f (MkBoxId x) = MkBoxId (f x)
Applicative BoxId where pure = MkBoxId; (MkBoxId f) <*> (MkBoxId x) = MkBoxId (f x)
Monad BoxId where (MkBoxId x) >>= k = k x

public export
runStepsPure : {0 st, k, r : Type} -> {0 cmd : st -> Type} -> Eq r
            => (mac : Machine st cmd k r) -> sut
            -> (sut -> (s : st) -> (c : cmd s) -> (after : st) -> Verdict st r -> Either String (sut, StepOutcome r))
            -> Steps cmd mac.judge mac.initial -> Either (MachineError k r) (sut, st, List (StepFeature k r))
runStepsPure mac sut0 exec steps =
  unBoxId (runStepsGo mac (\cur, s, c, after, v => MkBoxId (exec cur s c after v)) 0 sut0 mac.initial steps [<])
