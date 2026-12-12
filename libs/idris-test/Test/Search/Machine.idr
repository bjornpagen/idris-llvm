-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Dependent state-indexed state-machine testing.
|||
||| Harness invariants live in the command family `cmd : state -> Type` (e.g.
||| `Desc open closed = Live (Fin open) | Stale (Fin closed) | Wild Int`), so
||| commands the harness cannot write are unrepresentable; SUT refusals live in
||| `judge` and a closed `Finite refusal`, automatically recording
||| `(cmdKind, Accepted | Refused r)` features and shrinking valid dependent
||| `Steps` sequences via their underlying `Tape`.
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

------------------------------------------------------------------------------
-- Verdicts, Outcomes, Features, and Dependent Step Traces
------------------------------------------------------------------------------

||| Model verdict on one command: accepted with the next model state, or
||| refused with a closed refusal tag (leaving state unchanged).
public export
data Verdict : (st : Type) -> (refusal : Type) -> Type where
  Accepted : (next : st) -> Verdict st refusal
  Refused  : (why : refusal) -> Verdict st refusal

||| Next model state induced by a `Verdict`.
public export
nextState : (s : st) -> Verdict st refusal -> st
nextState _ (Accepted next) = next
nextState s (Refused _)     = s

||| Observable step outcome answered by the SUT or predicted by the model.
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

public export
verdictOutcome : Verdict st r -> StepOutcome r
verdictOutcome (Accepted _) = StepAccepted
verdictOutcome (Refused r)  = StepRefused r

public export
{0 r : Type} -> Finite r => Finite (StepOutcome r) where
  count = S (Finite.count {a = r})
  toFin StepAccepted    = FZ
  toFin (StepRefused x) = FS (toFin x)
  fromFin FZ     = StepAccepted
  fromFin (FS i) = StepRefused (fromFin i)
  toFrom StepAccepted    = Refl
  toFrom (StepRefused x) = cong StepRefused (toFrom x)
  fromTo FZ     = Refl
  fromTo (FS i) = cong FS (fromTo i)

||| Feature automatically noted per executed step: `(cmdKind, outcome)`.
public export
record StepFeature (k : Type) (r : Type) where
  constructor MkStepFeature
  cmdKind : k
  outcome : StepOutcome r

public export
(Eq k, Eq r) => Eq (StepFeature k r) where
  a == b = a.cmdKind == b.cmdKind && a.outcome == b.outcome

public export
(Show k, Show r) => Show (StepFeature k r) where
  show f = show f.cmdKind ++ " " ++ show f.outcome

sfToPair : StepFeature k r -> (k, StepOutcome r)
sfToPair (MkStepFeature k o) = (k, o)

pairToSf : (k, StepOutcome r) -> StepFeature k r
pairToSf (k, o) = MkStepFeature k o

0 sfRound : (x : StepFeature k r) -> pairToSf (sfToPair x) = x
sfRound (MkStepFeature _ _) = Refl

0 pairSfRound : (p : (k, StepOutcome r)) -> sfToPair (pairToSf p) = p
pairSfRound (_, _) = Refl

public export
{0 k, r : Type} -> (Finite k, Finite r) => Finite (StepFeature k r) where
  count = Finite.count {a = (k, StepOutcome r)}
  toFin x = toFin (sfToPair x)
  fromFin i = pairToSf (fromFin i)
  toFrom x = rewrite toFrom (sfToPair x) in sfRound x
  fromTo i = rewrite pairSfRound (fromFin {a = (k, StepOutcome r)} i) in fromTo {a = (k, StepOutcome r)} i

||| Dependent chain of commands indexed by the model state before each step.
||| Every step is guaranteed well-typed in the state produced by all earlier
||| steps; inapplicable commands are statically unrepresentable.
public export
data Steps : {0 st, r : Type}
          -> (cmd : st -> Type)
          -> (judge : (s0 : st) -> cmd s0 -> Verdict st r)
          -> st -> Type where
  Done : {0 st, r : Type} -> {0 cmd : st -> Type}
      -> {0 judge : (s0 : st) -> cmd s0 -> Verdict st r}
      -> {0 s : st} -> Steps cmd judge s
  Step : {0 st, r : Type} -> {0 cmd : st -> Type}
      -> {0 judge : (s0 : st) -> cmd s0 -> Verdict st r}
      -> {0 s : st}
      -> (c : cmd s)
      -> Steps cmd judge (nextState s (judge s c))
      -> Steps cmd judge s

public export
stepsLength : {0 st, r : Type} -> {0 cmd : st -> Type}
           -> {0 judge : (s0 : st) -> cmd s0 -> Verdict st r}
           -> {0 s : st} -> Steps cmd judge s -> Nat
stepsLength Done        = 0
stepsLength (Step _ xs) = S (stepsLength xs)

------------------------------------------------------------------------------
-- State Machine Specification, Generator, and Executor
------------------------------------------------------------------------------

||| A dependent state machine specification. `genCmd` parses applicability once
||| at the boundary: returning `Nothing` when harness invariants forbid `k` in
||| state `s`, and `Just g` carrying the refined state when legal.
public export
record Machine (st : Type) (cmd : st -> Type) (k : Type) (r : Type) where
  constructor MkMachine
  initial      : st
  weightOfKind : k -> Nat
  kindOf       : {0 s : st} -> cmd s -> k
  genCmd       : (kind : k) -> (s : st) -> Maybe (Gen (cmd s))
  judge        : (s : st) -> cmd s -> Verdict st r
  showCmd      : {0 s : st} -> cmd s -> String

showStepsGo : {0 st, k, r : Type} -> {0 cmd : st -> Type}
           -> (mac : Machine st cmd k r)
           -> {0 s : st} -> Steps cmd mac.judge s -> SnocList String -> List String
showStepsGo _   Done        acc = acc <>> []
showStepsGo mac (Step c xs) acc = showStepsGo mac xs (acc :< mac.showCmd c)

||| Render a dependent `Steps` sequence using the machine's `showCmd`.
||| Takes `mac` directly (avoiding recursive higher-rank eta-closure allocation).
public export
showSteps : {0 st, k, r : Type} -> {0 cmd : st -> Type}
         -> (mac : Machine st cmd k r)
         -> {0 s : st} -> Steps cmd mac.judge s -> List String
showSteps mac steps = showStepsGo mac steps [<]

0 nzAddLeft : (w, rest : Nat) -> NonZero w -> NonZero (w + rest)
nzAddLeft Z     _ nz = void (uninhabited nz)
nzAddLeft (S _) _ _  = ItIsSucc

pickWeighted : (x : a) -> (w : Nat) -> (0 nz : NonZero w) -> List (a, Nat) -> Gen a
pickWeighted x w nz rest =
  let rv = fromList rest
  in map (\i => Builtin.fst (index i ((x, w) :: rv)))
         (weigh (w :: map Builtin.snd rv) @{nzAddLeft w (sumWeights (map Builtin.snd rv)) nz})

pickNonEmpty : List (a, Nat) -> Maybe (Gen a)
pickNonEmpty []               = Nothing
pickNonEmpty [(x, _)]         = Just (pure x)
pickNonEmpty ((x, Z) :: xs)   = pickNonEmpty xs
pickNonEmpty ((x, S m) :: xs) = Just (pickWeighted x (S m) ItIsSucc xs)

activeKinds : {0 st, k, r : Type} -> {0 cmd : st -> Type} -> Finite k
           => Machine st cmd k r -> Swarm k -> List (k, Nat)
activeKinds {k} mac sw =
  List.mapMaybe (\kind =>
    let w = mac.weightOfKind kind * weightNat (weightOf sw kind)
    in if w > 0 then Just (kind, w) else Nothing)
    (allFiniteList k)

applicableCmds : {0 st, k, r : Type} -> {0 cmd : st -> Type}
              -> Machine st cmd k r -> (s : st) -> List (k, Nat) -> List (Gen (cmd s), Nat)
applicableCmds mac s = List.mapMaybe (\(kind, w) => map (\g => (g, w)) (mac.genCmd kind s))

genStepsFrom : {0 st, k, r : Type} -> {0 cmd : st -> Type} -> Finite k
            => (mac : Machine st cmd k r)
            -> List (k, Nat)
            -> (s : st)
            -> Nat
            -> Gen (Steps cmd mac.judge s)
genStepsFrom _ _ _ Z = pure Done
genStepsFrom mac on s (S left) =
  let app = applicableCmds mac s on
  in case (pickNonEmpty on, pickNonEmpty app) of
       (Just pickAny, Just pickApp) => do
         c <- withSpan ElementSpan $ do
           named <- pickAny
           case mac.genCmd named s of
             Just g  => g
             Nothing => do
               g <- pickApp
               g
         rest <- genStepsFrom mac on (nextState s (mac.judge s c)) left
         pure (Step c rest)
       _ => pure Done

||| Generate a well-typed dependent `Steps` program of length in `[minSteps, maxSteps]`
||| under swarm `sw`, wrapped in `ArraySpan` / `ElementSpan` so shrinking deletes
||| and reorders steps while always producing well-typed dependent `Steps`.
public export
genSteps : {0 st, k, r : Type} -> {0 cmd : st -> Type} -> Finite k
        => (mac : Machine st cmd k r)
        -> (minSteps, maxSteps : Nat) -> {auto 0 ok : LTE minSteps maxSteps}
        -> Swarm k
        -> Gen (Steps cmd mac.judge mac.initial)
genSteps @{_} mac minS maxS @{ok} sw = withSpan ArraySpan $ do
  len <- pickNatRange minS maxS @{ok}
  genStepsFrom mac (activeKinds mac sw) mac.initial len

||| Draw a per-case swarm on the tape, then generate dependent `Steps` over it.
public export
genStepsSwarm : {0 st, k, r : Type} -> {0 cmd : st -> Type} -> Finite k
             => {auto 0 nz : NonZero (Finite.count {a = k})}
             -> (mac : Machine st cmd k r)
             -> (minSteps, maxSteps : Nat) -> {auto 0 ok : LTE minSteps maxSteps}
             -> Gen (Steps cmd mac.judge mac.initial)
genStepsSwarm {k} @{fin} @{nz} mac minS maxS @{ok} = do
  sw <- genSwarm {f = k} @{fin} @{nz}
  genSteps @{fin} mac minS maxS @{ok} sw

public export
data MachineError : Type -> Type -> Type where
  VerdictDiverged : (stepIdx : Nat) -> k -> (expected : StepOutcome r) -> (actual : StepOutcome r) -> MachineError k r
  RealError       : (stepIdx : Nat) -> k -> String -> MachineError k r

public export
(Show k, Show r) => Show (MachineError k r) where
  show (VerdictDiverged i k exp act) =
    "step " ++ show i ++ " (" ++ show k ++ "): model predicted " ++ show exp ++ ", SUT answered " ++ show act
  show (RealError i k msg) =
    "step " ++ show i ++ " (" ++ show k ++ "): " ++ msg

runStepsMGo : {0 st, k, r : Type} -> {0 cmd : st -> Type} -> Monad m => Eq r
           => (mac : Machine st cmd k r)
           -> ((s : st) -> (c : cmd s) -> (after : st) -> Verdict st r -> m (Either String (StepOutcome r)))
           -> Nat -> (s : st) -> Steps cmd mac.judge s
           -> SnocList (StepFeature k r)
           -> m (Either (MachineError k r) (st, List (StepFeature k r)))
runStepsMGo _ _ _ s Done acc = pure (Right (s, acc <>> []))
runStepsMGo mac exec idx s (Step c rest) acc = do
  let v = mac.judge s c
      expected = verdictOutcome v
      kind = mac.kindOf c
  res <- exec s c (nextState s (mac.judge s c)) v
  case res of
    Left msg => pure (Left (RealError idx kind msg))
    Right actual =>
      if actual /= expected
        then pure (Left (VerdictDiverged idx kind expected actual))
        else runStepsMGo mac exec (S idx) (nextState s (mac.judge s c)) rest (acc :< MkStepFeature kind actual)

||| Run a dependent `Steps` sequence against any monadic SUT, returning final
||| model state and noted `StepFeature` list on agreement.
public export
runStepsM : {0 st, k, r : Type} -> {0 cmd : st -> Type} -> Monad m => Eq r
         => (mac : Machine st cmd k r)
         -> ((s : st) -> (c : cmd s) -> (after : st) -> Verdict st r -> m (Either String (StepOutcome r)))
         -> Steps cmd mac.judge mac.initial
         -> m (Either (MachineError k r) (st, List (StepFeature k r)))
runStepsM mac exec steps = runStepsMGo mac exec 0 mac.initial steps [<]

runStepsPureGo : {0 st, k, r : Type} -> {0 cmd : st -> Type} -> Eq r
              => (mac : Machine st cmd k r)
              -> (sut -> (s : st) -> (c : cmd s) -> (after : st) -> Verdict st r -> Either String (sut, StepOutcome r))
              -> Nat -> sut -> (s : st) -> Steps cmd mac.judge s
              -> SnocList (StepFeature k r)
              -> Either (MachineError k r) (sut, st, List (StepFeature k r))
runStepsPureGo _ _ _ cur s Done acc = Right (cur, s, acc <>> [])
runStepsPureGo mac exec idx cur s (Step c rest) acc =
  let v = mac.judge s c
      expected = verdictOutcome v
      kind = mac.kindOf c
  in case exec cur s c (nextState s (mac.judge s c)) v of
       Left msg => Left (RealError idx kind msg)
       Right (cur', actual) =>
         if actual /= expected
           then Left (VerdictDiverged idx kind expected actual)
           else runStepsPureGo mac exec (S idx) cur' (nextState s (mac.judge s c)) rest (acc :< MkStepFeature kind actual)

||| Run a dependent `Steps` sequence against a pure state-passing SUT.
public export
runStepsPure : {0 st, k, r : Type} -> {0 cmd : st -> Type} -> Eq r
            => (mac : Machine st cmd k r)
            -> sut
            -> (sut -> (s : st) -> (c : cmd s) -> (after : st) -> Verdict st r -> Either String (sut, StepOutcome r))
            -> Steps cmd mac.judge mac.initial
            -> Either (MachineError k r) (sut, st, List (StepFeature k r))
runStepsPure mac sut0 exec steps = runStepsPureGo mac exec 0 sut0 mac.initial steps [<]
