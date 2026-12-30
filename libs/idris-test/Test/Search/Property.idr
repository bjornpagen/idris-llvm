-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| First-class property values (`explore`, `exhaust`, `stateful`, `interleaved`).
module Test.Search.Property

import Data.Bits
import Data.List
import Data.Nat
import Data.String
import Data.Vect
import Test.Search.Features
import Test.Search.Finite
import Test.Search.Gen
import Test.Search.Interleave
import Test.Search.Machine
import Test.Search.Mutate
import Test.Search.Oracle
import Test.Search.Shrink
import Test.Search.Swarm
import Test.Search.Tape

%default total

public export
record Budget where
  constructor MkBudget
  floor, steered : Nat
  rotating : Maybe Nat
  shrinkCandidates : ShrinkBudget
public export defaultBudget : Budget; defaultBudget = MkBudget 50 50 Nothing (Bounded 500)

public export
data PropertyKind = KindExplore | KindExhaust | KindStateful | KindInterleaved
public export
Show PropertyKind where
  show KindExplore = "explore"; show KindExhaust = "exhaust"; show KindStateful = "stateful"; show KindInterleaved = "interleaved"

public export
data PropertyFailure
  = KeptFailed ReplayToken String
  | Counterexample String String String ReplayToken Nat ShrinkEnd
  | UnreachedSituations (List String)
  | ReplayDecodeError ReplayToken
  | InterleaveFailure String

public export
Show PropertyFailure where
  show (KeptFailed tok msg) = "kept regression [" ++ show tok ++ "] failed: " ++ msg
  show (Counterexample phase valStr msg tok cands end) =
    "[" ++ phase ++ "] " ++ msg ++ "\n  minimal: " ++ valStr
    ++ "\n  replay:  " ++ show tok ++ " (shrunk in " ++ show cands ++ " candidates, " ++ show end ++ ")"
  show (UnreachedSituations sits) = "unreached witness situations: " ++ fastConcat (intersperse ", " sits)
  show (ReplayDecodeError tok)    = "invalid replay token: " ++ show tok
  show (InterleaveFailure msg)    = "interleaving failed: " ++ msg

public export
record PropertyPass where
  constructor MkPropertyPass
  witnessCases, independentCases : Nat
  residual : Maybe Residual
  detail : String

public export
data PropertyVerdict = PropPassed PropertyPass | PropFailed PropertyFailure
public export isPassed : PropertyVerdict -> Bool; isPassed (PropPassed _) = True; isPassed (PropFailed _) = False

public export
record Property where
  constructor MkProperty
  kind : PropertyKind
  run : String -> Bits64 -> PropertyVerdict
  replay : String -> ReplayToken -> PropertyVerdict
  fuzz : String -> Bits64 -> Nat -> PropertyVerdict
  verifyKills : String -> List KillResult
  killCount : Nat

public export
record NamedProperty where
  constructor MkNamedProperty
  name : String
  prop : Property
public export named : String -> Property -> NamedProperty; named = MkNamedProperty

public export
record ExploreSpec (a, f : Type) where
  constructor MkExploreSpec
  space : Steered f a; situations : List (Situation f)
  check : a -> Either String (List (Situation f)); showVal : a -> String
  kept : List ReplayToken; kills : List (Kill a); budget : Budget

record RawFailure (a : Type) where
  constructor MkRawFailure
  phase : String
  gen : Gen a
  val : a
  tape : Tape
  err : String

shrinkRawFailure : (a -> String) -> (a -> Either String b) -> ShrinkBudget -> RawFailure a -> PropertyVerdict
shrinkRawFailure showVal chk sBudget rf =
  let shrunk = shrinkTape rf.gen (MkFailing rf.tape (rf.val, rf.err)) (either Just (const Nothing) . chk) sBudget
      (bestV, bestErr) = shrunk.best.failure
  in PropFailed (Counterexample rf.phase (showVal bestV) bestErr (encodeToken shrunk.best.tape) shrunk.candidates shrunk.ended)

replaySingle : Gen a -> (a -> Either String b) -> (a -> String) -> ReplayToken -> PropertyVerdict
replaySingle gen chk showVal tok = case replayToken gen tok of
  Nothing     => PropFailed (ReplayDecodeError tok)
  Just (v, _) => either (\e => PropFailed (Counterexample "replay" (showVal v) e tok 0 Minimal))
                        (const (PropPassed (MkPropertyPass 1 0 Nothing "replayed OK"))) (chk v)

runKeptTokens : Gen a -> (a -> Either String b) -> List ReplayToken -> Maybe PropertyFailure
runKeptTokens _ _ [] = Nothing
runKeptTokens gen chk (tok :: rest) = case replayToken gen tok of
  Nothing     => Just (ReplayDecodeError tok)
  Just (v, _) => either (Just . KeptFailed tok) (const (runKeptTokens gen chk rest)) (chk v)

runBatch : {0 f : Type} -> {0 p : Phase} -> Finite f
        => Bool -> String -> Gen a -> (a -> Either String (List (Situation f)))
        -> Seed k -> Nat -> Nat -> Tally p f -> List Tape
        -> Either (RawFailure a) (Tally p f, List Tape)
runBatch _ _ _ _ _ _ Z t corp = Right (t, corp)
runBatch keepCorp phase gen chk seed idx (S left) t corp =
  let (v, tape) = generateWith gen (caseSeed seed idx) in
  case chk v of
    Left err    => Left (MkRawFailure phase gen v tape err)
    Right notes =>
      let t1 = addCase notes t
          corp1 = if keepCorp && (t1.discoveries > t.discoveries || length corp < 16) then tape :: corp else corp
      in runBatch keepCorp phase gen chk seed (S idx) left t1 corp1

rotateUnreached : Nat -> List a -> List a
rotateUnreached _ [] = []
rotateUnreached k xs@(_ :: rest) = let s = modNatNZ k (S (length rest)) ItIsSucc in drop s xs ++ take s xs

pickCorpus : List Tape -> Words -> (Maybe Tape, Maybe Tape, Words)
pickCorpus [] w = (Nothing, Nothing, w)
pickCorpus xs@(t0 :: ts) w =
  let hi = rangeZeroTo (cast (length ts))
      (i1, w1) = betweenRange w hi
      (i2, w2) = betweenRange w1 hi
  in (Just (fromMaybe t0 (head' (drop (cast i1) xs))), head' (drop (cast i2) xs), w2)

runSteeredExplore : {0 f : Type} -> Finite f
                 => ExploreSpec a f -> Seed LabelStream -> Tally Witness f -> List Tape -> Either (RawFailure a) (Tally Witness f)
runSteeredExplore spec seed wit0 corp0 = go 0 spec.budget.steered wit0 corp0
  where
    go : Nat -> Nat -> Tally Witness f -> List Tape -> Either (RawFailure a) (Tally Witness f)
    go _ Z t _ = Right t
    go idx (S left) t corp =
      let missing = unreached spec.situations t in
      if null missing then Right t else
        let gen = spaceUnder spec.space (pendingFrom (rotateUnreached idx missing))
            w0 = caseSeed seed idx
            (v, tape) = case (spec.space, pickCorpus corp w0) of
              (Plain _, (Just baseT, donorT, w1)) => let (mut, w2) = mutateTape baseT donorT w1 in generate gen (prefixList mut (RandomChooser w2))
              _ => generateWith gen w0
        in case spec.check v of
             Left err => Left (MkRawFailure "steered" gen v tape err)
             Right notes => let t1 = addCase notes t in go (S idx) left t1 (if t1.discoveries > t.discoveries then tape :: corp else corp)

runRotatingRounds : {0 f : Type} -> Finite f
                 => Gen a -> (a -> Either String (List (Situation f))) -> Seed RunStream -> Nat -> Tally Independent f
                 -> Either (RawFailure a) (Tally Independent f)
runRotatingRounds _ _ _ Z t = Right t
runRotatingRounds gen chk seed (S roundsLeft) t =
  let need = casesToTarget t.discoveries t.sinceNew in
  if need == 0 then Right t
  else runBatch False "rotating" gen chk seed t.cases need t [] >>= \(t1, _) => runRotatingRounds gen chk seed roundsLeft t1

checkKillWitness : {0 f : Type} -> Finite f => ExploreSpec a f -> String -> Kill a -> KillResult
checkKillWitness spec label kill =
  let flSeed = floorSeed label
      baseGen = spaceUnder spec.space Nothing
      notesOf : a -> List (Situation f); notesOf v = either (const []) id (spec.check v)
      scan : Seed LabelStream -> Nat -> Nat -> Tally Witness f -> Bool -> Either String (Tally Witness f)
      scan _ _ Z t _ = Right t
      scan sd idx (S left) t steeredMode =
        let missing = if steeredMode then unreached spec.situations t else []
            g = if steeredMode then spaceUnder spec.space (pendingFrom (rotateUnreached idx missing)) else baseGen
        in if steeredMode && null missing then Right t
           else let (v, _) = generateWith g (caseSeed sd idx)
                in either Left (\_ => scan sd (S idx) left (addCase (notesOf v) t) steeredMode) (kill.mutant v)
  in case scan flSeed 0 spec.budget.floor emptyTally False of
       Left msg  => KillCaught kill.name kill.why ("floor: " ++ msg)
       Right wit => either (KillCaught kill.name kill.why . ("steered: " ++)) (const (KillSurvived kill.name kill.why))
                           (scan (steeredSeed flSeed) 0 spec.budget.steered wit True)

runExploreSpec : {0 f : Type} -> (Finite f, Show f) => ExploreSpec a f -> String -> Bits64 -> PropertyVerdict
runExploreSpec {f} spec label seed =
  let baseGen = spaceUnder spec.space Nothing in
  case runKeptTokens baseGen spec.check spec.kept of
    Just failK => PropFailed failK
    Nothing =>
      let flSeed = floorSeed label
          rawRes = do
            (witFloor, corp) <- runBatch True "floor" baseGen spec.check flSeed 0 spec.budget.floor emptyTally []
            witAll <- runSteeredExplore spec (steeredSeed flSeed) witFloor corp
            let miss = unreached spec.situations witAll
            if not (null miss)
              then Right (Left (map show miss))
              else do
                let rotSeed = rotatingSeed seed flSeed
                (indT, _) <- case spec.budget.rotating of
                  Just k  => runBatch False "rotating" baseGen spec.check rotSeed 0 k emptyTally []
                  Nothing => map (\t => (t, [])) (runRotatingRounds baseGen spec.check rotSeed (S (Finite.count {a = Situation f})) emptyTally)
                Right (Right (witAll.cases, indT))
      in case rawRes of
           Left rf                  => shrinkRawFailure spec.showVal spec.check spec.budget.shrinkCandidates rf
           Right (Left missing)     => PropFailed (UnreachedSituations missing)
           Right (Right (wc, indT)) => let res = residualOf indT in PropPassed (MkPropertyPass wc indT.cases (Just res) (show res.risk))

public export exploreAs : {0 f : Type} -> (Finite f, Show f) => PropertyKind -> ExploreSpec a f -> Property
exploreAs k spec = MkProperty k (runExploreSpec spec)
  (\_, tok => replaySingle (spaceUnder spec.space Nothing) spec.check spec.showVal tok)
  (\label, seed, extra =>
    case runBatch False "fuzz" (spaceUnder spec.space Nothing) spec.check (fuzzSeed (rotatingSeed seed (floorSeed label))) 0 extra emptyTally [] of
      Left rf        => shrinkRawFailure spec.showVal spec.check spec.budget.shrinkCandidates rf
      Right (ind, _) => let r = residualOf ind in PropPassed (MkPropertyPass 0 ind.cases (Just r) ("fuzz " ++ show r.risk)))
  (\label => map (checkKillWitness spec label) spec.kills) (length spec.kills)

public export explore : {0 f : Type} -> (Finite f, Show f) => ExploreSpec a f -> Property
explore = exploreAs KindExplore

public export
record ExhaustSpec (a, f : Type) where
  constructor MkExhaustSpec
  gen : Gen a; maxChoices, maxCases : Nat; box : String; situations : List (Situation f)
  check : a -> Either String (List (Situation f)); showVal : a -> String
  kept : List ReplayToken; kills : List (Kill a)

public export
exhaust : {0 f : Type} -> (Finite f, Show f) => ExhaustSpec a f -> Property
exhaust {f} spec = MkProperty KindExhaust runProp (\_, tok => replaySingle spec.gen spec.check spec.showVal tok)
                              (\l, _, _ => runProp l 0) (\_ => map scanKill spec.kills) (length spec.kills)
  where
    allCases : List (a, Tape)
    allCases = enumerate spec.maxChoices spec.maxCases spec.gen
    checkAll : List (a, Tape) -> Tally Witness f -> Either PropertyVerdict (Tally Witness f)
    checkAll [] t = Right t
    checkAll ((v, tp) :: rest) t = either (\e => Left (PropFailed (Counterexample "exhaust" (spec.showVal v) e (encodeToken tp) 0 Minimal)))
                                          (\ns => checkAll rest (addCase ns t)) (spec.check v)
    runProp : String -> Bits64 -> PropertyVerdict
    runProp _ _ = maybe (either id (\wit => let miss = unreached spec.situations wit in
      if null miss then PropPassed (MkPropertyPass wit.cases 0 Nothing ("proved in box: " ++ spec.box))
      else PropFailed (UnreachedSituations (map show miss))) (checkAll allCases emptyTally)) PropFailed (runKeptTokens spec.gen spec.check spec.kept)
    scanKill : Kill a -> KillResult
    scanKill k = maybe (KillSurvived k.name k.why) id (foldl (\acc, (v, _) => acc <|> either (Just . KillCaught k.name k.why . ("exhaust: " ++)) (const Nothing) (k.mutant v)) Nothing allCases)

public export
record StatefulSpec (st : Type) (cmd : st -> Type) (k, r, sut : Type) where
  constructor MkStatefulSpec
  machine : Machine st cmd k r; minSteps, maxSteps : Nat; 0 stepsOk : LTE minSteps maxSteps
  initSut : sut; execSut : sut -> (s : st) -> (c : cmd s) -> (after : st) -> Verdict st r -> Either String (sut, StepOutcome r)
  situations : List (Situation (StepFeature k r)); kept : List ReplayToken
  kills : List (String, String, sut, sut -> (s : st) -> (c : cmd s) -> (after : st) -> Verdict st r -> Either String (sut, StepOutcome r))
  budget : Budget

public export
stateful : {0 st, k, r, sut : Type} -> {0 cmd : st -> Type} -> Finite k => Show k => Finite r => Show r => Eq r
        => {auto 0 nz : NonZero (Finite.count {a = k})} -> StatefulSpec st cmd k r sut -> Property
stateful {k} @{finK} @{_} @{finR} @{_} @{_} @{nz} spec =
  let mac = spec.machine
      pairs : List (StepFeature k r) -> List (Situation (StepFeature k r))
      pairs (a :: b :: rest) = Pair a b :: pairs (b :: rest); pairs _ = []
      chk = \steps => bimap show (\(_, _, fs) => map Single fs ++ pairs fs) (runStepsPure mac spec.initSut spec.execSut steps)
      mkKill : (String, String, sut, sut -> (s : st) -> (c : cmd s) -> (after : st) -> Verdict st r -> Either String (sut, StepOutcome r)) -> Kill (Steps cmd mac.judge mac.initial)
      mkKill (nm, why, s0, ex) = MkKill nm why (\steps => bimap show (const ()) (runStepsPure mac s0 ex steps))
  in exploreAs KindStateful (MkExploreSpec (Plain (genStepsSwarm {k} @{finK} @{nz} mac spec.minSteps spec.maxSteps @{spec.stepsOk}))
       spec.situations chk (\steps => "[" ++ fastConcat (intersperse ", " (showSteps mac steps)) ++ "]")
       spec.kept (map mkKill spec.kills) spec.budget)

public export
record InterleavePropertySpec (n : Nat) (move, st, out : Type) where
  constructor MkInterleavePropertySpec
  driver : SimDriver n st move out; spec : InterleaveSpec n move; strategy : Strategy n
  judge : Interleaving n move out st -> Either String (); kills : List (String, String, SimDriver n st move out)

public export
interleaved : {n : Nat} -> InterleavePropertySpec n move st out -> Property
interleaved ispec = MkProperty KindInterleaved runProp replayProp (\l, _, _ => runProp l 0)
  (\_ => map (\(nm, why, badDrv) => either (KillCaught nm why . show) (const (KillSurvived nm why))
                 (runInterleave badDrv ispec.spec ispec.strategy ispec.judge)) ispec.kills) (length ispec.kills)
  where
    runStrat : Strategy n -> String -> PropertyVerdict
    runStrat strat pfx = either (PropFailed . InterleaveFailure . show) (\r => PropPassed (MkPropertyPass r.explored 0 Nothing (pfx ++ show r)))
                                (runInterleave ispec.driver ispec.spec strat ispec.judge)
    runProp : String -> Bits64 -> PropertyVerdict; runProp _ _ = runStrat ispec.strategy ""
    replayProp : String -> ReplayToken -> PropertyVerdict
    replayProp _ tok = maybe (PropFailed (ReplayDecodeError tok)) (\vs => runStrat (DrawnTape vs) "replayed ") (decodeToken tok)
