-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| First-class property values (`explore`, `exhaust`, `stateful`, `interleaved`)
||| uniting choice-stream search, witness-only coverage & kill verification,
||| independent residual risk, and deterministic shortlex shrinking.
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

------------------------------------------------------------------------------
-- Budgets, Reports, and Erased Property Value
------------------------------------------------------------------------------

public export
record Budget where
  constructor MkBudget
  floor, steered   : Nat
  rotating         : Maybe Nat
  shrinkCandidates : ShrinkBudget

public export
defaultBudget : Budget
defaultBudget = MkBudget 50 50 Nothing (Bounded 500)

public export
data PropertyKind = KindExplore | KindExhaust | KindStateful | KindInterleaved

public export
Show PropertyKind where
  show KindExplore     = "explore"
  show KindExhaust     = "exhaust"
  show KindStateful    = "stateful"
  show KindInterleaved = "interleaved"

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
  detail   : String

public export
data PropertyVerdict = PropPassed PropertyPass | PropFailed PropertyFailure

public export
isPassed : PropertyVerdict -> Bool
isPassed (PropPassed _) = True
isPassed (PropFailed _) = False

public export
record Property where
  constructor MkProperty
  kind        : PropertyKind
  run         : String -> Bits64 -> PropertyVerdict
  replay      : String -> ReplayToken -> PropertyVerdict
  fuzz        : String -> Bits64 -> Nat -> PropertyVerdict
  verifyKills : String -> List KillResult
  killCount   : Nat

public export
record NamedProperty where
  constructor MkNamedProperty
  name : String
  prop : Property

public export
named : String -> Property -> NamedProperty
named = MkNamedProperty

------------------------------------------------------------------------------
-- Explore Property (Single Unified Shrink Site)
------------------------------------------------------------------------------

public export
record ExploreSpec (a : Type) (f : Type) where
  constructor MkExploreSpec
  space      : Steered f a
  situations : List (Situation f)
  check      : a -> Either String (List (Situation f))
  showVal    : a -> String
  kept       : List ReplayToken
  kills      : List (Kill a)
  budget     : Budget

record RawFailure (a : Type) where
  constructor MkRawFailure
  phase : String
  gen   : Gen a
  val   : a
  tape  : Tape
  err   : String

shrinkRawFailure : (a -> String) -> (a -> Either String b) -> ShrinkBudget -> RawFailure a -> PropertyVerdict
shrinkRawFailure showVal chk sBudget rf =
  let shrunk = shrinkTape rf.gen (MkFailing rf.tape (rf.val, rf.err))
                          (\x => case chk x of Left e => Just e; Right _ => Nothing)
                          sBudget
      (bestV, bestErr) = shrunk.best.failure
  in PropFailed (Counterexample rf.phase (showVal bestV) bestErr (encodeToken shrunk.best.tape) shrunk.candidates shrunk.ended)

replaySingle : Gen a -> (a -> Either String b) -> (a -> String) -> ReplayToken -> PropertyVerdict
replaySingle gen chk showVal tok = case replayToken gen tok of
  Nothing     => PropFailed (ReplayDecodeError tok)
  Just (v, _) => case chk v of
    Left err => PropFailed (Counterexample "replay" (showVal v) err tok 0 Minimal)
    Right _  => PropPassed (MkPropertyPass 1 0 Nothing "replayed OK")

runKeptTokens : Gen a -> (a -> Either String b) -> List ReplayToken -> Maybe PropertyFailure
runKeptTokens _ _ [] = Nothing
runKeptTokens gen chk (tok :: rest) = case replayToken gen tok of
  Nothing     => Just (ReplayDecodeError tok)
  Just (v, _) => either (Just . KeptFailed tok) (\_ => runKeptTokens gen chk rest) (chk v)

runFloorExplore : {0 f : Type} -> Finite f
               => Gen a -> (a -> Either String (List (Situation f)))
               -> Seed LabelStream -> Nat
               -> Either (RawFailure a) (Tally Witness f, List Tape)
runFloorExplore gen chk seed totalCases = go 0 totalCases emptyTally []
  where
    go : Nat -> Nat -> Tally Witness f -> List Tape -> Either (RawFailure a) (Tally Witness f, List Tape)
    go _ Z t corp = Right (t, corp)
    go idx (S left) t corp =
      let (v, tape) = generateWith gen (caseSeed seed idx)
      in case chk v of
           Left err => Left (MkRawFailure "floor" gen v tape err)
           Right notes =>
             let t1 = addCase notes t
                 corp1 = if t1.discoveries > t.discoveries || length corp < 16 then tape :: corp else corp
             in go (S idx) left t1 corp1

rotateUnreached : Nat -> List a -> List a
rotateUnreached _ [] = []
rotateUnreached k xs@(x :: rest) =
  let shift = modNatNZ k (S (length rest)) ItIsSucc
  in drop shift xs ++ take shift xs

atIdx : Nat -> List a -> Maybe a
atIdx _ []        = Nothing
atIdx Z (y :: _)  = Just y
atIdx (S k) (_ :: ys) = atIdx k ys

pickCorpus : List Tape -> Words -> (Maybe Tape, Maybe Tape, Words)
pickCorpus [] w = (Nothing, Nothing, w)
pickCorpus xs@(t0 :: ts) w =
  let hi = rangeZeroTo (cast (length ts))
      (i1, w1) = betweenRange w hi
      (i2, w2) = betweenRange w1 hi
  in (Just (fromMaybe t0 (atIdx (cast i1) xs)), atIdx (cast i2) xs, w2)

runSteeredExplore : {0 f : Type} -> Finite f
                 => ExploreSpec a f -> Seed LabelStream -> Tally Witness f -> List Tape
                 -> Either (RawFailure a) (Tally Witness f)
runSteeredExplore spec seed wit0 corp0 = go 0 spec.budget.steered wit0 corp0
  where
    go : Nat -> Nat -> Tally Witness f -> List Tape -> Either (RawFailure a) (Tally Witness f)
    go _ Z t _ = Right t
    go idx (S left) t corp =
      let missing = unreached spec.situations t
      in if null missing then Right t
         else
           let turn = rotateUnreached idx missing
               gen = spaceUnder spec.space (pendingFrom turn)
               w0 = caseSeed seed idx
               (v, tape) = case (spec.space, pickCorpus corp w0) of
                 (Plain _, (Just baseT, donorT, w1)) =>
                   let (mut, w2) = mutateTape baseT donorT w1
                   in generate gen (prefixList mut (RandomChooser w2))
                 _ => generateWith gen w0
           in case spec.check v of
                Left err => Left (MkRawFailure "steered" gen v tape err)
                Right notes =>
                  let t1 = addCase notes t
                      corp1 = if t1.discoveries > t.discoveries then tape :: corp else corp
                  in go (S idx) left t1 corp1

runIndepBatch : {0 f : Type} -> Finite f
             => String -> Gen a -> (a -> Either String (List (Situation f)))
             -> Seed RunStream -> Nat -> Nat -> Tally Independent f
             -> Either (RawFailure a) (Tally Independent f)
runIndepBatch phase gen chk seed startIdx count t0 = go startIdx count t0
  where
    go : Nat -> Nat -> Tally Independent f -> Either (RawFailure a) (Tally Independent f)
    go _ Z t = Right t
    go idx (S left) t =
      let (v, tape) = generateWith gen (caseSeed seed idx)
      in case chk v of
           Left err => Left (MkRawFailure phase gen v tape err)
           Right notes => go (S idx) left (addCase notes t)

runRotatingRounds : {0 f : Type} -> Finite f
                 => Gen a -> (a -> Either String (List (Situation f)))
                 -> Seed RunStream -> Nat -> Tally Independent f
                 -> Either (RawFailure a) (Tally Independent f)
runRotatingRounds _ _ _ Z t = Right t
runRotatingRounds gen chk seed (S roundsLeft) t =
  let need = casesToTarget t.discoveries t.sinceNew
  in if need == 0 then Right t
     else case runIndepBatch "rotating" gen chk seed t.cases need t of
       Left rf  => Left rf
       Right t1 => runRotatingRounds gen chk seed roundsLeft t1

checkKillWitness : {0 f : Type} -> Finite f => ExploreSpec a f -> String -> Kill a -> KillResult
checkKillWitness spec label kill =
  let flSeed = floorSeed label
      baseGen = spaceUnder spec.space Nothing
      notesOf : a -> List (Situation f)
      notesOf v = either (const []) id (spec.check v)
      scanFloor : Seed LabelStream -> Nat -> Nat -> Tally Witness f -> Either String (Tally Witness f)
      scanFloor _ _ Z t = Right t
      scanFloor sd idx (S left) t =
        let (v, _) = generateWith baseGen (caseSeed sd idx)
        in either Left (\_ => scanFloor sd (S idx) left (addCase (notesOf v) t)) (kill.mutant v)
      scanSteered : Seed LabelStream -> Nat -> Nat -> Tally Witness f -> Either String ()
      scanSteered _ _ Z _ = Right ()
      scanSteered sd idx (S left) t =
        let missing = unreached spec.situations t
        in if null missing then Right ()
           else let g = spaceUnder spec.space (pendingFrom (rotateUnreached idx missing))
                    (v, _) = generateWith g (caseSeed sd idx)
                in either Left (\_ => scanSteered sd (S idx) left (addCase (notesOf v) t)) (kill.mutant v)
  in case scanFloor flSeed 0 spec.budget.floor emptyTally of
       Left msg  => KillCaught kill.name kill.why ("floor: " ++ msg)
       Right wit => case scanSteered (steeredSeed flSeed) 0 spec.budget.steered wit of
         Left msg => KillCaught kill.name kill.why ("steered: " ++ msg)
         Right () => KillSurvived kill.name kill.why

runExploreSpec : {0 f : Type} -> (Finite f, Show f) => ExploreSpec a f -> String -> Bits64 -> PropertyVerdict
runExploreSpec {f} spec label seed =
  let baseGen = spaceUnder spec.space Nothing
  in case runKeptTokens baseGen spec.check spec.kept of
       Just failK => PropFailed failK
       Nothing =>
         let flSeed = floorSeed label
             rawRes : Either (RawFailure a) (Either (List String) (Nat, Tally Independent f))
             rawRes = do
               (witFloor, corp) <- runFloorExplore baseGen spec.check flSeed spec.budget.floor
               witAll <- runSteeredExplore spec (steeredSeed flSeed) witFloor corp
               let miss = unreached spec.situations witAll
               if not (null miss)
                 then Right (Left (map show miss))
                 else do
                   let rotSeed = rotatingSeed seed flSeed
                   indT <- case spec.budget.rotating of
                     Just k  => runIndepBatch "rotating" baseGen spec.check rotSeed 0 k emptyTally
                     Nothing => runRotatingRounds baseGen spec.check rotSeed (S (Finite.count {a = Situation f})) emptyTally
                   Right (Right (witAll.cases, indT))
         in case rawRes of
              Left rf => shrinkRawFailure spec.showVal spec.check spec.budget.shrinkCandidates rf
              Right (Left missing) => PropFailed (UnreachedSituations missing)
              Right (Right (witCases, indT)) =>
                let res = residualOf indT
                in PropPassed (MkPropertyPass witCases indT.cases (Just res) (show res.risk))

fuzzExploreSpec : {0 f : Type} -> Finite f => ExploreSpec a f -> String -> Bits64 -> Nat -> PropertyVerdict
fuzzExploreSpec spec label seed extra =
  let baseGen = spaceUnder spec.space Nothing
      sd = fuzzSeed (rotatingSeed seed (floorSeed label))
  in case runIndepBatch "fuzz" baseGen spec.check sd 0 extra emptyTally of
       Left rf   => shrinkRawFailure spec.showVal spec.check spec.budget.shrinkCandidates rf
       Right ind => let r = residualOf ind in PropPassed (MkPropertyPass 0 ind.cases (Just r) ("fuzz " ++ show r.risk))

||| Build an `Explore` property value with an explicit `PropertyKind`.
public export
exploreAs : {0 f : Type} -> (Finite f, Show f) => PropertyKind -> ExploreSpec a f -> Property
exploreAs k spec = MkProperty
  k
  (runExploreSpec spec)
  (\_, tok => replaySingle (spaceUnder spec.space Nothing) spec.check spec.showVal tok)
  (fuzzExploreSpec spec)
  (\label => map (checkKillWitness spec label) spec.kills)
  (length spec.kills)

||| Build an `Explore` property value from `ExploreSpec`.
public export
explore : {0 f : Type} -> (Finite f, Show f) => ExploreSpec a f -> Property
explore = exploreAs KindExplore

------------------------------------------------------------------------------
-- Exhaust Property
------------------------------------------------------------------------------

public export
record ExhaustSpec (a : Type) (f : Type) where
  constructor MkExhaustSpec
  gen        : Gen a
  maxChoices : Nat
  maxCases   : Nat
  box        : String
  situations : List (Situation f)
  check      : a -> Either String (List (Situation f))
  showVal    : a -> String
  kept       : List ReplayToken
  kills      : List (Kill a)

||| Build an exact small-scope `Exhaust` property value.
public export
exhaust : {0 f : Type} -> (Finite f, Show f) => ExhaustSpec a f -> Property
exhaust {f} spec = MkProperty KindExhaust runProp (\_, tok => replaySingle spec.gen spec.check spec.showVal tok)
                              (\l, _, _ => runProp l 0) (\_ => map (\k => scanKill k allCases) spec.kills) (length spec.kills)
  where
    allCases : List (a, Tape)
    allCases = enumerate spec.maxChoices spec.maxCases spec.gen

    checkAll : List (a, Tape) -> Tally Witness f -> Either PropertyVerdict (Tally Witness f)
    checkAll [] t = Right t
    checkAll ((v, tp) :: rest) t = case spec.check v of
      Left err    => Left (PropFailed (Counterexample "exhaust" (spec.showVal v) err (encodeToken tp) 0 Minimal))
      Right notes => checkAll rest (addCase notes t)

    runProp : String -> Bits64 -> PropertyVerdict
    runProp _ _ =
      case runKeptTokens spec.gen spec.check spec.kept of
        Just failK => PropFailed failK
        Nothing => case checkAll allCases emptyTally of
          Left fv => fv
          Right wit =>
            let miss = unreached spec.situations wit
            in if not (null miss)
                 then PropFailed (UnreachedSituations (map show miss))
                 else PropPassed (MkPropertyPass wit.cases 0 Nothing ("proved in box: " ++ spec.box))

    scanKill : Kill a -> List (a, Tape) -> KillResult
    scanKill k [] = KillSurvived k.name k.why
    scanKill k ((v, _) :: rest) =
      either (KillCaught k.name k.why . ("exhaust: " ++)) (\_ => scanKill k rest) (k.mutant v)

------------------------------------------------------------------------------
-- Stateful Machine and Interleaved Concurrent Properties
------------------------------------------------------------------------------

public export
record StatefulSpec (st : Type) (cmd : st -> Type) (k : Type) (r : Type) (sut : Type) where
  constructor MkStatefulSpec
  machine            : Machine st cmd k r
  minSteps, maxSteps : Nat
  0 stepsOk          : LTE minSteps maxSteps
  initSut            : sut
  execSut            : sut -> (s : st) -> (c : cmd s) -> (after : st) -> Verdict st r -> Either String (sut, StepOutcome r)
  situations         : List (Situation (StepFeature k r))
  kept               : List ReplayToken
  kills              : List (String, String, sut, sut -> (s : st) -> (c : cmd s) -> (after : st) -> Verdict st r -> Either String (sut, StepOutcome r))
  budget             : Budget

stepSituations : List (StepFeature k r) -> List (Situation (StepFeature k r))
stepSituations feats = map Single feats ++ pairs feats
  where
    pairs : List (StepFeature k r) -> List (Situation (StepFeature k r))
    pairs (a :: b :: rest) = Pair a b :: pairs (b :: rest)
    pairs _                = []

||| Build a dependent state-machine `Stateful` property value.
||| Automatically notes `(cmdKind, Accepted | Refused r)` singles and adjacent
||| transition pairs, and shrinks failing dependent `Steps` via their `Tape`.
public export
stateful : {0 st, k, r, sut : Type} -> {0 cmd : st -> Type}
        -> Finite k => Show k => Finite r => Show r => Eq r
        => {auto 0 nz : NonZero (Finite.count {a = k})}
        -> StatefulSpec st cmd k r sut -> Property
stateful {k} @{finK} @{_} @{finR} @{_} @{_} @{nz} spec =
  let mac = spec.machine
      gen = genStepsSwarm {k} @{finK} @{nz} mac spec.minSteps spec.maxSteps @{spec.stepsOk}
      chk : Steps cmd mac.judge mac.initial -> Either String (List (Situation (StepFeature k r)))
      chk steps = case runStepsPure mac spec.initSut spec.execSut steps of
        Left err            => Left (show err)
        Right (_, _, feats) => Right (stepSituations feats)
      mkKill : (String, String, sut, sut -> (s : st) -> (c : cmd s) -> (after : st) -> Verdict st r -> Either String (sut, StepOutcome r))
            -> Kill (Steps cmd mac.judge mac.initial)
      mkKill (nm, why, s0, ex) = MkKill nm why (\steps =>
        case runStepsPure mac s0 ex steps of
          Left err => Left (show err)
          Right _  => Right ())
  in exploreAs KindStateful (MkExploreSpec
       (Plain gen)
       spec.situations
       chk
       (\steps => "[" ++ fastConcat (intersperse ", " (showSteps mac steps)) ++ "]")
       spec.kept
       (map mkKill spec.kills)
       spec.budget)

public export
record InterleavePropertySpec (n : Nat) (move : Type) (st : Type) (out : Type) where
  constructor MkInterleavePropertySpec
  driver   : SimDriver n st move out
  spec     : InterleaveSpec n move
  strategy : Strategy n
  judge    : Interleaving n move out st -> Either String ()
  kills    : List (String, String, SimDriver n st move out)

||| Build an `Interleaved` concurrent schedule property value.
public export
interleaved : {n : Nat} -> InterleavePropertySpec n move st out -> Property
interleaved ispec = MkProperty KindInterleaved runProp replayProp (\l, _, _ => runProp l 0) killsProp (length ispec.kills)
  where
    runProp : String -> Bits64 -> PropertyVerdict
    runProp _ _ = case runInterleave ispec.driver ispec.spec ispec.strategy ispec.judge of
      Left err  => PropFailed (InterleaveFailure (show err))
      Right rep => PropPassed (MkPropertyPass rep.explored 0 Nothing (show rep))

    replayProp : String -> ReplayToken -> PropertyVerdict
    replayProp _ tok = case decodeToken tok of
      Nothing   => PropFailed (ReplayDecodeError tok)
      Just vals => case runInterleave ispec.driver ispec.spec (DrawnTape vals) ispec.judge of
        Left err  => PropFailed (InterleaveFailure (show err))
        Right rep => PropPassed (MkPropertyPass rep.explored 0 Nothing ("replayed " ++ show rep))

    killsProp : String -> List KillResult
    killsProp _ = map (\(nm, why, badDrv) =>
      case runInterleave badDrv ispec.spec ispec.strategy ispec.judge of
        Left err => KillCaught nm why (show err)
        Right _  => KillSurvived nm why) ispec.kills
