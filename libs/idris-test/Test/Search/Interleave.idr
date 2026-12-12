-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Deterministic `Fin n`-indexed concurrent schedule exploration.
|||
||| Dependencies (`after : Maybe (Fin n)`) and mutual-exclusion lanes
||| (`exclusive : List (List (Fin n))`) cannot name nonexistent sessions.
||| Supports exhaustive DFS with sleep-set partial-order reduction (`Every SleepSets`),
||| full DFS (`Every Full`), Burckhardt PCT priority lowering (`Pct`), tape-drawn
||| schedules (`DrawnTape`), and exact replay scripts (`Script`).
module Test.Search.Interleave

import Data.Bits
import Data.Fin
import Data.List
import Data.List1
import Data.Nat
import Data.Vect
import Test.Search.Gen
import Test.Search.Tape

%default total

------------------------------------------------------------------------------
-- Fin-Indexed Schedule Specification and Strategies
------------------------------------------------------------------------------

||| One concurrent session with a non-empty list of moves and an optional
||| dependency on another session `Fin n` that must finish first.
public export
record SessionSpec (n : Nat) (move : Type) where
  constructor MkSessionSpec
  name  : String
  moves : List1 move
  after : Maybe (Fin n)

||| `n` concurrent sessions indexed by `Fin n`.
public export
Sessions : (n : Nat) -> Type -> Type
Sessions n move = Vect n (SessionSpec n move)

||| Full interleaving problem: `n` sessions plus optional exclusive lanes.
public export
record InterleaveSpec (n : Nat) (move : Type) where
  constructor MkInterleaveSpec
  sessions  : Sessions n move
  exclusive : List (List (Fin n))

||| One scheduling step choosing which session `Fin n` advances next.
public export
data Choice : Nat -> Type where
  RunSession : Fin n -> Choice n

public export
Eq (Choice n) where
  (RunSession a) == (RunSession b) = a == b

public export
Show (Choice n) where
  show (RunSession s) = "S" ++ show (finToNat s)

||| Whether `Every` prunes equivalent commuting orders via sleep sets.
public export
data Reduction = SleepSets | Full

||| Scheduling strategy for `runInterleave`.
public export
data Strategy : Nat -> Type where
  Every     : Reduction -> Strategy n
  Pct       : (priorities : Vect n (Fin n)) -> (changes : List Nat) -> Strategy n
  DrawnTape : List Bits64 -> Strategy n
  Script    : List (Choice n) -> Strategy n

||| Pure deterministic simulator driver.
public export
record SimDriver (n : Nat) (st : Type) (move : Type) (out : Type) where
  constructor MkSimDriver
  initial : st
  step    : Fin n -> move -> st -> (st, out)
  commute : move -> move -> Bool

||| One executed move recorded during a deterministic run.
public export
record MoveRecord (n : Nat) (move : Type) (out : Type) where
  constructor MkMoveRecord
  session : Fin n
  moveIdx : Nat
  action  : move
  output  : out
  clock   : Nat

||| Complete trace of one simulated interleaving handed to the oracle/judge.
public export
record Interleaving (n : Nat) (move : Type) (out : Type) (st : Type) where
  constructor MkInterleaving
  order      : List (MoveRecord n move out)
  finalState : st
  schedule   : List (Choice n)

public export
data InterleaveError : Nat -> Type where
  AfterCycle    : List (Fin n) -> InterleaveError n
  ScriptInvalid : Nat -> Choice n -> String -> InterleaveError n
  JudgeFailed   : List (Choice n) -> String -> InterleaveError n

public export
Show (InterleaveError n) where
  show (AfterCycle cyc) = "after-dependency cycle: " ++ show (map finToNat cyc)
  show (ScriptInvalid at ch why) = "script step " ++ show at ++ " (" ++ show ch ++ "): " ++ why
  show (JudgeFailed sched msg) = msg ++ " [schedule: " ++ fastConcat (intersperse " | " (map show sched)) ++ "]"

public export
record InterleaveReport where
  constructor MkInterleaveReport
  explored : Nat
  pruned   : Nat

public export
Show InterleaveReport where
  show r = "explored=" ++ show r.explored ++ ", pruned=" ++ show r.pruned

------------------------------------------------------------------------------
-- Helpers: Move Counts, Cycle Detection, and Runnable Sessions
------------------------------------------------------------------------------

||| Total number of moves across all sessions (PCT's `k`, and exact DFS depth).
public export
totalMovesOf : Sessions n move -> Nat
totalMovesOf sess = foldl (\acc, s => acc + length (forget s.moves)) 0 sess

listAt : Nat -> List a -> Maybe a
listAt _     []        = Nothing
listAt Z     (x :: _)  = Just x
listAt (S k) (_ :: xs) = listAt k xs

nextMoveOf : Sessions n move -> Vect n Nat -> Fin n -> Maybe move
nextMoveOf sess pcs s = listAt (index s pcs) (forget (index s sess).moves)

isDone : Sessions n move -> Vect n Nat -> Fin n -> Bool
isDone sess pcs s = index s pcs >= length (forget (index s sess).moves)

isRunnable : Sessions n move -> Vect n Nat -> Fin n -> Bool
isRunnable sess pcs s =
  not (isDone sess pcs s) &&
  case (index s sess).after of
    Nothing  => True
    Just dep => isDone sess pcs dep

runnableSessions : {n : Nat} -> Sessions n move -> Vect n Nat -> List (Fin n)
runnableSessions {n} sess pcs = filter (isRunnable sess pcs) (toList (Vect.allFins n))

incAt : Fin n -> Vect n Nat -> Vect n Nat
incAt FZ     (x :: xs) = S x :: xs
incAt (FS i) (x :: xs) = x :: incAt i xs

setAt : Fin n -> a -> Vect n a -> Vect n a
setAt FZ     v (_ :: xs) = v :: xs
setAt (FS i) v (x :: xs) = x :: setAt i v xs

findAfterCycle : {n : Nat} -> Sessions n move -> Maybe (List (Fin n))
findAfterCycle {n} sess = firstJust (map (walk n []) (toList (Vect.allFins n)))
  where
    firstJust : List (Maybe a) -> Maybe a
    firstJust []              = Nothing
    firstJust (Just x :: _)   = Just x
    firstJust (Nothing :: xs) = firstJust xs

    walk : Nat -> List (Fin n) -> Fin n -> Maybe (List (Fin n))
    walk Z _ _ = Nothing
    walk (S left) path cur =
      if elem cur path then Just (reverse (cur :: path))
      else case (index cur sess).after of
        Nothing  => Nothing
        Just dep => walk left (cur :: path) dep

------------------------------------------------------------------------------
-- Generators for PCT Schedules and Drawn Schedules
------------------------------------------------------------------------------

||| Draw a PCT schedule over `n` sessions: a uniform priority permutation and
||| up to `depth - 1` priority-lowering change points among `1..totalMoves`.
public export
genPctSchedule : (n : Nat) -> {auto 0 nz : NonZero n} -> (depth : Nat) -> (totalMoves : Nat)
              -> Gen (Vect n (Fin n), List Nat)
genPctSchedule n depth totMoves = do
  prios <- genShuffle (allFins n)
  let maxChanges = minus depth 1
  chgs <- case totMoves of
    Z   => pure []
    S k => genListRange 0 maxChanges (pickNatRange 1 (S k) @{LTESucc LTEZero})
  pure (prios, chgs)

------------------------------------------------------------------------------
-- Deterministic Simulation Engine (Every / SleepSets, PCT, DrawnTape, Script)
------------------------------------------------------------------------------

record SimState (n : Nat) (move : Type) (out : Type) (st : Type) where
  constructor MkSimState
  pcs      : Vect n Nat
  curState : st
  clock    : Nat
  records  : SnocList (MoveRecord n move out)
  sched    : SnocList (Choice n)

initSim : {n : Nat} -> st -> SimState n move out st
initSim {n} s0 = MkSimState (replicate n 0) s0 0 [<] [<]

stepSim : SimDriver n st move out -> Sessions n move -> Fin n -> SimState n move out st -> Maybe (SimState n move out st, move)
stepSim drv sess s sim = case nextMoveOf sess sim.pcs s of
  Nothing => Nothing
  Just mv =>
    let idx = index s sim.pcs
        (st1, out) = drv.step s mv sim.curState
        clk1 = S sim.clock
        rec = MkMoveRecord s idx mv out clk1
    in Just (MkSimState (incAt s sim.pcs) st1 clk1 (sim.records :< rec) (sim.sched :< RunSession s), mv)

toInterleaving : SimState n move out st -> Interleaving n move out st
toInterleaving sim = MkInterleaving (sim.records <>> []) sim.curState (sim.sched <>> [])

mergeReports : InterleaveReport -> InterleaveReport -> InterleaveReport
mergeReports a b = MkInterleaveReport (a.explored + b.explored) (a.pruned + b.pruned)

keepCommutingSleep : SimDriver n st move out -> Sessions n move -> Vect n Nat -> Fin n -> move -> List (Fin n) -> List (Fin n)
keepCommutingSleep drv sess pcs taken takenMove =
  filter (\other =>
    other /= taken &&
    case nextMoveOf sess pcs other of
      Nothing => False
      Just om => drv.commute om takenMove)

dfsEvery : {n : Nat}
        -> Reduction
        -> SimDriver n st move out
        -> Sessions n move
        -> (Interleaving n move out st -> Either String ())
        -> Nat
        -> List (Fin n)
        -> SimState n move out st
        -> Either (InterleaveError n) InterleaveReport
dfsEvery _ _ _ judge Z _ sim =
  let run = toInterleaving sim
  in case judge run of
       Left msg => Left (JudgeFailed run.schedule msg)
       Right () => Right (MkInterleaveReport 1 0)
dfsEvery red drv sess judge (S rem') sleep sim =
  case runnableSessions sess sim.pcs of
    [] =>
      let run = toInterleaving sim
      in case judge run of
           Left msg => Left (JudgeFailed run.schedule msg)
           Right () => Right (MkInterleaveReport 1 0)
    runnable =>
      let skipped = length (filter (\s => elem s sleep) runnable)
      in case filter (\s => not (elem s sleep)) runnable of
        []    => Right (MkInterleaveReport 0 (max 1 skipped))
        awake => tryAwake awake sleep (MkInterleaveReport 0 skipped)
  where
    tryAwake : List (Fin n) -> List (Fin n) -> InterleaveReport -> Either (InterleaveError n) InterleaveReport
    tryAwake [] _ acc = Right acc
    tryAwake (s :: ss) curSleep acc = case stepSim drv sess s sim of
      Nothing => tryAwake ss curSleep acc
      Just (sim1, mv) =>
        let childSleep = case red of
              Full      => []
              SleepSets => keepCommutingSleep drv sess sim.pcs s mv curSleep
        in case dfsEvery red drv sess judge rem' childSleep sim1 of
             Left err => Left err
             Right rep =>
               let nextSleep = case red of Full => []; SleepSets => s :: curSleep
               in tryAwake ss nextSleep (mergeReports acc rep)

initPctPrios : {n : Nat} -> Vect n (Fin n) -> Nat -> Vect n Int
initPctPrios {n} order numChanges = go 0 (toList order) (replicate n 0)
  where
    top : Int
    top = cast n + cast numChanges
    go : Nat -> List (Fin n) -> Vect n Int -> Vect n Int
    go _ [] acc = acc
    go rank (s :: ss) acc = go (S rank) ss (setAt s (top - cast rank) acc)

indexOfNat : Nat -> Nat -> List Nat -> Maybe Nat
indexOfNat _ _ [] = Nothing
indexOfNat target i (x :: xs) = if target == x then Just i else indexOfNat target (S i) xs

bestPriority : Vect n Int -> List (Fin n) -> Maybe (Fin n)
bestPriority _ [] = Nothing
bestPriority prios (s0 :: ss) = Just (go s0 (index s0 prios) ss)
  where
    go : Fin n -> Int -> List (Fin n) -> Fin n
    go best _ [] = best
    go best bestP (s :: rest) =
      let p = index s prios
      in if p > bestP then go s p rest else go best bestP rest

runPct : {n : Nat} -> SimDriver n st move out -> Sessions n move
      -> Vect n (Fin n) -> List Nat
      -> (Interleaving n move out st -> Either String ())
      -> Either (InterleaveError n) InterleaveReport
runPct drv sess order changes judge =
  let prios0 = initPctPrios order (length changes)
      simEnd = loop (totalMovesOf sess) prios0 (initSim drv.initial)
      run = toInterleaving simEnd
  in case judge run of
       Left msg => Left (JudgeFailed run.schedule msg)
       Right () => Right (MkInterleaveReport 1 0)
  where
    loop : Nat -> Vect n Int -> SimState n move out st -> SimState n move out st
    loop Z _ sim = sim
    loop (S left) prios sim =
      case bestPriority prios (runnableSessions sess sim.pcs) of
        Nothing => sim
        Just s  => case stepSim drv sess s sim of
          Nothing => sim
          Just (sim1, _) =>
            let prios1 = case indexOfNat sim1.clock 0 changes of
                  Nothing => prios
                  Just ci => setAt s (cast ci - cast (length changes)) prios
            in loop left prios1 sim1

runDrawn : {n : Nat} -> SimDriver n st move out -> Sessions n move -> List Bits64
        -> (Interleaving n move out st -> Either String ())
        -> Either (InterleaveError n) InterleaveReport
runDrawn drv sess vals judge =
  let simEnd = loop (totalMovesOf sess) vals (initSim drv.initial)
      run = toInterleaving simEnd
  in case judge run of
       Left msg => Left (JudgeFailed run.schedule msg)
       Right () => Right (MkInterleaveReport 1 0)
  where
    loop : Nat -> List Bits64 -> SimState n move out st -> SimState n move out st
    loop Z _ sim = sim
    loop (S left) xs sim = case runnableSessions sess sim.pcs of
      [] => sim
      [only] => case stepSim drv sess only sim of
        Nothing        => sim
        Just (sim1, _) => loop left xs sim1
      rs@(r0 :: _) =>
        let (pickIdx, restVals) = case xs of
              []       => (the Nat 0, the (List Bits64) [])
              (v :: t) => (cast {to = Nat} (v `mod` cast (length rs)), t)
            chosen = fromMaybe r0 (listAt pickIdx rs)
        in case stepSim drv sess chosen sim of
             Nothing        => sim
             Just (sim1, _) => loop left restVals sim1

runScript : {n : Nat} -> SimDriver n st move out -> Sessions n move -> List (Choice n)
         -> (Interleaving n move out st -> Either String ())
         -> Either (InterleaveError n) InterleaveReport
runScript drv sess choices judge = go 0 choices (initSim drv.initial)
  where
    go : Nat -> List (Choice n) -> SimState n move out st -> Either (InterleaveError n) InterleaveReport
    go _ [] sim =
      let run = toInterleaving sim
      in case judge run of
           Left msg => Left (JudgeFailed run.schedule msg)
           Right () => Right (MkInterleaveReport 1 0)
    go idx (ch@(RunSession s) :: rest) sim =
      if not (isRunnable sess sim.pcs s)
        then Left (ScriptInvalid idx ch "session is not runnable (done or waiting on after)")
        else case stepSim drv sess s sim of
          Nothing        => Left (ScriptInvalid idx ch "session has no remaining moves")
          Just (sim1, _) => go (S idx) rest sim1

||| Execute deterministic interleaving exploration under `strategy`.
public export
runInterleave : {n : Nat}
             -> SimDriver n st move out
             -> InterleaveSpec n move
             -> Strategy n
             -> (Interleaving n move out st -> Either String ())
             -> Either (InterleaveError n) InterleaveReport
runInterleave drv spec strat judge = case findAfterCycle spec.sessions of
  Just cyc => Left (AfterCycle cyc)
  Nothing  => case strat of
    Every red         => dfsEvery red drv spec.sessions judge (totalMovesOf spec.sessions) [] (initSim drv.initial)
    Pct prios changes => runPct drv spec.sessions prios changes judge
    DrawnTape vals    => runDrawn drv spec.sessions vals judge
    Script choices    => runScript drv spec.sessions choices judge
