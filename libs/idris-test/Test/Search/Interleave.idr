-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Deterministic `Fin n`-indexed concurrent schedule exploration.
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

public export
record SessionSpec (n : Nat) (move : Type) where
  constructor MkSessionSpec
  name : String
  moves : List1 move
  after : Maybe (Fin n)

public export
Sessions : (n : Nat) -> Type -> Type
Sessions n move = Vect n (SessionSpec n move)

public export
record InterleaveSpec (n : Nat) (move : Type) where
  constructor MkInterleaveSpec
  sessions : Sessions n move
  exclusive : List (List (Fin n))

public export
data Choice : Nat -> Type where RunSession : Fin n -> Choice n
public export
Eq (Choice n) where (RunSession a) == (RunSession b) = a == b
public export
Show (Choice n) where show (RunSession s) = "S" ++ show (finToNat s)

public export
data Reduction = SleepSets | Full

public export
data Strategy : Nat -> Type where
  Every : Reduction -> Strategy n
  Pct : Vect n (Fin n) -> List Nat -> Strategy n
  DrawnTape : List Bits64 -> Strategy n
  Script : List (Choice n) -> Strategy n

public export
record SimDriver (n : Nat) (st, move, out : Type) where
  constructor MkSimDriver
  initial : st
  step : Fin n -> move -> st -> (st, out)
  commute : move -> move -> Bool

public export
record MoveRecord (n : Nat) (move, out : Type) where
  constructor MkMoveRecord
  session : Fin n
  moveIdx : Nat
  action : move
  output : out
  clock : Nat

public export
record Interleaving (n : Nat) (move, out, st : Type) where
  constructor MkInterleaving
  order : List (MoveRecord n move out)
  finalState : st
  schedule : List (Choice n)

public export
data InterleaveError : Nat -> Type where
  AfterCycle    : List (Fin n) -> InterleaveError n
  ScriptInvalid : Nat -> Choice n -> String -> InterleaveError n
  JudgeFailed   : List (Choice n) -> String -> InterleaveError n

public export
Show (InterleaveError n) where
  show (AfterCycle cyc)         = "after-dependency cycle: " ++ show (map finToNat cyc)
  show (ScriptInvalid at ch w)  = "script step " ++ show at ++ " (" ++ show ch ++ "): " ++ w
  show (JudgeFailed sched msg)  = msg ++ " [schedule: " ++ fastConcat (intersperse " | " (map show sched)) ++ "]"

public export
record InterleaveReport where
  constructor MkInterleaveReport
  explored, pruned : Nat
public export
Show InterleaveReport where show r = "explored=" ++ show r.explored ++ ", pruned=" ++ show r.pruned

public export totalMovesOf : Sessions n move -> Nat
totalMovesOf = foldl (\acc, s => acc + length (forget s.moves)) 0

nextMoveOf : Sessions n move -> Vect n Nat -> Fin n -> Maybe move
nextMoveOf sess pcs s = head' (drop (index s pcs) (forget (index s sess).moves))

isDone : Sessions n move -> Vect n Nat -> Fin n -> Bool
isDone sess pcs s = index s pcs >= length (forget (index s sess).moves)

isRunnable : Sessions n move -> Vect n Nat -> Fin n -> Bool
isRunnable sess pcs s = not (isDone sess pcs s) && maybe True (isDone sess pcs) (index s sess).after

runnableSessions : {n : Nat} -> Sessions n move -> Vect n Nat -> List (Fin n)
runnableSessions {n} sess pcs = filter (isRunnable sess pcs) (toList (Vect.allFins n))

setAt : Fin n -> a -> Vect n a -> Vect n a
setAt FZ     v (_ :: xs) = v :: xs
setAt (FS i) v (x :: xs) = x :: setAt i v xs

findAfterCycle : {n : Nat} -> Sessions n move -> Maybe (List (Fin n))
findAfterCycle {n} sess = foldl (\acc, s => acc <|> walk n [] s) Nothing (toList (Vect.allFins n))
  where
    walk : Nat -> List (Fin n) -> Fin n -> Maybe (List (Fin n))
    walk Z _ _ = Nothing
    walk (S left) path cur =
      if elem cur path then Just (reverse (cur :: path))
      else (index cur sess).after >>= walk left (cur :: path)

public export
genPctSchedule : (n : Nat) -> {auto 0 nz : NonZero n} -> (depth, totalMoves : Nat) -> Gen (Vect n (Fin n), List Nat)
genPctSchedule n depth totMoves = do
  prios <- genShuffle (allFins n)
  chgs <- case totMoves of Z => pure []; S k => genListRange 0 (minus depth 1) (pickNatRange 1 (S k) @{LTESucc LTEZero})
  pure (prios, chgs)

record SimState (n : Nat) (move, out, st : Type) where
  constructor MkSimState
  pcs : Vect n Nat
  curState : st
  clock : Nat
  records : SnocList (MoveRecord n move out)
  sched : SnocList (Choice n)

stepSim : SimDriver n st move out -> Sessions n move -> Fin n -> SimState n move out st -> Maybe (SimState n move out st, move)
stepSim drv sess s sim = map (\mv =>
  let idx = index s sim.pcs
      (st1, out) = drv.step s mv sim.curState
      clk1 = S sim.clock
  in (MkSimState (setAt s (S idx) sim.pcs) st1 clk1 (sim.records :< MkMoveRecord s idx mv out clk1) (sim.sched :< RunSession s), mv))
  (nextMoveOf sess sim.pcs s)

finishSim : (Interleaving n move out st -> Either String ()) -> SimState n move out st -> Either (InterleaveError n) InterleaveReport
finishSim judge sim =
  let run = MkInterleaving (sim.records <>> []) sim.curState (sim.sched <>> [])
  in either (Left . JudgeFailed run.schedule) (const (Right (MkInterleaveReport 1 0))) (judge run)

dfsEvery : {n : Nat} -> Reduction -> SimDriver n st move out -> Sessions n move
        -> (Interleaving n move out st -> Either String ()) -> Nat -> List (Fin n) -> SimState n move out st
        -> Either (InterleaveError n) InterleaveReport
dfsEvery _ _ _ judge Z _ sim = finishSim judge sim
dfsEvery red drv sess judge (S rem') sleep sim = case runnableSessions sess sim.pcs of
  [] => finishSim judge sim
  runnable =>
    let skipped = length (filter (`elem` sleep) runnable) in
    case filter (\s => not (elem s sleep)) runnable of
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
              SleepSets => filter (\o => o /= s && maybe False (\x => drv.commute x mv) (nextMoveOf sess sim.pcs o)) curSleep
        in dfsEvery red drv sess judge rem' childSleep sim1 >>= \rep =>
             let nextSleep = case red of Full => []; SleepSets => s :: curSleep in
             tryAwake ss nextSleep (MkInterleaveReport (acc.explored + rep.explored) (acc.pruned + rep.pruned))

runPct : {n : Nat} -> SimDriver n st move out -> Sessions n move -> Vect n (Fin n) -> List Nat
      -> (Interleaving n move out st -> Either String ()) -> Either (InterleaveError n) InterleaveReport
runPct drv sess order changes judge =
  let top : Int = cast n + cast (length changes)
      prios0 = foldl (\acc, (rk, s) => setAt s (top - cast rk) acc) (replicate n 0) (zip [0 .. n] (toList order))
  in finishSim judge (loop (totalMovesOf sess) prios0 (MkSimState (replicate n 0) drv.initial 0 [<] [<]))
  where
    bestPrio : Vect n Int -> List (Fin n) -> Maybe (Fin n)
    bestPrio _ [] = Nothing
    bestPrio pr (s0 :: ss) = Just (foldl (\b, s => if index s pr > index b pr then s else b) s0 ss)
    loop : Nat -> Vect n Int -> SimState n move out st -> SimState n move out st
    loop Z _ sim = sim
    loop (S left) prios sim = case bestPrio prios (runnableSessions sess sim.pcs) of
      Nothing => sim
      Just s  => case stepSim drv sess s sim of
        Nothing        => sim
        Just (sim1, _) =>
          let prios1 = maybe prios (\(ci, _) => setAt s (cast ci - cast (length changes)) prios)
                             (find ((== sim1.clock) . snd) (zip [0 .. length changes] changes))
          in loop left prios1 sim1

runDrawn : {n : Nat} -> SimDriver n st move out -> Sessions n move -> List Bits64
        -> (Interleaving n move out st -> Either String ()) -> Either (InterleaveError n) InterleaveReport
runDrawn drv sess vals judge = finishSim judge (loop (totalMovesOf sess) vals (MkSimState (replicate n 0) drv.initial 0 [<] [<]))
  where
    loop : Nat -> List Bits64 -> SimState n move out st -> SimState n move out st
    loop Z _ sim = sim
    loop (S left) xs sim = case runnableSessions sess sim.pcs of
      []     => sim
      [only] => maybe sim (\(sim1, _) => loop left xs sim1) (stepSim drv sess only sim)
      rs@(r0 :: _) =>
        let (pickIdx, rest) : (Nat, List Bits64) = case xs of [] => (Z, []); (v :: t) => (cast {to = Nat} (v `mod` cast (length rs)), t)
            chosen = fromMaybe r0 (head' (drop pickIdx rs))
        in maybe sim (\(sim1, _) => loop left rest sim1) (stepSim drv sess chosen sim)

runScript : {n : Nat} -> SimDriver n st move out -> Sessions n move -> List (Choice n)
         -> (Interleaving n move out st -> Either String ()) -> Either (InterleaveError n) InterleaveReport
runScript drv sess choices judge = go 0 choices (MkSimState (replicate n 0) drv.initial 0 [<] [<])
  where
    go : Nat -> List (Choice n) -> SimState n move out st -> Either (InterleaveError n) InterleaveReport
    go _ [] sim = finishSim judge sim
    go idx (ch@(RunSession s) :: rest) sim =
      if not (isRunnable sess sim.pcs s) then Left (ScriptInvalid idx ch "session is not runnable (done or waiting on after)")
      else maybe (Left (ScriptInvalid idx ch "session has no remaining moves")) (\(sim1, _) => go (S idx) rest sim1) (stepSim drv sess s sim)

public export
runInterleave : {n : Nat} -> SimDriver n st move out -> InterleaveSpec n move -> Strategy n
             -> (Interleaving n move out st -> Either String ()) -> Either (InterleaveError n) InterleaveReport
runInterleave drv spec strat judge = case findAfterCycle spec.sessions of
  Just cyc => Left (AfterCycle cyc)
  Nothing  => case strat of
    Every red         => dfsEvery red drv spec.sessions judge (totalMovesOf spec.sessions) [] (MkSimState (replicate n 0) drv.initial 0 [<] [<])
    Pct prios changes => runPct drv spec.sessions prios changes judge
    DrawnTape vals    => runDrawn drv spec.sessions vals judge
    Script choices    => runScript drv spec.sessions choices judge
