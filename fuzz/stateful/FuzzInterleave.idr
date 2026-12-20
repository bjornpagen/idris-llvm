-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Deterministic `Test.Search.Interleave` concurrency models of
||| `runtime/Parallel/Pool.cc` (`Every SleepSets`, `Every Full`, `Pct`,
||| `DrawnTape`, `Script`).
|||
||| Verifies:
||| 1. Strictly-once atomic `next.fetch_add(1)` work claiming across `n` threads.
||| 2. Nested `par_for` serial fallback & concurrent caller serialization (zero deadlocks).
||| 3. `Idle | Running | Stopping` shutdown/respawn lifecycle (zero use-after-shutdown).
||| 4. Exact condvar wait/signal audit exposing the real `done_cv` lost-wakeup
|||    deadlock in `runtime/Parallel/Pool.cc:92` (`pthread_cond_signal` vs `broadcast`).
module FuzzInterleave

import Data.Bits
import Data.Fin
import Data.List
import Data.List1
import Data.Maybe
import Data.Nat
import Data.String
import Data.Vect
import Test.Search

%default total

------------------------------------------------------------------------------
-- Helpers
------------------------------------------------------------------------------

incAt : Fin n -> Vect n Nat -> Vect n Nat
incAt FZ     (x :: xs) = S x :: xs
incAt (FS i) (x :: xs) = x :: incAt i xs

setAt : Fin n -> a -> Vect n a -> Vect n a
setAt FZ     v (_ :: xs) = v :: xs
setAt (FS i) v (x :: xs) = x :: setAt i v xs

incNatIdx : {n : Nat} -> Nat -> Vect n Nat -> Vect n Nat
incNatIdx {n} idx v =
  case natToFin idx n of
    Nothing => v
    Just fi => incAt fi v

------------------------------------------------------------------------------
-- 1. Pool.cc Atomic Work-Claiming Model (Caller + 2 Helpers, count = 4)
------------------------------------------------------------------------------

||| Explicit lifecycle state matching `Pool.cc:25`: makes `Running && Stopping`
||| unrepresentable in the healthy model.
public export
data PoolState = PIdle | PRunning | PStopping

public export
Eq PoolState where
  PIdle     == PIdle     = True
  PRunning  == PRunning  = True
  PStopping == PStopping = True
  _         == _         = False

public export
Show PoolState where
  show PIdle     = "Idle"
  show PRunning  = "Running"
  show PStopping = "Stopping"

data ClaimMove
  = MStartJob
  | MReadNext         -- split-phase read (used by RMW mutant; no-op in atomic driver)
  | MClaimWork        -- atomic fetch_add(1) in healthy driver; stale write in RMW mutant
  | MHelperDone
  | MCallerFinish

record ClaimState where
  constructor MkClaimState
  pstate       : PoolState
  generation   : Nat
  nextIdx      : Nat
  remHelpers   : Nat
  claimed      : Vect 4 Nat
  readCache    : Vect 3 Nat      -- per-thread cached `next` for non-atomic RMW mutant
  useAfterStop : Bool
  corruptState : Bool

initClaimState : ClaimState
initClaimState = MkClaimState PIdle 0 0 0 [0, 0, 0, 0] [0, 0, 0] False False

data ClaimOut = OutOk | OutClaimed Nat | OutExhausted | OutFault

data ClaimMutant = ClaimHealthy | ClaimNonAtomicRmw | ClaimSkipRemWait

claimDriver : ClaimMutant -> SimDriver 3 ClaimState ClaimMove ClaimOut
claimDriver mut = MkSimDriver initClaimState stepFn commuteFn
  where
    stepFn : Fin 3 -> ClaimMove -> ClaimState -> (ClaimState, ClaimOut)
    stepFn _ MStartJob st =
      let st1 = { pstate := PRunning, generation $= S, nextIdx := 0, remHelpers := 2 } st
      in (st1, OutOk)
    stepFn tid MReadNext st =
      -- Healthy atomic `fetch_add` does not depend on a separate pre-read;
      -- non-atomic RMW mutant reads `nextIdx` here and writes `cached + 1` in `MClaimWork`.
      ({ readCache := setAt tid st.nextIdx st.readCache } st, OutOk)
    stepFn tid MClaimWork st =
      if st.pstate == PStopping
        then ({ useAfterStop := True } st, OutFault)
        else case mut of
          ClaimNonAtomicRmw =>
            let idx = index tid st.readCache
            in if idx < 4
                 then ({ nextIdx := S idx, claimed := incNatIdx idx st.claimed } st, OutClaimed idx)
                 else (st, OutExhausted)
          _ =>
            let idx = st.nextIdx
            in if idx < 4
                 then ({ nextIdx := S idx, claimed := incNatIdx idx st.claimed } st, OutClaimed idx)
                 else ({ nextIdx := S idx } st, OutExhausted)
    stepFn _ MHelperDone st =
      if st.remHelpers == 0
        then ({ corruptState := True } st, OutFault)
        else ({ remHelpers := minus st.remHelpers 1 } st, OutOk)
    stepFn _ MCallerFinish st =
      case mut of
        ClaimSkipRemWait =>
          -- Mutant sets Idle before helpers finish (simulating broken barrier!)
          if st.remHelpers > 0
            then ({ pstate := PStopping, useAfterStop := True } st, OutFault)
            else ({ pstate := PIdle } st, OutOk)
        _ =>
          -- Caller finishes only once remaining_helpers == 0 (enforced by cond_wait in Pool.cc:154)
          ({ pstate := PIdle } st, OutOk)

    commuteFn : ClaimMove -> ClaimMove -> Bool
    -- In atomic mode, MReadNext is a pure thread-local no-op that commutes with MReadNext.
    commuteFn MReadNext MReadNext = True
    commuteFn _         _         = False

-- Session 0: Caller runs MStartJob -> (drain 2 claims), then waits after helpers finish.
-- To keep `Every SleepSets` + `Every Full` fast and exact, `MStartJob` runs in initial state
-- (or via a 0-step init) while all 3 threads race on claiming the 4 work items!
initClaimRunning : ClaimState
initClaimRunning = MkClaimState PRunning 1 0 2 [0, 0, 0, 0] [0, 0, 0] False False

claimDriverRunning : ClaimMutant -> SimDriver 3 ClaimState ClaimMove ClaimOut
claimDriverRunning mut =
  let d = claimDriver mut
  in { initial := initClaimRunning } d

-- 3 threads racing on 4 work items: each thread does 2 (Read, Claim) rounds (total 6 claim
-- attempts >= 4 items, so all 4 items are guaranteed claimed under any schedule!).
claimSpec : InterleaveSpec 3 ClaimMove
claimSpec = MkInterleaveSpec
  [ MkSessionSpec "Caller"  (MReadNext ::: [MClaimWork, MReadNext, MClaimWork]) Nothing
  , MkSessionSpec "Helper0" (MReadNext ::: [MClaimWork, MReadNext, MClaimWork, MHelperDone]) Nothing
  , MkSessionSpec "Helper1" (MReadNext ::: [MClaimWork, MReadNext, MClaimWork, MHelperDone]) Nothing
  ] []

judgeClaim : Interleaving 3 ClaimMove ClaimOut ClaimState -> Either String ()
judgeClaim run =
  let st = run.finalState
  in if st.useAfterStop then Left "use-after-shutdown detected"
     else if st.corruptState then Left "remaining_helpers underflow"
     else if st.remHelpers /= 0 then Left ("unfinished helpers: " ++ show st.remHelpers)
     else if st.claimed /= [1, 1, 1, 1]
       then Left ("work items NOT claimed strictly once: counts=" ++ show (toList st.claimed))
       else Right ()

propPoolClaimSleepSets : NamedProperty
propPoolClaimSleepSets = named "interleave/pool-work-claim-sleepsets" $
  interleaved (MkInterleavePropertySpec
    (claimDriverRunning ClaimHealthy)
    claimSpec
    (Every SleepSets)
    judgeClaim
    [ ("pool-non-atomic-rmw-claim", "split read/write nextIdx causes duplicate/missed claim", claimDriverRunning ClaimNonAtomicRmw)
    ])

-- Also verify Burckhardt PCT (`Pct`) + `DrawnTape` across randomized priority schedules!
data PctFeat = FPctPass

Eq PctFeat where FPctPass == FPctPass = True
Show PctFeat where show FPctPass = "pct-pass"

Finite PctFeat where
  count = 1
  toFin FPctPass = FZ
  fromFin FZ = FPctPass
  toFrom FPctPass = Refl
  fromTo FZ = Refl

propPoolClaimPct : NamedProperty
propPoolClaimPct = named "interleave/pool-work-claim-pct" $
  explore (MkExploreSpec
    (Plain [| MkPair (genPctSchedule 3 3 (totalMovesOf claimSpec.sessions))
                     (genListRange 4 16 (pickRange (mkRange 0 99))) |])
    [Single FPctPass]
    (\((prios, chgs), tapeVals) => do
      _ <- mapFst show (runInterleave (claimDriverRunning ClaimHealthy) claimSpec (Pct prios chgs) judgeClaim)
      _ <- mapFst show (runInterleave (claimDriverRunning ClaimHealthy) claimSpec (DrawnTape tapeVals) judgeClaim)
      Right [Single FPctPass])
    (\((prios, chgs), _) => "Pct(prios=" ++ show (map finToNat (toList prios)) ++ ", chgs=" ++ show chgs ++ ")")
    []
    [ MkKill "pct-non-atomic-rmw" "PCT catches non-atomic RMW claim bug"
        (\((prios, chgs), _) =>
          mapFst show (map (const ()) (runInterleave (claimDriverRunning ClaimNonAtomicRmw) claimSpec (Pct prios chgs) judgeClaim)))
    ]
    (MkBudget 60 0 (Just 80) (Bounded 200)))

------------------------------------------------------------------------------
-- 2. Nested `par_for` Serial Fallback + Concurrent Caller Serialization
------------------------------------------------------------------------------

data NestMove
  = NOuterStart
  | NOuterClaimWithNested    -- claims outer work; if idx == 0 invokes nested `par_for` (count=2)!
  | NHelperClaim
  | NHelperDone
  | NOuterWaitDone
  | NCaller2TryParFor        -- concurrent caller 2 calls `par_for` (count=2)

record NestState where
  constructor MkNestState
  pstate        : PoolState
  outerNext     : Nat
  outerRem      : Nat
  outerClaimed  : Vect 2 Nat
  nestedClaimed : Vect 2 Nat
  c2Claimed     : Vect 2 Nat
  deadlock      : Bool
  overlapBug    : Bool

initNestState : NestState
initNestState = MkNestState PIdle 0 0 [0, 0] [0, 0] [0, 0] False False

data NestMutant = NestHealthy | NestContendedStealsPool | NestNestedBlocks

nestDriver : NestMutant -> SimDriver 3 NestState NestMove Bool
nestDriver mut = MkSimDriver initNestState stepFn commuteFn
  where
    runOuterClaim : NestState -> (NestState, Bool)
    runOuterClaim st =
      let idx = st.outerNext
          st1 = if idx < 2
                  then { outerNext := S idx, outerClaimed := incNatIdx idx st.outerClaimed } st
                  else { outerNext := S idx } st
      in if idx == 0
           then -- Whichever worker claims idx == 0 runs nested `par_for(2)`!
             if st1.pstate /= PIdle
               then case mut of
                 NestNestedBlocks => ({ deadlock := True } st1, False)
                 _ =>
                   -- Exact Pool.cc:127-131 serial fallback (`runSerial`)!
                   ({ nestedClaimed := incNatIdx 0 (incNatIdx 1 st1.nestedClaimed) } st1, True)
               else ({ nestedClaimed := incNatIdx 0 (incNatIdx 1 st1.nestedClaimed) } st1, True)
           else (st1, True)

    stepFn : Fin 3 -> NestMove -> NestState -> (NestState, Bool)
    stepFn _ NOuterStart st =
      if st.pstate /= PIdle
        then ({ overlapBug := True } st, False)
        else ({ pstate := PRunning, outerNext := 0, outerRem := 1 } st, True)
    stepFn _ NOuterClaimWithNested st =
      runOuterClaim st
    stepFn _ NHelperClaim st =
      if st.pstate /= PRunning then (st, False) else runOuterClaim st
    stepFn _ NHelperDone st =
      ({ outerRem := minus st.outerRem 1 } st, True)
    stepFn _ NOuterWaitDone st =
      if st.outerRem == 0
        then ({ pstate := PIdle } st, True)
        else (st, True)
    stepFn _ NCaller2TryParFor st =
      if st.pstate /= PIdle
        then case mut of
          NestContendedStealsPool =>
            -- Mutant ignores `state != Idle` guard and clobbers Caller 1's active pool!
            ({ outerNext := 0, overlapBug := True, c2Claimed := [1, 1] } st, False)
          _ =>
            -- Exact Pool.cc:127-131: contended caller executes inline serially!
            ({ c2Claimed := incNatIdx 0 (incNatIdx 1 st.c2Claimed) } st, True)
        else
          -- Pool is Idle: Caller 2 runs cleanly and returns pool to Idle
          ({ c2Claimed := incNatIdx 0 (incNatIdx 1 st.c2Claimed) } st, True)

    commuteFn : NestMove -> NestMove -> Bool
    commuteFn _ _ = False

-- S0 starts job, drains (incl. nested par_for), and finishes.
-- S1 is helper (starts after S0's initial state is Running — modeled by starting in Running).
-- S2 is concurrent Caller 2 calling `par_for` at any interleaving point!
initNestRunning : NestState
initNestRunning = MkNestState PRunning 0 1 [0, 0] [0, 0] [0, 0] False False

nestDriverRunning : NestMutant -> SimDriver 3 NestState NestMove Bool
nestDriverRunning mut = { initial := initNestRunning } (nestDriver mut)

nestSpec : InterleaveSpec 3 NestMove
nestSpec = MkInterleaveSpec
  [ MkSessionSpec "Caller1" (NOuterClaimWithNested ::: [NOuterClaimWithNested, NOuterWaitDone]) Nothing
  , MkSessionSpec "Helper1" (NHelperClaim ::: [NHelperClaim, NHelperDone]) Nothing
  , MkSessionSpec "Caller2" (NCaller2TryParFor ::: []) Nothing
  ] []

judgeNest : Interleaving 3 NestMove Bool NestState -> Either String ()
judgeNest run =
  let st = run.finalState
  in if st.deadlock then Left "nested par_for deadlocked!"
     else if st.overlapBug then Left "contended caller corrupted active pool!"
     else if st.outerClaimed /= [1, 1] then Left ("outer claimed=" ++ show (toList st.outerClaimed))
     else if st.nestedClaimed /= [1, 1] then Left ("nested claimed=" ++ show (toList st.nestedClaimed))
     else if st.c2Claimed /= [1, 1] then Left ("caller2 claimed=" ++ show (toList st.c2Claimed))
     else Right ()

propPoolNestedContended : NamedProperty
propPoolNestedContended = named "interleave/pool-nested-and-contended" $
  interleaved (MkInterleavePropertySpec
    (nestDriverRunning NestHealthy)
    nestSpec
    (Every SleepSets)
    judgeNest
    [ ("pool-contended-steals", "contended caller clobbers active pool instead of serial fallback", nestDriverRunning NestContendedStealsPool)
    , ("pool-nested-deadlock", "nested par_for blocks waiting for pool instead of serial fallback", nestDriverRunning NestNestedBlocks)
    ])

------------------------------------------------------------------------------
-- 3. Shutdown & Respawn Lifecycle (Zero Use-After-Shutdown!)
------------------------------------------------------------------------------

data LifeMove
  = LJob1Claim
  | LJob1CallerEnd
  | LJob1HelperEnd
  | LTryShutdownAndRespawn

record LifeState where
  constructor MkLifeState
  pstate        : PoolState
  badRunAndStop : Bool
  useAfterStop  : Bool
  job1Next      : Nat
  job1Rem       : Nat
  caller1Done   : Bool
  shutPending   : Bool
  helper1Joined : Bool
  job1Claimed   : Vect 2 Nat
  job2Claimed   : Vect 2 Nat

initLifeState : LifeState
initLifeState = MkLifeState PRunning False False 0 1 False False False [0, 0] [0, 0]

data LifeMutant = LifeHealthy | LifeRunningAndStopping

completePendingShutdownAndRespawn : LifeState -> LifeState
completePendingShutdownAndRespawn st =
  -- Pool transitioned Running -> Idle -> Stopping (joins Helper1) -> Idle -> Respawn Job2 -> Idle
  { pstate := PIdle, shutPending := False, helper1Joined := True, job2Claimed := [1, 1] } st

lifeDriver : LifeMutant -> SimDriver 3 LifeState LifeMove Bool
lifeDriver mut = MkSimDriver initLifeState stepFn (\_, _ => False)
  where
    maybeFinishJob1 : LifeState -> LifeState
    maybeFinishJob1 st =
      if st.caller1Done && st.job1Rem == 0
        then let stIdle = { pstate := PIdle } st
             in if stIdle.shutPending
                  then completePendingShutdownAndRespawn stIdle
                  else stIdle
        else st

    stepFn : Fin 3 -> LifeMove -> LifeState -> (LifeState, Bool)
    stepFn _ LJob1Claim st =
      if st.pstate == PStopping || st.badRunAndStop
        then ({ useAfterStop := True } st, False)
        else let idx = st.job1Next
             in if idx < 2
                  then ({ job1Next := S idx, job1Claimed := incNatIdx idx st.job1Claimed } st, True)
                  else ({ job1Next := S idx } st, True)
    stepFn _ LJob1CallerEnd st =
      (maybeFinishJob1 ({ caller1Done := True } st), True)
    stepFn _ LJob1HelperEnd st =
      (maybeFinishJob1 ({ job1Rem := minus st.job1Rem 1 } st), True)
    stepFn _ LTryShutdownAndRespawn st =
      if st.pstate == PIdle
        then (completePendingShutdownAndRespawn st, True)
        else case mut of
          LifeRunningAndStopping =>
            -- Mutant forces `Stopping` while `Running` (`Running && Stopping`!)
            ({ pstate := PStopping, badRunAndStop := True } st, False)
          LifeHealthy =>
            -- Healthy `Pool.cc`: waits on `done_cv` until `state == Idle`
            ({ shutPending := True } st, True)

lifeSpec : InterleaveSpec 3 LifeMove
lifeSpec = MkInterleaveSpec
  [ MkSessionSpec "Caller1"         (LJob1Claim ::: [LJob1Claim, LJob1CallerEnd]) Nothing
  , MkSessionSpec "Helper1"         (LJob1Claim ::: [LJob1Claim, LJob1HelperEnd]) Nothing
  , MkSessionSpec "ShutdownRespawn" (LTryShutdownAndRespawn ::: []) Nothing
  ] []

judgeLife : Interleaving 3 LifeMove Bool LifeState -> Either String ()
judgeLife run =
  let st = run.finalState
  in if st.badRunAndStop then Left "illegal Running && Stopping state reached!"
     else if st.useAfterStop then Left "use-after-shutdown detected!"
     else if not st.helper1Joined then Left "helper1 not cleanly joined during shutdown!"
     else if st.job1Claimed /= [1, 1] then Left ("job1 claimed=" ++ show (toList st.job1Claimed))
     else if st.job2Claimed /= [1, 1] then Left ("job2 claimed=" ++ show (toList st.job2Claimed))
     else if st.pstate /= PIdle then Left ("final state not Idle: " ++ show st.pstate)
     else Right ()

propPoolShutdownRespawn : NamedProperty
propPoolShutdownRespawn = named "interleave/pool-shutdown-respawn" $
  interleaved (MkInterleavePropertySpec
    (lifeDriver LifeHealthy)
    lifeSpec
    (Every SleepSets)
    judgeLife
    [ ("pool-running-and-stopping", "allows Stopping while Running (use-after-shutdown)", lifeDriver LifeRunningAndStopping)
    ])

------------------------------------------------------------------------------
-- 4. Exact `Pool.cc:92` `done_cv` Condvar Audit (`signal` vs `broadcast`)
------------------------------------------------------------------------------

-- Models the exact pthread_condvar interaction in `runtime/Parallel/Pool.cc`:
--   - Healthy (`CvSeparateCvs`): `job_done_cv` exclusively for `remaining_helpers == 0`
--     (`par_for`) and `idle_cv` exclusively for `state == Idle` (`shutdown`).
--   - Killed mutant 1 (`CvSignalSharedDoneCvBug`): overloading one `done_cv` for both
--     predicates and calling `pthread_cond_signal` lets `shutdown` steal `par_for`'s
--     wakeup -> permanent deadlock (pinned regression for the original Pool.cc:92 bug!).
--   - Killed mutant 2 (`CvMissingIdleBroadcastBug`): forgetting to broadcast `idle_cv`
--     when returning to `Idle` leaves `shutdown` permanently asleep.
data CvMove = CvParWait | CvParFinish | CvWorkerDec | CvShutWait | CvShutFinish

record CvState where
  constructor MkCvState
  pstate        : PoolState
  remHelpers    : Nat
  parAsleep     : Bool
  shutAsleep    : Bool
  -- Queue of threads parked on the shared `done_cv` (used only by the buggy mutant).
  doneCvQueue   : List (Fin 3)
  parDone       : Bool
  shutDone      : Bool

initCvState : CvState
initCvState = MkCvState PRunning 1 False False [] False False

data CvMode
  = CvSeparateCvs
  | CvBroadcastSharedDoneCv
  | CvSignalSharedDoneCvBug
  | CvMissingIdleBroadcastBug

cvDriver : CvMode -> SimDriver 3 CvState CvMove Bool
cvDriver mode = MkSimDriver initCvState stepFn (\_, _ => False)
  where
    park : Fin 3 -> List (Fin 3) -> List (Fin 3)
    park t q = if elem t q then q else t :: q

    wakeOneShared : CvState -> CvState
    wakeOneShared st = case st.doneCvQueue of
      [] => st
      (w :: rest) =>
        if w == FZ
          then { parAsleep := False, doneCvQueue := rest } st
          else { shutAsleep := False, doneCvQueue := rest } st

    wakeAllShared : CvState -> CvState
    wakeAllShared st = { parAsleep := False, shutAsleep := False, doneCvQueue := [] } st

    stepFn : Fin 3 -> CvMove -> CvState -> (CvState, Bool)
    stepFn _ CvParWait st =
      if st.remHelpers > 0
        then case mode of
          CvSeparateCvs             => ({ parAsleep := True } st, True)
          CvMissingIdleBroadcastBug => ({ parAsleep := True } st, True)
          _                         => ({ parAsleep := True, doneCvQueue := park FZ st.doneCvQueue } st, True)
        else (st, True)
    stepFn _ CvParFinish st =
      if st.parAsleep || st.remHelpers > 0
        then (st, False)
        else case mode of
          CvSeparateCvs             => ({ pstate := PIdle, parDone := True, shutAsleep := False } st, True)
          CvMissingIdleBroadcastBug => ({ pstate := PIdle, parDone := True } st, True)
          _                         => (wakeAllShared ({ pstate := PIdle, parDone := True } st), True)
    stepFn _ CvWorkerDec st =
      let st1 = { remHelpers := minus st.remHelpers 1 } st
      in if st1.remHelpers == 0
           then case mode of
             CvSeparateCvs             => ({ parAsleep := False } st1, True)
             CvMissingIdleBroadcastBug => ({ parAsleep := False } st1, True)
             CvBroadcastSharedDoneCv   => (wakeAllShared st1, True)
             CvSignalSharedDoneCvBug   => (wakeOneShared st1, True)
           else (st1, True)
    stepFn _ CvShutWait st =
      if st.pstate /= PIdle
        then case mode of
          CvSeparateCvs             => ({ shutAsleep := True } st, True)
          CvMissingIdleBroadcastBug => ({ shutAsleep := True } st, True)
          _                         => ({ shutAsleep := True, doneCvQueue := park (FS (FS FZ)) st.doneCvQueue } st, True)
        else (st, True)
    stepFn _ CvShutFinish st =
      if st.shutAsleep
        then (st, False)
        else if st.pstate /= PIdle
          then case mode of
            CvSeparateCvs             => ({ shutAsleep := True } st, False)
            CvMissingIdleBroadcastBug => ({ shutAsleep := True } st, False)
            _                         => ({ shutAsleep := True, doneCvQueue := park (FS (FS FZ)) st.doneCvQueue } st, False)
          else ({ shutDone := True } st, True)

cvSpec : InterleaveSpec 3 CvMove
cvSpec = MkInterleaveSpec
  [ MkSessionSpec "ParFor"   (CvParWait ::: [CvParFinish]) Nothing
  , MkSessionSpec "Worker"   (CvWorkerDec ::: []) Nothing
  , MkSessionSpec "Shutdown" (CvShutWait ::: [CvShutFinish]) Nothing
  ] []

judgeCv : Interleaving 3 CvMove Bool CvState -> Either String ()
judgeCv run =
  let st = run.finalState
  in if st.parAsleep && st.shutAsleep
       then Left "LOST-WAKEUP DEADLOCK: ParFor AND Shutdown both permanently asleep!"
     else if st.parAsleep
       then Left "DEADLOCK: ParFor permanently asleep!"
     else if st.shutAsleep
       then Left "DEADLOCK: Shutdown permanently asleep!"
     else Right ()

propDoneCvSeparateCvs : NamedProperty
propDoneCvSeparateCvs = named "interleave/pool-separate-job-idle-cvs" $
  interleaved (MkInterleavePropertySpec
    (cvDriver CvSeparateCvs)
    cvSpec
    (Every SleepSets)
    judgeCv
    [ ("pool-shared-donecv-signal-lost-wakeup",
       "overloaded done_cv with pthread_cond_signal wakes Shutdown instead of ParFor -> deadlock",
       cvDriver CvSignalSharedDoneCvBug)
    , ("pool-missing-idlecv-broadcast",
       "omitting idle_cv broadcast on Idle transition leaves Shutdown permanently asleep",
       cvDriver CvMissingIdleBroadcastBug)
    ])

propDoneCvBroadcastAlt : NamedProperty
propDoneCvBroadcastAlt = named "interleave/pool-donecv-broadcast-alt" $
  interleaved (MkInterleavePropertySpec
    (cvDriver CvBroadcastSharedDoneCv)
    cvSpec
    (Every SleepSets)
    judgeCv
    [ ("pool-shared-donecv-signal-lost-wakeup",
       "overloaded done_cv with pthread_cond_signal wakes Shutdown instead of ParFor -> deadlock",
       cvDriver CvSignalSharedDoneCvBug)
    ])

------------------------------------------------------------------------------
-- Exported Property List
------------------------------------------------------------------------------

propPoolNestedFull : NamedProperty
propPoolNestedFull = named "interleave/pool-nested-and-contended-full" $
  interleaved (MkInterleavePropertySpec
    (nestDriverRunning NestHealthy)
    nestSpec
    (Every Full)
    judgeNest
    [ ("pool-contended-steals-full", "Full DFS catches contended pool steal", nestDriverRunning NestContendedStealsPool)
    ])

public export
interleaveProperties : List NamedProperty
interleaveProperties =
  [ propPoolClaimSleepSets
  , propPoolClaimPct
  , propPoolNestedContended
  , propPoolNestedFull
  , propPoolShutdownRespawn
  , propDoneCvSeparateCvs
  , propDoneCvBroadcastAlt
  ]
