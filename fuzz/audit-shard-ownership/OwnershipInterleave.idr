-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exhaustive `Test.Search.Interleave` concurrency and linear-ownership audit
||| of `runtime/Shard/Shard.cc` (`Every SleepSets` and `Every Full`).
|||
||| Verifies:
||| 1. Bounded MPSC inbox linear ownership conservation across split-phase
|||    reserve/publish, consumer pop, cancel/reset_cancel, and shutdown drain
|||    (plus mutant controls proving the oracle catches leaks and double-drops).
||| 2. Reserve-to-publish vs shutdown drain race:
|||    - With `ActiveSenderGuard` (in-flight sender finishes before drain): 0 leaks.
|||    - Without `ActiveSenderGuard` (naive drain): exact counterexample where
|||      an unpublished reserved slot halts `tryPop` and leaks published successors.
|||    - External sender entry vs single-phase `munmap`: exact UAF counterexample.
||| 3. Contended external inline dispatch vs `shutdown` (`Shard.cc:440-450`):
|||    - Exact counterexample proving `runContendedExternalInline` UAFs `rt`
|||      after `shutdown` observes `dispatch_active == false` and unmaps `rt`.
|||    - Verified fix model using an `active_inline` counter passes all schedules.
||| 4. `shutdown` while worker waits in `recv_wait` (`Shard.cc:699-711`):
|||    - Exact counterexample proving AB/BA deadlock because `shutting_down`
|||      and `inbox.wake()` run AFTER `while (dispatch_active)`.
|||    - Verified fix model (publish `shutting_down` + wake before `idle_cv` wait).
||| 5. Partial startup failure (`Starting -> Aborting` broadcast vs signal mutant).
module OwnershipInterleave

import Data.Fin
import Data.List
import Data.List1
import Data.Maybe
import Data.Nat
import Data.String
import Data.Vect
import System
import Test.Search.Interleave

%default total

------------------------------------------------------------------------------
-- Vect Helpers
------------------------------------------------------------------------------

setAt : Fin n -> a -> Vect n a -> Vect n a
setAt FZ     v (_ :: xs) = v :: xs
setAt (FS i) v (x :: xs) = x :: setAt i v xs

allVec : (a -> Bool) -> Vect n a -> Bool
allVec _ []        = True
allVec p (x :: xs) = p x && allVec p xs

------------------------------------------------------------------------------
-- 1. Bounded MPSC Linear Ownership Conservation Model
--    2 Producers (S0, S1) + 1 Consumer (S2) + 1 Cancel/Reset Controller (S3)
--    + 1 Post-Dispatch Shutdown Drain (S4, after S0/S1/S2/S3 or modeled cleanly)
------------------------------------------------------------------------------

||| Per-token ownership accounting (tracks exact destruction count and sender state).
record TokenTrack where
  constructor MkTokenTrack
  senderZeroed : Bool
  destroyRecv  : Nat
  destroyRej   : Nat
  destroyShut  : Nat
  uafHit       : Bool

initTok : TokenTrack
initTok = MkTokenTrack False 0 0 0 False

totalDestroyed : TokenTrack -> Nat
totalDestroyed t = t.destroyRecv + t.destroyRej + t.destroyShut

||| One ring cell in the 2-slot bounded MPSC inbox (`cap = 2` shrinks wraparound
||| and full-ring backpressure into the small scope!).
data CellState : Type where
  CEmpty     : CellState
  CReserved  : (tok : Fin 2) -> CellState
  CPublished : (tok : Fin 2) -> CellState

||| Per-producer local phase across the split reserve/publish boundary.
data ProdPhase : Type where
  PInit      : ProdPhase
  PReserved  : (slot : Fin 2) -> ProdPhase
  PAccepted  : ProdPhase
  PRejected  : ProdPhase
  PDone      : ProdPhase

data MpscMove
  = MReserve (Fin 2)    -- check cancelled/shutting_down + ring full + tail CAS
  | MPublish (Fin 2)    -- write cell.msg + seq store + zero *msg (or sender-drop if rejected)
  | MFinishSender (Fin 2) -- sender cleanup (must NOT drop if accepted; MUST drop if rejected)
  | MConsumeTry         -- consumer tryPop (if message ready, destroyRecv += 1)
  | MConsumeWait        -- consumer recv_wait (returns false if cancelled/shutting_down)
  | MCancel             -- idris_rt_shard_cancel
  | MResetCancel        -- idris_rt_shard_reset_cancel
  | MShutdownDrain      -- post-dispatch shutdown drain (calls drop_unconsumed)

data MpscMutant
  = MpscHealthy
  | MpscMutantSkipShutdownDrain
  | MpscMutantSenderDoubleDrop

Eq MpscMutant where
  MpscHealthy                 == MpscHealthy                 = True
  MpscMutantSkipShutdownDrain == MpscMutantSkipShutdownDrain = True
  MpscMutantSenderDoubleDrop  == MpscMutantSenderDoubleDrop  = True
  _                           == _                           = False

record MpscState where
  constructor MkMpscState
  cells        : Vect 2 CellState
  headIdx      : Nat
  tailIdx      : Nat
  cancelled    : Bool
  shuttingDown : Bool
  prodPhase    : Vect 2 ProdPhase
  tokens       : Vect 2 TokenTrack

initMpscState : MpscState
initMpscState = MkMpscState
  [CEmpty, CEmpty]
  0 0
  False False
  [PInit, PInit]
  [initTok, initTok]

fin2Of : Nat -> Fin 2
fin2Of n = if mod n 2 == 0 then FZ else FS FZ

mpscDriver : MpscMutant -> SimDriver 5 MpscState MpscMove Bool
mpscDriver mut = MkSimDriver initMpscState stepFn commuteFn
  where
    stepFn : Fin 5 -> MpscMove -> MpscState -> (MpscState, Bool)
    stepFn _ (MReserve tid) st =
      if st.cancelled || st.shuttingDown || minus st.tailIdx st.headIdx >= 2
        then ({ prodPhase := setAt tid PRejected st.prodPhase } st, False)
        else
          let slot = fin2Of st.tailIdx
          in ({ tailIdx := S st.tailIdx
              , cells := setAt slot (CReserved tid) st.cells
              , prodPhase := setAt tid (PReserved slot) st.prodPhase
              } st, True)

    stepFn _ (MPublish tid) st =
      case index tid st.prodPhase of
        PReserved slot =>
          -- Producer already reserved slot before cancel/shutdown: publishes token
          -- and zeroes `*msg` at the sender (ownership transfers to inbox).
          let cells1 = setAt slot (CPublished tid) st.cells
              toks1  = updateAt tid (\t => { senderZeroed := True } t) st.tokens
              ph1    = setAt tid PAccepted st.prodPhase
          in ({ cells := cells1, tokens := toks1, prodPhase := ph1 } st, True)
        PRejected =>
          -- Rejected send leaves `*msg` untouched (`senderZeroed` stays False).
          (st, False)
        _ => (st, False)

    stepFn _ (MFinishSender tid) st =
      case index tid st.prodPhase of
        PRejected =>
          let toks1 = updateAt tid (\t => { destroyRej $= S } t) st.tokens
          in ({ tokens := toks1, prodPhase := setAt tid PDone st.prodPhase } st, True)
        PAccepted =>
          case mut of
            MpscMutantSenderDoubleDrop =>
              let toks1 = updateAt tid (\t => { destroyRej $= S } t) st.tokens
              in ({ tokens := toks1, prodPhase := setAt tid PDone st.prodPhase } st, True)
            _ =>
              ({ prodPhase := setAt tid PDone st.prodPhase } st, True)
        _ => (st, False)

    stepFn _ MConsumeTry st =
      let slot = fin2Of st.headIdx
      in case index slot st.cells of
           CPublished tid =>
             let cells1 = setAt slot CEmpty st.cells
                 toks1  = updateAt tid (\t => { destroyRecv $= S } t) st.tokens
             in ({ headIdx := S st.headIdx, cells := cells1, tokens := toks1 } st, True)
           _ => (st, False)

    stepFn _ MConsumeWait st =
      if st.cancelled || st.shuttingDown
        then (st, False)
        else
          let slot = fin2Of st.headIdx
          in case index slot st.cells of
               CPublished tid =>
                 let cells1 = setAt slot CEmpty st.cells
                     toks1  = updateAt tid (\t => { destroyRecv $= S } t) st.tokens
                 in ({ headIdx := S st.headIdx, cells := cells1, tokens := toks1 } st, True)
               _ => (st, False)

    stepFn _ MCancel st = ({ cancelled := True } st, True)
    stepFn _ MResetCancel st = ({ cancelled := False } st, True)

    stepFn _ MShutdownDrain st =
      let st0 = { shuttingDown := True } st
      in case mut of
           MpscMutantSkipShutdownDrain => (st0, True)
           _ => (drainLoop 2 st0, True)
      where
        drainLoop : Nat -> MpscState -> MpscState
        drainLoop Z s = s
        drainLoop (S k) s =
          let slot = fin2Of s.headIdx
          in case index slot s.cells of
               CPublished tid =>
                 let cells1 = setAt slot CEmpty s.cells
                     toks1  = updateAt tid (\t => { destroyShut $= S } t) s.tokens
                 in drainLoop k ({ headIdx := S s.headIdx, cells := cells1, tokens := toks1 } s)
               _ => s

    -- Only completely disjoint finishes commute safely; be conservative so
    -- sleep sets never prune any cancel/reserve/publish/consume race!
    commuteFn : MpscMove -> MpscMove -> Bool
    commuteFn (MFinishSender a) (MFinishSender b) = a /= b
    commuteFn _ _ = False

-- Wait: S4 (ShutdownDrain) must run after producers & consumer exit dispatch!
-- In `InterleaveSpec`, `after` takes a single `Maybe (Fin n)`. To allow S0..S3 to
-- interleave completely freely and have S4 drain after all workers finish, we
-- check the conservation law directly at end-of-dispatch (plus run shutdown drain
-- inside the judge or as an explicit final phase), AND we also test a 4-session
-- race where S4 DOES race without waiting (Model 2 below)!

mpscSpec : InterleaveSpec 5 MpscMove
mpscSpec = MkInterleaveSpec
  [ MkSessionSpec "P0"   (MReserve FZ ::: [MPublish FZ, MFinishSender FZ]) Nothing
  , MkSessionSpec "P1"   (MReserve (FS FZ) ::: [MPublish (FS FZ), MFinishSender (FS FZ)]) Nothing
  , MkSessionSpec "Cons" (MConsumeWait ::: [MConsumeTry]) Nothing
  , MkSessionSpec "Ctrl" (MCancel ::: [MResetCancel]) Nothing
  , MkSessionSpec "Shut" (MShutdownDrain ::: []) Nothing
  ]
  []

-- Note: in `mpscSpec`, S4 (Shut) is NOT gated by `after`, so it CAN race right
-- between `MReserve` and `MPublish`! Let's separate:
-- (A) `mpscWorkerScopedSpec`: 4 sessions (P0, P1, Cons, Ctrl) where shutdown
--     runs AFTER all workers finish `dispatch` (matching `Shard.cc` worker lifecycle).
-- (B) `mpscExternalRaceSpec`: 3 sessions where external producers race against
--     `Shutdown` directly (Model 2 below).

mpscWorkerDriver : MpscMutant -> SimDriver 4 MpscState MpscMove Bool
mpscWorkerDriver mut =
  let d5 = mpscDriver mut
  in MkSimDriver d5.initial (\s, m, st => d5.step (weaken s) m st) d5.commute

mpscWorkerSpec : InterleaveSpec 4 MpscMove
mpscWorkerSpec = MkInterleaveSpec
  [ MkSessionSpec "P0"   (MReserve FZ ::: [MPublish FZ, MFinishSender FZ]) Nothing
  , MkSessionSpec "P1"   (MReserve (FS FZ) ::: [MPublish (FS FZ), MFinishSender (FS FZ)]) Nothing
  , MkSessionSpec "Cons" (MConsumeWait ::: [MConsumeTry]) Nothing
  , MkSessionSpec "Ctrl" (MCancel ::: [MResetCancel]) Nothing
  ]
  []

applyPostDispatchShutdown : MpscMutant -> MpscState -> MpscState
applyPostDispatchShutdown mut st =
  fst ((mpscDriver mut).step (FS (FS (FS (FS FZ)))) MShutdownDrain st)

judgeMpscWorker : MpscMutant -> Interleaving 4 MpscMove Bool MpscState -> Either String ()
judgeMpscWorker mut run =
  let final = applyPostDispatchShutdown mut run.finalState
      t0 = index FZ final.tokens
      t1 = index (FS FZ) final.tokens
      sumRecv = t0.destroyRecv + t1.destroyRecv
      sumRej  = t0.destroyRej + t1.destroyRej
      sumShut = t0.destroyShut + t1.destroyShut
  in if sumRecv + sumRej + sumShut /= 2
       then Left ("conservation violated: recv=" ++ show sumRecv
                  ++ " rej=" ++ show sumRej ++ " shut=" ++ show sumShut)
     else if totalDestroyed t0 /= 1 || totalDestroyed t1 /= 1
       then Left ("per-token destroy != 1: t0=" ++ show (totalDestroyed t0)
                  ++ " t1=" ++ show (totalDestroyed t1))
     else if (t0.destroyRej > 0 && t0.senderZeroed) || (t1.destroyRej > 0 && t1.senderZeroed)
       then Left "rejected send mutated/zeroed sender message"
     else if (t0.destroyRej == 0 && not t0.senderZeroed) || (t1.destroyRej == 0 && not t1.senderZeroed)
       then Left "accepted send failed to zero sender message"
     else if final.headIdx /= final.tailIdx && mut == MpscHealthy
       then Left ("ring not completely drained: head=" ++ show final.headIdx
                  ++ " tail=" ++ show final.tailIdx)
     else Right ()

------------------------------------------------------------------------------
-- 2. External Producer Reserve-to-Publish vs Shutdown Race Model
--    Proves:
--    (a) Naive shutdown without `ActiveSenderGuard`: LEAKS both reserved slot
--        AND any published slot behind it (because `tryPop` stops at unpublished slot!).
--    (b) With `ActiveSenderGuard` (when sender entered before unmap): 0 leaks.
--    (c) Single-phase `shutdown` unmap vs external sender entry: UAF window!
------------------------------------------------------------------------------

data ExtRaceMode
  = ExtNoGuard           -- naive drain without ActiveSenderGuard
  | ExtGuardPreEntered   -- ActiveSenderGuard, producer entered before shutdown can unmap
  | ExtGuardFreeEntry    -- ActiveSenderGuard, external thread enters after checking stop flag

data ExtMove
  = ECheckStopEnter (Fin 2) -- external producer checks stop==false and enters try_send (guard++)
  | EReserve (Fin 2)        -- checks shutting_down, reserves slot via tail CAS
  | EPublishLeave (Fin 2)   -- publishes cell.seq, zeroes msg, leaves guard (guard--)
  | EShutPublishAndWait     -- shutdown sets shutting_down=true, spins until active_senders==0
  | EShutDrainAndUnmap      -- shutdown drains inboxes via tryPop, then munmaps `rt`

record ExtState where
  constructor MkExtState
  cells        : Vect 2 CellState
  headIdx      : Nat
  tailIdx      : Nat
  activeSenders : Nat
  shuttingDown : Bool
  unmapped     : Bool
  inGuard      : Vect 2 Bool
  prodPhase    : Vect 2 ProdPhase
  tokens       : Vect 2 TokenTrack
  uafDetected  : Bool

initExtState : ExtRaceMode -> ExtState
initExtState ExtGuardPreEntered = MkExtState
  [CEmpty, CEmpty] 0 0 2 False False [True, True] [PInit, PInit] [initTok, initTok] False
initExtState _ = MkExtState
  [CEmpty, CEmpty] 0 0 0 False False [False, False] [PInit, PInit] [initTok, initTok] False

extDriver : ExtRaceMode -> SimDriver 3 ExtState ExtMove Bool
extDriver mode = MkSimDriver (initExtState mode) stepFn (\_, _ => False)
  where
    drainAll : Nat -> ExtState -> ExtState
    drainAll Z s = s
    drainAll (S k) s =
      let slot = fin2Of s.headIdx
      in case index slot s.cells of
           CPublished tid =>
             let cells1 = setAt slot CEmpty s.cells
                 toks1  = updateAt tid (\t => { destroyShut $= S } t) s.tokens
             in drainAll k ({ headIdx := S s.headIdx, cells := cells1, tokens := toks1 } s)
           _ => s

    stepFn : Fin 3 -> ExtMove -> ExtState -> (ExtState, Bool)
    stepFn _ (ECheckStopEnter tid) st =
      case mode of
        ExtGuardPreEntered => (st, True) -- already inside ActiveSenderGuard
        ExtNoGuard         => (st, True) -- no guard
        ExtGuardFreeEntry  =>
          if st.unmapped
            then ({ uafDetected := True } st, False)
            else ({ activeSenders := S st.activeSenders
                  , inGuard := setAt tid True st.inGuard
                  } st, True)

    stepFn _ (EReserve tid) st =
      if st.unmapped
        then ({ uafDetected := True } st, False)
        else if st.shuttingDown || minus st.tailIdx st.headIdx >= 2
          then ({ prodPhase := setAt tid PRejected st.prodPhase } st, False)
          else
            let slot = fin2Of st.tailIdx
            in ({ tailIdx := S st.tailIdx
                , cells := setAt slot (CReserved tid) st.cells
                , prodPhase := setAt tid (PReserved slot) st.prodPhase
                } st, True)

    stepFn _ (EPublishLeave tid) st =
      let leaveGuard : ExtState -> ExtState
          leaveGuard s =
            if index tid s.inGuard
              then { activeSenders := minus s.activeSenders 1
                   , inGuard := setAt tid False s.inGuard
                   } s
              else s
      in if st.unmapped
           then ({ uafDetected := True } st, False)
           else case index tid st.prodPhase of
                  PReserved slot =>
                    let cells1 = setAt slot (CPublished tid) st.cells
                        toks1  = updateAt tid (\t => { senderZeroed := True } t) st.tokens
                        st1    = { cells := cells1, tokens := toks1, prodPhase := setAt tid PDone st.prodPhase } st
                    in (leaveGuard st1, True)
                  PRejected =>
                    let toks1 = updateAt tid (\t => { destroyRej $= S } t) st.tokens
                        st1   = { tokens := toks1, prodPhase := setAt tid PDone st.prodPhase } st
                    in (leaveGuard st1, True)
                  _ => (leaveGuard st, False)

    stepFn _ EShutPublishAndWait st =
      ({ shuttingDown := True } st, True)

    stepFn _ EShutDrainAndUnmap st =
      case mode of
        ExtNoGuard =>
          -- Naive shutdown drains immediately without waiting for activeSenders!
          let st1 = drainAll 2 st
          in ({ unmapped := True } st1, True)
        _ =>
          -- `Shard.cc:724`: spins until `active_senders == 0`, THEN drains & unmaps.
          -- If activeSenders > 0 right now, shutdown blocks (cannot advance drain yet);
          -- we represent blocked wait by leaving drain/unmap pending until activeSenders == 0.
          if st.activeSenders > 0
            then (st, False)
            else let st1 = drainAll 2 st
                 in ({ unmapped := True } st1, True)

extSpec : InterleaveSpec 3 ExtMove
extSpec = MkInterleaveSpec
  [ MkSessionSpec "ExtP0" (ECheckStopEnter FZ ::: [EReserve FZ, EPublishLeave FZ]) Nothing
  , MkSessionSpec "ExtP1" (ECheckStopEnter (FS FZ) ::: [EReserve (FS FZ), EPublishLeave (FS FZ)]) Nothing
  , MkSessionSpec "Shut"  (EShutPublishAndWait ::: [EShutDrainAndUnmap]) Nothing
  ]
  []

-- For `ExtGuardPreEntered`, shutdown can only complete drain once activeSenders == 0,
-- so if `EShutDrainAndUnmap` was scheduled while `activeSenders > 0` it yielded and
-- runs at the end when all pre-entered senders have left the guard.
finishPendingShutdown : ExtState -> ExtState
finishPendingShutdown st =
  if st.unmapped then st
  else fst ((extDriver ExtGuardPreEntered).step (FS (FS FZ)) EShutDrainAndUnmap st)

judgeExtRace : ExtRaceMode -> Interleaving 3 ExtMove Bool ExtState -> Either String ()
judgeExtRace mode run =
  let final = case mode of
        ExtGuardPreEntered => finishPendingShutdown run.finalState
        _                  => run.finalState
      t0 = index FZ final.tokens
      t1 = index (FS FZ) final.tokens
  in if final.uafDetected
       then Left "USE-AFTER-FREE: external producer accessed unmapped rt after shutdown"
     else if final.unmapped && (totalDestroyed t0 /= 1 || totalDestroyed t1 /= 1)
       then Left ("LEAK/DOUBLE-FREE after shutdown: t0=" ++ show (totalDestroyed t0)
                  ++ " t1=" ++ show (totalDestroyed t1))
     else Right ()

------------------------------------------------------------------------------
-- 3. REAL BUG #2: Contended External Inline Dispatch vs `shutdown` UAF
--    Matches `runtime/Shard/Shard.cc:440-450` and `699-747`!
------------------------------------------------------------------------------

data InlineMode = InlineCurrentBuggy | InlineFixedWithCounter

data InlineMove
  = IDispStart          -- Thread A: dispatch_active = true
  | IDispFinish         -- Thread A: dispatch_active = false, broadcast idle_cv
  | IShutWaitAndUnmap   -- Thread A: wait(!dispatch_active [& active_inline==0]), munmap(rt)
  | IExtCheckBusy       -- Thread B: lock mu, see dispatch_active==true, unlock mu
  | IExtUseRt           -- Thread B: runContendedExternalInline -> scratch_alloc/is_cancelled(rt)

record InlineState where
  constructor MkInlineState
  dispatchActive : Bool
  activeInline   : Nat
  shuttingDown   : Bool
  unmapped       : Bool
  extEntered     : Bool
  uafDetected    : Bool

initInlineState : InlineState
initInlineState = MkInlineState False 0 False False False False

-- Model 3 isolates the legal-call UAF in `Shard.cc:440-450`:
-- `ExtB_Enter` (S1) legally calls `idris_rt_shard_dispatch(rt)` while `rt` is
-- alive (before `Shut` (S2) is invoked, enforced by `S2.after = Just S1`!).
-- Then `ExtB_Body` (S3, `after = Just S1`) runs the inline body concurrently
-- with `OwnerA` finishing dispatch and `Shut` calling `idris_rt_shard_shutdown`!
-- In current `Shard.cc:440-450`, `Shut` sees `dispatch_active == false` and
-- unmaps `rt` while `ExtB_Body` is STILL running -> UAF!
-- With an `active_inline` counter incremented under `rt->mu` before unlocking,
-- `Shut` waits for `active_inline == 0` -> ZERO UAF across EVERY interleaving!
inlineDriver : InlineMode -> SimDriver 4 InlineState InlineMove Bool
inlineDriver mode = MkSimDriver initInlineState stepFn (\_, _ => False)
  where
    stepFn : Fin 4 -> InlineMove -> InlineState -> (InlineState, Bool)
    stepFn _ IDispStart st = ({ dispatchActive := True } st, True)
    stepFn _ IDispFinish st = ({ dispatchActive := False } st, True)
    stepFn _ IShutWaitAndUnmap st =
      let canFinish = case mode of
            InlineCurrentBuggy     => not st.dispatchActive
            InlineFixedWithCounter => not st.dispatchActive && st.activeInline == 0
      in if canFinish
           then ({ shuttingDown := True, unmapped := True } st, True)
           else ({ shuttingDown := True } st, False)
    stepFn _ IExtCheckBusy st =
      if st.unmapped
        then ({ uafDetected := True } st, False)
        else if st.shuttingDown
          then (st, False)
          else if st.dispatchActive
            then case mode of
                   InlineCurrentBuggy =>
                     ({ extEntered := True } st, True) -- BUG: unlocks without tracking!
                   InlineFixedWithCounter =>
                     ({ extEntered := True, activeInline := S st.activeInline } st, True)
            else (st, True)
    stepFn _ IExtUseRt st =
      if not st.extEntered
        then (st, True)
        else if st.unmapped
          then ({ uafDetected := True } st, False)
          else ({ activeInline := minus st.activeInline 1, extEntered := False } st, True)

inlineSpec : InterleaveSpec 4 InlineMove
inlineSpec = MkInterleaveSpec
  [ MkSessionSpec "OwnerA"     (IDispStart ::: [IDispFinish]) Nothing
  , MkSessionSpec "ExtB_Enter" (IExtCheckBusy ::: []) Nothing
  , MkSessionSpec "Shut"       (IShutWaitAndUnmap ::: []) (Just (FS FZ))
  , MkSessionSpec "ExtB_Body"  (IExtUseRt ::: []) (Just (FS FZ))
  ]
  []

judgeInline : Interleaving 4 InlineMove Bool InlineState -> Either String ()
judgeInline run =
  if run.finalState.uafDetected
    then Left "USE-AFTER-FREE: contended external inline dispatch dereferenced unmapped rt"
    else Right ()

------------------------------------------------------------------------------
-- 4. REAL BUG #3: `shutdown` While Worker Waits in `recv_wait` Deadlock
--    Matches `runtime/Shard/Shard.cc:699-711` vs `169-194`!
------------------------------------------------------------------------------

data RecvShutMode = RecvShutCurrentBuggy | RecvShutFixedWakeFirst

data RecvShutMove
  = WEnterRecvWait    -- Worker 1 inside active dispatch enters recv_wait
  | SCallShutdown     -- External thread calls idris_rt_shard_shutdown

record RecvShutState where
  constructor MkRecvShutState
  dispatchActive : Bool
  workerWaiting  : Bool
  shuttingDown   : Bool
  inboxWoken     : Bool
  workerExited   : Bool
  shutdownDone   : Bool

initRecvShutState : RecvShutState
initRecvShutState = MkRecvShutState True False False False False False

recvShutDriver : RecvShutMode -> SimDriver 2 RecvShutState RecvShutMove Bool
recvShutDriver mode = MkSimDriver initRecvShutState stepFn (\_, _ => False)
  where
    stepFn : Fin 2 -> RecvShutMove -> RecvShutState -> (RecvShutState, Bool)
    stepFn _ WEnterRecvWait st =
      if st.shuttingDown
        then
          -- `popWait` sees `shutting_down == true` immediately, exits dispatch,
          -- and wakes any shutdown waiting on `idle_cv`.
          ({ workerExited := True, dispatchActive := False, shutdownDone := True } st, True)
        else ({ workerWaiting := True } st, True)
    stepFn _ SCallShutdown st =
      case mode of
        RecvShutCurrentBuggy =>
          -- `Shard.cc:701`: waits `while (dispatch_active)` BEFORE setting shutting_down & waking!
          if st.dispatchActive
            then (st, False) -- blocked on idle_cv forever if worker is waiting!
            else ({ shuttingDown := True, inboxWoken := True, shutdownDone := True } st, True)
        RecvShutFixedWakeFirst =>
          -- Fixed: publishes `shutting_down = true` & wakes inboxes BEFORE waiting on `idle_cv`!
          -- Any worker waiting in `recv_wait` wakes immediately, exits dispatch, and unblocks `idle_cv`.
          if st.workerWaiting
            then ({ shuttingDown := True, inboxWoken := True, workerWaiting := False,
                    workerExited := True, dispatchActive := False, shutdownDone := True } st, True)
            else ({ shuttingDown := True, inboxWoken := True } st, True)

recvShutSpec : InterleaveSpec 2 RecvShutMove
recvShutSpec = MkInterleaveSpec
  [ MkSessionSpec "Worker1" (WEnterRecvWait ::: []) Nothing
  , MkSessionSpec "Shut"    (SCallShutdown ::: []) Nothing
  ]
  []

judgeRecvShut : Interleaving 2 RecvShutMove Bool RecvShutState -> Either String ()
judgeRecvShut run =
  let s = run.finalState
  in if not s.workerExited || not s.shutdownDone
       then Left "DEADLOCK: shutdown blocked on idle_cv while worker blocked in recv_wait waiting for shutting_down+wake"
       else Right ()

------------------------------------------------------------------------------
-- 5. Partial Startup Failure (`Starting -> Aborting` Broadcast vs Signal Mutant)
------------------------------------------------------------------------------

data AbortMode = AbortHealthyBroadcast | AbortMutantSignalOnly

data AbortMove
  = WWaitStartGate (Fin 2)
  | MAbortSpawnFailed

record AbortState where
  constructor MkAbortState
  wWaiting  : Vect 2 Bool
  wExited   : Vect 2 Bool
  aborted   : Bool
  woken     : Nat

initAbortState : AbortState
initAbortState = MkAbortState [False, False] [False, False] False 0

abortDriver : AbortMode -> SimDriver 3 AbortState AbortMove Bool
abortDriver mode = MkSimDriver initAbortState stepFn (\_, _ => False)
  where
    stepFn : Fin 3 -> AbortMove -> AbortState -> (AbortState, Bool)
    stepFn _ (WWaitStartGate wid) st =
      if st.aborted
        then ({ wExited := setAt wid True st.wExited } st, True)
        else ({ wWaiting := setAt wid True st.wWaiting } st, True)
    stepFn _ MAbortSpawnFailed st =
      case mode of
        AbortHealthyBroadcast =>
          -- Broadcast wakes EVERY waiting worker cleanly.
          ({ aborted := True, wWaiting := [False, False], wExited := [True, True], woken := 2 } st, True)
        AbortMutantSignalOnly =>
          -- Mutant: `pthread_cond_signal` wakes at most ONE waiting worker -> join hangs!
          let w0 = index FZ st.wWaiting
              w1 = index (FS FZ) st.wWaiting
          in if w0 && w1
               then ({ aborted := True, wWaiting := [False, True], wExited := [True, False], woken := 1 } st, True)
               else ({ aborted := True, wWaiting := [False, False], wExited := [True, True], woken := 2 } st, True)

abortSpec : InterleaveSpec 3 AbortMove
abortSpec = MkInterleaveSpec
  [ MkSessionSpec "W1"   (WWaitStartGate FZ ::: []) Nothing
  , MkSessionSpec "W2"   (WWaitStartGate (FS FZ) ::: []) Nothing
  , MkSessionSpec "Open" (MAbortSpawnFailed ::: []) Nothing
  ]
  []

judgeAbort : Interleaving 3 AbortMove Bool AbortState -> Either String ()
judgeAbort run =
  let s = run.finalState
  in if allVec id s.wExited
       then Right ()
       else Left "DEADLOCK on partial startup abort: spawned worker stranded in start gate"

------------------------------------------------------------------------------
-- Runner
------------------------------------------------------------------------------

expectPass : {n : Nat} -> String -> Either (InterleaveError n) InterleaveReport -> IO Bool
expectPass label (Right rep) = do
  putStrLn ("PASS [" ++ label ++ "]: " ++ show rep)
  pure True
expectPass label (Left err) = do
  putStrLn ("FAIL [" ++ label ++ "]: unexpected failure: " ++ show err)
  pure False

expectCounterexample : {n : Nat} -> String -> Either (InterleaveError n) InterleaveReport -> IO Bool
expectCounterexample label (Left err) = do
  putStrLn ("FOUND-EXPECTED [" ++ label ++ "]: " ++ show err)
  pure True
expectCounterexample label (Right rep) = do
  putStrLn ("FAIL [" ++ label ++ "]: expected counterexample but passed (" ++ show rep ++ ")")
  pure False

covering
main : IO ()
main = do
  r1a <- expectPass "1a. MPSC worker-scoped linear ownership (SleepSets)" $
           runInterleave (mpscWorkerDriver MpscHealthy) mpscWorkerSpec (Every SleepSets) (judgeMpscWorker MpscHealthy)
  r1b <- expectPass "1b. MPSC worker-scoped linear ownership (Full)" $
           runInterleave (mpscWorkerDriver MpscHealthy) mpscWorkerSpec (Every Full) (judgeMpscWorker MpscHealthy)
  r1c <- expectCounterexample "1c. Mutant control: skip shutdown drain" $
           runInterleave (mpscWorkerDriver MpscMutantSkipShutdownDrain) mpscWorkerSpec (Every SleepSets) (judgeMpscWorker MpscMutantSkipShutdownDrain)
  r1d <- expectCounterexample "1d. Mutant control: sender double-drop after accept" $
           runInterleave (mpscWorkerDriver MpscMutantSenderDoubleDrop) mpscWorkerSpec (Every SleepSets) (judgeMpscWorker MpscMutantSenderDoubleDrop)

  r2a <- expectPass "2a. External reserve-to-publish with ActiveSenderGuard (pre-entered)" $
           runInterleave (extDriver ExtGuardPreEntered) extSpec (Every SleepSets) (judgeExtRace ExtGuardPreEntered)
  r2b <- expectCounterexample "2b. Mutant: naive shutdown drain without ActiveSenderGuard" $
           runInterleave (extDriver ExtNoGuard) extSpec (Every SleepSets) (judgeExtRace ExtNoGuard)
  r2c <- expectCounterexample "2c. Architectural finding: external entry vs single-phase munmap UAF" $
           runInterleave (extDriver ExtGuardFreeEntry) extSpec (Every SleepSets) (judgeExtRace ExtGuardFreeEntry)

  r3a <- expectCounterexample "3a. REAL BUG #2: Shard.cc:440-450 contended external inline vs shutdown UAF" $
           runInterleave (inlineDriver InlineCurrentBuggy) inlineSpec (Every SleepSets) judgeInline
  r3b <- expectPass "3b. Verified fix model: active_inline counter eliminates UAF" $
           runInterleave (inlineDriver InlineFixedWithCounter) inlineSpec (Every SleepSets) judgeInline

  r4a <- expectCounterexample "4a. REAL BUG #3: Shard.cc:699-711 shutdown vs recv_wait AB/BA deadlock" $
           runInterleave (recvShutDriver RecvShutCurrentBuggy) recvShutSpec (Every SleepSets) judgeRecvShut
  r4b <- expectPass "4b. Verified fix model: publish shutting_down + wake before idle_cv" $
           runInterleave (recvShutDriver RecvShutFixedWakeFirst) recvShutSpec (Every SleepSets) judgeRecvShut

  r5a <- expectPass "5a. Partial startup failure abort (broadcast)" $
           runInterleave (abortDriver AbortHealthyBroadcast) abortSpec (Every SleepSets) judgeAbort
  r5b <- expectCounterexample "5b. Mutant control: partial startup abort with cond_signal only" $
           runInterleave (abortDriver AbortMutantSignalOnly) abortSpec (Every SleepSets) judgeAbort

  if all id (the (List Bool) [r1a, r1b, r1c, r1d, r2a, r2b, r2c, r3a, r3b, r4a, r4b, r5a, r5b])
    then putStrLn "ALL INTERLEAVE AUDIT MODELS COMPLETE (13/13 VERIFIED)"
    else exitFailure
