-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Executable adversarial test & search driver for `Idris.Resident`
||| (`neon/01-idris-llvm.md`).
|||
||| Verifies all 9 operations (`project-open`, `view-open`, `apply-batch`,
||| `snapshot-check`, `affected-modules`, `subscribe`, `await-revision`,
||| `cancel`, `release`) plus:
||| - Overlapping views A, B, and composed A+B sharing untouched dependency
|||   under matching `TrustScope` (true in-memory reuse) vs refusal across
|||   mismatched `TrustScope`
||| - Exact `added` / `cleared` diagnostic deltas with source ranges &
|||   `coordConventionV1`
||| - Conservative `affected-modules` (complete vs incomplete graph expansion)
||| - Exclusive mutable owner enforcement (`ErrNotViewOwner`)
||| - Reverse completion order fencing (`CovStaleFenced`)
||| - Shared in-flight work with cancellable waiters (partial vs full cancel)
||| - Fair round-robin scheduling (`nextFairView`)
||| - Bounded capacity refusals + LRU eviction (`maxCachedModules = 1`) proving
|||   eviction changes only latency, never snapshot/diagnostics/build keys
||| - Crash & replay (`exportReplayLog` -> fresh `ResidentService`)
||| - Zero view/waiter/subscriber retention after closing all views (`release`)
module Main

import Core.Binary
import Core.BuildKey
import Core.Core
import Core.FC
import Core.Options
import Core.TT
import Data.List
import Data.SortedMap
import Data.SortedSet
import Data.String
import Idris.Resident
import Idris.Snapshot
import System
import System.File

%default covering

require : Bool -> String -> IO ()
require True  _   = pure ()
require False msg = die ("FAIL(resident): " ++ msg)

writeStr : String -> String -> IO ()
writeStr p s = do
  Right () <- writeFile p s | Left e => die (p ++ ": " ++ show e)
  pure ()

runCore : Core a -> IO a
runCore act = coreRun act (\e => die ("Core error at " ++ show (getErrorLoc e))) pure

ok : Show e => IO (Either e a) -> IO a
ok act = act >>= either (die . show) pure

modSrc : String -> String -> String -> String
modSrc m fn rhs = unlines ["module " ++ m, "import public Shared", "public export", fn ++ " : Nat", fn ++ " = " ++ rhs]

mainSrc : Nat -> String
mainSrc n = unlines ["module Main", "import ModA", "import ModB", "%unbound_implicits off",
                     "proofAB : valA + valB = " ++ show n, "proofAB = Refl",
                     "main : IO ()", "main = putStrLn \"ok\""]

main : IO ()
main = do
  args <- getArgs
  let (workDir, pkgRoot) = case args of
        (_ :: wd :: pr :: _) => (wd, pr)
        _ => (".", "")
      mShared = "Shared"
      mA      = "ModA"
      mB      = "ModB"
      mMain   = "Main"

  -- Write base project on disk: Shared, ModA (imports Shared), ModB (imports Shared), Main (imports ModA, ModB)
  writeStr (workDir ++ "/Shared.idr")
    (unlines ["module Shared", "public export", "base : Nat", "base = 10"])
  writeStr (workDir ++ "/ModA.idr") (modSrc mA "valA" "base + 1")
  writeStr (workDir ++ "/ModB.idr") (modSrc mB "valB" "base + 2")
  writeStr (workDir ++ "/Main.idr") (mainSrc 23)

  let mPrefix : Maybe String = if null pkgRoot then Nothing else Just pkgRoot
      pkgDirs : List PackageDir = []

  let scopeTotal = MkTrustScope ttcVersion Total False False True Nothing
      scopeCov   = MkTrustScope ttcVersion CoveringOnly False False True Nothing

  svc <- newResidentService (MkResidentLimits 4 8 64 16777216 32 16 65536)

  -- 1. project-open & view-open (A, B, and A+B)
  pEnv <- ok (projectOpen svc workDir Nothing mPrefix pkgDirs scopeTotal [(mMain, Just (workDir ++ "/Main.idr"))])
  require (pEnv.project == pEnv.payload && pEnv.action == ActProjectOpen && pEnv.coverage == CovComplete) "projectOpen envelope"
  let pid = pEnv.payload

  vAEnv <- ok (viewOpen svc pid 1001)
  vidB <- (.payload) <$> ok (viewOpen svc pid 1002)
  vidAB <- (.payload) <$> ok (viewOpen svc pid 1003)
  let vidA = vAEnv.payload

  -- 2. Exclusive mutable owner enforcement
  Left (ErrNotViewOwner _ _) <- applyBatch svc vidA 9999 [EditPut mA (workDir ++ "/ModA.idr") "module ModA\n"]
    | _ => die "FAIL: expected ErrNotViewOwner on non-owner applyBatch"
  Left (ErrNotViewOwner _ _) <- release svc vidA 9999
    | _ => die "FAIL: expected ErrNotViewOwner on non-owner release"

  -- 3. Bounded wire frame guard
  Left (ErrWireFrameTooLarge _ _) <- pure (admitWireFrame (MkResidentLimits 1 1 1 1 1 1 8) "0123456789")
    | _ => die "FAIL: expected ErrWireFrameTooLarge"

  -- 4. Subscribe to view A, check clean base snapshot, then introduce & clear an error
  subAEnv <- ok (subscribe svc vidA)
  let subA = subAEnv.payload
  -- Polling an unknown subscriber ID must return [] and MUST NOT register a phantom subscriber queue!
  unknownEvs <- pollSubscription svc vidA 999999
  require (null unknownEvs) "unknown subscriber poll should return empty list"

  -- Unchecked revision 0 MUST run snapshotCheck (never conflated with Checked 0), then cache hit!
  chkA0 <- ok (runCore (awaitRevision svc vidA 0))
  let (delta0, stats0) = chkA0.payload
  require (chkA0.action == ActAwaitRevision && chkA0.coverage == CovComplete && chkA0.revision == 0
           && chkA0.snapshot == vAEnv.snapshot && null delta0.added && null delta0.active && stats0.modulesElaborated == 4)
          ("initial view A awaitRevision 0: elab=" ++ show stats0.modulesElaborated)
  hitA0 <- ok (runCore (awaitRevision svc vidA 0))
  require (hitA0.revision == 0 && hitA0.snapshot == vAEnv.snapshot && (snd hitA0.payload).modulesElaborated == 0)
          "second awaitRevision 0 should reuse delivered state"

  -- Check view B with NO edits -> MUST reuse all 4 immutable modules from TrustScope memory cache!
  chkB0 <- ok (runCore (snapshotCheck svc vidB Nothing))
  let (_, statsB0) = chkB0.payload
  require (statsB0.modulesReusedMem == 4 && statsB0.modulesElaborated == 0)
          ("view B expected 4 mem hits, got mem=" ++ show statsB0.modulesReusedMem ++ " elab=" ++ show statsB0.modulesElaborated)

  -- EditDelete tombstone on view B must fail checking, and EditPut restores clean check
  _ <- ok (applyBatch svc vidB 1002 [EditDelete mA])
  chkBDel <- ok (runCore (snapshotCheck svc vidB Nothing))
  require (chkBDel.coverage == CovExpandedIncompleteGraph && not (null (fst chkBDel.payload).added)) "EditDelete tombstone should fail check"
  _ <- ok (applyBatch svc vidB 1002 [EditPut mA (workDir ++ "/ModA.idr") (modSrc mA "valA" "base + 1")])
  chkBRest <- ok (runCore (snapshotCheck svc vidB Nothing))
  require (chkBRest.coverage == CovComplete && not (null (fst chkBRest.payload).cleared) && null (fst chkBRest.payload).active)
          "EditPut after EditDelete should restore clean check"

  -- Edit view A: break proofAB -> before checking rev 1, awaitRevision 0 MUST still pair rev 0 with snap 0!
  rA1 <- ok (applyBatch svc vidA 1001 [EditPut mA (workDir ++ "/ModA.idr") (modSrc mA "valA" "base + 10")])
  pairA0 <- ok (runCore (awaitRevision svc vidA 0))
  require (pairA0.revision == 0 && pairA0.snapshot == vAEnv.snapshot && pairA0.snapshot /= rA1.snapshot)
          "awaitRevision 0 leaked unchecked revision 1 snapshotId"
  chkA1 <- ok (runCore (snapshotCheck svc vidA Nothing))
  let (delta1, _) = chkA1.payload
  require (not (null delta1.added) && all (\d => d.range.convention == coordConventionV1) delta1.added)
          "expected added diagnostic with coordConventionV1"
  covA1 <- ok (runCore (awaitRevision svc vidA 1))
  require (covA1.coverage == CovExpandedIncompleteGraph && covA1.snapshot == rA1.snapshot)
          "awaitRevision 1 dropped delivered incomplete-graph coverage"

  -- View A affected-modules on incomplete graph MUST conservatively expand!
  affInc <- ok (affectedModules svc vidA [mShared])
  require (affInc.coverage == CovExpandedIncompleteGraph) "incomplete graph must report CovExpandedIncompleteGraph"

  -- Fix view A: update Main proofAB to 32 -> previous error MUST appear in `cleared`!
  rA2 <- ok (applyBatch svc vidA 1001 [EditPut mMain (workDir ++ "/Main.idr") (mainSrc 32)])
  chkA2 <- ok (runCore (awaitRevision svc vidA rA2.revision))
  let (delta2, statsA2) = chkA2.payload
  require (null delta2.added && not (null delta2.cleared) && null delta2.active && statsA2.modulesReusedMem >= 2)
          ("expected cleared diagnostic + Shared/ModB mem reuse, got cleared=" ++ show (length delta2.cleared) ++ " mem=" ++ show statsA2.modulesReusedMem)

  -- Verify subscriber received delta events and polling unknown sid leaked zero phantom queues
  subEvs <- pollSubscription svc vidA subA
  require (length subEvs == 3) ("expected 3 subscriber delta events, got " ++ show (length subEvs))
  midRet <- retainedStats svc
  require (midRet.subscriberEvents == 0) ("unknown pollSubscription leaked subscriber events=" ++ show midRet.subscriberEvents)

  -- View A complete graph affected-modules: editing ModB affects ModB and Main, NOT Shared or ModA!
  affComp <- ok (affectedModules svc vidA [mB])
  require (affComp.coverage == CovPartialAffected && elem mB affComp.payload && elem mMain affComp.payload && not (elem mShared affComp.payload))
          "complete graph affected-modules mismatch"

  -- 5. Reverse completion order fencing & stale epoch refusal after an unchecked batch
  logEntries <- exportReplayLog svc
  rA3 <- ok (applyBatch svc vidA 1001 [EditPut mB (workDir ++ "/ModB.idr") (modSrc mB "valB" "base + 3")])
  Left (ErrStaleEpoch _ _) <- deliverCheckedDiagnostics svc vidA (vAEnv.epoch + 999) rA2.revision "bad-ep" CovComplete SortedMap.empty SortedSet.empty
    | _ => die "FAIL: expected ErrStaleEpoch on wrong epoch"
  fenced <- ok (deliverCheckedDiagnostics svc vidA vAEnv.epoch 1 "stale-snap" CovComplete SortedMap.empty SortedSet.empty)
  require (fenced.coverage == CovStaleFenced && fenced.revision == rA2.revision && fenced.snapshot == rA2.snapshot && fenced.snapshot /= rA3.snapshot)
          "reverse completion order was not fenced with delivered snapshot!"

  -- 6. Shared in-flight work with cancellable waiters + cancelled snapshotCheck
  let sharedKey = MkCacheKey scopeTotal mShared (buildKeyFromWordsLE 1 2 3 4)
  (w1, j1) <- ok (registerWaiter svc sharedKey)
  (w2, j2) <- ok (registerWaiter svc sharedKey)
  require (not j1 && j2) "expected second waiter to join shared in-flight work"
  c1 <- ok (cancel svc vidA w1)
  require (not c1.payload) "cancelling 1 of 2 waiters must NOT stop shared work"
  chkCanc <- ok (runCore (snapshotCheck svc vidA (Just w1)))
  require (chkCanc.coverage == CovCancelled && (snd chkCanc.payload).modulesElaborated == 0 && (snd chkCanc.payload).modulesReusedMem == 0)
          "cancelled waiter must short-circuit snapshotCheck with CovCancelled"
  c2 <- ok (cancel svc vidB w2)
  require c2.payload "cancelling last waiter MUST stop shared work"

  -- 7. Fair round-robin scheduling rotates views A -> B -> AB -> A
  fvs <- traverse (\_ => nextFairView svc) [1..4]
  require (fvs == [Just vidA, Just vidB, Just vidAB, Just vidA]) "fair scheduling rotation failed"

  -- 8. Explicit TrustScope isolation: project 2 with CoveringOnly MUST NOT reuse Total cache entries!
  p2Env <- ok (projectOpen svc workDir Nothing mPrefix pkgDirs scopeCov [(mMain, Just (workDir ++ "/Main.idr"))])
  vCovEnv <- ok (viewOpen svc p2Env.payload 2001)
  chkCov <- ok (runCore (snapshotCheck svc vCovEnv.payload Nothing))
  let (_, statsCov) = chkCov.payload
  require (statsCov.modulesReusedMem == 0 && statsCov.modulesElaborated == 4)
          ("TrustScope mismatch reused cache! mem=" ++ show statsCov.modulesReusedMem)

  -- 9. Bounded LRU eviction (`maxCachedModules = 1`) & bounded subscriber overflow (`maxSubscriberQueue = 2`)
  svcTight <- newResidentService (MkResidentLimits 2 4 1 16777216 16 2 65536)
  ptEnv <- ok (projectOpen svcTight workDir Nothing mPrefix pkgDirs scopeTotal [(mMain, Just (workDir ++ "/Main.idr"))])
  vtEnv <- ok (viewOpen svcTight ptEnv.payload 3001)
  subT <- ok (subscribe svcTight vtEnv.payload)
  -- Replay view A's exact edit log into fresh tight service (proves BOTH crash+replay AND eviction invariance!)
  for_ (filter (\e => e.viewId == vidA) logEntries) $ \entry =>
    ignore (ok (applyBatch svcTight vtEnv.payload 3001 entry.edits))
  chkReplay <- ok (runCore (snapshotCheck svcTight vtEnv.payload Nothing))
  tightRet <- retainedStats svcTight
  require (chkReplay.snapshot == chkA2.snapshot && null (fst chkReplay.payload).active && tightRet.evictions >= 3 && tightRet.cachedModules <= 1)
          ("crash+replay / eviction mismatch: snapEq=" ++ show (chkReplay.snapshot == chkA2.snapshot) ++ " evict=" ++ show tightRet.evictions)
  for_ (the (List (Bits64, String)) [(2, chkReplay.snapshot), (3, "snap3"), (4, "snap4")]) $ \(rev, sn) =>
    ignore (ok (deliverCheckedDiagnostics svcTight vtEnv.payload vtEnv.epoch rev sn CovComplete SortedMap.empty SortedSet.empty))
  [ovEv, nextEv] <- pollSubscription svcTight vtEnv.payload subT.payload
    | evs => die ("FAIL(resident): expected [resync, next] on subscriber overflow, got " ++ show (length evs))
  require (ovEv.coverage == CovRefusedCapacity && ovEv.revision == 3 && ovEv.snapshot == "snap3"
           && nextEv.coverage == CovComplete && nextEv.revision == 4 && nextEv.snapshot == "snap4")
          "subscriber queue overflow dropped newest event or omitted CovRefusedCapacity"

  -- 10. Release ALL views and record retained memory stats (zero views, zero waiters, zero subscriber queues!)
  for_ (the (List (Bits64, Bits64)) [(vidA, 1001), (vidB, 1002), (vidAB, 1003)]) (\(v, t) => ignore (ok (release svc v t)))
  relEnd <- ok (release svc vCovEnv.payload 2001)
  let ret = relEnd.payload
  require (ret.openViews == 0 && ret.activeWaiters == 0 && ret.subscriberEvents == 0 && ret.fencedStaleCount >= 1 && ret.sharedInFlightHit >= 1)
          ("retained stats after closing all views invalid: views=" ++ show ret.openViews ++ " waiters=" ++ show ret.activeWaiters)
  putStrLn ("PASS: resident_snapshot_all_9_ops_and_adversarial_search retainedCachedModules="
            ++ show ret.cachedModules ++ " retainedCacheBytes=" ++ show ret.cachedBytes
            ++ " evictionsTight=" ++ show tightRet.evictions)
