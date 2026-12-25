-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The contract of `Idris.Resident`, on projects written to a work directory.
module Main

import Core.Binary
import Core.BuildKey
import Core.Context
import Core.Core
import Idris.Package.Types
import Core.Name.Namespace
import Core.Options
import Data.Buffer
import Data.List
import Data.SortedMap
import Data.SortedSet
import Data.String
import Idris.REPL.Opts
import Idris.Resident
import Idris.Snapshot
import Idris.Syntax
import Libraries.Data.NameMap as Names
import System
import System.Directory
import System.File
import System.File.Buffer

%default covering

require : Bool -> String -> IO ()
require True  _   = pure ()
require False msg = die ("FAIL(resident): " ++ msg)

writeStr : String -> String -> IO ()
writeStr p s = writeFile p s >>= either (\e => die (p ++ ": " ++ show e)) pure

copyFile : String -> String -> IO ()
copyFile src dst = do
  Right buf <- createBufferFromFile src | Left e => die ("read " ++ src ++ ": " ++ show e)
  n <- rawSize buf
  writeBufferToFile dst buf n >>= either (\(e, _) => die ("write " ++ dst ++ ": " ++ show e)) pure

mkDirs : List String -> String -> IO String
mkDirs [] cur = pure cur
mkDirs (p :: ps) cur = let nxt = cur ++ "/" ++ p in ignore (createDir nxt) *> mkDirs ps nxt

runCore : Core a -> IO a
runCore act = coreRun act (\e => die ("Core error at " ++ show (getErrorLoc e))) pure

ok : Show e => IO (Either e a) -> IO a
ok act = act >>= either (die . show) pure

expectErr : String -> (ResidentError -> Bool) -> IO (Either ResidentError a) -> IO ()
expectErr msg pred act = do
  Left e <- act | Right _ => die ("FAIL(resident): expected error (" ++ msg ++ ")")
  require (pred e) ("unexpected error (" ++ msg ++ "): " ++ show e)

modSrc : String -> String -> String -> String
modSrc m fn rhs = unlines ["module " ++ m, "import public Shared", "public export", fn ++ " : Nat", fn ++ " = " ++ rhs]

mainSrc : Nat -> String
mainSrc n = unlines ["module Main", "import ModA", "import ModB", "%unbound_implicits off",
                     "proofAB : valA + valB = " ++ show n, "proofAB = Refl", "main : IO ()", "main = putStrLn \"ok\""]

buildPkgTtc : String -> String -> IO String
buildPkgTtc bdir seqDecl = do
  ignore (createDir bdir)
  writeStr (bdir ++ "/Seq.idr") (unlines ["module Seq", "public export", seqDecl])
  writeStr (bdir ++ "/Obs.idr") (unlines ["module Obs", "import public Seq", "public export", "obsVal : V", "obsVal = A"])
  runCore $ do
    c <- newRef Ctxt !initDefs
    s <- newRef Syn initSyntax
    o <- newRef ROpts (Idris.REPL.Opts.defaultOpts NoneLvl)
    setWorkingDir bdir
    setBuildDir bdir
    updateSession ({ noprelude := True })
    mObs <- nsAsModuleIdent . nsOf . pure <$> intern "Obs"
    ignore (checkSnapshot (emptySnapshot Nothing) PublishDisk noExtraObservables noMemoryCache Nothing [(mObs, Just (bdir ++ "/Obs.idr"))])
  pure (bdir ++ "/ttc/" ++ show ttcVersion)

-- Three distinct generated names deliberately share a trie path. Restoring
-- a trial must forget its shadow and never give its positions again.
resolution : IO ()
resolution = runCore $ do
  c <- newRef Ctxt !initDefs
  stem <- intern "trial"
  let a = MN stem 7
      b = MN stem 4294967303
      d = MN stem 8589934599
  coreLift $ require (Names.hashName a == Names.hashName b && Names.hashName b == Names.hashName d)
    "collision control"
  i <- resolveName a
  saved <- branch
  j <- addName a
  ignore branch
  k <- resolveName b
  commit
  nested <- get Ctxt
  coreLift $ require (j /= i && k /= j && getNameID a nested.gamma == Just j &&
    getNameID b nested.gamma == Just k && getNameID a saved.gamma == Just i)
    "nested shadow"
  put Ctxt saved
  ignore branch
  u <- resolveName d
  commit
  restored <- get Ctxt
  coreLift $ require (not (elem u [i, j, k]) && getNameID a restored.gamma == Just i &&
    getNameID b restored.gamma == Nothing && getNameID d restored.gamma == Just u)
    "name leaked across rollback"
  v <- resolveName b
  allNames <- get Ctxt
  coreLift $ require (map (\n => getNameID n allNames.gamma) [a,b,d] == map Just [i,v,u])
    "collision bucket lost a name"

-- With every credit taken by joined requests, a check returns its own and no other.
credits : ResidentService -> Bits64 -> CacheKey -> IO ()
credits svc view key = do
  let full : IO ()
      full = expectErr "maxQueueDepth exhaustion" (\e => case e of { ErrCapacityExceeded _ => True; _ => False }) (registerWaiter svc view key)
  ids <- traverse (\_ => fst <$> ok (registerWaiter svc view key)) (the (List Nat) [1..4])
  full
  for_ (take 2 ids) $ \w => do
    done <- ok (runCore (snapshotCheck svc view (Just w)))
    require (done.coverage == CovComplete) "a joined request was not answered"
  (live, _, _) <- waiterCounts svc
  require (live == 2) "one check must return one of the joined credits"
  for_ (the (List Nat) [1..2]) $ \_ => ok (registerWaiter svc view key)
  full

-- The second of two failures has its own message, and clears the first one's.
ownMessage : DiagnosticDelta -> DiagnosticDelta -> IO ()
ownMessage first second =
  require (second.cleared == first.active && second.added == second.active && length second.active == 1
           && not (any (\d => elem d.message (map (.message) first.active)) second.active))
          "a second failure answered with the first one's message"

-- A module's warning reads the same alone and under a later module that has names of its own,
-- in a project named by a relative path.
ownWarning : String -> IO ()
ownWarning workDir = do
  let dir = workDir ++ "/warn"
  ignore (createDir dir)
  True <- changeDir workDir | False => die "FAIL(resident): cannot enter the work directory"
  writeStr (dir ++ "/Early.idr") (unlines ["module Early", "public export", "data N = O | K N", "export", "f : N -> N", "f O = O", "f (K k) = k", "f n = n"])
  writeStr (dir ++ "/Late.idr") (unlines (["module Late", "import Early"] ++
    concatMap (\i => ["late" ++ show i ++ " : N", "late" ++ show i ++ " = f O"]) (the (List Nat) [1..12])))
  let told : String -> IO (List String)
      told root = do
        svc <- newResidentService defaultResidentLimits
        p <- ok (projectOpen svc "warn" Nothing Nothing [] (MkTrustScope ttcVersion Total True False True Nothing) [(root, Just (root ++ ".idr"))])
        v <- ok (viewOpen svc p.payload 1)
        r <- ok (runCore (snapshotCheck svc v.payload Nothing))
        pure (map (.message) (fst r.payload).active)
  alone <- told "Early"
  under <- told "Late"
  require (length alone == 1 && alone == under) ("one warning told two ways: " ++ show alone ++ show under)

main : IO ()
main = do
  resolution
  args <- getArgs
  let (workDir, pkgRoot) =
        case args of
          (_ :: wd :: pr :: _) => (wd, pr)
          _                    => (".", "")
      srcPath = \m => workDir ++ "/" ++ m ++ ".idr"

  -- Write base project on disk: Shared, ModA (imports Shared), ModB (imports Shared), Main (imports ModA, ModB)
  writeStr (srcPath "Shared") (unlines ["module Shared", "public export", "base : Nat", "base = 10"])
  writeStr (srcPath "ModA") (modSrc "ModA" "valA" "base + 1")
  writeStr (srcPath "ModB") (modSrc "ModB" "valB" "base + 2")
  writeStr (srcPath "Main") (mainSrc 23)

  let mPrefix : Maybe String = if null pkgRoot then Nothing else Just pkgRoot
      scopeTotal = MkTrustScope ttcVersion Total False False True Nothing
      scopeCov   = MkTrustScope ttcVersion CoveringOnly False False True Nothing
      openProj = \s, sc => ok (projectOpen s workDir Nothing mPrefix [] sc [("Main", Just (srcPath "Main"))])
      chk = \s, v, mw => ok (runCore (snapshotCheck s v mw))
      await = \s, v, r => ok (runCore (awaitRevision s v r))
      deliv = \s, v, ep, r, sn => deliverCheckedDiagnostics {io = IO} s v ep r sn CovComplete SortedMap.empty SortedSet.empty
      isNotOwner, isUnknownView, isInvalidWaiter : ResidentError -> Bool
      isNotOwner (ErrNotViewOwner _ _) = True
      isNotOwner _                     = False
      isUnknownView (ErrUnknownView _) = True
      isUnknownView _                  = False
      isInvalidWaiter (ErrInvalidWaiter _ _) = True
      isInvalidWaiter _                      = False

  ownWarning workDir
  svc <- newResidentService (MkResidentLimits 4 8 64 16777216 32 16 65536)

  -- 1. project-open & view-open (A, B, and A+B)
  pEnv <- openProj svc scopeTotal
  require (pEnv.project == pEnv.payload && pEnv.action == ActProjectOpen && pEnv.coverage == CovComplete) "projectOpen envelope"
  let pid = pEnv.payload
  vAEnv <- ok (viewOpen svc pid 1001)
  vidB <- (.payload) <$> ok (viewOpen svc pid 1002)
  vidAB <- (.payload) <$> ok (viewOpen svc pid 1003)
  let vidA = vAEnv.payload
      editA = \es => ok (applyBatch svc vidA 1001 es)
      editB = \es => ok (applyBatch svc vidB 1002 es)
      canc  = \v, w => (.payload) <$> ok (cancel svc v w)

  -- 2. Exclusive mutable owner enforcement & bounded wire frame guard
  expectErr "non-owner applyBatch" isNotOwner (applyBatch svc vidA 9999 [EditPut "ModA" (srcPath "ModA") "module ModA\n"])
  expectErr "non-owner release" isNotOwner (release svc vidA 9999)
  Left (ErrWireFrameTooLarge _ _) <- pure (admitWireFrame (MkResidentLimits 1 1 1 1 1 1 8) "0123456789")
    | _ => die "FAIL: expected ErrWireFrameTooLarge"

  -- 3. Subscribe to view A, check clean base snapshot, then introduce & clear an error
  subA <- (.payload) <$> ok (subscribe svc vidA)
  require (isNil !(pollSubscription svc vidA 999999)) "unknown subscriber poll should return empty list"
  chkA0 <- await svc vidA 0
  let (delta0, stats0) = chkA0.payload
  require (chkA0.action == ActAwaitRevision && chkA0.coverage == CovComplete && chkA0.revision == 0
           && chkA0.snapshot == vAEnv.snapshot && null delta0.added && null delta0.active && stats0.modulesElaborated == 4)
          ("initial view A awaitRevision 0: elab=" ++ show stats0.modulesElaborated)
  hitA0 <- await svc vidA 0
  require (hitA0.revision == 0 && hitA0.snapshot == vAEnv.snapshot && (snd hitA0.payload).modulesElaborated == 0) "awaitRevision 0 cache hit"

  -- View B with NO edits reuses all 4 immutable modules from TrustScope memory cache
  chkB0 <- chk svc vidB Nothing
  require ((snd chkB0.payload).modulesReusedMem == 4 && (snd chkB0.payload).modulesElaborated == 0) "view B mem reuse"

  -- EditDelete tombstone on view B must fail checking, and EditPut restores clean check
  _ <- editB [EditDelete "ModA"]
  chkBDel <- chk svc vidB Nothing
  require (chkBDel.coverage == CovExpandedIncompleteGraph && not (isNil (fst chkBDel.payload).added)) "EditDelete tombstone should fail check"
  _ <- editB [EditPut "ModA" (srcPath "ModA") (modSrc "ModA" "valA" "base + 1")]
  chkBRest <- chk svc vidB Nothing
  require (chkBRest.coverage == CovComplete && not (isNil (fst chkBRest.payload).cleared) && isNil (fst chkBRest.payload).active) "EditPut restore"

  -- Edit view A: break proofAB -> before checking rev 1, awaitRevision 0 MUST still pair rev 0 with snap 0!
  rA1 <- editA [EditPut "ModA" (srcPath "ModA") (modSrc "ModA" "valA" "base + 10")]
  pairA0 <- await svc vidA 0
  require (pairA0.revision == 0 && pairA0.snapshot == vAEnv.snapshot && pairA0.snapshot /= rA1.snapshot) "awaitRevision 0 leaked rev 1 snap"
  chkA1 <- chk svc vidA Nothing
  let (delta1, _) = chkA1.payload
  require (not (null delta1.added) && all (\d => d.range.convention == coordConventionV1) delta1.added) "added diag coordConventionV1"
  covA1 <- await svc vidA 1
  require (covA1.coverage == CovExpandedIncompleteGraph && covA1.snapshot == rA1.snapshot) "awaitRevision 1 incomplete-graph coverage"
  affInc <- ok (affectedModules svc vidA ["Shared"])
  require (affInc.coverage == CovExpandedIncompleteGraph) "incomplete graph must report CovExpandedIncompleteGraph"

  -- Fix view A: update Main proofAB to 32 -> previous error MUST appear in `cleared`!
  rA2 <- editA [EditPut "Main" (srcPath "Main") (mainSrc 32)]
  chkA2 <- await svc vidA rA2.revision
  let (delta2, statsA2) = chkA2.payload
  require (null delta2.added && not (null delta2.cleared) && null delta2.active && statsA2.modulesReusedMem >= 2) "cleared diag + mem reuse"
  subEvs <- pollSubscription svc vidA subA
  midRet <- retainedStats svc
  require (length subEvs == 3 && midRet.subscriberEvents == 0) ("subscriber events=" ++ show (length subEvs))
  affComp <- ok (affectedModules svc vidA ["ModB"])
  require (affComp.coverage == CovPartialAffected && elem "ModB" affComp.payload && elem "Main" affComp.payload && not (elem "Shared" affComp.payload))
          "complete graph affected-modules mismatch"

  -- 4. Reverse completion order, stale apply r2 before r1, wrong-snapshot & stale epoch fencing
  logEntries <- exportReplayLog svc
  rA3 <- editA [EditPut "ModB" (srcPath "ModB") (modSrc "ModB" "valB" "base + 3")]
  Left (ErrStaleEpoch _ _) <- deliv svc vidA (vAEnv.epoch + 999) rA2.revision "bad-ep"
    | _ => die "FAIL: expected ErrStaleEpoch"
  fenced <- ok (deliv svc vidA vAEnv.epoch 1 "stale-snap")
  fBadSnap <- ok (deliv svc vidA vAEnv.epoch rA3.revision "wrong-snap")
  require (fenced.coverage == CovStaleFenced && fenced.revision == rA2.revision && fenced.snapshot == rA2.snapshot
           && fenced.snapshot /= rA3.snapshot && fBadSnap.coverage == CovStaleFenced && isNil !(pollSubscription svc vidA subA))
          "reverse completion order or wrong snapshot was not fenced!"
  vUnch <- ok (viewOpen svc pid 1004)
  subU <- (.payload) <$> ok (subscribe svc vUnch.payload)
  rU1 <- ok (applyBatch svc vUnch.payload 1004 [EditPut "ModB" (srcPath "ModB") (modSrc "ModB" "valB" "base + 3")])
  rU2 <- ok (applyBatch svc vUnch.payload 1004 [EditPut "ModB" (srcPath "ModB") (modSrc "ModB" "valB" "base + 2")])
  fR1 <- ok (deliv svc vUnch.payload vUnch.epoch rU1.revision rU1.snapshot)
  require (fR1.coverage == CovStaleFenced && fR1.revision == rU2.revision && isNil !(pollSubscription svc vUnch.payload subU)) "apply r2 before r1 fenced"
  chkU2 <- await svc vUnch.payload rU2.revision
  require (chkU2.coverage == CovComplete && chkU2.revision == rU2.revision && chkU2.snapshot == rU2.snapshot) "await r2 after fenced r1"
  _ <- ok (release svc vUnch.payload 1004)

  -- 5. Shared in-flight work, centralized waiter authorization, per-call reclamation, & bounded cancel history
  let same = [EditPut "ModA" (srcPath "ModA") (modSrc "ModA" "valA" "base + 1"),
              EditPut "ModB" (srcPath "ModB") (modSrc "ModB" "valB" "base + 2"), EditPut "Main" (srcPath "Main") (mainSrc 23)]
  oldKey <- ok (snapshotCacheKey svc vidA)
  traverse_ (\edit => edit same) [editA, editB]
  sharedKey <- ok (snapshotCacheKey svc vidB)
  expectErr "unknown view registerWaiter" isUnknownView (registerWaiter svc 999999 sharedKey)
  expectErr "wrong trustScope registerWaiter" isInvalidWaiter (registerWaiter svc vidA (MkCacheKey scopeCov "Main" (buildKeyFromWordsLE 2 3 4 5)))
  for_ [1..33] $ \_ => expectErr "obsolete key admitted" isInvalidWaiter (registerWaiter svc vidA oldKey)
  require (!(waiterCounts svc) == (0,0,0)) "refused requests consumed credits"
  (w1, j1) <- ok (registerWaiter svc vidA sharedKey)
  (w2, j2) <- ok (registerWaiter svc vidB sharedKey)
  require (not j1 && j2) "expected second waiter to join shared in-flight work"
  expectErr "foreign live waiter in snapshotCheck" isNotOwner (runCore (snapshotCheck svc vidA (Just w2)))
  expectErr "unknown future waiter in snapshotCheck" isInvalidWaiter (runCore (snapshotCheck svc vidA (Just 999999)))
  require (isNil !(pollSubscription svc vidA subA)) "invalid waiters must not emit subscriber events"
  expectErr "cross-view cancel" isNotOwner (cancel svc vidA w2)
  require (not !(canc vidA w1) && not !(canc vidA w1)) "cancelling A while B waits must NOT stop shared work"
  chkCanc <- chk svc vidA (Just w1)
  require (chkCanc.coverage == CovCancelled && (snd chkCanc.payload).modulesElaborated == 0 && (snd chkCanc.payload).modulesReusedMem == 0) "CovCancelled"
  expectErr "duplicate cancelled waiter after consumption" isInvalidWaiter (runCore (snapshotCheck svc vidA (Just w1)))
  require (!(canc vidB w2) && not !(canc vidB w2)) "cancelling last waiter must stop work once and return False on repeat"
  cFut <- canc vidB (w2 + 1)
  keyB <- ok (snapshotCacheKey svc vidB)
  (wNext, _) <- ok (registerWaiter svc vidB keyB)
  chkNext <- chk svc vidB (Just wNext)
  require (not cFut && wNext == w2 + 1 && chkNext.coverage == CovComplete) "next waiter ID non-poisoning"
  require ((!(retainedStats svc)).activeWaiters == 0) "per-call CovComplete must reclaim waiter immediately"
  expectErr "completed waiter rejected on delayed duplicate" isInvalidWaiter (runCore (snapshotCheck svc vidB (Just wNext)))
  -- Waiter surviving applyBatch edit is detached and rejected; CovExpandedIncompleteGraph also reclaims promptly
  (wSurv, _) <- ok (registerWaiter svc vidB keyB)
  _ <- editB [EditDelete "ModA"]
  require ((!(retainedStats svc)).activeWaiters == 0) "applyBatch must detach superseded waiters"
  expectErr "waiter surviving view edit" isInvalidWaiter (runCore (snapshotCheck svc vidB (Just wSurv)))
  keyBDel <- ok (snapshotCacheKey svc vidB)
  (wFail, _) <- ok (registerWaiter svc vidB keyBDel)
  chkBFail <- chk svc vidB (Just wFail)
  require (chkBFail.coverage == CovExpandedIncompleteGraph && (!(retainedStats svc)).activeWaiters == 0) "CovExpandedIncompleteGraph reclaims waiter"
  expectErr "failed-check waiter rejected on duplicate" isInvalidWaiter (runCore (snapshotCheck svc vidB (Just wFail)))
  _ <- editB [EditPut "ModA" (srcPath "ModA") (modSrc "ModA" "valA" "base + 1")]
  -- Repeated register+cancel > maxQueueDepth (10 > 4), counting live mappings + cancelled IDs, exhaustion & release/reopen
  svcQ <- newResidentService (MkResidentLimits 2 4 8 16777216 4 4 65536)
  pQ <- openProj svcQ scopeTotal
  vQ <- (.payload) <$> ok (viewOpen svcQ pQ.payload 4001)
  keyQ <- ok (snapshotCacheKey svcQ vQ)
  loopIds <- traverse (\_ => do
    (w, _) <- ok (registerWaiter svcQ vQ keyQ)
    _ <- ok (cancel svcQ vQ w)
    pure w) [1..10]
  (liveQ, inFlQ, cancQ) <- waiterCounts svcQ
  require (liveQ == 0 && inFlQ == 0 && cancQ == 4) ("bounded cancelled history=" ++ show cancQ)
  let firstQ = fromMaybe 0 (head' loopIds)
      lastQ  = fromMaybe 0 (last' loopIds)
  expectErr "evicted old cancelled ID" isInvalidWaiter (runCore (snapshotCheck svcQ vQ (Just firstQ)))
  chkLastQ <- chk svcQ vQ (Just lastQ)
  require (chkLastQ.coverage == CovCancelled) "live retained cancellation must not be forgotten"
  expectErr "consumed retained cancellation duplicate" isInvalidWaiter (runCore (snapshotCheck svcQ vQ (Just lastQ)))
  credits svcQ vQ keyQ
  _ <- ok (release svcQ vQ 4001)
  require (!(waiterCounts svcQ) == (0, 0, 0)) "release after exhaustion reclaims all waiters"
  vQ2 <- (.payload) <$> ok (viewOpen svcQ pQ.payload 4002)
  keyQ2 <- ok (snapshotCacheKey svcQ vQ2)
  (wReopen, _) <- ok (registerWaiter svcQ vQ2 keyQ2)
  chkReopen <- chk svcQ vQ2 (Just wReopen)
  require (chkReopen.coverage == CovComplete && !(waiterCounts svcQ) == (0, 0, 0)) "release/reopen waiter lifecycle"
  _ <- ok (release svcQ vQ2 4002)

  -- 6. Fair round-robin scheduling & explicit TrustScope isolation
  fvs <- traverse (\_ => nextFairView svc) [1..4]
  require (fvs == [Just vidA, Just vidB, Just vidAB, Just vidA]) "fair scheduling rotation failed"
  p2Env <- openProj svc scopeCov
  vCovEnv <- ok (viewOpen svc p2Env.payload 2001)
  chkCov <- chk svc vCovEnv.payload Nothing
  require ((snd chkCov.payload).modulesReusedMem == 0 && (snd chkCov.payload).modulesElaborated == 4) "TrustScope mismatch reused cache!"

  -- 7. Bounded LRU eviction (`maxCachedModules = 1`), crash+replay, & genuine-edit subscriber overflow
  svcTight <- newResidentService (MkResidentLimits 2 4 1 16777216 16 2 65536)
  ptEnv <- openProj svcTight scopeTotal
  vtEnv <- ok (viewOpen svcTight ptEnv.payload 3001)
  subT <- ok (subscribe svcTight vtEnv.payload)
  for_ (filter (\e => e.viewId == vidA) logEntries) $ \entry => ignore (ok (applyBatch svcTight vtEnv.payload 3001 entry.edits))
  chkReplay <- chk svcTight vtEnv.payload Nothing
  tightRet <- retainedStats svcTight
  require (chkReplay.snapshot == chkA2.snapshot && isNil (fst chkReplay.payload).active && tightRet.evictions >= 3 && not (tightRet.cachedModules >= 2)) "replay/evict"
  ack <- ok (deliv svcTight vtEnv.payload vtEnv.epoch 2 chkReplay.snapshot)
  require (ack.coverage == CovComplete && (!(retainedStats svcTight)).subscriberEvents == 1) "replay must only acknowledge"
  _ <- chk svcTight vtEnv.payload Nothing
  rT3 <- ok (applyBatch svcTight vtEnv.payload 3001 [EditPut "ModB" (srcPath "ModB") (modSrc "ModB" "valB" "base + 3")])
  _ <- chk svcTight vtEnv.payload Nothing
  rT4 <- ok (applyBatch svcTight vtEnv.payload 3001 [EditPut "ModB" (srcPath "ModB") (modSrc "ModB" "valB" "base + 2 + 0")])
  fT3 <- ok (deliv svcTight vtEnv.payload vtEnv.epoch rT3.revision rT3.snapshot)
  fT4Bad <- ok (deliv svcTight vtEnv.payload vtEnv.epoch rT4.revision "wrong-snap")
  require (fT3.coverage == CovStaleFenced && fT4Bad.coverage == CovStaleFenced) "stale or wrong-snap not fenced on tight view"
  _ <- chk svcTight vtEnv.payload Nothing
  [ovEv, nextEv] <- pollSubscription svcTight vtEnv.payload subT.payload | evs => die ("FAIL(resident): overflow len=" ++ show (length evs))
  require (ovEv.coverage == CovRefusedCapacity && ovEv.revision == 3 && ovEv.snapshot == rT3.snapshot
           && nextEv.coverage == CovComplete && nextEv.revision == 4 && nextEv.snapshot == rT4.snapshot) "subscriber overflow"

  -- 8. In-place installed-prefix changes at depth > 16: valid replaced transitive TTCs, same-process snapshot,
  --    stale transitive mismatch, stale delivery after registration, unreadable prefix fail-closed, & rollback
  let cDir = workDir ++ "/cproj"
      scopeNoPrel = MkTrustScope ttcVersion Total True False True Nothing
      installVer = \vDir, dst => copyFile (vDir ++ "/Seq.ttc") (dst ++ "/Seq.ttc") *> copyFile (vDir ++ "/Obs.ttc") (dst ++ "/Obs.ttc")
  ignore (createDir cDir)
  deepPkg <- mkDirs (replicate 18 "d" ++ ["pkg"]) workDir
  deepTtc <- mkDirs [show ttcVersion] deepPkg
  v1Ttc <- buildPkgTtc (workDir ++ "/b1") "data V = A"
  v2Ttc <- buildPkgTtc (workDir ++ "/b2") "data V = A | B"
  installVer v1Ttc deepTtc
  writeStr (cDir ++ "/Client.idr") (unlines ["module Client", "import Obs", "public export", "useObs : V", "useObs = obsVal"])
  svcP <- newResidentService (MkResidentLimits 2 4 8 16777216 8 8 65536)
  pP <- ok (projectOpen svcP cDir Nothing Nothing [MkPackageDir "dep" Nothing deepPkg] scopeNoPrel [("Client", Just (cDir ++ "/Client.idr"))])
  vPEnv <- ok (viewOpen svcP pP.payload 5001)
  let vP = vPEnv.payload
  Left (ErrFutureRevision 1 0) <- runCore (awaitRevision svcP vP 1) | _ => die "FAIL: answered a future revision"
  aw1 <- await svcP vP 0
  aw1Hit <- await svcP vP 0
  require (aw1.coverage == CovComplete && aw1Hit.snapshot == aw1.snapshot && (snd aw1Hit.payload).modulesElaborated == 0) "deep pkg await"
  subP <- (.payload) <$> ok (subscribe svcP vP)
  keyP <- ok (snapshotCacheKey svcP vP)
  (wPre, _) <- ok (registerWaiter svcP vP keyP)
  require ((!(retainedStats svcP)).activeWaiters == 1) "waiter registered before replacement"
  installVer v2Ttc deepTtc
  expectErr "unknown waiter" isInvalidWaiter (runCore (snapshotCheck svcP vP (Just 999999)))
  require ((!(retainedStats svcP)).activeWaiters == 1) "invalid caller detached the owner's waiter"
  fPreAwait <- ok (deliv svcP vP vPEnv.epoch 0 aw1.snapshot)
  require (fPreAwait.coverage == CovStaleFenced && isNil !(pollSubscription svcP vP subP) && (!(retainedStats svcP)).activeWaiters == 0) "pre-await stale fenced"
  expectErr "detached pre-await waiter rejected" isInvalidWaiter (runCore (snapshotCheck svcP vP (Just wPre)))
  _ <- ok (registerWaiter svcP vP keyP)
  aw2 <- await svcP vP 0
  fPostAwait <- ok (deliv svcP vP vPEnv.epoch 0 aw1.snapshot)
  require (aw2.coverage == CovComplete && aw2.snapshot /= aw1.snapshot && (snd aw2.payload).modulesElaborated >= 1
           && (snd aw2.payload).modulesReusedMem == 0 && (!(retainedStats svcP)).activeWaiters == 0 && fPostAwait.coverage == CovStaleFenced) "depth>16 replaced TTC"
  copyFile (v1Ttc ++ "/Obs.ttc") (deepTtc ++ "/Obs.ttc")
  awStale <- await svcP vP 0
  require (awStale.coverage == CovExpandedIncompleteGraph && awStale.snapshot /= aw1.snapshot && not (isNil (fst awStale.payload).added)) "stale transitive TTC"
  ignore (removeFile (deepTtc ++ "/Obs.ttc"))
  awMiss1 <- await svcP vP 0
  awMiss2 <- await svcP vP 0
  require (awMiss1.coverage == CovExpandedIncompleteGraph && awMiss2.coverage == CovExpandedIncompleteGraph
           && awStale.snapshot /= awMiss1.snapshot && awMiss1.snapshot == awMiss2.snapshot) "missing TTC or aliased failures"
  ownMessage (fst awStale.payload) (fst awMiss1.payload)
  installVer v1Ttc deepTtc
  awRoll <- await svcP vP 0
  require (awRoll.coverage == CovComplete && awRoll.snapshot == aw1.snapshot) "rollback after in-place prefix change"
  again <- ok (projectOpen svcP cDir Nothing Nothing [MkPackageDir "dep" Nothing deepPkg] scopeNoPrel [("Client", Just (cDir ++ "/Client.idr"))])
  require (again.payload == pP.payload) "one workspace opened again took another project's place"
  -- A source file on disk is an input too: an edit under the same revision is another snapshot
  let client = \rhs => writeStr (cDir ++ "/Client.idr") (unlines ["module Client", "import Obs", "public export", "useObs : V", "useObs = " ++ rhs])
  client "B"
  awDisk <- await svcP vP 0
  require (awDisk.coverage == CovExpandedIncompleteGraph && awDisk.snapshot /= aw1.snapshot) "source changed on disk was answered from before"
  client "A"
  awBack <- await svcP vP 0
  require (awBack.coverage == CovComplete && awBack.snapshot /= aw1.snapshot && awBack.snapshot /= awDisk.snapshot) "two sources on disk under one snapshot"
  _ <- ok (applyBatch svcP vP 5001 [EditPut "Client" (cDir ++ "/Client.idr")
             (unlines ["module Client", "import Obs", "useObs : V", "useObs = B"])])
  bad <- await svcP vP 1
  installVer v2Ttc deepTtc
  good <- await svcP vP 1
  _ <- pollSubscription svcP vP subP
  late <- ok (deliverCheckedDiagnostics svcP vP bad.epoch bad.revision bad.snapshot bad.coverage SortedMap.empty
                (SortedSet.fromList (fst bad.payload).active))
  require (bad.coverage == CovExpandedIncompleteGraph && good.coverage == CovComplete && bad.snapshot /= good.snapshot
           && not (isNil (fst good.payload).cleared) && late.coverage == CovStaleFenced
           && isNil !(pollSubscription svcP vP subP)) "old package error republished after coherent repair"
  _ <- ok (release svcP vP 5001)

  -- 9. Release views WITH live sole and shared in-flight waiters -> must reclaim waiters immediately!
  soleKey <- ok (snapshotCacheKey svc vidAB)
  relKey <- ok (snapshotCacheKey svc vidA)
  _ <- ok (registerWaiter svc vidAB soleKey)
  _ <- ok (registerWaiter svc vidA relKey)
  (wRelB, jRel) <- ok (registerWaiter svc vidB relKey)
  require jRel "expected shared waiter before release"
  relAB <- ok (release svc vidAB 1003)
  require (relAB.payload.activeWaiters == 2) ("release vidAB leaked sole waiter: " ++ show relAB.payload.activeWaiters)
  expectErr "released view registerWaiter" isUnknownView (registerWaiter svc vidAB soleKey)
  relA <- ok (release svc vidA 1001)
  require (relA.payload.activeWaiters == 1) ("release vidA leaked shared waiter: " ++ show relA.payload.activeWaiters)
  require !(canc vidB wRelB) "surviving waiter cancel must stop shared work after co-waiter view release"
  _ <- ok (registerWaiter svc vidB relKey)
  _ <- ok (release svc vidB 1002)
  relEnd <- ok (release svc vCovEnv.payload 2001)
  let ret = relEnd.payload
  require (ret.openViews == 0 && ret.activeWaiters == 0 && ret.subscriberEvents == 0 && ret.fencedStaleCount >= 3 && ret.sharedInFlightHit >= 2)
          ("retained stats invalid: views=" ++ show ret.openViews ++ " waiters=" ++ show ret.activeWaiters)
  require (null !(exportReplayLog svc)) "edits kept after their view was released"
  putStrLn ("PASS: resident_snapshot_all_9_ops_and_adversarial_search retainedCachedModules="
            ++ show ret.cachedModules ++ " retainedCacheBytes=" ++ show ret.cachedBytes ++ " evictionsTight=" ++ show tightRet.evictions)
