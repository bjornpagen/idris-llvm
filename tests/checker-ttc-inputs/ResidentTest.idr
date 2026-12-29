-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The contract of `Idris.Resident`, on projects written to a work directory.
module Main

import Core.Binary
import Core.BuildKey
import Core.Context
import Core.Core
import Core.Env
import Core.Unify
import Core.UnifyState
import Idris.Package.Types
import Core.Name.Namespace
import Core.Options
import Data.Buffer
import Data.List
import Data.List1
import Data.SortedMap
import Data.SortedSet
import Data.String
import Idris.REPL.Opts
import Idris.Resident
import Idris.Snapshot
import Idris.Syntax
import Libraries.Data.NameMap as Names
import Libraries.Data.WithDefault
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

secondWorld : Int -> Int -> TargetWitness -> ReadCertificate -> ClosedTerm -> Core ReadCertificate
secondWorld ia ep twInt certInt tyStr = do
    initDefs2 <- initDefs
    coreLift $ runCore $ do
      c2 <- newRef Ctxt initDefs2
      u2 <- newRef UST initUState
      na2 <- intern "cycA"
      (ia2, _) <- newMeta EmptyFC top Env.empty (MN na2 0) tyStr (Hole 0 Inference) True
      nb2 <- intern "cycB"
      _ <- newMeta EmptyFC top Env.empty (MN nb2 0) tyStr (Hole 0 Inference) True
      ep2 <- currentEpoch
      unless (ia == ia2 && ep == ep2) $
        coreLift (die "FAIL(resident): expected matching numeric ID and epoch across fresh worlds")
      defs2 <- get Ctxt
      (Just _, cs) <- withReadCert (\d => lookupCtxtExact (Resolved ia2) d.gamma)
        | _ => coreLift (die "FAIL(resident): missing read for certStr")
      case certReads cs of
           [ReadDefHit _ Nothing Nothing _ rev] =>
             unless (rev == slotRevision ia2 defs2.gamma) $
               coreLift (die "FAIL(resident): certStr recorded wrong slot revision")
           qs => coreLift (die ("FAIL(resident): expected [ReadDefHit] for certStr, got " ++ show (length qs) ++ " reads"))
      Left _ <- verifyTarget twInt defs2.gamma
        | Right _ => coreLift (die "FAIL(resident): cross-world TargetWitness was admitted!")
      Left _ <- publishDeclGroup certInt []
        | Right () => coreLift (die "FAIL(resident): cross-world ReadCertificate was admitted!")
      pure cs

crossChecks : IO ()
crossChecks =
  runCore $ do
    c <- newRef Ctxt !initDefs
    u <- newRef UST initUState
    na <- intern "cycA"
    nb <- intern "cycB"
    let tyNat = PrimVal EmptyFC (PrT IntegerType)
    (ia, tmA) <- newMeta EmptyFC top Env.empty (MN na 0) tyNat (Hole 0 Inference) True
    (ib, tmB) <- newMeta EmptyFC top Env.empty (MN nb 0) tyNat (Hole 0 Inference) True
    ep <- currentEpoch
    let revA0 = slotRevision ia (gamma !(get Ctxt))
        revB0 = slotRevision ib (gamma !(get Ctxt))
    Admitted tA <- admitSolution Env.empty tmA tmB
      | Rejected msg => coreLift (die ("FAIL(resident): cycA := cycB should admit individually: " ++ msg))
    Admitted tB <- admitSolution Env.empty tmB tmA
      | Rejected msg => coreLift (die ("FAIL(resident): cycB := cycA should admit individually: " ++ msg))
    Left _ <- validateTicketGroup Nothing [tA, tB]
      | Right () => coreLift (die "FAIL(resident): two-worker union cycle passed validateTicketGroup!")
    Left _ <- commitTicketGroup Nothing [tA, tB]
      | Right () => coreLift (die "FAIL(resident): two-worker union cycle committed!")
    let gAfterCyc = gamma !(get Ctxt)
    epAfterCyc <- currentEpoch
    unless (epAfterCyc == ep
            && slotRevision ia gAfterCyc == revA0
            && slotRevision ib gAfterCyc == revB0) $
      coreLift (die "FAIL(resident): refused union cycle mutated epoch or slot revisions!")
    Just gdA <- lookupCtxtExactById ia gAfterCyc
      | Nothing => coreLift (die "FAIL(resident): cycA missing after refused union cycle!")
    Just gdB <- lookupCtxtExactById ib gAfterCyc
      | Nothing => coreLift (die "FAIL(resident): cycB missing after refused union cycle!")
    case (gdA.definition, gdB.definition) of
         (Hole 0 Inference, Hole 0 Inference) => pure ()
         _ => coreLift (die "FAIL(resident): refused union cycle altered hole definitions!")
    discardTicket tA
    discardTicket tB
    -- (viii) World-bound ReadCertificate, TargetWitness, and publishDeclGroup validation
    let modNS = nsOf [!(intern "ReadTest")]
        nmMiss = NS modNS (UN (Basic !(intern "ghost")))
        nmAmb  = UN (Basic !(intern "dupSym"))
        nmAmb1 = NS modNS nmAmb
        nmAmb2 = NS (nsOf [!(intern "OtherNS")]) nmAmb
        nmHintTgt = NS modNS (UN (Basic !(intern "HintTarget")))
        nmHintVal = NS modNS (UN (Basic !(intern "hintVal")))
        nmDep  = NS modNS (UN (Basic !(intern "depVal")))
        mkDummyDef : Name -> GlobalDef
        mkDummyDef n = newDef EmptyFC n top [] tyNat defaulted None
    (Nothing, certMiss) <- withReadCert (\d => lookupCtxtExact nmMiss d.gamma)
      | _ => coreLift (die "FAIL(resident): expected Nothing for ghost lookup")
    case certReads certMiss of
         [ReadDefMiss n] =>
           unless (n == nmMiss) $
             coreLift (die "FAIL(resident): ReadDefMiss recorded wrong name")
         qs => coreLift (die ("FAIL(resident): expected [ReadDefMiss], got " ++ show (length qs) ++ " reads"))
    ([], certAmb) <- withReadCert (\d => lookupCtxtName nmAmb d.gamma)
      | _ => coreLift (die "FAIL(resident): expected [] for unqualified dupSym lookup")
    case certReads certAmb of
         [ReadNameSet n []] =>
           unless (n == nmAmb) $
             coreLift (die "FAIL(resident): unqualified ReadNameSet recorded wrong name")
         qs => coreLift (die ("FAIL(resident): expected [ReadNameSet nmAmb []], got " ++ show (length qs) ++ " reads"))
    ([], certQual) <- withReadCert (\d => lookupCtxtName nmAmb1 d.gamma)
      | _ => coreLift (die "FAIL(resident): expected [] for qualified ReadTest.dupSym lookup")
    case certReads certQual of
         [ReadNameSet n []] =>
           unless (n == nmAmb1) $
             coreLift (die "FAIL(resident): qualified ReadNameSet recorded wrong name")
         qs => coreLift (die ("FAIL(resident): expected [ReadNameSet nmAmb1 []], got " ++ show (length qs) ++ " reads"))
    (False, certVis) <- withReadCert (\d => queryVisibleNS d.gamma modNS)
      | _ => coreLift (die "FAIL(resident): expected False for modNS visibility")
    case certReads certVis of
         [ReadVisibleNS ns False] =>
           unless (ns == modNS) $
             coreLift (die "FAIL(resident): ReadVisibleNS recorded wrong namespace")
         qs => coreLift (die ("FAIL(resident): expected [ReadVisibleNS modNS False], got " ++ show (length qs) ++ " reads"))
    (_, certHint) <- withReadCert (\defsH => do
      ignore (queryTypeHints defsH nmHintTgt)
      queryAutoHints defsH)
    case certReads certHint of
         [ReadTypeHints tgt [], ReadAutoHints _] =>
           unless (tgt == nmHintTgt) $
             coreLift (die "FAIL(resident): ReadTypeHints recorded wrong target")
         qs => coreLift (die ("FAIL(resident): expected [ReadTypeHints, ReadAutoHints], got " ++ show (length qs) ++ " reads"))
    Right certAll <- mergeReadCerts [certMiss, certAmb, certQual, certVis, certHint]
      | Left msg => coreLift (die ("FAIL(resident): same-world mergeReadCerts failed: " ++ msg))
    unless (length (certReads certAll) == 6) $
      coreLift (die ("FAIL(resident): expected 6 reads in certAll, got " ++ show (length (certReads certAll))))
    -- Unchanged world + valid ReadCertificate MUST pass
    Right () <- publishDeclGroup certAll []
      | Left msg => coreLift (die ("FAIL(resident): unchanged ReadCertificate refused: " ++ msg))
    -- Two-world cross-replay (same numeric ID, same UST.epoch, Hole 0 Inference, Integer vs String)
    defsInt <- get Ctxt
    Just (twInt, _) <- captureTarget ia defsInt.gamma
      | Nothing => coreLift (die "FAIL(resident): captureTarget ia returned Nothing")
    Right _ <- verifyTarget twInt defsInt.gamma
      | Left msg => coreLift (die ("FAIL(resident): fresh twInt rejected in own world: " ++ msg))
    (Just _, certInt) <- withReadCert (\d => lookupCtxtExact (Resolved ia) d.gamma)
      | _ => coreLift (die "FAIL(resident): missing read for certInt")
    case certReads certInt of
         [ReadDefHit _ Nothing Nothing _ rev] =>
           unless (rev == slotRevision ia defsInt.gamma) $
             coreLift (die "FAIL(resident): certInt recorded wrong slot revision")
         qs => coreLift (die ("FAIL(resident): expected [ReadDefHit] for certInt, got " ++ show (length qs) ++ " reads"))
    let tyStr = PrimVal EmptyFC (PrT StringType)
    certStr <- secondWorld ia ep twInt certInt tyStr
    Left _ <- mergeReadCerts [certInt, certStr]
      | Right _ => coreLift (die "FAIL(resident): cross-world mergeReadCerts succeeded!")
    -- Same world, equal type, changed local dependency via ad hoc addDef (unchanged UST.epoch)
    idDep <- addDef nmDep (mkDummyDef nmDep)
    defsDep <- get Ctxt
    (Just _, certDep) <- withReadCert (\d => lookupCtxtExact nmDep d.gamma)
      | _ => coreLift (die "FAIL(resident): missing read for certDep")
    case certReads certDep of
         [ReadDefHit nm Nothing Nothing _ rev] =>
           unless (nm == nmDep && rev == slotRevision idDep defsDep.gamma) $
             coreLift (die "FAIL(resident): certDep recorded wrong name or slot revision")
         qs => coreLift (die ("FAIL(resident): expected [ReadDefHit] for certDep, got " ++ show (length qs) ++ " reads"))
    Right () <- publishDeclGroup certDep []
      | Left msg => coreLift (die ("FAIL(resident): unchanged certDep refused: " ++ msg))
    epBefore <- currentEpoch
    ignore (addDef nmDep (mkDummyDef nmDep))
    epAfter <- currentEpoch
    unless (epBefore == epAfter) $
      coreLift (die "FAIL(resident): expected unchanged UST.epoch across ad hoc addDef")
    Left _ <- publishDeclGroup certDep []
      | Right () => coreLift (die "FAIL(resident): local dep mutated via addDef was not invalidated!")
    -- Same world, target slot mutated via ad hoc updateTy (unchanged UST.epoch)
    updateTy ia tyStr
    Left _ <- verifyTarget twInt (gamma !(get Ctxt))
      | Right _ => coreLift (die "FAIL(resident): mutated target slot accepted by verifyTarget!")
    -- Negative read invalidated after sibling defines `ghost`
    ignore (addDef nmMiss (mkDummyDef nmMiss))
    Left _ <- publishDeclGroup certMiss []
      | Right () => coreLift (die "FAIL(resident): invalidated ReadDefMiss was admitted!")
    -- Adding `OtherNS.dupSym` invalidates unqualified `dupSym` but NOT qualified `ReadTest.dupSym`
    ignore (addDef nmAmb2 (mkDummyDef nmAmb2))
    Right () <- publishDeclGroup certQual []
      | Left msg => coreLift (die ("FAIL(resident): qualified ReadNameSet falsely invalidated by OtherNS.dupSym: " ++ msg))
    Left _ <- publishDeclGroup certAmb []
      | Right () => coreLift (die "FAIL(resident): invalidated unqualified ReadNameSet was admitted!")
    -- Adding `ReadTest.dupSym` DOES invalidate qualified `ReadTest.dupSym`
    ignore (addDef nmAmb1 (mkDummyDef nmAmb1))
    Left _ <- publishDeclGroup certQual []
      | Right () => coreLift (die "FAIL(resident): invalidated qualified ReadNameSet was admitted!")
    -- Visibility read invalidated after `visibleNS` changes
    update Ctxt { gamma->visibleNS $= SortedMap.insert modNS () }
    Left _ <- publishDeclGroup certVis []
      | Right () => coreLift (die "FAIL(resident): invalidated ReadVisibleNS was admitted!")
    -- Hint read invalidated after new type/auto hint arrives
    addHintFor EmptyFC nmHintTgt nmHintVal True False
    Left _ <- publishDeclGroup certHint []
      | Right () => coreLift (die "FAIL(resident): invalidated hint read was admitted!")
    -- Sibling-branch rollback collision regression (HQ 05:50 trial-62eef931.PpbD5X3n):
    -- Restoring base and writing String to the same slot in Trial B must mint a
    -- new non-recycled slot revision (with unchanged UST.epoch) so Trial A's
    -- Integer TargetWitness and ReadCertificate are both refused, while an
    -- untouched sibling slot defined before `base` remains valid.
    let nmRoll = NS modNS (UN (Basic !(intern "rollTrial")))
        nmKeep = NS modNS (UN (Basic !(intern "keepStable")))
        mkRollDef : PrimType -> Name -> GlobalDef
        mkRollDef pt n = newDef EmptyFC n top [] (PrimVal EmptyFC (PrT pt)) defaulted (Hole 0 Inference)
    idKeep <- addDef nmKeep (mkRollDef IntegerType nmKeep)
    _ <- addDef nmRoll (mkRollDef IntegerType nmRoll)
    defsKeep <- get Ctxt
    Just (twKeep, _) <- captureTarget idKeep defsKeep.gamma
      | Nothing => coreLift (die "FAIL(resident): captureTarget idKeep returned Nothing")
    (Just _, certKeep) <- withReadCert (\d => lookupCtxtExact nmKeep d.gamma)
      | _ => coreLift (die "FAIL(resident): missing read for certKeep")
    case certReads certKeep of
         [ReadDefHit nm Nothing Nothing _ rev] =>
           unless (nm == nmKeep && rev == slotRevision idKeep defsKeep.gamma) $
             coreLift (die "FAIL(resident): certKeep recorded wrong name or slot revision")
         qs => coreLift (die ("FAIL(resident): expected [ReadDefHit] for certKeep, got " ++ show (length qs) ++ " reads"))
    baseRoll <- branch
    epRollA <- currentEpoch
    idRollA <- addDef nmRoll (mkRollDef IntegerType nmRoll)
    defsRollA <- get Ctxt
    let revRollA = slotRevision idRollA defsRollA.gamma
    Just (twRollA, _) <- captureTarget idRollA defsRollA.gamma
      | Nothing => coreLift (die "FAIL(resident): captureTarget idRollA returned Nothing")
    (Just _, certRollA) <- withReadCert (\d => lookupCtxtExact nmRoll d.gamma)
      | _ => coreLift (die "FAIL(resident): missing read for Trial A rollTrial")
    case certReads certRollA of
         [ReadDefHit nm Nothing Nothing _ rev] =>
           unless (nm == nmRoll && rev == revRollA) $
             coreLift (die "FAIL(resident): certRollA recorded wrong name or slot revision")
         qs => coreLift (die ("FAIL(resident): expected [ReadDefHit] for certRollA, got " ++ show (length qs) ++ " reads"))
    Right _ <- verifyTarget twRollA defsRollA.gamma
      | Left msg => coreLift (die ("FAIL(resident): fresh Trial A target refused: " ++ msg))
    Right () <- validateReadCert defsRollA certRollA
      | Left msg => coreLift (die ("FAIL(resident): fresh Trial A cert refused: " ++ msg))
    _ <- addDef nmRoll (mkRollDef StringType nmRoll)
    defsRollLater <- get Ctxt
    Left _ <- verifyTarget twRollA defsRollLater.gamma
      | Right _ => coreLift (die "FAIL(resident): later write accepted Trial A target!")
    Left _ <- validateReadCert defsRollLater certRollA
      | Right () => coreLift (die "FAIL(resident): later write accepted Trial A cert!")
    put Ctxt baseRoll
    _ <- branch
    idRollB <- addDef nmRoll (mkRollDef StringType nmRoll)
    epRollB <- currentEpoch
    defsRollB <- get Ctxt
    let revRollB = slotRevision idRollB defsRollB.gamma
    unless (idRollA == idRollB && epRollA == epRollB) $
      coreLift (die "FAIL(resident): expected same slot ID and unchanged UST.epoch across rollback trial")
    unless (revRollA /= revRollB) $
      coreLift (die "FAIL(resident): rollback recycled slot write revision!")
    Left _ <- verifyTarget twRollA defsRollB.gamma
      | Right _ => coreLift (die "FAIL(resident): rollback collision accepted Trial A target!")
    Left _ <- validateReadCert defsRollB certRollA
      | Right () => coreLift (die "FAIL(resident): rollback collision accepted Trial A cert!")
    Left _ <- publishDeclGroup certRollA []
      | Right () => coreLift (die "FAIL(resident): rollback collision published Trial A cert!")
    Right _ <- verifyTarget twKeep defsRollB.gamma
      | Left msg => coreLift (die ("FAIL(resident): untouched sibling target invalidated across rollback: " ++ msg))
    Right () <- validateReadCert defsRollB certKeep
      | Left msg => coreLift (die ("FAIL(resident): untouched sibling cert invalidated across rollback: " ++ msg))
    -- Intra-session clearCtxt cross-world control (pure worldSeq mismatch, zero cell mutation)
    clearCtxt
    defsCleared <- get Ctxt
    Left _ <- verifyTarget twKeep defsCleared.gamma
      | Right _ => coreLift (die "FAIL(resident): clearCtxt accepted prior-world TargetWitness!")
    Left _ <- validateReadCert defsCleared certKeep
      | Right _ => coreLift (die "FAIL(resident): clearCtxt accepted prior-world ReadCertificate!")
    pure ()


main : IO ()
main = do
  resolution
  [_, workDir, pkgRoot] <- getArgs | _ => die "FAIL(resident): expected a work directory and a package prefix"
  let srcPath = \m => workDir ++ "/" ++ m ++ ".idr"

  -- Write base project on disk: Shared, ModA (imports Shared), ModB (imports Shared), Main (imports ModA, ModB)
  writeStr (srcPath "Shared") (unlines ["module Shared", "public export", "base : Nat", "base = 10"])
  writeStr (srcPath "ModA") (modSrc "ModA" "valA" "base + 1")
  writeStr (srcPath "ModB") (modSrc "ModB" "valB" "base + 2")
  writeStr (srcPath "Main") (mainSrc 23)

  let scopeTotal = MkTrustScope ttcVersion Total False False True Nothing
      scopeCov   = MkTrustScope ttcVersion CoveringOnly False False True Nothing
      openProj = \s, sc => ok (projectOpen s workDir Nothing (Just pkgRoot) [] sc [("Main", Just (srcPath "Main"))])
      chk = \s, v, mw => ok (runCore (snapshotCheck s v mw))
      await = \s, v, r => ok (runCore (awaitRevision s v r))
      prep = \s, v, mw => ok (runCore (prepareCheck s v mw))
      comm = \s, ep, p => ok (runCore (commitCheck s ep p))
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

  -- 4. Reverse completion order, stale apply r2 before r1, wrong-epoch & stale-generation fencing
  logEntries <- exportReplayLog svc
  pStaleA <- prep svc vidA Nothing
  Left (ErrStaleEpoch _ _) <- runCore (commitCheck svc (pendingEpoch pStaleA + 999) pStaleA)
    | _ => die "FAIL: expected ErrStaleEpoch"
  rA3 <- editA [EditPut "ModB" (srcPath "ModB") (modSrc "ModB" "valB" "base + 3")]
  fenced <- comm svc (pendingEpoch pStaleA) pStaleA
  require (fenced.coverage == CovStaleFenced && fenced.revision == rA3.revision
           && fenced.snapshot == rA3.snapshot && isNil !(pollSubscription svc vidA subA))
          "reverse completion order was not fenced!"
  vUnch <- ok (viewOpen svc pid 1004)
  subU <- (.payload) <$> ok (subscribe svc vUnch.payload)
  _ <- ok (applyBatch svc vUnch.payload 1004 [EditPut "ModB" (srcPath "ModB") (modSrc "ModB" "valB" "base + 3")])
  pU1 <- prep svc vUnch.payload Nothing
  rU2 <- ok (applyBatch svc vUnch.payload 1004 [EditPut "ModB" (srcPath "ModB") (modSrc "ModB" "valB" "base + 2")])
  fR1 <- comm svc (pendingEpoch pU1) pU1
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
  expectErr "wrong trustScope registerWaiter" isInvalidWaiter (registerWaiter svc vidA (MkCacheKey scopeCov "Main" sharedKey.buildKey))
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
  -- The same numeric view and epoch in an independent service cannot publish here.
  other <- newResidentService defaultResidentLimits
  otherProj <- openProj other scopeTotal
  otherView <- (.payload) <$> ok (viewOpen other otherProj.payload 4001)
  otherWork <- prep other otherView Nothing
  subQ <- (.payload) <$> ok (subscribe svcQ vQ)
  (live, _) <- ok (registerWaiter svcQ vQ keyQ)
  pending <- prep svcQ vQ (Just live)
  require (otherView == vQ && pendingEpoch otherWork == pendingEpoch pending) "service identity control"
  Left (ErrForeignCheck _) <- runCore (commitCheck svcQ (pendingEpoch otherWork) otherWork)
    | _ => die "FAIL: cross-service publication"
  expectErr "duplicate preparation" isInvalidWaiter (runCore (prepareCheck svcQ vQ (Just live)))
  _ <- ok (cancel svcQ vQ live)
  loopIds <- traverse (\_ => do
    (w, _) <- ok (registerWaiter svcQ vQ keyQ)
    _ <- ok (cancel svcQ vQ w)
    pure w) [1..10]
  (liveQ, inFlQ, cancQ) <- waiterCounts svcQ
  require (liveQ == 0 && inFlQ == 0 && cancQ == 4) ("bounded cancelled history=" ++ show cancQ)
  expectErr "cancel eviction revived work" isInvalidWaiter (runCore (commitCheck svcQ (pendingEpoch pending) pending))
  require (isNil !(pollSubscription svcQ vQ subQ)) "rejected publisher emitted an event"
  let firstQ = fromMaybe 0 (head' loopIds)
      lastQ  = fromMaybe 0 (last' loopIds)
  expectErr "evicted old cancelled ID" isInvalidWaiter (runCore (snapshotCheck svcQ vQ (Just firstQ)))
  chkLastQ <- chk svcQ vQ (Just lastQ)
  require (chkLastQ.coverage == CovCancelled) "live retained cancellation must not be forgotten"
  expectErr "consumed retained cancellation duplicate" isInvalidWaiter (runCore (snapshotCheck svcQ vQ (Just lastQ)))
  let start = \_ => do
        (w, _) <- ok (registerWaiter svcQ vQ keyQ)
        p <- prep svcQ vQ (Just w)
        pure (w, p)
  (w, p) <- start ()
  _ <- ok (cancel svcQ vQ w)
  stopped <- comm svcQ (pendingEpoch p) p
  require (stopped.coverage == CovCancelled) "in-flight cancellation"
  expectErr "replayed cancelled preparation" isInvalidWaiter (runCore (commitCheck svcQ (pendingEpoch p) p))
  (_, first) <- start ()
  (_, second) <- start ()
  winner <- comm svcQ (pendingEpoch first) first
  sibling <- comm svcQ (pendingEpoch second) second
  require (winner.coverage == CovComplete && sibling.coverage == CovStaleFenced &&
           !(waiterCounts svcQ) == (0, 0, 0)) "superseded preparation retained a queue credit"
  credits svcQ vQ keyQ
  _ <- ok (release svcQ vQ 4001)
  require (!(waiterCounts svcQ) == (0, 0, 0)) "release after exhaustion reclaims all waiters"
  vQ2 <- (.payload) <$> ok (viewOpen svcQ pQ.payload 4002)
  keyQ2 <- ok (snapshotCacheKey svcQ vQ2)
  (wReopen, _) <- ok (registerWaiter svcQ vQ2 keyQ2)
  chkReopen <- chk svcQ vQ2 (Just wReopen)
  require (chkReopen.coverage == CovComplete && !(waiterCounts svcQ) == (0, 0, 0)) "release/reopen waiter lifecycle"
  -- A new spelling interned before the roots shifts all session-local identifiers.
  shifted <- ok (applyBatch svcQ vQ2 4002 [EditDelete "UnusedBeforeRoots"])
  shiftedHit <- await svcQ vQ2 shifted.revision
  require (shiftedHit.coverage == CovComplete && (snd shiftedHit.payload).modulesReusedMem == 4)
          "unchanged dependency names failed to transfer to a new context"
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
  _ <- chk svcTight vtEnv.payload Nothing
  _ <- ok (applyBatch svcTight vtEnv.payload 3001 [EditPut "ModB" (srcPath "ModB") (modSrc "ModB" "valB" "base + 7")])
  _ <- chk svcTight vtEnv.payload Nothing
  _ <- ok (applyBatch svcTight vtEnv.payload 3001 [EditPut "ModB" (srcPath "ModB") (modSrc "ModB" "valB" "base + 3")])
  pT3 <- prep svcTight vtEnv.payload Nothing
  rT3 <- comm svcTight (pendingEpoch pT3) pT3
  rT4 <- ok (applyBatch svcTight vtEnv.payload 3001 [EditPut "ModB" (srcPath "ModB") (modSrc "ModB" "valB" "base + 2 + 0")])
  fT3 <- comm svcTight (pendingEpoch pT3) pT3
  require (fT3.coverage == CovStaleFenced) "stale prepareCheck not fenced on tight view"
  _ <- chk svcTight vtEnv.payload Nothing
  [ovEv, nextEv] <- pollSubscription svcTight vtEnv.payload subT.payload | evs => die ("FAIL(resident): overflow len=" ++ show (length evs))
  require (ovEv.coverage == CovRefusedCapacity && ovEv.revision == rT3.revision && ovEv.snapshot == rT3.snapshot
           && nextEv.coverage == CovComplete && nextEv.revision == rT4.revision && nextEv.snapshot == rT4.snapshot) "subscriber overflow"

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
  let client = \rhs => writeStr (cDir ++ "/Client.idr") (unlines ["module Client", "import Obs", "public export", "useObs : V", "useObs = " ++ rhs])
  client "obsVal"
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
  pPreAwait <- prep svcP vP Nothing
  installVer v2Ttc deepTtc
  expectErr "unknown waiter" isInvalidWaiter (runCore (snapshotCheck svcP vP (Just 999999)))
  require ((!(retainedStats svcP)).activeWaiters == 1) "invalid caller detached the owner's waiter"
  fPreAwait <- comm svcP (pendingEpoch pPreAwait) pPreAwait
  require (fPreAwait.coverage == CovStaleFenced && isNil !(pollSubscription svcP vP subP) && (!(retainedStats svcP)).activeWaiters == 0) "pre-await stale fenced"
  expectErr "detached pre-await waiter rejected" isInvalidWaiter (runCore (snapshotCheck svcP vP (Just wPre)))
  _ <- ok (registerWaiter svcP vP keyP)
  aw2 <- await svcP vP 0
  fPostAwait <- comm svcP (pendingEpoch pPreAwait) pPreAwait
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
  writeStr (deepTtc ++ "/Obs.ttc") "not an interface"
  malformed <- await svcP vP 0
  require (malformed.coverage == CovExpandedIncompleteGraph && malformed.snapshot /= awMiss1.snapshot)
          "malformed installed interface confused with absent one"
  corruptWork <- prep svcP vP Nothing
  installVer v1Ttc deepTtc
  repaired <- comm svcP (pendingEpoch corruptWork) corruptWork
  require (repaired.coverage == CovStaleFenced) "malformed package diagnostic outlived repair"
  awRoll <- await svcP vP 0
  require (awRoll.coverage == CovComplete && awRoll.snapshot == aw1.snapshot) "rollback after in-place prefix change"
  again <- ok (projectOpen svcP cDir Nothing Nothing [MkPackageDir "dep" Nothing deepPkg] scopeNoPrel [("Client", Just (cDir ++ "/Client.idr"))])
  require (again.payload == pP.payload) "one workspace opened again took another project's place"
  -- A source file on disk is an input too: an edit under the same revision is another snapshot
  client "B"
  awDisk <- await svcP vP 0
  require (awDisk.coverage == CovExpandedIncompleteGraph && awDisk.snapshot /= aw1.snapshot) "source changed on disk was answered from before"
  client "A"
  awBack <- await svcP vP 0
  require (awBack.coverage == CovComplete && awBack.snapshot /= aw1.snapshot && awBack.snapshot /= awDisk.snapshot) "two sources on disk under one snapshot"
  _ <- ok (applyBatch svcP vP 5001 [EditPut "Client" (cDir ++ "/Client.idr")
             (unlines ["module Client", "import Obs", "useObs : V", "useObs = B"])])
  -- Two real producers into one owner: P1 prepares failure on stale v1 package,
  -- package upgrades to v2 and P2 commits CovComplete; late commit of P1 MUST
  -- be fenced as CovStaleFenced and preserve P2's diagnostics and live waiters.
  pBad <- prep svcP vP Nothing
  bad <- comm svcP (pendingEpoch pBad) pBad
  installVer v2Ttc deepTtc
  good <- await svcP vP 1
  _ <- pollSubscription svcP vP subP
  late <- comm svcP (pendingEpoch pBad) pBad
  require (bad.coverage == CovExpandedIncompleteGraph && good.coverage == CovComplete && bad.snapshot /= good.snapshot
           && not (isNil (fst good.payload).cleared) && late.coverage == CovStaleFenced
           && isNil !(pollSubscription svcP vP subP)) "old package error republished after coherent repair"
  -- 8b. Adversarial GOAL-A2 checks: .lidr shadowing, EditDelete tombstone over
  --     installed namesake, local overlay behind installed dep, restored-bytes
  --     failure determinism, line-shifted same-message failure, new private %hint,
  --     body change under stable signature, and two-worker union cycle via A1.
  let advDir = workDir ++ "/adv_a2"
  ignore (createDir advDir)
  writeStr (advDir ++ "/Obs.idr") (unlines ["module Obs", "public export", "x : Nat", "x = 1"])
  writeStr (advDir ++ "/Client.idr") (unlines ["module Client", "import Obs", "public export", "checkX : Obs.x = 1", "checkX = Refl"])
  svcAdv <- newResidentService (MkResidentLimits 4 8 16 16777216 16 16 65536)
  pAdv <- ok (projectOpen svcAdv advDir Nothing (Just pkgRoot) [] scopeTotal [("Client", Just (advDir ++ "/Client.idr"))])
  vAdv <- (.payload) <$> ok (viewOpen svcAdv pAdv.payload 6001)
  advOk <- await svcAdv vAdv 0
  require (advOk.coverage == CovComplete) "adv base check"
  ignore (removeFile (advDir ++ "/Obs.idr"))
  missing <- await svcAdv vAdv 0
  lateMissing <- prep svcAdv vAdv Nothing
  writeStr (advDir ++ "/Obs.idr") (unlines ["module Obs", "public export", "x : Nat", "x = 1"])
  repairedMissing <- comm svcAdv (pendingEpoch lateMissing) lateMissing
  recovered <- await svcAdv vAdv 0
  require (missing.coverage == CovExpandedIncompleteGraph && repairedMissing.coverage == CovStaleFenced &&
           recovered.coverage == CovComplete && recovered.snapshot == advOk.snapshot) "missing local import repair"
  -- (i) .lidr literate shadowing .idr must invalidate cache hit
  writeStr (advDir ++ "/Obs.lidr") (unlines ["> module Obs", "> public export", "> x : Nat", "> x = 2"])
  advShadow <- await svcAdv vAdv 0
  require (advShadow.coverage == CovExpandedIncompleteGraph && advShadow.snapshot /= advOk.snapshot) ".lidr shadow missed"
  ignore (removeFile (advDir ++ "/Obs.lidr"))
  -- (ii) EditDelete tombstone over installed Obs must fail (never fall back to package)
  _ <- ok (applyBatch svcP vP 5001 [EditDelete "Obs"])
  tombRes <- chk svcP vP Nothing
  require (tombRes.coverage == CovExpandedIncompleteGraph && not (isNil (fst tombRes.payload).added)) "EditDelete fell back to installed Obs"
  _ <- ok (release svcP vP 5001)
  -- (iii) Local overlay behind installed transitive dep (Client -> Obs (installed) -> Seq (EditPut))
  transView <- (.payload) <$> ok (viewOpen svcP pP.payload 5002)
  baseline <- chk svcP transView Nothing
  require (baseline.coverage == CovComplete) "installed package control before overlay"
  _ <- ok (applyBatch svcP transView 5002 [EditPut "Seq" (cDir ++ "/Seq.idr") "module Seq\npublic export\ndata V = A | B | C\n"])
  ovTrans <- chk svcP transView Nothing
  require (ovTrans.coverage == CovExpandedIncompleteGraph) "local overlay behind installed transitive dep not caught"
  _ <- ok (release svcP transView 5002)
  -- (iv) Restored bytes across failures: Fail E1 -> Fail E2 -> Restore E1 => identical snapshotId
  let errSrc = \pad, rhs => unlines (["module Client", "import Obs"] ++ replicate pad "" ++ ["bad : x = " ++ rhs, "bad = Refl"])
  writeStr (advDir ++ "/Client.idr") (errSrc 0 "2")
  fE1 <- await svcAdv vAdv 0
  writeStr (advDir ++ "/Client.idr") (errSrc 5 "2")
  fE1Shift <- await svcAdv vAdv 0
  require (fE1.coverage == CovExpandedIncompleteGraph && fE1Shift.coverage == CovExpandedIncompleteGraph
           && fE1.snapshot /= fE1Shift.snapshot) "line-shifted same-message error collided on snapshotId"
  writeStr (advDir ++ "/Client.idr") (errSrc 0 "2")
  fE1Back <- await svcAdv vAdv 0
  require (fE1Back.snapshot == fE1.snapshot) "restored failure bytes produced different snapshotId"
  -- (v) New private %hint after cached indirect-hint search invalidates answer
  writeStr (advDir ++ "/HintBase.idr") (unlines ["module HintBase", "public export", "data Base : Type -> Type where [noHints]","  MkBase : Nat -> Base a",
                         "public export", "data Sub : Type -> Type where [noHints]", "  SubNat : Sub Nat",
                         "public export", "%hint", "subNatWitness : Sub Nat", "subNatWitness = SubNat",
                         "public export", "%hint", "via : {auto sub : Sub a} -> Base a", "via = MkBase 1",
                         "public export", "baseVal : {0 a : Type} -> {auto impl : Base a} -> Nat", "baseVal {impl = MkBase n} = n"])
  writeStr (advDir ++ "/Client.idr") (unlines ["module Client", "import HintBase", "public export",
                                               "useBase : Nat", "useBase = baseVal {a = Nat}",
                                               "public export", "okHint : Client.useBase = 1", "okHint = Refl"])
  h1 <- await svcAdv vAdv 0
  require (h1.coverage == CovComplete) "indirect hint base check"
  writeStr (advDir ++ "/Client.idr") (unlines ["module Client", "import HintBase", "private", "%hint", "localBase : Base Nat", "localBase = MkBase 2",
                                               "public export", "useBase : Nat", "useBase = baseVal {a = Nat}",
                                               "public export", "okHint : Client.useBase = 1", "okHint = Refl"])
  h2 <- await svcAdv vAdv 0
  require (h2.coverage == CovExpandedIncompleteGraph && h2.snapshot /= h1.snapshot) "new private %hint after miss did not invalidate"
  -- (vi) Changed body under stable signature: type-only vs proof-reduction
  writeStr (advDir ++ "/Obs.idr") (unlines ["module Obs", "public export", "val : Nat", "val = 4"])
  writeStr (advDir ++ "/Client.idr") (unlines ["module Client", "import Obs", "public export", "eq4 : Obs.val = 4", "eq4 = Refl"])
  b1 <- await svcAdv vAdv 0
  require (b1.coverage == CovComplete) "body=4 proof check"
  writeStr (advDir ++ "/Obs.idr") (unlines ["module Obs", "public export", "val : Nat", "val = 5"])
  b2 <- await svcAdv vAdv 0
  require (b2.coverage == CovExpandedIncompleteGraph) "body=5 under stable signature did not invalidate proof"
  _ <- ok (release svcAdv vAdv 6001)
  -- (vii) Two-worker disjoint-write union cycle refused via admitSolution + validateTicketGroup/commitTicketGroup
  crossChecks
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
