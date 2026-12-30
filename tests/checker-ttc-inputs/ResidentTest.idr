-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The contract of `Idris.Resident`, on projects written to a work directory.
module Main

import Core.Binary
import Core.BuildKey
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.Env
import Core.Unify
import Core.UnifyState
import Idris.Package.Types
import Core.Name.Namespace
import Core.Options
import Core.Trace
import Core.TTC
import Data.Buffer
import Data.IORef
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

coreReq : Bool -> String -> Core ()
coreReq cond msg = coreLift (require cond msg)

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

runFresh : ({auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} -> Core a) -> IO a
runFresh act = runCore $ do
  c <- newRef Ctxt !initDefs
  u <- newRef UST initUState
  act

ok : Show e => IO (Either e a) -> IO a
ok act = act >>= either (die . show) pure

expectErr : String -> (ResidentError -> Bool) -> IO (Either ResidentError a) -> IO ()
expectErr msg pred act = do
  Left e <- act | Right _ => die ("FAIL(resident): expected error (" ++ msg ++ ")")
  require (pred e) ("unexpected error (" ++ msg ++ "): " ++ show e)

expectRight : String -> Core (Either String a) -> Core ()
expectRight msg act = do
  Right _ <- act | Left e => coreLift (die ("FAIL(resident): " ++ msg ++ ": " ++ e))
  pure ()

expectLeft : String -> Core (Either String a) -> Core ()
expectLeft msg act = do
  Left _ <- act | Right _ => coreLift (die ("FAIL(resident): " ++ msg))
  pure ()

isNotOwner : ResidentError -> Bool
isNotOwner (ErrNotViewOwner _ _) = True
isNotOwner _ = False

isUnknownView : ResidentError -> Bool
isUnknownView (ErrUnknownView _) = True
isUnknownView _ = False

isInvalidWaiter : ResidentError -> Bool
isInvalidWaiter (ErrInvalidWaiter _ _) = True
isInvalidWaiter _ = False

resChk : ResidentService -> Bits64 -> Maybe Bits64 -> IO (ResidentEnvelope (DiagnosticDelta, CheckStats))
resChk s v mw = ok (runCore (snapshotCheck s v mw))

resAwait : ResidentService -> Bits64 -> Bits64 -> IO (ResidentEnvelope (DiagnosticDelta, CheckStats))
resAwait s v r = ok (runCore (awaitRevision s v r))

resPrep : ResidentService -> Bits64 -> Maybe Bits64 -> IO PendingCheck
resPrep s v mw = ok (runCore (prepareCheck s v mw))

resComm : ResidentService -> Bits64 -> PendingCheck -> IO (ResidentEnvelope (DiagnosticDelta, CheckStats))
resComm s ep p = ok (runCore (commitCheck s ep p))

regW : ResidentService -> Bits64 -> IO (Bits64, Bool)
regW s v = ok (snapshotCacheKey s v) >>= ok . registerWaiter s v

editView : ResidentService -> Bits64 -> Bits64 -> List FileEdit -> IO (ResidentEnvelope Bits64)
editView s v tok es = ok (applyBatch s v tok es)

relView : ResidentService -> Bits64 -> Bits64 -> IO (ResidentEnvelope RetainedStats)
relView s v tok = ok (release s v tok)

subView : ResidentService -> Bits64 -> IO Bits64
subView s v = (.payload) <$> ok (subscribe s v)

cancView : ResidentService -> Bits64 -> Bits64 -> IO Bool
cancView s v w = (.payload) <$> ok (cancel s v w)

elabOf : ResidentEnvelope (DiagnosticDelta, CheckStats) -> Nat
elabOf r = let (_, MkCheckStats e _ _ _ _) = r.payload in e

reusedOf : ResidentEnvelope (DiagnosticDelta, CheckStats) -> Nat
reusedOf r = let (_, MkCheckStats _ m _ _ _) = r.payload in m

modSrc : String -> String -> String -> String
modSrc m fn rhs = unlines ["module " ++ m, "import public Shared", "public export", fn ++ " : Nat", fn ++ " = " ++ rhs]

mainSrc : Nat -> String
mainSrc n = unlines ["module Main", "import ModA", "import ModB", "%unbound_implicits off",
                     "proofAB : valA + valB = " ++ show n, "proofAB = Refl", "main : IO ()", "main = putStrLn \"ok\""]

tyNat : ClosedTerm
tyNat = PrimVal EmptyFC (PrT IntegerType)

mkDummyDef : Name -> GlobalDef
mkDummyDef n = newDef EmptyFC n top [] tyNat defaulted None

expectReads : String -> ReadCertificate -> (List QueryRead -> Bool) -> Core ()
expectReads label cert ok =
  coreReq (ok (certReads cert)) (label ++ " (got " ++ show (length (certReads cert)) ++ " reads)")

expectBadW : String -> Core (Either ResidentError a) -> IO ()
expectBadW msg act = expectErr msg isInvalidWaiter (runCore act)

openV : ResidentService -> Bits64 -> Bits64 -> IO Bits64
openV s p tok = (.payload) <$> ok (viewOpen s p tok)

openProjView : ResidentLimits -> String -> Maybe String -> List PackageDir ->
               TrustScope -> List (String, Maybe String) -> Bits64 -> IO (ResidentService, Bits64, Bits64)
openProjView lim dir mPref pkgs sc roots tok = do
  svc <- newResidentService lim
  p <- (.payload) <$> ok (projectOpen svc dir Nothing mPref pkgs sc roots)
  v <- openV svc p tok
  pure (svc, p, v)

mkValDef : Visibility -> Name -> GlobalDef
mkValDef vis n = newDef EmptyFC n top [] tyNat (specified vis) (PMDef defaultPI [] (LiveBody (STerm 0 (PrimVal EmptyFC (I 1))) []))

mkQual : {auto c : Ref Ctxt Defs} -> Namespace -> String -> Core Name
mkQual ns s = NS ns . UN . Basic <$> intern s

readHit : {auto c : Ref Ctxt Defs} -> String -> Name -> Maybe Name -> Int -> Core ReadCertificate
readHit label query expectedNm rev = do
  (Just _, cert) <- withReadCert (\d => lookupCtxtExact query d.gamma)
    | _ => coreLift (die ("FAIL(resident): missing read for " ++ label))
  case certReads cert of
    [ReadDefHit nm Nothing Nothing _ r] =>
      coreReq (maybe True (== nm) expectedNm && r == rev) (label ++ " recorded wrong name or slot revision")
    qs => coreLift (die ("FAIL(resident): expected [ReadDefHit] for " ++ label ++ ", got " ++ show (length qs) ++ " reads"))
  pure cert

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

resolution : IO ()
resolution = runCore $ do
  c <- newRef Ctxt !initDefs
  stem <- intern "trial"
  let (a, b, d) = (MN stem 7, MN stem 4294967303, MN stem 8589934599)
  coreReq (Names.hashName a == Names.hashName b && Names.hashName b == Names.hashName d) "collision control"
  i <- resolveName a
  saved <- branch
  j <- addName a
  ignore branch
  k <- resolveName b
  commit
  nested <- get Ctxt
  coreReq (j /= i && k /= j && getNameID a nested.gamma == Just j &&
    getNameID b nested.gamma == Just k && getNameID a saved.gamma == Just i) "nested shadow"
  put Ctxt saved
  ignore branch
  u <- resolveName d
  commit
  restored <- get Ctxt
  coreReq (not (elem u [i, j, k]) && getNameID a restored.gamma == Just i &&
    getNameID b restored.gamma == Nothing && getNameID d restored.gamma == Just u) "name leaked across rollback"
  v <- resolveName b
  allNames <- get Ctxt
  coreReq (map (\n => getNameID n allNames.gamma) [a, b, d] == map Just [i, v, u]) "collision bucket lost a name"

credits : ResidentService -> Bits64 -> CacheKey -> IO ()
credits svc view key = do
  let full = expectErr "maxQueueDepth exhaustion" (\e => case e of { ErrCapacityExceeded _ => True; _ => False }) (registerWaiter svc view key)
  ids <- traverse (\_ => fst <$> ok (registerWaiter svc view key)) (the (List Nat) [1..4])
  full
  for_ (take 2 ids) $ \w => do
    done <- resChk svc view (Just w)
    require (done.coverage == CovComplete) "a joined request was not answered"
  (live, _, _) <- waiterCounts svc
  require (live == 2) "one check must return one of the joined credits"
  for_ (the (List Nat) [1..2]) $ \_ => ok (registerWaiter svc view key)
  full

ownMessage : DiagnosticDelta -> DiagnosticDelta -> IO ()
ownMessage first second =
  require (second.cleared == first.active && second.added == second.active && length second.active == 1
           && not (any (\d => elem d.message (map (.message) first.active)) second.active))
          "a second failure answered with the first one's message"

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
        (svc, _, v) <- openProjView defaultResidentLimits "warn" Nothing [] (MkTrustScope ttcVersion Total True False False True Nothing) [(root, Just (root ++ ".idr"))] 1
        map (.message) . (.active) . fst . (.payload) <$> resChk svc v Nothing
  alone <- told "Early"
  under <- told "Late"
  require (length alone == 1 && alone == under) ("one warning told two ways: " ++ show alone ++ show under)

secondWorld : Int -> Int -> TargetWitness -> ReadCertificate -> ClosedTerm -> Core ReadCertificate
secondWorld ia ep twInt certInt tyStr =
  coreLift $ runFresh $ do
    na2 <- intern "cycA"
    (ia2, _) <- newMeta EmptyFC top Env.empty (MN na2 0) tyStr (Hole 0 Inference) True
    nb2 <- intern "cycB"
    _ <- newMeta EmptyFC top Env.empty (MN nb2 0) tyStr (Hole 0 Inference) True
    ep2 <- currentEpoch
    coreReq (ia == ia2 && ep == ep2) "expected matching numeric ID and epoch across fresh worlds"
    defs2 <- get Ctxt
    cs <- readHit "certStr" (Resolved ia2) Nothing (slotRevision ia2 defs2.gamma)
    expectLeft "cross-world TargetWitness was admitted!" (verifyTarget twInt defs2.gamma)
    expectLeft "cross-world ReadCertificate was admitted!" (publishDeclGroup certInt [])
    pure cs

crossCycleChecks : IO ()
crossCycleChecks = runFresh $ do
  (ia, tmA) <- newMeta EmptyFC top Env.empty (MN !(intern "cycA") 0) tyNat (Hole 0 Inference) True
  (ib, tmB) <- newMeta EmptyFC top Env.empty (MN !(intern "cycB") 0) tyNat (Hole 0 Inference) True
  ep <- currentEpoch
  let (revA0, revB0) = (slotRevision ia (gamma !(get Ctxt)), slotRevision ib (gamma !(get Ctxt)))
  Admitted tA <- admitSolution Env.empty tmA tmB | Rejected msg => coreLift (die ("FAIL(resident): cycA := cycB should admit individually: " ++ msg))
  Admitted tB <- admitSolution Env.empty tmB tmA | Rejected msg => coreLift (die ("FAIL(resident): cycB := cycA should admit individually: " ++ msg))
  expectLeft "two-worker union cycle passed validateTicketGroup!" (validateTicketGroup Nothing [tA, tB])
  expectLeft "two-worker union cycle committed!" (commitTicketGroup Nothing [tA, tB])
  let gAfter = gamma !(get Ctxt)
  coreReq (!(currentEpoch) == ep && slotRevision ia gAfter == revA0 && slotRevision ib gAfter == revB0) "refused union cycle mutated epoch or slot revisions!"
  Just gdA <- lookupCtxtExactById ia gAfter | Nothing => coreLift (die "FAIL(resident): cycA missing after refused union cycle!")
  Just gdB <- lookupCtxtExactById ib gAfter | Nothing => coreLift (die "FAIL(resident): cycB missing after refused union cycle!")
  case (gdA.definition, gdB.definition) of
    (Hole 0 Inference, Hole 0 Inference) => pure ()
    _ => coreLift (die "FAIL(resident): refused union cycle altered hole definitions!")
  discardTicket tA
  discardTicket tB

crossReadSetChecks : IO ()
crossReadSetChecks = runFresh $ do
  let modNS = nsOf [!(intern "ReadTest")]
  nmMiss <- mkQual modNS "ghost"
  let nmAmb = UN (Basic !(intern "dupSym"))
      nmAmb1 = NS modNS nmAmb
      nmAmb2 = NS (nsOf [!(intern "OtherNS")]) nmAmb
  nmHintTgt <- mkQual modNS "HintTarget"
  nmHintVal <- mkQual modNS "hintVal"
  (Nothing, certMiss) <- withReadCert (\d => lookupCtxtExact nmMiss d.gamma) | _ => coreLift (die "FAIL(resident): expected Nothing for ghost lookup")
  expectReads "ReadDefMiss recorded wrong name" certMiss (\case { [ReadDefMiss n] => n == nmMiss; _ => False })
  ([], certAmb) <- withReadCert (\d => lookupCtxtName nmAmb d.gamma) | _ => coreLift (die "FAIL(resident): expected [] for unqualified dupSym lookup")
  expectReads "unqualified ReadNameSet recorded wrong name" certAmb (\case { [ReadNameSet SkipHidden ReturnsEvery n []] => n == nmAmb; _ => False })
  ([], certQual) <- withReadCert (\d => lookupCtxtName nmAmb1 d.gamma) | _ => coreLift (die "FAIL(resident): expected [] for qualified ReadTest.dupSym lookup")
  expectReads "qualified ReadNameSet recorded wrong name" certQual (\case { [ReadNameSet SkipHidden ReturnsEvery n []] => n == nmAmb1; _ => False })
  (False, certVis) <- withReadCert (\d => queryVisibleNS d.gamma modNS) | _ => coreLift (die "FAIL(resident): expected False for modNS visibility")
  expectReads "ReadVisibleNS recorded wrong namespace" certVis (\case { [ReadVisibleNS ns False] => ns == modNS; _ => False })
  (_, certHint) <- withReadCert (\defsH => ignore (queryTypeHints defsH nmHintTgt) *> queryAutoHints defsH)
  expectReads "ReadTypeHints recorded wrong target" certHint (\case { [ReadTypeHints tgt [], ReadAutoHints _] => tgt == nmHintTgt; _ => False })
  Right certAll <- mergeReadCerts [certMiss, certAmb, certQual, certVis, certHint] | Left msg => coreLift (die ("FAIL(resident): same-world mergeReadCerts failed: " ++ msg))
  coreReq (length (certReads certAll) == 6) ("expected 6 reads in certAll, got " ++ show (length (certReads certAll)))
  expectRight "unchanged ReadCertificate refused" (publishDeclGroup certAll [])
  ignore (addDef nmMiss (mkDummyDef nmMiss))
  expectLeft "invalidated ReadDefMiss was admitted!" (publishDeclGroup certMiss [])
  ignore (addDef nmAmb2 (mkDummyDef nmAmb2))
  expectRight "qualified ReadNameSet falsely invalidated by OtherNS.dupSym" (publishDeclGroup certQual [])
  expectLeft "invalidated unqualified ReadNameSet was admitted!" (publishDeclGroup certAmb [])
  ignore (addDef nmAmb1 (mkDummyDef nmAmb1))
  expectLeft "invalidated qualified ReadNameSet was admitted!" (publishDeclGroup certQual [])
  update Ctxt { gamma->visibleNS $= SortedMap.insert modNS () }
  expectLeft "invalidated ReadVisibleNS was admitted!" (publishDeclGroup certVis [])
  addHintFor EmptyFC nmHintTgt nmHintVal True False
  expectLeft "invalidated hint read was admitted!" (publishDeclGroup certHint [])

crossWorldCertChecks : IO ()
crossWorldCertChecks = runFresh $ do
  (ia, _) <- newMeta EmptyFC top Env.empty (MN !(intern "cycA") 0) tyNat (Hole 0 Inference) True
  _ <- newMeta EmptyFC top Env.empty (MN !(intern "cycB") 0) tyNat (Hole 0 Inference) True
  ep <- currentEpoch
  defsInt <- get Ctxt
  Just (twInt, _) <- captureTarget ia defsInt.gamma | Nothing => coreLift (die "FAIL(resident): captureTarget ia returned Nothing")
  expectRight "fresh twInt rejected in own world" (verifyTarget twInt defsInt.gamma)
  certInt <- readHit "certInt" (Resolved ia) Nothing (slotRevision ia defsInt.gamma)
  let tyStr = PrimVal EmptyFC (PrT StringType)
  certStr <- secondWorld ia ep twInt certInt tyStr
  expectLeft "cross-world mergeReadCerts succeeded!" (mergeReadCerts [certInt, certStr])
  nmDep <- mkQual (nsOf [!(intern "ReadTest")]) "depVal"
  idDep <- addDef nmDep (mkDummyDef nmDep)
  defsDep <- get Ctxt
  certDep <- readHit "certDep" nmDep (Just nmDep) (slotRevision idDep defsDep.gamma)
  expectRight "unchanged certDep refused" (publishDeclGroup certDep [])
  epBefore <- currentEpoch
  ignore (addDef nmDep (mkDummyDef nmDep))
  coreReq (epBefore == !(currentEpoch)) "expected unchanged UST.epoch across ad hoc addDef"
  expectLeft "local dep mutated via addDef was not invalidated!" (publishDeclGroup certDep [])
  updateTy ia tyStr
  expectLeft "mutated target slot accepted by verifyTarget!" (verifyTarget twInt (gamma !(get Ctxt)))

crossRollbackChecks : IO ()
crossRollbackChecks = runFresh $ do
  let modNS = nsOf [!(intern "ReadTest")]
      mkRollDef : PrimType -> Name -> GlobalDef
      mkRollDef pt n = newDef EmptyFC n top [] (PrimVal EmptyFC (PrT pt)) defaulted (Hole 0 Inference)
  nmRoll <- mkQual modNS "rollTrial"
  nmKeep <- mkQual modNS "keepStable"
  idKeep <- addDef nmKeep (mkRollDef IntegerType nmKeep)
  _ <- addDef nmRoll (mkRollDef IntegerType nmRoll)
  defsKeep <- get Ctxt
  Just (twKeep, _) <- captureTarget idKeep defsKeep.gamma | Nothing => coreLift (die "FAIL(resident): captureTarget idKeep returned Nothing")
  certKeep <- readHit "certKeep" nmKeep (Just nmKeep) (slotRevision idKeep defsKeep.gamma)
  baseRoll <- branch
  epRollA <- currentEpoch
  idRollA <- addDef nmRoll (mkRollDef IntegerType nmRoll)
  defsRollA <- get Ctxt
  let revRollA = slotRevision idRollA defsRollA.gamma
  Just (twRollA, _) <- captureTarget idRollA defsRollA.gamma | Nothing => coreLift (die "FAIL(resident): captureTarget idRollA returned Nothing")
  certRollA <- readHit "certRollA" nmRoll (Just nmRoll) revRollA
  expectRight "fresh Trial A target refused" (verifyTarget twRollA defsRollA.gamma)
  expectRight "fresh Trial A cert refused" (validateReadCert defsRollA certRollA)
  _ <- addDef nmRoll (mkRollDef StringType nmRoll)
  defsRollLater <- get Ctxt
  expectLeft "later write accepted Trial A target!" (verifyTarget twRollA defsRollLater.gamma)
  expectLeft "later write accepted Trial A cert!" (validateReadCert defsRollLater certRollA)
  put Ctxt baseRoll
  _ <- branch
  idRollB <- addDef nmRoll (mkRollDef StringType nmRoll)
  defsRollB <- get Ctxt
  coreReq (idRollA == idRollB && epRollA == !(currentEpoch)) "expected same slot ID and unchanged UST.epoch across rollback trial"
  coreReq (revRollA /= slotRevision idRollB defsRollB.gamma) "rollback recycled slot write revision!"
  expectLeft "rollback collision accepted Trial A target!" (verifyTarget twRollA defsRollB.gamma)
  expectLeft "rollback collision accepted Trial A cert!" (validateReadCert defsRollB certRollA)
  expectLeft "rollback collision published Trial A cert!" (publishDeclGroup certRollA [])
  expectRight "untouched sibling target invalidated across rollback" (verifyTarget twKeep defsRollB.gamma)
  expectRight "untouched sibling cert invalidated across rollback" (validateReadCert defsRollB certKeep)
  clearCtxt
  defsCleared <- get Ctxt
  expectLeft "clearCtxt accepted prior-world TargetWitness!" (verifyTarget twKeep defsCleared.gamma)
  expectLeft "clearCtxt accepted prior-world ReadCertificate!" (validateReadCert defsCleared certKeep)

crossVisibilityChecks : IO ()
crossVisibilityChecks = runFresh $ do
  let modNS = nsOf [!(intern "ReadTest")]
      secNS = nsOf [!(intern "SecMod")]
  nmSec <- mkQual secNS "secretVal"
  nmKeep2 <- mkQual modNS "keepCut1"
  let nmUniq = UN (Basic !(intern "uniqSym"))
      nmUniqA = NS (nsOf [!(intern "UniqA")]) nmUniq
      nmUniqB = NS (nsOf [!(intern "UniqB")]) nmUniq
  nmGhostClaim <- mkQual modNS "ghostClaim"
  _ <- addDef nmKeep2 (mkValDef Public nmKeep2)
  (_, certKeep2) <- withReadCert (\d => lookupCtxtExact nmKeep2 d.gamma)
  _ <- addDef nmSec (mkValDef Private nmSec)
  Just gdSec <- lookupCtxtExact nmSec (gamma !(get Ctxt)) | Nothing => coreLift (die "FAIL(resident): missing secretVal")
  (Just _, certVisNeg) <- withReadCert (\d => checkVisibility d EmptyFC gdSec) | _ => coreLift (die "FAIL(resident): expected InvisibleName for SecMod.secretVal")
  update Ctxt { gamma->visibleNS $= SortedMap.insert secNS () }
  _ <- addDef nmSec (mkValDef Public nmSec)
  expectLeft "visibility negative->positive was not invalidated!" (publishDeclGroup certVisNeg [])
  expectRight "unaffected sibling certKeep2 invalidated by visibility flip" (publishDeclGroup certKeep2 [])
  _ <- addDef nmUniqA (mkValDef Public nmUniqA)
  ([_], certUniq) <- withReadCert (\d => lookupCtxtName nmUniq d.gamma) | _ => coreLift (die "FAIL(resident): expected unique hit for uniqSym")
  ([_], certUniqQual) <- withReadCert (\d => lookupCtxtName nmUniqA d.gamma) | _ => coreLift (die "FAIL(resident): expected unique hit for UniqA.uniqSym")
  _ <- addDef nmUniqB (mkValDef Public nmUniqB)
  expectLeft "unique->ambiguous lookup was not invalidated!" (publishDeclGroup certUniq [])
  expectRight "qualified uniqSym falsely invalidated" (publishDeclGroup certUniqQual [])
  expectRight "sibling certKeep2 falsely invalidated by ambiguity" (publishDeclGroup certKeep2 [])
  ([], certGhost) <- withReadCert (\d => lookupCtxtName nmGhostClaim d.gamma) | _ => coreLift (die "FAIL(resident): expected [] for ghostClaim")
  _ <- resolveName nmGhostClaim
  expectRight "claimed-but-undefined ghost slot falsely invalidated ReadNameSet []" (publishDeclGroup certGhost [])

crossHintChecks : IO ()
crossHintChecks = runFresh $ do
  let modNS = nsOf [!(intern "ReadTest")]
      isNotResolved : ObservedHint -> Bool
      isNotResolved (MkObservedHint (Resolved _) _ _ _) = False
      isNotResolved _ = True
  nmKeep2 <- mkQual modNS "keepCut1"
  nmHintTgt2 <- mkQual modNS "HintTgt2"
  nmHintOrder <- mkQual modNS "HintOrder"
  nmOpenH <- mkQual modNS "openH"
  nmLocalH <- mkQual modNS "localH"
  _ <- addDef nmKeep2 (mkValDef Public nmKeep2)
  (_, certKeep2) <- withReadCert (\d => lookupCtxtExact nmKeep2 d.gamma)
  _ <- addDef nmOpenH (mkValDef Public nmOpenH)
  _ <- addDef nmLocalH (mkValDef Public nmLocalH)
  addHintFor EmptyFC nmHintTgt2 nmOpenH True False
  update Ctxt { gamma->hidden $= Names.insert nmOpenH () }
  (_, certHiddenH) <- withReadCert (\defsH => queryTypeHints defsH nmHintTgt2)
  update Ctxt { gamma->hidden $= Names.delete nmOpenH }
  expectLeft "unhidden %hint (negative->positive) was not invalidated!" (publishDeclGroup certHiddenH [])
  addHintFor EmptyFC nmHintOrder nmOpenH True False
  addHintFor EmptyFC nmHintOrder nmLocalH True False
  (_, certOrderH) <- withReadCert (\defsH => queryTypeHints defsH nmHintOrder)
  defsOrd <- get Ctxt
  update Ctxt { typeHints $= Names.insert nmHintOrder (maybe [] reverse (Names.lookup nmHintOrder defsOrd.typeHints)) }
  expectLeft "reordered %hint list was not invalidated!" (publishDeclGroup certOrderH [])
  (_, certPortableH) <- withReadCert (\defsH => ignore (queryTypeHints defsH nmHintTgt2) *> ignore (queryAutoHints defsH) *> ignore (queryOpenHints defsH) *> queryLocalHints defsH)
  expectReads "ObservedHint leaked process-local Resolved Int!" certPortableH
    (\case { [ReadTypeHints _ ths, ReadAutoHints ahs, ReadOpenHints ohs, ReadLocalHints lhs] => all isNotResolved (ths ++ ahs ++ ohs ++ lhs); _ => False })
  (_, certOpenOnly) <- withReadCert (\defsH => queryOpenHints defsH)
  (_, certLocalOnly) <- withReadCert (\defsH => queryLocalHints defsH)
  update Ctxt { openHints $= Names.insert nmOpenH () }
  expectLeft "ReadOpenHints did not invalidate!" (publishDeclGroup certOpenOnly [])
  expectRight "ReadLocalHints falsely invalidated by openHints" (publishDeclGroup certLocalOnly [])
  update Ctxt { localHints $= Names.insert nmLocalH () }
  expectLeft "ReadLocalHints did not invalidate!" (publishDeclGroup certLocalOnly [])
  expectRight "sibling certKeep2 falsely invalidated by hint updates" (publishDeclGroup certKeep2 [])

crossDischargeChecks : IO ()
crossDischargeChecks = runFresh $ do
  n <- intern "discharge"
  (i, ty) <- newMeta EmptyFC top Env.empty (MN n 0) (TType EmptyFC (MN n 9)) (Hole 0 Inference) True
  (j, val) <- newMeta EmptyFC top Env.empty (MN n 1) ty (Hole 0 Inference) True
  (Nothing, ex) <- withReadCert (\d => lookupCtxtExactWith ReturnsReducing (Resolved i) d.gamma) | _ => coreLift (die "FAIL(resident): open type hole reduced")
  (Just _, hit) <- withReadCert (\d => lookupCtxtExact (Resolved i) d.gamma) | _ => coreLift (die "FAIL(resident): missing open type hole")
  Admitted ticket <- admitSolution Env.empty val (PrimVal EmptyFC (I 9)) | Rejected msg => coreLift (die ("FAIL(resident): type obligation refused " ++ msg))
  let revs = \d => (slotRevision i d, slotRevision j d)
  before <- revs . gamma <$> get Ctxt
  ep <- currentEpoch
  expectLeft "caller exclusion survived discharge" (commitTicketGroup (Just ex) [ticket])
  after <- revs . gamma <$> get Ctxt
  coreReq (before == after && ep == !(currentEpoch)) "rejected discharge mutated a revision or epoch"
  _ <- addDef (MN n 2) (mkDummyDef (MN n 2))
  expectRight "unrelated write blocked discharge" (commitTicketGroup Nothing [ticket])
  done <- get Ctxt
  expectLeft "stale type hit accepted" (validateReadCert done hit)
  expectLeft "stale type exclusion accepted" (validateReadCert done ex)
  expectLeft "spent ticket accepted" (commitTicketGroup Nothing [ticket])

crossScopeChecks : IO ()
crossScopeChecks = runFresh $ do
  let modNS = nsOf [!(intern "ReadTest")]
  nmNonRed <- mkQual modNS "nonRedDef"
  nmMissRed <- mkQual modNS "missUnderRed"
  nmUnimp <- mkQual modNS "unimpProbe"
  _ <- addDef nmNonRed (mkValDef Public nmNonRed)
  (Nothing, certExcl) <- withReadCert (\d => lookupCtxtExactWith ReturnsReducing nmNonRed d.gamma) | _ => coreLift (die "FAIL(resident): expected Nothing under ReturnsReducing for non-reducing def")
  expectReads "expected [ReadDefExcluded]" certExcl (\case { [ReadDefExcluded ReturnsReducing _ _ _ _ _] => True; _ => False })
  (Nothing, certMissRed) <- withReadCert (\d => lookupCtxtExactWith ReturnsReducing nmMissRed d.gamma) | _ => coreLift (die "FAIL(resident): expected Nothing for missUnderRed")
  _ <- addDef nmMissRed (mkValDef Public nmMissRed)
  defsRed <- get Ctxt
  expectLeft "ReadDefMiss survived under ReturnsReducing!" (validateReadCert ({ gamma->lookupReturns := ReturnsReducing } defsRed) certMissRed)
  _ <- addDef nmNonRed (newDef EmptyFC nmNonRed top [] tyNat (specified Public) (PMDef (MkPMDefInfo NotHole True) [] (LiveBody (STerm 0 (PrimVal EmptyFC (I 1))) [])))
  expectLeft "ReadDefExcluded survived alwaysReduce:=True!" (publishDeclGroup certExcl [])
  savedU <- branch
  recordReachedVerdict nmUnimp IsTerminating
  coreReq (unimportedRevision nmUnimp (gamma !(get Ctxt)) /= 0) "recordReachedVerdict did not bump unimportedRevision!"
  put Ctxt savedU
  coreReq (unimportedRevision nmUnimp (gamma !(get Ctxt)) == 0) "rollback leaked unimportedRevision!"
  Left _ <- breakpoint (Core.TTC.decodeFrozenEntry TracerOff (Decoded (Left (mkValDef Public nmNonRed)))) | Right _ => coreLift (die "FAIL(resident): decodeFrozenEntry accepted mutable Decoded entry!")
  pure ()

crossUtf8Checks : IO ()
crossUtf8Checks = runCore $ do
  let readRaw : List Bits8 -> Core (Either Error String)
      readRaw bs = do
        let len : Int = cast (length bs)
        wcur <- initBinaryS (len + 16)
        putCompactInt {b = wcur} len
        writeFixed wcur len (\buf, loc => Prelude.traverse_ (\(i, v) => setBits8 buf (loc + cast i) v) (zip [0 .. length bs] bs))
        rcur <- openBinary ({ loc := 0 } !(freezeBinary wcur))
        breakpoint (getText {b = rcur})
      reject : String -> List Bits8 -> Core ()
      reject label bs = do
        Left _ <- readRaw bs | Right _ => coreLift (die ("FAIL(resident): getText accepted invalid UTF-8 (" ++ label ++ ")"))
        pure ()
  reject "0xFF" [0xFF]
  reject "overlong" [0xC0, 0xAF]
  reject "surrogate" [0xED, 0xA0, 0x80]
  reject "truncated" [0xC2]
  reject "above-U+10FFFF" [0xF4, 0x90, 0x80, 0x80]
  reject "swar-trailing-0xFF" (replicate 10 0x61 ++ [0xFF])
  reject "swar-embedded-surrogate" (replicate 9 0x61 ++ [0xED, 0xA0, 0x80] ++ replicate 9 0x62)
  Right s <- readRaw [0x6F, 0x6B, 0x2D, 0xCE, 0xBB, 0xE2, 0x86, 0x92, 0xF0, 0x9F, 0x98, 0x80] | Left _ => coreLift (die "FAIL(resident): getText rejected valid 1/2/3/4-byte UTF-8")
  coreReq (stringByteLength s == 12) "getText returned wrong byte length for valid UTF-8"
  Right longOk <- readRaw (replicate 300 0x61) | Left _ => coreLift (die "FAIL(resident): getText rejected 300-byte ASCII across SWAR chunks")
  coreReq (stringByteLength longOk == 300) "getText returned wrong byte length for 300-byte ASCII"

crossChecks : IO ()
crossChecks = do
  crossCycleChecks
  crossReadSetChecks
  crossWorldCertChecks
  crossRollbackChecks
  crossVisibilityChecks
  crossHintChecks
  crossScopeChecks
  crossDischargeChecks
  crossUtf8Checks

openTestView : String -> List (String, String) -> Maybe String -> List PackageDir ->
               TrustScope -> List (String, Maybe String) -> Bits64 -> IO (ResidentService, Bits64)
openTestView dir files mPref pkgs sc roots tok = do
  ignore (createDir dir)
  traverse_ (\(rel, body) => writeStr (dir ++ "/" ++ rel) body) files
  (svc, _, v) <- openProjView (MkResidentLimits 4 8 16 16777216 16 16 65536) dir mPref pkgs sc roots tok
  pure (svc, v)

testPacketABC : String -> String -> TrustScope -> IO ()
testPacketABC workDir pkgRoot scopeTotal = do
  let pktDir = workDir ++ "/pkt_abc"
      writePktA = \rhs => writeStr (pktDir ++ "/PacketA.idr") (unlines
        ["module PacketA", "private", "privHelper : Nat -> Nat", "privHelper n = n",
         "export", "hiddenElim : Nat -> Nat", "hiddenElim x = privHelper x",
         "public export", "elim : Nat -> Nat", "elim x = " ++ rhs])
      writePktC = \rhs => writeStr (pktDir ++ "/PacketC.idr") (unlines
        ["module PacketC", "import PacketB", "public export", "checkC : applyB 42 = " ++ rhs, "checkC = Refl"])
      complete = \fresh, reused, r => r.coverage == CovComplete && elabOf r == fresh && reusedOf r == reused
  (svcPkt, vPkt) <- openTestView pktDir
    [("PacketB.idr", unlines ["module PacketB", "import public PacketA", "public export", "applyB : Nat -> Nat", "applyB x = elim x"])
    ,("UnaffectedSibling.idr", unlines ["module UnaffectedSibling", "public export", "sibVal : Nat", "sibVal = 99"])]
    (Just pkgRoot) [] scopeTotal
    [("PacketC", Just (pktDir ++ "/PacketC.idr")), ("UnaffectedSibling", Just (pktDir ++ "/UnaffectedSibling.idr"))] 7001
  writePktA "x"
  writePktC "42"
  pktCold <- resAwait svcPkt vPkt 0
  require (complete 4 0 pktCold) "Packet A->B->C cold check"
  pktWarm <- resChk svcPkt vPkt Nothing
  require (complete 0 4 pktWarm && pktWarm.snapshot == pktCold.snapshot) "Packet A->B->C warm check"
  writePktA "2"
  pktFail <- resAwait svcPkt vPkt 0
  require (pktFail.coverage == CovExpandedIncompleteGraph && pktFail.snapshot /= pktCold.snapshot) "Packet A equation change must invalidate B->C"
  writePktC "2"
  pktFix <- resAwait svcPkt vPkt 0
  require (complete 1 3 pktFix) "Packet C repair must reuse checked A, B and UnaffectedSibling"
  writePktA "3"
  writePktC "3"
  pktMod <- resAwait svcPkt vPkt 0
  require (complete 3 1 pktMod) "Packet A->B->C update must reuse UnaffectedSibling"
  writePktA "x"
  writePktC "42"
  pktRoll <- resAwait svcPkt vPkt 0
  require (complete 0 4 pktRoll && pktRoll.snapshot == pktCold.snapshot) "Packet A->B->C rollback must match cold snapshot with full reuse"
  ignore (relView svcPkt vPkt 7001)

testShadowedLocalEdit : String -> String -> TrustScope -> IO ()
testShadowedLocalEdit workDir deepPkg scopeNoPrel = do
  let shDir = workDir ++ "/shadow_edit"
  (svcSh, vSh) <- openTestView shDir
    [("Seq.idr", unlines ["module Seq", "public export", "data V = A"])
    ,("Client.idr", unlines ["module Client", "import Obs", "public export", "useObs : V", "useObs = obsVal"])]
    Nothing [MkPackageDir "dep" Nothing deepPkg] scopeNoPrel [("Client", Just (shDir ++ "/Client.idr"))] 7002
  shFail1 <- resAwait svcSh vSh 0
  writeStr (shDir ++ "/Seq.idr") (unlines ["module Seq", "public export", "data V = A | B"])
  shFail2 <- resAwait svcSh vSh 0
  require (shFail1.coverage == CovExpandedIncompleteGraph && shFail2.coverage == CovExpandedIncompleteGraph
           && shFail1.snapshot /= shFail2.snapshot) "ShadowedLocal content edit reused stale failure!"
  ignore (removeFile (shDir ++ "/Seq.idr"))
  shRec <- resAwait svcSh vSh 0
  require (shRec.coverage == CovComplete) "ShadowedLocal recovery failed after removing shadowing file"
  ignore (relView svcSh vSh 7002)

testWarnCache : String -> IO ()
testWarnCache workDir = do
  let warnCacheDir = workDir ++ "/warn_cache"
  ignore (createDir warnCacheDir)
  writeStr (warnCacheDir ++ "/WarnMod.idr")
    (unlines ["module WarnMod", "public export", "data N = O | K N", "export", "f : N -> N", "f O = O", "f (K k) = k", "f n = n"])
  runCore $ do
    wcRef <- coreLift (newIORef (the (Maybe CachedImage) Nothing))
    let wcHooks = MkMemoryCacheHooks (\_, _ => coreLift (readIORef wcRef)) (\_, _, img => coreLift (writeIORef wcRef (Just img)))
        runWC : Bool -> Core (CheckedSnapshot CheckedWorld)
        runWC wantW = do
          c <- newRef Ctxt !initDefs
          s <- newRef Syn initSyntax
          o <- newRef ROpts (Idris.REPL.Opts.defaultOpts NoneLvl)
          home <- getWorkingDir
          let inside = do
                setWorkingDir warnCacheDir
                updateSession ({ noprelude := True })
                mWarn <- nsAsModuleIdent . nsOf . pure <$> intern "WarnMod"
                checkSnapshot (emptySnapshot Nothing) PublishSessionOnly (MkObservableNeeds Nothing False wantW)
                              wcHooks (Just mWarn) [(mWarn, Just (warnCacheDir ++ "/WarnMod.idr"))]
          res <- catch inside (\err => setWorkingDir home *> throw err)
          setWorkingDir home *> pure res
    r0 <- runWC False
    r1 <- runWC True
    let deniedW = any (\case { (_, DeniedWarningsNeeded HitMemory) => True; _ => False }) r1.stats.deniedReuse
    coreReq (r0.stats.modulesElaborated == 1 && deniedW && length r1.warnings == 1 && r1.stats.modulesElaborated == 1)
            "CachedImage without warnings must be denied under needWarnings=True"
    r2 <- runWC True
    coreReq (r2.stats.modulesReusedMem == 1 && r2.stats.modulesElaborated == 0 && length r2.warnings == 1)
            "CachedImage with warnings must replay warning on HitMemory"

testExplicitPathRoot : String -> String -> TrustScope -> IO ()
testExplicitPathRoot workDir pkgRoot scopeTotal = do
  let extWork = workDir ++ "/ext_work"
      extSrc = workDir ++ "/ext_src"
      extFile = extSrc ++ "/ExtRoot.idr"
  ignore (createDir extSrc)
  writeStr extFile (unlines ["module ExtRoot", "public export", "extVal : Nat", "extVal = 7"])
  (svcExt, vExt) <- openTestView extWork [] (Just pkgRoot) [] scopeTotal [("ExtRoot", Just extFile)] 7004
  extCold <- resAwait svcExt vExt 0
  require (extCold.coverage == CovComplete) "explicit-path root outside workDir must commit CovComplete"
  extWarm <- resAwait svcExt vExt 0
  require (extWarm.coverage == CovComplete && extWarm.snapshot == extCold.snapshot && elabOf extWarm == 0)
          "explicit-path root warm await must reuse"
  writeStr extFile (unlines ["module ExtRoot", "public export", "extVal : Nat", "extVal = 8"])
  extEdit <- resAwait svcExt vExt 0
  require (extEdit.coverage == CovComplete && extEdit.snapshot /= extCold.snapshot) "explicit-path root edit outside workDir must invalidate"
  ignore (relView svcExt vExt 7004)

testCompetingExtensions : String -> String -> TrustScope -> IO ()
testCompetingExtensions workDir pkgRoot scopeTotal = do
  let compDir = workDir ++ "/comp_ext"
      aBody = ["module A", "public export", "a : Nat", "a = 1"]
      aMdSrc = unlines (["# doc", "```idris"] ++ aBody ++ ["```"])
  (svc, v) <- openTestView compDir
    [("A.idr", unlines aBody), ("A.md", aMdSrc)
    ,("Main.idr", unlines ["module Main", "import A", "public export", "ok : A.a = 1", "ok = Refl"])]
    (Just pkgRoot) [] scopeTotal [("Main", Just (compDir ++ "/Main.idr"))] 7005
  amb <- resAwait svc v 0
  let mentionsAll = any (\d => isInfixOf "A.md" d.message && isInfixOf "A.idr" d.message && isInfixOf "Main" d.message) (fst amb.payload).active
  require (amb.coverage == CovExpandedIncompleteGraph && mentionsAll) "competing A.md + A.idr must fail naming A.md, A.idr, and importer Main"
  ignore (removeFile (compDir ++ "/A.md"))
  onlyIdr <- resAwait svc v 0
  require (onlyIdr.coverage == CovComplete) "removing competing A.md must recover immediately"
  ignore (removeFile (compDir ++ "/A.idr"))
  writeStr (compDir ++ "/A.md") aMdSrc
  onlyMd <- resAwait svc v 0
  require (onlyMd.coverage == CovComplete) "single literate A.md must elaborate cleanly"
  ignore (relView svc v 7005)

testSiblingCancelAndPrivateHint : String -> String -> TrustScope -> IO ()
testSiblingCancelAndPrivateHint workDir pkgRoot scopeTotal = do
  let hintDir = workDir ++ "/priv_hint"
      provFile = hintDir ++ "/Provider.idr"
      provSrc = \n => unlines
        ["module Provider", "import public HintDef", "private", "%hint",
         "hPriv : Box Nat " ++ n, "hPriv = MkBox", "public export", "answer : Nat", "answer = pick"]
  (svc, v) <- openTestView hintDir
    [("HintDef.idr", unlines ["module HintDef", "public export", "data Box : (k : Type) -> Nat -> Type where",
                              "  [noHints, search k]", "  MkBox : Box Nat n",
                              "public export", "pick : {n : Nat} -> {auto b : Box Nat n} -> Nat", "pick {n} = n"])
    ,("Provider.idr", provSrc "1")
    ,("Dep.idr", unlines ["module Dep", "import Provider", "public export", "ok : Provider.answer = 1", "ok = Refl"])
    ,("Sibling.idr", unlines ["module Sibling", "import HintDef", "public export", "sib : Nat", "sib = 9"])]
    (Just pkgRoot) [] scopeTotal
    [("Sibling", Just (hintDir ++ "/Sibling.idr")), ("Dep", Just (hintDir ++ "/Dep.idr"))] 7006
  (w1, _) <- regW svc v
  (w2, _) <- regW svc v
  p1 <- resPrep svc v (Just w1)
  ignore (cancView svc v w2)
  chk2 <- resChk svc v (Just w2)
  require (chk2.coverage == CovCancelled) "sibling cancel while w1 is in flight"
  comm1 <- resComm svc (pendingEpoch p1) p1
  cnt1 <- waiterCounts svc
  require (comm1.coverage == CovComplete && elabOf comm1 == 4 && cnt1 == (0, 0, 0))
          ("private hint cold check after sibling cancel: " ++ show (comm1.coverage, elabOf comm1, cnt1))
  (w3, _) <- regW svc v
  (w4, _) <- regW svc v
  p3 <- resPrep svc v (Just w3)
  ignore (cancView svc v w4)
  comm3 <- resComm svc (pendingEpoch p3) p3
  chk4 <- resChk svc v (Just w4)
  cnt4 <- waiterCounts svc
  require (comm3.coverage == CovComplete && chk4.coverage == CovCancelled && cnt4 == (0, 0, 0))
          ("sibling cancel must survive same-generation warm commit: " ++ show (comm3.coverage, chk4.coverage, cnt4))
  writeStr provFile (provSrc "2")
  failH <- resAwait svc v 0
  let activeH = (fst failH.payload).active
      depOnly = not (null activeH) && all (\d => d.moduleIdent == "Dep") activeH
  require (failH.coverage == CovExpandedIncompleteGraph && depOnly)
          ("changed private %hint must fail in Dep: " ++ show (failH.coverage, map (\d => (d.moduleIdent, d.message)) activeH))
  writeStr provFile (provSrc "1")
  recH <- resAwait svc v 0
  require (recH.coverage == CovComplete && reusedOf recH >= 2) "restored private %hint must recover and reuse HintDef/Sibling"
  ignore (relView svc v 7006)

testOldDeliveryUnderPendingEdit : String -> String -> TrustScope -> IO ()
testOldDeliveryUnderPendingEdit workDir pkgRoot scopeTotal = do
  let delDir = workDir ++ "/old_deliv_del"
  (svc1, v1) <- openTestView delDir
    [("ModA.idr", unlines ["module ModA", "public export", "a : Nat", "a = 1"])
    ,("Main.idr", unlines ["module Main", "import ModA", "public export", "ok : ModA.a = 1", "ok = Refl"])]
    (Just pkgRoot) [] scopeTotal [("Main", Just (delDir ++ "/Main.idr"))] 7007
  r0 <- resAwait svc1 v1 0
  require (r0.coverage == CovComplete && r0.revision == 0) "old delivery delete setup"
  sub1 <- subView svc1 v1
  ignore (editView svc1 v1 7007 [EditDelete "ModA"])
  (w1, _) <- regW svc1 v1
  p1Check <- resPrep svc1 v1 (Just w1)
  old0 <- resAwait svc1 v1 0
  require (old0.revision == 0 && old0.snapshot == r0.snapshot && old0.coverage == CovComplete
           && elabOf old0 == 0 && (fst old0.payload).active == (fst r0.payload).active
           && isNil !(pollSubscription svc1 v1 sub1)) "awaitRevision 0 under pending EditDelete must preserve r0 delivery silently"
  require (!(waiterCounts svc1) == (1, 1, 0)) "awaitRevision 0 under pending EditDelete must not drop in-flight waiter w1"
  comm1 <- resComm svc1 (pendingEpoch p1Check) p1Check
  require (comm1.coverage == CovExpandedIncompleteGraph && comm1.revision == 1 && !(waiterCounts svc1) == (0, 0, 0))
          "in-flight waiter w1 must commit r1 (not CovStaleFenced) after awaitRevision 0"
  ignore (editView svc1 v1 7007 [EditPut "ModA" (delDir ++ "/ModA.idr") (unlines ["module ModA", "public export", "a : Nat", "a = 1"])])
  (wF, _) <- regW svc1 v1
  (wQ, _) <- regW svc1 v1
  pF <- resPrep svc1 v1 (Just wF)
  ignore (cancView svc1 v1 wF)
  commQ <- resChk svc1 v1 (Just wQ)
  commF <- resComm svc1 (pendingEpoch pF) pF
  require (commQ.coverage == CovComplete && commF.coverage == CovStaleFenced && !(waiterCounts svc1) == (0, 0, 0))
          "changed=True commit must clear cancelledWaiters with zero leak and fence late pF"
  ignore (relView svc1 v1 7007)
  let ovDir = workDir ++ "/old_deliv_ov"
  (svc2, v2) <- openTestView ovDir
    [("Client.idr", unlines ["module Client", "import ModB", "public export", "ok : ModB.b = 2", "ok = Refl"])]
    (Just pkgRoot) [] scopeTotal [("Client", Just (ovDir ++ "/Client.idr"))] 7008
  r0Opp <- resAwait svc2 v2 0
  require (r0Opp.coverage == CovExpandedIncompleteGraph && r0Opp.revision == 0) "old delivery absent-to-overlay setup"
  ignore (editView svc2 v2 7008 [EditPut "ModB" (ovDir ++ "/ModB.idr") (unlines ["module ModB", "public export", "b : Nat", "b = 2"])])
  (w2, _) <- regW svc2 v2
  oldOpp <- resAwait svc2 v2 0
  require (oldOpp.revision == 0 && oldOpp.snapshot == r0Opp.snapshot && oldOpp.coverage == CovExpandedIncompleteGraph && elabOf oldOpp == 0)
          "awaitRevision 0 under pending EditPut overlay must preserve r0 delivery"
  require (!(waiterCounts svc2) == (1, 1, 0)) "awaitRevision 0 under pending EditPut overlay must not drop live waiter w2"
  chk2 <- resChk svc2 v2 (Just w2)
  require (chk2.coverage == CovComplete && chk2.revision == 1 && !(waiterCounts svc2) == (0, 0, 0))
          "live waiter w2 must still complete r1 after awaitRevision 0"
  ignore (relView svc2 v2 7008)

main : IO ()
main = do
  resolution
  [_, workDir, pkgRoot] <- getArgs | _ => die "FAIL(resident): expected a work directory and a package prefix"
  let srcPath = \m => workDir ++ "/" ++ m ++ ".idr"
  writeStr (srcPath "Shared") (unlines ["module Shared", "public export", "base : Nat", "base = 10"])
  writeStr (srcPath "ModA") (modSrc "ModA" "valA" "base + 1")
  writeStr (srcPath "ModB") (modSrc "ModB" "valB" "base + 2")
  writeStr (srcPath "Main") (mainSrc 23)
  let scopeTotal = MkTrustScope ttcVersion Total False False False True Nothing
      scopeCov   = MkTrustScope ttcVersion CoveringOnly False False False True Nothing
      openProj = \s, sc => ok (projectOpen s workDir Nothing (Just pkgRoot) [] sc [("Main", Just (srcPath "Main"))])
  ownWarning workDir
  svc <- newResidentService (MkResidentLimits 4 8 64 16777216 32 16 65536)

  -- 1. project-open & view-open (A, B, and A+B)
  pEnv <- openProj svc scopeTotal
  require (pEnv.project == pEnv.payload && pEnv.action == ActProjectOpen && pEnv.coverage == CovComplete) "projectOpen envelope"
  let pid = pEnv.payload
  vAEnv <- ok (viewOpen svc pid 1001)
  vidB <- openV svc pid 1002
  vidAB <- openV svc pid 1003
  let vidA = vAEnv.payload
      editA = editView svc vidA 1001
      editB = editView svc vidB 1002

  -- 2. Exclusive mutable owner enforcement & bounded wire frame guard
  expectErr "non-owner applyBatch" isNotOwner (applyBatch svc vidA 9999 [EditPut "ModA" (srcPath "ModA") "module ModA\n"])
  expectErr "non-owner release" isNotOwner (release svc vidA 9999)
  Left (ErrWireFrameTooLarge _ _) <- pure (admitWireFrame (MkResidentLimits 1 1 1 1 1 1 8) "0123456789")
    | _ => die "FAIL: expected ErrWireFrameTooLarge"

  -- 3. Subscribe to view A, check clean base snapshot, then introduce & clear an error
  subA <- subView svc vidA
  require (isNil !(pollSubscription svc vidA 999999)) "unknown subscriber poll should return empty list"
  chkA0 <- resAwait svc vidA 0
  let (delta0, _) = chkA0.payload
  require (chkA0.action == ActAwaitRevision && chkA0.coverage == CovComplete && chkA0.revision == 0
           && chkA0.snapshot == vAEnv.snapshot && null delta0.added && null delta0.active && elabOf chkA0 == 4)
          ("initial view A awaitRevision 0: elab=" ++ show (elabOf chkA0))
  hitA0 <- resAwait svc vidA 0
  require (hitA0.revision == 0 && hitA0.snapshot == vAEnv.snapshot && elabOf hitA0 == 0) "awaitRevision 0 cache hit"
  chkB0 <- resChk svc vidB Nothing
  require (reusedOf chkB0 == 4 && elabOf chkB0 == 0) "view B mem reuse"
  ignore (editB [EditDelete "ModA"])
  chkBDel <- resChk svc vidB Nothing
  require (chkBDel.coverage == CovExpandedIncompleteGraph && not (isNil (fst chkBDel.payload).added)) "EditDelete tombstone should fail check"
  ignore (editB [EditPut "ModA" (srcPath "ModA") (modSrc "ModA" "valA" "base + 1")])
  chkBRest <- resChk svc vidB Nothing
  require (chkBRest.coverage == CovComplete && not (isNil (fst chkBRest.payload).cleared) && isNil (fst chkBRest.payload).active) "EditPut restore"
  rA1 <- editA [EditPut "ModA" (srcPath "ModA") (modSrc "ModA" "valA" "base + 10")]
  pairA0 <- resAwait svc vidA 0
  require (pairA0.revision == 0 && pairA0.snapshot == vAEnv.snapshot && pairA0.snapshot /= rA1.snapshot) "awaitRevision 0 leaked rev 1 snap"
  chkA1 <- resChk svc vidA Nothing
  let (delta1, _) = chkA1.payload
  require (not (null delta1.added) && all (\d => d.range.convention == coordConventionV1) delta1.added) "added diag coordConventionV1"
  covA1 <- resAwait svc vidA 1
  require (covA1.coverage == CovExpandedIncompleteGraph && covA1.snapshot == rA1.snapshot) "awaitRevision 1 incomplete-graph coverage"
  affInc <- ok (affectedModules svc vidA ["Shared"])
  require (affInc.coverage == CovExpandedIncompleteGraph) "incomplete graph must report CovExpandedIncompleteGraph"
  rA2 <- editA [EditPut "Main" (srcPath "Main") (mainSrc 32)]
  chkA2 <- resAwait svc vidA rA2.revision
  let (delta2, _) = chkA2.payload
  require (null delta2.added && not (null delta2.cleared) && null delta2.active && reusedOf chkA2 >= 2) "cleared diag + mem reuse"
  subEvs <- pollSubscription svc vidA subA
  midRet <- retainedStats svc
  require (length subEvs == 3 && midRet.subscriberEvents == 0) ("subscriber events=" ++ show (length subEvs))
  affComp <- ok (affectedModules svc vidA ["ModB"])
  require (affComp.coverage == CovPartialAffected && elem "ModB" affComp.payload && elem "Main" affComp.payload && not (elem "Shared" affComp.payload))
          "complete graph affected-modules mismatch"

  -- 4. Reverse completion order, stale apply r2 before r1, wrong-epoch & stale-generation fencing
  logEntries <- exportReplayLog svc
  pStaleA <- resPrep svc vidA Nothing
  Left (ErrStaleEpoch _ _) <- runCore (commitCheck svc (pendingEpoch pStaleA + 999) pStaleA) | _ => die "FAIL: expected ErrStaleEpoch"
  rA3 <- editA [EditPut "ModB" (srcPath "ModB") (modSrc "ModB" "valB" "base + 3")]
  fenced <- resComm svc (pendingEpoch pStaleA) pStaleA
  require (fenced.coverage == CovStaleFenced && fenced.revision == rA3.revision
           && fenced.snapshot == rA3.snapshot && isNil !(pollSubscription svc vidA subA)) "reverse completion order was not fenced!"
  vUnch <- openV svc pid 1004
  subU <- subView svc vUnch
  ignore (editView svc vUnch 1004 [EditPut "ModB" (srcPath "ModB") (modSrc "ModB" "valB" "base + 3")])
  pU1 <- resPrep svc vUnch Nothing
  rU2 <- editView svc vUnch 1004 [EditPut "ModB" (srcPath "ModB") (modSrc "ModB" "valB" "base + 2")]
  fR1 <- resComm svc (pendingEpoch pU1) pU1
  require (fR1.coverage == CovStaleFenced && fR1.revision == rU2.revision && isNil !(pollSubscription svc vUnch subU)) "apply r2 before r1 fenced"
  chkU2 <- resAwait svc vUnch rU2.revision
  require (chkU2.coverage == CovComplete && chkU2.revision == rU2.revision && chkU2.snapshot == rU2.snapshot) "await r2 after fenced r1"
  ignore (relView svc vUnch 1004)

  -- 5. Shared in-flight work, waiter authorization, per-call reclamation & bounded cancel history
  let same = [EditPut "ModA" (srcPath "ModA") (modSrc "ModA" "valA" "base + 1"),
              EditPut "ModB" (srcPath "ModB") (modSrc "ModB" "valB" "base + 2"), EditPut "Main" (srcPath "Main") (mainSrc 23)]
  oldKey <- ok (snapshotCacheKey svc vidA)
  traverse_ (\edit => edit same) [editA, editB]
  sharedKey <- ok (snapshotCacheKey svc vidB)
  expectErr "unknown view registerWaiter" isUnknownView (registerWaiter svc 999999 sharedKey)
  expectErr "wrong trustScope registerWaiter" isInvalidWaiter (registerWaiter svc vidA (MkCacheKey scopeCov "Main" sharedKey.buildKey))
  for_ [1..33] $ \_ => expectErr "obsolete key admitted" isInvalidWaiter (registerWaiter svc vidA oldKey)
  require (!(waiterCounts svc) == (0, 0, 0)) "refused requests consumed credits"
  (w1, j1) <- ok (registerWaiter svc vidA sharedKey)
  (w2, j2) <- ok (registerWaiter svc vidB sharedKey)
  require (not j1 && j2) "expected second waiter to join shared in-flight work"
  expectErr "foreign live waiter in snapshotCheck" isNotOwner (runCore (snapshotCheck svc vidA (Just w2)))
  expectBadW "unknown future waiter in snapshotCheck" (snapshotCheck svc vidA (Just 999999))
  require (isNil !(pollSubscription svc vidA subA)) "invalid waiters must not emit subscriber events"
  expectErr "cross-view cancel" isNotOwner (cancel svc vidA w2)
  require (not !(cancView svc vidA w1) && not !(cancView svc vidA w1)) "cancelling A while B waits must NOT stop shared work"
  chkCanc <- resChk svc vidA (Just w1)
  require (chkCanc.coverage == CovCancelled && elabOf chkCanc == 0 && reusedOf chkCanc == 0) "CovCancelled"
  expectBadW "duplicate cancelled waiter after consumption" (snapshotCheck svc vidA (Just w1))
  require (!(cancView svc vidB w2) && not !(cancView svc vidB w2)) "cancelling last waiter must stop work once and return False on repeat"
  cFut <- cancView svc vidB (w2 + 1)
  (wNext, _) <- regW svc vidB
  chkNext <- resChk svc vidB (Just wNext)
  require (not cFut && wNext == w2 + 1 && chkNext.coverage == CovComplete) "next waiter ID non-poisoning"
  require ((!(retainedStats svc)).activeWaiters == 0) "per-call CovComplete must reclaim waiter immediately"
  expectBadW "completed waiter rejected on delayed duplicate" (snapshotCheck svc vidB (Just wNext))
  (wSurv, _) <- regW svc vidB
  ignore (editB [EditDelete "ModA"])
  require ((!(retainedStats svc)).activeWaiters == 0) "applyBatch must detach superseded waiters"
  expectBadW "waiter surviving view edit" (snapshotCheck svc vidB (Just wSurv))
  (wFail, _) <- regW svc vidB
  chkBFail <- resChk svc vidB (Just wFail)
  require (chkBFail.coverage == CovExpandedIncompleteGraph && (!(retainedStats svc)).activeWaiters == 0) "CovExpandedIncompleteGraph reclaims waiter"
  expectBadW "failed-check waiter rejected on duplicate" (snapshotCheck svc vidB (Just wFail))
  ignore (editB [EditPut "ModA" (srcPath "ModA") (modSrc "ModA" "valA" "base + 1")])
  (svcQ, pQ, vQ) <- openProjView (MkResidentLimits 2 4 8 16777216 4 4 65536) workDir (Just pkgRoot) [] scopeTotal [("Main", Just (srcPath "Main"))] 4001
  keyQ <- ok (snapshotCacheKey svcQ vQ)
  (other, _, otherView) <- openProjView defaultResidentLimits workDir (Just pkgRoot) [] scopeTotal [("Main", Just (srcPath "Main"))] 4001
  otherWork <- resPrep other otherView Nothing
  subQ <- subView svcQ vQ
  (live, _) <- ok (registerWaiter svcQ vQ keyQ)
  pending <- resPrep svcQ vQ (Just live)
  require (otherView == vQ && pendingEpoch otherWork == pendingEpoch pending) "service identity control"
  Left (ErrForeignCheck _) <- runCore (commitCheck svcQ (pendingEpoch otherWork) otherWork) | _ => die "FAIL: cross-service publication"
  expectBadW "duplicate preparation" (prepareCheck svcQ vQ (Just live))
  ignore (cancView svcQ vQ live)
  loopIds <- traverse (\_ => do { (w, _) <- ok (registerWaiter svcQ vQ keyQ); ignore (cancView svcQ vQ w); pure w }) [1..10]
  (liveQ, inFlQ, cancQ) <- waiterCounts svcQ
  require (liveQ == 0 && inFlQ == 0 && cancQ == 4) ("bounded cancelled history=" ++ show cancQ)
  expectBadW "cancel eviction revived work" (commitCheck svcQ (pendingEpoch pending) pending)
  require (isNil !(pollSubscription svcQ vQ subQ)) "rejected publisher emitted an event"
  expectBadW "evicted old cancelled ID" (snapshotCheck svcQ vQ (Just (fromMaybe 0 (head' loopIds))))
  let lastQ = fromMaybe 0 (last' loopIds)
  chkLastQ <- resChk svcQ vQ (Just lastQ)
  require (chkLastQ.coverage == CovCancelled) "live retained cancellation must not be forgotten"
  expectBadW "consumed retained cancellation duplicate" (snapshotCheck svcQ vQ (Just lastQ))
  let start = \_ => do { (w, _) <- ok (registerWaiter svcQ vQ keyQ); p <- resPrep svcQ vQ (Just w); pure (w, p) }
  (w, p) <- start ()
  ignore (cancView svcQ vQ w)
  stopped <- resComm svcQ (pendingEpoch p) p
  require (stopped.coverage == CovCancelled) "in-flight cancellation"
  expectBadW "replayed cancelled preparation" (commitCheck svcQ (pendingEpoch p) p)
  (_, first) <- start ()
  (_, second) <- start ()
  winner <- resComm svcQ (pendingEpoch first) first
  sibling <- resComm svcQ (pendingEpoch second) second
  cntQ <- waiterCounts svcQ
  require (winner.coverage == CovComplete && sibling.coverage == CovStaleFenced && cntQ == (0, 0, 0))
          ("superseded preparation retained a queue credit: " ++ show (winner.coverage, sibling.coverage, cntQ))
  credits svcQ vQ keyQ
  ignore (relView svcQ vQ 4001)
  require (!(waiterCounts svcQ) == (0, 0, 0)) "release after exhaustion reclaims all waiters"
  vQ2 <- openV svcQ pQ 4002
  (wReopen, _) <- regW svcQ vQ2
  chkReopen <- resChk svcQ vQ2 (Just wReopen)
  require (chkReopen.coverage == CovComplete && !(waiterCounts svcQ) == (0, 0, 0)) "release/reopen waiter lifecycle"
  shifted <- editView svcQ vQ2 4002 [EditDelete "UnusedBeforeRoots"]
  shiftedHit <- resAwait svcQ vQ2 shifted.revision
  require (shiftedHit.coverage == CovComplete && reusedOf shiftedHit == 4) "unchanged dependency names failed to transfer to a new context"
  ignore (relView svcQ vQ2 4002)

  -- 6. Fair round-robin scheduling & explicit TrustScope isolation
  fvs <- traverse (\_ => nextFairView svc) [1..4]
  require (fvs == [Just vidA, Just vidB, Just vidAB, Just vidA]) "fair scheduling rotation failed"
  p2Env <- openProj svc scopeCov
  vCovEnv <- openV svc p2Env.payload 2001
  chkCov <- resChk svc vCovEnv Nothing
  require (reusedOf chkCov == 0 && elabOf chkCov == 4) "TrustScope mismatch reused cache!"

  -- 7. Bounded LRU eviction (`maxCachedModules = 1`), crash+replay, & subscriber overflow
  (svcTight, _, vt) <- openProjView (MkResidentLimits 2 4 1 16777216 16 2 65536) workDir (Just pkgRoot) [] scopeTotal [("Main", Just (srcPath "Main"))] 3001
  subT <- subView svcTight vt
  for_ (filter (\e => e.viewId == vidA) logEntries) $ \entry => ignore (editView svcTight vt 3001 entry.edits)
  chkReplay <- resChk svcTight vt Nothing
  tightRet <- retainedStats svcTight
  require (chkReplay.snapshot == chkA2.snapshot && isNil (fst chkReplay.payload).active && tightRet.evictions >= 3 && not (tightRet.cachedModules >= 2)) "replay/evict"
  ignore (resChk svcTight vt Nothing)
  ignore (editView svcTight vt 3001 [EditPut "ModB" (srcPath "ModB") (modSrc "ModB" "valB" "base + 7")])
  ignore (resChk svcTight vt Nothing)
  ignore (editView svcTight vt 3001 [EditPut "ModB" (srcPath "ModB") (modSrc "ModB" "valB" "base + 3")])
  pT3 <- resPrep svcTight vt Nothing
  rT3 <- resComm svcTight (pendingEpoch pT3) pT3
  rT4 <- editView svcTight vt 3001 [EditPut "ModB" (srcPath "ModB") (modSrc "ModB" "valB" "base + 2 + 0")]
  fT3 <- resComm svcTight (pendingEpoch pT3) pT3
  require (fT3.coverage == CovStaleFenced) "stale prepareCheck not fenced on tight view"
  ignore (resChk svcTight vt Nothing)
  [ovEv, nextEv] <- pollSubscription svcTight vt subT | evs => die ("FAIL(resident): overflow len=" ++ show (length evs))
  require (ovEv.coverage == CovRefusedCapacity && ovEv.revision == rT3.revision && ovEv.snapshot == rT3.snapshot
           && nextEv.coverage == CovComplete && nextEv.revision == rT4.revision && nextEv.snapshot == rT4.snapshot) "subscriber overflow"

  -- 8. In-place installed-prefix changes at depth > 16 & rollback
  let cDir = workDir ++ "/cproj"
      scopeNoPrel = MkTrustScope ttcVersion Total True False False True Nothing
      installVer = \vDir, dst => copyFile (vDir ++ "/Seq.ttc") (dst ++ "/Seq.ttc") *> copyFile (vDir ++ "/Obs.ttc") (dst ++ "/Obs.ttc")
  ignore (createDir cDir)
  deepPkg <- mkDirs (replicate 18 "d" ++ ["pkg"]) workDir
  deepTtc <- mkDirs [show ttcVersion] deepPkg
  v1Ttc <- buildPkgTtc (workDir ++ "/b1") "data V = A"
  v2Ttc <- buildPkgTtc (workDir ++ "/b2") "data V = A | B"
  installVer v1Ttc deepTtc
  let client = \rhs => writeStr (cDir ++ "/Client.idr") (unlines ["module Client", "import Obs", "public export", "useObs : V", "useObs = " ++ rhs])
  client "obsVal"
  (svcP, pP, vP) <- openProjView (MkResidentLimits 2 4 8 16777216 8 8 65536) cDir Nothing [MkPackageDir "dep" Nothing deepPkg] scopeNoPrel [("Client", Just (cDir ++ "/Client.idr"))] 5001
  Left (ErrFutureRevision 1 0) <- runCore (awaitRevision svcP vP 1) | _ => die "FAIL: answered a future revision"
  aw1 <- resAwait svcP vP 0
  aw1Hit <- resAwait svcP vP 0
  require (aw1.coverage == CovComplete && aw1Hit.snapshot == aw1.snapshot && elabOf aw1Hit == 0) "deep pkg await"
  subP <- subView svcP vP
  (wPre, _) <- regW svcP vP
  require ((!(retainedStats svcP)).activeWaiters == 1) "waiter registered before replacement"
  pPreAwait <- resPrep svcP vP Nothing
  installVer v2Ttc deepTtc
  expectBadW "unknown waiter" (snapshotCheck svcP vP (Just 999999))
  require ((!(retainedStats svcP)).activeWaiters == 1) "invalid caller detached the owner's waiter"
  fPreAwait <- resComm svcP (pendingEpoch pPreAwait) pPreAwait
  require (fPreAwait.coverage == CovStaleFenced && isNil !(pollSubscription svcP vP subP) && (!(retainedStats svcP)).activeWaiters == 0) "pre-await stale fenced"
  expectBadW "detached pre-await waiter rejected" (snapshotCheck svcP vP (Just wPre))
  ignore (regW svcP vP)
  aw2 <- resAwait svcP vP 0
  fPostAwait <- resComm svcP (pendingEpoch pPreAwait) pPreAwait
  require (aw2.coverage == CovComplete && aw2.snapshot /= aw1.snapshot && elabOf aw2 >= 1
           && reusedOf aw2 == 0 && (!(retainedStats svcP)).activeWaiters == 0 && fPostAwait.coverage == CovStaleFenced) "depth>16 replaced TTC"
  copyFile (v1Ttc ++ "/Obs.ttc") (deepTtc ++ "/Obs.ttc")
  awStale <- resAwait svcP vP 0
  require (awStale.coverage == CovExpandedIncompleteGraph && awStale.snapshot /= aw1.snapshot && not (isNil (fst awStale.payload).added)) "stale transitive TTC"
  ignore (removeFile (deepTtc ++ "/Obs.ttc"))
  awMiss1 <- resAwait svcP vP 0
  awMiss2 <- resAwait svcP vP 0
  require (awMiss1.coverage == CovExpandedIncompleteGraph && awMiss2.coverage == CovExpandedIncompleteGraph
           && awStale.snapshot /= awMiss1.snapshot && awMiss1.snapshot == awMiss2.snapshot) "missing TTC or aliased failures"
  ownMessage (fst awStale.payload) (fst awMiss1.payload)
  writeStr (deepTtc ++ "/Obs.ttc") "not an interface"
  malformed <- resAwait svcP vP 0
  require (malformed.coverage == CovExpandedIncompleteGraph && malformed.snapshot /= awMiss1.snapshot) "malformed installed interface confused with absent one"
  corruptWork <- resPrep svcP vP Nothing
  installVer v1Ttc deepTtc
  repaired <- resComm svcP (pendingEpoch corruptWork) corruptWork
  require (repaired.coverage == CovStaleFenced) "malformed package diagnostic outlived repair"
  awRoll <- resAwait svcP vP 0
  require (awRoll.coverage == CovComplete && awRoll.snapshot == aw1.snapshot) "rollback after in-place prefix change"
  again <- ok (projectOpen svcP cDir Nothing Nothing [MkPackageDir "dep" Nothing deepPkg] scopeNoPrel [("Client", Just (cDir ++ "/Client.idr"))])
  require (again.payload == pP) "one workspace opened again took another project's place"
  client "B"
  awDisk <- resAwait svcP vP 0
  require (awDisk.coverage == CovExpandedIncompleteGraph && awDisk.snapshot /= aw1.snapshot) "source changed on disk was answered from before"
  client "A"
  awBack <- resAwait svcP vP 0
  require (awBack.coverage == CovComplete && awBack.snapshot /= aw1.snapshot && awBack.snapshot /= awDisk.snapshot) "two sources on disk under one snapshot"
  ignore (editView svcP vP 5001 [EditPut "Client" (cDir ++ "/Client.idr") (unlines ["module Client", "import Obs", "useObs : V", "useObs = B"])])
  pBad <- resPrep svcP vP Nothing
  bad <- resComm svcP (pendingEpoch pBad) pBad
  installVer v2Ttc deepTtc
  good <- resAwait svcP vP 1
  ignore (pollSubscription svcP vP subP)
  late <- resComm svcP (pendingEpoch pBad) pBad
  require (bad.coverage == CovExpandedIncompleteGraph && good.coverage == CovComplete && bad.snapshot /= good.snapshot
           && not (isNil (fst good.payload).cleared) && late.coverage == CovStaleFenced
           && isNil !(pollSubscription svcP vP subP)) "old package error republished after coherent repair"

  -- 8b. Adversarial GOAL-A2 checks
  let advDir = workDir ++ "/adv_a2"
  (svcAdv, vAdv) <- openTestView advDir
    [("Obs.idr", unlines ["module Obs", "public export", "x : Nat", "x = 1"])
    ,("Client.idr", unlines ["module Client", "import Obs", "public export", "checkX : Obs.x = 1", "checkX = Refl"])]
    (Just pkgRoot) [] scopeTotal [("Client", Just (advDir ++ "/Client.idr"))] 6001
  advOk <- resAwait svcAdv vAdv 0
  require (advOk.coverage == CovComplete) "adv base check"
  ignore (removeFile (advDir ++ "/Obs.idr"))
  missing <- resAwait svcAdv vAdv 0
  lateMissing <- resPrep svcAdv vAdv Nothing
  writeStr (advDir ++ "/Obs.idr") (unlines ["module Obs", "public export", "x : Nat", "x = 1"])
  repairedMissing <- resComm svcAdv (pendingEpoch lateMissing) lateMissing
  recovered <- resAwait svcAdv vAdv 0
  require (missing.coverage == CovExpandedIncompleteGraph && repairedMissing.coverage == CovStaleFenced &&
           recovered.coverage == CovComplete && recovered.snapshot == advOk.snapshot) "missing local import repair"
  ignore (editView svcP vP 5001 [EditDelete "Obs"])
  tombRes <- resChk svcP vP Nothing
  require (tombRes.coverage == CovExpandedIncompleteGraph && not (isNil (fst tombRes.payload).added)) "EditDelete fell back to installed Obs"
  ignore (relView svcP vP 5001)
  transView <- openV svcP pP 5002
  baseline <- resChk svcP transView Nothing
  require (baseline.coverage == CovComplete) "installed package control before overlay"
  ignore (editView svcP transView 5002 [EditPut "Seq" (cDir ++ "/Seq.idr") "module Seq\npublic export\ndata V = A | B | C\n"])
  ovTrans <- resChk svcP transView Nothing
  require (ovTrans.coverage == CovExpandedIncompleteGraph) "local overlay behind installed transitive dep not caught"
  ignore (relView svcP transView 5002)
  let errSrc = \pad, rhs => unlines (["module Client", "import Obs"] ++ replicate pad "" ++ ["bad : x = " ++ rhs, "bad = Refl"])
  writeStr (advDir ++ "/Client.idr") (errSrc 0 "2")
  fE1 <- resAwait svcAdv vAdv 0
  writeStr (advDir ++ "/Client.idr") (errSrc 5 "2")
  fE1Shift <- resAwait svcAdv vAdv 0
  require (fE1.coverage == CovExpandedIncompleteGraph && fE1Shift.coverage == CovExpandedIncompleteGraph
           && fE1.snapshot /= fE1Shift.snapshot) "line-shifted same-message error collided on snapshotId"
  writeStr (advDir ++ "/Client.idr") (errSrc 0 "2")
  fE1Back <- resAwait svcAdv vAdv 0
  require (fE1Back.snapshot == fE1.snapshot) "restored failure bytes produced different snapshotId"
  writeStr (advDir ++ "/HintBase.idr") (unlines ["module HintBase", "public export", "data Base : Type -> Type where [noHints]", "  MkBase : Nat -> Base a",
                         "public export", "data Sub : Type -> Type where [noHints]", "  SubNat : Sub Nat",
                         "public export", "%hint", "subNatWitness : Sub Nat", "subNatWitness = SubNat",
                         "public export", "%hint", "via : {auto sub : Sub a} -> Base a", "via = MkBase 1",
                         "public export", "baseVal : {0 a : Type} -> {auto impl : Base a} -> Nat", "baseVal {impl = MkBase n} = n"])
  writeStr (advDir ++ "/Client.idr") (unlines ["module Client", "import HintBase", "public export",
                                               "useBase : Nat", "useBase = baseVal {a = Nat}",
                                               "public export", "okHint : Client.useBase = 1", "okHint = Refl"])
  h1 <- resAwait svcAdv vAdv 0
  require (h1.coverage == CovComplete) "indirect hint base check"
  writeStr (advDir ++ "/Client.idr") (unlines ["module Client", "import HintBase", "private", "%hint", "localBase : Base Nat", "localBase = MkBase 2",
                                               "public export", "useBase : Nat", "useBase = baseVal {a = Nat}",
                                               "public export", "okHint : Client.useBase = 1", "okHint = Refl"])
  h2 <- resAwait svcAdv vAdv 0
  require (h2.coverage == CovExpandedIncompleteGraph && h2.snapshot /= h1.snapshot) "new private %hint after miss did not invalidate"
  ignore (relView svcAdv vAdv 6001)
  testPacketABC workDir pkgRoot scopeTotal
  testShadowedLocalEdit workDir deepPkg scopeNoPrel
  testWarnCache workDir
  testExplicitPathRoot workDir pkgRoot scopeTotal
  testCompetingExtensions workDir pkgRoot scopeTotal
  testSiblingCancelAndPrivateHint workDir pkgRoot scopeTotal
  testOldDeliveryUnderPendingEdit workDir pkgRoot scopeTotal
  crossChecks

  -- 9. Release views with live sole and shared in-flight waiters
  soleKey <- ok (snapshotCacheKey svc vidAB)
  relKey <- ok (snapshotCacheKey svc vidA)
  ignore (ok (registerWaiter svc vidAB soleKey))
  ignore (ok (registerWaiter svc vidA relKey))
  (wRelB, jRel) <- ok (registerWaiter svc vidB relKey)
  require jRel "expected shared waiter before release"
  relAB <- relView svc vidAB 1003
  require (relAB.payload.activeWaiters == 2) ("release vidAB leaked sole waiter: " ++ show relAB.payload.activeWaiters)
  expectErr "released view registerWaiter" isUnknownView (registerWaiter svc vidAB soleKey)
  relA <- relView svc vidA 1001
  require (relA.payload.activeWaiters == 1) ("release vidA leaked shared waiter: " ++ show relA.payload.activeWaiters)
  require !(cancView svc vidB wRelB) "surviving waiter cancel must stop shared work after co-waiter view release"
  ignore (ok (registerWaiter svc vidB relKey))
  ignore (relView svc vidB 1002)
  relEnd <- relView svc vCovEnv 2001
  let ret = relEnd.payload
  require (ret.openViews == 0 && ret.activeWaiters == 0 && ret.subscriberEvents == 0 && ret.fencedStaleCount >= 3 && ret.sharedInFlightHit >= 2)
          ("retained stats invalid: views=" ++ show ret.openViews ++ " waiters=" ++ show ret.activeWaiters)
  require (null !(exportReplayLog svc)) "edits kept after their view was released"
  putStrLn ("PASS: resident_snapshot_all_9_ops_and_adversarial_search retainedCachedModules="
            ++ show ret.cachedModules ++ " retainedCacheBytes=" ++ show ret.cachedBytes ++ " evictionsTight=" ++ show tightRet.evictions)
