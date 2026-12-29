-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| Resident snapshot checker: one owner handles every request, in order.
|||
||| - Every reply is a `ResidentEnvelope` that names what it answers for.
||| - Only a view's owner (`ownerToken`) edits or releases it. The view holds
|||   its waiters, subscribers and replay log, so releasing it keeps nothing.
||| - An answer stands for the view's edits and for every source file and
|||   package interface its check read, while they are as they were read.
||| - A checked module is reused by its `(TrustScope, ModuleIdent, BuildKey)`,
|||   so evicting one changes only latency.
||| - A module whose imports are not known counts as affected by every change.
module Idris.Resident

import Core.Context
import Core.Context.Context
import Core.Binary
import Core.Binary.Checked
import Core.Options
import Core.BuildKey
import Core.Directory
import Core.Identity
import Data.Buffer
import Data.Either
import Data.List
import Data.List1
import Data.SortedMap
import Data.SortedSet
import Data.String
import Idris.Error
import Idris.Package.Types
import Idris.ProcessIdr
import Idris.REPL.Common
import Idris.REPL.Opts
import Idris.SetOptions
import Idris.Snapshot
import Idris.Syntax
import System

%default covering

------------------------------------------------------------------------------
-- Closed Domain Types & Envelope Algebra
------------------------------------------------------------------------------

public export
coordConventionV1 : String
coordConventionV1 = "1-based-line-col-inclusive-start-exclusive-end-utf8"

public export
data ActionKind
  = ActProjectOpen
  | ActViewOpen
  | ActApplyBatch
  | ActSnapshotCheck
  | ActAffectedModules
  | ActSubscribe
  | ActAwaitRevision
  | ActCancel
  | ActRelease

public export
Show ActionKind where
  show ActProjectOpen     = "project-open"
  show ActViewOpen        = "view-open"
  show ActApplyBatch      = "apply-batch"
  show ActSnapshotCheck   = "snapshot-check"
  show ActAffectedModules = "affected-modules"
  show ActSubscribe       = "subscribe"
  show ActAwaitRevision   = "await-revision"
  show ActCancel          = "cancel"
  show ActRelease         = "release"

actionKindTag : ActionKind -> Int
actionKindTag ActProjectOpen     = 0
actionKindTag ActViewOpen        = 1
actionKindTag ActApplyBatch      = 2
actionKindTag ActSnapshotCheck   = 3
actionKindTag ActAffectedModules = 4
actionKindTag ActSubscribe       = 5
actionKindTag ActAwaitRevision   = 6
actionKindTag ActCancel          = 7
actionKindTag ActRelease         = 8

public export
Eq ActionKind where
  a == b = actionKindTag a == actionKindTag b

public export
data Coverage
  = CovComplete
  | CovPartialAffected
  | CovExpandedIncompleteGraph
  | CovCancelled
  | CovRefusedCapacity
  | CovStaleFenced

public export
Show Coverage where
  show CovComplete                = "complete"
  show CovPartialAffected         = "partial-affected"
  show CovExpandedIncompleteGraph = "expanded-incomplete-graph"
  show CovCancelled               = "cancelled"
  show CovRefusedCapacity         = "refused-capacity"
  show CovStaleFenced             = "stale-fenced"

coverageTag : Coverage -> Int
coverageTag CovComplete                = 0
coverageTag CovPartialAffected         = 1
coverageTag CovExpandedIncompleteGraph = 2
coverageTag CovCancelled               = 3
coverageTag CovRefusedCapacity         = 4
coverageTag CovStaleFenced             = 5

public export
Eq Coverage where
  a == b = coverageTag a == coverageTag b

||| Explicit trust scope governing immutable checked-artifact reuse across views.
public export
record TrustScope where
  constructor MkTrustScope
  scopeTtcVersion      : Int
  scopeTotalReq        : TotalReq
  scopeNoPrelude       : Bool
  scopeWarningsAsErr   : Bool
  scopeShowShadowing   : Bool
  scopeNativeSourceKey : Maybe String

totalReqOrd : TotalReq -> Int
totalReqOrd PartialOK    = 0
totalReqOrd CoveringOnly = 1
totalReqOrd Total        = 2

scopeKey : TrustScope -> (Int, Int, Bool, Bool, Bool, Maybe String)
scopeKey a = (a.scopeTtcVersion, totalReqOrd a.scopeTotalReq, a.scopeNoPrelude,
              a.scopeWarningsAsErr, a.scopeShowShadowing, a.scopeNativeSourceKey)

public export
Eq TrustScope where
  a == b = scopeKey a == scopeKey b

public export
Ord TrustScope where
  compare a b = compare (scopeKey a) (scopeKey b)

public export
record SourceRange where
  constructor MkSourceRange
  file       : String
  startLine  : Int
  startCol   : Int
  endLine    : Int
  endCol     : Int
  convention : String

rangeKey : SourceRange -> (String, Int, Int, Int, Int, String)
rangeKey a = (a.file, a.startLine, a.startCol, a.endLine, a.endCol, a.convention)

public export
Eq SourceRange where
  a == b = rangeKey a == rangeKey b

public export
Ord SourceRange where
  compare a b = compare (rangeKey a) (rangeKey b)

public export
data DiagSeverity = DiagError | DiagWarning

public export
Show DiagSeverity where
  show DiagError   = "error"
  show DiagWarning = "warning"

diagSevTag : DiagSeverity -> Int
diagSevTag DiagError   = 0
diagSevTag DiagWarning = 1

public export
Eq DiagSeverity where
  a == b = diagSevTag a == diagSevTag b

public export
Ord DiagSeverity where
  compare a b = compare (diagSevTag a) (diagSevTag b)

public export
record Diagnostic where
  constructor MkDiagnostic
  severity    : DiagSeverity
  moduleIdent : String
  range       : SourceRange
  message     : String

diagKey : Diagnostic -> (SourceRange, DiagSeverity, String, String)
diagKey a = (a.range, a.severity, a.moduleIdent, a.message)

public export
Eq Diagnostic where
  a == b = diagKey a == diagKey b

public export
Ord Diagnostic where
  compare a b = compare (diagKey a) (diagKey b)

public export
record DiagnosticDelta where
  constructor MkDiagnosticDelta
  added   : List Diagnostic
  cleared : List Diagnostic
  active  : List Diagnostic

||| Every resident checker answer carries this closed provenance envelope.
public export
record ResidentEnvelope (a : Type) where
  constructor MkEnvelope
  project  : Bits64
  view     : Bits64
  epoch    : Bits64
  revision : Bits64
  snapshot : String
  coverage : Coverage
  action   : ActionKind
  payload  : a

public export
Functor ResidentEnvelope where
  map f env = MkEnvelope env.project env.view env.epoch env.revision env.snapshot env.coverage env.action (f env.payload)

public export
data ResidentError
  = ErrUnknownProject Bits64
  | ErrUnknownView Bits64
  | ErrNotViewOwner Bits64 Bits64
  | ErrForeignCheck Bits64
  | ErrCapacityExceeded String
  | ErrInvalidEdit String
  | ErrStaleEpoch Bits64 Bits64
  | ErrWireFrameTooLarge Nat Nat
  | ErrWireSyntax String
  | ErrInvalidWaiter Bits64 String
  | ErrFutureRevision Bits64 Bits64

public export
Show ResidentError where
  show (ErrUnknownProject p)      = "unknown project " ++ show p
  show (ErrUnknownView v)         = "unknown view " ++ show v
  show (ErrNotViewOwner v tok)    = "view " ++ show v ++ " owned by another session (token " ++ show tok ++ ")"
  show (ErrForeignCheck v)        = "check for view " ++ show v ++ " belongs to another service"
  show (ErrCapacityExceeded msg)  = "resident capacity exceeded: " ++ msg
  show (ErrInvalidEdit msg)       = "invalid edit batch: " ++ msg
  show (ErrStaleEpoch got want)   = "stale epoch " ++ show got ++ " (live=" ++ show want ++ ")"
  show (ErrWireFrameTooLarge n m) = "wire frame " ++ show n ++ " exceeds limit " ++ show m
  show (ErrWireSyntax msg)        = "wire syntax error: " ++ msg
  show (ErrInvalidWaiter w msg)   = "invalid waiter " ++ show w ++ ": " ++ msg
  show (ErrFutureRevision r now)   = "revision " ++ show r ++ " not applied (live=" ++ show now ++ ")"

------------------------------------------------------------------------------
-- Bounded Limits, Edits, Shared In-Flight Work, & Retained Memory Accounting
------------------------------------------------------------------------------

public export
record ResidentLimits where
  constructor MkResidentLimits
  maxProjects        : Nat
  maxViewsPerProject : Nat
  maxCachedModules   : Nat
  maxCacheBytes      : Nat
  maxQueueDepth      : Nat
  maxSubscriberQueue : Nat
  maxWireFrameBytes  : Nat

public export
defaultResidentLimits : ResidentLimits
defaultResidentLimits = MkResidentLimits 16 64 2048 67108864 256 128 1048576

public export
data FileEdit
  = EditPut String String String   -- canonical module name (e.g. "ModA"), path, full UTF-8 text
  | EditDelete String

public export
data ResidentDepFact
  = ResGraphComplete (List String)
  | ResGraphIncomplete (List String) String

public export
record ReplayEntry where
  constructor MkReplayEntry
  projectId  : Bits64
  viewId     : Bits64
  ownerToken : Bits64
  revision   : Bits64
  edits      : List FileEdit

public export
record CacheKey where
  constructor MkCacheKey
  scope    : TrustScope
  modName  : String
  buildKey : Digest

public export
Eq CacheKey where
  a == b = a.scope == b.scope && a.modName == b.modName && a.buildKey == b.buildKey

public export
Ord CacheKey where
  compare a b = compare (a.scope, a.modName, toWordsLE a.buildKey) (b.scope, b.modName, toWordsLE b.buildKey)

record CacheEntry where
  constructor MkCacheEntry
  image    : CachedImage
  lastTick : Bits64

public export
record RetainedStats where
  constructor MkRetainedStats
  openProjects      : Nat
  openViews         : Nat
  activeWaiters     : Nat
  subscriberEvents  : Nat
  cachedModules     : Nat
  cachedBytes       : Nat
  evictions         : Nat
  sharedInFlightHit : Nat
  fencedStaleCount  : Nat

record ProjectState where
  constructor MkProjectState
  projectId   : Bits64
  workDir     : String
  sourceDir   : Maybe String
  prefixDir   : Maybe String
  pkgDirs     : List PackageDir
  trustScope  : TrustScope
  rootModules : List (String, Maybe String)

projectKey : ProjectState -> ((String, Maybe String, Maybe String), List (String, Maybe PkgVersion, String),
                              TrustScope, List (String, Maybe String))
projectKey p = ((p.workDir, p.sourceDir, p.prefixDir), map (\d => (d.name, d.version, d.dir)) p.pkgDirs,
                p.trustScope, p.rootModules)

||| Canonical external inputs observed during one check (winning local source
||| paths for `.lidr` shadow detection + full transitive installed closure with
||| `Found` origins and digests).
public export
record FrozenInputs where
  constructor MkFrozenInputs
  localFiles   : List (ModuleIdent, String, Digest)
  installed    : List (ModuleIdent, Found, Digest)
  inputsDigest : Digest
  failureReads : List SnapshotRead

||| Closed per-revision check outcome (never `Maybe (Maybe CheckedInputs)`).
public export
data CheckedOutcome : Type where
  CheckedOk : (inputs : FrozenInputs) -> (deps : SortedMap String ResidentDepFact) -> (warnings : SortedSet Diagnostic) -> CheckedOutcome
  CheckedFailed : (observed : FrozenInputs) -> (deps : SortedMap String ResidentDepFact) -> (diags : SortedSet Diagnostic) -> CheckedOutcome

record ViewState where
  constructor MkViewState
  viewId           : Bits64
  projectId        : Bits64
  ownerToken       : Bits64
  epoch            : Bits64
  generation       : Bits64
  revision         : Bits64
  delivered        : Maybe (Bits64, String, Coverage, FrozenInputs)
  -- Initial observation key at this revision (full 256-bit KT128 digest).
  baseInputs       : Maybe Digest
  baseSnapshot     : String
  snapshotId       : String
  workKey          : CacheKey
  overlays         : SortedMap String (String, SourceBuf, Digest)
  deleted          : SortedSet String
  depFacts         : SortedMap String ResidentDepFact
  diagnostics      : SortedSet Diagnostic
  subscribers      : SortedMap Bits64 (List (ResidentEnvelope DiagnosticDelta))
  -- Live waiters, all for this view's current `snapshotId` and `workKey`.
  waiters          : SortedSet Bits64
  -- Waiters currently executing `prepareCheck` (remain cancellable until commit!).
  inFlightWaiters  : SortedSet Bits64
  cancelledWaiters : List Bits64
  replayLog        : SnocList ReplayEntry

record ResidentState where
  constructor MkResidentState
  identity : ContextWorld
  limits      : ResidentLimits
  nextId      : Bits64
  tick        : Bits64
  projects    : SortedMap Bits64 ProjectState
  views       : SortedMap Bits64 ViewState
  fairOrder   : List Bits64
  cache       : SortedMap CacheKey CacheEntry
  cacheBytes  : Nat
  evictions   : Nat
  sharedHits  : Nat
  fencedStale : Nat

export
data ResidentService : Type where
  MkResidentService : IORef ResidentState -> ResidentService

putView : IORef ResidentState -> ResidentState -> ViewState -> IO ()
putView ref st vw = writeIORef ref ({ views $= SortedMap.insert vw.viewId vw } st)

withView : HasIO io => ResidentService -> Bits64 ->
           (IORef ResidentState -> ResidentState -> ViewState -> IO (Either ResidentError a)) ->
           io (Either ResidentError a)
withView (MkResidentService ref) vid k = liftIO $ do
  st <- readIORef ref
  maybe (pure (Left (ErrUnknownView vid))) (k ref st) (SortedMap.lookup vid st.views)

withViewProj : HasIO io => ResidentService -> Bits64 ->
               (IORef ResidentState -> ResidentState -> ViewState -> ProjectState -> IO (Either ResidentError a)) ->
               io (Either ResidentError a)
withViewProj svc vid k = withView svc vid $ \ref, st, vw =>
  maybe (pure (Left (ErrUnknownProject vw.projectId))) (k ref st vw) (SortedMap.lookup vw.projectId st.projects)

withViewProjCore : ResidentService -> Bits64 ->
                   (IORef ResidentState -> ResidentState -> ViewState -> ProjectState -> Core (Either ResidentError a)) ->
                   Core (Either ResidentError a)
withViewProjCore svc vid k = do
  act <- coreLift (withViewProj svc vid $ \ref, st, vw, proj => pure (Right (k ref st vw proj)))
  either (pure . Left) id act

viewEnv : ViewState -> Coverage -> ActionKind -> a -> ResidentEnvelope a
viewEnv vw = MkEnvelope vw.projectId vw.viewId vw.epoch vw.revision vw.snapshotId

unchangedDelta : ViewState -> DiagnosticDelta
unchangedDelta vw = MkDiagnosticDelta [] [] (Prelude.toList vw.diagnostics)

||| The views with live or in-flight waiters: the shared work in flight is their `workKey`s.
waitedViews : ResidentState -> List ViewState
waitedViews = filter (\v => not (null (Prelude.toList v.waiters)) || not (null (Prelude.toList v.inFlightWaiters)))
              . SortedMap.values . views

liveWaiters : ResidentState -> Nat
liveWaiters = sum . map (\v => length (Prelude.toList v.waiters) + length (Prelude.toList v.inFlightWaiters)) . waitedViews

||| The view a waiter is live or in-flight in.
waiterView : ResidentState -> Bits64 -> Maybe Bits64
waiterView st wid = viewId <$> find (\v => SortedSet.contains wid v.waiters || SortedSet.contains wid v.inFlightWaiters) (waitedViews st)

------------------------------------------------------------------------------
-- Deterministic Snapshot Identity (shared Core.BuildKey KT128 feeders)
------------------------------------------------------------------------------

hashStr : Hasher s -> String -> IO (Either String ())
hashStr = feedString

hashDig : Hasher s -> Digest -> IO ()
hashDig = feedDigest

hashList : Hasher s -> (a -> IO (Either String ())) -> List a -> IO (Either String ())
hashList h f xs = do
  updateU64LE h (cast (length xs))
  go xs
  where
    go : List a -> IO (Either String ())
    go [] = pure (Right ())
    go (y :: ys) = do
      Right () <- f y | Left err => pure (Left err)
      go ys

hashOrThrow : String -> (forall s . Hasher s -> IO (Either String ())) -> IO Digest
hashOrThrow ctx k = do
  (res, dig) <- withTtcInput (\_, h => k h)
  case res of
    Left err => die (ctx ++ ": " ++ err)
    Right () => pure dig

snapshotDigest : Bits8 -> Bits64 -> Maybe Bits64 -> TrustScope ->
                 List String -> SortedMap String (String, SourceBuf, Digest) -> SortedSet String -> IO Digest
snapshotDigest tag projId mRev scope roots overlays delSet =
  hashOrThrow "Resident.snapshotDigest" $ \h => do
    updateU8 h tag
    updateU64LE h projId
    whenJust mRev (updateU64LE h)
    updateU64LE h (cast scope.scopeTtcVersion)
    updateU8 h (cast (totalReqOrd scope.scopeTotalReq))
    updateU8 h (if scope.scopeNoPrelude then 1 else 0)
    updateU8 h (if scope.scopeWarningsAsErr then 1 else 0)
    updateU8 h (if scope.scopeShowShadowing then 1 else 0)
    Right () <- (case scope.scopeNativeSourceKey of
                   Nothing => updateU8 h 0 $> Right ()
                   Just nk => updateU8 h 1 *> hashStr h nk)
      | Left err => pure (Left err)
    Right () <- (if null roots then pure (Right ()) else hashList h (hashStr h) roots)
      | Left err => pure (Left err)
    Right () <- hashList h (\(m, _, _, d) => do
                              Right () <- hashStr h m | Left err => pure (Left err)
                              hashDig h d
                              pure (Right ())) (SortedMap.toList overlays)
      | Left err => pure (Left err)
    hashList h (hashStr h) (Prelude.toList delSet)

viewIdentity : ProjectState -> Bits64 -> SortedMap String (String, SourceBuf, Digest) -> SortedSet String -> IO (String, CacheKey)
viewIdentity proj rev ovs dels = do
  snap <- toHex <$> snapshotDigest 0x50 proj.projectId (Just rev) proj.trustScope [] ovs dels
  let roots = map fst proj.rootModules
  wdig <- snapshotDigest 0x52 proj.projectId Nothing proj.trustScope roots ovs dels
  pure (snap, MkCacheKey proj.trustScope (fastConcat (intersperse "," roots)) wdig)

hashFrozenInputs : List (ModuleIdent, String, Digest) -> List (ModuleIdent, Found, Digest) -> IO Digest
hashFrozenInputs locals insts =
  hashOrThrow "Resident.hashFrozenInputs" $ \h => do
    updateU8 h 0x54
    Right () <- hashList h (\(m, p, d) => do
                              Right () <- hashStr h (show m) | Left err => pure (Left err)
                              Right () <- hashStr h p | Left err => pure (Left err)
                              hashDig h d
                              pure (Right ())) locals
      | Left err => pure (Left err)
    hashList h (\(m, f, d) => do
                  Right () <- hashStr h (show m) | Left err => pure (Left err)
                  Right () <- feedOrigin h f | Left err => pure (Left err)
                  hashDig h d
                  pure (Right ())) insts

failureDigest : String -> SortedSet Diagnostic -> IO Digest
failureDigest baseSnap diags =
  hashOrThrow "Resident.failureDigest" $ \h => do
    updateU8 h 0x56
    Right () <- hashStr h baseSnap | Left err => pure (Left err)
    hashList h (\d => do
                  updateU8 h (cast (diagSevTag d.severity))
                  Right () <- hashStr h d.moduleIdent | Left err => pure (Left err)
                  Right () <- hashStr h d.range.file | Left err => pure (Left err)
                  updateU64LE h (cast d.range.startLine)
                  updateU64LE h (cast d.range.startCol)
                  updateU64LE h (cast d.range.endLine)
                  updateU64LE h (cast d.range.endCol)
                  hashStr h d.message) (Prelude.toList diags)

snapshotWithObs : String -> Digest -> IO String
snapshotWithObs base obs = toHex <$> hashOrThrow "Resident.snapshotWithObs" (\h => do
  updateU8 h 0x55
  Right () <- hashStr h base | Left err => pure (Left err)
  hashDig h obs
  pure (Right ()))

------------------------------------------------------------------------------
-- Service Creation & Bounded LRU Eviction (Eviction Changes Only Latency)
------------------------------------------------------------------------------

export
newResidentService : HasIO io => ResidentLimits -> io ResidentService
newResidentService lim = liftIO $ do
  cell <- newIORef False
  MkResidentService <$> newIORef (MkResidentState (newContextWorld 0 cell) lim 1 1 SortedMap.empty SortedMap.empty [] SortedMap.empty 0 0 0 0)

evictOneOldest : ResidentState -> ResidentState
evictOneOldest st = case SortedMap.toList st.cache of
  [] => st
  (first :: rest) =>
    let (k, entry) = foldl (\best, cur => if (snd cur).lastTick < (snd best).lastTick then cur else best) first rest
    in { cache $= SortedMap.delete k, cacheBytes $= (\b => minus b entry.image.byteSize), evictions $= S } st

enforceCacheBounds : ResidentState -> ResidentState
enforceCacheBounds st = go (length (SortedMap.toList st.cache)) st
  where
    go : Nat -> ResidentState -> ResidentState
    go Z s = s
    go (S k) s =
      if S k <= s.limits.maxCachedModules && s.cacheBytes <= s.limits.maxCacheBytes
        then s else go k (evictOneOldest s)

cacheInsert : CacheKey -> CachedImage -> ResidentState -> ResidentState
cacheInsert k img st =
  if img.byteSize > st.limits.maxCacheBytes || st.limits.maxCachedModules == 0 then st
  else
    let oldSz = maybe 0 (\e => e.image.byteSize) (SortedMap.lookup k st.cache)
        t' = st.tick + 1
    in enforceCacheBounds ({ tick := t', cache $= SortedMap.insert k (MkCacheEntry img t')
                           , cacheBytes $= (\b => minus b oldSz + img.byteSize) } st)

------------------------------------------------------------------------------
-- Conservative Reverse-Transitive Affected-Modules Closure
------------------------------------------------------------------------------

reverseAdj : SortedMap String ResidentDepFact -> SortedMap String (List String)
reverseAdj facts = foldl addMod SortedMap.empty (SortedMap.toList facts)
  where
    depsOf : ResidentDepFact -> List String
    depsOf (ResGraphComplete ds)     = ds
    depsOf (ResGraphIncomplete ds _) = ds

    addMod : SortedMap String (List String) -> (String, ResidentDepFact) -> SortedMap String (List String)
    addMod acc (m, f) =
      foldl (\g, dep => SortedMap.insert dep (m :: fromMaybe [] (SortedMap.lookup dep g)) g) acc (depsOf f)

computeAffected : SortedMap String ResidentDepFact -> List String -> List String -> (List String, Coverage)
computeAffected facts knownRoots changed =
  let rev = reverseAdj facts
      incompleteMods = mapMaybe (\(m, f) => case f of
                                              ResGraphIncomplete _ _ => Just m
                                              ResGraphComplete _     => Nothing)
                                (SortedMap.toList facts)
      unknownRoots = filter (\r => isNothing (SortedMap.lookup r facts)) knownRoots
      hasIncomplete = not (null incompleteMods) || not (null unknownRoots)
      seeds = if hasIncomplete then changed ++ incompleteMods ++ unknownRoots else changed
      cov = if hasIncomplete then CovExpandedIncompleteGraph else CovPartialAffected
  in (Prelude.toList (bfs rev seeds SortedSet.empty), cov)
  where
    bfs : SortedMap String (List String) -> List String -> SortedSet String -> SortedSet String
    bfs _ [] vis = vis
    bfs rev (m :: ms) vis =
      if SortedSet.contains m vis then bfs rev ms vis
      else bfs rev (fromMaybe [] (SortedMap.lookup m rev) ++ ms) (SortedSet.insert m vis)

------------------------------------------------------------------------------
-- Diagnostic Delta Construction & FC Coordinate Normalization
------------------------------------------------------------------------------

fcToRange : String -> FC -> SourceRange
fcToRange fallbackFile EmptyFC = MkSourceRange fallbackFile 1 1 1 1 coordConventionV1
fcToRange fallbackFile (MkVirtualFC _ (sl, sc) (el, ec)) =
  MkSourceRange fallbackFile (sl + 1) (sc + 1) (el + 1) (ec + 1) coordConventionV1
fcToRange fallbackFile (MkFC origin (sl, sc) (el, ec)) =
  let f = case origin of
            PhysicalIdrSrc m => show m
            PhysicalPkgSrc p => p
            Virtual _        => fallbackFile
  in MkSourceRange f (sl + 1) (sc + 1) (el + 1) (ec + 1) coordConventionV1

computeDelta : SortedSet Diagnostic -> SortedSet Diagnostic -> DiagnosticDelta
computeDelta prev next =
  MkDiagnosticDelta (Prelude.toList (difference next prev))
                    (Prelude.toList (difference prev next))
                    (Prelude.toList next)

------------------------------------------------------------------------------
-- Checker Context & Validated Identity of Checked Inputs
------------------------------------------------------------------------------

internModName : {auto c : Ref Ctxt Defs} -> String -> Core ModuleIdent
internModName nm = nsAsModuleIdent . nsOf <$> traverse intern (forget (Data.String.split (== '.') nm))

||| Runs in the project's directory and a context of its own, then goes back:
||| a project named by a relative path is found from the same place every time.
withProjectCtxt : ProjectState ->
                  ({auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} -> {auto o : Ref ROpts REPLOpts} -> Core a) ->
                  Core a
withProjectCtxt proj k = do
  let scope = proj.trustScope
  home <- getWorkingDir
  c <- newRef Ctxt !initDefs
  s <- newRef Syn initSyntax
  o <- newRef ROpts (Idris.REPL.Opts.defaultOpts NoneLvl)
  let inside = do
    setWorkingDir proj.workDir
    setSourceDir proj.sourceDir
    whenJust proj.prefixDir $ \pdir => do
      setPrefix pdir
      pkgGlobalDirectory >>= addPackageSearchPath
      for_ ["prelude", "base"] $ \pn =>
        whenJust (head' !(findPkgDirs pn anyBounds)) addPackageDir
    traverse_ addPackageDir proj.pkgDirs
    updateSession ({ noprelude := scope.scopeNoPrelude, totalReq := scope.scopeTotalReq
                   , warningsAsErrors := scope.scopeWarningsAsErr, showShadowingWarning := scope.scopeShowShadowing
                   , nativeSourceKey := scope.scopeNativeSourceKey })
    k
  result <- catch inside (\err => setWorkingDir home *> throw err)
  setWorkingDir home *> pure result


localShadowReason : {auto c : Ref Ctxt Defs} -> SortedMap String (String, SourceBuf, Digest) -> SortedSet String ->
                    ModuleIdent -> Core (Maybe String)
localShadowReason overlays deleted ident =
  let key = show ident in
  if isJust (SortedMap.lookup key overlays)
    then pure (Just ("shadowed by in-memory overlay " ++ key))
    else if SortedSet.contains key deleted
      then pure (Just ("module " ++ key ++ " was deleted/tombstoned"))
      else do
        Just p <- projectSource ident | Nothing => pure Nothing
        pure (Just ("shadowed by local source " ++ p))

||| Verify that every observed local source file still wins `projectSource`
||| (catching `.lidr` shadowing `.idr` at equal mtime!) with the exact same
||| KT128 digest, and every transitive installed module is still unshadowed
||| with the exact same `Found` origin and KT128 digest.
verifyFresh : ProjectState ->
              SortedMap String (String, SourceBuf, Digest) ->
              SortedSet String ->
              FrozenInputs ->
              Core Bool
verifyFresh proj overlays deleted inputs = catch (withProjectCtxt proj $ do
  localsOk <- allM checkLocal inputs.localFiles
  if not localsOk then pure False else do
    allOk <- allM checkInstalled inputs.installed
    if not allOk then pure False else allM recheck inputs.failureReads)
  (\_ => pure False)
  where
    checkLocal : {auto c : Ref Ctxt Defs} -> (ModuleIdent, String, Digest) -> Core Bool
    checkLocal (modId, oldPath, oldDig) = do
      if SortedSet.contains (show modId) deleted then pure False else do
        Just curPath <- projectSource modId | Nothing => pure False
        if not !(sameProjectSource curPath oldPath) then pure False else do
          Right sb <- coreLift (sourceFromFile curPath) | Left _ => pure False
          curDig <- hashSourceBuf oldPath sb
          pure (curDig == oldDig)

    checkInstalled : {auto c : Ref Ctxt Defs} -> (ModuleIdent, Found, Digest) -> Core Bool
    checkInstalled (prior, oldFound, oldDig) = do
      modId <- localModuleName prior
      Nothing <- localShadowReason overlays deleted modId | Just _ => pure False
      defs <- get Ctxt
      num <- moduleNumber defs.files modId
      cf <- installedFile EmptyFC modId num
      if not (sameFound oldFound cf.foundIn) then pure False else do
        curDig <- installedKey (localShadowReason overlays deleted) EmptyFC modId
        pure (curDig == oldDig)

    recheck : {auto c : Ref Ctxt Defs} -> SnapshotRead -> Core Bool
    recheck (SawLocal ident path dig) = checkLocal (ident, path, dig)
    recheck (AbsentLocal ident) = (not . isJust) <$> projectSource ident
    recheck (UnreadableLocal path expected) = do
      Left err <- coreLift (sourceFromFile path) | Right _ => pure False
      pure (expected == err)
    recheck (ShadowedLocal ident old) = (== Just old) <$> projectSource ident
    recheck (RejectedPackage prior expected) = do
      ident <- localModuleName prior
      Nothing <- localShadowReason overlays deleted ident | Just _ => pure False
      defs <- get Ctxt
      n <- moduleNumber defs.files ident
      catch (do cf <- installedFile EmptyFC ident n
                _ <- openTTC defs.gamma.idents cf.file
                pure False)
            (\err => pure $ case (expected, err) of
               (ModuleNotFound _ _, ModuleNotFound _ _) => True
               (GenericMsg _ a, GenericMsg _ b) => a == b
               _ => expected == err)
    recheck (SawPackage prior origin digest) = do
      ident <- localModuleName prior
      Nothing <- localShadowReason overlays deleted ident | Just _ => pure False
      defs <- get Ctxt
      n <- moduleNumber defs.files ident
      cf <- installedFile EmptyFC ident n
      if not (sameFound origin cf.foundIn) then pure False else do
        img <- openTTC defs.gamma.idents cf.file
        pure ((ttcHead img).headKey == digest)

freezeObserved : ObservedClosure -> IO FrozenInputs
freezeObserved obs = do
  let sortedLocals = sortBy (\a, b => compare (show (fst a)) (show (fst b))) obs.localSources
      sortedInst   = sortBy (\a, b => compare (show (fst a)) (show (fst b))) obs.installed
  dig <- hashFrozenInputs sortedLocals sortedInst
  pure (MkFrozenInputs sortedLocals sortedInst dig [])

------------------------------------------------------------------------------
-- Core 9 Resident Operations
------------------------------------------------------------------------------

||| 1. `project-open`: Register a project workspace and explicit trust scope. No
||| operation closes a project, so the same workspace opened again is the same one.
export
projectOpen : HasIO io => ResidentService -> (workDir : String) -> (sourceDir : Maybe String) ->
              (prefixDir : Maybe String) -> (pkgDirs : List PackageDir) -> TrustScope ->
              (rootModules : List (String, Maybe String)) -> io (Either ResidentError (ResidentEnvelope Bits64))
projectOpen (MkResidentService ref) workDir sourceDir prefixDir pkgDirs scope roots = liftIO $ do
  if scope.scopeTtcVersion /= ttcVersion
    then pure (Left (ErrInvalidEdit ("TTC version mismatch: got " ++ show scope.scopeTtcVersion ++
                                     ", compiler expects " ++ show ttcVersion)))
    else do
      st <- readIORef ref
      let new = MkProjectState st.nextId workDir sourceDir prefixDir pkgDirs scope roots
          pid = maybe st.nextId projectId (find ((== projectKey new) . projectKey) (SortedMap.values st.projects))
          projects' = SortedMap.insert pid ({ projectId := pid } new) st.projects
      if length (SortedMap.toList projects') > st.limits.maxProjects
        then pure (Left (ErrCapacityExceeded "maxProjects reached"))
        else do
          writeIORef ref ({ nextId $= max (pid + 1), projects := projects' } st)
          snap <- toHex <$> snapshotDigest 0x50 pid (Just 0) scope [] SortedMap.empty SortedSet.empty
          pure (Right (MkEnvelope pid 0 0 0 snap CovComplete ActProjectOpen pid))

||| 2. `view-open`: Open an isolated mutable view with one exclusive `ownerToken`.
export
viewOpen : HasIO io => ResidentService -> (projectId : Bits64) -> (ownerToken : Bits64) ->
           io (Either ResidentError (ResidentEnvelope Bits64))
viewOpen (MkResidentService ref) pid ownerTok = liftIO $ do
  st <- readIORef ref
  Just proj <- pure (SortedMap.lookup pid st.projects)
    | Nothing => pure (Left (ErrUnknownProject pid))
  let projViews = length (filter (\(_, v) => v.projectId == pid) (SortedMap.toList st.views))
  if projViews >= st.limits.maxViewsPerProject
    then pure (Left (ErrCapacityExceeded "maxViewsPerProject reached"))
    else do
      let vid = st.nextId
          ep  = st.tick + 1
      (snap, wk) <- viewIdentity proj 0 SortedMap.empty SortedSet.empty
      let vw = MkViewState vid pid ownerTok ep 0 0 Nothing Nothing snap snap wk SortedMap.empty
                           SortedSet.empty SortedMap.empty SortedSet.empty SortedMap.empty SortedSet.empty SortedSet.empty [] [<]
      writeIORef ref ({ nextId := vid + 1, tick := ep, views $= SortedMap.insert vid vw, fairOrder $= (++ [vid]) } st)
      pure (Right (viewEnv vw CovComplete ActViewOpen vid))

||| 3. `apply-batch`: Atomically apply a batch of file puts/deletes to an owned view,
||| advancing `revision` and `generation`, updating `snapshotId`, and appending to replay log.
export
applyBatch : HasIO io => ResidentService -> (viewId : Bits64) -> (ownerToken : Bits64) ->
             List FileEdit -> io (Either ResidentError (ResidentEnvelope Bits64))
applyBatch svc vid ownerTok edits = withViewProj svc vid $ \ref, st, vw, proj =>
  if vw.ownerToken /= ownerTok then pure (Left (ErrNotViewOwner vid ownerTok)) else do
    vwEd <- foldlM applyEdit vw edits
    let rev' = vw.revision + 1
        gen' = vw.generation + 1
    (snap', wk') <- viewIdentity proj rev' vwEd.overlays vwEd.deleted
    let vw' = { revision := rev', generation := gen', baseInputs := Nothing, baseSnapshot := snap', snapshotId := snap', workKey := wk'
              , waiters := SortedSet.empty, inFlightWaiters := SortedSet.empty, cancelledWaiters := []
              , replayLog $= (:< MkReplayEntry vw.projectId vid ownerTok rev' edits) } vwEd
    putView ref st vw'
    pure (Right (viewEnv vw' CovComplete ActApplyBatch rev'))
  where
    -- An edited module's imports are not known again before its next check.
    unread : String -> SortedMap String ResidentDepFact -> SortedMap String ResidentDepFact
    unread ident = SortedMap.insert ident (ResGraphIncomplete [] "edited and not checked")

    applyEdit : ViewState -> FileEdit -> IO ViewState
    applyEdit v (EditPut ident path txt) = do
      sb <- sourceFromString txt
      dig <- hashOrThrow "Resident.applyEdit" (\h => do
               updateU8 h 0x51
               Right () <- hashStr h path | Left err => pure (Left err)
               feedSourceBuf h sb)
      pure ({ overlays $= SortedMap.insert ident (path, sb, dig), deleted $= SortedSet.delete ident, depFacts $= unread ident } v)
    applyEdit v (EditDelete ident) =
      pure ({ overlays $= SortedMap.delete ident, deleted $= SortedSet.insert ident, depFacts $= unread ident } v)

||| 4. `affected-modules`: Compute conservative reverse-transitive affected modules.
export
affectedModules : HasIO io => ResidentService -> (viewId : Bits64) -> (changed : List String) ->
                  io (Either ResidentError (ResidentEnvelope (List String)))
affectedModules svc vid changed = withViewProj svc vid $ \_, _, vw, proj =>
  let (aff, cov) = computeAffected vw.depFacts (map fst proj.rootModules) changed
  in pure (Right (viewEnv vw cov ActAffectedModules aff))

||| Canonical content-addressed `CacheKey` authorizing `snapshotCheck` on `viewId`.
export
snapshotCacheKey : HasIO io => ResidentService -> (viewId : Bits64) -> io (Either ResidentError CacheKey)
snapshotCacheKey svc vid = withView svc vid (\_, _, vw => pure (Right vw.workKey))

||| Register a per-call view-owned cancellable waiter for a shared in-flight
||| `(TrustScope, ModuleIdent, BuildKey)`. Returns `(waiterId, joinedExistingSharedWork)`.
export
registerWaiter : HasIO io => ResidentService -> (viewId : Bits64) -> CacheKey ->
                 io (Either ResidentError (Bits64, Bool))
registerWaiter svc vid key = withView svc vid $ \ref, st, vw =>
  if key /= vw.workKey then pure (Left (ErrInvalidWaiter 0 "cache key mismatch"))
  else if liveWaiters st >= st.limits.maxQueueDepth
    then pure (Left (ErrCapacityExceeded "maxQueueDepth reached"))
    else do
      let wid = st.nextId
          joined = any ((== key) . workKey) (waitedViews st)
      putView ref ({ nextId := wid + 1, sharedHits $= (if joined then S else id) } st) ({ waiters $= SortedSet.insert wid } vw)
      pure (Right (wid, joined))

||| 5. `cancel`: Cancel a view-owned waiter (live OR currently in-flight!). Cancelling
||| one waiter on shared in-flight work preserves the shared check for remaining
||| waiters; returns `True` iff this call removed the last live waiter.
export
cancel : HasIO io => ResidentService -> (viewId : Bits64) -> (waiterId : Bits64) ->
         io (Either ResidentError (ResidentEnvelope Bool))
cancel svc vid wid = withView svc vid $ \ref, st, vw =>
  case waiterView st wid of
    Nothing => pure (Right (viewEnv vw CovCancelled ActCancel False))
    Just owner => if owner /= vid then pure (Left (ErrNotViewOwner owner vid)) else do
      let vw' = { waiters $= SortedSet.delete wid
                , inFlightWaiters $= SortedSet.delete wid
                , cancelledWaiters $= take st.limits.maxQueueDepth . (wid ::) } vw
          st' = { views $= SortedMap.insert vid vw' } st
      writeIORef ref st'
      pure (Right (viewEnv vw' CovCancelled ActCancel (not (any ((== vw.workKey) . workKey) (waitedViews st')))))

||| 6. `subscribe`: Attach a bounded diagnostic delta subscriber to a view.
export
subscribe : HasIO io => ResidentService -> (viewId : Bits64) -> io (Either ResidentError (ResidentEnvelope Bits64))
subscribe svc vid = withView svc vid $ \ref, st, vw => do
  let sid = st.nextId
  putView ref ({ nextId := sid + 1 } st) ({ subscribers $= SortedMap.insert sid [] } vw)
  pure (Right (viewEnv vw CovComplete ActSubscribe sid))

||| Pop queued diagnostic delta notifications for subscriber `subId`.
export
pollSubscription : HasIO io => ResidentService -> (viewId : Bits64) -> (subId : Bits64) ->
                   io (List (ResidentEnvelope DiagnosticDelta))
pollSubscription (MkResidentService ref) vid sid = liftIO $ do
  st <- readIORef ref
  case SortedMap.lookup vid st.views >>= (\vw => map (vw,) (SortedMap.lookup sid vw.subscribers)) of
    Nothing => pure []
    Just (vw, evs) => putView ref st ({ subscribers $= SortedMap.insert sid [] } vw) *> pure evs

||| Fair round-robin next-view picker (rotates `fairOrder` so no view starves).
export
nextFairView : HasIO io => ResidentService -> io (Maybe Bits64)
nextFairView (MkResidentService ref) = liftIO $ do
  st <- readIORef ref
  case st.fairOrder of
    []        => pure Nothing
    (v :: vs) => writeIORef ref ({ fairOrder := vs ++ [v] } st) *> pure (Just v)

||| Sealed, unforgeable result of a single checker run against one view generation.
data PreparedWork = CancelledBefore Bits64 | Computed (Maybe Bits64) CheckedOutcome CheckStats

||| Only `prepareCheck` can mint a `PendingCheck`; external callers cannot supply
||| synthetic diagnostics or dependency facts.
export
data PendingCheck : Type where
  MkPendingCheck :
    (owner : ContextWorld) ->
    (pViewId      : Bits64) ->
    (pEpoch       : Bits64) ->
    (pGeneration  : Bits64) ->
    (pRevision    : Bits64) ->
    (pExpectedSnap: String) ->
    (work : PreparedWork) ->
    PendingCheck

export
pendingEpoch : PendingCheck -> Bits64
pendingEpoch (MkPendingCheck _ _ ep _ _ _ _) = ep

flattenErrors : Error -> List Error
flattenErrors (AllFailed es) = concatMap (flattenErrors . snd) es
flattenErrors e = [e]



||| Phase 1 of resident checking: run `Idris.Snapshot.checkSnapshot` against the
||| view's immutable snapshot while keeping any waiter live in `inFlightWaiters`
||| so concurrent cancellation remains effective until `commitCheck`.
export
prepareCheck : ResidentService -> (viewId : Bits64) -> (waiterId : Maybe Bits64) ->
               Core (Either ResidentError PendingCheck)
prepareCheck svc vid mWid = withViewProjCore svc vid $ \ref, st, vw, proj => do
  let Nothing = mWid >>= \w => find (== w) vw.cancelledWaiters
    | Just wid => pure (Right (MkPendingCheck st.identity vid vw.epoch vw.generation vw.revision vw.snapshotId (CancelledBefore wid)))
  let Nothing = mWid >>= \w => case waiterView st w of
                  Nothing => Just (ErrInvalidWaiter w "unknown, completed, or superseded")
                  Just o  => if o /= vid then Just (ErrNotViewOwner o vid)
                             else toMaybe (not (SortedSet.contains w vw.waiters)) (ErrInvalidWaiter w "already in flight")
    | Just err => pure (Left err)
  -- Move waiter from `waiters` into `inFlightWaiters` so it stays cancellable during checking.
  let started = { waiters $= maybe id SortedSet.delete mWid
                , inFlightWaiters $= maybe id SortedSet.insert mWid } vw
  coreLift (putView ref st started)
  case vw.delivered of
    Just (_, _, _, ds) => do
      fresh <- verifyFresh proj vw.overlays vw.deleted ds
      when (not fresh) $
        coreLift (modifyIORef ref $ \s =>
          case SortedMap.lookup vid s.views of
            Nothing => s
            Just cur => if cur.generation /= vw.generation then s
                        else { views $= SortedMap.insert vid
                                 ({ waiters := SortedSet.empty
                                  , inFlightWaiters := SortedSet.empty
                                  , cancelledWaiters := []
                                  , delivered := Nothing } cur) } s)
      if not fresh && isJust mWid
        then pure (Left (ErrInvalidWaiter (fromMaybe 0 mWid) "checked inputs changed"))
        else runCheck ref started proj
    Nothing => runCheck ref started proj
  where
    mkDiag : String -> DiagSeverity -> FC -> String -> Diagnostic
    mkDiag wd sev fc txt = let rng = fcToRange wd fc in MkDiagnostic sev rng.file rng txt

    runCheck : IORef ResidentState -> ViewState -> ProjectState ->
               Core (Either ResidentError PendingCheck)
    runCheck ref vw0 proj = do
      let scope = proj.trustScope
          memHooks = MkMemoryCacheHooks
            (\modId, bk => do
               st <- coreLift (readIORef ref)
               let k = MkCacheKey scope (show modId) (buildKeyDigest bk)
               maybe (pure Nothing) (\e => let t' = st.tick + 1 in
                 coreLift (writeIORef ref ({ tick := t', cache $= SortedMap.insert k ({ lastTick := t' } e) } st) *> pure (Just e.image)))
                 (SortedMap.lookup k st.cache))
            (\modId, bk, img => coreLift (readIORef ref >>= writeIORef ref . cacheInsert (MkCacheKey scope (show modId) (buildKeyDigest bk)) img))
      (outcome, stats) <- withProjectCtxt proj $ do
        ovList <- traverse (\(nm, path, sb, _) => (,(path, sb)) <$> internModName nm) (SortedMap.toList vw0.overlays)
        delList <- traverse internModName (Prelude.toList vw0.deleted)
        rootMods <- traverse (\(nm, mf) => (,mf) <$> internModName nm) proj.rootModules
        -- Pass `Nothing` for `snap.nativeSourceKey` so `withProjectCtxt`'s session
        -- key is the sole source (preventing `combineNativeKeys` doubling).
        let snap = MkSourceSnapshot (SortedMap.fromList ovList) (SortedSet.fromList delList) Nothing
        files <- (.files) <$> get Ctxt
        update Files @{files} { snapshotReads := Just [] }
        res <- catch (Right <$> checkSnapshot snap PublishSessionOnly (MkObservableNeeds Nothing False True False) memHooks Nothing rootMods)
                     (\err => do
                        let errs = flattenErrors err
                        diags <- for errs (\e => mkDiag proj.workDir DiagError (fromMaybe EmptyFC (getErrorLoc e)) <$> Idris.Error.errorText e)
                        pure (Left (SortedSet.fromList diags)))
        case res of
          Right checked => do
            let warnDiags = map (uncurry (mkDiag proj.workDir DiagWarning)) checked.warnings
                direct = map (\m => (show m.modIdent, map (\i => show i.path) m.modImports)) checked.plan
            frozenIn <- coreLift (freezeObserved checked.observed)
            pure (CheckedOk frozenIn (SortedMap.fromList (map (map ResGraphComplete) direct)) (SortedSet.fromList warnDiags), checked.stats)
          Left errDiags => do
            let msg = maybe "check failed" (.message) (head' (Prelude.toList errDiags))
                incDeps = foldl (\acc, (m, _) => SortedMap.insert m (ResGraphIncomplete [] msg) acc) vw0.depFacts proj.rootModules
            reads <- (.snapshotReads) <$> get Files @{files}
            blank <- coreLift (freezeObserved emptyObservedClosure)
            let frozenIn = { failureReads := fromMaybe [] reads } blank
            pure (CheckedFailed frozenIn incDeps errDiags, emptyCheckStats)
      pure (Right (MkPendingCheck (the ResidentState !(coreLift (readIORef ref))).identity vid vw0.epoch vw0.generation vw0.revision vw0.snapshotId (Computed mWid outcome stats)))

||| Phase 2 of resident checking: single-owner atomic commit fence.
||| Checks in strict order so stale/late producers can NEVER clobber newer state:
|||   1. `epoch` (rejects with `ErrStaleEpoch` without touching waiters)
|||   2. `(generation, revision, expectedSnap)` (returns `CovStaleFenced` WITHOUT
|||      running `verifyFresh` and WITHOUT wiping newer `waiters`)
|||   3. waiter cancellation (returns `CovCancelled` and cleans up)
|||   4. `verifyFresh` against live disk/prefix (only for the current generation!)
export
commitCheck : ResidentService -> (expectedEpoch : Bits64) -> PendingCheck ->
              Core (Either ResidentError (ResidentEnvelope (DiagnosticDelta, CheckStats)))
commitCheck svc expEpoch (MkPendingCheck owner vid issued pGen pRev pExpected work) =
  withViewProjCore svc vid $ \ref, st, vw, proj => do
    -- 1. View-instance epoch fence
    let (mWid, reportStats) = case work of
          CancelledBefore wid => (Just wid, emptyCheckStats)
          Computed wid _ stats => (wid, stats)
    True <- sameContextWorld st.identity owner | False => pure (Left (ErrForeignCheck vid))
    if vw.epoch /= expEpoch || issued /= expEpoch then do
      coreLift (writeIORef ref ({ fencedStale $= S } st))
      pure (Left (ErrStaleEpoch expEpoch vw.epoch))
    -- 2. Strict generation/revision/snapshot fence (before any disk probe or waiter clearing!)
     else if pGen /= vw.generation || pRev /= vw.revision || pExpected /= vw.snapshotId then do
      coreLift (writeIORef ref ({ fencedStale $= S } st))
      pure (Right (viewEnv vw CovStaleFenced ActSnapshotCheck (unchangedDelta vw, reportStats)))
    -- 3. Waiter cancellation fence (catches cancels that arrived during `prepareCheck`)
     else if maybe False (\w => isJust (find (== w) vw.cancelledWaiters)) mWid then do
      let wid = fromMaybe 0 mWid
          vw' = { inFlightWaiters $= SortedSet.delete wid
                , cancelledWaiters $= filter (/= wid) } vw
      coreLift (putView ref st vw')
      pure (Right (viewEnv vw' CovCancelled ActSnapshotCheck (unchangedDelta vw', emptyCheckStats)))
    -- 4. Input freshness fence (only after fences 1–3 passed!)
     else do
      let Computed _ outcome stats = work
        | CancelledBefore wid => pure (Left (ErrInvalidWaiter wid "cancel already consumed"))
      let Nothing = mWid >>= \w => toMaybe (not (SortedSet.contains w vw.inFlightWaiters)) w
        | Just wid => pure (Left (ErrInvalidWaiter wid "no active preparation"))
      let (observedIn, cov, newDeps, newDiags, isOk) = case outcome of
            CheckedOk ins ds ws     => (ins, CovComplete, ds, ws, True)
            CheckedFailed ins ds es => (ins, CovExpandedIncompleteGraph, ds, es, False)
      fresh <- verifyFresh proj vw.overlays vw.deleted observedIn
      if not fresh then do
        let vw' = { waiters := SortedSet.empty
                  , inFlightWaiters := SortedSet.empty
                  , cancelledWaiters := []
                  , generation $= (+ 1) } vw
        coreLift (putView ref ({ fencedStale $= S } st) vw')
        pure (Right (viewEnv vw CovStaleFenced ActSnapshotCheck (unchangedDelta vw, reportStats)))
       else do
        -- Full 256-bit KT128 observation digest anchored strictly to `vw.baseSnapshot`
        -- (never prior `expected`!), making `Fail E1 -> Fail E2 -> Restore E1` deterministic.
        obsDig <- coreLift $ if isOk
                    then pure observedIn.inputsDigest
                    else failureDigest vw.baseSnapshot newDiags
        let initial = fromMaybe obsDig vw.baseInputs
        snap <- coreLift $ if obsDig == initial then pure vw.baseSnapshot else snapshotWithObs vw.baseSnapshot obsDig
        let delta = computeDelta vw.diagnostics newDiags
            env = MkEnvelope vw.projectId vid vw.epoch pRev snap cov ActSnapshotCheck delta
            resync = { coverage := CovRefusedCapacity, payload := MkDiagnosticDelta delta.active [] delta.active } env
            cap = st.limits.maxSubscriberQueue
            pushSub = \q => if cap == 0 then [] else if length q < cap then q ++ [env] else [resync]
            changed = case vw.delivered of
              Nothing => True
              Just (rev, prior, coverage, _) =>
                rev /= pRev || prior /= snap || coverage /= cov || vw.diagnostics /= newDiags
            vw' = { delivered := Just (pRev, snap, cov, observedIn)
                  , depFacts := newDeps
                  , snapshotId := snap
                  , baseInputs := Just initial
                  , generation := if changed then vw.generation + 1 else vw.generation
                  , inFlightWaiters := if changed then SortedSet.empty else maybe id SortedSet.delete mWid vw.inFlightWaiters
                  , waiters := if snap /= vw.snapshotId then SortedSet.empty else vw.waiters
                  , cancelledWaiters := if changed then [] else vw.cancelledWaiters
                  , diagnostics := newDiags
                  , subscribers := if changed then map pushSub vw.subscribers else vw.subscribers } vw
        coreLift (putView ref ({ tick $= (+ 1) } st) vw')
        pure (Right (map (, stats) env))

||| 7. `snapshot-check`: Single owner check-and-commit entry point (replaces
||| `deliverCheckedDiagnostics` and the double-`Maybe` external producer bypass).
export
snapshotCheck : ResidentService -> (viewId : Bits64) -> (waiterId : Maybe Bits64) ->
                Core (Either ResidentError (ResidentEnvelope (DiagnosticDelta, CheckStats)))
snapshotCheck svc vid mWid = do
  Right pend <- prepareCheck svc vid mWid | Left err => pure (Left err)
  commitCheck svc (pendingEpoch pend) pend

||| 8. `await-revision`: Ensure the view has checked at least `targetRev` and
||| return the verified envelope for that revision.
export
awaitRevision : ResidentService -> (viewId : Bits64) -> (targetRev : Bits64) ->
                Core (Either ResidentError (ResidentEnvelope (DiagnosticDelta, CheckStats)))
awaitRevision svc vid targetRev = withViewProjCore svc vid $ \_, _, vw, proj => do
  if targetRev > vw.revision then pure (Left (ErrFutureRevision targetRev vw.revision)) else do
    let check = \_ => map ({ action := ActAwaitRevision }) <$> snapshotCheck svc vid Nothing
    case vw.delivered of
      Just (dr, ds, dcov, dsigs) => if dr >= targetRev && !(verifyFresh proj vw.overlays vw.deleted dsigs)
        then pure (Right (MkEnvelope vw.projectId vid vw.epoch dr ds dcov ActAwaitRevision (unchangedDelta vw, emptyCheckStats)))
        else check ()
      _ => check ()

||| Exact retained-memory and queue statistics (used to verify zero view leak
||| after closing all views, and bounded cache eviction).
export
retainedStats : HasIO io => ResidentService -> io RetainedStats
retainedStats (MkResidentService ref) = liftIO $ do
  st <- readIORef ref
  let subEvs = sum (map (\(_, v) => sum (map (length . snd) (SortedMap.toList v.subscribers))) (SortedMap.toList st.views))
      mapLen : SortedMap k v -> Nat
      mapLen = length . SortedMap.toList
  pure (MkRetainedStats (mapLen st.projects) (mapLen st.views) (liveWaiters st)
          subEvs (mapLen st.cache) st.cacheBytes st.evictions st.sharedHits st.fencedStale)

||| Exact live waiters, shared keys in flight and retained cancelled IDs.
export
waiterCounts : HasIO io => ResidentService -> io (Nat, Nat, Nat)
waiterCounts (MkResidentService ref) = liftIO $ do
  st <- readIORef ref
  let canc = sum (map (\(_, v) => length v.cancelledWaiters) (SortedMap.toList st.views))
  pure (liveWaiters st, length (Prelude.toList (SortedSet.fromList (map workKey (waitedViews st)))), canc)

||| 9. `release`: Close an owned view, reclaiming all overlays, subscribers,
||| diagnostics, waiters, and its replay log immediately.
export
release : HasIO io => ResidentService -> (viewId : Bits64) -> (ownerToken : Bits64) ->
          io (Either ResidentError (ResidentEnvelope RetainedStats))
release svc vid ownerTok = withView svc vid $ \ref, st, vw =>
  if vw.ownerToken /= ownerTok then pure (Left (ErrNotViewOwner vid ownerTok)) else do
    writeIORef ref ({ views $= SortedMap.delete vid, fairOrder $= filter (/= vid) } st)
    Right . viewEnv vw CovComplete ActRelease <$> retainedStats svc

||| Export the open views' replay logs for crash-and-replay verification.
export
exportReplayLog : HasIO io => ResidentService -> io (List ReplayEntry)
exportReplayLog (MkResidentService ref) = liftIO (concatMap (toList . replayLog) . SortedMap.values . views <$> readIORef ref)

||| Bounded single-line wire frame validator enforcing `maxWireFrameBytes`
||| before parsing any wire request from local toolchain clients.
export
admitWireFrame : ResidentLimits -> String -> Either ResidentError String
admitWireFrame lim raw =
  let n : Nat = cast (stringByteLength raw) in
  if n > lim.maxWireFrameBytes then Left (ErrWireFrameTooLarge n lim.maxWireFrameBytes) else Right raw
