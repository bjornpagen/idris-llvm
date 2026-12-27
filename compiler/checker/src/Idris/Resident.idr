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

import Core.BuildKey
import Core.Directory
import Data.Buffer
import Data.Either
import Data.SortedMap
import Data.SortedSet
import Data.String
import Idris.Error
import Idris.Package.Types
import Idris.Pretty
import Idris.ProcessIdr
import Idris.REPL.Common
import Idris.REPL.Opts
import Idris.SetOptions
import Idris.Snapshot
import Idris.Syntax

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

diagKey : Diagnostic -> (DiagSeverity, String, SourceRange, String)
diagKey a = (a.severity, a.moduleIdent, a.range, a.message)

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

||| What a check read from outside its view, each with the digest it had: a
||| source file (`Left`, by path) or a package's interface (`Right`, by module).
CheckedInputs : Type
CheckedInputs = List (Either String String, Digest)

record ViewState where
  constructor MkViewState
  viewId           : Bits64
  projectId        : Bits64
  ownerToken       : Bits64
  epoch            : Bits64
  revision         : Bits64
  delivered        : Maybe (Bits64, String, Coverage, Maybe CheckedInputs)
  -- An incomplete check has a service-local observation ID, never reusable inputs.
  baseInputs       : Maybe (Either Bits64 CheckedInputs)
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
  cancelledWaiters : List Bits64
  replayLog        : SnocList ReplayEntry

record ResidentState where
  constructor MkResidentState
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

||| The views with live waiters: the shared work in flight is their `workKey`s.
waitedViews : ResidentState -> List ViewState
waitedViews = filter (not . null . Prelude.toList . waiters) . SortedMap.values . views

liveWaiters : ResidentState -> Nat
liveWaiters = sum . map (length . Prelude.toList . waiters) . waitedViews

||| The view a waiter is live in.
waiterView : ResidentState -> Bits64 -> Maybe Bits64
waiterView st wid = viewId <$> find (SortedSet.contains wid . waiters) (waitedViews st)

------------------------------------------------------------------------------
-- Deterministic Snapshot Identity (KT128 over Overlay + Tombstones + Scope)
------------------------------------------------------------------------------

hashBuf : Hasher s -> Buffer -> Int -> IO ()
hashBuf h b n = do
  updateU64LE h (cast n)
  when (n > 0) $ whenJust !(slice b 0 n) (update h)

hashStr : Hasher s -> String -> IO ()
hashStr h s =
  let n = stringByteLength s in
  if n <= 0 then updateU64LE h 0
    else do Just b <- newBuffer n | Nothing => updateU64LE h 0
            setString b 0 s *> hashBuf h b n

hashList : Hasher s -> (a -> IO ()) -> List a -> IO ()
hashList h f xs = updateU64LE h (cast (length xs)) *> traverse_ f xs

hashDig : Hasher s -> Digest -> IO ()
hashDig h d =
  let (w0, w1, w2, w3) = toWordsLE d
  in updateU64LE h w0 *> updateU64LE h w1 *> updateU64LE h w2 *> updateU64LE h w3

snapshotDigest : Bits8 -> Bits64 -> Maybe Bits64 -> TrustScope ->
                 List String -> SortedMap String (String, SourceBuf, Digest) -> SortedSet String -> IO Digest
snapshotDigest tag projId mRev scope roots overlays delSet = snd <$> withTtcInput (\_, h => do
  updateU8 h tag
  updateU64LE h projId
  whenJust mRev (updateU64LE h)
  updateU64LE h (cast scope.scopeTtcVersion)
  updateU8 h (cast (totalReqOrd scope.scopeTotalReq))
  updateU8 h (if scope.scopeNoPrelude then 1 else 0)
  updateU8 h (if scope.scopeWarningsAsErr then 1 else 0)
  updateU8 h (if scope.scopeShowShadowing then 1 else 0)
  maybe (updateU8 h 0) (\nk => updateU8 h 1 *> hashStr h nk) scope.scopeNativeSourceKey
  when (not (null roots)) (hashList h (hashStr h) roots)
  hashList h (\(m, _, _, d) => hashStr h m *> hashDig h d) (SortedMap.toList overlays)
  hashList h (hashStr h) (Prelude.toList delSet))

viewIdentity : ProjectState -> Bits64 -> SortedMap String (String, SourceBuf, Digest) -> SortedSet String -> IO (String, CacheKey)
viewIdentity proj rev ovs dels = do
  snap <- toHex <$> snapshotDigest 0x50 proj.projectId (Just rev) proj.trustScope [] ovs dels
  let roots = map fst proj.rootModules
  wdig <- snapshotDigest 0x52 proj.projectId Nothing proj.trustScope roots ovs dels
  pure (snap, MkCacheKey proj.trustScope (fastConcat (intersperse "," roots)) wdig)

sourceDigest : String -> SourceBuf -> IO Digest
sourceDigest path sb = snd <$> withTtcInput (\_, h =>
  updateU8 h 0x51 *> hashStr h path *> hashBuf h (sourceBuffer sb) (sourceLen sb))

snapshotWithInputs : String -> Either Bits64 CheckedInputs -> IO String
snapshotWithInputs base obs = toHex . snd <$> withTtcInput (\_, h => case obs of
  Left serial => updateU8 h 0x55 *> hashStr h base *> updateU64LE h serial
  Right ds => updateU8 h 0x54 *> hashStr h base *> hashList h (\(i, d) =>
    either (\p => updateU8 h 0 *> hashStr h p) (\m => updateU8 h 1 *> hashStr h m) i *> hashDig h d) ds)

------------------------------------------------------------------------------
-- Service Creation & Bounded LRU Eviction (Eviction Changes Only Latency)
------------------------------------------------------------------------------

export
newResidentService : HasIO io => ResidentLimits -> io ResidentService
newResidentService lim = liftIO $ MkResidentService <$>
  newIORef (MkResidentState lim 1 1 SortedMap.empty SortedMap.empty [] SortedMap.empty 0 0 0 0)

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


installedInputs : {auto c : Ref Ctxt Defs} -> List String -> Core CheckedInputs
installedInputs = traverse (\nm => (Right nm,) <$> (internModName nm >>= installedKey EmptyFC))

||| Whether each input still has the digest it was checked with, and no
||| local source file has appeared to shadow an installed module.
inputsUnchanged : ProjectState -> CheckedInputs -> Core Bool
inputsUnchanged proj inputs = catch (withProjectCtxt proj $ do
  let (files, mods) = partitionEithers (map fst inputs)
  sources <- for files $ \p => do
    Right sb <- coreLift (sourceFromFile p) | Left err => throw (FileErr p err)
    (Left p,) <$> coreLift (sourceDigest p sb)
  shadowed <- anyM (\nm => isJust <$> (internModName nm >>= projectSource)) mods
  pure (not shadowed && sources ++ !(installedInputs mods) == inputs)) (\_ => pure False)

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
      let vw = MkViewState vid pid ownerTok ep 0 Nothing Nothing snap snap wk SortedMap.empty
                           SortedSet.empty SortedMap.empty SortedSet.empty SortedMap.empty SortedSet.empty [] [<]
      writeIORef ref ({ nextId := vid + 1, tick := ep, views $= SortedMap.insert vid vw, fairOrder $= (++ [vid]) } st)
      pure (Right (viewEnv vw CovComplete ActViewOpen vid))

||| 3. `apply-batch`: Atomically apply a batch of file puts/deletes to an owned view,
||| advancing `revision`, updating `snapshotId`, and appending to the replay log.
export
applyBatch : HasIO io => ResidentService -> (viewId : Bits64) -> (ownerToken : Bits64) ->
             List FileEdit -> io (Either ResidentError (ResidentEnvelope Bits64))
applyBatch svc vid ownerTok edits = withViewProj svc vid $ \ref, st, vw, proj =>
  if vw.ownerToken /= ownerTok then pure (Left (ErrNotViewOwner vid ownerTok)) else do
    vwEd <- foldlM applyEdit vw edits
    let rev' = vw.revision + 1
    (snap', wk') <- viewIdentity proj rev' vwEd.overlays vwEd.deleted
    let vw' = { revision := rev', baseInputs := Nothing, baseSnapshot := snap', snapshotId := snap', workKey := wk'
              , waiters := SortedSet.empty, cancelledWaiters := []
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
      dig <- sourceDigest path sb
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

||| 5. `cancel`: Cancel a view-owned waiter or view check. Cancelling one waiter on
||| shared in-flight work preserves the shared check for remaining waiters; returns
||| `True` iff this call removed the last live waiter and work should stop.
export
cancel : HasIO io => ResidentService -> (viewId : Bits64) -> (waiterId : Bits64) ->
         io (Either ResidentError (ResidentEnvelope Bool))
cancel svc vid wid = withView svc vid $ \ref, st, vw =>
  case waiterView st wid of
    Nothing => pure (Right (viewEnv vw CovCancelled ActCancel False))
    Just owner => if owner /= vid then pure (Left (ErrNotViewOwner owner vid)) else do
      let st' = { views $= SortedMap.insert vid ({ waiters $= SortedSet.delete wid
                                                 , cancelledWaiters $= take st.limits.maxQueueDepth . (wid ::) } vw) } st
      writeIORef ref st'
      pure (Right (viewEnv vw CovCancelled ActCancel (not (any ((== vw.workKey) . workKey) (waitedViews st')))))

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

deliverChecked : ResidentService -> Bits64 -> Bits64 -> Bits64 -> String -> Coverage ->
                 SortedMap String ResidentDepFact -> SortedSet Diagnostic -> Maybe (Maybe CheckedInputs) ->
                 IO (Either ResidentError (ResidentEnvelope DiagnosticDelta))
deliverChecked svc vid expEpoch rev expected cov newDeps newDiags mSrc = withViewProj svc vid $ \ref, st, vw, proj => do
  let saved = vw.delivered >>= \(_, _, _, ds) => ds
  current <- maybe (pure True) (\ds => coreRun (inputsUnchanged proj ds) (\_ => pure False) pure) (fromMaybe saved mSrc)
  let replay = maybe False (\(r, s, c, ds) => r == rev && s == expected && c == cov && isJust ds) vw.delivered
      bad = not current || rev /= vw.revision || expected /= vw.snapshotId
            || (isNothing mSrc && not (replay && vw.diagnostics == newDiags && null (SortedMap.toList newDeps)))
  case (vw.epoch /= expEpoch, bad) of
    (True, _) => writeIORef ref ({ fencedStale $= S } st) *> pure (Left (ErrStaleEpoch expEpoch vw.epoch))
    (False, True) => do
      let vw' = if current then vw else { waiters := SortedSet.empty, cancelledWaiters := [] } vw
      putView ref ({ fencedStale $= S } st) vw'
      let (fr, fs) = maybe (vw.revision, vw.snapshotId) (\(dr, ds, _, _) => (dr, ds)) vw.delivered
      pure (Right (MkEnvelope vw.projectId vid vw.epoch fr fs CovStaleFenced ActSnapshotCheck (unchangedDelta vw)))
    (False, False) => do
      Just inputs <- pure mSrc | Nothing => pure (Right (viewEnv vw cov ActSnapshotCheck (unchangedDelta vw)))
      -- Deterministic content-addressed failure observation key (independent of st.tick).
      failDig <- snd <$> withTtcInput (\_, h => do
            updateU8 h 0x56
            hashStr h expected
            hashList h (\d => hashStr h d.moduleIdent *> hashStr h d.message) (Prelude.toList newDiags))
      let obs = maybe (Left (let (w0, _, _, _) = toWordsLE failDig in w0)) Right inputs
          initial = fromMaybe obs vw.baseInputs
          sameErr = isNothing inputs && isNothing saved && isJust vw.baseInputs && vw.diagnostics == newDiags
      snap <- if sameErr then pure expected else if obs == initial then pure vw.baseSnapshot else snapshotWithInputs vw.baseSnapshot obs
      let delta = computeDelta vw.diagnostics newDiags
          env = MkEnvelope vw.projectId vid vw.epoch rev snap cov ActSnapshotCheck delta
          resync = { coverage := CovRefusedCapacity, payload := MkDiagnosticDelta delta.active [] delta.active } env
          cap = st.limits.maxSubscriberQueue
          pushSub = \q => if cap == 0 then [] else if length q < cap then q ++ [env] else [resync]
          vw' = { delivered := Just (rev, snap, cov, inputs), depFacts := newDeps, snapshotId := snap, baseInputs := Just initial
                , waiters $= (if expected == snap then id else const SortedSet.empty)
                , diagnostics := newDiags, subscribers $= (if sameErr then id else map pushSub) } vw
      putView ref ({ tick $= (+ 1) } st) vw' *> pure (Right env)

||| Only a verified, unchanged result can be acknowledged externally. A caller
||| cannot supply dependency facts or replace diagnostics issued by the checker.
export
deliverCheckedDiagnostics : HasIO io => ResidentService -> (viewId, expectedEpoch, checkedRev : Bits64) ->
                            (checkedSnap : String) -> Coverage -> SortedMap String ResidentDepFact ->
                            SortedSet Diagnostic -> io (Either ResidentError (ResidentEnvelope DiagnosticDelta))
deliverCheckedDiagnostics svc vid ep rev snap cov deps diags = liftIO (deliverChecked svc vid ep rev snap cov deps diags Nothing)

||| 7. `snapshot-check`: Check the view's current immutable snapshot through the
||| unified `Idris.Snapshot.checkSnapshot` pipeline, sharing the bounded
||| `TrustScope`-keyed in-memory TTC cache and emitting exact `added`/`cleared`
||| diagnostic deltas with zero disk TTC writes.
export
snapshotCheck : ResidentService -> (viewId : Bits64) -> (waiterId : Maybe Bits64) ->
                Core (Either ResidentError (ResidentEnvelope (DiagnosticDelta, CheckStats)))
snapshotCheck svc vid mWid = withViewProjCore svc vid $ \ref, st, vw, proj => do
  let Nothing = mWid >>= \w => find (== w) vw.cancelledWaiters
    | Just wid => do
        coreLift (putView ref st ({ cancelledWaiters $= filter (/= wid) } vw))
        pure (Right (viewEnv vw CovCancelled ActSnapshotCheck (unchangedDelta vw, emptyCheckStats)))
  let Nothing = mWid >>= \w => case waiterView st w of
                  Nothing => Just (ErrInvalidWaiter w "unknown, completed, or superseded")
                  Just o  => toMaybe (o /= vid) (ErrNotViewOwner o vid)
    | Just err => pure (Left err)
  -- The one owner is here until the answer is made, so the waiter's credit is
  -- returned now, whichever way the check ends.
  let started = { waiters $= maybe id SortedSet.delete mWid } vw
      check = coreLift (putView ref st started) *> runCheck ref started proj
  case vw.delivered of
    Just (_, _, _, Just ds) => if !(inputsUnchanged proj ds) then check else do
      let cleared = { waiters := SortedSet.empty, cancelledWaiters := [], delivered $= map (\(r, s, c, _) => (r, s, c, Nothing)) } vw
      coreLift (putView ref st cleared)
      maybe (runCheck ref cleared proj) (\w => pure (Left (ErrInvalidWaiter w "checked inputs changed"))) mWid
    _ => check
  where
    mkDiag : String -> DiagSeverity -> FC -> String -> Diagnostic
    mkDiag wd sev fc txt = let rng = fcToRange wd fc in MkDiagnostic sev rng.file rng txt

    runCheck : IORef ResidentState -> ViewState -> ProjectState ->
               Core (Either ResidentError (ResidentEnvelope (DiagnosticDelta, CheckStats)))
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
      ((cov, deps, diagSet), stats, mInputs) <- withProjectCtxt proj $ do
        ovList <- traverse (\(nm, path, sb, _) => (,(path, sb)) <$> internModName nm) (SortedMap.toList vw0.overlays)
        delList <- traverse internModName (Prelude.toList vw0.deleted)
        rootMods <- traverse (\(nm, mf) => (,mf) <$> internModName nm) proj.rootModules
        let snap = MkSourceSnapshot (SortedMap.fromList ovList) (SortedSet.fromList delList) scope.scopeNativeSourceKey
        res <- catch (Right <$> checkSnapshot snap PublishSessionOnly (MkObservableNeeds Nothing False True) memHooks Nothing rootMods)
                     (\err => Left . mkDiag proj.workDir DiagError (fromMaybe EmptyFC (getErrorLoc err)) <$> Idris.Error.errorText err)
        case res of
          Right checked => do
            let warnDiags = map (uncurry (mkDiag proj.workDir DiagWarning)) checked.warnings
                direct = map (\m => (show m.modIdent, map (\i => show i.path) m.modImports)) checked.plan
                instNames = Prelude.toList (difference (SortedSet.fromList (concatMap snd direct)) (SortedSet.fromList (map fst direct)))
            sources <- for (filter (not . fromOverlay) checked.plan) $ \m =>
              (Left m.modFile,) <$> coreLift (sourceDigest m.modFile m.modSource)
            inputs <- (sources ++) <$> installedInputs instNames
            pure ((CovComplete, SortedMap.fromList (map (map ResGraphComplete) direct), SortedSet.fromList warnDiags), checked.stats, Just inputs)
          Left errDiag => do
            let incDeps = foldl (\acc, (m, _) => SortedMap.insert m (ResGraphIncomplete [] errDiag.message) acc) vw0.depFacts proj.rootModules
            pure ((CovExpandedIncompleteGraph, incDeps, SortedSet.singleton errDiag), emptyCheckStats, Nothing)
      map (map (\d => (d, stats))) <$>
        coreLift (deliverChecked svc vid vw0.epoch vw0.revision vw0.snapshotId cov deps diagSet (Just mInputs))

||| 8. `await-revision`: Ensure the view has checked at least `targetRev` and
||| return the verified envelope for that revision.
export
awaitRevision : ResidentService -> (viewId : Bits64) -> (targetRev : Bits64) ->
                Core (Either ResidentError (ResidentEnvelope (DiagnosticDelta, CheckStats)))
awaitRevision svc vid targetRev = withViewProjCore svc vid $ \_, _, vw, proj => do
  if targetRev > vw.revision then pure (Left (ErrFutureRevision targetRev vw.revision)) else do
    let check = \_ => map ({ action := ActAwaitRevision }) <$> snapshotCheck svc vid Nothing
    case vw.delivered of
      Just (dr, ds, dcov, Just dsigs) => if dr >= targetRev && !(inputsUnchanged proj dsigs)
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
