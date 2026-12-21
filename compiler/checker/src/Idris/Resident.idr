-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| Typed resident snapshot checker library and bounded wire adapter
||| (`neon/01-idris-llvm.md`).
|||
||| Operations:
|||   project-open, view-open, apply-batch, snapshot-check, affected-modules,
|||   subscribe, await-revision, cancel, release.
|||
||| Invariants enforced by representation:
||| - Every reply is a `ResidentEnvelope a` naming `project`, `view`, `epoch`,
|||   `revision`, `snapshot`, `coverage`, and `action`.
||| - One mutable owner (`ownerToken`) per open view; non-owners cannot mutate
|||   or release a view.
||| - Immutable TTC reuse is keyed by explicit `(TrustScope, ModuleIdent, BuildKey)`.
||| - Diagnostics report exact `added` and `cleared` deltas with source ranges
|||   and explicit coordinate convention.
||| - Dependency facts are conservative: any incomplete graph edge expands checking
|||   and reports `CovExpandedIncompleteGraph`.
||| - Bounded queues, bounded LRU image cache (eviction changes only latency),
|||   fair round-robin scheduling, shared in-flight work with cancellable waiters,
|||   reverse-completion-order fencing, crash/replay log, and zero view retention
|||   after closing all views.
module Idris.Resident

import Core.BuildKey
import Core.Context
import Core.Core
import Core.Directory
import Core.FC
import Core.Name.Namespace
import Core.Options
import Data.Buffer
import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.SortedSet
import Data.String
import Hash.KT128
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

public export
Eq ActionKind where
  a == b = show a == show b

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

public export
Eq Coverage where
  a == b = show a == show b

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

public export
Eq DiagSeverity where
  a == b = show a == show b

public export
Ord DiagSeverity where
  compare a b = compare (show a) (show b)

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
  buildKey : BuildKey

public export
Eq CacheKey where
  a == b = a.scope == b.scope && a.modName == b.modName && a.buildKey == b.buildKey

public export
Ord CacheKey where
  compare a b = compare (a.scope, a.modName, a.buildKey) (b.scope, b.modName, b.buildKey)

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

InstalledDeps : Type
InstalledDeps = List (String, Digest)

record ViewState where
  constructor MkViewState
  viewId           : Bits64
  projectId        : Bits64
  ownerToken       : Bits64
  epoch            : Bits64
  revision         : Bits64
  delivered        : Maybe (Bits64, String, Coverage, Maybe InstalledDeps)
  baseInstalled    : Maybe InstalledDeps
  baseSnapshot     : String
  snapshotId       : String
  workKey          : CacheKey
  overlays         : SortedMap String (String, SourceBuf)
  overlayTextHash  : SortedMap String Digest
  deleted          : SortedSet String
  depFacts         : SortedMap String ResidentDepFact
  diagnostics      : SortedSet Diagnostic
  subscribers      : SortedMap Bits64 (List (ResidentEnvelope DiagnosticDelta))
  cancelledWaiters : List Bits64

record WaiterEntry where
  constructor MkWaiterEntry
  waiterView     : Bits64
  waiterEpoch    : Bits64
  waiterRevision : Bits64
  waiterSnapshot : String
  waiterKey      : CacheKey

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
  inFlight    : SortedMap CacheKey (List Bits64)      -- shared key -> live waiter IDs
  waiterToKey : SortedMap Bits64 WaiterEntry          -- waiterId -> authorized view/rev/key binding
  sharedHits  : Nat
  fencedStale : Nat
  replayLog   : List ReplayEntry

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
withViewProjCore (MkResidentService ref) vid k = do
  st <- coreLift (readIORef ref)
  Just vw <- pure (SortedMap.lookup vid st.views) | Nothing => pure (Left (ErrUnknownView vid))
  Just proj <- pure (SortedMap.lookup vw.projectId st.projects) | Nothing => pure (Left (ErrUnknownProject vw.projectId))
  k ref st vw proj

viewEnv : ViewState -> Coverage -> ActionKind -> a -> ResidentEnvelope a
viewEnv vw = MkEnvelope vw.projectId vw.viewId vw.epoch vw.revision vw.snapshotId

unchangedDelta : ViewState -> DiagnosticDelta
unchangedDelta vw = MkDiagnosticDelta [] [] (SortedSet.toList vw.diagnostics)

detachWaiter : Bits64 -> CacheKey -> ResidentState -> (Bool, ResidentState)
detachWaiter wid key st =
  let rem = filter (/= wid) (fromMaybe [] (SortedMap.lookup key st.inFlight))
      stop = null rem
      inFl' = if stop then SortedMap.delete key st.inFlight else SortedMap.insert key rem st.inFlight
  in (stop, { inFlight := inFl', waiterToKey $= SortedMap.delete wid } st)

detachViewWaiters : Bits64 -> ResidentState -> ResidentState
detachViewWaiters vid st =
  foldl (\acc, (wid, e) => if e.waiterView == vid then snd (detachWaiter wid e.waiterKey acc) else acc)
        st (SortedMap.toList st.waiterToKey)

recordCancelled : Nat -> Bits64 -> List Bits64 -> List Bits64
recordCancelled cap wid xs = take cap (wid :: filter (/= wid) xs)

data WaiterAuth
  = AuthUnregistered
  | AuthCancelled Bits64
  | AuthLive Bits64 WaiterEntry

authorizeWaiter : ResidentState -> ViewState -> ProjectState -> Maybe Bits64 -> Either ResidentError WaiterAuth
authorizeWaiter _ _ _ Nothing = Right AuthUnregistered
authorizeWaiter st vw proj (Just wid) =
  if elem wid vw.cancelledWaiters then Right (AuthCancelled wid)
  else case SortedMap.lookup wid st.waiterToKey of
    Nothing => Left (ErrInvalidWaiter wid "unknown, completed, or superseded")
    Just e  =>
      if e.waiterView /= vw.viewId || e.waiterEpoch /= vw.epoch then Left (ErrNotViewOwner e.waiterView vw.viewId)
      else if e.waiterRevision /= vw.revision || e.waiterSnapshot /= vw.snapshotId then Left (ErrInvalidWaiter wid "stale revision or snapshot")
      else if e.waiterKey.scope /= proj.trustScope then Left (ErrInvalidWaiter wid "trust scope mismatch")
      else if e.waiterKey /= vw.workKey then Left (ErrInvalidWaiter wid "cache key mismatch")
      else Right (AuthLive wid e)

completeWaiter : IORef ResidentState -> Bits64 -> Bits64 -> Bits64 -> String -> WaiterAuth -> IO Bool
completeWaiter ref vid ep rev baseSnap (AuthLive wid _) = do
  st <- readIORef ref
  case (SortedMap.lookup vid st.views, SortedMap.lookup wid st.waiterToKey) of
    (Just vw, _) =>
      if elem wid vw.cancelledWaiters
        then putView ref st ({ cancelledWaiters $= filter (/= wid) } vw) *> pure False
        else case SortedMap.lookup wid st.waiterToKey of
          Just e  => writeIORef ref (snd (detachWaiter wid e.waiterKey st))
                     *> pure (vw.epoch == ep && vw.revision == rev && vw.baseSnapshot == baseSnap && e.waiterView == vid)
          Nothing => pure False
    (Nothing, Just e) => writeIORef ref (snd (detachWaiter wid e.waiterKey st)) *> pure False
    (Nothing, Nothing) => pure False
completeWaiter _ _ _ _ _ _ = pure True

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
                 List String -> SortedMap String Digest -> SortedSet String -> IO Digest
snapshotDigest tag projId mRev scope roots ovHashes delSet = snd <$> withTtcInput (\_, h => do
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
  hashList h (\(m, d) => hashStr h m *> hashDig h d) (SortedMap.toList ovHashes)
  hashList h (hashStr h) (SortedSet.toList delSet))

viewIdentity : ProjectState -> Bits64 -> SortedMap String Digest -> SortedSet String -> IO (String, CacheKey)
viewIdentity proj rev ovs dels = do
  snap <- toHex <$> snapshotDigest 0x50 proj.projectId (Just rev) proj.trustScope [] ovs dels
  let roots = map fst proj.rootModules
  wdig <- snapshotDigest 0x52 proj.projectId Nothing proj.trustScope roots ovs dels
  pure (snap, MkCacheKey proj.trustScope (fastConcat (intersperse "," roots)) (buildKeyFromDigest wdig))

snapshotWithInstalled : String -> Maybe InstalledDeps -> IO String
snapshotWithInstalled baseSnap mInst = toHex . snd <$> withTtcInput (\_, h => do
  updateU8 h (if isJust mInst then 0x54 else 0x55)
  hashStr h baseSnap
  whenJust mInst (hashList h (\(m, d) => hashStr h m *> hashDig h d)))

hashOverlayBuf : SourceBuf -> IO Digest
hashOverlayBuf sb = snd <$> withTtcInput (\_, h => updateU8 h 0x51 *> hashBuf h (sourceBuffer sb) (sourceLen sb))

------------------------------------------------------------------------------
-- Service Creation & Bounded LRU Eviction (Eviction Changes Only Latency)
------------------------------------------------------------------------------

export
newResidentService : HasIO io => ResidentLimits -> io ResidentService
newResidentService lim = liftIO $ MkResidentService <$>
  newIORef (MkResidentState lim 1 1 SortedMap.empty SortedMap.empty []
              SortedMap.empty 0 0 SortedMap.empty SortedMap.empty 0 0 [])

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
  in (SortedSet.toList (bfs rev seeds SortedSet.empty), cov)
  where
    bfs : SortedMap String (List String) -> List String -> SortedSet String -> SortedSet String
    bfs _ [] vis = vis
    bfs rev (m :: ms) vis =
      if SortedSet.contains m vis then bfs rev ms vis
      else bfs rev (fromMaybe [] (SortedMap.lookup m rev) ++ ms) (SortedSet.insert m vis)

------------------------------------------------------------------------------
-- Diagnostic Delta Construction & FC Coordinate Normalization
------------------------------------------------------------------------------

warningLoc : Warning -> FC
warningLoc (ParserWarning fc _)               = fc
warningLoc (UnreachableClause fc _ _)         = fc
warningLoc (ShadowingGlobalDefs fc _)         = fc
warningLoc (IncompatibleVisibility loc _ _ _) = loc
warningLoc (ShadowingLocalBindings fc _)      = fc
warningLoc (Deprecated fc _ fcAndName)        = fromMaybe fc (fst <$> fcAndName)
warningLoc (GenericWarn fc _)                 = fc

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
  MkDiagnosticDelta (SortedSet.toList (difference next prev))
                    (SortedSet.toList (difference prev next))
                    (SortedSet.toList next)

------------------------------------------------------------------------------
-- Checker Context & Validated Installed-Dependency Identity
------------------------------------------------------------------------------

internModName : {auto c : Ref Ctxt Defs} -> String -> Core ModuleIdent
internModName nm = nsAsModuleIdent . nsOf <$> traverse intern (forget (Data.String.split (== '.') nm))

withProjectCtxt : ProjectState ->
                  ({auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} -> {auto o : Ref ROpts REPLOpts} -> Core a) ->
                  Core a
withProjectCtxt proj k = do
  let scope = proj.trustScope
  c <- newRef Ctxt !initDefs
  s <- newRef Syn initSyntax
  o <- newRef ROpts (Idris.REPL.Opts.defaultOpts NoneLvl)
  setWorkingDir proj.workDir
  setSourceDir proj.sourceDir
  whenJust proj.prefixDir $ \pdir => do
    setPrefix pdir
    pkgGlobalDirectory >>= addPackageSearchPath
    for_ ["prelude", "base"] $ \pn =>
      whenJust (head' !(findPkgDirs pn anyBounds)) (\(dir, ver) => addPackageDir (MkPackageDir pn ver dir))
  traverse_ addPackageDir proj.pkgDirs
  updateSession ({ noprelude := scope.scopeNoPrelude, totalReq := scope.scopeTotalReq
                 , warningsAsErrors := scope.scopeWarningsAsErr, showShadowingWarning := scope.scopeShowShadowing })
  k

collectInstalled : {auto c : Ref Ctxt Defs} -> List String -> Core InstalledDeps
collectInstalled mods = do
  defs <- get Ctxt
  extDirs <- extraSearchDirectories
  seen <- coreLift (newIORef SortedMap.empty)
  traverse (\nm => (nm,) <$> (internModName nm >>= installedKey defs.files defs.gamma.idents extDirs seen EmptyFC)) mods

verifyInstalled : ProjectState -> InstalledDeps -> Core Bool
verifyInstalled proj expected = catch (withProjectCtxt proj $ do
  actual <- collectInstalled (map fst expected)
  pure (actual == expected)) (\_ => pure False)

------------------------------------------------------------------------------
-- Core 9 Resident Operations
------------------------------------------------------------------------------

||| 1. `project-open`: Register a project workspace and explicit trust scope.
export
projectOpen : HasIO io => ResidentService -> (workDir : String) -> (sourceDir : Maybe String) ->
              (prefixDir : Maybe String) -> (pkgDirs : List PackageDir) -> TrustScope ->
              (rootModules : List (String, Maybe String)) -> io (Either ResidentError (ResidentEnvelope Bits64))
projectOpen (MkResidentService ref) workDir sourceDir prefixDir pkgDirs scope roots = liftIO $ do
  st <- readIORef ref
  if length (SortedMap.toList st.projects) >= st.limits.maxProjects
    then pure (Left (ErrCapacityExceeded "maxProjects reached"))
    else do
      let pid = st.nextId
          proj = MkProjectState pid workDir sourceDir prefixDir pkgDirs scope roots
      writeIORef ref ({ nextId := pid + 1, projects $= SortedMap.insert pid proj } st)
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
      let vw = MkViewState vid pid ownerTok ep 0 Nothing Nothing snap snap wk SortedMap.empty SortedMap.empty
                           SortedSet.empty SortedMap.empty SortedSet.empty SortedMap.empty []
      writeIORef ref ({ nextId := vid + 1, tick := ep, views $= SortedMap.insert vid vw, fairOrder $= (++ [vid]) } st)
      pure (Right (viewEnv vw CovComplete ActViewOpen vid))

||| 3. `apply-batch`: Atomically apply a batch of file puts/deletes to an owned view,
||| advancing `revision`, updating `SnapshotId`, and appending to the replay log.
export
applyBatch : HasIO io => ResidentService -> (viewId : Bits64) -> (ownerToken : Bits64) ->
             List FileEdit -> io (Either ResidentError (ResidentEnvelope Bits64))
applyBatch svc vid ownerTok edits = withViewProj svc vid $ \ref, st, vw, proj =>
  if vw.ownerToken /= ownerTok then pure (Left (ErrNotViewOwner vid ownerTok)) else do
    vwEd <- foldlM applyEdit vw edits
    let rev' = vw.revision + 1
    (snap', wk') <- viewIdentity proj rev' vwEd.overlayTextHash vwEd.deleted
    let vw' = { revision := rev', baseInstalled := Nothing, baseSnapshot := snap', snapshotId := snap', workKey := wk', cancelledWaiters := [] } vwEd
        entry = MkReplayEntry vw.projectId vid ownerTok rev' edits
    writeIORef ref ({ views $= SortedMap.insert vid vw', replayLog $= (++ [entry]) } (detachViewWaiters vid st))
    pure (Right (viewEnv vw' CovComplete ActApplyBatch rev'))
  where
    applyEdit : ViewState -> FileEdit -> IO ViewState
    applyEdit v (EditPut ident path txt) = do
      sb <- sourceFromString txt
      dig <- hashOverlayBuf sb
      pure ({ overlays $= SortedMap.insert ident (path, sb), overlayTextHash $= SortedMap.insert ident dig
            , deleted $= SortedSet.delete ident } v)
    applyEdit v (EditDelete ident) =
      pure ({ overlays $= SortedMap.delete ident, overlayTextHash $= SortedMap.delete ident
            , deleted $= SortedSet.insert ident } v)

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
registerWaiter svc vid key = withViewProj svc vid $ \ref, st, vw, proj =>
  if key.scope /= proj.trustScope then pure (Left (ErrInvalidWaiter 0 "trust scope mismatch"))
  else if length (SortedMap.toList st.waiterToKey) >= st.limits.maxQueueDepth
    then pure (Left (ErrCapacityExceeded "maxQueueDepth reached"))
    else do
      let wid = st.nextId
          existing = fromMaybe [] (SortedMap.lookup key st.inFlight)
          joined = not (null existing)
          entry = MkWaiterEntry vid vw.epoch vw.revision vw.snapshotId key
      writeIORef ref ({ nextId := wid + 1, inFlight $= SortedMap.insert key (wid :: existing)
                      , waiterToKey $= SortedMap.insert wid entry, sharedHits $= (if joined then S else id) } st)
      pure (Right (wid, joined))

||| 5. `cancel`: Cancel a view-owned waiter or view check. Cancelling one waiter on
||| shared in-flight work preserves the shared check for remaining waiters; returns
||| `True` iff this call removed the last live waiter and work should stop.
export
cancel : HasIO io => ResidentService -> (viewId : Bits64) -> (waiterId : Bits64) ->
         io (Either ResidentError (ResidentEnvelope Bool))
cancel svc vid wid = withView svc vid $ \ref, st, vw =>
  case SortedMap.lookup wid st.waiterToKey of
    Just e =>
      if e.waiterView /= vid then pure (Left (ErrNotViewOwner e.waiterView vid))
      else do
        let (stopWork, st1) = detachWaiter wid e.waiterKey st
        putView ref st1 ({ cancelledWaiters $= recordCancelled st.limits.maxQueueDepth wid } vw)
        pure (Right (viewEnv vw CovCancelled ActCancel stopWork))
    Nothing => pure (Right (viewEnv vw CovCancelled ActCancel False))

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
                 SortedMap String ResidentDepFact -> SortedSet Diagnostic -> Maybe (Maybe InstalledDeps) ->
                 IO (Either ResidentError (ResidentEnvelope DiagnosticDelta))
deliverChecked svc vid expEpoch rev snap cov newDeps newDiags mSrc = withViewProj svc vid $ \ref, st, vw, proj => do
  prefOk <- case (mSrc, vw.delivered) of
    (Nothing, Just (_, _, _, Just savedDigs)) => coreRun (verifyInstalled proj savedDigs) (\_ => pure False) pure
    _ => pure True
  let bad = not prefOk || rev /= vw.revision || snap /= vw.snapshotId
            || maybe False (\(dr, _, _, _) => rev < dr) vw.delivered
  case (vw.epoch /= expEpoch, bad) of
    (True, _) => writeIORef ref ({ fencedStale $= S } st) *> pure (Left (ErrStaleEpoch expEpoch vw.epoch))
    (False, True) => do
      let st' = if prefOk then st else { views $= SortedMap.insert vid ({ cancelledWaiters := [] } vw) } (detachViewWaiters vid st)
      writeIORef ref ({ fencedStale $= S } st')
      let (fr, fs) = maybe (vw.revision, vw.snapshotId) (\(dr, ds, _, _) => (dr, ds)) vw.delivered
      pure (Right (MkEnvelope vw.projectId vid vw.epoch fr fs CovStaleFenced ActSnapshotCheck (unchangedDelta vw)))
    (False, False) => do
      let delta = computeDelta vw.diagnostics newDiags
          env = MkEnvelope vw.projectId vid vw.epoch rev snap cov ActSnapshotCheck delta
          resync = MkEnvelope vw.projectId vid vw.epoch rev snap CovRefusedCapacity ActSnapshotCheck
                     (MkDiagnosticDelta delta.active [] delta.active)
          cap = st.limits.maxSubscriberQueue
          pushSub = \q => if cap == 0 then [] else if length q < cap then q ++ [env] else [resync]
          sameErr = cov == CovExpandedIncompleteGraph && vw.diagnostics == newDiags
                    && maybe False (\(dr, ds, dc, _) => dr == rev && ds == snap && dc == cov) vw.delivered
          vw' = { delivered := Just (rev, snap, cov, fromMaybe Nothing mSrc), depFacts := newDeps
                , diagnostics := newDiags, subscribers $= (if sameErr then id else map pushSub) } vw
      putView ref st vw' *> pure (Right env)

||| Fence and publish a revision's check result (rejecting stale epochs, wrong
||| snapshots, or stale/reverse-order revisions so newer diagnostics are never overwritten).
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
snapshotCheck svc vid mWid = withViewProjCore svc vid $ \ref, stInit, vwInit, proj => do
  (st0, vw0) <- case vwInit.delivered of
    Just (_, _, _, Just savedDigs) =>
      if !(verifyInstalled proj savedDigs) then pure (stInit, vwInit) else do
        snapInv <- coreLift (snapshotWithInstalled vwInit.baseSnapshot Nothing)
        let vw' = { snapshotId := snapInv, cancelledWaiters := [] } vwInit
            st' = { views $= SortedMap.insert vid vw' } (detachViewWaiters vid stInit)
        coreLift (writeIORef ref st')
        pure (st', vw')
    _ => pure (stInit, vwInit)
  case authorizeWaiter st0 vw0 proj mWid of
    Left err => pure (Left err)
    Right (AuthCancelled wid) => do
      coreLift (putView ref st0 ({ cancelledWaiters $= filter (/= wid) } vw0))
      pure (Right (viewEnv vw0 CovCancelled ActSnapshotCheck (unchangedDelta vw0, emptyCheckStats)))
    Right auth => catch (runCheck ref vw0 proj auth)
                        (\err => do
                          coreLift (ignore (completeWaiter ref vid vw0.epoch vw0.revision vw0.baseSnapshot auth))
                          throw err)
  where
    depList : DepGraphFact -> List ModuleIdent
    depList (GraphComplete ds)     = ds
    depList (GraphIncomplete ds _) = ds

    toResDepFact : DepGraphFact -> ResidentDepFact
    toResDepFact (GraphComplete ds)     = ResGraphComplete (map show ds)
    toResDepFact (GraphIncomplete ds e) = ResGraphIncomplete (map show ds) e

    mkDiag : String -> DiagSeverity -> FC -> String -> Diagnostic
    mkDiag wd sev fc txt = let rng = fcToRange wd fc in MkDiagnostic sev rng.file rng txt

    runCheck : IORef ResidentState -> ViewState -> ProjectState -> WaiterAuth ->
               Core (Either ResidentError (ResidentEnvelope (DiagnosticDelta, CheckStats)))
    runCheck ref vw0 proj auth = do
      let scope = proj.trustScope
          memHooks = MkMemoryCacheHooks
            (\modId, bk => do
               st <- coreLift (readIORef ref)
               let k = MkCacheKey scope (show modId) bk
               maybe (pure Nothing) (\e => let t' = st.tick + 1 in
                 coreLift (writeIORef ref ({ tick := t', cache $= SortedMap.insert k ({ lastTick := t' } e) } st) *> pure (Just e.image)))
                 (SortedMap.lookup k st.cache))
            (\modId, img => coreLift (readIORef ref >>= writeIORef ref . cacheInsert (MkCacheKey scope (show modId) img.buildKey) img))
      withProjectCtxt proj $ do
        ovList <- traverse (\(nm, val) => (,val) <$> internModName nm) (SortedMap.toList vw0.overlays)
        delList <- traverse internModName (SortedSet.toList vw0.deleted)
        rootMods <- traverse (\(nm, mf) => (,mf) <$> internModName nm) proj.rootModules
        let snap = MkSourceSnapshot (SortedMap.fromList ovList) (SortedSet.fromList delList) scope.scopeNativeSourceKey
        res <- catch (Right <$> checkSnapshot snap PublishSessionOnly (MkObservableNeeds Nothing False True) memHooks Nothing rootMods)
                     (\err => Left . mkDiag proj.workDir DiagError (fromMaybe EmptyFC (getErrorLoc err)) <$> Idris.Error.errorText err)
        ((cov, deps, diagSet), (stats, mInst, baseInst', effSnap)) <- case res of
          Right checked => do
            warnDiags <- traverse (\w => mkDiag proj.workDir DiagWarning (warningLoc w) . render <$> displayWarning w) checked.warnings
            let strDeps = SortedMap.fromList (map (\(m, df) => (show m, toResDepFact df)) (SortedMap.toList checked.depFacts))
                locals = SortedSet.fromList (map fst (SortedMap.toList checked.buildKeys))
                instNames = SortedSet.toList (SortedSet.fromList (mapMaybe (\d => if SortedSet.contains d locals then Nothing else Just (show d))
                              (concatMap (depList . snd) (SortedMap.toList checked.depFacts))))
            instDigs <- collectInstalled instNames
            let bInst = fromMaybe instDigs vw0.baseInstalled
            eff <- if instDigs == bInst then pure vw0.baseSnapshot else coreLift (snapshotWithInstalled vw0.baseSnapshot (Just instDigs))
            pure ((CovComplete, strDeps, SortedSet.fromList warnDiags), (checked.stats, Just instDigs, Just bInst, eff))
          Left errDiag => do
            let incDeps = foldl (\acc, (m, _) => SortedMap.insert m (ResGraphIncomplete [] errDiag.message) acc) vw0.depFacts proj.rootModules
            eff <- if isJust vw0.baseInstalled then coreLift (snapshotWithInstalled vw0.baseSnapshot Nothing) else pure vw0.baseSnapshot
            pure ((CovExpandedIncompleteGraph, incDeps, SortedSet.singleton errDiag), (emptyCheckStats, Nothing, vw0.baseInstalled, eff))
        stillAuth <- coreLift (completeWaiter ref vid vw0.epoch vw0.revision vw0.baseSnapshot auth)
        if not stillAuth
          then pure (Right (viewEnv vw0 CovCancelled ActSnapshotCheck (unchangedDelta vw0, emptyCheckStats)))
          else do
            coreLift $ do
              stCur <- readIORef ref
              whenJust (SortedMap.lookup vid stCur.views) $ \vwCur =>
                when (vwCur.epoch == vw0.epoch && vwCur.revision == vw0.revision && vwCur.baseSnapshot == vw0.baseSnapshot) $
                  putView ref stCur ({ snapshotId := effSnap, baseInstalled := baseInst' } vwCur)
            map (map (\d => (d, stats))) <$>
              coreLift (deliverChecked svc vid vw0.epoch vw0.revision effSnap cov deps diagSet (Just mInst))

||| 8. `await-revision`: Ensure the view has checked at least `targetRev` and
||| return the verified envelope for that revision.
export
awaitRevision : ResidentService -> (viewId : Bits64) -> (targetRev : Bits64) ->
                Core (Either ResidentError (ResidentEnvelope (DiagnosticDelta, CheckStats)))
awaitRevision svc vid targetRev = withViewProjCore svc vid $ \_, _, vw, proj =>
  case vw.delivered of
    Just (dr, ds, dcov, Just savedDigs) =>
      if dr >= targetRev && vw.revision >= targetRev && !(verifyInstalled proj savedDigs)
        then pure (Right (MkEnvelope vw.projectId vid vw.epoch dr ds dcov ActAwaitRevision (unchangedDelta vw, emptyCheckStats)))
        else map ({ action := ActAwaitRevision }) <$> snapshotCheck svc vid Nothing
    _ => map ({ action := ActAwaitRevision }) <$> snapshotCheck svc vid Nothing

||| Exact retained-memory and queue statistics (used to verify zero view leak
||| after closing all views, and bounded cache eviction).
export
retainedStats : HasIO io => ResidentService -> io RetainedStats
retainedStats (MkResidentService ref) = liftIO $ do
  st <- readIORef ref
  let subEvs = sum (map (\(_, v) => sum (map (length . snd) (SortedMap.toList v.subscribers))) (SortedMap.toList st.views))
      mapLen : SortedMap k v -> Nat
      mapLen = length . SortedMap.toList
  pure (MkRetainedStats (mapLen st.projects) (mapLen st.views) (mapLen st.waiterToKey)
          subEvs (mapLen st.cache) st.cacheBytes st.evictions st.sharedHits st.fencedStale)

||| Exact live waiter mappings (`waiterToKey`, `inFlight` keys) and retained cancelled IDs.
export
waiterCounts : HasIO io => ResidentService -> io (Nat, Nat, Nat)
waiterCounts (MkResidentService ref) = liftIO $ do
  st <- readIORef ref
  let canc = sum (map (\(_, v) => length v.cancelledWaiters) (SortedMap.toList st.views))
  pure (length (SortedMap.toList st.waiterToKey), length (SortedMap.toList st.inFlight), canc)

||| 9. `release`: Close an owned view, reclaiming all overlays, subscribers,
||| diagnostics, and view waiters immediately.
export
release : HasIO io => ResidentService -> (viewId : Bits64) -> (ownerToken : Bits64) ->
          io (Either ResidentError (ResidentEnvelope RetainedStats))
release svc vid ownerTok = withView svc vid $ \ref, st, vw =>
  if vw.ownerToken /= ownerTok then pure (Left (ErrNotViewOwner vid ownerTok)) else do
    writeIORef ref ({ views $= SortedMap.delete vid, fairOrder $= filter (/= vid) } (detachViewWaiters vid st))
    Right . viewEnv vw CovComplete ActRelease <$> retainedStats svc

||| Export the authoritative replay log for crash-and-replay verification.
export
exportReplayLog : HasIO io => ResidentService -> io (List ReplayEntry)
exportReplayLog (MkResidentService ref) = liftIO ((.replayLog) <$> readIORef ref)

||| Bounded single-line wire frame validator enforcing `maxWireFrameBytes`
||| before parsing any wire request from local toolchain clients.
export
admitWireFrame : ResidentLimits -> String -> Either ResidentError String
admitWireFrame lim raw =
  let n : Nat = cast (stringByteLength raw) in
  if n > lim.maxWireFrameBytes then Left (ErrWireFrameTooLarge n lim.maxWireFrameBytes) else Right raw
