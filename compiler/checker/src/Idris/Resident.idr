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

import Core.Binary
import Core.BuildKey
import Core.Context
import Core.Core
import Core.Directory
import Core.FC
import Core.InitPrimitives
import Core.Name.Namespace
import Core.Options
import Core.TT
import Data.Bits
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
import Libraries.Utils.Path
import Typecomb.Core.Cursor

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
Eq ActionKind where
  ActProjectOpen     == ActProjectOpen     = True
  ActViewOpen        == ActViewOpen        = True
  ActApplyBatch      == ActApplyBatch      = True
  ActSnapshotCheck   == ActSnapshotCheck   = True
  ActAffectedModules == ActAffectedModules = True
  ActSubscribe       == ActSubscribe       = True
  ActAwaitRevision   == ActAwaitRevision   = True
  ActCancel          == ActCancel          = True
  ActRelease         == ActRelease         = True
  _                  == _                  = False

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
data Coverage
  = CovComplete
  | CovPartialAffected
  | CovExpandedIncompleteGraph
  | CovCancelled
  | CovRefusedCapacity
  | CovStaleFenced

public export
Eq Coverage where
  CovComplete                == CovComplete                = True
  CovPartialAffected         == CovPartialAffected         = True
  CovExpandedIncompleteGraph == CovExpandedIncompleteGraph = True
  CovCancelled               == CovCancelled               = True
  CovRefusedCapacity         == CovRefusedCapacity         = True
  CovStaleFenced             == CovStaleFenced             = True
  _                          == _                          = False

public export
Show Coverage where
  show CovComplete                = "complete"
  show CovPartialAffected         = "partial-affected"
  show CovExpandedIncompleteGraph = "expanded-incomplete-graph"
  show CovCancelled               = "cancelled"
  show CovRefusedCapacity         = "refused-capacity"
  show CovStaleFenced             = "stale-fenced"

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

public export
Eq TrustScope where
  a == b = a.scopeTtcVersion == b.scopeTtcVersion
        && totalReqOrd a.scopeTotalReq == totalReqOrd b.scopeTotalReq
        && a.scopeNoPrelude == b.scopeNoPrelude
        && a.scopeWarningsAsErr == b.scopeWarningsAsErr
        && a.scopeShowShadowing == b.scopeShowShadowing
        && a.scopeNativeSourceKey == b.scopeNativeSourceKey

public export
Ord TrustScope where
  compare a b =
    compare (a.scopeTtcVersion, totalReqOrd a.scopeTotalReq, a.scopeNoPrelude,
             a.scopeWarningsAsErr, a.scopeShowShadowing, a.scopeNativeSourceKey)
            (b.scopeTtcVersion, totalReqOrd b.scopeTotalReq, b.scopeNoPrelude,
             b.scopeWarningsAsErr, b.scopeShowShadowing, b.scopeNativeSourceKey)

public export
record SourceRange where
  constructor MkSourceRange
  file       : String
  startLine  : Int
  startCol   : Int
  endLine    : Int
  endCol     : Int
  convention : String

public export
Eq SourceRange where
  a == b = a.file == b.file && a.startLine == b.startLine && a.startCol == b.startCol
        && a.endLine == b.endLine && a.endCol == b.endCol && a.convention == b.convention

public export
Ord SourceRange where
  compare a b =
    compare (a.file, a.startLine, a.startCol, a.endLine, a.endCol)
            (b.file, b.startLine, b.startCol, b.endLine, b.endCol)

public export
data DiagSeverity = DiagError | DiagWarning

public export
Eq DiagSeverity where
  DiagError   == DiagError   = True
  DiagWarning == DiagWarning = True
  _           == _           = False

public export
Ord DiagSeverity where
  compare DiagError   DiagError   = EQ
  compare DiagError   DiagWarning = LT
  compare DiagWarning DiagError   = GT
  compare DiagWarning DiagWarning = EQ

public export
Show DiagSeverity where
  show DiagError   = "error"
  show DiagWarning = "warning"

public export
record Diagnostic where
  constructor MkDiagnostic
  severity    : DiagSeverity
  moduleIdent : String
  range       : SourceRange
  message     : String

public export
Eq Diagnostic where
  a == b = a.severity == b.severity && a.moduleIdent == b.moduleIdent
        && a.range == b.range && a.message == b.message

public export
Ord Diagnostic where
  compare a b = compare (a.severity, a.moduleIdent, a.range, a.message)
                        (b.severity, b.moduleIdent, b.range, b.message)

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
data ResidentError
  = ErrUnknownProject Bits64
  | ErrUnknownView Bits64
  | ErrNotViewOwner Bits64 Bits64
  | ErrCapacityExceeded String
  | ErrInvalidEdit String
  | ErrStaleEpoch Bits64 Bits64
  | ErrWireFrameTooLarge Nat Nat
  | ErrWireSyntax String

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
  key      : CacheKey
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

record ViewState where
  constructor MkViewState
  viewId           : Bits64
  projectId        : Bits64
  ownerToken       : Bits64
  epoch            : Bits64
  revision         : Bits64
  lastDeliveredRev : Bits64
  snapshotId       : String
  overlays         : SortedMap String (String, SourceBuf)
  overlayTextHash  : SortedMap String Digest
  deleted          : SortedSet String
  depFacts         : SortedMap String ResidentDepFact
  diagnostics      : SortedSet Diagnostic
  subscribers      : SortedMap Bits64 (List (ResidentEnvelope DiagnosticDelta))
  cancelledWaiters : SortedSet Bits64

record ResidentState where
  constructor MkResidentState
  limits            : ResidentLimits
  nextId            : Bits64
  tick              : Bits64
  projects          : SortedMap Bits64 ProjectState
  views             : SortedMap Bits64 ViewState
  fairOrder         : List Bits64
  cache             : SortedMap CacheKey CacheEntry
  cacheBytes        : Nat
  evictions         : Nat
  inFlight          : SortedMap CacheKey (List Bits64)   -- shared key -> live waiter IDs
  waiterToKey       : SortedMap Bits64 CacheKey
  sharedHits        : Nat
  fencedStale       : Nat
  replayLog         : List ReplayEntry

export
data ResidentService : Type where
  MkResidentService : IORef ResidentState -> ResidentService

------------------------------------------------------------------------------
-- Deterministic Snapshot Identity (KT128 over Overlay + Tombstones + Scope)
------------------------------------------------------------------------------

hashStr : Hasher s -> String -> IO ()
hashStr h s = do
  let n = stringByteLength s
  updateU64LE h (cast n)
  when (n > 0) $ do
    Just b <- newBuffer n | Nothing => pure ()
    setString b 0 s
    Just sl <- slice b 0 n | Nothing => pure ()
    update h sl

computeSnapshotId : Bits64 -> Bits64 -> TrustScope ->
                    SortedMap String Digest ->
                    SortedSet String ->
                    IO String
computeSnapshotId projId rev scope ovHashes delSet = do
  (_, dig) <- withTtcInput $ \_, h => do
    updateU8 h 0x50
    updateU64LE h projId
    updateU64LE h rev
    updateU64LE h (cast scope.scopeTtcVersion)
    updateU8 h (cast (totalReqOrd scope.scopeTotalReq))
    updateU8 h (if scope.scopeNoPrelude then 1 else 0)
    updateU8 h (if scope.scopeWarningsAsErr then 1 else 0)
    updateU8 h (if scope.scopeShowShadowing then 1 else 0)
    case scope.scopeNativeSourceKey of
      Nothing => updateU8 h 0
      Just nk => do updateU8 h 1; hashStr h nk
    let ovs = SortedMap.toList ovHashes
    updateU64LE h (cast (length ovs))
    for_ ovs $ \(m, d) => do
      hashStr h m
      let (w0, w1, w2, w3) = toWordsLE d
      updateU64LE h w0; updateU64LE h w1; updateU64LE h w2; updateU64LE h w3
    let dels = SortedSet.toList delSet
    updateU64LE h (cast (length dels))
    for_ dels (\m => hashStr h m)
  pure (toHex dig)

hashOverlayBuf : SourceBuf -> IO Digest
hashOverlayBuf sb = do
  (_, dig) <- withTtcInput $ \_, h => do
    updateU8 h 0x51
    let n = sourceLen sb
    updateU64LE h (cast n)
    when (n > 0) $ do
      Just sl <- slice (sourceBuffer sb) 0 n | Nothing => pure ()
      update h sl
  pure dig

------------------------------------------------------------------------------
-- Service Creation & Bounded LRU Eviction (Eviction Changes Only Latency)
------------------------------------------------------------------------------

export
newResidentService : HasIO io => ResidentLimits -> io ResidentService
newResidentService lim = liftIO $ do
  ref <- newIORef (MkResidentState lim 1 1 SortedMap.empty SortedMap.empty []
                     SortedMap.empty 0 0 SortedMap.empty SortedMap.empty 0 0 [])
  pure (MkResidentService ref)

evictOneOldest : ResidentState -> ResidentState
evictOneOldest st =
  case SortedMap.toList st.cache of
    [] => st
    (first :: rest) =>
      let oldest = foldl (\best, cur => if (snd cur).lastTick < (snd best).lastTick then cur else best) first rest
          k = fst oldest
          sz = (snd oldest).image.byteSize
      in { cache $= SortedMap.delete k
         , cacheBytes $= (\b => minus b sz)
         , evictions $= S } st

enforceCacheBounds : ResidentState -> ResidentState
enforceCacheBounds st = go (length (SortedMap.toList st.cache)) st
  where
    go : Nat -> ResidentState -> ResidentState
    go Z s = s
    go (S fuel) s =
      let count = length (SortedMap.toList s.cache) in
      if count <= s.limits.maxCachedModules && s.cacheBytes <= s.limits.maxCacheBytes
        then s
        else go fuel (evictOneOldest s)

cacheInsert : CacheKey -> CachedImage -> ResidentState -> ResidentState
cacheInsert k img st =
  if img.byteSize > st.limits.maxCacheBytes || st.limits.maxCachedModules == 0
    then st
    else
      let oldSz = maybe 0 (\e => e.image.byteSize) (SortedMap.lookup k st.cache)
          t' = st.tick + 1
          entry = MkCacheEntry k img t'
          st1 = { tick := t'
                , cache $= SortedMap.insert k entry
                , cacheBytes $= (\b => minus b oldSz + img.byteSize) } st
      in enforceCacheBounds st1

------------------------------------------------------------------------------
-- Conservative Reverse-Transitive Affected-Modules Closure
------------------------------------------------------------------------------

reverseAdj : SortedMap String ResidentDepFact -> SortedMap String (List String)
reverseAdj facts =
  foldl addMod SortedMap.empty (SortedMap.toList facts)
  where
    depsOf : ResidentDepFact -> List String
    depsOf (ResGraphComplete ds)     = ds
    depsOf (ResGraphIncomplete ds _) = ds

    addEdge : String -> SortedMap String (List String) -> String -> SortedMap String (List String)
    addEdge src acc dep =
      let prev = fromMaybe [] (SortedMap.lookup dep acc)
      in SortedMap.insert dep (src :: prev) acc

    addMod : SortedMap String (List String) -> (String, ResidentDepFact) -> SortedMap String (List String)
    addMod acc (m, f) = foldl (addEdge m) acc (depsOf f)

computeAffected : SortedMap String ResidentDepFact ->
                  List String ->
                  List String ->
                  (List String, Coverage)
computeAffected facts knownRoots changed =
  let rev = reverseAdj facts
      incompleteMods = mapMaybe (\(m, f) => case f of
                                              ResGraphIncomplete _ _ => Just m
                                              ResGraphComplete _     => Nothing)
                                (SortedMap.toList facts)
      unknownRoots = filter (\r => isNothing (SortedMap.lookup r facts)) knownRoots
      hasIncomplete = not (null incompleteMods) || not (null unknownRoots)
      seeds = if hasIncomplete
                then changed ++ incompleteMods ++ unknownRoots
                else changed
      reached = bfs rev seeds SortedSet.empty
      cov = if hasIncomplete then CovExpandedIncompleteGraph else CovPartialAffected
  in (SortedSet.toList reached, cov)
  where
    bfs : SortedMap String (List String) -> List String -> SortedSet String -> SortedSet String
    bfs _ [] vis = vis
    bfs rev (m :: ms) vis =
      if SortedSet.contains m vis then bfs rev ms vis
      else
        let nexts = fromMaybe [] (SortedMap.lookup m rev)
        in bfs rev (nexts ++ ms) (SortedSet.insert m vis)

------------------------------------------------------------------------------
-- Diagnostic Delta Construction & FC Coordinate Normalization
------------------------------------------------------------------------------

warningLoc : Warning -> FC
warningLoc (ParserWarning fc _) = fc
warningLoc (UnreachableClause fc _ _) = fc
warningLoc (ShadowingGlobalDefs fc _) = fc
warningLoc (IncompatibleVisibility loc _ _ _) = loc
warningLoc (ShadowingLocalBindings fc _) = fc
warningLoc (Deprecated fc _ fcAndName) = fromMaybe fc (fst <$> fcAndName)
warningLoc (GenericWarn fc _) = fc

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
  let prevList = SortedSet.toList prev
      nextList = SortedSet.toList next
      added    = filter (\d => not (SortedSet.contains d prev)) nextList
      cleared  = filter (\d => not (SortedSet.contains d next)) prevList
  in MkDiagnosticDelta added cleared nextList

------------------------------------------------------------------------------
-- Core 9 Resident Operations
------------------------------------------------------------------------------

||| 1. `project-open`: Register a project workspace and explicit trust scope.
export
projectOpen : HasIO io =>
              ResidentService ->
              (workDir : String) ->
              (sourceDir : Maybe String) ->
              (prefixDir : Maybe String) ->
              (pkgDirs : List PackageDir) ->
              TrustScope ->
              (rootModules : List (String, Maybe String)) ->
              io (Either ResidentError (ResidentEnvelope Bits64))
projectOpen (MkResidentService ref) workDir sourceDir prefixDir pkgDirs scope roots = liftIO $ do
  st <- readIORef ref
  if length (SortedMap.toList st.projects) >= st.limits.maxProjects
    then pure (Left (ErrCapacityExceeded "maxProjects reached"))
    else do
      let pid = st.nextId
          proj = MkProjectState pid workDir sourceDir prefixDir pkgDirs scope roots
          st' = { nextId := pid + 1
                , projects $= SortedMap.insert pid proj } st
      writeIORef ref st'
      snap <- computeSnapshotId pid 0 scope SortedMap.empty SortedSet.empty
      pure (Right (MkEnvelope pid 0 0 0 snap CovComplete ActProjectOpen pid))

||| 2. `view-open`: Open an isolated mutable view with one exclusive `ownerToken`.
export
viewOpen : HasIO io =>
           ResidentService ->
           (projectId : Bits64) ->
           (ownerToken : Bits64) ->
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
      snap <- computeSnapshotId pid 0 proj.trustScope SortedMap.empty SortedSet.empty
      let vw = MkViewState vid pid ownerTok ep 0 0 snap SortedMap.empty SortedMap.empty
                           SortedSet.empty SortedMap.empty SortedSet.empty SortedMap.empty SortedSet.empty
          st' = { nextId := vid + 1
                , tick := ep
                , views $= SortedMap.insert vid vw
                , fairOrder $= (++ [vid]) } st
      writeIORef ref st'
      pure (Right (MkEnvelope pid vid ep 0 snap CovComplete ActViewOpen vid))

||| 3. `apply-batch`: Atomically apply a batch of file puts/deletes to an owned view,
||| advancing `revision`, updating `SnapshotId`, and appending to the replay log.
export
applyBatch : HasIO io =>
             ResidentService ->
             (viewId : Bits64) ->
             (ownerToken : Bits64) ->
             List FileEdit ->
             io (Either ResidentError (ResidentEnvelope Bits64))
applyBatch (MkResidentService ref) vid ownerTok edits = liftIO $ do
  st <- readIORef ref
  Just vw <- pure (SortedMap.lookup vid st.views)
    | Nothing => pure (Left (ErrUnknownView vid))
  if vw.ownerToken /= ownerTok
    then pure (Left (ErrNotViewOwner vid ownerTok))
    else do
      Just proj <- pure (SortedMap.lookup vw.projectId st.projects)
        | Nothing => pure (Left (ErrUnknownProject vw.projectId))
      (ovs', hashes', dels') <- applyEdits edits vw.overlays vw.overlayTextHash vw.deleted
      let rev' = vw.revision + 1
      snap' <- computeSnapshotId vw.projectId rev' proj.trustScope hashes' dels'
      let vw' = { revision := rev'
                , snapshotId := snap'
                , overlays := ovs'
                , overlayTextHash := hashes'
                , deleted := dels' } vw
          entry = MkReplayEntry vw.projectId vid ownerTok rev' edits
          st' = { views $= SortedMap.insert vid vw'
                , replayLog $= (++ [entry]) } st
      writeIORef ref st'
      pure (Right (MkEnvelope vw.projectId vid vw.epoch rev' snap' CovComplete ActApplyBatch rev'))
  where
    applyEdits : List FileEdit ->
                 SortedMap String (String, SourceBuf) ->
                 SortedMap String Digest ->
                 SortedSet String ->
                 IO (SortedMap String (String, SourceBuf),
                     SortedMap String Digest,
                     SortedSet String)
    applyEdits [] ovs hs dels = pure (ovs, hs, dels)
    applyEdits (EditPut ident path txt :: rest) ovs hs dels = do
      sb <- sourceFromString txt
      dig <- hashOverlayBuf sb
      applyEdits rest (SortedMap.insert ident (path, sb) ovs)
                      (SortedMap.insert ident dig hs)
                      (SortedSet.delete ident dels)
    applyEdits (EditDelete ident :: rest) ovs hs dels =
      applyEdits rest (SortedMap.delete ident ovs)
                      (SortedMap.delete ident hs)
                      (SortedSet.insert ident dels)

||| 4. `affected-modules`: Compute conservative reverse-transitive affected modules.
export
affectedModules : HasIO io =>
                  ResidentService ->
                  (viewId : Bits64) ->
                  (changed : List String) ->
                  io (Either ResidentError (ResidentEnvelope (List String)))
affectedModules (MkResidentService ref) vid changed = liftIO $ do
  st <- readIORef ref
  Just vw <- pure (SortedMap.lookup vid st.views)
    | Nothing => pure (Left (ErrUnknownView vid))
  Just proj <- pure (SortedMap.lookup vw.projectId st.projects)
    | Nothing => pure (Left (ErrUnknownProject vw.projectId))
  let (aff, cov) = computeAffected vw.depFacts (map fst proj.rootModules) changed
  pure (Right (MkEnvelope vw.projectId vid vw.epoch vw.revision vw.snapshotId cov ActAffectedModules aff))

||| Register a cancellable waiter for a shared in-flight `(TrustScope, ModuleIdent, BuildKey)`.
||| Returns `(waiterId, joinedExistingSharedWork)`.
export
registerWaiter : HasIO io =>
                 ResidentService ->
                 CacheKey ->
                 io (Either ResidentError (Bits64, Bool))
registerWaiter (MkResidentService ref) key = liftIO $ do
  st <- readIORef ref
  if length (SortedMap.toList st.waiterToKey) >= st.limits.maxQueueDepth
    then pure (Left (ErrCapacityExceeded "maxQueueDepth reached"))
    else do
      let wid = st.nextId
          existing = fromMaybe [] (SortedMap.lookup key st.inFlight)
          joined = not (null existing)
          st' = { nextId := wid + 1
                , inFlight $= SortedMap.insert key (wid :: existing)
                , waiterToKey $= SortedMap.insert wid key
                , sharedHits $= (if joined then S else id) } st
      writeIORef ref st'
      pure (Right (wid, joined))

||| 5. `cancel`: Cancel a waiter or view check. Cancelling one waiter on shared
||| in-flight work preserves the shared check for remaining waiters; returns
||| `True` iff the underlying work has zero remaining waiters and should stop.
export
cancel : HasIO io =>
         ResidentService ->
         (viewId : Bits64) ->
         (waiterId : Bits64) ->
         io (Either ResidentError (ResidentEnvelope Bool))
cancel (MkResidentService ref) vid wid = liftIO $ do
  st <- readIORef ref
  Just vw <- pure (SortedMap.lookup vid st.views)
    | Nothing => pure (Left (ErrUnknownView vid))
  let vw' = { cancelledWaiters $= SortedSet.insert wid } vw
  case SortedMap.lookup wid st.waiterToKey of
    Nothing => do
      writeIORef ref ({ views $= SortedMap.insert vid vw' } st)
      pure (Right (MkEnvelope vw.projectId vid vw.epoch vw.revision vw.snapshotId CovCancelled ActCancel True))
    Just key => do
      let rem = filter (/= wid) (fromMaybe [] (SortedMap.lookup key st.inFlight))
          stopWork = null rem
          inFl' = if stopWork then SortedMap.delete key st.inFlight else SortedMap.insert key rem st.inFlight
          st' = { views $= SortedMap.insert vid vw'
                , inFlight := inFl'
                , waiterToKey $= SortedMap.delete wid } st
      writeIORef ref st'
      pure (Right (MkEnvelope vw.projectId vid vw.epoch vw.revision vw.snapshotId CovCancelled ActCancel stopWork))

||| 6. `subscribe`: Attach a bounded diagnostic delta subscriber to a view.
export
subscribe : HasIO io =>
            ResidentService ->
            (viewId : Bits64) ->
            io (Either ResidentError (ResidentEnvelope Bits64))
subscribe (MkResidentService ref) vid = liftIO $ do
  st <- readIORef ref
  Just vw <- pure (SortedMap.lookup vid st.views)
    | Nothing => pure (Left (ErrUnknownView vid))
  let sid = st.nextId
      vw' = { subscribers $= SortedMap.insert sid [] } vw
      st' = { nextId := sid + 1
            , views $= SortedMap.insert vid vw' } st
  writeIORef ref st'
  pure (Right (MkEnvelope vw.projectId vid vw.epoch vw.revision vw.snapshotId CovComplete ActSubscribe sid))

||| Pop queued diagnostic delta notifications for subscriber `subId`.
export
pollSubscription : HasIO io =>
                   ResidentService ->
                   (viewId : Bits64) ->
                   (subId : Bits64) ->
                   io (List (ResidentEnvelope DiagnosticDelta))
pollSubscription (MkResidentService ref) vid sid = liftIO $ do
  st <- readIORef ref
  case SortedMap.lookup vid st.views of
    Nothing => pure []
    Just vw =>
      let evs = fromMaybe [] (SortedMap.lookup sid vw.subscribers)
          vw' = { subscribers $= SortedMap.insert sid [] } vw
      in do writeIORef ref ({ views $= SortedMap.insert vid vw' } st)
            pure evs

||| Fair round-robin next-view picker (rotates `fairOrder` so no view starves).
export
nextFairView : HasIO io => ResidentService -> io (Maybe Bits64)
nextFairView (MkResidentService ref) = liftIO $ do
  st <- readIORef ref
  case st.fairOrder of
    [] => pure Nothing
    (v :: vs) => do
      writeIORef ref ({ fairOrder := vs ++ [v] } st)
      pure (Just v)

||| Fence and publish a revision's check result (rejecting stale epochs or
||| reverse-order older revisions so newer diagnostics are never overwritten).
export
deliverCheckedDiagnostics : HasIO io =>
                            ResidentService ->
                            (viewId : Bits64) ->
                            (expectedEpoch : Bits64) ->
                            (checkedRev : Bits64) ->
                            (checkedSnap : String) ->
                            (cov : Coverage) ->
                            (newDeps : SortedMap String ResidentDepFact) ->
                            (newDiags : SortedSet Diagnostic) ->
                            io (Either ResidentError (ResidentEnvelope DiagnosticDelta))
deliverCheckedDiagnostics (MkResidentService ref) vid expEpoch rev snap cov newDeps newDiags = liftIO $ do
  st <- readIORef ref
  Just vw <- pure (SortedMap.lookup vid st.views)
    | Nothing => pure (Left (ErrUnknownView vid))
  case (vw.epoch /= expEpoch, rev < vw.lastDeliveredRev) of
    (True, _) => do
      writeIORef ref ({ fencedStale $= S } st)
      pure (Left (ErrStaleEpoch expEpoch vw.epoch))
    (False, True) => do
      writeIORef ref ({ fencedStale $= S } st)
      let emptyDelta = MkDiagnosticDelta [] [] (SortedSet.toList vw.diagnostics)
      pure (Right (MkEnvelope vw.projectId vid vw.epoch vw.lastDeliveredRev vw.snapshotId CovStaleFenced ActSnapshotCheck emptyDelta))
    (False, False) => do
      let delta = computeDelta vw.diagnostics newDiags
          env = MkEnvelope vw.projectId vid vw.epoch rev snap cov ActSnapshotCheck delta
          cap = st.limits.maxSubscriberQueue
          subs' = map (\q => take cap (q ++ [env])) vw.subscribers
          vw' = { lastDeliveredRev := rev
                , depFacts := newDeps
                , diagnostics := newDiags
                , subscribers := subs' } vw
      writeIORef ref ({ views $= SortedMap.insert vid vw' } st)
      pure (Right env)

||| 7. `snapshot-check`: Check the view's current immutable snapshot through the
||| unified `Idris.Snapshot.checkSnapshot` pipeline, sharing the bounded
||| `TrustScope`-keyed in-memory TTC cache and emitting exact `added`/`cleared`
||| diagnostic deltas with zero disk TTC writes.
export
snapshotCheck : ResidentService ->
                (viewId : Bits64) ->
                (waiterId : Maybe Bits64) ->
                Core (Either ResidentError (ResidentEnvelope (DiagnosticDelta, CheckStats)))
snapshotCheck svc@(MkResidentService ref) vid mWid = do
  st0 <- coreLift (readIORef ref)
  Just vw0 <- pure (SortedMap.lookup vid st0.views)
    | Nothing => pure (Left (ErrUnknownView vid))
  Just proj <- pure (SortedMap.lookup vw0.projectId st0.projects)
    | Nothing => pure (Left (ErrUnknownProject vw0.projectId))
  let isCancelled = maybe False (\w => SortedSet.contains w vw0.cancelledWaiters) mWid
  if isCancelled
    then do
      let delta = MkDiagnosticDelta [] [] (SortedSet.toList vw0.diagnostics)
      pure (Right (MkEnvelope vw0.projectId vid vw0.epoch vw0.revision vw0.snapshotId CovCancelled ActSnapshotCheck (delta, emptyCheckStats)))
    else do
      let scope = proj.trustScope
          memHooks : MemoryCacheHooks
          memHooks = MkMemoryCacheHooks
            (\modId, bk => do
               st <- coreLift (readIORef ref)
               let k = MkCacheKey scope (show modId) bk
               case SortedMap.lookup k st.cache of
                 Nothing => pure Nothing
                 Just entry => do
                   let t' = st.tick + 1
                   coreLift (writeIORef ref ({ tick := t', cache $= SortedMap.insert k ({ lastTick := t' } entry) } st))
                   pure (Just entry.image))
            (\modId, img => do
               st <- coreLift (readIORef ref)
               let k = MkCacheKey scope (show modId) img.buildKey
               coreLift (writeIORef ref (cacheInsert k img st)))
      -- Run inside an isolated fresh checker context (never leaks state across views!).
      c <- newRef Ctxt !initDefs
      s <- newRef Syn initSyntax
      o <- newRef ROpts (Idris.REPL.Opts.defaultOpts NoneLvl)
      setWorkingDir proj.workDir
      setSourceDir proj.sourceDir
      whenJust proj.prefixDir $ \pdir => do
        setPrefix pdir
        pkgGlobalDirectory >>= addPackageSearchPath
        for_ ["prelude", "base"] $ \pn => do
          case !(findPkgDirs pn anyBounds) of
            ((dir, ver) :: _) => addPackageDir (MkPackageDir pn ver dir)
            []                => pure ()
      traverse_ addPackageDir proj.pkgDirs
      updateSession ({ noprelude := scope.scopeNoPrelude
                     , totalReq := scope.scopeTotalReq
                     , warningsAsErrors := scope.scopeWarningsAsErr
                     , showShadowingWarning := scope.scopeShowShadowing })
      -- Intern canonical module names inside this check's own Idents table so
      -- overlay/tombstone/root lookups never mix arena-scoped Ident IDs.
      ovList <- traverse (\(nm, val) => do m <- internModName nm; pure (m, val)) (SortedMap.toList vw0.overlays)
      delList <- traverse internModName (SortedSet.toList vw0.deleted)
      rootMods <- traverse (\(nm, mf) => do m <- internModName nm; pure (m, mf)) proj.rootModules
      let snap = MkSourceSnapshot (SortedMap.fromList ovList) (SortedSet.fromList delList) scope.scopeNativeSourceKey
      res <- catch (Right <$> checkSnapshot snap PublishSessionOnly (MkObservableNeeds Nothing False True) memHooks Nothing rootMods)
                   (\err => do
                      txt <- Idris.Error.errorText err
                      let rng = fcToRange proj.workDir (fromMaybe EmptyFC (getErrorLoc err))
                      pure (Left (MkDiagnostic DiagError rng.file rng txt)))
      case res of
        Right checked => do
          warnDiags <- traverse (\w => do
                                   txt <- render <$> displayWarning w
                                   let rng = fcToRange proj.workDir (warningLoc w)
                                   pure (MkDiagnostic DiagWarning rng.file rng txt))
                                checked.warnings
          let diagSet = SortedSet.fromList warnDiags
              strDeps = SortedMap.fromList (map (\(m, df) => (show m, toResDepFact df)) (SortedMap.toList checked.depFacts))
          Right env <- coreLift (deliverCheckedDiagnostics svc vid vw0.epoch vw0.revision vw0.snapshotId CovComplete strDeps diagSet)
            | Left err => pure (Left err)
          pure (Right (MkEnvelope env.project env.view env.epoch env.revision env.snapshot env.coverage ActSnapshotCheck (env.payload, checked.stats)))
        Left errDiag => do
          let diagSet = SortedSet.singleton errDiag
              incDeps = foldl (\acc, (m, _) => SortedMap.insert m (ResGraphIncomplete [] errDiag.message) acc) vw0.depFacts proj.rootModules
          Right env <- coreLift (deliverCheckedDiagnostics svc vid vw0.epoch vw0.revision vw0.snapshotId CovExpandedIncompleteGraph incDeps diagSet)
            | Left err => pure (Left err)
          pure (Right (MkEnvelope env.project env.view env.epoch env.revision env.snapshot env.coverage ActSnapshotCheck (env.payload, emptyCheckStats)))
  where
    internModName : {auto c : Ref Ctxt Defs} -> String -> Core ModuleIdent
    internModName nm = do
      parts <- traverse intern (forget (Data.String.split (== '.') nm))
      pure (nsAsModuleIdent (nsOf parts))

    toResDepFact : DepGraphFact -> ResidentDepFact
    toResDepFact (GraphComplete ds)     = ResGraphComplete (map show ds)
    toResDepFact (GraphIncomplete ds e) = ResGraphIncomplete (map show ds) e

||| 8. `await-revision`: Ensure the view has checked at least `targetRev` and
||| return the verified envelope for that revision.
export
awaitRevision : ResidentService ->
                (viewId : Bits64) ->
                (targetRev : Bits64) ->
                Core (Either ResidentError (ResidentEnvelope (DiagnosticDelta, CheckStats)))
awaitRevision svc@(MkResidentService ref) vid targetRev = do
  st <- coreLift (readIORef ref)
  Just vw <- pure (SortedMap.lookup vid st.views)
    | Nothing => pure (Left (ErrUnknownView vid))
  if vw.lastDeliveredRev >= targetRev && vw.revision >= targetRev
    then do
      let delta = MkDiagnosticDelta [] [] (SortedSet.toList vw.diagnostics)
      pure (Right (MkEnvelope vw.projectId vid vw.epoch vw.lastDeliveredRev vw.snapshotId CovComplete ActAwaitRevision (delta, emptyCheckStats)))
    else do
      Right env <- snapshotCheck svc vid Nothing | Left err => pure (Left err)
      pure (Right ({ action := ActAwaitRevision } env))

||| Exact retained-memory and queue statistics (used to verify zero view leak
||| after closing all views, and bounded cache eviction).
export
retainedStats : HasIO io => ResidentService -> io RetainedStats
retainedStats (MkResidentService ref) = liftIO $ do
  st <- readIORef ref
  let subEvs = sum (map (\(_, v) => sum (map (length . snd) (SortedMap.toList v.subscribers))) (SortedMap.toList st.views))
  pure (MkRetainedStats
          (length (SortedMap.toList st.projects))
          (length (SortedMap.toList st.views))
          (length (SortedMap.toList st.waiterToKey))
          subEvs
          (length (SortedMap.toList st.cache))
          st.cacheBytes
          st.evictions
          st.sharedHits
          st.fencedStale)

||| 9. `release`: Close an owned view, reclaiming all overlays, subscribers,
||| diagnostics, and view waiters immediately.
export
release : HasIO io =>
          ResidentService ->
          (viewId : Bits64) ->
          (ownerToken : Bits64) ->
          io (Either ResidentError (ResidentEnvelope RetainedStats))
release svc@(MkResidentService ref) vid ownerTok = liftIO $ do
  st <- readIORef ref
  Just vw <- pure (SortedMap.lookup vid st.views)
    | Nothing => pure (Left (ErrUnknownView vid))
  if vw.ownerToken /= ownerTok
    then pure (Left (ErrNotViewOwner vid ownerTok))
    else do
      let st' = { views $= SortedMap.delete vid
                , fairOrder $= filter (/= vid) } st
      writeIORef ref st'
      stats <- retainedStats svc
      pure (Right (MkEnvelope vw.projectId vid vw.epoch vw.revision vw.snapshotId CovComplete ActRelease stats))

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
  if n > lim.maxWireFrameBytes
    then Left (ErrWireFrameTooLarge n lim.maxWireFrameBytes)
    else Right raw
