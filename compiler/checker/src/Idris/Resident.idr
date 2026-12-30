-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| Resident snapshot checker: one owner handles every request, in order.
|||
||| - Every reply is a `ResidentEnvelope` naming what it answers for.
||| - Only a view's owner (`ownerToken`) edits or releases it; releasing drops
|||   its waiters, subscribers, and replay log.
||| - A checked module is reused by `(TrustScope, ModuleIdent, BuildKey)`.
module Idris.Resident

import Core.Context
import Core.Context.Context
import Core.Binary
import Core.Binary.Checked
import Core.Options
import public Core.BuildKey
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

public export
coordConventionV1 : String
coordConventionV1 = "1-based-line-col-inclusive-start-exclusive-end-utf8"

public export
data ActionKind
  = ActProjectOpen | ActViewOpen | ActApplyBatch | ActSnapshotCheck
  | ActAffectedModules | ActSubscribe | ActAwaitRevision | ActCancel | ActRelease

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
data Coverage
  = CovComplete | CovPartialAffected | CovExpandedIncompleteGraph
  | CovCancelled | CovRefusedCapacity | CovStaleFenced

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
  CovComplete                == CovComplete                = True
  CovPartialAffected         == CovPartialAffected         = True
  CovExpandedIncompleteGraph == CovExpandedIncompleteGraph = True
  CovCancelled               == CovCancelled               = True
  CovRefusedCapacity         == CovRefusedCapacity         = True
  CovStaleFenced             == CovStaleFenced             = True
  _                          == _                          = False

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
  DiagError   == DiagError   = True
  DiagWarning == DiagWarning = True
  _           == _           = False

public export
Ord DiagSeverity where
  compare DiagError   DiagWarning = LT
  compare DiagWarning DiagError   = GT
  compare _           _           = EQ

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
  map f e = MkEnvelope e.project e.view e.epoch e.revision e.snapshot e.coverage e.action (f e.payload)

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
  show (ErrFutureRevision r now)  = "revision " ++ show r ++ " not applied (live=" ++ show now ++ ")"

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
  = EditPut String String String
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

selectedProviders : List (PackageDir, String) -> List (String, Maybe PkgVersion, String, String)
selectedProviders = map (\(d, ttc) => (d.name, d.version, d.dir, ttc))

projectKey : ProjectState -> ((String, Maybe String, Maybe String), List (String, Maybe PkgVersion, String),
                              TrustScope, List (String, Maybe String))
projectKey p = ((p.workDir, p.sourceDir, p.prefixDir),
                map (\d => (d.name, d.version, d.dir)) p.pkgDirs,
                p.trustScope, p.rootModules)

record FrozenInputs where
  constructor MkFrozenInputs
  providers    : List (String, Maybe PkgVersion, String, String)
  reads        : List SnapshotRead
  inputsDigest : Digest

-- Metadata-only binding for a delivered check (zero `SourceBuf` retention).
record DeliveredCheck where
  constructor MkDeliveredCheck
  revision   : Bits64
  generation : Bits64
  snapshot   : String
  coverage   : Coverage
  overlays   : SortedSet String
  deleted    : SortedSet String
  inputs     : FrozenInputs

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
  delivered        : Maybe DeliveredCheck
  baseInputs       : Maybe Digest
  baseSnapshot     : String
  snapshotId       : String
  workKey          : CacheKey
  overlays         : SortedMap String (String, SourceBuf, Digest)
  deleted          : SortedSet String
  depFacts         : SortedMap String ResidentDepFact
  diagnostics      : SortedSet Diagnostic
  subscribers      : SortedMap Bits64 (List (ResidentEnvelope DiagnosticDelta))
  waiters          : SortedSet Bits64
  inFlightWaiters  : SortedSet Bits64
  cancelledWaiters : List Bits64
  replayLog        : SnocList ReplayEntry

record ResidentState where
  constructor MkResidentState
  identity    : ContextWorld
  limits      : ResidentLimits
  nextId      : Bits64
  tick        : Bits64
  projects    : SortedMap Bits64 ProjectState
  views       : SortedMap Bits64 ViewState
  fairOrder   : List Bits64
  cache       : SortedMap CacheKey CacheEntry
  cacheCount  : Nat
  cacheBytes  : Nat
  evictions   : Nat
  sharedHits  : Nat
  fencedStale : Nat

export
data ResidentService : Type where
  MkResidentService : IORef ResidentState -> ResidentService

-- Single view-mutation and waiter-settlement authority.
data WaiterSettlement = SettleAll | SettleOne Bits64 | SettleCommit Bool Bool (Maybe Bits64)

settleWaiters : WaiterSettlement -> ViewState -> ViewState
settleWaiters SettleAll =
  { waiters := SortedSet.empty, inFlightWaiters := SortedSet.empty, cancelledWaiters := [] }
settleWaiters (SettleOne wid) =
  { inFlightWaiters $= SortedSet.delete wid, cancelledWaiters $= filter (/= wid) }
settleWaiters (SettleCommit changed snapChanged mWid) =
  { inFlightWaiters $= \s => if changed then SortedSet.empty else maybe id SortedSet.delete mWid s
  , waiters $= \s => if snapChanged then SortedSet.empty else s
  , cancelledWaiters $= \cs => if changed then [] else maybe id (\w => filter (/= w)) mWid cs }

putView : IORef ResidentState -> ResidentState -> ViewState -> IO ()
putView ref st vw = writeIORef ref ({ views $= SortedMap.insert vw.viewId vw } st)

modifyView : IORef ResidentState -> Bits64 -> (ViewState -> Maybe ViewState) -> IO (Maybe ViewState)
modifyView ref vid f = do
  st <- readIORef ref
  case SortedMap.lookup vid st.views >>= f of
    Nothing => pure Nothing
    Just vw' => putView ref st vw' *> pure (Just vw')

invalidateView : ViewState -> ViewState
invalidateView =
  settleWaiters SettleAll .
  { delivered := Nothing, depFacts := SortedMap.empty, generation $= (+ 1) }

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
withViewProjCore svc vid k =
  coreLift (withViewProj svc vid $ \ref, st, vw, proj => pure (Right (k ref st vw proj))) >>= either (pure . Left) id

viewEnv : ViewState -> Coverage -> ActionKind -> a -> ResidentEnvelope a
viewEnv vw = MkEnvelope vw.projectId vw.viewId vw.epoch vw.revision vw.snapshotId

unchangedDelta : ViewState -> DiagnosticDelta
unchangedDelta vw = MkDiagnosticDelta [] [] (Prelude.toList vw.diagnostics)

waitedViews : ResidentState -> List ViewState
waitedViews = filter (\v => not (null (Prelude.toList v.waiters)) || not (null (Prelude.toList v.inFlightWaiters)))
              . SortedMap.values . views

liveWaiters : ResidentState -> Nat
liveWaiters = sum . map (\v => length (Prelude.toList v.waiters) + length (Prelude.toList v.inFlightWaiters)) . waitedViews

waiterView : ResidentState -> Bits64 -> Maybe Bits64
waiterView st wid = viewId <$> find (\v => SortedSet.contains wid v.waiters || SortedSet.contains wid v.inFlightWaiters) (waitedViews st)

hashOrThrow : String -> (forall s . Hasher s -> IO (Either String ())) -> IO Digest
hashOrThrow ctx k = do
  (res, dig) <- withTtcInput (\_, h => k h)
  either (\err => die (ctx ++ ": " ++ err)) (\() => pure dig) res

snapshotDigest : Bits8 -> Bits64 -> Maybe Bits64 -> TrustScope ->
                 List String -> SortedMap String (String, SourceBuf, Digest) -> SortedSet String -> IO Digest
snapshotDigest tag projId mRev scope roots overlays delSet =
  hashOrThrow "Resident.snapshotDigest" $ \h => do
    updateU8 h tag
    updateU64LE h projId
    whenJust mRev (updateU64LE h)
    updateU64LE h (cast scope.scopeTtcVersion)
    Right () <- feedSemanticOptions h scope | Left err => pure (Left err)
    Right () <- (if null roots then pure (Right ()) else feedList h (feedString h) roots) | Left err => pure (Left err)
    Right () <- feedList h (\(m, _, _, d) => do
                              Right () <- feedString h m | Left err => pure (Left err)
                              feedDigest h d *> pure (Right ())) (SortedMap.toList overlays)
      | Left err => pure (Left err)
    feedList h (feedString h) (Prelude.toList delSet)

viewIdentity : ProjectState -> Bits64 -> SortedMap String (String, SourceBuf, Digest) -> SortedSet String -> IO (String, CacheKey)
viewIdentity proj rev ovs dels = do
  snap <- toHex <$> snapshotDigest 0x50 proj.projectId (Just rev) proj.trustScope [] ovs dels
  let roots = map fst proj.rootModules
  wdig <- snapshotDigest 0x52 proj.projectId Nothing proj.trustScope roots ovs dels
  pure (snap, MkCacheKey proj.trustScope (fastConcat (intersperse "," roots)) wdig)

showFoundKey : Found -> String
showFoundKey InBuild = "build"
showFoundKey (InPackage p) = "pkg:" ++ p.name ++ ":" ++ maybe "" show p.version ++ ":" ++ p.dir
showFoundKey (InExtraDir d) = "extra:" ++ d

interfaceDiagnostic : InterfaceFailure -> Error
interfaceDiagnostic (MissingInterface fc m) = ModuleNotFound fc m
interfaceDiagnostic (InterfaceConflict fc msg) = GenericMsg fc msg
interfaceDiagnostic (InterfaceFile path e) = FileErr path e
interfaceDiagnostic (InterfaceTTC e) = TTCError e
interfaceDiagnostic (InterfaceInternal msg) = InternalError msg

prepareReadKey : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                 SnapshotRead -> Core ((Int, String, String), SnapshotRead, String)
prepareReadKey r@(SawLocal m p d) = pure ((0, show m, p ++ ":" ++ toHex d), r, "")
prepareReadKey r@(SawPackage m f d) = pure ((1, show m, showFoundKey f ++ ":" ++ toHex d), r, "")
prepareReadKey r@(AbsentLocal m) = pure ((2, show m, ""), r, "")
prepareReadKey r@(ShadowedLocal m p d) = pure ((3, show m, p ++ ":" ++ toHex d), r, "")
prepareReadKey r@(UnreadableLocal p e) = let msg = show e in pure ((4, p, msg), r, msg)
prepareReadKey r@(AmbiguousLocal m ps) = pure ((6, show m, joinBy "\0" ps), r, "")
prepareReadKey r@(RejectedPackage m Nothing) = pure ((5, show m, ""), r, "")
prepareReadKey r@(RejectedPackage m (Just e)) = do
  txt <- Idris.Error.errorText (interfaceDiagnostic e)
  pure ((5, show m, txt), r, txt)

feedStr2 : Hasher s -> String -> String -> IO (Either String ())
feedStr2 h a b = feedString h a >>= either (pure . Left) (\() => feedString h b)

tagStr2 : Hasher s -> Bits8 -> String -> String -> IO (Either String ())
tagStr2 h tg a b = updateU8 h tg *> feedStr2 h a b

hashReadEntry : Hasher s -> (SnapshotRead, String) -> IO (Either String ())
hashReadEntry h (SawLocal m p d, _) = tagStr2 h 0x60 (show m) p >>= either (pure . Left) (\() => feedDigest h d $> Right ())
hashReadEntry h (SawPackage m f d, _) = do
  updateU8 h 0x61
  Right () <- feedString h (show m) | Left err => pure (Left err)
  Right () <- feedOrigin h f | Left err => pure (Left err)
  feedDigest h d $> Right ()
hashReadEntry h (AbsentLocal m, _) = updateU8 h 0x62 *> feedString h (show m)
hashReadEntry h (ShadowedLocal m p d, _) = tagStr2 h 0x63 (show m) p >>= either (pure . Left) (\() => feedDigest h d $> Right ())
hashReadEntry h (UnreadableLocal p _, errTxt) = tagStr2 h 0x64 p errTxt
hashReadEntry h (AmbiguousLocal m ps, _) = updateU8 h 0x66 *> feedString h (show m) >>= either (pure . Left) (\() => feedList h (feedString h) ps)
hashReadEntry h (RejectedPackage m _, errTxt) = tagStr2 h 0x65 (show m) errTxt

failureDigest : String -> Digest -> SortedSet Diagnostic -> IO Digest
failureDigest baseSnap inputsDig diags =
  hashOrThrow "Resident.failureDigest" $ \h => do
    updateU8 h 0x56
    Right () <- feedString h baseSnap | Left err => pure (Left err)
    feedDigest h inputsDig
    feedList h (\d => do
                  updateU8 h (case d.severity of { DiagError => 0; DiagWarning => 1 })
                  Right () <- feedString h d.moduleIdent | Left err => pure (Left err)
                  Right () <- feedString h d.range.file | Left err => pure (Left err)
                  updateU64LE h (cast d.range.startLine)
                  updateU64LE h (cast d.range.startCol)
                  updateU64LE h (cast d.range.endLine)
                  updateU64LE h (cast d.range.endCol)
                  feedString h d.message) (Prelude.toList diags)

snapshotWithObs : String -> Digest -> IO String
snapshotWithObs base obs = toHex <$> hashOrThrow "Resident.snapshotWithObs" (\h => do
  updateU8 h 0x55
  Right () <- feedString h base | Left err => pure (Left err)
  feedDigest h obs *> pure (Right ()))

export
newResidentService : HasIO io => ResidentLimits -> io ResidentService
newResidentService lim = liftIO $ do
  w <- freshContextWorld
  MkResidentService <$> newIORef (MkResidentState w lim 1 1 SortedMap.empty SortedMap.empty [] SortedMap.empty 0 0 0 0 0)

enforceCacheBounds : ResidentState -> ResidentState
enforceCacheBounds st =
  if st.cacheCount <= st.limits.maxCachedModules && st.cacheBytes <= st.limits.maxCacheBytes then st
  else evict (sortBy (\a, b => compare (snd a).lastTick (snd b).lastTick) (SortedMap.toList st.cache)) st
  where
    evict : List (CacheKey, CacheEntry) -> ResidentState -> ResidentState
    evict [] s = s
    evict ((k, entry) :: rest) s =
      if s.cacheCount <= s.limits.maxCachedModules && s.cacheBytes <= s.limits.maxCacheBytes then s
      else evict rest ({ cache $= SortedMap.delete k, cacheCount $= (`minus` 1)
                       , cacheBytes $= (`minus` entry.image.byteSize), evictions $= S } s)

cacheInsert : CacheKey -> CachedImage -> ResidentState -> ResidentState
cacheInsert k img st =
  if img.byteSize > st.limits.maxCacheBytes || st.limits.maxCachedModules == 0 then st
  else let prev = SortedMap.lookup k st.cache
           oldSz = maybe 0 (\e => e.image.byteSize) prev
           cnt' = if isNothing prev then S st.cacheCount else st.cacheCount
           t' = st.tick + 1
       in enforceCacheBounds ({ tick := t', cache $= SortedMap.insert k (MkCacheEntry img t')
                              , cacheCount := cnt', cacheBytes $= (\b => minus b oldSz + img.byteSize) } st)

reverseAdj : SortedMap String ResidentDepFact -> SortedMap String (List String)
reverseAdj = foldl addMod SortedMap.empty . SortedMap.toList
  where
    depsOf : ResidentDepFact -> List String
    depsOf (ResGraphComplete ds) = ds
    depsOf (ResGraphIncomplete ds _) = ds
    addMod : SortedMap String (List String) -> (String, ResidentDepFact) -> SortedMap String (List String)
    addMod acc (m, f) = foldl (\g, dep => SortedMap.insert dep (m :: fromMaybe [] (SortedMap.lookup dep g)) g) acc (depsOf f)

computeAffected : SortedMap String ResidentDepFact -> List String -> List String -> (List String, Coverage)
computeAffected facts knownRoots changed =
  let rev = reverseAdj facts
      inc = mapMaybe (\(m, f) => case f of { ResGraphIncomplete _ _ => Just m; ResGraphComplete _ => Nothing }) (SortedMap.toList facts)
      unk = filter (\r => isNothing (SortedMap.lookup r facts)) knownRoots
      hasInc = not (null inc) || not (null unk)
      seeds = if hasInc then changed ++ inc ++ unk else changed
  in (Prelude.toList (bfs rev seeds SortedSet.empty), if hasInc then CovExpandedIncompleteGraph else CovPartialAffected)
  where
    bfs : SortedMap String (List String) -> List String -> SortedSet String -> SortedSet String
    bfs _ [] vis = vis
    bfs rev (m :: ms) vis =
      if SortedSet.contains m vis then bfs rev ms vis
      else bfs rev (fromMaybe [] (SortedMap.lookup m rev) ++ ms) (SortedSet.insert m vis)

fcToRange : String -> FC -> SourceRange
fcToRange fb EmptyFC = MkSourceRange fb 1 1 1 1 coordConventionV1
fcToRange fb (MkVirtualFC _ (sl, sc) (el, ec)) = MkSourceRange fb (sl + 1) (sc + 1) (el + 1) (ec + 1) coordConventionV1
fcToRange fb (MkFC origin (sl, sc) (el, ec)) =
  let f = case origin of { PhysicalIdrSrc m => show m; PhysicalPkgSrc p => p; Virtual _ => fb }
  in MkSourceRange f (sl + 1) (sc + 1) (el + 1) (ec + 1) coordConventionV1

computeDelta : SortedSet Diagnostic -> SortedSet Diagnostic -> DiagnosticDelta
computeDelta prev next = MkDiagnosticDelta (Prelude.toList (difference next prev)) (Prelude.toList (difference prev next)) (Prelude.toList next)

internModName : {auto c : Ref Ctxt Defs} -> String -> Core ModuleIdent
internModName nm = nsAsModuleIdent . nsOf <$> traverse intern (forget (Data.String.split (== '.') nm))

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
                   , ignoreMissingPkg := scope.scopeIgnoreMissingPkg
                   , warningsAsErrors := scope.scopeWarningsAsErr, showShadowingWarning := scope.scopeShowShadowing
                   , nativeSourceKey := scope.scopeNativeSourceKey })
    k
  result <- catch inside (\err => setWorkingDir home *> throw err)
  setWorkingDir home *> pure result

data LocalOverride = OverrideOverlay | OverrideDeleted | OverrideNone

verifyFresh : ProjectState -> SortedSet String -> SortedSet String -> FrozenInputs -> Core Bool
verifyFresh proj overlays deleted inputs = catch (withProjectCtxt proj $ do
    curProvs <- selectedProviders . package_dirs <$> getDirs
    if curProvs /= inputs.providers then pure False else allM recheck inputs.reads)
  (\_ => pure False)
  where
    declared : SortedMap String (Maybe String)
    declared = SortedMap.fromList proj.rootModules

    classifyLocal : String -> LocalOverride
    classifyLocal key =
      if SortedSet.contains key overlays then OverrideOverlay
      else if SortedSet.contains key deleted then OverrideDeleted
      else OverrideNone

    isOverridden : String -> Bool
    isOverridden key = case classifyLocal key of { OverrideNone => False; _ => True }

    checkLocal : {auto c : Ref Ctxt Defs} -> Bool -> (ModuleIdent, String, Digest) -> Core Bool
    checkLocal allowDecl (modId, oldPath, oldDig) =
      if isOverridden (show modId) then pure False else do
        mPath <- case (if allowDecl then join (SortedMap.lookup (show modId) declared) else Nothing) of
                   Just p => pure (Just p)
                   Nothing => projectSource modId
        Just curPath <- pure mPath | Nothing => pure False
        if not !(sameProjectSource curPath oldPath) then pure False else do
          Right sb <- coreLift (sourceFromFile curPath) | Left _ => pure False
          (== oldDig) <$> hashSourceBuf oldPath sb

    shadowFor : {auto c : Ref Ctxt Defs} -> ModuleIdent -> Core (Maybe String)
    shadowFor ident = case classifyLocal (show ident) of
      OverrideOverlay => shadowReason True False False ident
      OverrideDeleted => shadowReason False True False ident
      OverrideNone    => shadowReason False False False ident

    recheck : {auto c : Ref Ctxt Defs} -> SnapshotRead -> Core Bool
    recheck (SawLocal ident path dig) = checkLocal True (ident, path, dig)
    recheck (ShadowedLocal ident path dig) = checkLocal False (ident, path, dig)
    recheck (AbsentLocal ident) =
      if isOverridden (show ident) then pure False else (not . isJust) <$> projectSource ident
    recheck (UnreadableLocal path expected) = do
      Left err <- coreLift (sourceFromFile path) | Right _ => pure False
      pure (expected == err)
    recheck (AmbiguousLocal prior paths) = do
      ident <- localModuleName prior
      if isOverridden (show ident) then pure False else (== paths) <$> localSourceCandidates ident
    recheck (RejectedPackage _ Nothing) = pure False
    recheck (RejectedPackage prior (Just reason)) = do
      ident <- localModuleName prior
      let expected = interfaceDiagnostic reason
      catch (installedKey shadowFor EmptyFC ident *> pure False)
            (\err => pure $ case (expected, err) of
               (ModuleNotFound _ a, ModuleNotFound _ b) => show a == show b
               (GenericMsg _ a, GenericMsg _ b) => a == b
               _ => expected == err)
    recheck (SawPackage prior origin digest) = do
      ident <- localModuleName prior
      curDig <- installedKey shadowFor EmptyFC ident
      defs <- get Ctxt
      cf <- settledFile defs.files EmptyFC ident
      pure (sameFound origin (checkedOrigin cf) && curDig == digest)

-- Single delivery-validity producer shared by `prepareCheck` and `awaitRevision`.
data DeliveryState = DeliveryFresh DeliveredCheck | DeliveryStale (Maybe ViewState) | DeliveryNone

checkDelivery : IORef ResidentState -> ViewState -> ProjectState -> (allowPrior : Bool) -> Core DeliveryState
checkDelivery ref vw proj allowPrior = case vw.delivered of
  Nothing => pure DeliveryNone
  Just del =>
    let cur = del.revision == vw.revision && del.generation == vw.generation
    in if not allowPrior && not cur then pure DeliveryNone
       else do
         fresh <- verifyFresh proj del.overlays del.deleted del.inputs
         case (fresh, cur) of
           (True, _) => pure (DeliveryFresh del)
           (False, True) => DeliveryStale <$> coreLift (modifyView ref vw.viewId (\c =>
             if c.epoch == vw.epoch && c.revision == vw.revision && c.generation == vw.generation
               then Just (invalidateView c) else Nothing))
           (False, False) => pure (DeliveryStale Nothing)

freezeReads : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} -> {auto o : Ref ROpts REPLOpts} ->
              List SnapshotRead -> Core FrozenInputs
freezeReads raw = do
  selProvs <- selectedProviders . package_dirs <$> getDirs
  sorted <- sortBy (\a, b => compare (fst a) (fst b)) <$> traverse prepareReadKey raw
  dig <- coreLift $ hashOrThrow "Resident.freezeReads" $ \h => do
    updateU8 h 0x54
    Right () <- feedList h (\(nm, mv, d, ttc) => do
                              Right () <- feedString h nm | Left err => pure (Left err)
                              Right () <- (case mv of { Nothing => updateU8 h 0 $> Right (); Just v => updateU8 h 1 *> feedString h (show v) })
                                | Left err => pure (Left err)
                              feedStr2 h d ttc) selProvs
      | Left err => pure (Left err)
    feedList h (hashReadEntry h) (map (\(_, r, t) => (r, t)) sorted)
  pure (MkFrozenInputs selProvs (map (\(_, r, _) => r) sorted) dig)

export
projectOpen : HasIO io => ResidentService -> (workDir : String) -> (sourceDir : Maybe String) ->
              (prefixDir : Maybe String) -> (pkgDirs : List PackageDir) -> TrustScope ->
              (rootModules : List (String, Maybe String)) -> io (Either ResidentError (ResidentEnvelope Bits64))
projectOpen (MkResidentService ref) workDir sourceDir prefixDir pkgDirs scope roots = liftIO $
  if scope.scopeTtcVersion /= ttcVersion
    then pure (Left (ErrInvalidEdit ("TTC version mismatch: got " ++ show scope.scopeTtcVersion ++ ", compiler expects " ++ show ttcVersion)))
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

export
viewOpen : HasIO io => ResidentService -> (projectId : Bits64) -> (ownerToken : Bits64) ->
           io (Either ResidentError (ResidentEnvelope Bits64))
viewOpen (MkResidentService ref) pid ownerTok = liftIO $ do
  st <- readIORef ref
  Just proj <- pure (SortedMap.lookup pid st.projects) | Nothing => pure (Left (ErrUnknownProject pid))
  if length (filter (\(_, v) => v.projectId == pid) (SortedMap.toList st.views)) >= st.limits.maxViewsPerProject
    then pure (Left (ErrCapacityExceeded "maxViewsPerProject reached"))
    else do
      let vid = st.nextId
          ep  = st.tick + 1
      (snap, wk) <- viewIdentity proj 0 SortedMap.empty SortedSet.empty
      let vw = MkViewState vid pid ownerTok ep 0 0 Nothing Nothing snap snap wk SortedMap.empty
                           SortedSet.empty SortedMap.empty SortedSet.empty SortedMap.empty SortedSet.empty SortedSet.empty [] [<]
      writeIORef ref ({ nextId := vid + 1, tick := ep, views $= SortedMap.insert vid vw, fairOrder $= (++ [vid]) } st)
      pure (Right (viewEnv vw CovComplete ActViewOpen vid))

export
applyBatch : HasIO io => ResidentService -> (viewId : Bits64) -> (ownerToken : Bits64) ->
             List FileEdit -> io (Either ResidentError (ResidentEnvelope Bits64))
applyBatch svc vid ownerTok edits = withViewProj svc vid $ \ref, st, vw, proj =>
  if vw.ownerToken /= ownerTok then pure (Left (ErrNotViewOwner vid ownerTok)) else do
    vwEd <- foldlM applyEdit vw edits
    let rev' = vw.revision + 1
    (snap', wk') <- viewIdentity proj rev' vwEd.overlays vwEd.deleted
    let vw' = settleWaiters SettleAll
                ({ revision := rev', generation $= (+ 1), baseInputs := Nothing, baseSnapshot := snap'
                 , snapshotId := snap', workKey := wk'
                 , replayLog $= (:< MkReplayEntry vw.projectId vid ownerTok rev' edits) } vwEd)
    putView ref st vw'
    pure (Right (viewEnv vw' CovComplete ActApplyBatch rev'))
  where
    unread : String -> SortedMap String ResidentDepFact -> SortedMap String ResidentDepFact
    unread ident = SortedMap.insert ident (ResGraphIncomplete [] "edited and not checked")

    applyEdit : ViewState -> FileEdit -> IO ViewState
    applyEdit v (EditPut ident path txt) = do
      sb <- sourceFromString txt
      dig <- hashOrThrow "Resident.applyEdit" (\h => do
               updateU8 h 0x51
               Right () <- feedString h path | Left err => pure (Left err)
               feedSourceBuf h sb)
      pure ({ overlays $= SortedMap.insert ident (path, sb, dig), deleted $= SortedSet.delete ident, depFacts $= unread ident } v)
    applyEdit v (EditDelete ident) =
      pure ({ overlays $= SortedMap.delete ident, deleted $= SortedSet.insert ident, depFacts $= unread ident } v)

export
affectedModules : HasIO io => ResidentService -> (viewId : Bits64) -> (changed : List String) ->
                  io (Either ResidentError (ResidentEnvelope (List String)))
affectedModules svc vid changed = withViewProj svc vid $ \_, _, vw, proj =>
  let (aff, cov) = computeAffected vw.depFacts (map fst proj.rootModules) changed
  in pure (Right (viewEnv vw cov ActAffectedModules aff))

export
snapshotCacheKey : HasIO io => ResidentService -> (viewId : Bits64) -> io (Either ResidentError CacheKey)
snapshotCacheKey svc vid = withView svc vid (\_, _, vw => pure (Right vw.workKey))

export
registerWaiter : HasIO io => ResidentService -> (viewId : Bits64) -> CacheKey ->
                 io (Either ResidentError (Bits64, Bool))
registerWaiter svc vid key = withView svc vid $ \ref, st, vw =>
  if key /= vw.workKey then pure (Left (ErrInvalidWaiter 0 "cache key mismatch"))
  else if liveWaiters st >= st.limits.maxQueueDepth then pure (Left (ErrCapacityExceeded "maxQueueDepth reached"))
  else do
    let wid = st.nextId
        joined = any ((== key) . workKey) (waitedViews st)
    putView ref ({ nextId := wid + 1, sharedHits $= (if joined then S else id) } st) ({ waiters $= SortedSet.insert wid } vw)
    pure (Right (wid, joined))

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

export
subscribe : HasIO io => ResidentService -> (viewId : Bits64) -> io (Either ResidentError (ResidentEnvelope Bits64))
subscribe svc vid = withView svc vid $ \ref, st, vw => do
  let sid = st.nextId
  putView ref ({ nextId := sid + 1 } st) ({ subscribers $= SortedMap.insert sid [] } vw)
  pure (Right (viewEnv vw CovComplete ActSubscribe sid))

export
pollSubscription : HasIO io => ResidentService -> (viewId : Bits64) -> (subId : Bits64) ->
                   io (List (ResidentEnvelope DiagnosticDelta))
pollSubscription (MkResidentService ref) vid sid = liftIO $ do
  st <- readIORef ref
  case SortedMap.lookup vid st.views >>= (\vw => map (vw,) (SortedMap.lookup sid vw.subscribers)) of
    Nothing => pure []
    Just (vw, evs) => putView ref st ({ subscribers $= SortedMap.insert sid [] } vw) *> pure evs

export
nextFairView : HasIO io => ResidentService -> io (Maybe Bits64)
nextFairView (MkResidentService ref) = liftIO $ do
  st <- readIORef ref
  case st.fairOrder of
    []        => pure Nothing
    (v :: vs) => writeIORef ref ({ fairOrder := vs ++ [v] } st) *> pure (Just v)

data PreparedWork = CancelledBefore Bits64 | Computed (Maybe Bits64) CheckedOutcome CheckStats

export
data PendingCheck : Type where
  MkPendingCheck : (owner : ContextWorld) -> (pViewId, pEpoch, pGeneration, pRevision : Bits64) ->
                   (pExpectedSnap : String) -> (work : PreparedWork) -> PendingCheck

export
pendingEpoch : PendingCheck -> Bits64
pendingEpoch (MkPendingCheck _ _ ep _ _ _ _) = ep

flattenErrors : Error -> List Error
flattenErrors (AllFailed es) = concatMap (flattenErrors . snd) es
flattenErrors e = [e]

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
  let started = { waiters $= maybe id SortedSet.delete mWid, inFlightWaiters $= maybe id SortedSet.insert mWid } vw
  coreLift (putView ref st started)
  catch
    (case !(checkDelivery ref vw proj False) of
       DeliveryStale mNext => case mWid of
         Just w => pure (Left (ErrInvalidWaiter w "checked inputs changed"))
         Nothing => runCheck ref (fromMaybe started mNext) proj
       _ => runCheck ref started proj)
    (\err => coreLift (whenJust mWid (\w => ignore (modifyView ref vid (Just . settleWaiters (SettleOne w))))) *> throw err)
  where
    mkDiag : String -> DiagSeverity -> FC -> String -> Diagnostic
    mkDiag wd sev fc txt = let rng = fcToRange wd fc in MkDiagnostic sev rng.file rng txt

    runCheck : IORef ResidentState -> ViewState -> ProjectState -> Core (Either ResidentError PendingCheck)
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
        let snap = MkSourceSnapshot (SortedMap.fromList ovList) (SortedSet.fromList delList) Nothing
        files <- (.files) <$> get Ctxt
        update Files @{files} { snapshotReads := Just [] }
        res <- catch (Right <$> checkSnapshot snap PublishSessionOnly (MkObservableNeeds Nothing False True) memHooks Nothing rootMods)
                     (\err => do
                        diags <- for (flattenErrors err) (\e => mkDiag proj.workDir DiagError (fromMaybe EmptyFC (getErrorLoc e)) <$> Idris.Error.errorText e)
                        pure (Left (SortedSet.fromList diags)))
        case res of
          Right checked => do
            let warnDiags = map (uncurry (mkDiag proj.workDir DiagWarning)) checked.warnings
                direct = map (\m => (show m.modIdent, map (\i => show i.path) m.modImports)) checked.plan
            frozenIn <- freezeReads checked.observed
            pure (CheckedOk frozenIn (SortedMap.fromList (map (map ResGraphComplete) direct)) (SortedSet.fromList warnDiags), checked.stats)
          Left errDiags => do
            let msg = maybe "check failed" (.message) (head' (Prelude.toList errDiags))
                incDeps = foldl (\acc, (m, _) => SortedMap.insert m (ResGraphIncomplete [] msg) acc) vw0.depFacts proj.rootModules
            reads <- (.snapshotReads) <$> get Files @{files}
            frozenIn <- freezeReads (fromMaybe [] reads)
            pure (CheckedFailed frozenIn incDeps errDiags, emptyCheckStats)
      pure (Right (MkPendingCheck (the ResidentState !(coreLift (readIORef ref))).identity vid vw0.epoch vw0.generation vw0.revision vw0.snapshotId (Computed mWid outcome stats)))

-- Single-owner commit fence: 1. epoch, 2. gen/rev/snap, 3. cancel, 4. verifyFresh.
export
commitCheck : ResidentService -> (expectedEpoch : Bits64) -> PendingCheck ->
              Core (Either ResidentError (ResidentEnvelope (DiagnosticDelta, CheckStats)))
commitCheck svc expEpoch (MkPendingCheck owner vid issued pGen pRev pExpected work) =
  withViewProjCore svc vid $ \ref, st, vw, proj => do
    let (mWid, reportStats) = case work of
          CancelledBefore wid => (Just wid, emptyCheckStats)
          Computed wid _ stats => (wid, stats)
    True <- sameContextWorld st.identity owner | False => pure (Left (ErrForeignCheck vid))
    if vw.epoch /= expEpoch || issued /= expEpoch then do
      coreLift (writeIORef ref ({ fencedStale $= S } st))
      pure (Left (ErrStaleEpoch expEpoch vw.epoch))
     else if pGen /= vw.generation || pRev /= vw.revision || pExpected /= vw.snapshotId then do
      coreLift (writeIORef ref ({ fencedStale $= S } st))
      pure (Right (viewEnv vw CovStaleFenced ActSnapshotCheck (unchangedDelta vw, reportStats)))
     else if maybe False (\w => isJust (find (== w) vw.cancelledWaiters)) mWid then do
      let vw' = settleWaiters (SettleOne (fromMaybe 0 mWid)) vw
      coreLift (putView ref st vw')
      pure (Right (viewEnv vw' CovCancelled ActSnapshotCheck (unchangedDelta vw', emptyCheckStats)))
     else do
      let Computed _ outcome stats = work
        | CancelledBefore wid => pure (Left (ErrInvalidWaiter wid "cancel already consumed"))
      let Nothing = mWid >>= \w => toMaybe (not (SortedSet.contains w vw.inFlightWaiters)) w
        | Just wid => pure (Left (ErrInvalidWaiter wid "no active preparation"))
      let (observedIn, cov, newDeps, newDiags, isOk) = case outcome of
            CheckedOk ins ds ws     => (ins, CovComplete, ds, ws, True)
            CheckedFailed ins ds es => (ins, CovExpandedIncompleteGraph, ds, es, False)
          ovKeys = SortedSet.fromList (SortedMap.keys vw.overlays)
      fresh <- verifyFresh proj ovKeys vw.deleted observedIn
      if not fresh then do
        coreLift (putView ref ({ fencedStale $= S } st) (invalidateView vw))
        pure (Right (viewEnv vw CovStaleFenced ActSnapshotCheck (unchangedDelta vw, reportStats)))
       else do
        obsDig <- coreLift $ if isOk then pure observedIn.inputsDigest
                             else failureDigest vw.baseSnapshot observedIn.inputsDigest newDiags
        let initial = fromMaybe obsDig vw.baseInputs
        snap <- coreLift $ if obsDig == initial then pure vw.baseSnapshot else snapshotWithObs vw.baseSnapshot obsDig
        let delta = computeDelta vw.diagnostics newDiags
            env = MkEnvelope vw.projectId vid vw.epoch pRev snap cov ActSnapshotCheck delta
            resync = { coverage := CovRefusedCapacity, payload := MkDiagnosticDelta delta.active [] delta.active } env
            cap = st.limits.maxSubscriberQueue
            pushSub = \q => if cap == 0 then [] else if length q < cap then q ++ [env] else [resync]
            changed = maybe True (\del => del.revision /= pRev || del.snapshot /= snap || del.coverage /= cov || vw.diagnostics /= newDiags) vw.delivered
            newGen = if changed then vw.generation + 1 else vw.generation
            deliv = MkDeliveredCheck pRev newGen snap cov ovKeys vw.deleted observedIn
            vw' = settleWaiters (SettleCommit changed (snap /= vw.snapshotId) mWid)
                    ({ delivered := Just deliv, depFacts := newDeps, snapshotId := snap, baseInputs := Just initial
                     , generation := newGen, diagnostics := newDiags
                     , subscribers := if changed then map pushSub vw.subscribers else vw.subscribers } vw)
        coreLift (putView ref ({ tick $= (+ 1) } st) vw')
        pure (Right (map (, stats) env))

export
snapshotCheck : ResidentService -> (viewId : Bits64) -> (waiterId : Maybe Bits64) ->
                Core (Either ResidentError (ResidentEnvelope (DiagnosticDelta, CheckStats)))
snapshotCheck svc vid mWid = do
  Right pend <- prepareCheck svc vid mWid | Left err => pure (Left err)
  commitCheck svc (pendingEpoch pend) pend

export
awaitRevision : ResidentService -> (viewId : Bits64) -> (targetRev : Bits64) ->
                Core (Either ResidentError (ResidentEnvelope (DiagnosticDelta, CheckStats)))
awaitRevision svc vid targetRev = withViewProjCore svc vid $ \ref, _, vw, proj =>
  if targetRev > vw.revision then pure (Left (ErrFutureRevision targetRev vw.revision)) else do
    let check = \_ => map ({ action := ActAwaitRevision }) <$> snapshotCheck svc vid Nothing
    case vw.delivered of
      Just del =>
        if del.revision < targetRev then check ()
        else case !(checkDelivery ref vw proj True) of
               DeliveryFresh d => pure (Right (MkEnvelope vw.projectId vid vw.epoch d.revision d.snapshot d.coverage ActAwaitRevision (unchangedDelta vw, emptyCheckStats)))
               _ => check ()
      Nothing => check ()

export
retainedStats : HasIO io => ResidentService -> io RetainedStats
retainedStats (MkResidentService ref) = liftIO $ do
  st <- readIORef ref
  let subEvs = sum (map (\v => sum (map length (SortedMap.values v.subscribers))) (SortedMap.values st.views))
  pure (MkRetainedStats (length (SortedMap.keys st.projects)) (length (SortedMap.keys st.views)) (liveWaiters st)
          subEvs st.cacheCount st.cacheBytes st.evictions st.sharedHits st.fencedStale)

export
waiterCounts : HasIO io => ResidentService -> io (Nat, Nat, Nat)
waiterCounts (MkResidentService ref) = liftIO $ do
  st <- readIORef ref
  pure (liveWaiters st, length (Prelude.toList (SortedSet.fromList (map workKey (waitedViews st)))),
        sum (map (\(_, v) => length v.cancelledWaiters) (SortedMap.toList st.views)))

export
release : HasIO io => ResidentService -> (viewId : Bits64) -> (ownerToken : Bits64) ->
          io (Either ResidentError (ResidentEnvelope RetainedStats))
release svc vid ownerTok = withView svc vid $ \ref, st, vw =>
  if vw.ownerToken /= ownerTok then pure (Left (ErrNotViewOwner vid ownerTok)) else do
    writeIORef ref ({ views $= SortedMap.delete vid, fairOrder $= filter (/= vid) } st)
    Right . viewEnv vw CovComplete ActRelease <$> retainedStats svc

export
exportReplayLog : HasIO io => ResidentService -> io (List ReplayEntry)
exportReplayLog (MkResidentService ref) = liftIO (concatMap (toList . replayLog) . SortedMap.values . views <$> readIORef ref)

export
admitWireFrame : ResidentLimits -> String -> Either ResidentError String
admitWireFrame lim raw =
  let n : Nat = cast (stringByteLength raw) in
  if n > lim.maxWireFrameBytes then Left (ErrWireFrameTooLarge n lim.maxWireFrameBytes) else Right raw
