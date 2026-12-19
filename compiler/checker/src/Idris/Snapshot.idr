-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| Unified snapshot checker core (`NEON.md`).
|||
||| Replaces duplicated orchestration across `checkSource`, `buildAll`, and
||| `buildMain` with:
||| - One snapshot source resolver (overlays resolved before disk, tombstones
|||   for deleted modules, single-read source caching per snapshot check)
||| - One dependency & cycle walk (preserving import order & implicit Prelude)
||| - One KT128 (`idris-llvm/ttc-input/v1`) build-key & reuse transition
||| - One diagnostic & warning lifecycle
||| - One checked result (`CheckedSnapshot`) with `reload` and exact metrics
module Idris.Snapshot

import Core.Binary
import Core.BuildKey
import Core.Context.Log
import Core.Directory
import Core.InitPrimitives
import Core.Options
import Core.UnifyState
import Hash.KT128

import Idris.Parser
import Idris.ProcessIdr
import Idris.REPL.Common
import Idris.Syntax
import Idris.Syntax.TTC
import Idris.Pretty

import Data.Either
import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.SortedSet
import Data.String
import Libraries.Data.IntMap
import Libraries.Utils.Binary
import System.Directory
import Typecomb.Core.Cursor

%default covering

------------------------------------------------------------------------------
-- Closed Representation Types (No Flags / No Dual Paths)
------------------------------------------------------------------------------

||| Where a freshly checked module's TTC image is published.
public export
data PublishPolicy
  = PublishDisk
  | PublishSessionOnly

public export
Eq PublishPolicy where
  PublishDisk        == PublishDisk        = True
  PublishSessionOnly == PublishSessionOnly = True
  _                  == _                  = False

||| Report each open user goal while its module's elaboration environment
||| is still available. Resolved names are local to this session.
public export
GoalReporter : Type
GoalReporter = FC -> Name -> Nat -> ClosedTerm -> Core ()

||| Observables the caller requires for the root module(s).
||| Reuse is refused whenever a requested observable cannot be reconstructed
||| from a cached TTC image alone.
public export
record ObservableNeeds where
  constructor MkObservableNeeds
  needGoals    : Maybe GoalReporter
  needDecls    : Bool
  needWarnings : Bool

public export
noExtraObservables : ObservableNeeds
noExtraObservables = MkObservableNeeds Nothing False False

||| Immutable in-memory overlay view over a project's source files.
||| Overlays take precedence over disk for every direct and transitive import;
||| tombstones hide deleted modules even if an old file still sits on disk.
public export
record SourceSnapshot where
  constructor MkSourceSnapshot
  overlays        : SortedMap ModuleIdent (String, SourceBuf)
  deleted         : SortedSet ModuleIdent
  nativeSourceKey : Maybe String

public export
emptySnapshot : Maybe String -> SourceSnapshot
emptySnapshot nk = MkSourceSnapshot SortedMap.empty SortedSet.empty nk

public export
singleOverlaySnapshot : ModuleIdent -> String -> SourceBuf -> Maybe String -> SourceSnapshot
singleOverlaySnapshot ident path sb nk =
  MkSourceSnapshot (SortedMap.singleton ident (path, sb)) SortedSet.empty nk

||| An immutable checked TTC image cached in memory for resident reuse.
public export
record CachedImage where
  constructor MkCachedImage
  buildKey     : BuildKey
  sourcePath   : String
  image        : Binary
  hadWarnings  : Bool
  declarations : List (Name, FC)
  directDeps   : List ModuleIdent
  byteSize     : Nat

||| Explicit lookup/insert hooks for a resident session's bounded image cache.
public export
record MemoryCacheHooks where
  constructor MkMemoryCacheHooks
  lookupImage : ModuleIdent -> BuildKey -> Core (Maybe CachedImage)
  storeImage  : ModuleIdent -> CachedImage -> Core ()

public export
noMemoryCache : MemoryCacheHooks
noMemoryCache = MkMemoryCacheHooks (\_, _ => pure Nothing) (\_, _ => pure ())

||| Exact instrumentation counters collected during a snapshot check.
public export
record CheckStats where
  constructor MkCheckStats
  headersParsed     : Nat
  modulesElaborated : Nat
  modulesReusedDisk : Nat
  modulesReusedMem  : Nat
  imagesLoaded      : Nat
  bytesHashed       : Bits64
  bytesCopied       : Bits64

public export
emptyCheckStats : CheckStats
emptyCheckStats = MkCheckStats 0 0 0 0 0 0 0

||| Planned module in topological dependency order, holding the exact bytes
||| that were parsed for its header so elaboration never re-opens disk.
public export
record PlannedMod where
  constructor MkPlannedMod
  modFile     : String
  modIdent    : ModuleIdent
  modSource   : SourceBuf
  modImports  : List Import
  fromOverlay : Bool

||| Dependency status recorded for every module touched by a snapshot walk.
public export
data DepGraphFact
  = GraphComplete (List ModuleIdent)
  | GraphIncomplete (List ModuleIdent) String

||| Unified output of `checkSnapshot` consumed by CLI builds, `--check`,
||| `--interface`, `--library`, `--build-pkg`, and `Idris.Resident`.
public export
record CheckedSnapshot where
  constructor MkCheckedSnapshot
  orderedMods  : List ModuleIdent
  dependencies : List String
  declarations : List (Name, FC)
  buildKeys    : SortedMap ModuleIdent BuildKey
  depFacts     : SortedMap ModuleIdent DepGraphFact
  warnings     : List Warning
  stats        : CheckStats
  reload       : Core ()

------------------------------------------------------------------------------
-- Single Snapshot Source Resolver & Dependency Walk
------------------------------------------------------------------------------

declarationNames : PDecl -> List (Name, FC)
declarationNames (MkFCVal _ (PClaim claim)) =
  map (\(_, MkFCVal fc name) => (name, fc)) (forget claim.type.val.names)
declarationNames (MkFCVal _ (PMutual ds)) = concatMap declarationNames ds
declarationNames _ = []

reportGoals : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
              GoalReporter -> Core ()
reportGoals report = do
  defs <- get Ctxt
  for_ (IntMap.toList !getHoles) $ \(i, (fc, name)) =>
    when (isUserName name) $ do
      Just gd <- lookupCtxtExact (Resolved i) defs.gamma | Nothing => pure ()
      case gd.definition of
        Hole n flags => unless flags.implbind $ report fc name n gd.type
        _ => pure ()

data Discovery = Declared FileName | Visiting | Settled
data Work = Discover ModuleIdent | Finish PlannedMod

resolveSnapshotSource : {auto c : Ref Ctxt Defs} ->
                        SourceSnapshot ->
                        Maybe FileName ->
                        ModuleIdent ->
                        Core (Maybe (String, SourceBuf, Bool))
resolveSnapshotSource snap declaredPath ident =
  case SortedMap.lookup ident snap.overlays of
    Just (p, sb) => pure (Just (p, sb, True))
    Nothing =>
      if SortedSet.contains ident snap.deleted
        then pure Nothing
        else do
          mPath <- case declaredPath of
                     Just p  => pure (the (Maybe String) (Just p))
                     Nothing => projectSource ident
          case mPath of
            Nothing => pure Nothing
            Just p => do
              Right sb <- coreLift (sourceFromFile p)
                | Left err => throw (FileErr p err)
              pure (Just (p, sb, False))

||| Walk the full local dependency graph starting from `roots` using one
||| snapshot resolver (overlays before disk), catching cycles and preserving
||| exact header import order (including implicit `Prelude`).
export
walkSnapshot : {auto c : Ref Ctxt Defs} ->
               {auto o : Ref ROpts REPLOpts} ->
               SourceSnapshot ->
               List (ModuleIdent, Maybe FileName) ->
               Core (List PlannedMod, Nat)
walkSnapshot snap roots =
  let declared = foldr (\(nm, mp), acc =>
                          case mp of
                            Just f  => SortedMap.insert nm (Declared f) acc
                            Nothing => acc)
                       SortedMap.empty roots
  in go (map (Discover . fst) roots) declared [] 0
  where
    active : Work -> Maybe ModuleIdent
    active (Finish m)   = Just m.modIdent
    active (Discover _) = Nothing

    go : List Work -> SortedMap ModuleIdent Discovery -> List PlannedMod -> Nat -> Core (List PlannedMod, Nat)
    go [] _ done hdrs = pure (reverse done, hdrs)
    go (Finish m :: rest) seen done hdrs =
      go rest (SortedMap.insert m.modIdent Settled seen) (m :: done) hdrs
    go (Discover ident :: rest) seen done hdrs =
      case SortedMap.lookup ident seen of
        Just Settled => go rest seen done hdrs
        Just Visiting =>
          let chain = takeWhile (/= ident) (mapMaybe active rest)
          in throw (CyclicImports (ident :: reverse chain ++ [ident]))
        Just (Declared file) => expand (Just file) ident rest seen done hdrs
        Nothing => expand Nothing ident rest seen done hdrs
      where
        expand : Maybe FileName -> ModuleIdent -> List Work ->
                 SortedMap ModuleIdent Discovery -> List PlannedMod -> Nat ->
                 Core (List PlannedMod, Nat)
        expand mDeclared nm remaining s acc hCount = do
          Just (path, sb, isOv) <- resolveSnapshotSource snap mDeclared nm
            | Nothing => go remaining (SortedMap.insert nm Settled s) acc hCount
          header <- headerFrom path nm sb
          let deps = map (.path) header.imports
              close = Finish (MkPlannedMod path nm sb header.imports isOv)
          go (foldr ((::) . Discover) (close :: remaining) deps)
             (SortedMap.insert nm Visiting s)
             acc
             (S hCount)

------------------------------------------------------------------------------
-- Single Installed-Dependency Identity Lookup & Disk/Memory Reuse Decision
------------------------------------------------------------------------------

installedDepKey : {auto c : Ref Ctxt Defs} ->
                  List (String, Found) ->
                  ModuleIdent ->
                  Core DepKey
installedDepKey dirs ident = do
  files <- (.files) <$> get Ctxt
  Right checked <- nsToPathWith files dirs EmptyFC ident
    | Left _ => pure DepMissing
  case checked.file of
    OnDisk path => do
      Just hd <- readTTCHeadInfo path | Nothing => hashRawFile path
      case hd.buildKey of
        Just bk => pure (DepInstalled (buildKeyDigest bk))
        Nothing => hashRawFile path
    InSession _ bin => do
      Just dig <- coreLift (hashTtcBytes bin.buf 0 bin.used)
        | Nothing => pure DepMissing
      pure (DepInstalled dig)
  where
    hashRawFile : String -> Core DepKey
    hashRawFile path = do
      Right bin <- coreLift (readFromFile path) | Left _ => pure DepMissing
      Just dig <- coreLift (hashTtcBytes bin.buf 0 bin.used) | Nothing => pure DepMissing
      pure (DepInstalled dig)

resolveDepEntries : {auto c : Ref Ctxt Defs} ->
                    List (String, Found) ->
                    SortedMap ModuleIdent BuildKey ->
                    List Import ->
                    Core (List DepKeyEntry, Maybe Import)
resolveDepEntries extDirs localKeys imps = go imps [] Nothing
  where
    go : List Import -> List DepKeyEntry -> Maybe Import -> Core (List DepKeyEntry, Maybe Import)
    go [] acc missing = pure (reverse acc, missing)
    go (imp :: rest) acc missing =
      case SortedMap.lookup imp.path localKeys of
        Just bk =>
          go rest (MkDepKeyEntry imp.path imp.reexport imp.nameAs (DepLocal bk) :: acc) missing
        Nothing => do
          dk <- installedDepKey extDirs imp.path
          let miss' = case (missing, dk) of
                        (Nothing, DepMissing) => Just imp
                        _                     => missing
          go rest (MkDepKeyEntry imp.path imp.reexport imp.nameAs dk :: acc) miss'

data ReuseChoice
  = ReuseFromMemory CachedImage
  | ReuseFromDisk String
  | MustElaborate

decideReuse : {auto c : Ref Ctxt Defs} ->
              PublishPolicy ->
              ObservableNeeds ->
              MemoryCacheHooks ->
              (isRoot : Bool) ->
              (hasMissingDep : Bool) ->
              (fromOverlay : Bool) ->
              ModuleIdent ->
              BuildKey ->
              String ->
              Core ReuseChoice
decideReuse policy obs memCache isRoot hasMissingDep fromOverlay ident expectedKey ttcFile =
  if hasMissingDep then pure MustElaborate
  else if isRoot && isJust obs.needGoals then pure MustElaborate
  else do
    -- 1. Check in-memory resident cache first (holds declarations too!).
    mMem <- memCache.lookupImage ident expectedKey
    case mMem of
      Just cached =>
        if cached.buildKey == expectedKey
           && not (obs.needWarnings && cached.hadWarnings)
          then pure (ReuseFromMemory cached)
          else checkDisk
      Nothing => checkDisk
  where
    checkDisk : Core ReuseChoice
    checkDisk =
      if isRoot && obs.needDecls then pure MustElaborate
      else if policy == PublishSessionOnly && fromOverlay then pure MustElaborate
      else do
        True <- coreLift (exists ttcFile) | False => pure MustElaborate
        Just hd <- readTTCHeadInfo ttcFile | Nothing => pure MustElaborate
        let keyMatches = hd.buildKey == Just expectedKey
            warnOk = not (obs.needWarnings && hd.hadWarnings)
        if keyMatches && warnOk && hd.sizeValid
          then pure (ReuseFromDisk ttcFile)
          else pure MustElaborate

------------------------------------------------------------------------------
-- Single Unified Snapshot Checker Pipeline
------------------------------------------------------------------------------

||| Check `roots` under `snap` with one resolver, one dependency walk, one
||| KT128 reuse decision, one warning/error lifecycle, and one `CheckedSnapshot`.
export
checkSnapshot : {auto c : Ref Ctxt Defs} ->
                {auto s : Ref Syn SyntaxInfo} ->
                {auto o : Ref ROpts REPLOpts} ->
                SourceSnapshot ->
                PublishPolicy ->
                ObservableNeeds ->
                MemoryCacheHooks ->
                (primaryRoot : Maybe ModuleIdent) ->
                List (ModuleIdent, Maybe FileName) ->
                Core CheckedSnapshot
checkSnapshot snap policy obs memCache primaryRoot roots = do
  (mods, hdrsParsed) <- walkSnapshot snap roots
  -- Header parsing may record warnings into Ctxt before per-module checking;
  -- clear so each module owns its own warning lifecycle cleanly.
  update Ctxt { warnings := [] }
  let totalMods = length mods
      rootSet = foldl (\acc, (nm, _) => SortedSet.insert nm acc) SortedSet.empty roots
      initStats = { headersParsed := hdrsParsed } emptyCheckStats
  extDirs <- extraSearchDirectories
  (keys, depsMap, rootDecls, allWarnings, stats, rootStore) <-
    stepMods extDirs rootSet 1 totalMods mods SortedMap.empty SortedMap.empty [] [] initStats (pure ())
  let reloadAct = case primaryRoot of
        Nothing => pure ()
        Just mainIdent => do
          rootStore
          u <- newRef UST initUState
          Right rootFile <- nsToPath EmptyFC mainIdent | Left err => throw err
          ignore (readAsMain mainIdent rootFile.file)
      localDeps = mapMaybe (\m => if Just m.modIdent == primaryRoot then Nothing else Just m.modFile) mods
  pure (MkCheckedSnapshot
          (map (.modIdent) mods)
          localDeps
          rootDecls
          keys
          depsMap
          allWarnings
          stats
          reloadAct)
  where
    stepMods : List (String, Found) ->
               SortedSet ModuleIdent ->
               Nat -> Nat -> List PlannedMod ->
               SortedMap ModuleIdent BuildKey ->
               SortedMap ModuleIdent DepGraphFact ->
               List (Name, FC) ->
               List Warning ->
               CheckStats ->
               Core () ->
               Core (SortedMap ModuleIdent BuildKey,
                     SortedMap ModuleIdent DepGraphFact,
                     List (Name, FC),
                     List Warning,
                     CheckStats,
                     Core ())
    stepMods _ _ _ _ [] keys df decls ws st rootStore =
      pure (keys, df, decls, ws, st, rootStore)
    stepMods extDirs rootSet num totalLen (m :: ms) keys df decls ws st rootStore = do
      let isRoot = maybe (SortedSet.contains m.modIdent rootSet) (== m.modIdent) primaryRoot
          directDepIds = map (.path) m.modImports
      (depEntries, mMissing) <- resolveDepEntries extDirs keys m.modImports
      case mMissing of
        Just missImp => throw (ModuleNotFound missImp.loc missImp.path)
        Nothing => pure ()
      defs0 <- get Ctxt
      let effNativeKey = snap.nativeSourceKey <+> defs0.options.session.nativeSourceKey
          semOpts = semanticBuildOpts ttcVersion defs0.options.session defs0.options.elabDirectives effNativeKey
          litCls  = classifyLitSource m.modFile
      (bkey, srcBytes) <- coreLift (computeBuildKey semOpts m.modIdent litCls m.modSource depEntries)
      ttcFile <- moduleFileName m.modIdent "ttc"
      choice <- decideReuse policy obs memCache isRoot False m.fromOverlay m.modIdent bkey ttcFile
      let stHash = { bytesHashed $= (+ srcBytes) } st
          df' = SortedMap.insert m.modIdent (GraphComplete directDepIds) df
          keys' = SortedMap.insert m.modIdent bkey keys
      case choice of
        ReuseFromMemory cached => do
          installSessionTTC m.modIdent cached.sourcePath cached.image
          let decls' = if isRoot then cached.declarations else decls
              st' = { modulesReusedMem $= S, imagesLoaded $= S } stHash
          stepMods extDirs rootSet (S num) totalLen ms keys' df' decls' ws st' rootStore
        ReuseFromDisk diskPath => do
          registerDiskTTC m.modIdent diskPath
          let st' = { modulesReusedDisk $= S, imagesLoaded $= S } stHash
          stepMods extDirs rootSet (S num) totalLen ms keys' df' decls ws st' rootStore
        MustElaborate => do
          clearCtxt
          addPrimitives
          lazyActive True
          setUnboundImplicits True
          u <- newRef UST initUState
          dl <- newRef DLY (the DelayedElabs [])
          put Syn initSyntax
          let pad = minus (length (show totalLen)) (length (show num))
              msgPrefix : Doc IdrisAnn
                = pretty0 (replicate pad ' ') <+> byShow num <+> slash <+> byShow totalLen <+> colon
              buildMsg : Doc IdrisAnn
                = pretty0 m.modIdent <++> parens (pretty0 m.modFile)
              banner : Doc IdrisAnn
                = if policy == PublishDisk
                    then msgPrefix <++> "Building" <++> buildMsg
                    else pretty0 m.modIdent
          (errs, pdecls) <- processMod m.modFile banner m.modSource m.modIdent
          when (null errs && isRoot) $
            whenJust obs.needGoals reportGoals
          curDefs <- get Ctxt
          let modWarnings = reverse curDefs.warnings
              hadWarns = not (null modWarnings)
          warnErrs <- emitWarningsAndErrors errs
          let allErrs = warnErrs ++ errs
          case allErrs of
            (e :: _) => throw e
            [] => do
              syn <- get Syn
              let mDecls = if isRoot || obs.needDecls then concatMap declarationNames pdecls else []
              storeAct <- case policy of
                PublishDisk => do
                  makeBuildDirectory m.modIdent
                  mNum <- moduleNumber (!(get Ctxt)).files m.modIdent
                  writeToTTCWithKey syn m.modFile mNum ttcFile bkey hadWarns
                  pure (pure ())
                PublishSessionOnly => do
                  img <- buildSessionTTC syn bkey hadWarns
                  let cached = MkCachedImage bkey m.modFile img hadWarns mDecls directDepIds (cast img.used)
                  memCache.storeImage m.modIdent cached
                  if isRoot && obs.needDecls
                    then pure (installSessionTTC m.modIdent m.modFile img)
                    else do
                      installSessionTTC m.modIdent m.modFile img
                      pure (pure ())
              let decls' = if isRoot then mDecls else decls
                  rootStore' = if isRoot then storeAct else rootStore
                  st' = { modulesElaborated $= S } stHash
              stepMods extDirs rootSet (S num) totalLen ms keys' df' decls' (ws ++ modWarnings) st' rootStore'
