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
||| - One checked result (`CheckedSnapshot`) with `reload`
module Idris.Snapshot

import Core.Binary
import Core.BuildKey
import Core.Context.Log
import Core.Directory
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
import public Typecomb.Core.Cursor
import Libraries.Data.NameMap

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

||| How many modules a snapshot check elaborated, and took from the cache.
public export
record CheckStats where
  constructor MkCheckStats
  modulesElaborated : Nat
  modulesReusedMem  : Nat

public export
emptyCheckStats : CheckStats
emptyCheckStats = MkCheckStats 0 0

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

||| Unified output of `checkSnapshot` consumed by CLI builds, `--check`,
||| `--interface`, `--library`, `--build-pkg`, and `Idris.Resident`.
public export
record CheckedSnapshot where
  constructor MkCheckedSnapshot
  dependencies : List String
  declarations : List (Name, FC)
  buildKeys    : SortedMap ModuleIdent BuildKey
  directDeps   : SortedMap ModuleIdent (List ModuleIdent)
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

data Discovery = Declared (Maybe FileName) | Visiting | Settled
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
||| exact header import order (including implicit `Prelude`). An import without
||| a source is a package's; a root without one is missing.
export
walkSnapshot : {auto c : Ref Ctxt Defs} ->
               {auto o : Ref ROpts REPLOpts} ->
               SourceSnapshot ->
               List (ModuleIdent, Maybe FileName) ->
               Core (List PlannedMod)
walkSnapshot snap roots =
  let declared = foldr (\(nm, mp), acc => SortedMap.insert nm (Declared mp) acc) SortedMap.empty roots
  in go (map (Discover . fst) roots) declared []
  where
    active : Work -> Maybe ModuleIdent
    active (Finish m)   = Just m.modIdent
    active (Discover _) = Nothing

    go : List Work -> SortedMap ModuleIdent Discovery -> List PlannedMod -> Core (List PlannedMod)
    go [] _ done = pure (reverse done)
    go (Finish m :: rest) seen done =
      go rest (SortedMap.insert m.modIdent Settled seen) (m :: done)
    go (Discover ident :: rest) seen done =
      case SortedMap.lookup ident seen of
        Just Settled => go rest seen done
        Just Visiting =>
          let chain = takeWhile (/= ident) (mapMaybe active rest)
          in throw (CyclicImports (ident :: reverse chain ++ [ident]))
        Just (Declared file) => do
          Just source <- resolveSnapshotSource snap file ident
            | Nothing => throw (ModuleNotFound EmptyFC ident)
          expand source
        Nothing => do
          Just source <- resolveSnapshotSource snap Nothing ident
            | Nothing => go rest (SortedMap.insert ident Settled seen) done
          expand source
      where
        expand : (String, SourceBuf, Bool) -> Core (List PlannedMod)
        expand (path, sb, isOv) = do
          header <- headerFrom path ident sb
          let deps = map (.path) header.imports
              close = Finish (MkPlannedMod path ident sb header.imports isOv)
          go (foldr ((::) . Discover) (close :: rest) deps)
             (SortedMap.insert ident Visiting seen) done

------------------------------------------------------------------------------
-- Single Installed-Dependency Identity Lookup & Disk/Memory Reuse Decision
------------------------------------------------------------------------------

resolveDep : {auto c : Ref Ctxt Defs} ->
             SortedMap ModuleIdent BuildKey -> Import -> Core DepKeyEntry
resolveDep keys imp =
  case SortedMap.lookup imp.path keys of
    Just bk => pure (entry LocalSource (buildKeyDigest bk))
    Nothing => entry InstalledTTC <$> installedKey imp.loc imp.path
  where
    entry : DepOrigin -> Digest -> DepKeyEntry
    entry = MkDepKeyEntry imp.path imp.reexport imp.nameAs

data ReuseChoice
  = ReuseFromMemory CachedImage
  | ReuseFromDisk String (CheckedTTC TTCHead ModuleFile)
  | MustElaborate

decideReuse : {auto c : Ref Ctxt Defs} ->
              PublishPolicy ->
              ObservableNeeds ->
              MemoryCacheHooks ->
              (isRoot : Bool) ->
              (fromOverlay : Bool) ->
              ModuleIdent ->
              BuildKey ->
              String ->
              Core ReuseChoice
decideReuse policy obs memCache isRoot fromOverlay ident expectedKey ttcFile =
  if isRoot && (isJust obs.needGoals || obs.needDecls) then pure MustElaborate
  else do
    -- The in-memory resident cache first.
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
      if policy == PublishSessionOnly && fromOverlay then pure MustElaborate
      else do
        defs <- get Ctxt
        Just file <- verifyTTCSource defs.gamma.idents (OnDisk ttcFile)
          | Nothing => pure MustElaborate
        let hd = ttcHead file
        if hd.headKey == buildKeyDigest expectedKey && not (obs.needWarnings && hd.headHadWarnings)
          then pure (ReuseFromDisk ttcFile file)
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
  mods <- walkSnapshot snap roots
  -- Header parsing may record warnings into Ctxt before per-module checking;
  -- clear so each module owns its own warning lifecycle cleanly.
  update Ctxt { warnings := [] }
  let totalMods = length mods
      rootSet = foldl (\acc, (nm, _) => SortedSet.insert nm acc) SortedSet.empty roots
  files <- (.files) <$> get Ctxt
  pending <- traverse (\m => (\n => (n.number, the (Maybe Digest) Nothing)) <$> moduleNumber files m.modIdent) mods
  update Files @{files} { settled := fromList pending, images := empty,
                         importsOf := empty, holders := empty, clashes := [] }
  (keys, depsMap, rootDecls, allWarnings, stats) <-
    stepMods rootSet 1 totalMods mods SortedMap.empty SortedMap.empty [] [] emptyCheckStats
  let reloadAct = case primaryRoot of
        Nothing => pure ()
        Just mainIdent => do
          u <- newRef UST initUState
          rootFile <- settledFile files EmptyFC mainIdent
          ignore (readAsMain mainIdent rootFile.file)
      localDeps = mapMaybe (\m => if Just m.modIdent == primaryRoot then Nothing else Just m.modFile) mods
  pure (MkCheckedSnapshot
          localDeps
          rootDecls
          keys
          depsMap
          allWarnings
          stats
          reloadAct)
  where
    stepMods : SortedSet ModuleIdent ->
               Nat -> Nat -> List PlannedMod ->
               SortedMap ModuleIdent BuildKey ->
               SortedMap ModuleIdent (List ModuleIdent) ->
               List (Name, FC) ->
               List Warning ->
               CheckStats ->
               Core (SortedMap ModuleIdent BuildKey,
                     SortedMap ModuleIdent (List ModuleIdent),
                     List (Name, FC),
                     List Warning,
                     CheckStats)
    stepMods _ _ _ [] keys df decls ws st =
      pure (keys, df, decls, ws, st)
    stepMods rootSet num totalLen (m :: ms) keys df decls ws st = do
      setCurrentElabSource m.modSource
      let isRoot = maybe (SortedSet.contains m.modIdent rootSet) (== m.modIdent) primaryRoot
      defs0 <- get Ctxt
      depEntries <- traverse (resolveDep keys) m.modImports
      let effNativeKey = snap.nativeSourceKey <+> defs0.options.session.nativeSourceKey
          litCls  = classifyLitSource m.modFile
      bkey <- coreLift (computeBuildKey ttcVersion defs0.options.session effNativeKey m.modIdent litCls m.modSource depEntries)
      ttcFile <- moduleFileName m.modIdent "ttc"
      choice <- decideReuse policy obs memCache isRoot m.fromOverlay m.modIdent bkey ttcFile
      let df' = SortedMap.insert m.modIdent (map (.path) m.modImports) df
          keys' = SortedMap.insert m.modIdent bkey keys
      case choice of
        ReuseFromMemory cached => do
          installSessionTTC m.modIdent cached.sourcePath bkey cached.image
          stepMods rootSet (S num) totalLen ms keys' df' decls ws ({ modulesReusedMem $= S } st)
        ReuseFromDisk diskPath file => do
          registerDiskTTC m.modIdent diskPath file
          stepMods rootSet (S num) totalLen ms keys' df' decls ws st
        MustElaborate => do
          resetContext
          u <- newRef UST initUState
          dl <- newRef DLY (the DelayedElabs [])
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
              let decls' = if isRoot then concatMap declarationNames pdecls else decls
                  depDigs = map (\e => (e.depIdent, e.depDigest)) depEntries
              case policy of
                PublishDisk => do
                  makeBuildDirectory m.modIdent
                  mNum <- moduleNumber (!(get Ctxt)).files m.modIdent
                  writeToTTCWithKey syn m.modFile mNum ttcFile bkey depDigs hadWarns
                PublishSessionOnly => do
                  img <- buildSessionTTC syn bkey depDigs hadWarns
                  memCache.storeImage m.modIdent (MkCachedImage bkey m.modFile img hadWarns (cast img.used))
                  installSessionTTC m.modIdent m.modFile bkey img
              stepMods rootSet (S num) totalLen ms keys' df' decls' (ws ++ modWarnings) ({ modulesElaborated $= S } st)
