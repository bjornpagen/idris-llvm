-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| Source resolution, checking and the declaration world of a checked root.
module Idris.Snapshot

import Core.Binary
import Core.BuildKey
import Core.Context.Log
import Core.Directory
import Core.Options
import Core.UnifyState
import Hash.KT128

import Idris.Error
import Idris.Parser
import Idris.ProcessIdr
import Idris.REPL.Common
import Idris.Syntax
import Idris.Syntax.TTC
import Idris.Pretty

import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap
import Data.SortedSet
import Data.String
import Libraries.Data.IntMap
import public Typecomb.Core.Cursor

%default covering

||| Where a freshly checked module's TTC image is published.
public export
data PublishPolicy
  = PublishDisk
  | PublishSessionOnly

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
  sourcePath   : String
  image        : Binary
  byteSize     : Nat

||| Explicit lookup/insert hooks for a resident session's bounded image cache.
public export
record MemoryCacheHooks where
  constructor MkMemoryCacheHooks
  lookupImage : ModuleIdent -> BuildKey -> Core (Maybe CachedImage)
  storeImage  : ModuleIdent -> BuildKey -> CachedImage -> Core ()

public export
noMemoryCache : MemoryCacheHooks
noMemoryCache = MkMemoryCacheHooks (\_, _ => pure Nothing) (\_, _, _ => pure ())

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

-- The module number addresses this particular reload. Its name and checked
-- image survive a different numbering on another host.
Producer : Type
Producer = (ModuleIdent, CheckedTTC TTCHead ModuleFile)

export
data CheckedWorld = FromRoot ModuleIdent Context (IntMap Producer)

export total
worldRoot : CheckedWorld -> ModuleIdent
worldRoot (FromRoot name _ _) = name

export total
worldInputs : CheckedWorld -> List (String, Digest)
worldInputs (FromRoot _ _ images) = sort (map (\(m, file) => (show m, (ttcHead file).headKey)) (IntMap.values images))

export
data Declaration : (0 world : CheckedWorld) -> (0 def : GlobalDef) -> Type where
  OwnedBy : {0 i : Int} -> (source : Producer) -> (0 member : IntMap.lookup i images = Just source) ->
            (def : GlobalDef) -> Declaration (FromRoot root ctx images) def

export total
producerModule : Declaration world def -> ModuleIdent
producerModule (OwnedBy (m, _) _ _) = m

export total
producerKey : Declaration world def -> Digest
producerKey (OwnedBy (_, file) _ _) = (ttcHead file).headKey

export total
declarationName : Declaration world def -> Name
declarationName (OwnedBy _ _ def) = def.fullname

-- Only the checker installs primitives without a file. A decoded import
-- keeps the module of its coded slot, including private and erased imports.
export total
resolveBinding : (w : CheckedWorld) -> Name ->
                 Core (Maybe (Either (arity : Nat ** PrimFn arity) (d : GlobalDef ** Declaration w d)))
resolveBinding (FromRoot root ctx images) name = do
  Just (idx, entry) <- lookupContextEntry name ctx | Nothing => pure Nothing
  case entry of
    Decoded d => case d.definition of
      Builtin {arity} op => pure (Just (Left (arity ** op)))
      _ => pure Nothing
    LoadedDef m d => pure (issue m.number d)
    Coded m _ _ _ => issue m.number <$> decode ctx (KeepsDecodedAt idx) entry
  where
    issue : Int -> GlobalDef -> Maybe (Either (arity : Nat ** PrimFn arity) (d : GlobalDef ** Declaration (FromRoot root ctx images) d))
    issue i d with (IntMap.lookup i images) proof owner
      _ | Nothing = Nothing
      _ | Just src = Just (Right (d ** OwnedBy {i} src owner d))

export total
resolveDeclaration : (w : CheckedWorld) -> Name -> Core (Maybe (d : GlobalDef ** Declaration w d))
resolveDeclaration w name = do
  Just (Right decl) <- resolveBinding w name | _ => pure Nothing
  pure (Just decl)

public export total
Reload : Maybe ModuleIdent -> Type
Reload Nothing = ()
Reload (Just _) = CheckedWorld

public export
record CheckedSnapshot (result : Type) where
  constructor MkCheckedSnapshot
  dependencies : List String
  declarations : List (Name, FC)
  plan         : List PlannedMod
  -- Told while its own module's names and source were at hand.
  warnings     : List (FC, String)
  stats        : CheckStats
  reload       : Core result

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
    do Just gd <- lookupCtxtExact (Resolved i) defs.gamma | Nothing => pure ()
       let Hole n WrittenGoal = gd.definition | _ => pure ()
       report fc name n gd.type

data Discovery = Declared (Maybe FileName) | Visiting | Settled
data Work = Discover FC ModuleIdent | Finish PlannedMod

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
  in go (map (Discover EmptyFC . fst) roots) declared []
  where
    active : Work -> Maybe ModuleIdent
    active (Finish m)   = Just m.modIdent
    active (Discover _ _) = Nothing

    go : List Work -> SortedMap ModuleIdent Discovery -> List PlannedMod -> Core (List PlannedMod)
    go [] _ done = pure (reverse done)
    go (Finish m :: rest) seen done =
      go rest (SortedMap.insert m.modIdent Settled seen) (m :: done)
    go (Discover loc ident :: rest) seen done =
      case SortedMap.lookup ident seen of
        Just Settled => go rest seen done
        Just Visiting =>
          let chain = takeWhile (/= ident) (mapMaybe active rest)
          in throw (GenericMsg loc ("Module imports form a cycle: " ++ joinBy " -> " (map show (ident :: reverse chain ++ [ident]))))
        Just (Declared file) => do
          Just source <- resolveSnapshotSource snap file ident
            | Nothing => throw (ModuleNotFound loc ident)
          expand source
        Nothing => do
          Just source <- resolveSnapshotSource snap Nothing ident
            | Nothing => go rest (SortedMap.insert ident Settled seen) done
          expand source
      where
        expand : (String, SourceBuf, Bool) -> Core (List PlannedMod)
        expand (path, sb, isOv) = do
          header <- headerFrom path ident sb
          let close = Finish (MkPlannedMod path ident sb header.imports isOv)
          go (map (\i => Discover i.loc i.path) header.imports ++ close :: rest)
             (SortedMap.insert ident Visiting seen) done

-- The same settlement table contains finished sources and the installed
-- closure. Pending sources cannot be satisfied by an installed namesake.
resolveDep : {auto c : Ref Ctxt Defs} -> Import -> Core (Import, Found, Digest)
resolveDep imp = do
  key <- installedKey imp.loc imp.path
  file <- settledFile (!(get Ctxt)).files imp.loc imp.path
  pure (imp, file.foundIn, key)

reuse : {auto c : Ref Ctxt Defs} -> PublishPolicy -> ObservableNeeds -> MemoryCacheHooks -> Bool ->
        PlannedMod -> BuildKey -> List (ModuleIdent, Digest) -> String -> CheckStats -> Core (Maybe CheckStats)
reuse policy obs cache root m key deps path st = do
  False <- pure (root && (isJust obs.needGoals || obs.needDecls)) | True => pure Nothing
  case !(cache.lookupImage m.modIdent key) of
    Just img => do
      let src = InSession img.sourcePath ({ loc := 0 } img.image)
      file <- openTTC (!(get Ctxt)).gamma.idents src
      if obs.needWarnings && (ttcHead file).headHadWarnings then disk else
        accept src file ({ modulesReusedMem $= S } st)
    Nothing => disk
  where
    accept : TTCSource -> CheckedTTC TTCHead ModuleFile -> CheckStats -> Core (Maybe CheckStats)
    accept src file next = do
      let hd = ttcHead file
      unless (hd.headKey == buildKeyDigest key && hd.headDepDigests == deps) $
        throw (GenericMsg EmptyFC ("stale interface " ++ show m.modIdent ++ ": inconsistent checked inputs"))
      registerCheckedTTC m.modIdent src file
      pure (Just next)

    disk : Core (Maybe CheckStats)
    disk = do
      False <- pure (case policy of PublishDisk => False; PublishSessionOnly => m.fromOverlay) | True => pure Nothing
      Just file <- verifyTTCSource (!(get Ctxt)).gamma.idents (OnDisk path) | Nothing => pure Nothing
      let hd = ttcHead file
      True <- pure (hd.headKey == buildKeyDigest key && not (obs.needWarnings && hd.headHadWarnings)) | False => pure Nothing
      accept (OnDisk path) file st

-- A later snapshot may already have replaced the session table. Reload
-- from this check's settlement, retaining only the images the root read.
loadRoot : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
           (root : Maybe ModuleIdent) -> Options -> Ref Interned Idents -> ModuleFiles -> Core (Reload root)
loadRoot Nothing _ _ _ = pure ()
loadRoot (Just root) opts ids settled = do
  files <- newRef Files settled
  update Ctxt { files := files, options := opts, gamma->idents := ids }
  u <- newRef UST initUState
  main <- settledFile files EmptyFC root
  InBuild <- pure main.foundIn | _ => throw (ModuleNotFound EmptyFC root)
  ignore (readAsMain root main.file)
  defs <- get Ctxt
  ready <- get Files @{files}
  images <- for defs.allImported $ \m => do
    Just slot <- pure (SortedMap.lookup m.ident ready.numbers) | Nothing => throw (ModuleNotFound EmptyFC m.ident)
    Just file <- pure (IntMap.lookup slot.number ready.images) | Nothing => throw (ModuleNotFound EmptyFC m.ident)
    pure (slot.number, m.ident, file)
  pure (FromRoot root defs.gamma (IntMap.fromList images))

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
                Core (CheckedSnapshot (Reload primaryRoot))
checkSnapshot snap policy obs memCache primaryRoot roots = do
  mods <- walkSnapshot snap roots
  -- Header parsing may record warnings into Ctxt before per-module checking;
  -- clear so each module owns its own warning lifecycle cleanly.
  update Ctxt { warnings := [] }
  let totalMods = length mods
      rootSet = foldl (\acc, (nm, _) => SortedSet.insert nm acc) SortedSet.empty roots
  defs <- get Ctxt
  let files = defs.files
  pending <- traverse (\m => (\n => (n.number, the (Maybe Digest) Nothing)) <$> moduleNumber files m.modIdent) mods
  update Files @{files} { settled := fromList pending, found := empty, images := empty,
                         importsOf := empty, holders := empty, clashes := [] }
  (decls, ws, stats) <- stepMods rootSet 1 totalMods mods [] [] emptyCheckStats
  let deps = mapMaybe (\m => if Just m.modIdent == primaryRoot then Nothing else Just m.modFile) mods
  frozen <- get Files @{files}
  pure (MkCheckedSnapshot deps decls mods ws stats (loadRoot primaryRoot defs.options defs.gamma.idents frozen))
  where
    stepMods : SortedSet ModuleIdent ->
               Nat -> Nat -> List PlannedMod ->
               List (Name, FC) ->
               List (FC, String) ->
               CheckStats ->
               Core (List (Name, FC), List (FC, String), CheckStats)
    stepMods _ _ _ [] decls ws st = pure (decls, ws, st)
    stepMods rootSet num totalLen (m :: ms) decls ws st = do
      setCurrentElabSource m.modSource
      let isRoot = maybe (SortedSet.contains m.modIdent rootSet) (== m.modIdent) primaryRoot
      defs0 <- get Ctxt
      depEntries <- traverse resolveDep m.modImports
      let effNativeKey = snap.nativeSourceKey <+> defs0.options.session.nativeSourceKey
          litCls  = classifyLitSource m.modFile
      bkey <- coreLift (computeBuildKey ttcVersion defs0.options.session effNativeKey m.modIdent litCls m.modSource depEntries)
      ttcFile <- moduleFileName m.modIdent "ttc"
      let depDigs = map (\(imp, _, key) => (imp.path, key)) depEntries
      case !(reuse policy obs memCache isRoot m bkey depDigs ttcFile st) of
        Just next => stepMods rootSet (S num) totalLen ms decls ws next
        Nothing => do
          resetContext
          u <- newRef UST initUState
          dl <- newRef DLY (the DelayedElabs [])
          let pad = minus (length (show totalLen)) (length (show num))
              msgPrefix : Doc IdrisAnn
                = pretty0 (replicate pad ' ') <+> byShow num <+> slash <+> byShow totalLen <+> colon
              buildMsg : Doc IdrisAnn
                = pretty0 m.modIdent <++> parens (pretty0 m.modFile)
              banner : Doc IdrisAnn
                = case policy of
                    PublishDisk => msgPrefix <++> "Building" <++> buildMsg
                    PublishSessionOnly => pretty0 m.modIdent
          (errs, pdecls) <- processMod m.modFile banner m.modSource m.modIdent
          when (null errs && isRoot) $
            whenJust obs.needGoals reportGoals
          curDefs <- get Ctxt
          let modWarnings = reverse curDefs.warnings
              hadWarns = not (null modWarnings)
          told <- if not obs.needWarnings then pure [] else for modWarnings $ \w =>
            (fromMaybe EmptyFC (getErrorLoc (WarningAsError w)),) . show <$> displayWarning w
          warnErrs <- emitWarningsAndErrors errs
          let allErrs = warnErrs ++ errs
          case allErrs of
            (e :: _) => throw e
            [] => do
              syn <- get Syn
              let decls' = if isRoot then concatMap declarationNames pdecls else decls
              case policy of
                PublishDisk => do
                  makeBuildDirectory m.modIdent
                  mNum <- moduleNumber (!(get Ctxt)).files m.modIdent
                  writeToTTCWithKey syn m.modFile mNum ttcFile bkey depDigs hadWarns
                PublishSessionOnly => do
                  img <- buildSessionTTC syn bkey depDigs hadWarns
                  memCache.storeImage m.modIdent bkey (MkCachedImage m.modFile img (cast img.used))
                  installSessionTTC m.modIdent m.modFile bkey img
              stepMods rootSet (S num) totalLen ms decls' (ws ++ told) ({ modulesElaborated $= S } st)
