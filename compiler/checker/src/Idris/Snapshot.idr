-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| Source resolution, checking and the declaration world of a checked root.
module Idris.Snapshot

import Core.Options
import Idris.Syntax
import public Core.BuildKey
import Core.Case.CaseTree
import Core.Context.Log
import Core.Directory
import Core.Env
import Core.Normalise
import Core.Normalise.Run
import Core.Termination
import Core.Trace
import Core.TTC
import Core.TT.Binder
import Core.TT.Term
import Core.Unify
import Core.Value
import Core.UnifyState

import Idris.Error
import Idris.ProcessIdr
import Idris.Syntax.TTC
import Idris.Pretty

import Data.Maybe
import Data.SortedMap
import Data.SortedSet
import Data.String
import Decidable.Equality
import Libraries.Data.IntMap
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import System.File.Error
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

||| Planned module in topological dependency order, holding the exact bytes
||| that were parsed for its header so elaboration never re-opens disk.
public export
record PlannedMod where
  constructor MkPlannedMod
  modFile     : String
  modIdent    : ModuleIdent
  modSource   : SourceBuf
  modImports  : List Import

-- Session positions cannot identify a file across reloads.
Images : Type
Images = SortedMap (ModuleIdent, Digest) (Found, CheckedTTC TTCHead ModuleFile)

-- One owner per image. A declaration keeps its producer, while only its
-- erased evidence needs the complete set of checked TTCs.
record Producer (0 images : Images) where
  constructor InClosure
  producer : ModuleIdent
  digest : Digest
  origin : Found
  0 checkedFile : CheckedTTC TTCHead ModuleFile
  0 member : SortedMap.lookup (producer, digest) images = Just (origin, checkedFile)

SlotEntry : (0 images : Images) -> Type
SlotEntry images = (Producer images, GlobalDef)

-- Slots are dense and indexed once at freeze time. Replacing an incomplete
-- declaration reuses its slot, so `next` is the exact size of the frozen world.
-- Keeps `DeclHandle` monomorphic (`Int`) for two-host compilation while making
-- module, local, and leaf lookups O(1)/O(log N).
record SlotTable (0 images : Images) where
  constructor Slots
  entries    : IntMap (SlotEntry images)
  names      : NameMap Int
  byModule   : SortedMap ModuleIdent (List Int)
  localSlots : List Int
  byModLeaf  : SortedMap (ModuleIdent, String) (List Int)
  next       : Nat
  spines     : IntMap ClosedTerm

export
data CheckedWorld : Type where
  FromRoot : (worldRootMod : ModuleIdent) ->
             (rootKey : Digest) ->
             (0 images : Images) ->
             (closure : List (ModuleIdent, Digest, Found)) ->
             (slots : SlotTable images) ->
             (prims : NameMap (arity : Nat ** PrimFn arity)) ->
             (localSources : List (ModuleIdent, List PragmaUse, SourceSpelling)) ->
             (externalHoles : List (Ident, FC)) ->
             (0 included : (rootFound : Found ** file : CheckedTTC TTCHead ModuleFile **
                            SortedMap.lookup (worldRootMod, rootKey) images = Just (rootFound, file))) ->
             CheckedWorld

export
data DeclHandle : (0 w : CheckedWorld) -> Type where
  MkDeclHandle : (slot : Int) -> DeclHandle w

getSlot : DeclHandle w -> Int
getSlot (MkDeclHandle s) = s

handleInj : {0 x, y : Int} -> (0 _ : MkDeclHandle {w} x = MkDeclHandle {w} y) -> x = y
handleInj = cong getSlot

export
Eq (DeclHandle w) where
  MkDeclHandle a == MkDeclHandle b = a == b

export
Ord (DeclHandle w) where
  compare (MkDeclHandle a) (MkDeclHandle b) = compare a b

export
DecEq (DeclHandle w) where
  decEq (MkDeclHandle a) (MkDeclHandle b) = case decEq a b of
    Yes prf => Yes (cong MkDeclHandle prf)
    No contra => No (\eq => contra (handleInj eq))

export total
worldRoot : CheckedWorld -> ModuleIdent
worldRoot (FromRoot name _ _ _ _ _ _ _ _) = name

export total
worldProducers : CheckedWorld -> List (ModuleIdent, Digest, Found)
worldProducers (FromRoot _ _ _ closure _ _ _ _ _) = closure

export total
worldLocalSources : CheckedWorld -> List (ModuleIdent, List PragmaUse, SourceSpelling)
worldLocalSources (FromRoot _ _ _ _ _ _ locals _ _) = locals

export total
worldExternalHoles : CheckedWorld -> List (Ident, FC)
worldExternalHoles (FromRoot _ _ _ _ _ _ _ holes _) = holes

export total
worldInputs : CheckedWorld -> List (String, Digest)
worldInputs w = map (\(m, k, _) => (show m, k)) (worldProducers w)

export
data Declaration : (0 world : CheckedWorld) -> (0 def : GlobalDef) -> Type where
  OwnedBy : {0 wRoot : ModuleIdent} -> {0 wKey : Digest} -> {0 wImages : Images} ->
            {0 wClosure : List (ModuleIdent, Digest, Found)} -> {0 wSlots : SlotTable wImages} ->
            {0 wPrims : NameMap (arity : Nat ** PrimFn arity)} ->
            {0 wLocals : List (ModuleIdent, List PragmaUse, SourceSpelling)} ->
            {0 wHoles : List (Ident, FC)} ->
            {0 wIncl : (rootFound : Found ** file : CheckedTTC TTCHead ModuleFile **
                        SortedMap.lookup (wRoot, wKey) wImages = Just (rootFound, file))} ->
            (slot : Int) ->
            (entry : SlotEntry wImages) ->
            (0 atSlot : IntMap.lookup slot wSlots.entries = Just entry) ->
            Declaration (FromRoot wRoot wKey wImages wClosure wSlots wPrims wLocals wHoles wIncl)
                        (snd entry)

export total
declarationHandle : Declaration w def -> DeclHandle w
declarationHandle (OwnedBy slot _ _) = MkDeclHandle slot

export total
declarationDef : {0 w : CheckedWorld} -> {0 gd : GlobalDef} -> Declaration w gd -> GlobalDef
declarationDef (OwnedBy _ e _) = snd e

export total
0 declarationDefEq : {0 w : CheckedWorld} -> {0 gd : GlobalDef} -> (d : Declaration w gd) -> declarationDef d = gd
declarationDefEq (OwnedBy _ _ _) = Refl

export total
producerModule : Declaration w def -> ModuleIdent
producerModule (OwnedBy _ (p, _) _) = p.producer

export total
producerKey : Declaration w def -> Digest
producerKey (OwnedBy _ (p, _) _) = p.digest

export total
declarationName : Declaration w def -> Name
declarationName (OwnedBy _ (_, gd) _) = gd.fullname

------------------------------------------------------------------------------
-- R3 Checked Occurrence Identities (Declaration + CaseTree path + Term path)
------------------------------------------------------------------------------

export
data DeclOccurrence : (0 w : CheckedWorld) -> (0 gd : GlobalDef) ->
                      (0 inner : Scope) -> (0 sub : Term inner) -> Type where
  AtDeclOcc : {0 args, leaf : Scope} -> {0 info : PMDefInfo} ->
              {0 body : Body args} -> {0 rootTree : CaseTree args} ->
              {0 clIdx : Int} -> {0 rhs : Term leaf} ->
              (decl : Declaration w gd) ->
              (0 pm : gd.definition = PMDef info args body) ->
              (0 treeOk : TreeOf body rootTree) ->
              (treeOcc : TreeOccurrence args leaf rootTree (STerm clIdx rhs)) ->
              (termOcc : TermOccurrence leaf inner rhs sub) ->
              DeclOccurrence w gd inner sub

export total
declOccurrence : {0 w : CheckedWorld} -> {0 gd : GlobalDef} ->
                 {0 args, leaf, inner : Scope} -> {0 info : PMDefInfo} ->
                 {0 body : Body args} -> {0 rootTree : CaseTree args} ->
                 {0 clIdx : Int} -> {0 rhs : Term leaf} -> {0 sub : Term inner} ->
                 (decl : Declaration w gd) ->
                 (0 pm : gd.definition = PMDef info args body) ->
                 (0 treeOk : TreeOf body rootTree) ->
                 (treeOcc : TreeOccurrence args leaf rootTree (STerm clIdx rhs)) ->
                 (termOcc : TermOccurrence leaf inner rhs sub) ->
                 DeclOccurrence w gd inner sub
declOccurrence = AtDeclOcc

0 worldImages : CheckedWorld -> Images
worldImages (FromRoot _ _ images _ _ _ _ _ _) = images

worldSlots : (w : CheckedWorld) -> SlotTable (worldImages w)
worldSlots (FromRoot _ _ _ _ slots _ _ _ _) = slots

export total
worldSlotCount : CheckedWorld -> Nat
worldSlotCount w = (worldSlots w).next

||| Layout and its certificate see the same binder spine. Audits still
||| see the written signature, including references to arrow aliases.
export total
declarationSpine : (w : CheckedWorld) -> Declaration w gd -> ClosedTerm
declarationSpine w d = fromMaybe (declarationDef d).type
  (IntMap.lookup (getSlot (declarationHandle d)) (worldSlots w).spines)

worldPrims : CheckedWorld -> NameMap (arity : Nat ** PrimFn arity)
worldPrims (FromRoot _ _ _ _ _ prims _ _ _) = prims

lookupSlot : (w : CheckedWorld) -> (slot : Int) ->
             Maybe (d : GlobalDef ** decl : Declaration w d ** declarationHandle decl = MkDeclHandle slot)
lookupSlot (FromRoot wRoot wKey wImages wClosure wSlots wPrims wLocals wHoles wIncl) slot
    with (IntMap.lookup slot wSlots.entries) proof atSlot
  _ | Nothing = Nothing
  _ | Just entry = Just (snd entry ** OwnedBy slot entry atSlot ** Refl)

export total
resolveHandle : (w : CheckedWorld) -> (h : DeclHandle w) ->
                Core (d : GlobalDef ** decl : Declaration w d ** declarationHandle decl = h)
resolveHandle w (MkDeclHandle slot) = case lookupSlot w slot of
  Nothing => throw (InternalError ("invalid or missing producer for declaration handle slot " ++ show slot))
  Just res => pure res

-- Only the checker installs primitives without a file. A decoded import
-- keeps the module of its coded slot, including private and erased imports.
-- Bare session-local `Resolved i` handles are refused because they alias across reloads.
export total
resolveBinding : (w : CheckedWorld) -> Name ->
                 Core (Maybe (Either (arity : Nat ** PrimFn arity) (d : GlobalDef ** Declaration w d)))
resolveBinding _ (Resolved _) = pure Nothing
resolveBinding w name =
  case NameMap.lookup name (worldPrims w) of
    Just p => pure (Just (Left p))
    Nothing => case NameMap.lookup name (worldSlots w).names of
      Nothing => pure Nothing
      Just slot => pure (map (\(d ** decl ** _) => Right (d ** decl)) (lookupSlot w slot))

export total
resolveDeclaration : (w : CheckedWorld) -> Name -> Core (Maybe (d : GlobalDef ** Declaration w d))
resolveDeclaration w name = do
  Just (Right decl) <- resolveBinding w name | _ => pure Nothing
  pure (Just decl)

resolveSlots : (w : CheckedWorld) -> List Int -> List (d : GlobalDef ** Declaration w d)
resolveSlots w = mapMaybe (\s => map (\(d ** decl ** _) => (d ** decl)) (lookupSlot w s))

export total
moduleDeclarations : (w : CheckedWorld) -> ModuleIdent -> Core (List (d : GlobalDef ** Declaration w d))
moduleDeclarations w target =
  pure (resolveSlots w (fromMaybe [] (SortedMap.lookup target (worldSlots w).byModule)))

export total
localDeclarations : (w : CheckedWorld) -> Core (List (d : GlobalDef ** Declaration w d))
localDeclarations w = pure (resolveSlots w (worldSlots w).localSlots)

||| O(1) lookup of a unique user declaration by `(module, leaf)` spelling in `w`.
export total
worldModuleDeclaration : (w : CheckedWorld) -> ModuleIdent -> String ->
                         Core (Maybe (d : GlobalDef ** Declaration w d))
worldModuleDeclaration w target leaf =
  pure $ case fromMaybe [] (SortedMap.lookup (target, leaf) (worldSlots w).byModLeaf) of
    [slot] => map (\(d ** decl ** _) => (d ** decl)) (lookupSlot w slot)
    _ => Nothing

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
  reload       : Core result

declarationNames : PDecl -> List (Name, FC)
declarationNames (MkFCVal _ (PClaim claim)) =
  map (\(_, MkFCVal fc name) => (name, fc)) (forget claim.type.val.names)
declarationNames (MkFCVal _ (PMutual ds)) = concatMap declarationNames ds
declarationNames _ = []

reportGoals : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
              GoalReporter -> Core ()
reportGoals report =
  for_ (IntMap.toList !getHoles) $ \(i, (fc, name)) =>
    do Just e <- lookupMeta i | Nothing => pure ()
       when (isOpenWrittenGoal e) $
         report fc name e.ambient e.type

data Discovery = Declared (Maybe FileName) | Visiting | Settled
data Work = Discover FC ModuleIdent | Finish PlannedMod

resolveSnapshotSource : {auto c : Ref Ctxt Defs} ->
                        SourceSnapshot ->
                        FC ->
                        Maybe FileName ->
                        ModuleIdent ->
                        Core (Maybe (String, SourceBuf, Bool))
resolveSnapshotSource snap loc declaredPath ident =
  case SortedMap.lookup ident snap.overlays of
    Just (p, sb) => pure (Just (p, sb, True))
    Nothing =>
      if SortedSet.contains ident snap.deleted
        then throw (ModuleNotFound loc ident)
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
||| exact header import order (including implicit `Prelude`). A tombstoned
||| import fails explicitly and never falls back to an installed package.
walkSnapshot : {auto c : Ref Ctxt Defs} ->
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
          in throw (ModuleCycle loc ident (reverse chain))
        entry => do
          let (isDecl, file) = case entry of
                Just (Declared f) => (True, f)
                _                 => (False, Nothing)
          source <- resolveSnapshotSource snap loc file ident
          case source of
            Just (path, sb, _) => do
              header <- headerFrom path ident sb
              let close = Finish (MkPlannedMod path ident sb header.imports)
              go (map (\i => Discover i.loc i.path) header.imports ++ close :: rest)
                 (SortedMap.insert ident Visiting seen) done
            Nothing =>
              if isDecl
                then throw (ModuleNotFound loc ident)
                else go rest (SortedMap.insert ident Settled seen) done

||| Single shadow-reason authority for `Idris.Snapshot`.
||| Checks overlay membership, tombstone membership, and local disk sources in
||| that exact order.
shadowReason : {auto c : Ref Ctxt Defs} ->
               (isOverlay, isDeleted : Bool) ->
               ModuleIdent -> Core (Maybe String)
shadowReason True _ ident =
  pure (Just ("shadowed by in-memory overlay " ++ show ident))
shadowReason False True ident =
  pure (Just ("module " ++ show ident ++ " was deleted/tombstoned"))
shadowReason False False ident = do
  Just p <- projectSource ident | Nothing => pure Nothing
  pure (Just ("shadowed by local source " ++ p))

-- The same settlement table contains finished sources and the installed
-- closure. Pending sources cannot be satisfied by an installed namesake.
resolveDep : {auto c : Ref Ctxt Defs} -> SourceSnapshot -> Import -> Core (Import, Found, Digest)
resolveDep snap imp = do
  let files = (!(get Ctxt)).files
  key <- case settledKey !(get Files @{files}) imp.path of
           Just ready => pure ready
           Nothing => installedKey (\ident => shadowReason (isJust (SortedMap.lookup ident snap.overlays))
                                                           (SortedSet.contains ident snap.deleted)
                                                           ident) imp.loc imp.path
  file <- settledFile files imp.loc imp.path
  pure (imp, checkedOrigin file, key)

resolveNativeKey : Maybe String -> Maybe String -> Core (Maybe String)
resolveNativeKey Nothing b = pure b
resolveNativeKey a Nothing = pure a
resolveNativeKey (Just a) (Just b) =
  if a == b then pure (Just a)
  else throw (InternalError ("conflicting nativeSourceKey between snapshot and session: " ++ a ++ " vs " ++ b))

maxReadyWidth : List PlannedMod -> Nat
maxReadyWidth mods =
  let (_, widths) = foldl step (SortedMap.empty, SortedMap.empty) mods
  in foldl max 0 (SortedMap.values widths)
  where
    step : (SortedMap ModuleIdent Nat, SortedMap Nat Nat) -> PlannedMod ->
           (SortedMap ModuleIdent Nat, SortedMap Nat Nat)
    step (depths, widths) m =
      let d = foldl (\acc, i =>
                if i.path == m.modIdent then acc
                else maybe acc (\dp => max acc (S dp)) (SortedMap.lookup i.path depths))
              0 m.modImports
      in (SortedMap.insert m.modIdent d depths, SortedMap.insert d (S (fromMaybe 0 (SortedMap.lookup d widths))) widths)

Hit : Type
Hit = (TTCSource, CheckedTTC TTCHead ModuleFile)

-- Strict policy separation:
-- - `PublishSessionOnly` elaborates fresh with zero disk leakage.
-- - `PublishDisk` consults only the disk TTC artifact.
reuse : {auto c : Ref Ctxt Defs} -> PublishPolicy -> ObservableNeeds -> Bool ->
        PlannedMod -> BuildKey -> List (ModuleIdent, Digest) -> String -> Core (Maybe Hit)
reuse PublishSessionOnly _ _ _ _ _ _ = pure Nothing
reuse PublishDisk obs root m key deps path = do
  False <- pure (root && isJust obs.needGoals) | True => pure Nothing
  False <- pure (root && obs.needDecls) | True => pure Nothing
  Right file <- breakpoint (openTTC (!(get Ctxt)).gamma.idents (OnDisk path))
    | Left _ => pure Nothing
  let hd = ttcHead file
  if hd.headKey /= buildKeyDigest key
    then pure Nothing
    else do
      when (hd.headDepDigests /= deps) $
        throw (GenericMsg EmptyFC ("contradictory interface " ++ show m.modIdent ++
                                   ": matching build key with mismatched dependency digests"))
      pure $ if obs.needWarnings && hd.headHadWarnings
        then Nothing
        else Just (OnDisk path, file)

-- Collect the complete transitive producer closure from `ready`, checking
-- every `headDepDigests` edge against `settled` and `images`.
collectClosure : Ref Files ModuleFiles ->
                 ModuleIdent -> Digest ->
                 Core (List (ModuleIdent, Digest, CheckedFile, CheckedTTC TTCHead ModuleFile))
collectClosure files root rootKey = do
  ready <- get Files @{files}
  go ready [(root, rootKey)] SortedMap.empty []
  where
    go : ModuleFiles ->
         List (ModuleIdent, Digest) ->
         SortedMap ModuleIdent Digest ->
         List (ModuleIdent, Digest, CheckedFile, CheckedTTC TTCHead ModuleFile) ->
         Core (List (ModuleIdent, Digest, CheckedFile, CheckedTTC TTCHead ModuleFile))
    go _ [] _ acc = pure (sortBy (\a, b => contentOrder (miAsNamespace (fst a)) (miAsNamespace (fst b))) acc)
    go ready ((m, expectedKey) :: rest) seen acc =
      case SortedMap.lookup m seen of
        Just prevKey =>
          if prevKey == expectedKey then go ready rest seen acc
          else throw (GenericMsg EmptyFC ("contradictory producer key for " ++ show m))
        Nothing => do
          Just slot <- pure (SortedMap.lookup m ready.numbers)
            | Nothing => throw (ModuleNotFound EmptyFC m)
          Just actualKey <- pure (join (IntMap.lookup slot.number ready.settled))
            | Nothing => throw (ModuleNotFound EmptyFC m)
          unless (actualKey == expectedKey) $
            throw (GenericMsg EmptyFC ("stale interface " ++ show m ++ ": producer digest mismatch"))
          Just found <- pure (IntMap.lookup slot.number ready.found)
            | Nothing => throw (ModuleNotFound EmptyFC m)
          Just file <- pure (IntMap.lookup slot.number ready.images)
            | Nothing => throw (ModuleNotFound EmptyFC m)
          let hd = ttcHead file
          unless (hd.headKey == expectedKey) $
            throw (GenericMsg EmptyFC ("stale interface " ++ show m ++ ": header key mismatch"))
          go ready (hd.headDepDigests ++ rest) (SortedMap.insert m expectedKey seen)
             ((m, expectedKey, found, file) :: acc)

-- The writer prepends declarations in content order. Reverse that run as
-- we check it. Ties must keep their original order, as in any other image.
total
producerOrder : List (Name, ContextEntry) -> List (Name, ContextEntry)
producerOrder rows = collect rows []
  where
    before : (Name, ContextEntry) -> (Name, ContextEntry) -> Ordering
    before x y = contentOrder (fst x) (fst y)

    collect : List (Name, ContextEntry) -> List (Name, ContextEntry) -> List (Name, ContextEntry)
    collect [] acc = acc
    collect (x :: xs) [] = collect xs [x]
    collect (x :: xs) acc@(y :: _) = case before x y of
      LT => collect xs (x :: acc)
      _ => sortBy before rows

-- A later snapshot may already have replaced the session table. Reload
-- into the caller's context (expected by `Front.Main`) from this check's
-- settlement, then freeze a completely immutable `CheckedWorld` over the
-- verified transitive producer closure (including private and unimported
-- producers), with zero `Context` or `IORef` retained inside `CheckedWorld`.
loadRoot : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
           (root : Maybe ModuleIdent) -> Options -> Ref Interned Idents -> ModuleFiles -> Core (Reload root)
loadRoot Nothing _ _ _ = pure ()
loadRoot (Just root) opts ids settled = traceCore "checker.freeze" "checker" [] $ do
  files <- newRef Files settled
  update Ctxt { files := files, options := opts, gamma->idents := ids }
  u <- newRef UST initUState
  main <- settledFile files EmptyFC root
  InBuild <- pure (checkedOrigin main) | _ => throw (ModuleNotFound EmptyFC root)
  prims <- traceCore "checker.read_main" "checker" [] (readAsMain main)
  defs <- get Ctxt
  ready <- get Files @{files}
  Just rootKey <- pure (settledKey ready root) | Nothing => throw (ModuleNotFound EmptyFC root)
  rawClosure <- traceCore "checker.collect_closure" "checker" [] (collectClosure files root rootKey)
  let images = SortedMap.fromList (map (\(m, k, cf, img) => ((m, k), (checkedOrigin cf, img))) rawClosure)
      closure = map (\(m, k, cf, _) => (m, k, checkedOrigin cf)) rawClosure
  -- Collect immutable slots and local sources (InBuild only) in one pass per producer.
  let label : ModuleIdent -> List (String, String)
      label = case defs.gamma.sessionTrace of
        TracerOff => const []
        _ => \m => [("module", show m)]
  let emptySlots : SlotTable images
      emptySlots = Slots IntMap.empty NameMap.empty SortedMap.empty [] SortedMap.empty 0 IntMap.empty
  (rawSlots, localSourcesRev) <- traceCore "checker.load_producers" "checker" [] $
    foldlC (loadProducer label files ids defs.gamma images) (emptySlots, []) rawClosure
  settledSlots <- settleSlotTotality rawSlots
  openWritten settledSlots
  slots <- foldlC saveSpine settledSlots (IntMap.toList settledSlots.entries)
  issue rootKey images closure (finalizeSlotIndices slots) prims (reverse localSourcesRev) defs.externalHoleSites
  where
    pushListMap : Ord k => k -> v -> SortedMap k (List v) -> SortedMap k (List v)
    pushListMap k v m = SortedMap.insert k (v :: fromMaybe [] (SortedMap.lookup k m)) m

    leafOf : Name -> Maybe String
    leafOf (NS _ (UN (Basic ident))) = Just ident.text
    leafOf _ = Nothing

    -- Build secondary module/local/leaf indices once from the final settled
    -- `entries` map so forward-declaration replacements always point to their
    -- final owning producer.
    finalizeSlotIndices : {0 imgs : Images} -> SlotTable imgs -> SlotTable imgs
    finalizeSlotIndices table =
      let rebuilt = foldl addSlot ({ byModule := SortedMap.empty, localSlots := [], byModLeaf := SortedMap.empty } table)
                          (IntMap.toList table.entries)
      in { byModule $= map reverse, localSlots $= reverse, byModLeaf $= map reverse } rebuilt
      where
        addSlot : SlotTable imgs -> (Int, SlotEntry imgs) -> SlotTable imgs
        addSlot acc (i, (owner, gd)) =
          let locals = case owner.origin of
                         InBuild => i :: acc.localSlots
                         _ => acc.localSlots
              byLeaf = case leafOf gd.fullname of
                         Just leaf => pushListMap (owner.producer, leaf) i acc.byModLeaf
                         Nothing => acc.byModLeaf
          in { byModule $= pushListMap owner.producer i, localSlots := locals, byModLeaf := byLeaf } acc

    -- Constructor layouts and external ABIs must see the arrows behind
    -- aliases. Only open a hidden head, keeping the original declaration.
    saveSpine : {0 imgs : Images} -> SlotTable imgs -> (Int, SlotEntry imgs) -> Core (SlotTable imgs)
    saveSpine table (slot, (_, gd)) = case gd.definition of
      DCon _ ar _ => if exposed ar gd.type then pure table else store ar
      ForeignDef ar cs => if any (Data.String.isPrefixOf "idris-llvm:") cs then store ar else pure table
      ExternDef ar => store ar
      _ => pure table
      where
        exposed : Nat -> Term vs -> Bool
        exposed Z _ = True
        exposed (S k) (Bind _ _ (Pi {}) sc) = exposed k sc
        exposed _ _ = False

        openSpine : {Γ : Scope} -> Nat -> Env Term Γ -> Term Γ -> Core (Term Γ)
        openSpine Z _ t = pure t
        openSpine (S k) envΓ t = do
          head <- case t of
            Bind _ _ (Pi {}) _ => pure t
            _ => do defs <- get Ctxt
                    nfOpts (MkEvaluation TotalDefinitions RunsAllPrimitives RemovesAs) defs envΓ t >>= quoteCleared defs envΓ
          let Bind fc x b@(Pi {}) sc = head | _ => pure head
          Bind fc x b <$> openSpine k (b :: envΓ) sc

        store : Nat -> Core (SlotTable imgs)
        store ar = do
          ty <- openSpine ar Env.empty gd.type >>= toFullNames
          pure ({ spines $= IntMap.insert slot ty } table)

    insertDef : {0 imgs : Images} -> Context -> Producer imgs -> SlotTable imgs -> (Name, ContextEntry) -> Core (SlotTable imgs)
    insertDef gam owner table (nm, entry) = do
      -- Pure, context-free decode: full names only (zero `Resolved i`), `FrozenBody` (zero `IORef`s).
      gd <- Core.TTC.decodeFrozenEntry gam.sessionTrace entry
      case NameMap.lookup nm table.names of
        Just existingSlot =>
          case IntMap.lookup existingSlot table.entries of
            Just (prev, existingGd) =>
              if not (isDefined existingGd.definition) && isDefined gd.definition
                then pure ({ entries $= IntMap.insert existingSlot (owner, gd) } table)
                else if isDefined existingGd.definition && isDefined gd.definition &&
                        (prev.producer /= owner.producer || prev.digest /= owner.digest)
                  then throw (GenericMsg EmptyFC ("duplicate definition " ++ show nm ++ " across " ++ show prev.producer ++ " and " ++ show owner.producer))
                  else pure table
            Nothing => pure table
        Nothing =>
          let i : Int = cast table.next
          in pure ({ entries $= IntMap.insert i (owner, gd), names $= NameMap.insert nm i, next $= S } table)

    loadProducer : (ModuleIdent -> List (String, String)) ->
                   Ref Files ModuleFiles -> Ref Interned Idents -> Context -> (images : Images) ->
                   (SlotTable images, List (ModuleIdent, List PragmaUse, SourceSpelling)) ->
                   (ModuleIdent, Digest, CheckedFile, CheckedTTC TTCHead ModuleFile) ->
                   Core (SlotTable images, List (ModuleIdent, List PragmaUse, SourceSpelling))
    loadProducer label files ids gam images (table, locals) (m, k, found, _)
        with (SortedMap.lookup (m, k) images) proof checked
      _ | Nothing = throw (ModuleNotFound EmptyFC m)
      _ | Just (f, file) = do
        let owner = label m
        mf <- traceCore "checker.open_producer" "checker" owner (moduleFile files ids found)
        let locals' = case f of
                        InBuild => (m, mf.uses, mf.spelling) :: locals
                        _ => locals
        nextTable <- traceCore "checker.index_declarations" "checker" owner $
          foldlC (insertDef gam (InClosure m k f file checked)) table (producerOrder mf.definitions)
        pure (nextTable, locals')

    markSlot : {0 imgs : Images} -> Int -> Terminating -> SlotTable imgs -> SlotTable imgs
    markSlot _ Unchecked table = table
    markSlot slot tot table = case IntMap.lookup slot table.entries of
      Nothing => table
      Just (owner, gd) => { entries $= IntMap.insert slot (owner, { totality->isTerminating := tot } gd) } table

    propagateCtors : {0 imgs : Images} -> Terminating -> List Name -> SlotTable imgs -> SlotTable imgs
    propagateCtors Unchecked _ table = table
    propagateCtors tot cs table = foldl step table cs
      where
        step : SlotTable imgs -> Name -> SlotTable imgs
        step acc cn = case NameMap.lookup cn acc.names >>= (\s => map (s,) (IntMap.lookup s acc.entries)) of
          Just (cSlot, (_, cGd)) => case cGd.totality.isTerminating of
            Unchecked => markSlot cSlot tot acc
            _ => acc
          Nothing => acc

    settleSlotTotality : {0 imgs : Images} -> SlotTable imgs -> Core (SlotTable imgs)
    settleSlotTotality table =
      foldlC settleType table (IntMap.toList table.entries) >>= \afterTypes =>
        foldlC settleFn afterTypes (IntMap.toList afterTypes.entries)
      where
        settleType : SlotTable imgs -> (Int, SlotEntry imgs) -> Core (SlotTable imgs)
        settleType acc (slot, (_, gd)) = case gd.definition of
          TCon _ _ _ _ _ mCons _ => do
            tot <- case gd.totality.isTerminating of
              Unchecked => do
                Just def <- lookupCtxtExact gd.fullname (!(get Ctxt)).gamma | Nothing => pure Unchecked
                case def.definition of
                  TCon {} => checkPositive gd.location gd.fullname >>= toFullNames
                  _       => pure Unchecked
              settled => pure settled
            pure (propagateCtors tot (fromMaybe [] mCons) (markSlot slot tot acc))
          _ => pure acc

        settleFn : SlotTable imgs -> (Int, SlotEntry imgs) -> Core (SlotTable imgs)
        settleFn acc (slot, (_, gd)) = case (gd.definition, gd.totality.isTerminating) of
          (PMDef {}, Unchecked) => do
            Just def <- lookupCtxtExact gd.fullname (!(get Ctxt)).gamma | Nothing => pure acc
            case def.definition of
              PMDef {} => do
                tot <- checkTerminating gd.location gd.fullname >>= toFullNames
                pure (markSlot slot tot acc)
              _ => pure acc
          _ => pure acc

    -- A type function whose body is a type written out, over types and
    -- functions known to end, ends itself, whatever its verdict says of the
    -- values of the types it names. Every reader of a type may open it.
    openWritten : {0 imgs : Images} -> SlotTable imgs -> Core ()
    openWritten table = ignore $ foldlC (\met, slot => fst <$> opens met slot) IntMap.empty (keys table.entries)
      where
        givesType : Term vs -> Bool
        givesType (Bind _ _ (Pi {}) sc) = givesType sc
        givesType tm = case tm of TType {} => True; _ => False

        -- A function met again while its own body is read calls itself.
        opens : IntMap Bool -> Int -> Core (IntMap Bool, Bool)
        opens met slot = case (IntMap.lookup slot met, IntMap.lookup slot table.entries) of
          (Nothing, Just (_, gd)) => case gd.definition of
            TCon {} => pure (met, not gd.isEscapeHatch)
            PMDef _ _ body => do
              let False = isTrustedTotal gd | True => pure (met, True)
                  True = givesType gd.type && not gd.isEscapeHatch && not (any (usesAssertion . snd) (refersTo gd))
                    | False => pure (met, False)
              written <- walkTree body (\_, tree => pure (case tree of STerm {} => True; _ => False))
              (met', True) <- foldlC (\(seen, ok), (n, _) => case (ok, NameMap.lookup n table.names) of
                  (True, Just s) => opens seen s
                  _ => pure (seen, False)) (IntMap.insert slot False met, written) (refersTo gd)
                | refused => pure refused
              Just _ <- lookupCtxtExact gd.fullname (!(get Ctxt)).gamma | Nothing => pure (met', False)
              changeDef gd.location gd.fullname { definition $= \case
                PMDef info ps body => PMDef ({ isSolution := True } info) ps body
                def => def }
              pure (IntMap.insert slot True met', True)
            _ => pure (met, isTrustedTotal gd)
          (answer, _) => pure (met, answer == Just True)

    issue : Digest -> (images : Images) -> List (ModuleIdent, Digest, Found) ->
            SlotTable images -> NameMap (arity : Nat ** PrimFn arity) ->
            List (ModuleIdent, List PragmaUse, SourceSpelling) -> List (Ident, FC) ->
            Core CheckedWorld
    issue key images closure slots prims locals holes with (SortedMap.lookup (root, key) images) proof included
      _ | Nothing = throw (ModuleNotFound EmptyFC root)
      _ | Just (rootFound, file) =
            pure (FromRoot root key images closure slots prims locals holes (rootFound ** file ** included))

export
checkSnapshot : {auto c : Ref Ctxt Defs} ->
                {auto s : Ref Syn SyntaxInfo} ->
                SourceSnapshot ->
                PublishPolicy ->
                ObservableNeeds ->
                (primaryRoot : Maybe ModuleIdent) ->
                List (ModuleIdent, Maybe FileName) ->
                Core (CheckedSnapshot (Reload primaryRoot))
checkSnapshot snap policy obs primaryRoot roots = traceCore "checker.snapshot" "checker" [] $ do
  mods <- traceCore "checker.plan" "checker" [] (walkSnapshot snap roots)
  -- Header parsing may record warnings into Ctxt before per-module checking;
  -- clear so each module owns its own warning lifecycle cleanly.
  update Ctxt { warnings := [] }
  let totalMods = length mods
      rootSet = foldl (\acc, (nm, _) => SortedSet.insert nm acc) SortedSet.empty roots
  defs <- get Ctxt
  let files = defs.files
  pending <- traverse (\m => (\n => (n.number, the (Maybe Digest) Nothing)) <$> moduleNumber files m.modIdent) mods
  update Files @{files} { settled := fromList pending, found := empty, images := empty,
                         reachable := empty, leaving := empty, holders := empty, clashes := [] }
  let maxW = maxReadyWidth mods
  chargeWork defs.gamma.sessionTrace { maxReadyWidth $= max maxW }
  (decls, ws) <- stepMods rootSet 1 totalMods mods [] [<]
  let deps = mapMaybe (\m => if Just m.modIdent == primaryRoot then Nothing else Just m.modFile) mods
  frozen <- get Files @{files}
  pure (MkCheckedSnapshot deps decls mods ws (loadRoot primaryRoot defs.options defs.gamma.idents frozen))
  where
    stepMods : SortedSet ModuleIdent ->
               Nat -> Nat -> List PlannedMod ->
               List (Name, FC) ->
               SnocList (FC, String) ->
               Core (List (Name, FC), List (FC, String))
    stepMods _ _ _ [] decls ws = pure (decls, ws <>> [])
    stepMods rootSet num totalLen (m :: ms) decls ws = do
      setCurrentElabSource m.modSource
      let isRoot = maybe (SortedSet.contains m.modIdent rootSet) (== m.modIdent) primaryRoot
      defs0 <- get Ctxt
      let details = case defs0.gamma.sessionTrace of
                      TracerOff => []
                      _ => [("file", m.modFile)]
      depEntries <- traceCore "checker.dependencies" "checker" details (traverse (resolveDep snap) m.modImports)
      effNativeKey <- resolveNativeKey snap.nativeSourceKey defs0.options.session.nativeSourceKey
      bkey <- traceCore "checker.build_key" "checker" details $
                computeBuildKey ttcVersion defs0.options.session effNativeKey m.modIdent m.modSource depEntries
      ttcFile <- moduleFileName m.modIdent "ttc"
      slot <- moduleNumber defs0.files m.modIdent
      -- Settle the source's own inputs, never a key supplied by its cache.
      -- Keep exactly the verified image checked in this snapshot.
      let depDigs = map (\(imp, _, key) => (imp.path, key)) depEntries
          settle : TTCSource -> CheckedTTC TTCHead ModuleFile -> Core ()
          settle src image = do
            ignore (recordCheckedFile defs0.files slot src InBuild image)
            update Files @{defs0.files} { settled $= IntMap.insert slot.number (Just (buildKeyDigest bkey)) }
      hit <- traceCore "checker.reuse" "checker" details $
               reuse policy obs isRoot m bkey depDigs ttcFile
      case hit of
        Just (src, file) => do
          chargeWork defs0.gamma.sessionTrace { modulesReusedDisk $= S }
          settle src file
          stepMods rootSet (S num) totalLen ms decls ws
        Nothing => do
          chargeWork defs0.gamma.sessionTrace { deniedReuse $= S }
          resetContext (\_, _, _, _ => ()) ()
          u <- newRef UST initUState
          dl <- newRef DLY (the DelayedElabs [])
          let pad = minus (length (show totalLen)) (length (show num))
              msgPrefix : Doc
                = pretty (replicate pad ' ') <+> byShow num <+> slash <+> byShow totalLen <+> colon
              buildMsg : Doc
                = pretty m.modIdent <++> parens (pretty m.modFile)
              banner : Doc
                = case policy of
                    PublishDisk => msgPrefix <++> "Building" <++> buildMsg
                    PublishSessionOnly => pretty m.modIdent
          (errs, pdecls) <- traceModule details (processMod m.modFile banner m.modSource m.modIdent)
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
            [e] => throw e
            (e :: es) => throw (AllFailed (map (Nothing,) (e :: es)))
            [] => do
              syn <- get Syn
              let decls' = if isRoot then concatMap declarationNames pdecls ++ decls else decls
              traceCore "checker.publish" "checker" details $ case policy of
                PublishDisk => do
                  makeBuildDirectory m.modIdent
                  src <- writeToTTCWithKey syn ttcFile bkey depDigs hadWarns
                  verified <- traceCore "checker.ttc.verify" "checker" [] (openTTC defs0.gamma.idents src)
                  settle src verified
                PublishSessionOnly => do
                  img <- buildSessionTTC syn bkey depDigs hadWarns
                  let src = InSession m.modFile img
                  sealed <- traceCore "checker.ttc.verify" "checker" [] (checkTTC ttcVersion m.modFile img)
                  verified <- decodeImage defs0.gamma.idents sealed
                  settle src verified
              chargeWork defs0.gamma.sessionTrace { modulesElaborated $= S }
              stepMods rootSet (S num) totalLen ms decls' (ws <>< told)

export
checkSource : {auto c : Ref Ctxt Defs} ->
              {auto s : Ref Syn SyntaxInfo} ->
              Maybe GoalReporter -> ModuleIdent -> String -> SourceBuf -> Core (CheckedSnapshot CheckedWorld)
checkSource reporter name file bytes =
  checkSnapshot (MkSourceSnapshot (SortedMap.singleton name (file, bytes)) SortedSet.empty Nothing)
                PublishSessionOnly (MkObservableNeeds reporter True True) (Just name) [(name, Just file)]

export
buildAll : {auto c : Ref Ctxt Defs} ->
           {auto s : Ref Syn SyntaxInfo} ->
           List (ModuleIdent, String) -> Core ()
buildAll roots =
  ignore (checkSnapshot (emptySnapshot Nothing) PublishDisk (MkObservableNeeds Nothing False True)
                        Nothing (map (\(m, f) => (m, Just f)) roots))

export
buildMain : {auto c : Ref Ctxt Defs} ->
            {auto s : Ref Syn SyntaxInfo} ->
            ModuleIdent -> String -> List (ModuleIdent, String) -> Core CheckedWorld
buildMain entry file others = do
  res <- checkSnapshot (emptySnapshot Nothing) PublishDisk (MkObservableNeeds Nothing False True)
                       (Just entry) (map (\(m, f) => (m, Just f)) ((entry, file) :: others))
  res.reload
