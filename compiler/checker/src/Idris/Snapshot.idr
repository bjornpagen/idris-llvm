-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| Source resolution, checking and the declaration world of a checked root.
module Idris.Snapshot

import Core.BuildKey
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
import Idris.REPL.Common
import Idris.REPL.Opts
import Idris.Syntax.TTC
import Idris.Pretty

import Data.Maybe
import Data.SortedMap
import Data.SortedSet
import Data.String
import Decidable.Equality
import Libraries.Data.IntMap
import Libraries.Data.NameMap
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
  needReads    : Bool

public export
noExtraObservables : ObservableNeeds
noExtraObservables = MkObservableNeeds Nothing False False False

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

||| An immutable, already-verified checked TTC image cached in memory for
||| resident reuse. Stores `CheckedTTC` directly so hits never re-hash bytes,
||| and retains `warnings` so warning-bearing modules stay reusable.
public export
record CachedImage where
  constructor MkCachedImage
  sourcePath : String
  rawBytes   : Binary
  verified   : CheckedTTC TTCHead ModuleFile
  byteSize   : Nat
  warnings   : List (FC, String)
  reads      : List QueryRead

||| Explicit lookup/insert hooks for a resident session's bounded image cache.
public export
record MemoryCacheHooks where
  constructor MkMemoryCacheHooks
  lookupImage : ModuleIdent -> BuildKey -> Core (Maybe CachedImage)
  storeImage  : ModuleIdent -> BuildKey -> CachedImage -> Core ()

public export
noMemoryCache : MemoryCacheHooks
noMemoryCache = MkMemoryCacheHooks (\_, _ => pure Nothing) (\_, _, _ => pure ())

||| How many modules a snapshot check elaborated, reused, denied reuse for,
||| and the maximum ready DAG wave width observed.
public export
record CheckStats where
  constructor MkCheckStats
  modulesElaborated : Nat
  modulesReusedMem  : Nat
  modulesReusedDisk : Nat
  deniedReuse       : List (ModuleIdent, ReuseDenial)
  maxReadyWidth     : Nat

public export
emptyCheckStats : CheckStats
emptyCheckStats = MkCheckStats 0 0 0 [] 0

||| Exact external filesystem and installed-package closure observed during
||| one snapshot check, with full transitive `Found` origins and digests.
public export
record ObservedClosure where
  constructor MkObservedClosure
  localSources : List (ModuleIdent, String, Digest)
  installed    : List (ModuleIdent, Found, Digest)

public export
emptyObservedClosure : ObservedClosure
emptyObservedClosure = MkObservedClosure [] []

||| Distinct local resolution states: tombstones never fall back to packages.
public export
data ResolvedSource
  = FromOverlay String SourceBuf
  | Tombstoned
  | FromLocalDisk String SourceBuf
  | AbsentLocally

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
-- module, local, own-function, leaf, and family+constructor lookups O(1)/O(log N).
record SlotTable (0 images : Images) where
  constructor Slots
  entries        : IntMap (SlotEntry images)
  names          : NameMap Int
  byModule       : SortedMap ModuleIdent (List Int)
  localSlots     : List Int
  ownFnsByModule : SortedMap ModuleIdent (List Int)
  byModLeaf      : SortedMap (ModuleIdent, String) (List Int)
  families       : IntMap (ModuleIdent, List Int, List Int)
  ctorOwner      : IntMap Int
  next           : Nat
  spines         : IntMap ClosedTerm

export
data CheckedWorld : Type where
  FromRoot : (worldRootMod : ModuleIdent) ->
             (0 rootKey : Digest) ->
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
sameHandle : (h1, h2 : DeclHandle w) -> Dec (h1 = h2)
sameHandle = decEq

export total
worldRoot : CheckedWorld -> ModuleIdent
worldRoot (FromRoot name _ _ _ _ _ _ _ _) = name

export total
worldProducers : CheckedWorld -> List (ModuleIdent, Digest, Found)
worldProducers (FromRoot _ _ _ closure _ _ _ _ _) = closure

export total
worldClosure : CheckedWorld -> List (ModuleIdent, Digest)
worldClosure w = map (\(m, k, _) => (m, k)) (worldProducers w)

export total
worldInputs : CheckedWorld -> List (String, Digest)
worldInputs w = map (\(m, k, _) => (show m, k)) (worldProducers w)

export total
worldLocalModules : CheckedWorld -> List ModuleIdent
worldLocalModules w =
  mapMaybe (\(m, _, f) => case f of InBuild => Just m; _ => Nothing) (worldProducers w)

export total
worldLocalSources : CheckedWorld -> List (ModuleIdent, List PragmaUse, SourceSpelling)
worldLocalSources (FromRoot _ _ _ _ _ _ locals _ _) = locals

export total
worldExternalHoles : CheckedWorld -> List (Ident, FC)
worldExternalHoles (FromRoot _ _ _ _ _ _ _ holes _) = holes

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

export
data SameSlot : Declaration w g1 -> Declaration w g2 -> Type where
  IsSameSlot : {0 g : GlobalDef} -> {0 d1, d2 : Declaration w g} ->
               (0 eq : declarationHandle d1 = declarationHandle d2) -> SameSlot d1 d2

0 sameSlotEq : {0 d1 : Declaration w g1} -> {0 d2 : Declaration w g2} ->
               SameSlot d1 d2 -> declarationHandle d1 = declarationHandle d2
sameSlotEq (IsSameSlot eq) = eq

0 sameFromEq : {0 a : Type} -> {0 x, y : Int} -> (0 _ : x = y) ->
               {0 e1, e2 : a} -> {0 sl : IntMap a} ->
               (0 _ : IntMap.lookup x sl = Prelude.Just e1) ->
               (0 _ : IntMap.lookup y sl = Prelude.Just e2) ->
               e1 = e2
sameFromEq Refl at1 at2 = justInj (trans (sym at1) at2)
  where
    0 justInj : {0 u, v : a} -> Prelude.Just u = Prelude.Just v -> u = v
    justInj Refl = Refl

export total
matchDeclaration : (d1 : Declaration w g1) -> (d2 : Declaration w g2) -> Dec (SameSlot d1 d2)
matchDeclaration (OwnedBy s1 e1 at1) (OwnedBy s2 e2 at2) =
  case decEq s1 s2 of
    No contra => No (\same => contra (cong getSlot (sameSlotEq same)))
    Yes prf => Yes (rewrite prf in rewrite sameFromEq prf at1 at2 in IsSameSlot Refl)

export total
declarationDef : {0 w : CheckedWorld} -> {0 gd : GlobalDef} -> Declaration w gd -> GlobalDef
declarationDef (OwnedBy _ e _) = snd e

export total
0 declarationDefEq : {0 w : CheckedWorld} -> {0 gd : GlobalDef} -> (d : Declaration w gd) -> declarationDef d = gd
declarationDefEq (OwnedBy _ _ _) = Refl

export total
0 sameSlotDef : {0 w : CheckedWorld} -> {0 g1, g2 : GlobalDef} ->
                {0 d1 : Declaration w g1} -> {0 d2 : Declaration w g2} ->
                SameSlot d1 d2 -> g1 = g2
sameSlotDef (IsSameSlot _) = Refl

export total
0 sameSlotHandle : {0 w : CheckedWorld} -> {0 g1, g2 : GlobalDef} ->
                   {0 d1 : Declaration w g1} -> {0 d2 : Declaration w g2} ->
                   SameSlot d1 d2 -> declarationHandle d1 = declarationHandle d2
sameSlotHandle (IsSameSlot eq) = eq

export total
0 handleDeterminesSlot : {0 w : CheckedWorld} -> {0 g1, g2 : GlobalDef} ->
                         (0 d1 : Declaration w g1) -> (0 d2 : Declaration w g2) ->
                         (0 _ : declarationHandle d1 = declarationHandle d2) -> SameSlot d1 d2
handleDeterminesSlot (OwnedBy s1 e1 at1) (OwnedBy s2 e2 at2) eq =
  let 0 sEq : (s1 = s2)
      sEq = handleInj eq
  in rewrite sEq in rewrite sameFromEq sEq at1 at2 in IsSameSlot Refl

export total
0 handleDeterminesDef : {0 w : CheckedWorld} -> {0 g1, g2 : GlobalDef} ->
                        (0 d1 : Declaration w g1) -> (0 d2 : Declaration w g2) ->
                        (0 _ : declarationHandle d1 = declarationHandle d2) -> g1 = g2
handleDeterminesDef d1 d2 eq = sameSlotDef (handleDeterminesSlot d1 d2 eq)

export total
producerModule : Declaration world def -> ModuleIdent
producerModule (OwnedBy _ (p, _) _) = p.producer

export total
producerKey : Declaration world def -> Digest
producerKey (OwnedBy _ (p, _) _) = p.digest

export total
declarationFound : Declaration world def -> Found
declarationFound (OwnedBy _ (p, _) _) = p.origin

export total
declarationName : Declaration world def -> Name
declarationName (OwnedBy _ (_, gd) _) = gd.fullname

export total
0 handleDeterminesModule : {0 w : CheckedWorld} -> {0 g1, g2 : GlobalDef} ->
                           (0 d1 : Declaration w g1) -> (0 d2 : Declaration w g2) ->
                           (0 _ : declarationHandle d1 = declarationHandle d2) ->
                           producerModule d1 = producerModule d2
handleDeterminesModule (OwnedBy _ (p, _) at1) (OwnedBy _ (q, _) at2) eq =
  cong (\e => (fst e).producer) (sameFromEq (handleInj eq) at1 at2)

export total
0 handleDeterminesKey : {0 w : CheckedWorld} -> {0 g1, g2 : GlobalDef} ->
                        (0 d1 : Declaration w g1) -> (0 d2 : Declaration w g2) ->
                        (0 _ : declarationHandle d1 = declarationHandle d2) ->
                        producerKey d1 = producerKey d2
handleDeterminesKey (OwnedBy _ (p, _) at1) (OwnedBy _ (q, _) at2) eq =
  cong (\e => (fst e).digest) (sameFromEq (handleInj eq) at1 at2)

export total
0 handleDeterminesFound : {0 w : CheckedWorld} -> {0 g1, g2 : GlobalDef} ->
                          (0 d1 : Declaration w g1) -> (0 d2 : Declaration w g2) ->
                          (0 _ : declarationHandle d1 = declarationHandle d2) ->
                          declarationFound d1 = declarationFound d2
handleDeterminesFound (OwnedBy _ (p, _) at1) (OwnedBy _ (q, _) at2) eq =
  cong (\e => (fst e).origin) (sameFromEq (handleInj eq) at1 at2)

export total
0 handleDeterminesName : {0 w : CheckedWorld} -> {0 g1, g2 : GlobalDef} ->
                         (0 d1 : Declaration w g1) -> (0 d2 : Declaration w g2) ->
                         (0 _ : declarationHandle d1 = declarationHandle d2) ->
                         declarationName d1 = declarationName d2
handleDeterminesName (OwnedBy _ (_, g) at1) (OwnedBy _ (_, h) at2) eq =
  cong (\e => (snd e).fullname) (sameFromEq (handleInj eq) at1 at2)

------------------------------------------------------------------------------
-- R3 Checked Occurrence Identities (Declaration + CaseTree path + Term path)
------------------------------------------------------------------------------

export
data OccHandle : (0 w : CheckedWorld) -> Type where
  MkOccHandle : DeclHandle w -> List Nat -> List TermStep -> OccHandle w

occTuple : OccHandle w -> (DeclHandle w, List Nat, List TermStep)
occTuple (MkOccHandle h tp sp) = (h, tp, sp)

export
Eq (OccHandle w) where
  a == b = occTuple a == occTuple b

export
Ord (OccHandle w) where
  compare a b = compare (occTuple a) (occTuple b)

export
DecEq (OccHandle w) where
  decEq (MkOccHandle h1 t1 s1) (MkOccHandle h2 t2 s2) =
    case decEq h1 h2 of
      No c => No (\case Refl => c Refl)
      Yes Refl => case decEq t1 t2 of
        No c => No (\case Refl => c Refl)
        Yes Refl => case decEq s1 s2 of
          No c => No (\case Refl => c Refl)
          Yes Refl => Yes Refl

export total
sameOccHandle : (h1, h2 : OccHandle w) -> Dec (h1 = h2)
sameOccHandle = decEq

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

export total
occDecl : DeclOccurrence w gd inner sub -> Declaration w gd
occDecl (AtDeclOcc d _ _ _ _) = d

export total
occDeclHandle : DeclOccurrence w gd inner sub -> DeclHandle w
occDeclHandle (AtDeclOcc d _ _ _ _) = declarationHandle d

export total
occHandle : DeclOccurrence w gd inner sub -> OccHandle w
occHandle (AtDeclOcc d _ _ to tmO) = MkOccHandle (declarationHandle d) (treeOccPath to) (termOccPath tmO)

public export
data SameOcc : DeclOccurrence w g1 s1 t1 -> DeclOccurrence w g2 s2 t2 -> Type where
  IsSameOcc : {0 gd : GlobalDef} -> {0 inner : Scope} -> {0 sub : Term inner} ->
              {0 o1, o2 : DeclOccurrence w gd inner sub} ->
              (0 eq : occHandle o1 = occHandle o2) -> SameOcc o1 o2

0 pmInj : {0 i1, i2 : PMDefInfo} -> {0 a1, a2 : Scope} -> {0 b1 : Body a1} -> {0 b2 : Body a2} ->
          (0 _ : PMDef i1 a1 b1 = PMDef i2 a2 b2) ->
          (a1 = a2, i1 = i2)
pmInj Refl = (Refl, Refl)

0 pmBodyInj : {0 i : PMDefInfo} -> {0 a : Scope} -> {0 b1, b2 : Body a} ->
              (0 _ : PMDef i a b1 = PMDef i a b2) -> b1 = b2
pmBodyInj Refl = Refl

export total
0 occHandleDetermines : {0 w : CheckedWorld} -> {0 g1, g2 : GlobalDef} ->
                        {0 s1, s2 : Scope} -> {0 t1 : Term s1} -> {0 t2 : Term s2} ->
                        (0 o1 : DeclOccurrence w g1 s1 t1) ->
                        (0 o2 : DeclOccurrence w g2 s2 t2) ->
                        (0 _ : occHandle o1 = occHandle o2) ->
                        SameOcc o1 o2
occHandleDetermines (AtDeclOcc d1 pm1 ok1 to1 tm1) (AtDeclOcc d2 pm2 ok2 to2 tm2) eq =
  let 0 hEq = cong fst (cong occTuple eq)
      0 tpEq = cong (fst . snd) (cong occTuple eq)
      0 spEq = cong (snd . snd) (cong occTuple eq)
  in case handleDeterminesDef d1 d2 hEq of
       Refl =>
         let 0 pmEq = trans (sym pm1) pm2
         in case pmInj pmEq of
              (Refl, Refl) =>
                case pmBodyInj pmEq of
                  Refl =>
                    case treeOfUnique ok1 ok2 of
                      Refl =>
                        case treeOccDeterminesSub to1 to2 tpEq of
                          IsSameTreeOcc =>
                            case termOccDeterminesSub tm1 tm2 spEq of
                              IsSameTermOcc => IsSameOcc eq

materializeSameOcc : (0 _ : SameOcc o1 o2) -> SameOcc o1 o2
materializeSameOcc (IsSameOcc eq) = IsSameOcc eq

export total
matchOccurrence : (o1 : DeclOccurrence w g1 s1 t1) -> (o2 : DeclOccurrence w g2 s2 t2) -> Dec (SameOcc o1 o2)
matchOccurrence o1 o2 = case sameOccHandle (occHandle o1) (occHandle o2) of
  Yes prf => Yes (materializeSameOcc (occHandleDetermines o1 o2 prf))
  No contra => No (\(IsSameOcc eq) => contra (rewrite eq in Refl))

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

||| Pre-indexed data-family membership derived once when freezing a `CheckedWorld`.
public export
record FamilyEntry (0 w : CheckedWorld) where
  constructor MkFamilyEntry
  tyConHandle : DeclHandle w
  ownerModule : ModuleIdent
  ctors       : List (DeclHandle w)
  mutwith     : List (DeclHandle w)

resolveSlots : (w : CheckedWorld) -> List Int -> List (d : GlobalDef ** Declaration w d)
resolveSlots _ [] = []
resolveSlots w (slot :: rest) =
  case lookupSlot w slot of
    Nothing => resolveSlots w rest
    Just (d ** decl ** _) => (d ** decl) :: resolveSlots w rest

export total
moduleDeclarations : (w : CheckedWorld) -> ModuleIdent -> Core (List (d : GlobalDef ** Declaration w d))
moduleDeclarations w target =
  pure (resolveSlots w (fromMaybe [] (SortedMap.lookup target (worldSlots w).byModule)))

export total
localDeclarations : (w : CheckedWorld) -> Core (List (d : GlobalDef ** Declaration w d))
localDeclarations w = pure (resolveSlots w (worldSlots w).localSlots)

||| User-written top-level `PMDef` declarations owned by `target` (indexed once at freeze).
export total
moduleOwnFunctions : (w : CheckedWorld) -> ModuleIdent -> Core (List (d : GlobalDef ** Declaration w d))
moduleOwnFunctions w target =
  pure (resolveSlots w (fromMaybe [] (SortedMap.lookup target (worldSlots w).ownFnsByModule)))

||| O(1) lookup of a unique user declaration by `(module, leaf)` spelling in `w`.
export total
worldModuleDeclaration : (w : CheckedWorld) -> ModuleIdent -> String ->
                         Core (Maybe (d : GlobalDef ** Declaration w d))
worldModuleDeclaration w target leaf =
  pure $ case fromMaybe [] (SortedMap.lookup (target, leaf) (worldSlots w).byModLeaf) of
    [slot] => map (\(d ** decl ** _) => (d ** decl)) (lookupSlot w slot)
    _ => Nothing

||| O(1) lookup of a `TCon` family's owner module, constructors, and mutual siblings.
export total
worldFamily : (w : CheckedWorld) -> DeclHandle w -> Maybe (FamilyEntry w)
worldFamily w h = do
  (owner, ctors, muts) <- IntMap.lookup (getSlot h) (worldSlots w).families
  pure (MkFamilyEntry h owner (map MkDeclHandle ctors) (map MkDeclHandle muts))

||| O(1) lookup from a `DCon` handle to its owning `TCon` family handle.
export total
worldCtorFamily : (w : CheckedWorld) -> DeclHandle w -> Maybe (DeclHandle w)
worldCtorFamily w h = MkDeclHandle <$> IntMap.lookup (getSlot h) (worldSlots w).ctorOwner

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
  observed     : ObservedClosure
  reads        : List (ModuleIdent, List QueryRead)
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
                        Core ResolvedSource
resolveSnapshotSource snap declaredPath ident =
  case SortedMap.lookup ident snap.overlays of
    Just (p, sb) => pure (FromOverlay p sb)
    Nothing =>
      if SortedSet.contains ident snap.deleted
        then pure Tombstoned
        else do
          mPath <- case declaredPath of
                     Just p  => pure (the (Maybe String) (Just p))
                     Nothing => projectSource ident
          case mPath of
            Nothing => pure AbsentLocally
            Just p => do
              Right sb <- coreLift (sourceFromFile p)
                | Left err => throw (FileErr p err)
              pure (FromLocalDisk p sb)

||| Walk the full local dependency graph starting from `roots` using one
||| snapshot resolver (overlays before disk), catching cycles and preserving
||| exact header import order (including implicit `Prelude`). A tombstoned
||| import fails explicitly and never falls back to an installed package.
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
          source <- resolveSnapshotSource snap file ident
          case source of
            FromOverlay path sb => expand (path, sb, True)
            FromLocalDisk path sb => expand (path, sb, False)
            Tombstoned => throw (ModuleNotFound loc ident)
            AbsentLocally => throw (ModuleNotFound loc ident)
        Nothing => do
          source <- resolveSnapshotSource snap Nothing ident
          case source of
            FromOverlay path sb => expand (path, sb, True)
            FromLocalDisk path sb => expand (path, sb, False)
            Tombstoned => throw (ModuleNotFound loc ident)
            AbsentLocally => go rest (SortedMap.insert ident Settled seen) done
      where
        expand : (String, SourceBuf, Bool) -> Core (List PlannedMod)
        expand (path, sb, isOv) = do
          header <- headerFrom path ident sb
          let close = Finish (MkPlannedMod path ident sb header.imports isOv)
          go (map (\i => Discover i.loc i.path) header.imports ++ close :: rest)
             (SortedMap.insert ident Visiting seen) done

-- Check whether a module referenced behind an installed package is shadowed
-- by a local overlay, tombstone, or local source file in the snapshot.
snapshotShadowCheck : {auto c : Ref Ctxt Defs} ->
                      SourceSnapshot -> ModuleIdent -> Core (Maybe String)
snapshotShadowCheck snap ident =
  case SortedMap.lookup ident snap.overlays of
    Just _ => pure (Just ("shadowed by in-memory overlay " ++ show ident))
    Nothing =>
      if SortedSet.contains ident snap.deleted
        then pure (Just ("module " ++ show ident ++ " was deleted/tombstoned"))
        else do
          Just p <- projectSource ident | Nothing => pure Nothing
          pure (Just ("shadowed by local source " ++ p))

-- The same settlement table contains finished sources and the installed
-- closure. Pending sources cannot be satisfied by an installed namesake.
resolveDep : {auto c : Ref Ctxt Defs} -> SourceSnapshot -> Import -> Core (Import, Found, Digest)
resolveDep snap imp = do
  key <- installedKey (snapshotShadowCheck snap) imp.loc imp.path
  file <- settledFile (!(get Ctxt)).files imp.loc imp.path
  pure (imp, file.foundIn, key)

resolveNativeKey : Maybe String -> Maybe String -> Core (Maybe String)
resolveNativeKey Nothing b = pure b
resolveNativeKey a Nothing = pure a
resolveNativeKey (Just a) (Just b) =
  if a == b then pure (Just a)
  else throw (InternalError ("conflicting nativeSourceKey between snapshot and session: " ++ a ++ " vs " ++ b))

computeReadyWaves : List PlannedMod -> List (List ModuleIdent)
computeReadyWaves mods =
  let localSet = SortedSet.fromList (map (.modIdent) mods)
  in peel (length mods) localSet SortedSet.empty mods []
  where
    peel : Nat -> SortedSet ModuleIdent -> SortedSet ModuleIdent ->
           List PlannedMod -> List (List ModuleIdent) -> List (List ModuleIdent)
    peel Z _ _ _ acc = reverse acc
    peel _ _ _ [] acc = reverse acc
    peel (S k) localSet done rem acc =
      let isReady = \m => all (\i => not (SortedSet.contains i.path localSet) || SortedSet.contains i.path done) m.modImports
          (ready, rest) = partition isReady rem
      in case ready of
           [] => reverse (map (.modIdent) rem :: acc)
           _ =>
             let done' = foldl (\s, m => SortedSet.insert m.modIdent s) done ready
             in peel k localSet done' rest (map (.modIdent) ready :: acc)

Hit : Type
Hit = (TTCSource, CheckedTTC TTCHead ModuleFile, List (FC, String), List QueryRead, CheckStats)

-- Strict policy separation:
-- - `PublishSessionOnly` consults only the in-memory `Verified` cache (zero
--   silent disk leakage, zero KT128 re-hashing, replays stored warnings).
-- - `PublishDisk` consults only the disk TTC artifact.
reuse : {auto c : Ref Ctxt Defs} -> PublishPolicy -> ObservableNeeds -> MemoryCacheHooks -> Bool ->
        PlannedMod -> BuildKey -> List (ModuleIdent, Digest) -> String -> CheckStats -> Core (ReuseOutcome Hit)
reuse policy obs cache root m key deps path st = do
  False <- pure (root && isJust obs.needGoals) | True => pure (MustElaborate DeniedRootGoals)
  False <- pure (root && obs.needDecls) | True => pure (MustElaborate DeniedRootDecls)
  case policy of
    PublishSessionOnly =>
      case !(cache.lookupImage m.modIdent key) of
        Nothing => pure (MustElaborate DeniedNoArtifact)
        Just img => do
          let file = img.verified
              hd = ttcHead file
              src = InSession img.sourcePath ({ loc := 0 } img.rawBytes)
          if hd.headKey /= buildKeyDigest key
            then pure (MustElaborate (DeniedKeyMismatch HitMemory))
            else do
              when (hd.headDepDigests /= deps) $
                throw (GenericMsg EmptyFC ("contradictory interface " ++ show m.modIdent ++
                                           ": matching build key with mismatched dependency digests"))
              let ws = if obs.needWarnings then img.warnings else []
                  rs = if obs.needReads then img.reads else []
              pure (Reused HitMemory (src, file, ws, rs, { modulesReusedMem $= S } st))
    PublishDisk => do
      Just file <- verifyTTCSource (!(get Ctxt)).gamma.idents (OnDisk path)
        | Nothing => pure (MustElaborate DeniedNoArtifact)
      let hd = ttcHead file
      if obs.needWarnings && hd.headHadWarnings
        then pure (MustElaborate (DeniedWarningsNeeded HitDisk))
        else if hd.headKey /= buildKeyDigest key
          then pure (MustElaborate (DeniedKeyMismatch HitDisk))
          else do
            when (hd.headDepDigests /= deps) $
              throw (GenericMsg EmptyFC ("contradictory interface " ++ show m.modIdent ++
                                         ": matching build key with mismatched dependency digests"))
            pure (Reused HitDisk (OnDisk path, file, [], [], { modulesReusedDisk $= S } st))

-- Collect the complete transitive producer closure from `ready`, checking
-- every `headDepDigests` edge against `settled` and `images`.
collectClosure : Ref Files ModuleFiles -> Ref Interned Idents ->
                 ModuleIdent -> Digest ->
                 Core (List (ModuleIdent, Digest, CheckedFile, CheckedTTC TTCHead ModuleFile))
collectClosure files idents root rootKey = do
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
          Just actualKey <- pure (settledKey ready m)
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
  InBuild <- pure main.foundIn | _ => throw (ModuleNotFound EmptyFC root)
  (_, prims) <- traceCore "checker.read_main" "checker" [] (readAsMain root main.file)
  defs <- get Ctxt
  ready <- get Files @{files}
  Just rootKey <- pure (settledKey ready root) | Nothing => throw (ModuleNotFound EmptyFC root)
  rawClosure <- traceCore "checker.collect_closure" "checker" [] (collectClosure files ids root rootKey)
  let images = SortedMap.fromList (map (\(m, k, cf, img) => ((m, k), (cf.foundIn, img))) rawClosure)
      closure = map (\(m, k, cf, _) => (m, k, cf.foundIn)) rawClosure
  -- Collect immutable slots and local sources (InBuild only) in one pass per producer.
  let label : ModuleIdent -> List (String, String)
      label = case defs.gamma.sessionTrace of
        TracerOff => const []
        _ => \m => [("module", show m)]
  let emptySlots : SlotTable images
      emptySlots = Slots IntMap.empty NameMap.empty SortedMap.empty [] SortedMap.empty SortedMap.empty IntMap.empty IntMap.empty 0 IntMap.empty
  (rawSlots, localSourcesRev) <- traceCore "checker.load_producers" "checker" [] $
    foldC (loadProducer label files ids defs.gamma images) (emptySlots, []) rawClosure
  settledSlots <- settleSlotTotality rawSlots
  let slots = finalizeSlotIndices settledSlots
      localSources = reverse localSourcesRev
  issue rootKey images closure slots prims localSources defs.externalHoleSites
  where
    foldC : (a -> b -> Core a) -> a -> List b -> Core a
    foldC _ acc [] = pure acc
    foldC f acc (x :: xs) = do acc' <- f acc x; foldC f acc' xs

    hasBodyOrHole : Def -> Bool
    hasBodyOrHole None = False
    hasBodyOrHole (TCon _ _ _ _ _ Nothing _) = False
    hasBodyOrHole _ = True

    pushListMap : Ord k => k -> v -> SortedMap k (List v) -> SortedMap k (List v)
    pushListMap k v m = SortedMap.insert k (v :: fromMaybe [] (SortedMap.lookup k m)) m

    leafOf : Name -> Maybe String
    leafOf (NS _ (UN (Basic ident))) = Just ident.text
    leafOf _ = Nothing

    -- Build `families` and `ctorOwner` indices ONCE at freeze time from `TCon` slots.
    finalizeSlotIndices : {0 imgs : Images} -> SlotTable imgs -> SlotTable imgs
    finalizeSlotIndices table =
      let (fams, cOwn) = foldl addFam (IntMap.empty, IntMap.empty) (IntMap.toList table.entries)
      in { byModule $= map reverse
         , localSlots $= reverse
         , ownFnsByModule $= map reverse
         , byModLeaf $= map reverse
         , families := fams
         , ctorOwner := cOwn } table
      where
        addFam : (IntMap (ModuleIdent, List Int, List Int), IntMap Int) ->
                 (Int, SlotEntry imgs) ->
                 (IntMap (ModuleIdent, List Int, List Int), IntMap Int)
        addFam acc@(fams, cOwn) (slot, (p, gd)) = case gd.definition of
          TCon _ _ _ _ ms (Just cs) _ =>
            let ctorSlots = mapMaybe (\cn => NameMap.lookup cn table.names) cs
                mutSlots = mapMaybe (\mn => NameMap.lookup mn table.names) ms
                fams' = IntMap.insert slot (p.producer, ctorSlots, mutSlots) fams
                cOwn' = foldl (\m, csSlot => IntMap.insert csSlot slot m) cOwn ctorSlots
            in (fams', cOwn')
          _ => acc

    indexSlotMeta : {0 imgs : Images} -> Producer imgs -> Int -> GlobalDef -> Bool -> SlotTable imgs -> SlotTable imgs
    indexSlotMeta owner i gd isNew table =
      let byMod' = if isNew then pushListMap owner.producer i table.byModule else table.byModule
          locals' = if not isNew then table.localSlots
                    else case owner.origin of
                           InBuild => i :: table.localSlots
                           _ => table.localSlots
          ownFns' = case (gd.definition, gd.belongsTo, gd.fullname) of
                      (PMDef {}, OwnDefinition, NS _ (UN (Basic _))) =>
                        if isNew || not (elem i (fromMaybe [] (SortedMap.lookup owner.producer table.ownFnsByModule)))
                          then pushListMap owner.producer i table.ownFnsByModule
                          else table.ownFnsByModule
                      _ => table.ownFnsByModule
          byLeaf' = if not isNew then table.byModLeaf
                    else case leafOf gd.fullname of
                           Just leaf => pushListMap (owner.producer, leaf) i table.byModLeaf
                           Nothing => table.byModLeaf
      in { byModule := byMod', localSlots := locals', ownFnsByModule := ownFns', byModLeaf := byLeaf' } table

    -- Constructor layouts and external ABIs must see the arrows behind
    -- aliases. Only open a hidden head, keeping the original declaration.
    saveSpine : {0 imgs : Images} -> Int -> GlobalDef -> SlotTable imgs -> Core (SlotTable imgs)
    saveSpine slot gd table = case gd.definition of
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
    insertDef gam owner table@(Slots slots byName byMod locals ownFns byLeaf fams cOwn nextSlot spines) (nm, entry) = do
      -- Pure, context-free decode: full names only (zero `Resolved i`), `FrozenBody` (zero `IORef`s).
      gd <- Core.TTC.decodeFrozenEntry gam.sessionTrace entry
      case NameMap.lookup nm byName of
        Just existingSlot =>
          case IntMap.lookup existingSlot slots of
            Just (prev, existingGd) =>
              if not (hasBodyOrHole existingGd.definition) && hasBodyOrHole gd.definition
                then do
                  let updated = indexSlotMeta owner existingSlot gd False ({ entries := IntMap.insert existingSlot (owner, gd) slots } table)
                  saveSpine existingSlot gd updated
                else if hasBodyOrHole existingGd.definition && hasBodyOrHole gd.definition &&
                        (prev.producer /= owner.producer || prev.digest /= owner.digest)
                  then throw (GenericMsg EmptyFC ("duplicate definition " ++ show nm ++ " across " ++ show prev.producer ++ " and " ++ show owner.producer))
                  else pure table
            Nothing => pure table
        Nothing =>
          let i : Int = cast nextSlot
              inserted = indexSlotMeta owner i gd True
                           (Slots (IntMap.insert i (owner, gd) slots) (NameMap.insert nm i byName)
                                  byMod locals ownFns byLeaf fams cOwn (S nextSlot) spines)
          in saveSpine i gd inserted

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
          foldC (insertDef gam (InClosure m k f file checked)) table (producerOrder mf.definitions)
        pure (nextTable, locals')

    fullTerminating : Terminating -> Core Terminating
    fullTerminating Unchecked = pure Unchecked
    fullTerminating IsTerminating = pure IsTerminating
    fullTerminating (NotTerminating NotStrictlyPositive) = pure (NotTerminating NotStrictlyPositive)
    fullTerminating (NotTerminating (BadCall ns)) =
      NotTerminating . BadCall <$> traverse toFullNames ns
    fullTerminating (NotTerminating (BadPath ps n)) =
      NotTerminating <$> (BadPath <$> traverse (\(fc, x) => (fc,) <$> toFullNames x) ps <*> toFullNames n)
    fullTerminating (NotTerminating (RecPath ps)) =
      NotTerminating . RecPath <$> traverse (\(fc, x) => (fc,) <$> toFullNames x) ps

    setSlotTerm : {0 imgs : Images} -> Int -> Terminating -> SlotTable imgs -> SlotTable imgs
    setSlotTerm slot tot table = case IntMap.lookup slot table.entries of
      Nothing => table
      Just (owner, gd) =>
        { entries $= IntMap.insert slot (owner, { totality->isTerminating := tot } gd) } table

    propagateCtors : {0 imgs : Images} -> Terminating -> List Name -> SlotTable imgs -> SlotTable imgs
    propagateCtors Unchecked _ table = table
    propagateCtors tot cs table = foldl step table cs
      where
        step : SlotTable imgs -> Name -> SlotTable imgs
        step acc cn = case NameMap.lookup cn acc.names of
          Nothing => acc
          Just cSlot => case IntMap.lookup cSlot acc.entries of
            Just (_, cGd) => case cGd.totality.isTerminating of
              Unchecked => setSlotTerm cSlot tot acc
              _         => acc
            Nothing => acc

    settleSlotTotality : {0 imgs : Images} -> SlotTable imgs -> Core (SlotTable imgs)
    settleSlotTotality table = do
      afterTypes <- foldC settleType table (IntMap.toList table.entries)
      foldC settleFn afterTypes (IntMap.toList afterTypes.entries)
      where
        settleType : SlotTable imgs -> (Int, SlotEntry imgs) -> Core (SlotTable imgs)
        settleType acc (slot, (_, gd)) = case gd.definition of
          TCon _ _ _ _ _ mCons _ => do
            tot <- case gd.totality.isTerminating of
              Unchecked => do
                Just def <- lookupCtxtExact gd.fullname (!(get Ctxt)).gamma | Nothing => pure Unchecked
                case def.definition of
                  TCon {} => checkPositive gd.location gd.fullname >>= fullTerminating
                  _       => pure Unchecked
              settled => pure settled
            let acc1 = case tot of
                  Unchecked => acc
                  _         => setSlotTerm slot tot acc
            pure (propagateCtors tot (fromMaybe [] mCons) acc1)
          _ => pure acc

        settleFn : SlotTable imgs -> (Int, SlotEntry imgs) -> Core (SlotTable imgs)
        settleFn acc (slot, (_, gd)) = case (gd.definition, gd.totality.isTerminating) of
          (PMDef {}, Unchecked) => do
            Just def <- lookupCtxtExact gd.fullname (!(get Ctxt)).gamma | Nothing => pure acc
            case def.definition of
              PMDef {} => do
                tot <- checkTerminating gd.location gd.fullname >>= fullTerminating
                pure (case tot of
                  Unchecked => acc
                  _         => setSlotTerm slot tot acc)
              _ => pure acc
          _ => pure acc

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
                {auto o : Ref ROpts REPLOpts} ->
                SourceSnapshot ->
                PublishPolicy ->
                ObservableNeeds ->
                MemoryCacheHooks ->
                (primaryRoot : Maybe ModuleIdent) ->
                List (ModuleIdent, Maybe FileName) ->
                Core (CheckedSnapshot (Reload primaryRoot))
checkSnapshot snap policy obs memCache primaryRoot roots = traceCore "checker.snapshot" "checker" [] $ do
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
                         importsOf := empty, holders := empty, clashes := [] }
  let waves = computeReadyWaves mods
      maxW = foldl (\acc, w => max acc (length w)) 0 waves
      outerLog = defs.gamma.readLog
  chargeWork defs.gamma.sessionTrace { maxReadyWidth $= max maxW }
  (decls, ws, stats, modReads) <- stepMods outerLog rootSet 1 totalMods mods [] [] ({ maxReadyWidth := maxW } emptyCheckStats) []
  update Ctxt { gamma->readLog := outerLog }
  let deps = mapMaybe (\m => if Just m.modIdent == primaryRoot then Nothing else Just m.modFile) mods
  frozen <- get Files @{files}
  localObs <- for (filter (not . fromOverlay) mods) $ \m => do
    dig <- hashSourceBuf m.modFile m.modSource
    pure (m.modIdent, m.modFile, dig)
  let installedObs = mapMaybe (\(num, cf) => case cf.foundIn of
                                InBuild => Nothing
                                f => (\d => (cf.numbered.moduleName, f, d)) <$> join (IntMap.lookup num frozen.settled))
                              (IntMap.toList frozen.found)
      observed = MkObservedClosure localObs installedObs
  pure (MkCheckedSnapshot deps decls mods ws stats observed (reverse modReads) (loadRoot primaryRoot defs.options defs.gamma.idents frozen))
  where
    stepMods : Maybe (IORef ReadLedger) ->
               SortedSet ModuleIdent ->
               Nat -> Nat -> List PlannedMod ->
               List (Name, FC) ->
               List (FC, String) ->
               CheckStats ->
               List (ModuleIdent, List QueryRead) ->
               Core (List (Name, FC), List (FC, String), CheckStats, List (ModuleIdent, List QueryRead))
    stepMods _ _ _ _ [] decls ws st accReads = pure (decls, ws, st, accReads)
    stepMods outerLog rootSet num totalLen (m :: ms) decls ws st accReads = do
      setCurrentElabSource m.modSource
      let isRoot = maybe (SortedSet.contains m.modIdent rootSet) (== m.modIdent) primaryRoot
      defs0 <- get Ctxt
      let details = case defs0.gamma.sessionTrace of
                      TracerOff => []
                      _ => [("file", m.modFile)]
      depEntries <- traceCore "checker.dependencies" "checker" details (traverse (resolveDep snap) m.modImports)
      effNativeKey <- resolveNativeKey snap.nativeSourceKey defs0.options.session.nativeSourceKey
      let litCls = classifyLitSource m.modFile
      bkey <- traceCore "checker.build_key" "checker" details $
                computeBuildKey ttcVersion defs0.options.session effNativeKey m.modIdent litCls m.modSource depEntries
      ttcFile <- moduleFileName m.modIdent "ttc"
      slot <- moduleNumber defs0.files m.modIdent
      -- Settle the source's own inputs, never a key supplied by its cache.
      -- Keep exactly the verified image checked in this snapshot.
      let depDigs = map (\(imp, _, key) => (imp.path, key)) depEntries
          settle : TTCSource -> CheckedTTC TTCHead ModuleFile -> Core ()
          settle src image = update Files @{defs0.files}
            { found $= IntMap.insert slot.number (MkCheckedFile src InBuild slot)
            , images $= IntMap.insert slot.number image
            , settled $= IntMap.insert slot.number (Just (buildKeyDigest bkey)) }
      outcome <- traceCore "checker.reuse" "checker" details $
                   reuse policy obs memCache isRoot m bkey depDigs ttcFile st
      case outcome of
        Reused hitSrc (src, file, replayedWs, replayedReads, next) => do
          case hitSrc of
            HitMemory => chargeWork defs0.gamma.sessionTrace { modulesReusedMem $= S }
            HitDisk   => chargeWork defs0.gamma.sessionTrace { modulesReusedDisk $= S }
          replayReadsTo outerLog replayedReads
          settle src file
          let accReads' = if obs.needReads then (m.modIdent, replayedReads) :: accReads else accReads
          stepMods outerLog rootSet (S num) totalLen ms decls (ws ++ replayedWs) next accReads'
        MustElaborate why => do
          chargeWork defs0.gamma.sessionTrace { deniedReuse $= S }
          let stDenied = { deniedReuse $= ((m.modIdent, why) ::) } st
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
          ((errs, pdecls), modReads) <-
            if obs.needReads || isJust outerLog
              then traceModule details (withReadLog (processMod m.modFile banner m.modSource m.modIdent))
              else (, []) <$> traceModule details (processMod m.modFile banner m.modSource m.modIdent)
          replayReadsTo outerLog modReads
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
              let decls' = if isRoot then concatMap declarationNames pdecls else decls
              traceCore "checker.publish" "checker" details $ case policy of
                PublishDisk => do
                  makeBuildDirectory m.modIdent
                  src <- writeToTTCWithKey syn ttcFile bkey depDigs hadWarns
                  verified <- traceCore "checker.ttc.verify" "checker" [] (openTTC defs0.gamma.idents src)
                  settle src verified
                PublishSessionOnly => do
                  img <- buildSessionTTC syn bkey depDigs hadWarns
                  let src = InSession m.modFile img
                  verified <- traceCore "checker.ttc.verify" "checker" [] (openTTC defs0.gamma.idents src)
                  memCache.storeImage m.modIdent bkey (MkCachedImage m.modFile img verified (cast img.used) told modReads)
                  settle src verified
              chargeWork defs0.gamma.sessionTrace { modulesElaborated $= S }
              let accReads' = if obs.needReads then (m.modIdent, modReads) :: accReads else accReads
              stepMods outerLog rootSet (S num) totalLen ms decls' (ws ++ told) ({ modulesElaborated $= S } stDenied) accReads'

------------------------------------------------------------------------------
-- Entry points (absorbed from deleted Idris.ModTree forwarding facade)
------------------------------------------------------------------------------

||| Check an editor buffer without publishing a TTC to disk or reloading the root.
export
checkSource : {auto c : Ref Ctxt Defs} ->
              {auto s : Ref Syn SyntaxInfo} ->
              {auto o : Ref ROpts REPLOpts} ->
              Maybe GoalReporter -> ModuleIdent -> String -> SourceBuf -> Core (CheckedSnapshot CheckedWorld)
checkSource reporter name file bytes = do
  let snap = singleOverlaySnapshot name file bytes Nothing
      obs  = MkObservableNeeds reporter True True True
  checkSnapshot snap PublishSessionOnly obs noMemoryCache (Just name) [(name, Just file)]

||| Check every declared root in one snapshot walk, publishing verified TTCs
||| atomically to disk under KT128 content build keys.
export
buildAll : {auto c : Ref Ctxt Defs} ->
           {auto s : Ref Syn SyntaxInfo} ->
           {auto o : Ref ROpts REPLOpts} ->
           List (ModuleIdent, String) -> Core ()
buildAll roots = do
  let snap = emptySnapshot Nothing
      obs  = MkObservableNeeds Nothing False True False
  ignore (checkSnapshot snap PublishDisk obs noMemoryCache Nothing (map (\(m, f) => (m, Just f)) roots))

||| Check every declared module and reload only the entry point for lowering,
||| even when the last module checked was unrelated to the program.
export
buildMain : {auto c : Ref Ctxt Defs} ->
            {auto s : Ref Syn SyntaxInfo} ->
            {auto o : Ref ROpts REPLOpts} ->
            ModuleIdent -> String -> List (ModuleIdent, String) -> Core CheckedWorld
buildMain entry file others = do
  let snap = emptySnapshot Nothing
      obs  = MkObservableNeeds Nothing False True False
      allRoots = map (\(m, f) => (m, Just f)) ((entry, file) :: others)
  res <- checkSnapshot snap PublishDisk obs noMemoryCache (Just entry) allRoots
  res.reload

------------------------------------------------------------------------------
-- Group Publication Gate (Reads + Solutions against one base epoch)
------------------------------------------------------------------------------

||| Candidate declaration-group publication proposal pairing its exact positive
||| and negative `QueryRead` ledger with an optional `Core.Unify.GroupDelta`.
public export
record DeclGroupProposal where
  constructor MkDeclGroupProposal
  baseEpoch : Int
  reads     : List QueryRead
  solutions : Maybe GroupDelta

||| Validate a candidate declaration group against the current context and
||| solver epoch without mutating either store or any active read log.
export
validateDeclGroup : {auto c : Ref Ctxt Defs} ->
                    {auto u : Ref UST UState} ->
                    DeclGroupProposal -> Core (Either String ())
validateDeclGroup prop = do
  ep <- currentEpoch
  if prop.baseEpoch /= ep
    then pure (Left "Stale declaration group base epoch")
    else do
      defs <- get Ctxt
      Right () <- validateGroupReads defs prop.reads
        | Left err => pure (Left err)
      case prop.solutions of
        Nothing => pure (Right ())
        Just gd =>
          if gd.baseEpoch /= prop.baseEpoch
            then pure (Left "Group delta base epoch differs from proposal base epoch")
            else if hasDup IntMap.empty (map targetId gd.deltas)
              then pure (Left "Duplicate targetId in group delta")
              else validateGroupDelta gd
  where
    hasDup : IntMap () -> List Int -> Bool
    hasDup _ [] = False
    hasDup seen (i :: is) =
      isJust (IntMap.lookup i seen) || hasDup (IntMap.insert i () seen) is
