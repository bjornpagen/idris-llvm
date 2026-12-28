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
import Core.Trace
import Core.TT.Binder
import Core.TT.Term
import Core.Value
import Core.UnifyState

import Idris.Error
import Idris.Parser
import Idris.ProcessIdr
import Idris.REPL.Common
import Idris.Syntax.TTC
import Idris.Pretty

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

-- Slots are dense. Replacing a declaration reuses its slot, so the next
-- fresh ordinal is also the exact size of the frozen declaration world.
record SlotTable (0 images : Images) where
  constructor Slots
  entries : IntMap (SlotEntry images)
  names : NameMap Int
  next : Nat
  spines : IntMap ClosedTerm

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

collectMatching : (w : CheckedWorld) ->
                  (ModuleIdent -> Found -> Bool) ->
                  List (d : GlobalDef ** Declaration w d)
collectMatching w keep = go (IntMap.toList (worldSlots w).entries) []
  where
    go : List (Int, SlotEntry (worldImages w)) ->
         List (d : GlobalDef ** Declaration w d) ->
         List (d : GlobalDef ** Declaration w d)
    go [] acc = reverse acc
    go ((slot, (p, _)) :: rest) acc =
      if not (keep p.producer p.origin) then go rest acc
      else case lookupSlot w slot of
        Nothing => go rest acc
        Just (d ** decl ** _) => go rest ((d ** decl) :: acc)

export total
moduleDeclarations : (w : CheckedWorld) -> ModuleIdent -> Core (List (d : GlobalDef ** Declaration w d))
moduleDeclarations w target = pure (collectMatching w (\m, _ => m == target))

export total
localDeclarations : (w : CheckedWorld) -> Core (List (d : GlobalDef ** Declaration w d))
localDeclarations w = pure (collectMatching w (\_, f => case f of InBuild => True; _ => False))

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

combineNativeKeys : Maybe String -> Maybe String -> Maybe String
combineNativeKeys Nothing b = b
combineNativeKeys a Nothing = a
combineNativeKeys (Just a) (Just b) =
  Just (show (stringByteLength a) ++ ":" ++ a ++ "\0" ++ show (stringByteLength b) ++ ":" ++ b)

Hit : Type
Hit = (TTCSource, CheckedTTC TTCHead ModuleFile, CheckStats)

reuse : {auto c : Ref Ctxt Defs} -> SourceSnapshot -> PublishPolicy -> ObservableNeeds -> MemoryCacheHooks -> Bool ->
        PlannedMod -> BuildKey -> List (ModuleIdent, Digest) -> String -> CheckStats -> Core (Maybe Hit)
reuse snap policy obs cache root m key deps path st = do
  False <- pure (root && (isJust obs.needGoals || obs.needDecls)) | True => pure Nothing
  let hasOverlays = not (null (SortedMap.toList snap.overlays)) || not (null (Prelude.toList snap.deleted))
  case !(cache.lookupImage m.modIdent key) of
    Just img => do
      let src = InSession img.sourcePath ({ loc := 0 } img.image)
      -- Memory cache is strictly disposable: corrupt/stale bytes re-elaborate.
      Just file <- verifyTTCSource (!(get Ctxt)).gamma.idents src | Nothing => pure Nothing
      let hd = ttcHead file
      if obs.needWarnings && hd.headHadWarnings then pure Nothing
        else if hd.headKey /= buildKeyDigest key then pure Nothing
        else accept src file ({ modulesReusedMem $= S } st)
    Nothing => disk hasOverlays
  where
    accept : TTCSource -> CheckedTTC TTCHead ModuleFile -> CheckStats -> Core (Maybe Hit)
    accept src file next = do
      let hd = ttcHead file
      when (hd.headKey == buildKeyDigest key && hd.headDepDigests /= deps) $
        throw (GenericMsg EmptyFC ("contradictory interface " ++ show m.modIdent ++
                                   ": matching build key with mismatched dependency digests"))
      if hd.headKey /= buildKeyDigest key then pure Nothing
        else pure (Just (src, file, next))

    disk : Bool -> Core (Maybe Hit)
    disk hasOverlays = do
      let skipDisk = case policy of
                       PublishDisk => False
                       PublishSessionOnly => hasOverlays
      False <- pure skipDisk | True => pure Nothing
      Just file <- verifyTTCSource (!(get Ctxt)).gamma.idents (OnDisk path) | Nothing => pure Nothing
      let hd = ttcHead file
      if obs.needWarnings && hd.headHadWarnings then pure Nothing
        else accept (OnDisk path) file st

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
  ignore $ traceCore "checker.read_main" "checker" [] (readAsMain root main.file)
  defs <- get Ctxt
  ready <- get Files @{files}
  Just rootKey <- pure (settledKey ready root) | Nothing => throw (ModuleNotFound EmptyFC root)
  rawClosure <- traceCore "checker.collect_closure" "checker" [] (collectClosure files ids root rootKey)
  let images = SortedMap.fromList (map (\(m, k, cf, img) => ((m, k), (cf.foundIn, img))) rawClosure)
      closure = map (\(m, k, cf, _) => (m, k, cf.foundIn)) rawClosure
  -- Collect immutable slots and local sources (InBuild only) in one pass per producer.
  (slots, localSourcesRev) <- traceCore "checker.load_producers" "checker" [] $
    foldC (loadProducer files ids defs.gamma images) (Slots IntMap.empty NameMap.empty 0 IntMap.empty, []) rawClosure
  let localSources = reverse localSourcesRev
  -- Collect primitives separately (never inside slots/Declaration).
  prims <- traceCore "checker.primitives" "checker" [] (collectPrims defs.gamma)
  issue rootKey images closure slots prims localSources defs.externalHoleSites
  where
    foldC : (a -> b -> Core a) -> a -> List b -> Core a
    foldC _ acc [] = pure acc
    foldC f acc (x :: xs) = do acc' <- f acc x; foldC f acc' xs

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

        openSpine : {vs : Scope} -> Nat -> Env Term vs -> Term vs -> Core (Term vs)
        openSpine Z _ t = pure t
        openSpine (S k) env t = do
          head <- case t of
            Bind _ _ (Pi {}) _ => pure t
            _ => do defs <- get Ctxt
                    nfOpts (MkEvaluation TotalDefinitions RunsAllPrimitives RemovesAs) defs env t >>= quoteCleared defs env
          let Bind fc x b@(Pi {}) sc = head | _ => pure head
          Bind fc x b <$> openSpine k (b :: env) sc

        store : Nat -> Core (SlotTable imgs)
        store ar = do
          ty <- openSpine ar Env.empty gd.type >>= toFullNames
          pure ({ spines $= IntMap.insert slot ty } table)

    insertDef : {0 imgs : Images} -> Context -> Producer imgs -> SlotTable imgs -> (Name, ContextEntry) -> Core (SlotTable imgs)
    insertDef gam owner table@(Slots slots byName nextSlot spines) (nm, entry) = do
      raw <- Core.Context.decode gam KeepsCoded entry
      -- A layout is certified against this very constructor telescope after
      -- the context is gone. Its references must name declarations, not slots.
      gd0 <- case raw.definition of
        DCon {} => do ty <- full gam raw.type
                      pure ({ type := ty } raw)
        _ => pure raw
      let gd = maybe gd0 (\tot => { totality->isTerminating := tot } gd0) (NameMap.lookup nm gam.reachedVerdicts)
      case NameMap.lookup nm byName of
        Just existingSlot =>
          case IntMap.lookup existingSlot slots of
            Just (prev, existingGd) =>
              if not (isDefined existingGd.definition) && isDefined gd.definition
                then saveSpine existingSlot gd ({ entries := IntMap.insert existingSlot (owner, gd) slots } table)
                else if isDefined existingGd.definition && isDefined gd.definition &&
                        (prev.producer /= owner.producer || prev.digest /= owner.digest)
                  then throw (GenericMsg EmptyFC ("duplicate definition " ++ show nm ++ " across " ++ show prev.producer ++ " and " ++ show owner.producer))
                  else pure table
            Nothing => pure table
        Nothing => let i : Int = cast nextSlot in
          saveSpine i gd (Slots (IntMap.insert i (owner, gd) slots) (NameMap.insert nm i byName) (S nextSlot) spines)

    loadProducer : Ref Files ModuleFiles -> Ref Interned Idents -> Context -> (images : Images) ->
                   (SlotTable images, List (ModuleIdent, List PragmaUse, SourceSpelling)) ->
                   (ModuleIdent, Digest, CheckedFile, CheckedTTC TTCHead ModuleFile) ->
                   Core (SlotTable images, List (ModuleIdent, List PragmaUse, SourceSpelling))
    loadProducer files ids gam images (table, locals) (m, k, found, _)
        with (SortedMap.lookup (m, k) images) proof checked
      _ | Nothing = throw (ModuleNotFound EmptyFC m)
      _ | Just (f, file) = do
        mf <- moduleFile files ids found
        let locals' = case f of
                        InBuild => (m, mf.uses, mf.spelling) :: locals
                        _ => locals
        nextTable <- foldC (insertDef gam (InClosure m k f file checked)) table (producerOrder mf.definitions)
        pure (nextTable, locals')

    collectPrims : Context -> Core (NameMap (arity : Nat ** PrimFn arity))
    collectPrims gam = foldC go NameMap.empty (NameMap.toList gam.resolvedAs)
      where
        go : NameMap (arity : Nat ** PrimFn arity) -> (Name, Int) -> Core (NameMap (arity : Nat ** PrimFn arity))
        go acc (nm, idx) = do
          Just (Decoded (Left gd)) <- entryAt gam idx | _ => pure acc
          case gd.definition of
            Builtin {arity} op => pure (NameMap.insert nm (arity ** op) acc)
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
      let details = case defs0.options.session.sessionTracer of
                      TracerOff => []
                      _ => [("file", m.modFile)]
      depEntries <- traceCore "checker.dependencies" "checker" details (traverse resolveDep m.modImports)
      let effNativeKey = combineNativeKeys snap.nativeSourceKey defs0.options.session.nativeSourceKey
          litCls  = classifyLitSource m.modFile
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
      hit <- traceCore "checker.reuse" "checker" details $
               reuse snap policy obs memCache isRoot m bkey depDigs ttcFile st
      case hit of
        Just (src, file, next) => do
          settle src file
          stepMods rootSet (S num) totalLen ms decls ws next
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
          (errs, pdecls) <- traceCore "checker.process" "checker" details $
                               processMod m.modFile banner m.modSource m.modIdent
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
                  verified <- openTTC defs0.gamma.idents src
                  settle src verified
                PublishSessionOnly => do
                  img <- buildSessionTTC syn bkey depDigs hadWarns
                  let src = InSession m.modFile img
                  verified <- openTTC defs0.gamma.idents src
                  memCache.storeImage m.modIdent bkey (MkCachedImage m.modFile img (cast img.used))
                  settle src verified
              stepMods rootSet (S num) totalLen ms decls' (ws ++ told) ({ modulesElaborated $= S } st)
