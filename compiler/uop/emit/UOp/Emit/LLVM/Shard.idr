-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Deterministic partitioning of a `UIRModule` into LLVM Codegen Units (`--cgu=N`)
||| of equal weight in flat `Linear.ST`.
|||
||| The entry unit owns all static cells. Each release component moves
||| as a unit so internal tail calls never cross codegen units.
module UOp.Emit.LLVM.Shard
import UOp.ExtSym

import Array
import Control.WellFounded
import Data.DPair
import Data.Fin
import Data.List
import Data.List1
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.SortedSet as SS
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.Emit.LLVM.Release
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Types

%hide Prelude.(>>)
%default total

||| Disjoint shard emission role: prevents contradictory `(isMulti=False, isRoot=False)` states.
public export
data ShardRole
  = ShardSingle
  | ShardMultiRoot
  | ShardMultiLeaf

public export
Eq ShardRole where
  ShardSingle    == ShardSingle    = True
  ShardMultiRoot == ShardMultiRoot = True
  ShardMultiLeaf == ShardMultiLeaf = True
  _              == _              = False

-- 3. Shard Plan

||| Classification of a release component: acyclic direct release (`CCC`, 1 arg),
||| singleton linear self-loop spine (`CCC`, 1 arg, zero frame stack), or general
||| cyclic SCC (`CCTail`, 2 args with frame stack).
public export
data ReleaseKind = RelAcyclic | RelSpine Nat | RelStepped Nat

||| An indivisible set of release helpers indexed directly into `lays.bySlot`.
||| Empty groups are unrepresentable (`List1`). A stepped group uses local tail calls.
export
data ReleaseGroup : (0 lays : LayoutTable) -> Type where
  MkReleaseGroup : {0 lays : LayoutTable} ->
                   (releaseKind : ReleaseKind) ->
                   (members     : List1 (Fin lays.sumCount)) ->
                   (weight      : Nat) ->
                   ReleaseGroup lays

namespace ReleaseGroup
  export (.releaseKind) : ReleaseGroup lays -> ReleaseKind
  (.releaseKind) (MkReleaseGroup k _ _) = k
  export (.members) : ReleaseGroup lays -> List1 (Fin lays.sumCount)
  (.members) (MkReleaseGroup _ ms _) = ms
  export (.weight) : ReleaseGroup lays -> Nat
  (.weight) (MkReleaseGroup _ _ w) = w

-- A singleton component knows the next step even after a sibling pops.
-- Only a mutual component carries a step through the cursor and frames.
public export
data Step a = Fixed Nat | Stored a

export
stepShape : (lays : LayoutTable) -> ReleaseGroup lays -> Step ()
stepShape lays g = case g.members of
  (fi ::: []) => Fixed (index1 lays.bySlot fi).sumId
  _           => Stored ()

export
needsSharedPop : ReleaseGroup lays -> Bool
needsSharedPop g = case (g.releaseKind, g.members) of
  (RelStepped _, _ ::: (_ :: _)) => True
  _                              => False

export
isSteppedKind : ReleaseKind -> Bool
isSteppedKind (RelStepped _) = True
isSteppedKind _ = False

public export
data ShardError = ShardWrongUnits | ShardEmptyUnits Nat Nat

public export
sameReleaseCycle : ReleaseKind -> ReleaseKind -> Bool
sameReleaseCycle (RelSpine a) (RelSpine b) = a == b
sameReleaseCycle (RelStepped a) (RelStepped b) = a == b
sameReleaseCycle _ _ = False

data ShardJob : (0 lays : LayoutTable) -> Type where
  EmitFn       : FnId -> Nat -> ShardJob lays
  EmitReleases : ReleaseGroup lays -> ShardJob lays

jobWeight : ShardJob lays -> Nat
jobWeight (EmitFn _ w)     = w
jobWeight (EmitReleases g) = g.weight

||| Sealed CGU shard referencing exact `FnId` views in `m` and `Fin` release slots
||| in `lays` — zero copied `FnGraph` or `SumLayoutInfo` bodies.
export
data CguShard : (0 m : UIRModule) -> (0 lays : LayoutTable) -> Type where
  MkCguShard : {0 m : UIRModule} -> {0 lays : LayoutTable} ->
               (shardIdx      : Nat) ->
               (role          : ShardRole) ->
               (fnIds         : List FnId) ->
               (releases      : List (ReleaseGroup lays)) ->
               (externCallees : List FnId) ->
               CguShard m lays

namespace CguShard
  export (.shardIdx) : CguShard m lays -> Nat
  (.shardIdx) (MkCguShard i _ _ _ _) = i
  export (.role) : CguShard m lays -> ShardRole
  (.role) (MkCguShard _ r _ _ _) = r
  export (.fnIds) : CguShard m lays -> List FnId
  (.fnIds) (MkCguShard _ _ fs _ _) = fs
  export (.releases) : CguShard m lays -> List (ReleaseGroup lays)
  (.releases) (MkCguShard _ _ _ rs _) = rs
  export (.externCallees) : CguShard m lays -> List FnId
  (.externCallees) (MkCguShard _ _ _ _ es) = es

claimUniqueBy : Ord k => (a -> k) -> (a -> Bool) -> SortedSet k -> SortedSet k -> List a ->
                Maybe (SortedSet k, SortedSet k)
claimUniqueBy _ _ seen locals [] = Just (seen, locals)
claimUniqueBy key ok seen locals (x :: xs) =
  let k = key x
  in if ok x && not (SS.contains k seen)
       then claimUniqueBy key ok (SS.insert k seen) (SS.insert k locals) xs
       else Nothing

fnDirectCallees : FnGraph -> List FnId
fnDirectCallees g = foldl (\cs, nd => maybe cs (\c => c.callee :: cs) (directCall nd)) [] g.nodes

releaseGroupShapeOk : (lays : LayoutTable) -> ReleaseGroup lays -> Bool
releaseGroupShapeOk lays g =
  let first = index1 lays.bySlot (List1.head g.members)
  in any (\fi => (index1 lays.bySlot fi).releasesFields) (forget g.members) && case (g.releaseKind, g.members) of
       (RelAcyclic,     _ ::: []) => True
       (RelSpine sid,   _ ::: []) => first.sumId == sid
       (RelStepped sid, _ ::: _)  => first.sumId == sid
       _                          => False

isPinnedFn : SortedSet FnId -> FnGraph -> Bool
isPinnedFn rootSet g = SS.contains g.fnId rootSet || any (\nd => nd.instr == InstAlloc AllocCaf) g.nodes

||| Structural integrity check for an ordered CGU shard partition:
||| `m.fns` has unique `FnId`s, non-empty shards, indices strictly `0..n-1`, valid
||| non-empty leaf roles, every `fnId` resolving uniquely in `m.fns` (zero copied
||| bodies or metadata comparisons), `externCallees` exactly the distinct cross-shard
||| direct callees of the referenced functions in `m.fns`, distinct shape-valid
||| non-empty `releases` covering every releasing sum slot, and all `m.fns` covered.
export
shardPlanValid : (m : UIRModule) -> (lays : LayoutTable) -> List (CguShard m lays) -> Bool
shardPlanValid _ _ [] = False
shardPlanValid m lays units =
  isJust (claimUniqueBy (.fnId) (const True) SS.empty SS.empty m.fns) &&
  let rootSet = SS.fromList (forget m.roots)
      modMap  = SM.fromList (map (\fg => (fg.fnId, fg)) m.fns)
  in go rootSet modMap (length units) 0 SS.empty SS.empty units
  where
    multiAllowed : Bool
    multiAllowed = case lays.image of
      ProgramImage   => True
      LibraryImage _ => False

    roleOk : Nat -> Nat -> ShardRole -> Bool
    roleOk _ 1 ShardSingle                = True
    roleOk Z (S (S _)) ShardMultiRoot     = multiAllowed
    roleOk (S _) (S (S _)) ShardMultiLeaf = multiAllowed
    roleOk _ _ _                          = False

    claimRel : SortedSet Nat -> List (ReleaseGroup lays) -> Maybe (SortedSet Nat)
    claimRel seen [] = Just seen
    claimRel seen (g :: gs) =
      if not (releaseGroupShapeOk lays g) then Nothing
      else claimUniqueBy finToNat (const True) seen SS.empty (forget g.members)
             >>= \(seen', _) => claimRel seen' gs

    go : SortedSet FnId -> SortedMap FnId FnGraph -> Nat -> Nat -> SortedSet FnId -> SortedSet Nat -> List (CguShard m lays) -> Bool
    go _ _ _ _ seen relSeen [] =
      all (\fg => SS.contains fg.fnId seen) m.fns
        && all (\si => not si.releasesFields || maybe False (\fi => SS.contains (finToNat fi) relSeen) (slotOfSum lays si.sumId)) lays.sums
    go rootSet modMap totalCount idx seen relSeen (sh :: rest) =
      case (claimUniqueBy id (\fid => isJust (SM.lookup fid modMap)) seen SS.empty sh.fnIds,
            claimRel relSeen sh.releases) of
        (Just (seen', locals), Just relSeen') =>
          let fns      = mapMaybe (\fid => SM.lookup fid modMap) sh.fnIds
              needSet  = SS.fromList (filter (\c => not (SS.contains c locals)) (concatMap fnDirectCallees fns))
              needList = Prelude.toList needSet
          in sh.shardIdx == idx && roleOk idx totalCount sh.role
               && (idx /= 0 || all (\r => SS.contains r locals) (forget m.roots))
               && not (sh.role == ShardMultiLeaf && ((isNil sh.fnIds && isNil sh.releases) || any (isPinnedFn rootSet) fns))
               && all (\c => isJust (SM.lookup c modMap)) needList
               && maybe False (\(_, declared) => all (\c => SS.contains c declared) needList)
                    (claimUniqueBy id (\c => SS.contains c needSet) locals SS.empty sh.externCallees)
               && go rootSet modMap totalCount (S idx) seen' relSeen' rest
        _ => False

export
data ShardPlan : (0 count : Nat) -> (0 m : UIRModule) -> (0 lays : LayoutTable) -> Type where
  Partition : {0 count : Nat} ->
              (units : List (CguShard m lays)) ->
              (0 exactCount : length units = count) ->
              (0 valid : shardPlanValid m lays units = True) ->
              ShardPlan count m lays

export
codeUnits : {0 count : Nat} -> ShardPlan count m lays -> List (CguShard m lays)
codeUnits (Partition units _ _) = units

-- What the partition reads of one function: its price, whether it stays with the
-- entry, and the functions it calls.
record FnRow where
  constructor MkFnRow
  weight : Nat
  pinned : Bool
  callees : List FnId

fnRow : SortedSet FnId -> FnGraph -> FnRow
fnRow rootSet g = MkFnRow (S (length g.regions) + length g.nodes) (isPinnedFn rootSet g) (fnDirectCallees g)

0 twice : Nat -> Nat
twice Z     = Z
twice (S k) = S (S (twice k))

0 stkW : List (a, Bool) -> Nat
stkW []                 = Z
stkW ((_, False) :: xs) = S (S (stkW xs))
stkW ((_, True)  :: xs) = S (stkW xs)

0 eqMarkOne : (r, w : Nat) -> twice r + S (S w) = twice (S r) + w
eqMarkOne r w =
  rewrite sym (plusSuccRightSucc (twice r) (S w)) in
  rewrite sym (plusSuccRightSucc (twice r) w) in Refl

markAll : Bound Functions -> STSet FnId s -> (rem : Nat) -> (stk : List (FnId, Bool)) ->
          List FnId -> ST s (Either ShardError (Subset (Nat, List (FnId, Bool))
                              (\rs => twice (fst rs) + stkW (snd rs) = twice rem + stkW stk)))
markAll _ _ rem stk [] = pure (Right (Element (rem, stk) Refl))
markAll end seen rem stk (c :: cs) =
  if not (within end c) then markAll end seen rem stk cs else do
    seenC <- testBitST seen c
    if seenC then markAll end seen rem stk cs else case rem of
      Z => pure (Left ShardWrongUnits)
      S r => do
        setBitST seen c
        Right (Element rs eq) <- markAll end seen r ((c, False) :: stk) cs | Left e => pure (Left e)
        pure (Right (Element rs (trans eq (eqMarkOne r (stkW stk)))))

drainOrder : Bound Functions -> FnFacts FnRow -> STSet FnId s -> STVec s FnId ->
             (rem : Nat) -> (stk : List (FnId, Bool)) ->
             (0 acc : SizeAccessible (twice rem + stkW stk)) -> ST s (Either ShardError ())
drainOrder _ _ _ _ _ [] _ = pure (Right ())
drainOrder end rows seen order rem ((fn, True) :: rest) (Access rec) = do
  ignore (pushSTVec order fn)
  drainOrder end rows seen order rem rest
    (rec (twice rem + stkW rest) (rewrite plusSuccRightSucc (twice rem) (stkW rest) in reflexive))
drainOrder end rows seen order rem ((fn, False) :: rest) (Access rec) = do
  Right (Element (r', s') eq) <- markAll end seen rem ((fn, True) :: rest) (factAt rows fn).callees
    | Left e => pure (Left e)
  drainOrder end rows seen order r' s'
    (rec (twice r' + stkW s')
         (rewrite eq in rewrite plusSuccRightSucc (twice rem) (S (stkW rest)) in reflexive))

-- Callees precede callers via iterative O(V+E) post-order DFS with erased `SizeAccessible`.
callOrder : Bound Functions -> FnFacts FnRow -> List FnId -> ST s (Either ShardError (List FnId))
callOrder end rows roots = do
  seen <- newSTBitSet end
  order <- newSTVec end.size
  Right (Element (r0, s0) _) <- markAll end seen end.size [] roots | Left e => pure (Left e)
  Right () <- drainOrder end rows seen order r0 s0 (sizeAccessible (twice r0 + stkW s0))
    | Left e => pure (Left e)
  Right <$> toListSTVec order

-- Each unit takes one run of the jobs. It ends with its share of the weight, or
-- when every later unit needs one of the jobs left.
assign : STVec s (FnId, Nat) -> STIdTable Nat s (List (ReleaseGroup lays)) -> (whole, unit, before, left : Nat) ->
         List (ShardJob lays) -> ST s ()
assign _ _ _ _ _ _ [] = pure ()
assign owners helpers whole unit before left (job :: js) = do
  let units = idTableCap helpers
      here = if units * before >= whole * S unit || units >= S unit + left then S unit else unit
  case job of
    EmitFn fn _ => ignore (pushSTVec owners (fn, here))
    EmitReleases g => modifyIdTable helpers here (g ::)
  assign owners helpers whole here (before + jobWeight job) (pred left) js

-- 4. Partitioning in Flat Linear.ST

-- Charge the same region weight as fnWeight for each constructor arm and
-- for the two conditional blocks surrounding a managed field's last use.
releaseWeight : LayoutTable -> SumLayoutInfo -> Nat
releaseWeight tbl si = foldl cost 1 si.ctors
  where
    cost : Nat -> CtorLayout -> Nat
    cost w cl = if ctorIsAtom cl then w
                else w + 4 + 8 * length (filter (managedSlot tbl) (ctorFields cl))

-- A singleton recursive sum whose constructors each have at most one direct
-- self-link (and no indirect self-links through nested containers/products)
-- never pushes pending siblings onto the frame stack.
isLinearSpine : {tbl : LayoutTable} -> SumOrder tbl -> Fin tbl.sumCount -> SumLayoutInfo -> Either ShardError Bool
isLinearSpine order fi si = map (all id) (traverse checkCtor si.ctors)
  where
    checkCtor : CtorLayout -> Either ShardError Bool
    checkCtor cl = do
      hits <- traverse (\s => map (s,) (mapFst (const ShardWrongUnits) (releaseTargetSlotsOf order s.ty)))
                       (filter (managedSlot tbl) (ctorFields cl))
      pure $ case filter (elem fi . snd) hits of
        []       => True
        [(s, _)] => s.ty == TSum si.sumId
        _        => False

-- Project release groups directly from `SumOrder`'s single managed helper SCC graph,
-- failing closed on any missing sum layout.
releaseGroups : (tbl : LayoutTable) -> SumOrder tbl -> Either ShardError (List (ReleaseGroup tbl))
releaseGroups tbl order = map catMaybes (traverse mkGroup order.helperSccs)
  where
    mkGroup : List (Fin tbl.sumCount) -> Either ShardError (Maybe (ReleaseGroup tbl))
    mkGroup [] = Right Nothing
    mkGroup (fi :: rest) =
      let first   = index1 tbl.bySlot fi
          members = fi ::: rest
      in if not (any (\s => (index1 tbl.bySlot s).releasesFields) (forget members)) then Right Nothing
         else do
           let weight = foldl (\w, s => w + releaseWeight tbl (index1 tbl.bySlot s)) 0 (forget members)
           kind <- case rest of
                     (_ :: _) => Right (RelStepped first.sumId)
                     [] => if elem fi (index1 order.helperAdj fi)
                             then map (\s => if s then RelSpine first.sumId else RelStepped first.sumId)
                                      (isLinearSpine order fi first)
                             else Right RelAcyclic
           Right (Just (MkReleaseGroup kind members weight))

sealPartition : (count : Nat) -> (uir : UIRModule) -> (lays : LayoutTable) -> List (CguShard uir lays) -> Either ShardError (ShardPlan count uir lays)
sealPartition count uir lays units with (decEq (length units) count)
  _ | No _ = Left (ShardEmptyUnits count (length units))
  _ | Yes exactCount with (shardPlanValid uir lays units) proof valid
    _ | False = Left ShardWrongUnits
    _ | True  = Right (Partition units exactCount valid)

||| Empty leaf shards are eliminated by construction so every shard in the plan
||| is non-empty (except for an empty 0-function module, which yields 1 `ShardSingle`).
||| The count is exact, so a program with fewer units is refused.
public export
partitionModule : (uir : UIRModule) -> (lays : LayoutTable) -> SumOrder lays -> (count : Nat) -> Either ShardError (ShardPlan count uir lays)
partitionModule _ _ _ Z = Left ShardWrongUnits
partitionModule uir lays order count = case (lays.image, count) of
  (LibraryImage _, S (S _)) => Left ShardWrongUnits
  _ => do
    helpers <- releaseGroups lays order
    if count == 1
      then sealPartition count uir lays [MkCguShard 0 ShardSingle (map (.fnId) uir.fns) helpers []]
      else runST (\s => do
        let reqK = min count (length uir.fns + length helpers)
            rootSet = SS.fromList (forget uir.roots)
            rows = factsFrom (MkFnRow 0 True []) uir.nextFn (map (\g => (g.fnId, fnRow rootSet g)) uir.fns)
        Right ord <- callOrder uir.nextFn rows (forget uir.roots ++ map (.fnId) uir.fns)
          | Left err => pure (Left err)
        let (kept, free) = partition (\(_, r) => r.pinned) (map (\fn => (fn, factAt rows fn)) ord)
            jobs = map EmitReleases helpers ++ map (\(i, r) => EmitFn i r.weight) free
            first = foldl (\w, (_, r) => w + r.weight) 0 kept
        owners <- newSTVec {s} uir.nextFn.size
        unitHelpers <- newSTIdTable {s} reqK (the (List (ReleaseGroup lays)) [])
        assign owners unitHelpers (foldl (\w, job => w + jobWeight job) first jobs) 0 first (length jobs) jobs
        owner <- factsFrom 0 uir.nextFn <$> toListSTVec owners
        unitFnIds <- newSTIdTable {s} reqK (the (List FnId) [])
        forEachST (reverse uir.fns) (\g => modifyIdTable unitFnIds (factAt owner g.fnId) (g.fnId ::))
        seen <- newSTBitSet {s} uir.nextFn
        units <- newSTVec {s} reqK
        forRangeST 0 reqK (\b => do
          es <- readIdTableOr unitFnIds b []
          defs <- readIdTableOr unitHelpers b []
          whenST (b == 0 || not (isNil es && isNil defs)) $ do
            forEachST es (\fid => forEachST (factAt rows fid).callees (\c =>
              whenST (factAt owner c /= b) (setBitST seen c)))
            calls <- newSTVec 16
            forEachBitST seen (\c => ignore (pushSTVec calls c))
            extCalls <- toListSTVec calls
            forEachST extCalls (clearBitST seen)
            sid <- lenSTVec units
            ignore (pushSTVec units (MkCguShard sid (if b == 0 then ShardMultiRoot else ShardMultiLeaf) es (reverse defs) extCalls)))
        found <- lenSTVec units
        if found == count then sealPartition count uir lays <$> toListSTVec units else pure (Left (ShardEmptyUnits count found)))
