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
import UOp.Proofs.Emit.LLVM.Shard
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

||| An indivisible set of release helpers. A stepped group uses local tail calls.
public export
record ReleaseGroup where
  constructor MkReleaseGroup
  releaseKind : ReleaseKind
  members     : List SumLayoutInfo
  weight      : Nat

-- A singleton component knows the next step even after a sibling pops.
-- Only a mutual component carries a step through the cursor and frames.
public export
data Step a = Fixed Nat | Stored a

export
stepShape : ReleaseGroup -> Step ()
stepShape g = case g.members of
  [si] => Fixed si.sumId
  _ => Stored ()

export
needsSharedPop : ReleaseGroup -> Bool
needsSharedPop g = case (g.releaseKind, stepShape g) of
  (RelStepped _, Stored _) => True
  _ => False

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

data ShardJob = EmitFn FnId Nat | EmitReleases ReleaseGroup

jobWeight : ShardJob -> Nat
jobWeight (EmitFn _ w) = w
jobWeight (EmitReleases g) = g.weight

public export
record CguShard where
  constructor MkCguShard
  shardIdx      : Nat
  role          : ShardRole
  fnEntries     : List FnGraph
  releases      : List ReleaseGroup
  externCallees : List FnId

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

releaseGroupShapeOk : ReleaseGroup -> Bool
releaseGroupShapeOk g = any (.releasesFields) g.members && case (g.releaseKind, g.members) of
  (RelAcyclic,     [_])     => True
  (RelSpine sid,   [si])    => si.sumId == sid
  (RelStepped sid, si :: _) => si.sumId == sid
  _                         => False

ctorsMatch : List CtorLayout -> List CtorLayout -> Bool
ctorsMatch []        []        = True
ctorsMatch (a :: as) (b :: bs) = a.ctorId == b.ctorId && ctorIsAtom a == ctorIsAtom b
                              && ctorTotalBytes a == ctorTotalBytes b && ctorFields a == ctorFields b
                              && ctorsMatch as bs
ctorsMatch _         _         = False

sumMatches : LayoutTable -> SumLayoutInfo -> Bool
sumMatches lays si = maybe False (\orig =>
  orig.sumId == si.sumId && orig.repr == si.repr && orig.maxCellBytes == si.maxCellBytes
    && orig.needsRC == si.needsRC && orig.releasesFields == si.releasesFields
    && ctorsMatch orig.ctors si.ctors) (findSum si.sumId lays)

isPinnedFn : SortedSet FnId -> FnGraph -> Bool
isPinnedFn rootSet g = SS.contains g.fnId rootSet || any (\nd => nd.instr == InstAlloc AllocCaf) g.nodes

sameFnMeta : FnGraph -> FnGraph -> Bool
sameFnMeta a b =
  a.fnId == b.fnId && a.fnName == b.fnName && a.retTy == b.retTy
    && length a.params == length b.params
    && length a.nodes == length b.nodes
    && length a.regions == length b.regions

||| Structural integrity check for an ordered CGU shard partition:
||| non-empty, indices strictly `0..n-1`, valid non-empty leaf roles, every entry
||| matching `m.fns` metadata without duplicates, `externCallees` exactly the distinct
||| cross-shard direct callees of `fnEntries` in `m.fns`, distinct shape-valid non-empty
||| `releases` matching `lays` and covering every releasing sum, and all `m.fns` covered.
public export
shardPlanValid : UIRModule -> LayoutTable -> List CguShard -> Bool
shardPlanValid _ _ [] = False
shardPlanValid m lays units =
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

    claimRel : SortedSet Nat -> List ReleaseGroup -> Maybe (SortedSet Nat)
    claimRel seen [] = Just seen
    claimRel seen (g :: gs) =
      if not (releaseGroupShapeOk g) then Nothing
      else claimUniqueBy (.sumId) (sumMatches lays) seen SS.empty g.members
             >>= \(seen', _) => claimRel seen' gs

    go : SortedSet FnId -> SortedMap FnId FnGraph -> Nat -> Nat -> SortedSet FnId -> SortedSet Nat -> List CguShard -> Bool
    go _ _ _ _ seen relSeen [] =
      all (\fg => SS.contains fg.fnId seen) m.fns
        && all (\si => not si.releasesFields || SS.contains si.sumId relSeen) lays.sums
    go rootSet modMap totalCount idx seen relSeen (sh :: rest) =
      case (claimUniqueBy (.fnId) (\fg => maybe False (`sameFnMeta` fg) (SM.lookup fg.fnId modMap)) seen SS.empty sh.fnEntries,
            claimRel relSeen sh.releases) of
        (Just (seen', locals), Just relSeen') =>
          let needSet  = SS.fromList (filter (\c => not (SS.contains c locals)) (concatMap fnDirectCallees sh.fnEntries))
              needList = Prelude.toList needSet
          in sh.shardIdx == idx && roleOk idx totalCount sh.role
               && (idx /= 0 || all (\r => SS.contains r locals) (forget m.roots))
               && not (sh.role == ShardMultiLeaf && ((isNil sh.fnEntries && isNil sh.releases) || any (isPinnedFn rootSet) sh.fnEntries))
               && all (\c => isJust (SM.lookup c modMap)) needList
               && maybe False (\(_, declared) => all (\c => SS.contains c declared) needList)
                    (claimUniqueBy id (\c => SS.contains c needSet) locals SS.empty sh.externCallees)
               && go rootSet modMap totalCount (S idx) seen' relSeen' rest
        _ => False

export
data ShardPlan : (0 count : Nat) -> (0 m : UIRModule) -> (0 lays : LayoutTable) -> Type where
  Partition : (units : List CguShard) ->
              (0 exactCount : length units = count) ->
              (0 valid : shardPlanValid m lays units = True) ->
              ShardPlan count m lays

export
codeUnits : ShardPlan count m lays -> List CguShard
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
assign : STVec s (FnId, Nat) -> STIdTable Nat s (List ReleaseGroup) -> (whole, unit, before, left : Nat) ->
         List ShardJob -> ST s ()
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
releaseGroups : (tbl : LayoutTable) -> SumOrder tbl -> Either ShardError (List ReleaseGroup)
releaseGroups tbl order = map catMaybes (traverse mkGroup order.helperSccs)
  where
    mkGroup : List (Fin tbl.sumCount) -> Either ShardError (Maybe ReleaseGroup)
    mkGroup [] = Right Nothing
    mkGroup (fi :: rest) =
      let first   = index1 tbl.bySlot fi
          members = first :: map (index1 tbl.bySlot) rest
      in if not (any (.releasesFields) members) then Right Nothing
         else do
           let weight = foldl (\w, si => w + releaseWeight tbl si) 0 members
           kind <- case rest of
                     (_ :: _) => Right (RelStepped first.sumId)
                     [] => if elem fi (index1 order.helperAdj fi)
                             then map (\s => if s then RelSpine first.sumId else RelStepped first.sumId)
                                      (isLinearSpine order fi first)
                             else Right RelAcyclic
           Right (Just (MkReleaseGroup kind members weight))

sealPartition : (count : Nat) -> (uir : UIRModule) -> (lays : LayoutTable) -> List CguShard -> Either ShardError (ShardPlan count uir lays)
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
      then sealPartition count uir lays [MkCguShard 0 ShardSingle uir.fns helpers []]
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
        unitHelpers <- newSTIdTable {s} reqK (the (List ReleaseGroup) [])
        assign owners unitHelpers (foldl (\w, job => w + jobWeight job) first jobs) 0 first (length jobs) jobs
        owner <- factsFrom 0 uir.nextFn <$> toListSTVec owners
        unitFns <- newSTIdTable {s} reqK (the (List FnGraph) [])
        forEachST (reverse uir.fns) (\g => modifyIdTable unitFns (factAt owner g.fnId) (g ::))
        seen <- newSTBitSet {s} uir.nextFn
        units <- newSTVec {s} reqK
        forRangeST 0 reqK (\b => do
          es <- readIdTableOr unitFns b []
          defs <- readIdTableOr unitHelpers b []
          whenST (b == 0 || not (isNil es && isNil defs)) $ do
            forEachST es (\g => forEachST (factAt rows g.fnId).callees (\c =>
              whenST (factAt owner c /= b) (setBitST seen c)))
            calls <- newSTVec 16
            forEachBitST seen (\c => ignore (pushSTVec calls c))
            extCalls <- toListSTVec calls
            forEachST extCalls (clearBitST seen)
            sid <- lenSTVec units
            ignore (pushSTVec units (MkCguShard sid (if b == 0 then ShardMultiRoot else ShardMultiLeaf) es (reverse defs) extCalls)))
        found <- lenSTVec units
        if found == count then sealPartition count uir lays <$> toListSTVec units else pure (Left (ShardEmptyUnits count found)))
