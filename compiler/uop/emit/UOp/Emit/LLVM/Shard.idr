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
shardPlanValid m lays units = runST (\s => do
  let totalCount = length units
      multiAllowed = case lays.image of
        ProgramImage   => True
        LibraryImage _ => False
      roleOk : Nat -> ShardRole -> Bool
      roleOk _ ShardSingle                = totalCount == 1
      roleOk Z ShardMultiRoot             = totalCount >= 2 && multiAllowed
      roleOk (S _) ShardMultiLeaf         = totalCount >= 2 && multiAllowed
      roleOk _ _                          = False
  fnTbl <- newSTTable {s} m.nextFn
  okRef <- newSTRef True
  let fail : ST s ()
      fail = writeSTRef okRef False
  forEachST m.fns (\fg =>
    ifST (isJust !(lookupST fnTbl fg.fnId)) fail (insertST fnTbl fg.fnId fg))
  ifST (not !(readSTRef okRef)) (pure False) $ do
    rootBits <- newSTBitSet {s} m.nextFn
    forEachST (forget m.roots) (setBitST rootBits)
    claimed <- newSTBitSet {s} m.nextFn
    locals <- newSTBitSet {s} m.nextFn
    needBits <- newSTBitSet {s} m.nextFn
    extSeen <- newSTBitSet {s} m.nextFn
    relClaimed <- newSTBitSet {s} (sumCount lays)
    needVec <- newSTVec {s} 32
    unitFns <- newSTVec {s} 32
    needCnt <- newSTRef (the Nat 0)
    extCnt <- newSTRef (the Nat 0)
    let forVec : {0 a : Type} -> STVec s a -> (a -> ST s ()) -> ST s ()
        forVec v f = lenSTVec v >>= \n => forRangeST 0 n (\i => readSTVec v i >>= \mx => whenJustST mx f)
    let checkShard : Nat -> CguShard m lays -> ST s ()
        checkShard idx sh = whenST !(readSTRef okRef) $ do
          unlessST (sh.shardIdx == idx && roleOk idx sh.role) fail
          clearSTVec unitFns
          clearSTVec needVec
          writeSTRef needCnt 0
          writeSTRef extCnt 0
          forEachST sh.fnIds (\fid => whenST !(readSTRef okRef) $ do
            mfg <- lookupST fnTbl fid
            wasClaimed <- testBitST claimed fid
            case mfg of
              Nothing => fail
              Just fg =>
                ifST wasClaimed fail $ do
                  setBitST claimed fid
                  setBitST locals fid
                  ignore (pushSTVec unitFns fg))
          forEachST sh.releases (\g => whenST !(readSTRef okRef) $ do
            unlessST (releaseGroupShapeOk lays g) fail
            forEachST (forget g.members) (\fi => do
              let slot = finToNat fi
              ifST !(testBitST relClaimed slot) fail (setBitST relClaimed slot)))
          whenST (idx == 0) $
            forEachST (forget m.roots) (\r => unlessST !(testBitST locals r) fail)
          whenST (sh.role == ShardMultiLeaf && isNil sh.fnIds && isNil sh.releases) fail
          whenST (sh.role == ShardMultiLeaf) $
            forVec unitFns (\fg =>
              whenST (!(testBitST rootBits fg.fnId) || any (\nd => nd.instr == InstAlloc AllocCaf) fg.nodes) fail)
          forVec unitFns (\fg => whenST !(readSTRef okRef) $
            forEachST (fnDirectCallees fg) (\c =>
              unlessST !(testBitST locals c) $ do
                ifST (isNothing !(lookupST fnTbl c)) fail $
                  unlessST !(testBitST needBits c) $ do
                    setBitST needBits c
                    ignore (pushSTVec needVec c)
                    modifySTRef needCnt S))
          forEachST sh.externCallees (\c => whenST !(readSTRef okRef) $ do
            ifST (!(testBitST locals c) || not !(testBitST needBits c) || !(testBitST extSeen c)) fail $ do
              setBitST extSeen c
              modifySTRef extCnt S)
          whenST (!(readSTRef extCnt) /= !(readSTRef needCnt)) fail
          forEachST sh.fnIds (clearBitST locals)
          forVec needVec (clearBitST needBits)
          forEachST sh.externCallees (clearBitST extSeen)
    let goUnits : Nat -> List (CguShard m lays) -> ST s ()
        goUnits _ [] = pure ()
        goUnits i (sh :: rest) = checkShard i sh >> goUnits (S i) rest
    goUnits 0 units
    whenST !(readSTRef okRef) $ do
      forEachST m.fns (\fg => unlessST !(testBitST claimed fg.fnId) fail)
      forEachST lays.sums (\si => whenST si.releasesFields $
        case slotOfSum lays si.sumId of
          Nothing => fail
          Just fi => unlessST !(testBitST relClaimed (finToNat fi)) fail)
    readSTRef okRef)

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

-- Callees precede callers via iterative O(V+E) post-order DFS bounded by 2*|V| steps.
callOrder : Bound Functions -> FnFacts FnRow -> List FnId -> ST s (Either ShardError (List FnId))
callOrder end rows roots = do
  seen <- newSTBitSet end
  order <- newSTVec end.size
  let mark : List (FnId, Bool) -> List FnId -> ST s (List (FnId, Bool))
      mark stk [] = pure stk
      mark stk (c :: cs) =
        if not (within end c) then mark stk cs else do
          seenC <- testBitST seen c
          if seenC then mark stk cs else setBitST seen c >> mark ((c, False) :: stk) cs
      drain : Nat -> List (FnId, Bool) -> ST s (Either ShardError ())
      drain _ [] = pure (Right ())
      drain Z (_ :: _) = pure (Left ShardWrongUnits)
      drain (S fuel) ((fn, True) :: rest) = ignore (pushSTVec order fn) >> drain fuel rest
      drain (S fuel) ((fn, False) :: rest) =
        mark ((fn, True) :: rest) (factAt rows fn).callees >>= drain fuel
  stk0 <- mark [] roots
  Right () <- drain (end.size + end.size) stk0 | Left e => pure (Left e)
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

-- Charge structural arm + managed-field count without magic multipliers.
releaseWeight : LayoutTable -> SumLayoutInfo -> Nat
releaseWeight tbl si = foldl cost 1 si.ctors
  where
    cost : Nat -> CtorLayout -> Nat
    cost w cl = if ctorIsAtom cl then w
                else w + S (length (filter (managedSlot tbl) (ctorFields cl)))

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
