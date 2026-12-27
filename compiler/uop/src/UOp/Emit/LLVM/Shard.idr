-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Deterministic partitioning of a `UIRModule` into LLVM Codegen Units (`--cgu=N`)
||| of equal weight in flat `Linear.ST`.
|||
||| The entry unit owns all static cells. Each release component moves
||| as a unit so internal tail calls never cross codegen units.
module UOp.Emit.LLVM.Shard

import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Linear.ST
import UOp.Arena
import UOp.Emit.Error
import UOp.Emit.LLVM.Release
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.InlineGraph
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

public export
Eq ReleaseKind where
  RelAcyclic   == RelAcyclic   = True
  RelSpine a   == RelSpine b   = a == b
  RelStepped a == RelStepped b = a == b
  _            == _            = False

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

-- Only a continuation within the same recursive group avoids native stack recursion.
export
resumesIn : Maybe Nat -> Maybe Nat -> Bool
resumesIn (Just group) dest = dest == Just group
resumesIn Nothing _ = False

export
sameReleaseCycle : ReleaseKind -> ReleaseKind -> Bool
sameReleaseCycle (RelSpine a) (RelSpine b) = a == b
sameReleaseCycle (RelStepped a) (RelStepped b) = a == b
sameReleaseCycle _ _ = False

-- The SCC builder and the stack planner stop at the same sum
-- boundaries, even inside products, inline sums, and nested containers.
export
eachReleaseTarget : LayoutTable -> SumLayoutInfo -> (Nat -> ST s ()) -> ST s ()
eachReleaseTarget lays si visit = whenST si.releasesFields $
  forEachST si.ctors (\cl => forEachST (ctorFields cl) (\slot =>
    whenST (managedSlot lays slot) (forEachST (releaseTargets lays slot.ty) visit)))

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

export
data ShardPlan : (0 m : UIRModule) -> (0 lays : LayoutTable) -> Type where
  Partition : List CguShard -> ShardPlan m lays

export
codeUnits : ShardPlan m lays -> List CguShard
codeUnits (Partition units) = units

-- What the partition reads of one function: its price, whether it stays with the
-- entry, and the functions it calls.
record FnRow where
  constructor MkFnRow
  weight : Nat
  pinned : Bool
  callees : List FnId

-- Only the entry and the producers of its static cells are pinned.
fnRow : FnId -> FnGraph -> FnRow
fnRow entry g =
  foldl step (MkFnRow (S (length g.regions)) (g.fnId == entry) []) g.nodes
  where
    step : FnRow -> UOpNode -> FnRow
    step r nd = let next = { weight $= S, callees $= maybe id ((::) . (.callee)) (directCall nd) } r in case nd.instr of
      InstAlloc AllocCaf => { pinned := True } next
      _ => next

-- Callees come before their callers, next to the last of them. A run of this order
-- cuts few calls, and seldom parts a function from its only caller.
callOrder : Bound Functions -> FnFacts FnRow -> List FnId -> ST s (List FnId)
callOrder end rows roots = do
  seen <- newSTBitSet end
  order <- newSTVec end.size
  let visit : Nat -> FnId -> ST s ()
      visit Z _ = pure ()
      visit (S depth) i = unlessST !(testBitST seen i) $ do
        setBitST seen i
        forEachST (factAt rows i).callees (visit depth)
        ignore (pushSTVec order i)
  forEachST roots (visit (S end.size))
  toListSTVec order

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
isLinearSpine : LayoutTable -> SumLayoutInfo -> Bool
isLinearSpine tbl si = all ctorSpine si.ctors
  where
    ctorSpine : CtorLayout -> Bool
    ctorSpine cl =
      let selfSlots = filter (\s => managedSlot tbl s && elem si.sumId (releaseTargets tbl s.ty)) (ctorFields cl)
      in case selfSlots of
           [] => True
           [s] => s.ty == TSum si.sumId
           _ => False

releaseGroups : LayoutTable -> List ReleaseGroup
releaseGroups tbl = runST (\s => do
    let cap = sumCount tbl
    adj <- newSTIdTable {s} cap (the (List Nat) [])
    forRangeST 0 cap (\slot =>
      whenJustST (sumAtSlot slot tbl) (\si =>
        eachReleaseTarget tbl si (\tid =>
          whenJustST (sumSlot tid tbl) (\target => modifyIdTable adj slot (target ::)))))
    groups <- strongComponentsST adj
    out <- newSTVec {s} cap
    forEachST groups (\ids => case ids of
      [] => pure ()
      slot :: rest => do
        let Just first = sumAtSlot slot tbl | Nothing => pure ()
        let members = first :: mapMaybe (flip sumAtSlot tbl) rest
        whenST (any (.releasesFields) members) $ do
          edges <- readIdTableOr adj slot []
          let kind = if not (isNil rest) then RelStepped first.sumId
                     else if elem slot edges then
                       if isLinearSpine tbl first then RelSpine first.sumId else RelStepped first.sumId
                     else RelAcyclic
              weight = foldl (\w, si => w + releaseWeight tbl si) 0 members
          _ <- pushSTVec out (MkReleaseGroup kind members weight)
          pure ())
    toListSTVec out)

singleUnit : UIRModule -> List ReleaseGroup -> CguShard
singleUnit uir helpers = MkCguShard 0 ShardSingle uir.fns helpers []

||| Empty leaf shards are eliminated by construction so every shard in the plan
||| is non-empty (except for an empty 0-function module, which yields 1 `ShardSingle`).
||| The count is exact, so a program with fewer units is refused.
public export
partitionModule : (uir : UIRModule) -> (lays : LayoutTable) -> Nat -> Either CompileError (ShardPlan uir lays)
partitionModule _ _ Z = Left WrongUnits
partitionModule uir lays count =
  let helpers = releaseGroups lays in
  if count <= 1
       then Right (Partition [singleUnit uir helpers])
       else
         runST (\s => do
           let reqK = min count (length uir.fns + length helpers)
               rows = factsFrom (MkFnRow 0 True []) uir.nextFn (map (\g => (g.fnId, fnRow uir.entry g)) uir.fns)
           order <- callOrder uir.nextFn rows (uir.entry :: map (.fnId) uir.fns)
           let (kept, free) = partition (\(_, r) => r.pinned) (map (\fn => (fn, factAt rows fn)) order)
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
               clearAllST seen
               forEachST es (\g => forEachST (factAt rows g.fnId).callees (\c =>
                 whenST (factAt owner c /= b) (setBitST seen c)))
               calls <- newSTVec 16
               forEachBitST seen (\c => ignore (pushSTVec calls c))
               sid <- lenSTVec units
               ignore (pushSTVec units (MkCguShard sid (if b == 0 then ShardMultiRoot else ShardMultiLeaf) es (reverse defs) !(toListSTVec calls))))
           found <- lenSTVec units
           if found == count then Right . Partition <$> toListSTVec units else pure (Left (EmptyUnits count found)))
