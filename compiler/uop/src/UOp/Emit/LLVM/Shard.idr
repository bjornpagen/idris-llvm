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
import public Concurrent.Process
import Linear.ST
import UOp.Arena
import UOp.Emit.LLVM.Release
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.ProfileHints
import UOp.Pass.STTables
import UOp.Types

%hide Prelude.(>>)
%default total

-- 1. Closed CGU Policy and Shard Role ADTs (illegal states unrepresentable)

||| A requested partition count never grants authority to run a tool.
public export
data CguPolicy = WithinBudget | ExactUnits Nat

export
parseCguPolicy : String -> Either String CguPolicy
parseCguPolicy raw = case parseProcessRequest raw of
  Right n => Right (ExactUnits (requestedProcesses n))
  Left _ => Left ("invalid --cgu value: " ++ raw ++ " (expected positive integer)")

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

public export
Show ShardRole where
  show ShardSingle    = "single"
  show ShardMultiRoot = "root"
  show ShardMultiLeaf = "leaf"

||| Single-artifact jobs have no executor. A fixed partition is exact.
export
resolveCguCount : Maybe ProcessBudget -> CguPolicy -> Nat -> Either String Nat
resolveCguCount budget policy functions =
  let limit = min (maybe 1 budgetProcesses budget) (max 1 functions)
  in case policy of
       WithinBudget => Right limit
       ExactUnits n => if n > 0 && n <= limit then Right n
                       else Left ("--cgu exceeds available partitions: " ++ show limit)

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
eachReleaseTarget lays si visit = whenST (si.maxCellBytes > 0) $
  forEachST si.ctors (\cl => forEachST (ctorFields cl) (\slot =>
    whenST (managedSlot lays slot) (forEachST (releaseTargets lays slot.ty) visit)))

data ShardJob = EmitFn Nat Nat | EmitReleases ReleaseGroup

jobWeight : ShardJob -> Nat
jobWeight (EmitFn _ w) = w
jobWeight (EmitReleases g) = g.weight

public export
record CguShard where
  constructor MkCguShard
  shardIdx      : Nat
  role          : ShardRole
  fnEntries     : List (Nat, FnGraph)
  releases      : List ReleaseGroup
  externCallees : List Nat

export
data ShardPlan : (0 m : UIRModule) -> (0 lays : LayoutTable) -> Type where
  Partition : List CguShard -> ShardPlan m lays

export
codeUnits : ShardPlan m lays -> List CguShard
codeUnits (Partition units) = units

zipFnIdx : Nat -> List FnGraph -> List (Nat, FnGraph)
zipFnIdx _ []        = []
zipFnIdx i (f :: fs) = (i, f) :: zipFnIdx (S i) fs

-- What the partition reads of one function: its price, whether it stays with the
-- entry, and the ordinals it calls.
record FnRow where
  constructor MkFnRow
  weight : Nat
  pinned : Bool
  callees : List Nat

-- Static cells belong to the entry unit, and so does every function which fills
-- one. Under a loaded profile, hot functions also co-locate there so LLVM
-- optimizes hot caller/callee pairs intra-CGU and lays hot code contiguously.
fnRow : ProfileHints -> String -> StrMap Nat -> FnGraph -> FnRow
fnRow prof entry ordinals g =
  foldl step (MkFnRow (S (4 * length g.regions)) (g.fnName == entry || fnHotness prof g.fnName == HotHint) []) g.nodes
  where
    call : String -> FnRow -> FnRow
    call nm r = maybe r (\i => { callees $= (i ::) } r) (smLookup nm ordinals)

    step : FnRow -> UOpNode -> FnRow
    step r nd = let next = { weight $= S } r in case nd.instr of
      InstCall nm => call nm next
      InstTailCall nm => call nm next
      InstAlloc AllocCaf => { pinned := True } next
      _ => next

-- Callees come before their callers, next to the last of them. A run of this order
-- cuts few calls, and seldom parts a function from its only caller.
callOrder : STIdTable s FnRow -> List Nat -> ST s (List Nat)
callOrder rows roots = do
  let n = idTableCap rows
  seen <- newSTBitSet n
  order <- newSTVec n
  let visit : Nat -> Nat -> ST s ()
      visit Z _ = pure ()
      visit (S depth) i = unlessST !(testBitST seen i) $ do
        setBitST seen i
        whenJustST !(readIdTable rows i) (\r => forEachST r.callees (visit depth))
        ignore (pushSTVec order i)
  forEachST roots (visit (S n))
  toListSTVec order

-- Each unit takes one run of the jobs. It ends with its share of the weight, or
-- when every later unit needs one of the jobs left.
assign : STIdTable s Nat -> STIdTable s (List ReleaseGroup) -> (whole, unit, before, left : Nat) ->
         List ShardJob -> ST s ()
assign _ _ _ _ _ _ [] = pure ()
assign owners helpers whole unit before left (job :: js) = do
  let units = idTableCap helpers
      here = if units * before >= whole * S unit || units >= S unit + left then S unit else unit
  case job of
    EmitFn i _ => writeIdTable owners i here
    EmitReleases g => modifyIdTable helpers here (g ::)
  assign owners helpers whole here (before + jobWeight job) (pred left) js

-- 4. Partitioning in Flat Linear.ST

export
singleUnit : UIRModule -> List ReleaseGroup -> CguShard
singleUnit uir helpers = MkCguShard 0 ShardSingle (zipFnIdx 0 uir.fns) helpers []

||| Empty leaf shards are eliminated by construction so every shard in the plan
||| is non-empty (except for an empty 0-function module, which yields 1 `ShardSingle`).
public export
partitionModuleWithProfile : ProfileHints -> (uir : UIRModule) -> (0 lays : LayoutTable) -> List ReleaseGroup ->
                             Nat -> ShardPlan uir lays
partitionModuleWithProfile prof uir lays helpers reqK =
  if reqK <= 1
       then Partition [singleUnit uir helpers]
       else
         runST (\s => do
           let entries = zipFnIdx 0 uir.fns
               nFns = length entries
               ordinals = foldl (\m, (i, g) => smInsert g.fnName i m) smEmpty entries
           rows <- fromPairsIdTable {s} nFns (MkFnRow 0 False []) (map (map (fnRow prof uir.entryName ordinals)) entries)
           order <- callOrder rows (toList (smLookup uir.entryName ordinals) ++ map fst entries)
           priced <- mapListST (\i => (i,) <$> readIdTableOr rows i (MkFnRow 0 True [])) order
           let (kept, free) = partition (\(_, r) => r.pinned) priced
               jobs = map EmitReleases helpers ++ map (\(i, r) => EmitFn i r.weight) free
               first = foldl (\w, (_, r) => w + r.weight) 0 kept
           owners <- newSTIdTable {s} nFns (the Nat 0)
           unitHelpers <- newSTIdTable {s} reqK (the (List ReleaseGroup) [])
           assign owners unitHelpers (foldl (\w, job => w + jobWeight job) first jobs) 0 first (length jobs) jobs
           unitFns <- newSTIdTable {s} reqK (the (List (Nat, FnGraph)) [])
           forEachST (reverse entries) (\(i, g) => do
             b <- readIdTableOr owners i 0
             modifyIdTable unitFns b ((i, g) ::))
           seen <- newSTBitSet {s} nFns
           units <- newSTVec {s} reqK
           forRangeST 0 reqK (\b => do
             es <- readIdTableOr unitFns b []
             defs <- readIdTableOr unitHelpers b []
             whenST (b == 0 || not (isNil es && isNil defs)) $ do
               clearAllST seen
               forEachST es (\(i, _) => whenJustST !(readIdTable rows i) (\r => forEachST r.callees (\c =>
                 whenST (!(readIdTableOr owners c 0) /= b) (setBitST seen c))))
               calls <- newSTVec 16
               forEachBitST seen (\c => ignore (pushSTVec calls c))
               sid <- lenSTVec units
               ignore (pushSTVec units (MkCguShard sid (if b == 0 then ShardMultiRoot else ShardMultiLeaf) es (reverse defs) !(toListSTVec calls))))
           result <- toListSTVec units
           case result of
             [sh] => pure (Partition [{ role := ShardSingle, releases := helpers } sh])
             _ => pure (Partition result))
