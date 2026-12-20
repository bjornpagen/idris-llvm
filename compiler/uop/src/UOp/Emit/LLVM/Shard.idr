-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Deterministic size-balanced LPT (Longest Processing Time) partitioning of a
||| `UIRModule` into sharded LLVM Codegen Units (`--cgu=N`) in flat `Linear.ST`.
|||
||| The entry unit owns all static cells. Each release component moves
||| as a unit so internal tail calls never cross codegen units.
module UOp.Emit.LLVM.Shard

import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import public Concurrent.Process
import Concurrent.Partition
import Linear.ST
import UOp.Arena
import UOp.Emit.LLVM.Release
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.Ordered
import UOp.Pass.Pipeline
import UOp.Types

%hide Prelude.(>>)
%default total

-- 1. Closed CGU Policy and Shard Role ADTs (illegal states unrepresentable)

||| Codegen-unit sharding policy parsed once at the CLI boundary.
||| Eliminates the ambiguous `0 = auto` sentinel downstream.
public export
data CguPolicy
  = CguAuto
  | CguFixed Nat

public export
Eq CguPolicy where
  CguAuto    == CguAuto    = True
  CguFixed a == CguFixed b = a == b
  _          == _          = False

public export
Show CguPolicy where
  show CguAuto      = "auto"
  show (CguFixed n) = show n

parseDecNatLocal : String -> Maybe Nat
parseDecNatLocal s =
  case unpack (trim s) of
    [] => Nothing
    cs => go 0 cs
  where
    go : Nat -> List Char -> Maybe Nat
    go acc [] = Just acc
    go acc (c :: rest) =
      if c >= '0' && c <= '9'
        then go (acc * 10 + cast (ord c - ord '0')) rest
        else Nothing

||| Parse `--cgu` argument: `"auto"` or `"0"` -> `CguAuto`; positive integer -> `CguFixed n`.
public export
parseCguPolicy : String -> Either String CguPolicy
parseCguPolicy raw =
  let t = trim raw
  in if t == "auto" || t == "0" then Right CguAuto
     else case parseDecNatLocal t of
       Just n => if n >= 1 then Right (CguFixed n)
                 else Left ("invalid --cgu value: " ++ raw)
       Nothing => Left ("invalid --cgu value: " ++ raw ++ " (expected auto, 0, or positive integer)")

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

-- 2. Codegen unit count

||| Keep small modules in a single CGU so `musttail` and cross-function calls
||| inline cleanly without cross-CGU barriers. Large modules still fan out up
||| to the available processor grant.
public export
autoCguCount : CpuGrant -> Nat -> Nat
autoCguCount grant fnCount =
  if fnCount < 160 then 1
  else min (processors grant) (max 2 (divNatNZ fnCount 128 ItIsSucc))

||| Resolve requested `CguPolicy` against module function count (`>= 1`).
public export
resolveCguCount : CpuGrant -> CguPolicy -> Nat -> Nat
resolveCguCount _ _              Z       = 1
resolveCguCount g CguAuto        fnCount = autoCguCount g fnCount
resolveCguCount _ (CguFixed req) fnCount =
  if req <= 1 then 1 else min req fnCount

-- 3. Shard Plan & Total O(N log N) Bottom-Up Merge Sort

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

-- Sorting changes the order of jobs, never the function table they index.
data ShardJob : (0 n : Nat) -> Type where
  EmitFn : (i, weight : Nat) -> (0 slot : LT i n) -> ShardJob n
  EmitReleases : ReleaseGroup -> ShardJob n

public export
record CguShard where
  constructor MkCguShard
  shardIdx      : Nat
  role          : ShardRole
  fnEntries     : List (Nat, FnGraph)
  releases      : List ReleaseGroup
  externCallees : List Nat

-- Preserve the same admitted workers from pinning to emission.
export
data ShardPlan : (0 m : UIRModule) -> (0 lays : LayoutTable) -> Type where
  Partition : Dispatch m lays -> List CguShard -> ShardPlan m lays

export
codeUnits : ShardPlan m lays -> List CguShard
codeUnits (Partition _ units) = units

export
planJobs : ShardPlan m lays -> Dispatch m lays
planJobs (Partition jobs _) = jobs

mergeBy : (a -> a -> Bool) -> List a -> List a -> List a
mergeBy _   []        ys        = ys
mergeBy _   xs        []        = xs
mergeBy leq (x :: xs) (y :: ys) =
  if leq x y then x :: mergeBy leq xs (y :: ys)
  else y :: mergeBy leq (x :: xs) ys

mergePairs : (a -> a -> Bool) -> List (List a) -> List (List a)
mergePairs leq (a :: b :: rest) = mergeBy leq a b :: mergePairs leq rest
mergePairs _   xs               = xs

mergeSortBy : (a -> a -> Bool) -> List a -> List a
mergeSortBy _   [] = []
mergeSortBy leq xs = go xs (map (\x => [x]) xs)
  where
    go : List a -> List (List a) -> List a
    go _        []       = []
    go _        [r]      = r
    go []       (r :: _) = r
    go (_ :: f) runs     = go f (mergePairs leq runs)

zipFnIdx : Nat -> List FnGraph -> List (Nat, FnGraph)
zipFnIdx _ []        = []
zipFnIdx i (f :: fs) = (i, f) :: zipFnIdx (S i) fs

-- At equal cost later functions go first, then release groups in input order.
lptOrder : ShardJob n -> ShardJob n -> Bool
lptOrder (EmitFn i w _) (EmitFn j v _) = w > v || (w == v && i >= j)
lptOrder (EmitFn _ w _) (EmitReleases g) = w >= g.weight
lptOrder (EmitReleases g) (EmitFn _ v _) = g.weight > v
lptOrder (EmitReleases g) (EmitReleases h) = g.weight >= h.weight

-- Each bracket spans consecutive buckets. Store only the loser at a fork.
-- The erased comparison fixes the winning path, including leftmost ties.
record Bucket where
  constructor UnitLoad
  slot, work : Nat
  defs : List ReleaseGroup

data Bracket : (0 winner : Bucket) -> Type where
  Sole : Bracket b
  Earlier : Bracket l -> (r : Bucket) -> Bracket r ->
            (0 order : (l.work <= r.work) = True) -> Bracket l
  Later : (l : Bucket) -> Bracket l -> Bracket r ->
          (0 order : (l.work <= r.work) = False) -> Bracket r

record Race where
  constructor Leader
  winner : Bucket
  path : Bracket winner

compete : Race -> Race -> Race
compete (Leader l ls) (Leader r rs) with (l.work <= r.work) proof order
  _ | True = Leader l (Earlier ls r rs order)
  _ | False = Leader r (Later l ls rs order)

-- The low powers of two are the ranges closest to zero. Combining
-- equal-size neighbours makes each assignment logarithmic in fanout.
carry : Race -> List (Maybe Race) -> List (Maybe Race)
carry t [] = [Just t]
carry t (Nothing :: ts) = Just t :: ts
carry t (Just r :: ts) = Nothing :: carry (compete t r) ts

ready : Bucket -> Nat -> List (Maybe Race) -> Race
ready root Z ts = foldl (\t,r => maybe t (compete t) r) (Leader root Sole) ts
ready root (S n) ts = ready root n (carry (Leader (UnitLoad (S n) 0 []) Sole) ts)

charge : ShardJob n -> (b : Bucket) -> Bracket b -> Race
charge (EmitFn _ w _) (UnitLoad i n ds) Sole = Leader (UnitLoad i (n + w) ds) Sole
charge (EmitReleases g) (UnitLoad i n ds) Sole = Leader (UnitLoad i (n + g.weight) (g :: ds)) Sole
charge job b (Earlier l r rs _) = compete (charge job b l) (Leader r rs)
charge job b (Later l ls r _) = compete (Leader l ls) (charge job b r)

assign : STArray s n Nat -> Race -> List (ShardJob n) -> ST s Race
assign _ t [] = pure t
assign owners (Leader b path) (job :: js) = do
  case job of
    EmitFn i _ slot => writeSTArray owners i b.slot {ok = slot}
    EmitReleases _ => pure ()
  assign owners (charge job b path) js

buckets : (b : Bucket) -> Bracket b -> List Bucket -> List Bucket
buckets b Sole rest = b :: rest
buckets b (Earlier l r rs _) rest = buckets b l (buckets r rs rest)
buckets b (Later l ls r _) rest = buckets l ls (buckets b r rest)

0 finalSlot : (i : Nat) -> (gs : List FnGraph) -> endAt i gs = i + length gs
finalSlot i [] = sym (plusZeroRightNeutral i)
finalSlot i (_ :: gs) = trans (finalSlot (S i) gs) (plusSuccRightSucc i (length gs))

0 inTable : (i : Nat) -> (gs : List FnGraph) -> endAt (S i) gs = n -> LT i n
inTable i gs full = replace {p = LTE (S i)} full (through (S i) gs)

-- Price each function where its ordinal is known. A CAF pins the whole
-- definition to the entry unit, so only the length of the suffix matters.
-- Under a loaded profile, hot functions also co-locate into shard 0 so LLVM
-- optimizes hot caller/callee pairs intra-CGU and lays hot code contiguously.
enqueue : ProfileHints -> STVec s (ShardJob n) -> String -> List Nat -> Nat ->
          (i : Nat) -> (gs : List FnGraph) -> (0 full : endAt i gs = n) -> ST s Nat
enqueue _ _ _ _ pinned _ [] _ = pure pinned
enqueue prof jobs entry roots pinned i (g :: gs) full = do
  let w = S (4 * length g.regions)
  next <- ifST ((entry /= "" && g.fnName == entry) || elem i roots || fnHotness prof g.fnName == HotHint)
               (pure (pinned + w + length g.nodes)) (offer w g.nodes)
  enqueue prof jobs entry roots next (S i) gs full
  where
    offer : Nat -> List UOpNode -> ST s Nat
    offer weight [] = do
      _ <- pushSTVec jobs (EmitFn i weight (inTable i gs full))
      pure pinned
    offer weight (x :: xs) = case x.instr of
      InstAlloc AllocCaf => pure (pinned + S weight + length xs)
      _ => offer (S weight) xs

-- Graph transforms keep call names but can move a definition to a new
-- ordinal. Resolve that ordinal and its owner together at the scatter
-- which establishes source order inside each bucket.
record Location where
  constructor Placed
  ordinal, owner : Nat

scatter : STArray s n Nat -> STArray s k (List (Nat, FnGraph)) ->
          (i : Nat) -> (gs : List FnGraph) -> (0 full : endAt i gs = n) ->
          StrMap Location -> ST s (StrMap Location)
scatter _ _ _ [] _ names = pure names
scatter owners rows i (g :: gs) full names = do
  b <- readSTArray owners i {ok = inTable i gs full}
  modifySTArrayNat rows b ((i,g) ::)
  scatter owners rows (S i) gs full (smInsert g.fnName (Placed i b) names)

collectExternalCallees : StrMap Location -> STBitSet s -> Nat -> List (Nat, FnGraph) -> ST s (List Nat)
collectExternalCallees names seen myShard entries = do
  clearAllST seen
  forEachST entries (\(_, fg) => calls fg.nodes)
  out <- newSTVec 16
  forEachBitST seen (\idx => do _ <- pushSTVec out idx; pure ())
  toListSTVec out
  where
    use : String -> ST s ()
    use nm = whenJustST (smLookup nm names) (\loc =>
      whenST (loc.owner /= myShard) (setBitST seen loc.ordinal))

    calls : List UOpNode -> ST s ()
    calls [] = pure ()
    calls (nd :: ns) = case nd.instr of
      InstCall nm => do use nm; calls ns
      InstTailCall nm => do use nm; calls ns
      _ => calls ns

-- 4. Deterministic LPT Partitioning in Flat Linear.ST

export
singleUnit : UIRModule -> List ReleaseGroup -> CguShard
singleUnit uir helpers = MkCguShard 0 ShardSingle (zipFnIdx 0 uir.fns) helpers []

||| Empty leaf shards are eliminated by construction so every shard in the plan
||| is non-empty (except for an empty 0-function module, which yields 1 `ShardSingle`).
public export
partitionModuleWithProfile : ProfileHints -> (uir : UIRModule) -> (0 lays : LayoutTable) -> List ReleaseGroup ->
                             Dispatch uir lays -> CpuGrant -> CguPolicy -> Bool -> ShardPlan uir lays
partitionModuleWithProfile prof uir lays helpers jobs grant policy forceSingle with (length uir.fns) proof count
 _ | nFns =
  let roots = concatMap (\job => let abi = workerABI job in [abi.mapId, abi.workerId]) (workers jobs)
      reqK = if forceSingle then 1 else resolveCguCount grant policy nFns
  in if reqK <= 1
       then Partition jobs [singleUnit uir helpers]
       else
         runST (\s => do
           bucketFns <- newSTArray {s} reqK (the (List (Nat, FnGraph)) [])
           fnOwner <- newSTArray {s} nFns (the Nat 0)
           unpinned <- newSTVec {s} {a = ShardJob nFns} nFns
           forEachST helpers (\g => do _ <- pushSTVec unpinned (EmitReleases g); pure ())
           pinned <- enqueue prof unpinned uir.entryName roots 0 0 uir.fns (trans (finalSlot 0 uir.fns) count)
           tasks <- toListSTVec unpinned
           Leader winner path <- assign fnOwner (ready (UnitLoad 0 pinned []) (pred reqK) []) (mergeSortBy lptOrder tasks)
           names <- scatter fnOwner bucketFns 0 uir.fns (trans (finalSlot 0 uir.fns) count) smEmpty
           seen <- newSTBitSet {s} nFns
           units <- newSTVec {s} reqK
           forEachST (buckets winner path []) (\b => do
             gs <- fromMaybe [] <$> readSTArrayNat bucketFns b.slot
             whenST (b.slot == 0 || not (isNil gs && isNil b.defs)) $ do
               let es = reverse gs
                   role = if b.slot == 0 then ShardMultiRoot else ShardMultiLeaf
               calls <- collectExternalCallees names seen b.slot es
               sid <- lenSTVec units
               _ <- pushSTVec units (MkCguShard sid role es b.defs calls)
               pure ())
           result <- toListSTVec units
           case result of
             [sh] => pure (Partition jobs [{ role := ShardSingle, releases := helpers } sh])
             _ => pure (Partition jobs result))

public export
partitionModule : (uir : UIRModule) -> (0 lays : LayoutTable) -> List ReleaseGroup ->
                  Dispatch uir lays -> CpuGrant -> CguPolicy -> Bool -> ShardPlan uir lays
partitionModule = partitionModuleWithProfile emptyProfileHints
