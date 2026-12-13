-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Deterministic size-balanced LPT (Longest Processing Time) partitioning of a
||| `UIRModule` into sharded LLVM Codegen Units (`--cgu=N`) in flat `Linear.ST`.
|||
||| Entry functions and `OpMemoDelay` (CAF / checked live-memo) owners are pinned
||| to CGU 0 with the checked live-memo list. A release component moves as a
||| unit, so its internal tail calls never cross codegen units.
module UOp.Emit.LLVM.Shard

import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Linear.ST
import UOp.Arena
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.Ordered
import UOp.Types
import UOp.Wire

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

-- 2. Function Weight, Auto-Sharding Policy, and Root-Pinning Predicate

-- A delay owns two extra functions. The evaluator's body is already
-- a region, but its return block and the five drop blocks are implicit.
-- A force introduces cached, evaluation, recursive-force and join blocks.
public export
fnWeight : FnGraph -> Nat
fnWeight fg = foldl charge (1 + 4 * length fg.regions) fg.nodes
  where
    charge : Nat -> UOpNode -> Nat
    charge w nd = case nd.instr of
      InstMemoDelay _ _ => w + 1 + 2 + 6 * 4
      InstMemoForce _ _ => w + 1 + 4 * 4
      _ => S w

||| The supervisor yields to its children when it lends the entire grant.
||| At least the calling processor is present, even under a fractional quota.
public export
data CpuGrant = PrimaryPlus Nat

public export
processors : CpuGrant -> Nat
processors (PrimaryPlus n) = S n

||| Keep tiny modules together. The number of available processors limits
||| automatic fanout. An explicit unit plan can outnumber processors.
public export
autoCguCount : CpuGrant -> Nat -> Nat
autoCguCount grant fnCount =
  if fnCount < 32 then 1
  else min (processors grant) (max 2 (divNatNZ fnCount 24 ItIsSucc))

||| Resolve requested `CguPolicy` against module function count (`>= 1`).
public export
resolveCguCount : CpuGrant -> CguPolicy -> Nat -> Nat
resolveCguCount _ _              Z       = 1
resolveCguCount g CguAuto        fnCount = autoCguCount g fnCount
resolveCguCount _ (CguFixed req) fnCount =
  if req <= 1 then 1 else min req fnCount

||| Functions pinned to CGU 0:
||| - module entry function (called directly by `@__idris_body` in CGU 0)
||| - any function emitting `OpMemoDelay` (owns CAF globals and checked `@__idris_live_memos`)
public export
isPinnedToRootCgu : String -> FnGraph -> Bool
isPinnedToRootCgu entryName fg =
     (entryName /= "" && fg.fnName == entryName)
  || any (\nd => nd.op == OpMemoDelay) fg.nodes

-- 3. Shard Plan & Total O(N log N) Bottom-Up Merge Sort

||| An indivisible set of release helpers. A step group uses local tail calls.
public export
record ReleaseGroup where
  constructor MkReleaseGroup
  stepGroup : Maybe Nat
  members   : List SumLayoutInfo
  weight    : Nat
  needsMemoHead : Bool

data ShardJob = EmitFn Nat FnGraph | EmitReleases ReleaseGroup

public export
record CguShard where
  constructor MkCguShard
  shardIdx      : Nat
  role          : ShardRole
  fnEntries     : List (Nat, FnGraph)
  releases      : List ReleaseGroup
  totalWeight   : Nat
  externCallees : List Nat

public export
record ShardPlan where
  constructor MkShardPlan
  cguCount : Nat
  shards   : List CguShard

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

lptOrder : (Nat, Nat, ShardJob) -> (Nat, Nat, ShardJob) -> Bool
lptOrder (w1, i1, _) (w2, i2, _) = w1 > w2 || (w1 == w2 && i1 >= i2)

ascIdxOrder : (Nat, FnGraph) -> (Nat, FnGraph) -> Bool
ascIdxOrder (i1, _) (i2, _) = i1 <= i2

collectExternalCallees : STArray s nFns Nat -> StrMap Nat -> STBitSet s -> Nat -> List (Nat, FnGraph) -> ST s (List Nat)
collectExternalCallees fnOwner nameToIdx seen myShard entries = do
  clearAllST seen
  forEachST entries (\(_, fg) =>
    forEachST fg.nodes (\nd => case nd.arg of
      ArgCall _ nm => whenJustST (smLookup nm nameToIdx) (\idx => do
        owner <- readSTArrayNat fnOwner idx
        whenST (owner /= Just myShard) (setBitST seen idx))
      _ => pure ()))
  out <- newSTVec 16
  forEachBitST seen (\idx => do _ <- pushSTVec out idx; pure ())
  toListSTVec out

-- 4. Deterministic LPT Partitioning in Flat Linear.ST

||| Partition `uir` into `1..K` deterministic size-balanced CGU shards.
oneShard : UIRModule -> List ReleaseGroup -> ShardPlan
oneShard uir helpers =
  let tot = foldl (\w, f => w + fnWeight f) 0 uir.fns
          + foldl (\w, g => w + g.weight) 0 helpers
  in MkShardPlan 1 [MkCguShard 0 ShardSingle (zipFnIdx 0 uir.fns) helpers tot []]

||| Empty leaf shards are eliminated by construction so every shard in the plan
||| is non-empty (except for an empty 0-function module, which yields 1 `ShardSingle`).
public export
partitionModule : UIRModule -> List ReleaseGroup -> List OrderedJob -> CpuGrant -> CguPolicy -> Bool -> ShardPlan
partitionModule uir helpers jobs grant policy forceSingle =
  let nFns = length uir.fns
      roots = concatMap (\job => let abi = workerABI job in [abi.mapId, abi.workerId]) jobs
      reqK = if forceSingle then 1 else resolveCguCount grant policy nFns
  in if reqK <= 1
       then oneShard uir helpers
       else
         runST (\s => do
           bucketLoad <- newSTArray {s} reqK (the Nat 0)
           bucketFns  <- newSTArray {s} reqK (the (List (Nat, FnGraph)) [])
           bucketDefs <- newSTArray {s} reqK (the (List ReleaseGroup) [])
           fnOwner    <- newSTArray {s} nFns (the Nat 0)
           nameIdxRef <- newSTRef (the (StrMap Nat) smEmpty)
           unpinned   <- newSTVec {s} nFns
           forEachST helpers (\g =>
             ifST g.needsMemoHead
               (do modifySTArrayNat bucketLoad 0 (+ g.weight)
                   modifySTArrayNat bucketDefs 0 (g ::))
               (do _ <- pushSTVec unpinned (g.weight, 0, EmitReleases g); pure ()))
           idxRef     <- newSTRef (the Nat 0)
           forEachST uir.fns (\fg => do
             i <- readSTRef idxRef
             writeSTRef idxRef (S i)
             modifySTRef nameIdxRef (smInsert fg.fnName i)
             let w = fnWeight fg
             ifST (isPinnedToRootCgu uir.entryName fg || elem i roots)
               (do modifySTArrayNat bucketFns 0 ((i, fg) ::)
                   modifySTArrayNat bucketLoad 0 (+ w))
               (do _ <- pushSTVec unpinned (w, S i, EmitFn i fg); pure ()))
           unpinnedList <- toListSTVec unpinned
           let sorted = mergeSortBy lptOrder unpinnedList
           forEachST sorted (\(w, _, job) => do
             -- Find lightest bucket; strict `<` breaks ties by lowest bucket index.
             load0 <- fromMaybe 0 <$> readSTArrayNat bucketLoad 0
             (bestB, _) <- foldRangeST 1 reqK (the Nat 0, load0) (\(bb, bl), b => do
               lb <- fromMaybe 0 <$> readSTArrayNat bucketLoad b
               pure (if lb < bl then (b, lb) else (bb, bl)))
             case job of
               EmitFn i fg => modifySTArrayNat bucketFns bestB ((i, fg) ::)
               EmitReleases g => modifySTArrayNat bucketDefs bestB (g ::)
             modifySTArrayNat bucketLoad bestB (+ w))
           -- Compact out any empty leaf buckets so empty CGUs are unrepresentable.
           liveBuckets <- newSTVec {s} reqK
           forRangeST 0 reqK (\b => do
             es <- fromMaybe [] <$> readSTArrayNat bucketFns b
             defs <- fromMaybe [] <$> readSTArrayNat bucketDefs b
             whenST (b == 0 || not (isNil es && isNil defs)) $ do
               lb <- fromMaybe 0 <$> readSTArrayNat bucketLoad b
               let sortedEs = mergeSortBy ascIdxOrder es
               _ <- pushSTVec liveBuckets (sortedEs, defs, lb)
               pure ())
           actualK <- lenSTVec liveBuckets
           ifST (actualK <= 1)
             (pure (oneShard uir helpers))
             (do -- Re-index `fnOwner` to compacted shard indices [0, actualK).
                 forRangeST 0 actualK (\sid => do
                   mb <- readSTVec liveBuckets sid
                   whenJustST mb (\(es, _, _) =>
                     forEachST es (\(fnIdx, _) => writeSTArrayNat fnOwner fnIdx sid)))
                 nameIdx <- readSTRef nameIdxRef
                 seen    <- newSTBitSet {s} nFns
                 shardsV <- newSTVec {s} actualK
                 forRangeST 0 actualK (\sid => do
                   mb <- readSTVec liveBuckets sid
                   whenJustST mb (\(es, defs, wt) => do
                     exts <- collectExternalCallees fnOwner nameIdx seen sid es
                     let role = if sid == 0 then ShardMultiRoot else ShardMultiLeaf
                     _ <- pushSTVec shardsV (MkCguShard sid role es defs wt exts)
                     pure ()))
                 shardsList <- toListSTVec shardsV
                 pure (MkShardPlan actualK shardsList)))
