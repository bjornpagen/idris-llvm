-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Deterministic size-balanced LPT (Longest Processing Time) partitioning of a
||| `UIRModule` into sharded LLVM Codegen Units (`--cgu=N`) in flat `Linear.ST`.
|||
||| Entry functions and `OpMemoDelay` (CAF / checked live-memo) owners are pinned
||| to CGU 0 so checked exit teardown (`__idris_release_cells`) and shared sum
||| release helpers remain single-owner with zero cross-CGU global state.
module UOp.Emit.LLVM.Shard

import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Linear.ST
import UOp.Arena
import UOp.Op
import UOp.Pass.Layout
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

||| Cost metric for LPT bin-packing: nodes + 4 * regions + 1.
public export
fnWeight : FnGraph -> Nat
fnWeight fg = length fg.nodes + length fg.regions * 4 + 1

||| Estimated LLVM IR weight of CGU 0's shared sum release / SCC helpers so LPT
||| accounts for CGU 0's helper load before placing unpinned functions.
sumRootWeight : List (Nat, List (List Ty)) -> Nat
sumRootWeight [] = 0
sumRootWeight ((_, ctors) :: rest) =
  let payloadCtors = length (filter (not . isNil) ctors)
      w = if payloadCtors == 0 then 0 else payloadCtors * 8 + 12
  in w + sumRootWeight rest

||| Default auto-sharding rule:
||| - `< 32` functions -> 1 CGU (zero sharding overhead on tiny modules)
||| - otherwise `min 8 (max 2 (fnCount `div` 24))`
public export
autoCguCount : Nat -> Nat
autoCguCount fnCount =
  if fnCount < 32 then 1
  else min 8 (max 2 (divNatNZ fnCount 24 ItIsSucc))

||| Resolve requested `CguPolicy` against module function count (`>= 1`).
public export
resolveCguCount : CguPolicy -> Nat -> Nat
resolveCguCount _              Z       = 1
resolveCguCount CguAuto        fnCount = autoCguCount fnCount
resolveCguCount (CguFixed req) fnCount =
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

public export
record CguShard where
  constructor MkCguShard
  shardIdx      : Nat
  role          : ShardRole
  fnEntries     : List (Nat, FnGraph)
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

lptOrder : (Nat, Nat, FnGraph) -> (Nat, Nat, FnGraph) -> Bool
lptOrder (w1, i1, _) (w2, i2, _) = w1 > w2 || (w1 == w2 && i1 >= i2)

ascIdxOrder : (Nat, FnGraph) -> (Nat, FnGraph) -> Bool
ascIdxOrder (i1, _) (i2, _) = i1 <= i2

collectExternalCallees : STArray s nFns Nat -> StrMap Nat -> STBitSet s -> Nat -> List (Nat, FnGraph) -> ST s (List Nat)
collectExternalCallees fnOwner nameToIdx seen myShard entries = do
  clearAllST seen
  forEachST entries (\(_, fg) =>
    forEachST fg.nodes (\nd =>
      whenST (nd.op == OpCall || nd.op == OpTailCall) $
        case nd.arg of
          ArgCall cIdx cNm =>
            let mTarget = if cNm /= "" then smLookup cNm nameToIdx else Just cIdx
            in whenJustST mTarget (\tIdx => do
                 mOwn <- readSTArrayNat fnOwner tIdx
                 whenST (mOwn /= Just myShard) (setBitST seen tIdx))
          _ => pure ()))
  out <- newSTVec 16
  forEachBitST seen (\idx => do _ <- pushSTVec out idx; pure ())
  toListSTVec out

-- 4. Deterministic LPT Partitioning in Flat Linear.ST

||| Partition `uir` into `1..K` deterministic size-balanced CGU shards.
||| Empty leaf shards are eliminated by construction so every shard in the plan
||| is non-empty (except for an empty 0-function module, which yields 1 `ShardSingle`).
public export
partitionModule : UIRModule -> CguPolicy -> Bool -> ShardPlan
partitionModule uir policy forceSingle =
  let nFns = length uir.fns
      reqK = if forceSingle then 1 else resolveCguCount policy nFns
  in if reqK <= 1
       then
         let indexed = zipFnIdx 0 uir.fns
             totW    = foldl (\acc, (_, f) => acc + fnWeight f) 0 indexed
         in MkShardPlan 1 [MkCguShard 0 ShardSingle indexed totW []]
       else
         runST (\s => do
           bucketLoad <- newSTArray {s} reqK (the Nat 0)
           writeSTArrayNat bucketLoad 0 (sumRootWeight uir.sums)
           emptyVec   <- newSTVec {s} {a = (Nat, FnGraph)} 4
           bucketFns  <- newSTArray {s} reqK emptyVec
           forRangeST 0 reqK (\b => do
             v <- newSTVec {s} 16
             writeSTArrayNat bucketFns b v)
           fnOwner    <- newSTArray {s} nFns (the Nat 0)
           nameIdxRef <- newSTRef (the (StrMap Nat) smEmpty)
           unpinned   <- newSTVec {s} nFns
           idxRef     <- newSTRef (the Nat 0)
           forEachST uir.fns (\fg => do
             i <- readSTRef idxRef
             writeSTRef idxRef (S i)
             modifySTRef nameIdxRef (smInsert fg.fnName i)
             let w = fnWeight fg
             ifST (isPinnedToRootCgu uir.entryName fg)
               (do mv <- readSTArrayNat bucketFns 0
                   whenJustST mv (\v => do _ <- pushSTVec v (i, fg); pure ())
                   modifySTArrayNat bucketLoad 0 (+ w)
                   writeSTArrayNat fnOwner i 0)
               (do _ <- pushSTVec unpinned (w, i, fg)
                   pure ()))
           unpinnedList <- toListSTVec unpinned
           let sorted = mergeSortBy lptOrder unpinnedList
           forEachST sorted (\(w, i, fg) => do
             -- Find lightest bucket; strict `<` breaks ties by lowest bucket index.
             load0 <- fromMaybe 0 <$> readSTArrayNat bucketLoad 0
             (bestB, _) <- foldRangeST 1 reqK (the Nat 0, load0) (\(bb, bl), b => do
               lb <- fromMaybe 0 <$> readSTArrayNat bucketLoad b
               pure (if lb < bl then (b, lb) else (bb, bl)))
             mv <- readSTArrayNat bucketFns bestB
             whenJustST mv (\v => do _ <- pushSTVec v (i, fg); pure ())
             modifySTArrayNat bucketLoad bestB (+ w)
             writeSTArrayNat fnOwner i bestB)
           -- Compact out any empty leaf buckets so empty CGUs are unrepresentable.
           liveBuckets <- newSTVec {s} reqK
           forRangeST 0 reqK (\b => do
             mv <- readSTArrayNat bucketFns b
             es <- case mv of
                     Just v  => toListSTVec v
                     Nothing => pure []
             whenST (b == 0 || not (isNil es)) $ do
               lb <- fromMaybe 0 <$> readSTArrayNat bucketLoad b
               let sortedEs = mergeSortBy ascIdxOrder es
               _ <- pushSTVec liveBuckets (sortedEs, lb)
               pure ())
           actualK <- lenSTVec liveBuckets
           ifST (actualK <= 1)
             (do let indexed = zipFnIdx 0 uir.fns
                     totW    = foldl (\acc, (_, f) => acc + fnWeight f) 0 indexed
                 pure (MkShardPlan 1 [MkCguShard 0 ShardSingle indexed totW []]))
             (do -- Re-index `fnOwner` to compacted shard indices [0, actualK).
                 forRangeST 0 actualK (\sid => do
                   mb <- readSTVec liveBuckets sid
                   whenJustST mb (\(es, _) =>
                     forEachST es (\(fnIdx, _) => writeSTArrayNat fnOwner fnIdx sid)))
                 nameIdx <- readSTRef nameIdxRef
                 seen    <- newSTBitSet {s} nFns
                 shardsV <- newSTVec {s} actualK
                 forRangeST 0 actualK (\sid => do
                   mb <- readSTVec liveBuckets sid
                   whenJustST mb (\(es, wt) => do
                     exts <- collectExternalCallees fnOwner nameIdx seen sid es
                     let role = if sid == 0 then ShardMultiRoot else ShardMultiLeaf
                     _ <- pushSTVec shardsV (MkCguShard sid role es wt exts)
                     pure ()))
                 shardsList <- toListSTVec shardsV
                 pure (MkShardPlan actualK shardsList)))
