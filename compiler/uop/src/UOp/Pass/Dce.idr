-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Effect-gated `STWorklist` (`VisitOnce`) reachability DCE and O(1) dense compaction.
module UOp.Pass.Dce

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Pass.InlineGraph
import UOp.Pass.RewritePure
import UOp.Pass.STTables
import UOp.Props
import UOp.Types

%hide Prelude.(>>)
%default total

data Answers = Missing | Known Bool Bool
public export data Questions = Discard | ShareAndDiscard

export
data CallPermissions : (0 queries : Questions) -> Type where
  DiscardOnly : FnFacts Bool -> CallPermissions Discard
  Snapshot : FnFacts Answers -> CallPermissions ShareAndDiscard

noCallPermissions : CallPermissions Discard
noCallPermissions = DiscardOnly (factsFrom False emptyBound [])

canDiscard : CallPermissions q -> FnId -> Bool
canDiscard (DiscardOnly t) fn = factAt t fn
canDiscard (Snapshot t) fn = case factAt t fn of
  Known _ d => d
  Missing => False

export
canShare : CallPermissions ShareAndDiscard -> FnId -> Bool
canShare (Snapshot t) fn = case factAt t fn of
  Known c _ => c
  Missing => False

-- `InstLoad` stays live because out-of-bounds load can fault (Bug #7a).
public export
isMustKeepStmt : CallPermissions q -> Instruction -> Bool
isMustKeepStmt permit ins = case ins of
  InstCall fn => not (canDiscard permit fn)
  InstLoad => True
  _ => isEffectfulInstr ins

public export
0 loadAlwaysKept : (permit : CallPermissions q) -> isMustKeepStmt permit InstLoad = True
loadAlwaysKept _ = Refl

public export
0 applyAlwaysKept : (permit : CallPermissions q) -> isMustKeepStmt permit InstApply = True
applyAlwaysKept _ = Refl

public export
0 barrierAlwaysKept : (permit : CallPermissions q) -> (sc : Sync) -> isMustKeepStmt permit (InstSync sc) = True
barrierAlwaysKept _ _ = Refl

scanBody : Lazy Bool -> Bool -> List UOpNode -> Bool
scanBody acyclic jumped [] = not jumped || acyclic
scanBody acyclic jumped (n :: ns) =
  not (isMustKeepStmt noCallPermissions n.instr) &&
  (case n.instr of
     InstField _ _ _ => False
     InstLoad => False
     _ => True) &&
  scanBody acyclic (jumped || n.op == OpJump) ns

export
callPermissions : UIRModule -> CallPermissions Discard
callPermissions m =
  DiscardOnly (factsFrom False m.nextFn (map (\f => (f.fnId, scanBody (acyclicTransfers f) False f.nodes)) m.fns))

export
isPureAllocatingBuiltin : BuiltinSym -> Bool
isPureAllocatingBuiltin b = elem b
  [ SymBigAdd, SymBigSub, SymBigMul, SymBigNeg, SymBigAnd, SymBigOr, SymBigXor
  , SymBigShl, SymBigShr, SymBigPred, SymNatFromBig, SymBigFromIntS, SymBigFromIntU
  , SymBigFromDouble, SymBigFromStr, SymStrTail, SymStrReverse, SymStrSubstr, SymStrDropBytes ]

-- Forbid sharing `TSum`-returning or uniqueness/alloc/linear-capture fns (Bug #7b).
export
rewritePermissions : UIRModule -> CallPermissions ShareAndDiscard
rewritePermissions m = runST (\s => do
  bodies <- indexFnsST {s} m
  edges <- callEdgesST m
  pures <- newSTBitSet m.nextFn
  forEachST !(callComponentsST edges) (\comp => case comp of
    [fn] => whenJustST !(lookupNatMap bodies fn) (\fg =>
      let nonSumRet = case fg.retTy of
            TSum _ => False
            _ => True
          noUniqOp = not (anyList (\nd => elem nd.op [OpReset, OpReuse, OpIsUnique, OpAlloc]) fg.nodes)
          noLinArg = allList (allList (\a => classifyCapture (a.argTy, a.argMode) /= LinearCap) . (.args)) fg.regions
      in whenST (not (isStrictlyLinearTy fg.retTy) && nonSumRet && noUniqOp && noLinArg) $ do
        ok <- allListST (\nd => case nd.instr of
          InstConst _ => pure True
          InstWhere => pure True
          InstTag => pure True
          InstField _ _ _ => pure True
          InstCon _ _ FreshCell => pure True
          InstReturn => pure True
          InstSwitch _ _ => pure True
          InstJump _ => pure True
          InstAlu op => pure (not (aluRequiresNonZero op))
          InstCast op => pure (not (castNeedsFinite op))
          InstExtCall (BuiltinCall bs) => pure (isPureExtNode nd || isPureAllocatingBuiltin bs)
          InstCall c => testBitST pures c
          InstTailCall c => testBitST pures c
          _ => pure False) fg.nodes
        whenST (ok && acyclicTransfers fg) (setBitST pures fn))
    _ => pure ())
  rows <- mapListST (\f => do
    sh <- testBitST pures f.fnId
    pure (f.fnId, Known sh (scanBody (sh || acyclicTransfers f) False f.nodes))) m.fns
  pure (Snapshot (factsFrom Missing m.nextFn rows)))

pushIfInTbl : Key k => STMap k s a -> STWorklist k s VisitOnce -> k -> ST s ()
pushIfInTbl tbl wl k = whenST !(containsNatMap tbl k) (ignore (pushWorklist wl k))

public export
record CompactedMap (a : Type) where
  constructor MkCompactedMap
  compacted : FnGraph
  carried   : SM.SortedMap UOpId a

dceAndCompactWith : Maybe (SM.SortedMap UOpId a) -> CallPermissions q -> FnGraph -> (FnGraph, Nat, SM.SortedMap UOpId a)
dceAndCompactWith mCarry permit fg =
  let defs = definitionsOf fg
      nodeIds = idExtent defId defs emptyBound
      regionIds = idExtent (.rgnId) fg.regions (widen emptyBound fg.root)
      nCap = nodeIds.extent
      rCap = regionIds.extent
  in runST (\s => do
    nodeTbl <- newSTNatMap {s} nCap
    rgnTbl <- newSTNatMap rCap
    forEachST defs (\d => insertNatMap nodeTbl (defId d) d)
    forEachST fg.regions (\rn => insertNatMap rgnTbl rn.rgnId rn)
    nodeWL <- newVisitWorklist nCap
    rgnWL <- newVisitWorklist rCap
    pushIfInTbl rgnTbl rgnWL fg.root
    whileFuelST (S (nCap.size + rCap.size)) $ do
      Just r <- popVisitOnce rgnWL | Nothing => do
        Just u <- popVisitOnce nodeWL | Nothing => pure False
        Just (Result nd) <- lookupNatMap nodeTbl u | _ => pure True
        forEachST nd.src (pushIfInTbl nodeTbl nodeWL)
        forEachST (nodeRefRegions nd) (pushIfInTbl rgnTbl rgnWL)
        pure True
      Just rn <- lookupNatMap rgnTbl r | Nothing => pure True
      forEachST rn.args (pushIfInTbl nodeTbl nodeWL . argId)
      pushIfInTbl nodeTbl nodeWL rn.term
      forEachST rn.stmts (\sid => whenJustST !(lookupNatMap nodeTbl sid) (\case
        Result nd => whenST (isMustKeepStmt permit nd.instr) (ignore (pushWorklist nodeWL sid))
        _ => pure ()))
      pure True
    liveN <- sealVisited nodeWL
    liveR <- sealVisited rgnWL
    nodes <- rankLive defId defs nodeIds (memberVisited liveN . defId)
    regions <- rankLive (.rgnId) fg.regions regionIds (memberVisited liveR . rgnId)
    out <- packGraphST fg nodes regions (\rn => do
      kept <- expandStmtsST (\u => map (\y => if y then [u] else []) (memberVisited liveN u)) rn
      map (\ds => { decls := ds } kept) (filterListST (memberVisited liveR . snd) kept.decls))
    case out of
      Left _ => pure (fg, 0, fromMaybe SM.empty mCarry)
      Right packed => do
        carried' <- case mCarry of
          Nothing => pure SM.empty
          Just srcMap =>
            foldListST (\acc, (oldId, val) => do
              Just newId <- relocate nodes.ranks oldId | Nothing => pure acc
              pure (SM.insert newId val acc)) SM.empty (SM.toList srcMap)
        pure (packed, minus (length defs) nodes.count, carried'))

export
dceAndCompact : CallPermissions q -> FnGraph -> (FnGraph, Nat)
dceAndCompact permit fg =
  let (packed, removed, _) = dceAndCompactWith {a = ()} Nothing permit fg
  in (packed, removed)

export
compactInline : FnGraph -> FnGraph
compactInline = fst . dceAndCompact noCallPermissions

export
compactInlineMap : SM.SortedMap UOpId a -> FnGraph -> CompactedMap a
compactInlineMap carry fg =
  let (packed, _, carried') = dceAndCompactWith (Just carry) noCallPermissions fg
  in MkCompactedMap packed carried'
