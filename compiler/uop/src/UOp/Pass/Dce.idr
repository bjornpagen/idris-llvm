-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Effect-gated closed two-frontier reachability DCE and O(1) dense compaction.
module UOp.Pass.Dce

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Inline.Graph
import UOp.Pass.Rewrite.Pure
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

export
samePermission : CallPermissions ShareAndDiscard -> CallPermissions ShareAndDiscard -> FnId -> Bool
samePermission (Snapshot a) (Snapshot b) fn = case (factAt a fn, factAt b fn) of
  (Known s1 d1, Known s2 d2) => s1 == s2 && d1 == d2
  _ => False

-- Delegates single instruction retention policy to `UOp.Props.instrMustKeep`
-- (keeps `InstLoad`, `InstApply`, `InstSync`, etc.).
public export
isMustKeepStmt : CallPermissions q -> Instruction -> Bool
isMustKeepStmt permit (InstCall fn) = not (canDiscard permit fn)
isMustKeepStmt _      ins           = instrMustKeep ins

public export
isMustKeepNode : CallPermissions q -> UOpNode -> Bool
isMustKeepNode permit nd = case nd.instr of
  InstCall fn => not (canDiscard permit fn)
  _           => nodeMustKeep nd

failing "Mismatch between"
  0 negEffectDropped : (p : CallPermissions q) -> (sc : Sync) -> (isMustKeepStmt p InstLoad, isMustKeepStmt p (InstSync sc)) = (False, False)
  negEffectDropped _ _ = Refl

failing "Mismatch between"
  0 negFinNarrowDropped : (permit : CallPermissions q) -> (nd : UOpNode) -> (b : Bits64) ->
                          (0 iEq : nd.instr = InstCast CastBitcast) ->
                          (0 tEq : nd.ty = TFin b) ->
                          isMustKeepNode permit nd = False
  negFinNarrowDropped _ _ _ iEq tEq = rewrite iEq in rewrite iEq in rewrite tEq in Refl

failing "Mismatch between"
  0 negFinNarrowDroppable : (nd : UOpNode) -> (b : Bits64) ->
                            (0 iEq : nd.instr = InstCast CastBitcast) ->
                            (0 tEq : nd.ty = TFin b) ->
                            nodeDroppable nd = True
  negFinNarrowDroppable _ _ iEq tEq = rewrite iEq in rewrite tEq in Refl

noLinArg : FnGraph -> Bool
noLinArg fg = allList (allList (\a => classifyCapture (a.argTy, a.argMode) /= LinearCap) . (.args)) fg.regions

scanBody : Lazy Bool -> Bool -> List UOpNode -> Bool
scanBody acyclic jumped [] = not jumped || acyclic
scanBody acyclic jumped (n :: ns) =
  not (isMustKeepNode noCallPermissions n) &&
  (case n.instr of
     InstField _ _ _ => False
     InstLoad => False
     InstArrayIndex => False
     InstIsUnique => False
     InstCon _ _ (OpenFields _ _) => False
     _ => True) &&
  scanBody acyclic (jumped || n.op == OpJump) ns

canDiscardFn : Lazy Bool -> FnGraph -> Bool
canDiscardFn acyclic fg = noLinArg fg && scanBody acyclic False fg.nodes

export
callPermissions : UIRModule -> CallPermissions Discard
callPermissions m =
  DiscardOnly (factsFrom False m.nextFn (map (\f => (f.fnId, canDiscardFn (acyclicTransfers f) f)) m.fns))

export
isPureAllocatingBuiltin : BuiltinSym -> Bool
isPureAllocatingBuiltin b = elem b
  [ SymBigAdd, SymBigSub, SymBigMul, SymBigNeg, SymBigAnd, SymBigOr, SymBigXor
  , SymBigShl, SymBigShr, SymBigPred, SymNatFromBig, SymBigFromIntS, SymBigFromIntU
  , SymBigFromDouble, SymBigFromStr, SymStrConcat, SymStrTail, SymStrReverse, SymStrSubstr, SymStrDropBytes ]

-- Sharing a returned cell would change the caller's uniqueness observations.
mutual
  shareableResult : Ty -> Bool
  shareableResult (TSum _) = False
  shareableResult (TMemo _) = False
  shareableResult (TProd fields) = shareableFields fields
  shareableResult t = not (isStrictlyLinearTy t)

  shareableFields : List Ty -> Bool
  shareableFields [] = True
  shareableFields (t :: ts) = shareableResult t && shareableFields ts

export
rewritePermissions : UIRModule -> CallPermissions ShareAndDiscard
rewritePermissions m = runST (\s => do
  bodies <- indexFnsST {s} m
  edges <- callEdgesST m
  pures <- newSTBitSet m.nextFn
  forEachST !(callComponentsST edges) (\comp => case comp of
    [fn] => whenJustST !(lookupNatMap bodies fn) (\fg =>
      let noUniqOp = not (anyList (\nd => elem nd.op [OpReset, OpReuse, OpIsUnique, OpAlloc]) fg.nodes)
      in whenST (shareableResult fg.retTy && noUniqOp && noLinArg fg) $ do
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
          InstCast _ => pure (nodeDroppable nd)
          InstExtCall (BuiltinCall bs) => pure (isPureExtNode nd || isPureAllocatingBuiltin bs)
          InstCall c => testBitST pures c
          InstTailCall c => testBitST pures c
          _ => pure False) fg.nodes
        whenST (ok && acyclicTransfers fg) (setBitST pures fn))
    _ => pure ())
  rows <- mapListST (\f => do
    sh <- testBitST pures f.fnId
    pure (f.fnId, Known sh (canDiscardFn (sh || acyclicTransfers f) f))) m.fns
  pure (Snapshot (factsFrom Missing m.nextFn rows)))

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
    extraMust <- newSTNatMap rCap
    forEachST defs (\d => do
      insertNatMap nodeTbl (defId d) d
      case d of
        Result nd => whenST (floatingRecipe nd && isMustKeepNode permit nd) (consNatMap extraMust nd.home nd.nodeId)
        _ => pure ())
    forEachST fg.regions (\rn => insertNatMap rgnTbl rn.rgnId rn)
    rootSeed <- ifST !(containsNatMap rgnTbl fg.root) (pure [fg.root]) (pure [])
    Right (liveN, liveR) <- visitTwoOnceCheckedST nCap rCap [] rootSeed
      (\u => do
        Just (Result nd) <- lookupNatMap nodeTbl u | _ => pure ([], [])
        ns <- filterListST (containsNatMap nodeTbl) nd.src
        rs <- filterListST (containsNatMap rgnTbl) (nodeRefRegions nd)
        pure (ns, rs))
      (\r => do
        Just rn <- lookupNatMap rgnTbl r | Nothing => pure ([], [])
        mustStmts <- filterListST (\sid => case !(lookupNatMap nodeTbl sid) of
          Just (Result nd) => pure (isMustKeepNode permit nd)
          _ => pure False) rn.stmts
        floatingMust <- lookupNatMapOr extraMust r []
        allNs <- filterListST (containsNatMap nodeTbl) (rn.term :: map argId rn.args ++ mustStmts ++ floatingMust)
        pure (allNs, []))
      | Left _ => pure (fg, 0, fromMaybe SM.empty mCarry)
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
