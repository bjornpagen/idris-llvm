-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Effect-gated `STWorklist` (`VisitOnce`) reachability DCE, O(1) `STNatMap` /
||| `STBitSet` dense compaction, cold-branch `OpCon` sinking (`sinkConToUses`),
||| local call permissions and conservative call ordering.
module UOp.Pass.Dce

import Data.List
import Data.Maybe
import Data.List.Quantifiers
import Linear.ST
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Pass
import UOp.Props
import UOp.Pass.InlineGraph
import UOp.Pass.RewritePure
import UOp.Pass.STTables
import UOp.Types

%hide Prelude.(>>)
%default total

-- A missing callee grants neither permission and cannot certify reuse.
-- Passes doing only DCE do not need a call graph or a sharing judgment.
data Answers = Missing | Known Bool Bool

public export
data Questions = Discard | ShareAndDiscard

export
data CallPermissions : (0 queries : Questions) -> Type where
  DiscardOnly : FnFacts Bool -> CallPermissions Discard
  Snapshot : FnFacts Answers -> CallPermissions ShareAndDiscard

export
noCallPermissions : CallPermissions Discard
noCallPermissions = DiscardOnly (factsFrom False emptyBound [])

export
canDiscard : CallPermissions q -> FnId -> Bool
canDiscard (DiscardOnly table) fn = factAt table fn
canDiscard (Snapshot table) fn = case factAt table fn of Known _ d => d; Missing => False

export
canShare : CallPermissions ShareAndDiscard -> FnId -> Bool
canShare (Snapshot table) fn = case factAt table fn of Known c _ => c; Missing => False

-- Both readers query only InstCall. Pure recipes cannot create one, and
-- rehoming, remapping operands and rebuilding string concatenations never
-- change a callee. Scan even dead and nested calls before those edits.
export
sameAnswers : CallPermissions ShareAndDiscard -> CallPermissions ShareAndDiscard -> FnGraph -> Bool
sameAnswers (Snapshot old) (Snapshot new) fg = allList agrees fg.nodes
  where
    agrees : UOpNode -> Bool
    agrees nd = case nd.instr of
      InstCall fn => case (factAt old fn, factAt new fn) of
        (Known c d, Known x y) => c == x && d == y
        _ => False
      _ => True

-- A callee summary controls only a direct call. Local effects and the
-- statement's own operation determine every other keep decision.
public export
isMustKeepStmt : CallPermissions q -> Instruction -> Bool
isMustKeepStmt permit ins = case ins of
  InstCall fn => not (canDiscard permit fn)
  InstExtCall (RustCall _) => True
  InstExtCall (BuiltinCall b) =>
    let sym = builtinExtSym b in not (canEliminate sym.effects) || extSymInvalidatesHeapReads sym
  InstSync _ => True
  InstShuffle _ => True
  InstRange _ _ => True
  InstReduce _ _ _ => True
  _ => retainsInSlot ins || opWritesMemory (instructionOp ins) || not (canEliminate (localEffects ins))

public export
0 applyAlwaysKept : (permit : CallPermissions q) -> isMustKeepStmt permit InstApply = True
applyAlwaysKept _ = Refl

public export
0 barrierAlwaysKept : (permit : CallPermissions q) -> (sc : Sync) ->
                      isMustKeepStmt permit (InstSync sc) = True
barrierAlwaysKept _ _ = Refl

public export
0 partialAluKept : (permit : CallPermissions q) -> (op : AluOp) ->
                   aluRequiresNonZero op = True -> isMustKeepStmt permit (InstAlu op) = True
partialAluKept _ op prf = rewrite prf in Refl

public export
0 partialCastKept : (permit : CallPermissions q) -> (op : CastOp) ->
                    castNeedsFinite op = True -> isMustKeepStmt permit (InstCast op) = True
partialCastKept _ op prf = rewrite prf in Refl

-- Field projections and mutable loads stay `pureEff` in `localEffects` so dead
-- reads can be eliminated locally, while `scanBody` conservatively refuses to
-- discard a callee containing them without checking dominating tag/bounds guards.
-- Partial ALU and Cast ops are already caught by `isMustKeepStmt` via `localEffects`.
partialValue : Instruction -> Bool
partialValue (InstField _ _ _) = True
partialValue InstLoad = True
partialValue _ = False

-- Only jumps can close a cycle in a verified region tree. Even strictly
-- descending jump IDs can cycle via intervening switch edges.
scanBody : Lazy Bool -> Bool -> List UOpNode -> Bool
scanBody acyclic jumped [] = not jumped || acyclic
scanBody acyclic jumped (n :: ns) =
  not (isMustKeepStmt noCallPermissions n.instr) &&
  (not (partialValue n.instr) && scanBody acyclic (jumped || n.op == OpJump) ns)

-- Wrapping a mandatory operation in an unused call cannot hide it.
0 coversBody : (acyclic : Lazy Bool) -> (jumped : Bool) ->
               (ns : List UOpNode) -> scanBody acyclic jumped ns = True ->
               All (\n => (isMustKeepStmt UOp.Pass.Dce.noCallPermissions n.instr = False,
                             partialValue n.instr = False)) ns
coversBody acyclic jumped [] yes = []
coversBody acyclic jumped (n :: ns) yes =
  let (keep, ok, rest) = unpack (isMustKeepStmt noCallPermissions n.instr) (partialValue n.instr)
                                  (scanBody acyclic (jumped || n.op == OpJump) ns) yes
  in (keep, ok) :: coversBody acyclic (jumped || n.op == OpJump) ns rest
  where
    0 unpack : (k, p, r : Bool) -> (not k && (not p && r)) = True ->
               (k = False, p = False, r = True)
    unpack False False True Refl = (Refl, Refl, Refl)
    unpack True _ _ Refl impossible
    unpack False True _ Refl impossible
    unpack False False False Refl impossible

export
callPermissions : UIRModule -> CallPermissions Discard
callPermissions m =
  DiscardOnly (factsFrom False m.nextFn (map (\f => (f.fnId, scanBody (acyclicTransfers f) False f.nodes)) m.fns))

-- These immutable results do not invalidate earlier reads. Allocation and
-- the absence of observable effects alone do not grant that permission.
export
isPureAllocatingBuiltin : BuiltinSym -> Bool
isPureAllocatingBuiltin SymBigAdd        = True
isPureAllocatingBuiltin SymBigSub        = True
isPureAllocatingBuiltin SymBigMul        = True
isPureAllocatingBuiltin SymBigNeg        = True
isPureAllocatingBuiltin SymBigAnd        = True
isPureAllocatingBuiltin SymBigOr         = True
isPureAllocatingBuiltin SymBigXor        = True
isPureAllocatingBuiltin SymBigShl        = True
isPureAllocatingBuiltin SymBigShr        = True
isPureAllocatingBuiltin SymBigPred       = True
isPureAllocatingBuiltin SymNatFromBig    = True
isPureAllocatingBuiltin SymBigFromIntS   = True
isPureAllocatingBuiltin SymBigFromIntU   = True
isPureAllocatingBuiltin SymBigFromDouble = True
isPureAllocatingBuiltin SymBigFromStr    = True
isPureAllocatingBuiltin SymStrTail       = True
isPureAllocatingBuiltin SymStrReverse    = True
isPureAllocatingBuiltin SymStrSubstr     = True
isPureAllocatingBuiltin SymStrDropBytes  = True
isPureAllocatingBuiltin _                = False

-- Only singleton components can qualify. A recursive edge observes an
-- unset bit, while every other callee has already been classified.
export
rewritePermissions : UIRModule -> CallPermissions ShareAndDiscard
rewritePermissions m = runST (\s => do
  bodies <- indexFnsST {s} m
  edges <- callEdgesST m
  pures <- newSTBitSet m.nextFn
  forEachST !(callComponentsST edges) (\comp => case comp of
    [fn] => whenJustST !(lookupNatMap bodies fn) (\fg => do
      let unrestrictedArg : BlockArg -> Bool
          unrestrictedArg a = a.argMode /= Unique && not (isStrictlyLinearTy a.argTy)
      whenST (not (isStrictlyLinearTy fg.retTy) && allList (allList unrestrictedArg . (.args)) fg.regions) $ do
        ok <- allListST (\nd => case nd.instr of
          InstConst _          => pure True
          InstWhere            => pure True
          InstTag              => pure True
          InstField _ _ _      => pure True
          InstCon _ _ FreshCell => pure True
          InstReturn           => pure True
          InstSwitch _ _       => pure True
          InstJump _           => pure True
          InstAlu op           => pure (not (aluRequiresNonZero op))
          InstCast op          => pure (not (castNeedsFinite op))
          InstExtCall (BuiltinCall bs) => pure (isPureExtNode nd || isPureAllocatingBuiltin bs)
          InstCall callee      => testBitST pures callee
          InstTailCall callee  => testBitST pures callee
          _                    => pure False) fg.nodes
        whenST (ok && acyclicTransfers fg) (setBitST pures fn))
    _ => pure ())
  -- A positive sharing judgment already established acyclicity. Discard
  -- remains a separate local decision, even for a call to a pure function.
  rows <- mapListST (\f => do
    share <- testBitST pures f.fnId
    pure (f.fnId, Known share (scanBody (share || acyclicTransfers f) False f.nodes))) m.fns
  pure (Snapshot (factsFrom Missing m.nextFn rows)))

pushIfInTbl : Key k => STMap k s a -> STWorklist k s VisitOnce -> k -> ST s ()
pushIfInTbl tbl wl k = do ok <- containsNatMap tbl k; whenST ok (do _ <- pushWorklist wl k; pure ())

||| Remove unreachable/pure-dead nodes & regions and compact surviving IDs densely.
||| Single-pass `STWorklist VisitOnce` BFS visits each live node & region at most once.
dceAndCompactFn : CallPermissions q -> FnGraph -> (FnGraph, Nat)
dceAndCompactFn permit fg =
  let definitions = definitionsOf fg
      nodeIds = idExtent defId definitions emptyBound
      regionIds = idExtent (.rgnId) fg.regions (widen emptyBound fg.root)
      nCap = nodeIds.extent
      rCap = regionIds.extent
  in runST (\s => do
       nodeTbl <- newSTNatMap {s} nCap; rgnTbl <- newSTNatMap rCap
       forEachST definitions (\d => insertNatMap nodeTbl (defId d) d)
       forEachST fg.regions (\rn => insertNatMap rgnTbl rn.rgnId rn)
       nodeWL <- newVisitWorklist nCap; rgnWL <- newVisitWorklist rCap
       pushIfInTbl rgnTbl rgnWL fg.root
       whileFuelST (S (nCap.size + rCap.size)) (do
         Just r <- popVisitOnce rgnWL
           | Nothing => do
             Just u <- popVisitOnce nodeWL | Nothing => pure False
             Just (Result nd) <- lookupNatMap nodeTbl u | _ => pure True
             forEachST nd.src (pushIfInTbl nodeTbl nodeWL)
             forEachST (nodeRefRegions nd) (pushIfInTbl rgnTbl rgnWL)
             pure True
         Just rn <- lookupNatMap rgnTbl r | Nothing => pure True
         -- A reachable block retains its full incoming signature.
         -- Only transfers, never declarations, activate another block.
         forEachST rn.args (pushIfInTbl nodeTbl nodeWL . argId)
         pushIfInTbl nodeTbl nodeWL rn.term
         forEachST rn.stmts (\sId => do
           Just (Result nd) <- lookupNatMap nodeTbl sId | _ => pure ()
           whenST (isMustKeepStmt permit nd.instr) (do _ <- pushWorklist nodeWL sId; pure ()))
         pure True)
       let liveN = visitedSet nodeWL; liveR = visitedSet rgnWL
       nodes <- rankLive defId definitions nodeIds (testBitST liveN . defId)
       regions <- rankLive (.rgnId) fg.regions regionIds (testBitST liveR . rgnId)
       Right out <- packGraphST fg nodes regions (trim liveN liveR)
         | Left _ => pure (fg, 0)
       pure (out, minus (length definitions) nodes.count))
  where
    trim : STSet UOpId s -> STSet RegionId s -> RegionNode -> ST s RegionNode
    trim liveN liveR rn = do
      kept <- expandStmtsST (\u => do yes <- testBitST liveN u; ifST yes (pure [u]) (pure [])) rn
      ds <- filterListST (testBitST liveR . snd) kept.decls
      pure ({ decls := ds } kept)

-- Cold-branch constructor sinking backed by `STNatMap` + `STBitSet` + `STVec`

isMemOrHoleOp : Op -> Bool
isMemOrHoleOp OpDup = True; isMemOrHoleOp OpDrop = True; isMemOrHoleOp OpReset = True
isMemOrHoleOp OpReuse = True; isMemOrHoleOp OpHole = True; isMemOrHoleOp _ = False

lcaRgnST : Nat -> STMap RegionId s RegionNode -> STIdTable RegionId s Nat -> RegionId -> RegionId -> ST s RegionId
lcaRgnST Z _ _ a _ = pure a
lcaRgnST (S k) rTbl depth a b =
  ifST (a == b) (pure a) (do
    Just da <- readIdTable depth a | Nothing => pure a
    Just db <- readIdTable depth b | Nothing => pure a
    ifST (da > db)
      (do mr <- lookupNatMap rTbl a; case mr >>= (.parent) of Just pa => lcaRgnST k rTbl depth pa b; Nothing => pure a)
      (ifST (db > da)
        (do mr <- lookupNatMap rTbl b; case mr >>= (.parent) of Just pb => lcaRgnST k rTbl depth a pb; Nothing => pure b)
        (do ma <- lookupNatMap rTbl a; mb <- lookupNatMap rTbl b
            case (ma >>= (.parent), mb >>= (.parent)) of
              (Just pa, Just pb) => lcaRgnST k rTbl depth pa pb; _ => pure a)))

trySinkConST : Nat -> RegionId -> STSet RegionId s -> STIdTable RegionId s Nat -> STMap UOpId s (List UOpId) ->
               STMap UOpId s UOpNode -> STMap RegionId s RegionNode -> UOpId -> ST s Bool
trySinkConST rFuel r seen depth users nTbl rTbl cid = do
  Just cnd <- lookupNatMap nTbl cid | Nothing => pure False
  let InstCon _ _ FreshCell = cnd.instr | _ => pure False
  u :: us <- lookupNatMapOr users cid [] | [] => pure False
  Just first <- lookupNatMap nTbl u | Nothing => pure False
  True <- testBitST seen first.home | False => pure False
  dst <- meet first.home us
  False <- pure (dst == r) | True => pure False
  Just drn <- lookupNatMap rTbl dst | Nothing => pure False
  insertNatMap nTbl cid (rehomeNode dst cnd)
  insertNatMap rTbl dst (insertBindings drn (cid :: drn.stmts))
  pure True
  where
    -- On the climb to the source, each forbidden boundary cuts off
    -- everything below it. No path needs to be stored or walked twice.
    place : Nat -> RegionId -> RegionId -> ST s RegionId
    place Z _ _ = pure r
    place (S k) cur dst = ifST (cur == r) (pure dst) $ do
      Just rn <- lookupNatMap rTbl cur | Nothing => pure r
      let Just p = rn.parent | Nothing => pure r
      place k p (if rn.kind == RgnSwitchArm || rn.kind == RgnJoin then dst else p)

    meet : RegionId -> List UOpId -> ST s RegionId
    meet acc [] = place rFuel acc acc
    meet acc (v :: vs) = ifST (acc == r) (pure r) $ do
      Just n <- lookupNatMap nTbl v | Nothing => pure r
      True <- testBitST seen n.home | False => pure r
      next <- lcaRgnST rFuel rTbl depth acc n.home
      meet next vs

||| Sink pure `OpCon` statements down into the deepest dominating `RgnSwitchArm`
||| or `RgnJoin` ancestor of all their uses, avoiding allocation on cold paths.
sinkConToUses : FnGraph -> FnGraph
sinkConToUses fg =
  let count = length fg.regions in
  if count < 2 || null fg.nodes || anyList (isMemOrHoleOp . (.op)) fg.nodes then fg
  else
    let nCap = definitionCapacity fg
        rCap = regionCapacity fg
        rFuel = S count
    in runST (\s => do
         nTbl <- newSTNatMap {s} nCap; rTbl <- newSTNatMap rCap; users <- newSTNatMap nCap; children <- newSTNatMap rCap
         forEachST fg.nodes (\nd => do insertNatMap nTbl nd.nodeId nd; forEachST nd.src (\u => consNatMap users u nd.nodeId))
         forEachST fg.regions (\rn => do insertNatMap rTbl rn.rgnId rn; whenJustST rn.parent (\p => consNatMap children p rn.rgnId))
         True <- containsNatMap rTbl fg.root | False => pure fg
         pending <- newVisitWorklist rCap
         depth <- newSTIdTable rCap (the Nat 0)
         order <- newSTVec rCap.size
         _ <- pushWorklist pending fg.root
         drainVisitOnce pending (\r => do
           _ <- pushSTVec order r
           Just d <- readIdTable depth r | Nothing => pure ()
           kids <- lookupNatMapOr children r []
           forEachST (reverse kids) (\c => whenST !(pushWorklist pending c) (writeIdTable depth c (S d))))
         forDownST !(lenSTVec order) (\oi => do
           Just r <- readSTVec order oi | Nothing => pure ()
           Just rn <- lookupNatMap rTbl r | Nothing => pure ()
           kept <- foldListST (\ks, cid => do
             sunk <- trySinkConST rFuel r (visitedSet pending) depth users nTbl rTbl cid
             pure (if sunk then ks else cid :: ks)) [] (reverse rn.stmts)
           insertNatMap rTbl r (retainBindings rn kept))
         ns' <- valuesNatMap nTbl; rs' <- valuesNatMap rTbl
         pure (withGraphBody ns' rs' fg))

-- Caller facts expire when specialization or splitting changes the graph.
compact : FnGraph -> FnGraph
compact g = fst (dceAndCompactFn noCallPermissions g)

export
settleInline : (1 edit : InlineEdit CleanBody) -> FnGraph
settleInline edit = finishInline edit compact

export
settleWriter : (1 edit : WriterEdit (CallPermissions Discard)) -> FnGraph
settleWriter edit = finishWriter edit (\permit, g => fst (dceAndCompactFn permit g))

export
settleRewrite : (1 edit : RewriteEdit (CallPermissions ShareAndDiscard) result) -> result
settleRewrite edit = finishRewrite edit compact (\permit, g =>
  let (out, n) = dceAndCompactFn permit g in (sinkConToUses out, n))
