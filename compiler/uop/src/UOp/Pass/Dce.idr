-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Effect-gated `STWorklist` (`VisitOnce`) reachability DCE, O(1) `STNatMap` /
||| `STBitSet` dense compaction, cold-branch `OpCon` sinking (`sinkConToUses`),
||| local call permissions and conservative call ordering.
module UOp.Pass.Dce

import Data.List
import Data.Maybe
import Data.List.Quantifiers
import Data.SortedMap
import Linear.ST
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Props
import UOp.Pass.InlineGraph
import UOp.Pass.RewritePure
import UOp.Pass.STTables
import UOp.Types

%hide Prelude.(>>)
%default total

||| A pass can consult a snapshot or decline to delete calls. There is no
||| callback for manufacturing an optimistic answer when information is absent.
export
data CallPermissions = Snapshot (SortedMap String Bool)

export
noCallPermissions : CallPermissions
noCallPermissions = Snapshot empty

export
canDiscard : CallPermissions -> String -> Bool
canDiscard (Snapshot table) name = fromMaybe False (lookup name table)

-- A callee summary controls only a direct call. Local effects and the
-- statement's own operation determine every other keep decision.
public export
isMustKeepStmt : CallPermissions -> Instruction -> Bool
isMustKeepStmt permit ins = case ins of
  InstCall nm => not (canDiscard permit nm)
  InstExtCall (RustCall _) => True
  InstExtCall (BuiltinCall b) =>
    let sym = builtinExtSym b in not (canEliminate sym.effects) || extSymInvalidatesHeapReads sym
  InstSync _ => True
  InstShuffle _ => True
  InstRange _ _ => True
  InstReduce _ _ _ => True
  _ => retainsInSlot ins || opWritesMemory (instructionOp ins) || not (canEliminate (localEffects ins))

public export
0 applyAlwaysKept : (permit : CallPermissions) -> isMustKeepStmt permit InstApply = True
applyAlwaysKept _ = Refl

public export
0 barrierAlwaysKept : (permit : CallPermissions) -> (sc : Sync) ->
                      isMustKeepStmt permit (InstSync sc) = True
barrierAlwaysKept _ _ = Refl

public export
0 partialAluKept : (permit : CallPermissions) -> (op : AluOp) ->
                   aluRequiresNonZero op = True -> isMustKeepStmt permit (InstAlu op) = True
partialAluKept _ op prf = rewrite prf in Refl

public export
0 partialCastKept : (permit : CallPermissions) -> (op : CastOp) ->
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
scanBody : FnGraph -> Bool -> List UOpNode -> Bool
scanBody fg jumped [] = not jumped || acyclicTransfers fg
scanBody fg jumped (n :: ns) =
  not (isMustKeepStmt noCallPermissions n.instr) &&
  (not (partialValue n.instr) && scanBody fg (jumped || n.op == OpJump) ns)

-- Wrapping a mandatory operation in an unused call cannot hide it.
0 coversBody : (fg : FnGraph) -> (jumped : Bool) ->
               (ns : List UOpNode) -> scanBody fg jumped ns = True ->
               All (\n => (isMustKeepStmt UOp.Pass.Dce.noCallPermissions n.instr = False,
                             partialValue n.instr = False)) ns
coversBody fg jumped [] yes = []
coversBody fg jumped (n :: ns) yes =
  let (keep, ok, rest) = unpack (isMustKeepStmt noCallPermissions n.instr) (partialValue n.instr)
                                  (scanBody fg (jumped || n.op == OpJump) ns) yes
  in (keep, ok) :: coversBody fg (jumped || n.op == OpJump) ns rest
  where
    0 unpack : (k, p, r : Bool) -> (not k && (not p && r)) = True ->
               (k = False, p = False, r = True)
    unpack False False True Refl = (Refl, Refl, Refl)
    unpack True _ _ Refl impossible
    unpack False True _ Refl impossible
    unpack False False False Refl impossible

export
callPermissions : List FnGraph -> CallPermissions
callPermissions fns =
  Snapshot (foldl (\acc, f => insert f.fnName (scanBody f False f.nodes) acc) empty fns)

-- The call table is also the occupied name set. Generated workers have
-- no discard permission from the source module.
export
nameOccupied : CallPermissions -> String -> Bool
nameOccupied (Snapshot table) name = isJust (lookup name table)

export
reserveWorker : String -> CallPermissions -> CallPermissions
reserveWorker name (Snapshot table) = Snapshot (insert name False table)

pushIfInTbl : Key k => STMap k s a -> STWorklist k s VisitOnce -> k -> ST s ()
pushIfInTbl tbl wl k = do ok <- containsNatMap tbl k; whenST ok (do _ <- pushWorklist wl k; pure ())

||| Remove unreachable/pure-dead nodes & regions and compact surviving IDs densely.
||| Single-pass `STWorklist VisitOnce` BFS visits each live node & region at most once.
public export
dceAndCompactFn : CallPermissions -> FnGraph -> (FnGraph, Nat)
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
         mr <- popVisitOnce rgnWL
         case mr of
           Just r => do
             mrn <- lookupNatMap rgnTbl r
             whenJustST mrn (\rn => do
               -- A reachable block retains its full incoming signature.
               -- Only transfers, never declarations, activate another block.
               forEachST rn.args (pushIfInTbl nodeTbl nodeWL . argId)
               pushIfInTbl nodeTbl nodeWL rn.term
               forEachST rn.stmts (\sId => do
                 Just (Result nd) <- lookupNatMap nodeTbl sId | _ => pure ()
                 whenST (isMustKeepStmt permit nd.instr) (do _ <- pushWorklist nodeWL sId; pure ())))
             pure True
           Nothing => do
             mn <- popVisitOnce nodeWL
             case mn of
               Just u => do
                 Just (Result nd) <- lookupNatMap nodeTbl u | _ => pure True
                 forEachST nd.src (pushIfInTbl nodeTbl nodeWL)
                 forEachST (nodeRefRegions nd) (pushIfInTbl rgnTbl rgnWL)
                 pure True
               Nothing => pure False)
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
      ds <- foldListST (\acc, d => do yes <- testBitST liveR (snd d); ifST yes (pure (d :: acc)) (pure acc)) [] kept.decls
      pure ({ decls := reverse ds } kept)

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

pathDownST : Nat -> STMap RegionId s RegionNode -> RegionId -> RegionId -> List RegionId -> ST s (Maybe (List RegionId))
pathDownST Z _ _ _ _ = pure Nothing
pathDownST (S k) rTbl rootR cur acc =
  ifST (cur == rootR) (pure (Just acc)) (do
    mr <- lookupNatMap rTbl cur; case mr >>= (.parent) of Just p => pathDownST k rTbl rootR p (cur :: acc); Nothing => pure Nothing)

pickDestST : STMap RegionId s RegionNode -> RegionId -> List RegionId -> ST s RegionId
pickDestST _ dst [] = pure dst
pickDestST rTbl dst (p :: ps) = do
  mr <- lookupNatMap rTbl p
  case mr of
    Just rn => ifST (rn.kind == RgnSwitchArm || rn.kind == RgnJoin) (pickDestST rTbl p ps) (pure dst)
    Nothing => pure dst

computeLcaST : Nat -> RegionId -> STSet RegionId s -> STIdTable RegionId s Nat ->
               STMap UOpId s UOpNode -> STMap RegionId s RegionNode -> List UOpId -> ST s (Maybe RegionId)
computeLcaST _ _ _ _ _ _ [] = pure Nothing
computeLcaST rFuel r seen depth nTbl rTbl (u0 :: rest) = do
  Just n0 <- lookupNatMap nTbl u0 | Nothing => pure Nothing
  inS <- testBitST seen n0.home
  ifST (not inS) (pure Nothing) (map Just (go rest n0.home))
  where
    go : List UOpId -> RegionId -> ST s RegionId
    go [] acc = pure acc
    go (u :: us) acc =
      ifST (acc == r) (pure r) (do
        Just nu <- lookupNatMap nTbl u | Nothing => pure r
        inS <- testBitST seen nu.home
        ifST inS (do nxt <- lcaRgnST rFuel rTbl depth acc nu.home; go us nxt) (pure r))

trySinkConST : Nat -> RegionId -> STSet RegionId s -> STIdTable RegionId s Nat -> STMap UOpId s (List UOpId) ->
               STMap UOpId s UOpNode -> STMap RegionId s RegionNode -> UOpId -> ST s Bool
trySinkConST rFuel r seen depth users nTbl rTbl cid = do
  Just cnd <- lookupNatMap nTbl cid | Nothing => pure False
  case cnd.instr of
    InstCon _ _ FreshCell => do
      us <- lookupNatMapOr users cid []
      Just lca <- computeLcaST rFuel r seen depth nTbl rTbl us | Nothing => pure False
      ifST (lca == r) (pure False) (do
        Just path <- pathDownST rFuel rTbl r lca [] | Nothing => pure False
        dst <- pickDestST rTbl r path
        ifST (dst == r) (pure False) (do
          Just drn <- lookupNatMap rTbl dst | Nothing => pure False
          insertNatMap nTbl cid (rehomeNode dst cnd)
          insertNatMap rTbl dst (insertBindings drn (cid :: drn.stmts))
          pure True))
    _ => pure False

||| Sink pure `OpCon` statements down into the deepest dominating `RgnSwitchArm`
||| or `RgnJoin` ancestor of all their uses, avoiding allocation on cold paths.
public export
sinkConToUses : FnGraph -> FnGraph
sinkConToUses fg =
  if length fg.regions < 2 || null fg.nodes || any (\nd => isMemOrHoleOp nd.op) fg.nodes then fg
  else
    let nCap = definitionCapacity fg
        rCap = regionCapacity fg
        rFuel = S (length fg.regions)
    in runST (\s => do
         nTbl <- newSTNatMap {s} nCap; rTbl <- newSTNatMap rCap; users <- newSTNatMap nCap; children <- newSTNatMap rCap
         forEachST fg.nodes (\nd => do insertNatMap nTbl nd.nodeId nd; forEachST nd.src (\u => consNatMap users u nd.nodeId))
         forEachST fg.regions (\rn => do insertNatMap rTbl rn.rgnId rn; whenJustST rn.parent (\p => consNatMap children p rn.rgnId))
         hasRoot <- containsNatMap rTbl fg.root
         ifST (not hasRoot) (pure fg) (do
           seen <- newSTBitSet rCap; depth <- newSTIdTable rCap (the Nat 0); stk <- newSTVec rCap.size; order <- newSTVec rCap.size
           _ <- pushSTVec stk (fg.root, the Nat 0)
           whileFuelST rFuel (do
             mp <- popSTVec stk
             case mp of
               Nothing => pure False
               Just (r, d) => do
                 vis <- testBitST seen r
                 unlessST vis (do
                   setBitST seen r; writeIdTable depth r d; _ <- pushSTVec order r
                   kids <- lookupNatMapOr children r []
                   forEachST (reverse kids) (\c => do _ <- pushSTVec stk (c, S d); pure ()))
                 pure True)
           ordLen <- lenSTVec order
           forDownST ordLen (\oi => do
             mr <- readSTVec order oi
             whenJustST mr (\r => do
               mrn <- lookupNatMap rTbl r
               whenJustST mrn (\rn => do
                 keptRef <- newSTRef (the (List UOpId) [])
                 forEachST (reverse rn.stmts) (\cid => do
                   sunk <- trySinkConST rFuel r seen depth users nTbl rTbl cid
                   unlessST sunk (modifySTRef keptRef (cid ::)))
                 kept <- readSTRef keptRef
                 mrnNow <- lookupNatMap rTbl r
                 whenJustST mrnNow (\rnNow => insertNatMap rTbl r (retainBindings rnNow kept)))))
           ns' <- valuesNatMap nTbl; rs' <- valuesNatMap rTbl
           pure (withGraphBody ns' rs' fg)))
