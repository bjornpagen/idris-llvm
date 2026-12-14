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
import UOp.Pass.RewritePure
import UOp.Pass.STTables
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

public export
0 applyNeverEliminable : (tenv : TypeEnv) -> (fnEff : String -> Effects) -> (nd : UOpNode) ->
                         nd.instr = InstApply ->
                         canEliminate (nodeLocalEffects tenv fnEff nd) = False
applyNeverEliminable _ _ (MkUOpNode _ _ _ _ _ InstApply) Refl = Refl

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
isMustKeepStmt : TypeEnv -> CallPermissions -> UOpNode -> Bool
isMustKeepStmt tenv permit nd = case nd.instr of
  InstCall _ nm => not (canDiscard permit nm)
  InstExtCall sid nm => case resolveBuiltinSym sid nm of
    Nothing => True
    Just b => let sym = builtinExtSym b
              in not (canEliminate sym.effects) || extSymInvalidatesHeapReads sym || sym.flags.isFork
  InstBarrier _ => True
  InstShuffle _ => True
  InstArrayBuild _ _ => True
  InstRange _ _ => True
  InstReduce _ _ => True
  InstApply => True
  _ => opWritesMemory nd.op || not (canEliminate (nodeLocalEffects tenv (const allEffects) nd))

public export
0 applyAlwaysKept : (tenv : TypeEnv) -> (permit : CallPermissions) ->
                    (nd : UOpNode) -> nd.instr = InstApply ->
                    isMustKeepStmt tenv permit nd = True
applyAlwaysKept _ _ (MkUOpNode _ _ _ _ _ InstApply) Refl = Refl

public export
0 barrierAlwaysKept : (tenv : TypeEnv) -> (permit : CallPermissions) ->
                      (nd : UOpNode) -> (sc : MemScope) -> nd.instr = InstBarrier sc ->
                      isMustKeepStmt tenv permit nd = True
barrierAlwaysKept _ _ (MkUOpNode _ _ _ _ _ (InstBarrier _)) _ Refl = Refl

-- Only jumps can close a cycle in a verified region tree. Even strictly
-- descending jump IDs can cycle via intervening switch edges.
partialValue : Instruction -> Bool
partialValue (InstUnreachable _) = True
partialValue InstArrayIndex = True
partialValue (InstField _ _ _) = True
partialValue (InstCast _) = True
partialValue (InstLoad _) = True
partialValue (InstAlu op) = aluRequiresNonZero op
partialValue _ = False

scanBody : TypeEnv -> FnGraph -> Bool -> List UOpNode -> Bool
scanBody env fg jumped [] = not jumped || acyclicTransfers fg
scanBody env fg jumped (n :: ns) =
  not (isMustKeepStmt env noCallPermissions n) &&
  (not (partialValue n.instr) && scanBody env fg (jumped || n.op == OpJump) ns)

-- Wrapping a mandatory operation in an unused call cannot hide it.
0 coversBody : (env : TypeEnv) -> (fg : FnGraph) -> (jumped : Bool) ->
               (ns : List UOpNode) -> scanBody env fg jumped ns = True ->
               All (\n => (isMustKeepStmt env UOp.Pass.Dce.noCallPermissions n = False,
                             partialValue n.instr = False)) ns
coversBody env fg jumped [] yes = []
coversBody env fg jumped (n :: ns) yes =
  let (keep, ok, rest) = unpack (isMustKeepStmt env noCallPermissions n) (partialValue n.instr)
                                  (scanBody env fg (jumped || n.op == OpJump) ns) yes
  in (keep, ok) :: coversBody env fg (jumped || n.op == OpJump) ns rest
  where
    0 unpack : (k, p, r : Bool) -> (not k && (not p && r)) = True ->
               (k = False, p = False, r = True)
    unpack False False True Refl = (Refl, Refl, Refl)
    unpack True _ _ Refl impossible
    unpack False True _ Refl impossible
    unpack False False False Refl impossible

export
callPermissions : TypeEnv -> List FnGraph -> CallPermissions
callPermissions env fns =
  Snapshot (foldl (\acc, f => insert f.fnName (scanBody env f False f.nodes) acc) empty fns)

mapReverseST : (a -> ST s b) -> List a -> ST s (List b)
mapReverseST _ [] = pure []
mapReverseST f xs = do
  acc <- newSTRef (the (List b) [])
  forEachST xs (\x => do y <- f x; modifySTRef acc (y ::))
  readSTRef acc

mapListDceST : (a -> ST s b) -> List a -> ST s (List b)
mapListDceST f xs = map reverse (mapReverseST f xs)

pushIfInTbl : STNatMap s a -> STWorklist s VisitOnce -> Nat -> ST s ()
pushIfInTbl tbl wl k = do ok <- containsNatMap tbl k; whenST ok (do _ <- pushWorklist wl k; pure ())

||| Remove unreachable/pure-dead nodes & regions and compact surviving IDs densely.
||| Single-pass `STWorklist VisitOnce` BFS visits each live node & region at most once.
public export
dceAndCompactFn : TypeEnv -> CallPermissions -> FnGraph -> (FnGraph, Nat)
dceAndCompactFn tenv permit fg =
  let nodeIds = idExtent (.nodeId) fg.nodes 0
      regionIds = idExtent (.rgnId) fg.regions (S fg.root)
      nCap = nodeIds.extent
      rCap = regionIds.extent
  in runST (\s => do
       nodeTbl <- newSTNatMap {s} nCap; rgnTbl <- newSTNatMap rCap; rgnDefStmt <- newSTNatMap rCap
       forEachST fg.nodes (\nd => do
         insertNatMap nodeTbl nd.nodeId nd
         case nd.instr of
           InstJoin jr => insertNatMap rgnDefStmt jr nd.nodeId
           InstLoop lr => insertNatMap rgnDefStmt lr nd.nodeId
           _           => pure ())
       forEachST fg.regions (\rn => insertNatMap rgnTbl rn.rgnId rn)
       nodeWL <- newVisitWorklist nCap; rgnWL <- newVisitWorklist rCap
       pushIfInTbl rgnTbl rgnWL fg.root
       whileFuelST (S (nCap + rCap)) (do
         mr <- popVisitOnce rgnWL
         case mr of
           Just r => do
             mdef <- lookupNatMap rgnDefStmt r; whenJustST mdef (pushIfInTbl nodeTbl nodeWL)
             mrn <- lookupNatMap rgnTbl r
             whenJustST mrn (\rn => do
               forEachST rn.params (pushIfInTbl nodeTbl nodeWL)
               pushIfInTbl nodeTbl nodeWL rn.term
               forEachST rn.stmts (\sId => do
                 mnd <- lookupNatMap nodeTbl sId
                 whenJustST mnd (\nd =>
                   case nd.op of
                     OpJoin => pure (); OpLoop => pure ()
                     _ => whenST (isMustKeepStmt tenv permit nd) (do _ <- pushWorklist nodeWL sId; pure ()))))
             pure True
           Nothing => do
             mn <- popVisitOnce nodeWL
             case mn of
               Just u => do
                 mnd <- lookupNatMap nodeTbl u
                 whenJustST mnd (\nd => do
                   forEachST nd.src (pushIfInTbl nodeTbl nodeWL)
                   forEachST (nodeRefRegions nd) (pushIfInTbl rgnTbl rgnWL))
                 pure True
               Nothing => pure False)
       let liveN = visitedSet nodeWL; liveR = visitedSet rgnWL
       nodes <- rankLive (.nodeId) fg.nodes nodeIds liveN
       regions <- rankLive (.rgnId) fg.regions regionIds liveR
       let node = relocate nodes.ranks
           region = relocate regions.ranks
       newNodes <- mapReverseST (\nd => do
         nid <- node nd.nodeId; hm <- region nd.home
         ss <- mapListDceST node nd.src
         instr <- traverseInstrRegions region nd.instr
         pure (MkUOpNode nid nd.flags nd.ty hm ss instr)) nodes.newest
       newRgns <- mapReverseST (\rn => do
         rid <- region rn.rgnId
         par <- case rn.parent of Nothing => pure Nothing; Just p => map Just (region p)
         ps <- mapListDceST node rn.params
         stRev <- newSTRef (the (List UOpId) [])
         forEachST rn.stmts (\sId => do
           alive <- testBitST liveN sId
           whenST alive (do s' <- node sId; modifySTRef stRev (s' ::)))
         ss <- map reverse (readSTRef stRev); tm <- node rn.term
         pure (MkRegionNode rid par rn.kind ps ss tm)) regions.newest
       newRoot <- region fg.root
       pure (MkFnGraph fg.fnName fg.params fg.retTy newRoot newNodes newRgns, minus (length fg.nodes) nodes.count))

-- Cold-branch constructor sinking backed by `STNatMap` + `STBitSet` + `STVec`

isMemOrHoleOp : Op -> Bool
isMemOrHoleOp OpDup = True; isMemOrHoleOp OpDrop = True; isMemOrHoleOp OpReset = True
isMemOrHoleOp OpReuse = True; isMemOrHoleOp OpHole = True; isMemOrHoleOp _ = False

lcaRgnST : Nat -> STNatMap s RegionNode -> STIdTable s Nat -> RegionId -> RegionId -> ST s RegionId
lcaRgnST Z _ _ a _ = pure a
lcaRgnST (S k) rTbl depth a b =
  ifST (a == b) (pure a) (do
    da <- readIdTableOr depth a 0; db <- readIdTableOr depth b 0
    ifST (da > db)
      (do mr <- lookupNatMap rTbl a; case mr >>= (.parent) of Just pa => lcaRgnST k rTbl depth pa b; Nothing => pure a)
      (ifST (db > da)
        (do mr <- lookupNatMap rTbl b; case mr >>= (.parent) of Just pb => lcaRgnST k rTbl depth a pb; Nothing => pure b)
        (do ma <- lookupNatMap rTbl a; mb <- lookupNatMap rTbl b
            case (ma >>= (.parent), mb >>= (.parent)) of
              (Just pa, Just pb) => lcaRgnST k rTbl depth pa pb; _ => pure a)))

pathDownST : Nat -> STNatMap s RegionNode -> RegionId -> RegionId -> List RegionId -> ST s (Maybe (List RegionId))
pathDownST Z _ _ _ _ = pure Nothing
pathDownST (S k) rTbl rootR cur acc =
  ifST (cur == rootR) (pure (Just acc)) (do
    mr <- lookupNatMap rTbl cur; case mr >>= (.parent) of Just p => pathDownST k rTbl rootR p (cur :: acc); Nothing => pure Nothing)

pickDestST : STNatMap s RegionNode -> RegionId -> List RegionId -> ST s RegionId
pickDestST _ dst [] = pure dst
pickDestST rTbl dst (p :: ps) = do
  mr <- lookupNatMap rTbl p
  case mr of
    Just rn => ifST (rn.kind == RgnSwitchArm || rn.kind == RgnJoin) (pickDestST rTbl p ps) (pure dst)
    Nothing => pure dst

computeLcaST : Nat -> RegionId -> STBitSet s -> STIdTable s Nat ->
               STNatMap s UOpNode -> STNatMap s RegionNode -> List UOpId -> ST s (Maybe RegionId)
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

trySinkConST : Nat -> RegionId -> STBitSet s -> STIdTable s Nat -> STNatMap s (List UOpId) ->
               STNatMap s UOpNode -> STNatMap s RegionNode -> UOpId -> ST s Bool
trySinkConST rFuel r seen depth users nTbl rTbl cid = do
  Just cnd <- lookupNatMap nTbl cid | Nothing => pure False
  case (cnd.flags, cnd.instr) of
    (0, InstCon _ _ 0) => do
      us <- lookupNatMapOr users cid []
      Just lca <- computeLcaST rFuel r seen depth nTbl rTbl us | Nothing => pure False
      ifST (lca == r) (pure False) (do
        Just path <- pathDownST rFuel rTbl r lca [] | Nothing => pure False
        dst <- pickDestST rTbl r path
        ifST (dst == r) (pure False) (do
          Just drn <- lookupNatMap rTbl dst | Nothing => pure False
          insertNatMap nTbl cid (rehomeNode dst cnd)
          insertNatMap rTbl dst (withRegionStmts (cid :: drn.stmts) drn)
          pure True))
    _ => pure False

||| Sink pure `OpCon` statements down into the deepest dominating `RgnSwitchArm`
||| or `RgnJoin` ancestor of all their uses, avoiding allocation on cold paths.
public export
sinkConToUses : FnGraph -> FnGraph
sinkConToUses fg =
  if length fg.regions < 2 || null fg.nodes || any (\nd => isMemOrHoleOp nd.op) fg.nodes then fg
  else
    let nCap = foldl (\m, n => max m (S n.nodeId)) 0 fg.nodes
        rCap = foldl (\m, r => max m (S r.rgnId)) (S fg.root) fg.regions
        rFuel = S (length fg.regions)
    in runST (\s => do
         nTbl <- newSTNatMap {s} nCap; rTbl <- newSTNatMap rCap; users <- newSTNatMap nCap; children <- newSTNatMap rCap
         forEachST fg.nodes (\nd => do insertNatMap nTbl nd.nodeId nd; forEachST nd.src (\u => consNatMap users u nd.nodeId))
         forEachST fg.regions (\rn => do insertNatMap rTbl rn.rgnId rn; whenJustST rn.parent (\p => consNatMap children p rn.rgnId))
         hasRoot <- containsNatMap rTbl fg.root
         ifST (not hasRoot) (pure fg) (do
           seen <- newSTBitSet rCap; depth <- newSTIdTable rCap (the Nat 0); stk <- newSTVec rCap; order <- newSTVec rCap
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
                 whenJustST mrnNow (\rnNow => insertNatMap rTbl r (withRegionStmts kept rnNow)))))
           ns' <- valuesNatMap nTbl; rs' <- valuesNatMap rTbl
           pure (withGraphBody ns' rs' fg)))
