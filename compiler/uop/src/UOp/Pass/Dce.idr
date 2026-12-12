-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Effect-gated `STWorklist` (`VisitOnce`) reachability DCE, O(1) `STNatMap` /
||| `STBitSet` dense compaction, cold-branch `OpCon` sinking (`sinkConToUses`),
||| and O(V + E) reverse-worklist interprocedural effect & write fixpoints.
module UOp.Pass.Dce

import Data.List
import Data.Maybe
import Data.SortedMap
import Linear.ST
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Pass.STTables
import UOp.Props
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

-- Fast O(1) local effect & memory-barrier classification via closed `BuiltinSym`

public export
extSymIsBarrier : Nat -> String -> Bool
extSymIsBarrier sid nm =
  case resolveBuiltinSym sid nm of
    Just bs => let sym = builtinExtSym bs in sym.mem == MemWrite || sym.flags.writesRc
    Nothing => True

public export
nodeIsMemoryBarrier : UOpNode -> Bool
nodeIsMemoryBarrier nd =
  if opWritesMemory nd.op then True
  else case (nd.op, nd.arg) of
    (OpApply, _)                  => True
    (OpHole, ArgHole HoleFill)    => True
    (OpExtCall, ArgExtSym sid nm) => extSymIsBarrier sid nm
    _                             => False

||| O(1) local 5-bit effect row matching `UOp.Props.nodeLocalEffects`, resolving
||| `OpExtCall` via `resolveBuiltinSym` instead of linearly scanning `coreExtSyms`.
public export
fastNodeLocalEffects : TypeEnv -> (String -> Effects) -> UOpNode -> Effects
fastNodeLocalEffects tenv fnEff nd =
  case nd.op of
    OpGuard     => effCrash
    OpCrash     => effCrash
    OpLoop      => effDiverge
    OpWait      => effWait
    OpMemoForce => joinEff effCrash effDiverge
    OpApply     => joinEff effIO (joinEff effCrash effDiverge)
    OpDrop      => if hasEffectfulDrop tenv nd.ty then effIO else pureEff
    OpCall      => case nd.arg of ArgCall _ nm => fnEff nm; _ => effIO
    OpTailCall  => case nd.arg of ArgCall _ nm => fnEff nm; _ => effIO
    OpExtCall   =>
      case nd.arg of
        ArgExtSym sid nm =>
          case resolveBuiltinSym sid nm of
            Just bs => (builtinExtSym bs).effects
            Nothing => MkEffects True True True True True
        _ => MkEffects True True True True True
    _           => pureEff

hasAnyEff : Effects -> Bool
hasAnyEff e = e.io || e.crash || e.diverge || e.exit || e.wait

indexFns : Nat -> List FnGraph -> List (Nat, FnGraph)
indexFns _ [] = []
indexFns i (fg :: rest) = (i, fg) :: indexFns (S i) rest

buildNameIndex : List (Nat, FnGraph) -> SortedMap String Nat
buildNameIndex = foldl (\m, (i, fg) => insert fg.fnName i m) empty

addRevEdgeST : STIdTable s (List Nat) -> STBitSet s -> Nat -> Nat -> ST s ()
addRevEdgeST revCallers seenCallee caller callee =
  whenST (callee /= caller) (do
    seen <- testBitST seenCallee callee
    unlessST seen (do setBitST seenCallee callee; modifyIdTable revCallers callee (caller ::)))

-- O(V + E) reverse-worklist interprocedural effect & memory-write fixpoints

||| Exact interprocedural 5-bit effect fixpoint via `STWorklist Requeue` over
||| dense function indices, returning `SortedMap String Effects`.
public export
computeFnEffectsMap : TypeEnv -> List FnGraph -> SortedMap String Effects
computeFnEffectsMap _ [] = empty
computeFnEffectsMap tenv fns =
  let indexed = indexFns 0 fns; nFns = length indexed; nameToIdx = buildNameIndex indexed
  in runST (\s => do
       effTbl <- newSTIdTable {s} nFns pureEff; revCallers <- newSTIdTable nFns (the (List Nat) [])
       wl <- newSTWorklist nFns; seenCallee <- newSTBitSet nFns; locRef <- newSTRef pureEff
       forEachST indexed (\(i, fg) => do
         writeSTRef locRef pureEff; clearAllST seenCallee
         forEachST fg.nodes (\nd =>
           case (nd.op, nd.arg) of
             (OpCall,     ArgCall _ nm) => whenJustST (lookup nm nameToIdx) (addRevEdgeST revCallers seenCallee i)
             (OpTailCall, ArgCall _ nm) => whenJustST (lookup nm nameToIdx) (addRevEdgeST revCallers seenCallee i)
             _ => let e = fastNodeLocalEffects tenv (\_ => pureEff) nd
                  in whenST (hasAnyEff e) (modifySTRef locRef (\cur => joinEff cur e)))
         loc <- readSTRef locRef
         whenST (hasAnyEff loc) (do writeIdTable effTbl i loc; _ <- pushWorklist wl i; pure ()))
       drainWorklist (6 * nFns) wl (\v => do
         ev <- readIdTableOr effTbl v pureEff; cs <- readIdTableOr revCallers v []
         forEachST cs (\u => do
           eu <- readIdTableOr effTbl u pureEff
           let merged = joinEff eu ev
           whenST (merged /= eu) (do writeIdTable effTbl u merged; _ <- pushWorklist wl u; pure ())))
       outRef <- newSTRef (the (SortedMap String Effects) empty)
       forEachST indexed (\(i, fg) => do e <- readIdTableOr effTbl i pureEff; modifySTRef outRef (insert fg.fnName e))
       readSTRef outRef)

||| Exact interprocedural caller-memory-write fixpoint via `STWorklist VisitOnce`.
public export
computeFnWritesMemMap : List FnGraph -> SortedMap String Bool
computeFnWritesMemMap [] = empty
computeFnWritesMemMap fns =
  let indexed = indexFns 0 fns; nFns = length indexed; nameToIdx = buildNameIndex indexed
  in runST (\s => do
       revCallers <- newSTIdTable {s} nFns (the (List Nat) [])
       wl <- newVisitWorklist nFns; seenCallee <- newSTBitSet nFns; wrRef <- newSTRef False
       forEachST indexed (\(i, fg) => do
         writeSTRef wrRef False; clearAllST seenCallee
         forEachST fg.nodes (\nd => do
           whenST (nodeIsMemoryBarrier nd) (writeSTRef wrRef True)
           case (nd.op, nd.arg) of
             (OpCall,     ArgCall _ nm) => maybe (writeSTRef wrRef True) (addRevEdgeST revCallers seenCallee i) (lookup nm nameToIdx)
             (OpTailCall, ArgCall _ nm) => maybe (writeSTRef wrRef True) (addRevEdgeST revCallers seenCallee i) (lookup nm nameToIdx)
             _ => pure ())
         wr <- readSTRef wrRef; whenST wr (do _ <- pushWorklist wl i; pure ()))
       drainVisitOnce wl (\v => do cs <- readIdTableOr revCallers v []; pushAllWorklist wl cs)
       outRef <- newSTRef (the (SortedMap String Bool) empty)
       forEachST indexed (\(i, fg) => do w <- isVisited wl i; modifySTRef outRef (insert fg.fnName w))
       readSTRef outRef)

public export
computeFnWritesMem : List FnGraph -> List (String, Bool)
computeFnWritesMem fns =
  let wm = computeFnWritesMemMap fns
  in map (\fg => (fg.fnName, fromMaybe True (lookup fg.fnName wm))) fns

-- Effect-gated reachability DCE & O(N + R) dense ID compaction in `Linear.ST`

nodeRefRegions : UOpNode -> List RegionId
nodeRefRegions nd =
  case nd.arg of
    ArgRegion r => [r]; ArgJump r => [r]; ArgSwitch arms d => d :: map Builtin.snd arms
    ArgWait r c => [r, c]; ArgLambda _ r => [r]; ArgMemoDelay _ r => [r]
    ArgArrayBuild _ r => [r]; ArgRange _ r => [r]; ArgReduce _ r => [r]; ArgArrayUpdate r => [r]
    _ => []

isMustKeepStmt : TypeEnv -> (String -> Effects) -> (String -> Bool) -> UOpNode -> Bool
isMustKeepStmt tenv fnEff fnWrites nd =
  if hasAnyEff (fastNodeLocalEffects tenv fnEff nd) then True
  else case nd.op of
    OpStore => True; OpExchange => True; OpBarrier => True; OpMma => True; OpShuffle => True; OpAsyncCopy => True
    OpDup => True; OpDrop => True; OpReset => True; OpReuse => True; OpHole => True; OpFrameOp => True
    OpArrayBuild => True; OpRange => True; OpReduce => True; OpArrayUpdate => True
    OpCall => case nd.arg of ArgCall _ nm => fnWrites nm; _ => True
    OpExtCall =>
      case nd.arg of
        ArgExtSym sid nm =>
          case resolveBuiltinSym sid nm of
            Just bs => let sym = builtinExtSym bs in sym.mem == MemWrite || sym.flags.writesRc || hasAnyEff sym.effects
            Nothing => True
        _ => True
    _ => False

mapListDceST : (a -> ST s b) -> List a -> ST s (List b)
mapListDceST _ [] = pure []
mapListDceST f xs = do
  acc <- newSTRef (the (List b) [])
  forEachST xs (\x => do y <- f x; modifySTRef acc (y ::))
  map reverse (readSTRef acc)

remapArgRegionsST : STNatMap s RegionId -> ArgPayload -> ST s ArgPayload
remapArgRegionsST rm (ArgRegion r)        = map ArgRegion (lookupNatMapOr rm r r)
remapArgRegionsST rm (ArgJump r)          = map ArgJump (lookupNatMapOr rm r r)
remapArgRegionsST rm (ArgSwitch arms d)   = do
  arms' <- mapListDceST (\(k, r) => do r' <- lookupNatMapOr rm r r; pure (k, r')) arms
  d' <- lookupNatMapOr rm d d; pure (ArgSwitch arms' d')
remapArgRegionsST rm (ArgWait r c)        = do r' <- lookupNatMapOr rm r r; c' <- lookupNatMapOr rm c c; pure (ArgWait r' c')
remapArgRegionsST rm (ArgLambda cid r)    = map (ArgLambda cid) (lookupNatMapOr rm r r)
remapArgRegionsST rm (ArgMemoDelay f r)   = map (ArgMemoDelay f) (lookupNatMapOr rm r r)
remapArgRegionsST rm (ArgArrayBuild k r)  = map (ArgArrayBuild k) (lookupNatMapOr rm r r)
remapArgRegionsST rm (ArgRange ax r)      = map (ArgRange ax) (lookupNatMapOr rm r r)
remapArgRegionsST rm (ArgReduce op r)     = map (ArgReduce op) (lookupNatMapOr rm r r)
remapArgRegionsST rm (ArgArrayUpdate r)   = map ArgArrayUpdate (lookupNatMapOr rm r r)
remapArgRegionsST _  other                = pure other

pushIfInTbl : STNatMap s a -> STWorklist s VisitOnce -> Nat -> ST s ()
pushIfInTbl tbl wl k = do ok <- containsNatMap tbl k; whenST ok (do _ <- pushWorklist wl k; pure ())

||| Remove unreachable/pure-dead nodes & regions and compact surviving IDs densely.
||| Single-pass `STWorklist VisitOnce` BFS visits each live node & region at most once.
public export
dceAndCompactFn : TypeEnv -> (String -> Effects) -> (String -> Bool) -> FnGraph -> (FnGraph, Nat)
dceAndCompactFn tenv fnEff fnWrites fg =
  let nCap = foldl (\m, nd => max m (S nd.nodeId)) 0 fg.nodes
      rCap = foldl (\m, rn => max m (S rn.rgnId)) (S fg.root) fg.regions
  in runST (\s => do
       nodeTbl <- newSTNatMap {s} nCap; rgnTbl <- newSTNatMap rCap; rgnDefStmt <- newSTNatMap rCap
       forEachST fg.nodes (\nd => do
         insertNatMap nodeTbl nd.nodeId nd
         case (nd.op, nd.arg) of
           (OpJoin, ArgRegion jr) => insertNatMap rgnDefStmt jr nd.nodeId
           (OpLoop, ArgRegion lr) => insertNatMap rgnDefStmt lr nd.nodeId
           _                      => pure ())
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
                     _ => whenST (isMustKeepStmt tenv fnEff fnWrites nd) (do _ <- pushWorklist nodeWL sId; pure ()))))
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
       nMap <- newSTNatMap nCap; rMap <- newSTNatMap rCap
       keptN <- newSTVec (length fg.nodes); keptR <- newSTVec (length fg.regions)
       nextN <- newSTRef (the Nat 0); nextR <- newSTRef (the Nat 0)
       forEachST fg.nodes (\nd => do
         alive <- testBitST liveN nd.nodeId
         whenST alive (do idx <- readSTRef nextN; writeSTRef nextN (S idx); insertNatMap nMap nd.nodeId idx; _ <- pushSTVec keptN nd; pure ()))
       forEachST fg.regions (\rn => do
         alive <- testBitST liveR rn.rgnId
         whenST alive (do idx <- readSTRef nextR; writeSTRef nextR (S idx); insertNatMap rMap rn.rgnId idx; _ <- pushSTVec keptR rn; pure ()))
       kNodes <- toListSTVec keptN; kRgns <- toListSTVec keptR
       outN <- newSTVec (length kNodes); outR <- newSTVec (length kRgns)
       forEachST kNodes (\nd => do
         nid <- lookupNatMapOr nMap nd.nodeId nd.nodeId; hm <- lookupNatMapOr rMap nd.home nd.home
         ss <- mapListDceST (\u => lookupNatMapOr nMap u u) nd.src; ag <- remapArgRegionsST rMap nd.arg
         _ <- pushSTVec outN (MkUOpNode nid nd.op nd.flags nd.ty hm ss ag); pure ())
       forEachST kRgns (\rn => do
         rid <- lookupNatMapOr rMap rn.rgnId rn.rgnId
         par <- case rn.parent of Nothing => pure Nothing; Just p => map Just (lookupNatMapOr rMap p p)
         ps <- mapListDceST (\p => lookupNatMapOr nMap p p) rn.params
         stRev <- newSTRef (the (List UOpId) [])
         forEachST rn.stmts (\sId => do
           alive <- testBitST liveN sId
           whenST alive (do s' <- lookupNatMapOr nMap sId sId; modifySTRef stRev (s' ::)))
         ss <- map reverse (readSTRef stRev); tm <- lookupNatMapOr nMap rn.term rn.term
         _ <- pushSTVec outR (MkRegionNode rid par rn.kind ps ss tm); pure ())
       newRoot <- lookupNatMapOr rMap fg.root fg.root
       newNodes <- toListSTVec outN; newRgns <- toListSTVec outR
       pure (MkFnGraph fg.fnName fg.params fg.retTy newRoot newNodes newRgns, minus (length fg.nodes) (length newNodes)))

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
  Just cnd@(MkUOpNode _ OpCon 0 _ _ _ (ArgCon _ _ 0)) <- lookupNatMap nTbl cid | _ => pure False
  us <- lookupNatMapOr users cid []
  Just lca <- computeLcaST rFuel r seen depth nTbl rTbl us | Nothing => pure False
  ifST (lca == r) (pure False) (do
    Just path <- pathDownST rFuel rTbl r lca [] | Nothing => pure False
    dst <- pickDestST rTbl r path
    ifST (dst == r) (pure False) (do
      Just drn <- lookupNatMap rTbl dst | Nothing => pure False
      insertNatMap nTbl cid ({ home := dst } cnd)
      insertNatMap rTbl dst ({ stmts := cid :: drn.stmts } drn)
      pure True))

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
                 whenJustST mrnNow (\rnNow => insertNatMap rTbl r ({ stmts := kept } rnNow)))))
           ns' <- valuesNatMap nTbl; rs' <- valuesNatMap rTbl
           pure ({ nodes := ns', regions := rs' } fg)))
