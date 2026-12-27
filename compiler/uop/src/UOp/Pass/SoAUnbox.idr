-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Split non-escaping arrays of flat products into scalar columns before fusion.
module UOp.Pass.SoAUnbox

import Data.Bits
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Pass
import UOp.Pass.InlineGraph
import UOp.Pass.STTables
import public UOp.Pass.SoAUnboxTypes
import UOp.Pass.SoAUnboxPlan

%hide Prelude.(>>)
%default total

-- 1. Mutable `Linear.ST` Rewriter State

record RwST (0 s : Type) where
  constructor MkRwST
  nextNode   : STRef s (Bound Definitions)
  nextRgn    : STRef s (Bound Regions)
  newNodes   : STVec s UOpNode
  newRgns    : STVec s RegionNode
  stmtRepls  : STMap UOpId s (List UOpId)
  substMap   : STMap UOpId s UOpId
  deadNodes  : STSet UOpId s
  deadRgns   : STSet RegionId s
  peeledCons : STVec s UOpId

initRwST : STGraphIndex s -> ST s (RwST s)
initRwST gi = do
  nxtN <- newSTRef gi.nodeCap; nxtR <- newSTRef gi.rgnCap
  nVec <- newSTVec 32; rVec <- newSTVec 8
  sRep <- newSTNatMap gi.nodeCap; sMap <- newSTNatMap gi.nodeCap
  dN <- newSTBitSet gi.nodeCap; dR <- newSTBitSet gi.rgnCap; pC <- newSTVec 8
  pure (MkRwST nxtN nxtR nVec rVec sRep sMap dN dR pC)

pushRwCheckedST : RwST s -> CheckedNode role -> ST s UOpId
pushRwCheckedST rw cn = do _ <- pushSTVec rw.newNodes cn.node; pure cn.node.nodeId

allocRwPureST : RwST s -> (ty : Ty) -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
                {auto 0 ok : opRole (instructionOp ins) = RolePure} ->
                {auto 0 arity : Fits ins xs} -> {auto 0 result : Concludes ins ty} -> ST s UOpId
allocRwPureST rw ty home srcs ins {ok} = do nid <- allotST rw.nextNode; pushRwCheckedST rw (mkPureNode nid ty home srcs ins {ok})

allocRwStmtST : RwST s -> (ty : Ty) -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
                {auto 0 ok : opRole (instructionOp ins) = RoleStmt} ->
                {auto 0 arity : Fits ins xs} -> {auto 0 result : Concludes ins ty} -> ST s UOpId
allocRwStmtST rw ty home srcs ins {ok} = do nid <- allotST rw.nextNode; pushRwCheckedST rw (mkStmtNode nid ty home srcs ins {ok})

allocRwTermST : RwST s -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
                {auto 0 ok : opRole (instructionOp ins) = RoleTerm} ->
                {auto 0 arity : Fits ins xs} -> ST s UOpId
allocRwTermST rw home srcs ins {ok} = do nid <- allotST rw.nextNode; pushRwCheckedST rw (mkTermNode nid home srcs ins {ok})

-- 2. Per-Column `OpArrayBuild` Body Slicer (Zero `OpCon` Emitted)

mutual
  cloneBodyDepST : STMap UOpId s UOpNode -> RegionId -> RegionId -> Nat ->
                   UOpId -> STMap UOpId s UOpId -> RwST s -> ST s UOpId
  cloneBodyDepST _ _ _ Z u _ _ = pure u
  cloneBodyDepST nodeMap oldR newR (S fuel) u cmap rw = do
    mm <- lookupNatMap cmap u
    case mm of
      Just mapped => pure mapped
      Nothing => do
        mnd <- lookupNatMap nodeMap u
        case mnd of
          Nothing => pure u
          Just nd => ifST (nd.home /= oldR) (pure u) (case (nd.instr, nd.src) of
            (InstField sid 0 fidx, [baseId]) => do
              mbnd <- lookupNatMap nodeMap baseId
              case mbnd of
                Just bnd => case bnd.instr of
                  InstCon sid' 0 FreshCell =>
                    ifST (sid == sid')
                      (case listNth fidx bnd.src of
                        Just fArg => do res <- cloneBodyDepST nodeMap oldR newR fuel fArg cmap rw; insertNatMap cmap u res; pure res
                        Nothing   => cloneNormalST nodeMap oldR newR fuel nd cmap rw)
                      (cloneNormalST nodeMap oldR newR fuel nd cmap rw)
                  _ => cloneNormalST nodeMap oldR newR fuel nd cmap rw
                Nothing => cloneNormalST nodeMap oldR newR fuel nd cmap rw
            (InstTag, [baseId]) => do
              mbnd <- lookupNatMap nodeMap baseId
              case mbnd of
                Just bnd => case bnd.instr of
                  InstCon _ cid FreshCell => do
                    cId <- allocRwPureST rw (TInt W32 Unsigned) newR [] (InstConst (CBits W32 Unsigned (cast cid)))
                    insertNatMap cmap u cId; pure cId
                  _ => cloneNormalST nodeMap oldR newR fuel nd cmap rw
                Nothing => cloneNormalST nodeMap oldR newR fuel nd cmap rw
            _ => cloneNormalST nodeMap oldR newR fuel nd cmap rw)

  cloneNormalST : STMap UOpId s UOpNode -> RegionId -> RegionId -> Nat ->
                  UOpNode -> STMap UOpId s UOpId -> RwST s -> ST s UOpId
  cloneNormalST nodeMap oldR newR fuel nd cmap rw = do
    newSrcs <- remapSrcM (\u => cloneBodyDepST nodeMap oldR newR fuel u cmap rw) nd.src
    newId <- allotST rw.nextNode
    _ <- pushSTVec rw.newNodes (relabelNode newId newR nd newSrcs)
    insertNatMap cmap nd.nodeId newId; pure newId

emitFieldChainST : RegionId -> UOpId -> List Nat -> FlatTree -> RwST s -> ST s (UOpId, List UOpId)
emitFieldChainST home startId startPath startTree rw = do
  out <- newSTVec 4; cur <- go startId startPath startTree out; fs <- toListSTVec out; pure (cur, fs)
  where
    go : UOpId -> List Nat -> FlatTree -> STVec s UOpId -> ST s UOpId
    go curId []        _            _   = pure curId
    go curId (f :: fs) (FTSum sid ts) out = case stepFieldList 0 f ts of
      Nothing => pure curId
      Just (_, subTree) => do
        fId <- allocRwStmtST rw (flatTreeTy subTree) home [curId] (InstField sid 0 f)
        _ <- pushSTVec out fId; go fId fs subTree out
    go curId _ _ _ = pure curId

resolveLeafInBodyST : STMap UOpId s UOpNode -> RegionId -> RegionId -> Nat ->
                      UOpId -> List Nat -> FlatTree ->
                      STMap UOpId s UOpId -> STVec s UOpId -> RwST s -> ST s UOpId
resolveLeafInBodyST _ _ _ Z curId _ _ _ _ _ = pure curId
resolveLeafInBodyST nodeMap oldR newR (S fuel) curId [] _ cmap _ rw =
  cloneBodyDepST nodeMap oldR newR (S fuel) curId cmap rw
resolveLeafInBodyST nodeMap oldR newR (S fuel) curId path@(f :: rest) curTree cmap extraFields rw = do
  mnd <- lookupNatMap nodeMap curId
  case mnd of
    Nothing => fallback curId
    Just nd => case (nd.instr, nd.src) of
      (InstCon sid 0 FreshCell, args) => case curTree of
        FTSum sid' ts => ifST (sid == sid')
          (case (listNth f args, stepFieldList 0 f ts) of
            (Just childId, Just (_, subT)) => resolveLeafInBodyST nodeMap oldR newR fuel childId rest subT cmap extraFields rw
            _ => fallback curId)
          (fallback curId)
        _ => fallback curId
      (InstWhere, [condId, tId, eId]) =>
        ifST (nd.home == oldR)
          (do c' <- cloneBodyDepST nodeMap oldR newR (S fuel) condId cmap rw
              t' <- resolveLeafInBodyST nodeMap oldR newR fuel tId path curTree cmap extraFields rw
              e' <- resolveLeafInBodyST nodeMap oldR newR fuel eId path curTree cmap extraFields rw
              let leafTy = case projectFieldPath 0 path curTree of Just (ProjLeaf _ sTy _) => sTy; _ => nd.ty
              allocRwPureST rw leafTy newR [c', t', e'] InstWhere)
          (fallback curId)
      (InstField sid 0 f0, [baseId]) => do
        mbnd <- lookupNatMap nodeMap baseId
        case mbnd of
          Just bnd => case bnd.instr of
            InstCon sid' 0 FreshCell =>
              ifST (sid == sid')
                (maybe (fallback curId) (\fArg => resolveLeafInBodyST nodeMap oldR newR fuel fArg path curTree cmap extraFields rw) (listNth f0 bnd.src))
                (fallback curId)
            _ => fallback curId
          Nothing => fallback curId
      _ => fallback curId
  where
    fallback : UOpId -> ST s UOpId
    fallback baseOld = do
      baseCloned <- cloneBodyDepST nodeMap oldR newR (S fuel) baseOld cmap rw
      (leafId, fChain) <- emitFieldChainST newR baseCloned path curTree rw
      forEachST fChain (\fi => do _ <- pushSTVec extraFields fi; pure ())
      pure leafId

buildColumnArrayNodeST : STGraphIndex s -> Nat -> RegionId -> (rank : Nat) -> Columns rank -> RegionNode ->
                         UOpId -> (exts : List UOpId) -> (0 exact : rank = length exts) -> FlatTree -> SoAColumn -> RwST s -> ST s UOpId
buildColumnArrayNodeST gi nodeBound homeRgn rank layout oldBody retVal exts exact rootTree col rw = do
  newR <- allotST rw.nextRgn
  cmap <- newSTNatMap gi.nodeCap
  args <- mapListST (traverseBlockArg (\u => do
    fresh <- allotST rw.nextNode
    insertNatMap cmap u fresh
    pure fresh)) oldBody.args
  bodyStart <- readSTRef rw.nextNode
  extraFields <- newSTVec 8
  leafId <- resolveLeafInBodyST gi.nodeMap oldBody.rgnId newR nodeBound retVal col.fieldPath rootTree cmap extraFields rw
  curMax <- readSTRef rw.nextNode
  seen <- newSTBitSet curMax
  bStmts <- newSTVec (length oldBody.stmts)
  forEachST oldBody.stmts (\s => do
    mm <- lookupNatMap cmap s
    whenJustST mm (\m => whenST (not (within bodyStart m)) (do
      was <- testBitST seen m; unlessST was (do setBitST seen m; _ <- pushSTVec bStmts m; pure ()))))
  baseStmts <- toListSTVec bStmts; exF <- toListSTVec extraFields
  termId <- allocRwTermST rw newR [leafId] InstReturn
  _ <- pushSTVec rw.newRgns (MkRegionNode newR (Just homeRgn) RgnArrayBody args [] (baseStmts ++ exF) termId)
  allocRwStmtST rw (columnTy layout col.scalarTy) homeRgn exts (InstArrayBuild rank newR) {arity = exact}

-- 3. Column Root, View, Read, Store, Drop & Dup Rewriters

-- Views follow the replacement spine, reads index that same row.
bindColumnsST : STMap UOpId s (Slots UOpId) -> RwST s -> UOpId -> List UOpId -> ST s ()
bindColumnsST rows rw u ids = do
  insertNatMap rows u (slotsOf ids)
  insertNatMap rw.stmtRepls u ids
  setBitST rw.deadNodes u

emitColumnsST : STGraphIndex s -> Nat -> SoAPlan -> STMap UOpId s (Slots UOpId) -> RwST s -> ST s (List UOpId)
emitColumnsST gi nodeBound plan rows rw = case plan.arrKind of
  AKBuild rank layout body retVal exts exact => do
    let cols = plan.product.columns
    colIds <- mapListST (\c =>
      buildColumnArrayNodeST gi nodeBound plan.homeRgn rank layout body retVal exts exact plan.product.tree c rw) cols
    bNodes <- lookupNatMapOr gi.rgnNodesMap body.rgnId []
    forEachST bNodes (\bn => setBitST rw.deadNodes bn.nodeId)
    setBitST rw.deadRgns body.rgnId
    bindColumnsST rows rw plan.rootId colIds
    forEachST plan.views $ \vi => do
      parentCols <- lookupNatMapOr rw.stmtRepls vi.parentArr []
      ids <- mapListST (\(c, p) => allocRwStmtST rw (TArray vi.outRank c.scalarTy) vi.home
                         (p :: vi.tailSrcs) (InstArrayView vi.outRank) {arity = vi.exact}) (zip cols parentCols)
      bindColumnsST rows rw vi.viewId ids
    pure colIds

rewriteAllReadsST : List SoAColumn -> STMap UOpId s (Slots UOpId) -> List ElemReadInfo -> RwST s -> ST s Nat
rewriteAllReadsST cols rows rs rw = do
  let meta = slotsOf cols
  readMap <- newSTNatMap (length cols)
  foldListST (\count, ri => do
    row <- lookupNatMap rows ri.arrOrViewId
    rev <- foldListST (\acc, lp => do
      let ci = lp.colIdx
      False <- containsNatMap readMap ci | True => pure acc
      let Just cArr = row >>= slotAt ci | Nothing => pure acc
      let Just cMeta = slotAt ci meta | Nothing => pure acc
      rid <- ifST ri.isLoad
        (allocRwStmtST rw cMeta.scalarTy ri.home (cArr :: ri.idxSrcs) InstLoad {result = Refl})
        (allocRwStmtST rw cMeta.scalarTy ri.home (cArr :: ri.idxSrcs) InstArrayIndex {result = Refl})
      insertNatMap readMap ci rid
      pure (rid :: acc)) [] ri.leaves
    insertNatMap rw.stmtRepls ri.readId (reverse rev)
    forEachST ri.leaves (\lp => do
      nr <- lookupNatMapOr readMap lp.colIdx lp.projNodeId
      insertNatMap rw.substMap lp.projNodeId nr; insertNatMap rw.stmtRepls lp.projNodeId []; setBitST rw.deadNodes lp.projNodeId)
    -- Retire just this read's keys after its last projection has claimed them.
    forEachST ri.leaves (\lp => deleteNatMap readMap lp.colIdx)
    forEachST ri.deadFields (\df => do insertNatMap rw.stmtRepls df []; setBitST rw.deadNodes df)
    setBitST rw.deadNodes ri.readId
    pure (count + length ri.leaves)) 0 rs

resolveLeafInStoreST : STMap UOpId s UOpNode -> RegionId -> Nat -> UOpId -> List Nat -> FlatTree -> RwST s -> ST s (UOpId, List UOpId)
resolveLeafInStoreST _ _ Z curId _ _ _ = pure (curId, [])
resolveLeafInStoreST _ _ (S _) curId [] _ _ = pure (curId, [])
resolveLeafInStoreST nodeMap home (S fuel) curId path@(f :: rest) curTree rw = do
  mnd <- lookupNatMap nodeMap curId
  case mnd of
    Nothing => emitFieldChainST home curId path curTree rw
    Just nd => case (nd.instr, nd.src) of
      (InstCon sid 0 FreshCell, args) => case curTree of
        FTSum sid' ts => ifST (sid == sid')
          (case (listNth f args, stepFieldList 0 f ts) of
            (Just childId, Just (_, subT)) => do _ <- pushSTVec rw.peeledCons curId; resolveLeafInStoreST nodeMap home fuel childId rest subT rw
            _ => emitFieldChainST home curId path curTree rw)
          (emitFieldChainST home curId path curTree rw)
        _ => emitFieldChainST home curId path curTree rw
      _ => emitFieldChainST home curId path curTree rw

rewriteAllStoresST : STMap UOpId s UOpNode -> Nat -> FlatProduct -> List UOpId -> List StoreInfo -> RwST s -> ST s ()
rewriteAllStoresST nodeMap bound fp rootCols ss rw = forEachST ss (\si => do
  exF <- newSTVec 8
  siL <- mapListST (\(c, cArr) => do
    (leafId, fIds) <- resolveLeafInStoreST nodeMap si.home bound si.valId c.fieldPath fp.tree rw
    forEachST fIds (\f => do _ <- pushSTVec exF f; pure ())
    allocRwStmtST rw TUnit si.home [cArr, si.idxId, leafId] InstStore) (zip fp.columns rootCols)
  ef <- toListSTVec exF
  -- A sequenced store can also supply Unit to a later consumer.
  case siL of
    [] => pure ()
    u :: _ => insertNatMap rw.substMap si.storeId u
  insertNatMap rw.stmtRepls si.storeId (ef ++ siL); setBitST rw.deadNodes si.storeId)

rewritePerColOpST : List UOpId -> List a -> (a -> UOpId) -> (a -> UOpId -> ST s UOpId) -> RwST s -> ST s ()
rewritePerColOpST rootCols xs getId emitOne rw = forEachST xs (\x => do
  idL <- mapListST (emitOne x) rootCols
  let oid = getId x
  insertNatMap rw.stmtRepls oid idL; setBitST rw.deadNodes oid)

-- 4. Dead Peeled-`OpCon` Pruner & Plan Application

pruneDeadPeeledConsST : Bound Definitions -> List UOpId -> FnGraph -> ST s FnGraph
pruneDeadPeeledConsST _ [] fg = pure fg
pruneDeadPeeledConsST nCap peeled fg0 = do
  used <- newSTBitSet nCap; dead <- newSTBitSet nCap
  nodesRef <- newSTRef fg0.nodes; rgnsRef <- newSTRef fg0.regions; candsRef <- newSTRef peeled
  whileFuelST (S (length peeled)) (do
    cands <- readSTRef candsRef
    ifST (isNil cands) (pure False) (do
      curNodes <- readSTRef nodesRef; clearAllST used; clearAllST dead; anyD <- newSTRef False
      forEachST curNodes (\nd => forEachST nd.src (setBitST used))
      remVec <- newSTVec (length cands)
      forEachST cands (\u => do
        isU <- testBitST used u
        ifST isU (do _ <- pushSTVec remVec u; pure ()) (do setBitST dead u; writeSTRef anyD True))
      hasD <- readSTRef anyD
      ifST (not hasD) (pure False) (do
        nOut <- newSTVec (length curNodes)
        forEachST curNodes (\nd => do isD <- testBitST dead nd.nodeId; unlessST isD (do _ <- pushSTVec nOut nd; pure ()))
        curRgns <- readSTRef rgnsRef; rOut <- newSTVec (length curRgns)
        forEachST curRgns (\rn => do
          sOut <- newSTVec (length rn.stmts)
          forEachST rn.stmts (\s => do isD <- testBitST dead s; unlessST isD (do _ <- pushSTVec sOut s; pure ()))
          ss <- toListSTVec sOut; _ <- pushSTVec rOut (retainBindings rn ss); pure ())
        n1 <- toListSTVec nOut; r1 <- toListSTVec rOut; c1 <- toListSTVec remVec
        writeSTRef nodesRef n1; writeSTRef rgnsRef r1; writeSTRef candsRef c1; pure True)))
  ns <- readSTRef nodesRef; rs <- readSTRef rgnsRef; pure ({ nodes := ns, regions := rs } fg0)

applySoAPlanST : FnGraph -> STGraphIndex s -> SoAPlan -> ST s (FnGraph, SoAStats)
applySoAPlanST fg gi plan = do
  let nodeBound = S (length fg.nodes)
  rw <- initRwST gi
  arrCols <- newSTNatMap gi.nodeCap
  rootCols <- emitColumnsST gi nodeBound plan arrCols rw
  readsRw <- rewriteAllReadsST plan.product.columns arrCols plan.reads rw
  rewriteAllStoresST gi.nodeMap nodeBound plan.product rootCols plan.stores rw
  rewritePerColOpST rootCols plan.drops (.dropId) (\dr, c => allocRwStmtST rw TUnit dr.home [c] (InstDrop dr.dropKind)) rw
  rewritePerColOpST rootCols plan.dups  (.dupId)  (\dp, c => allocRwStmtST rw TUnit dp.home [c] InstDup) rw
  newN <- toListSTVec rw.newNodes; newR <- toListSTVec rw.newRgns; peeled <- toListSTVec rw.peeledCons
  allNVec <- newSTVec (length fg.nodes + length newN)
  let push = \nd => do
        ss <- remapSrcM (\u => lookupNatMapOr rw.substMap u u) nd.src
        _ <- pushSTVec allNVec (withNodeSrc nd ss)
        pure ()
  forEachST fg.nodes (\nd => do
    isD <- testBitST rw.deadNodes nd.nodeId
    unlessST isD (push nd))
  forEachST newN push
  allRVec <- newSTVec (length fg.regions + length newR)
  forEachST fg.regions (\rn => do
    isD <- testBitST rw.deadRgns rn.rgnId
    unlessST isD (do
      out <- expandStmtsST (\u => lookupNatMapOr rw.stmtRepls u [u]) rn
      _ <- pushSTVec allRVec out; pure ()))
  forEachST newR (\rn => do _ <- pushSTVec allRVec rn; pure ())
  allNodes <- toListSTVec allNVec; allRgns <- toListSTVec allRVec; curCap <- readSTRef rw.nextNode
  fgClean <- pruneDeadPeeledConsST curCap peeled ({ nodes := allNodes, regions := allRgns } fg)
  pure (fgClean, MkSoAStats 1 (length rootCols) readsRw (length plan.drops) 0)

export
data Unboxed : {0 imports : RustRegistry} -> (0 input : VerifiedModule PhPostDefunc imports) -> Type where
  ColumnsReady : {0 input : VerifiedModule PhPostDefunc imports} -> UIRModule -> SoAStats -> Unboxed input

export unboxedModule : {0 m : VerifiedModule PhPostDefunc imports} -> Unboxed m -> UIRModule
unboxedModule (ColumnsReady out _) = out

export unboxedStats : {0 m : VerifiedModule PhPostDefunc imports} -> Unboxed m -> SoAStats
unboxedStats (ColumnsReady _ stats) = stats

-- Each split consumes a distinct original build. New columns are scalar.
-- Re-read uses after each change, including earlier declined roots.
unbox : List (Nat, List (List Ty)) -> STRef s SoAStats -> (f : FnGraph) -> Candidate -> ST s (Edit Nothing PhPostDefunc plain f)
unbox sums stats f = go f.nodes f keep
  where
    go : List UOpNode -> FnGraph -> Edit Nothing PhPostDefunc plain f -> Candidate -> ST s (Edit Nothing PhPostDefunc plain f)
    go [] _ edit _ = pure edit
    go (_ :: left) fg edit c = do
      gi <- buildGraphIndexST fg
      (Just plan, _) <- findFirstSoAPlanST sums gi c
        | (Nothing, n) => do modifySTRef stats (\st => { candidatesDeclined $= (+ n) } st); pure edit
      (g, delta) <- applySoAPlanST fg gi plan
      modifySTRef stats (addSoAStats delta)
      let out = offer g
      let Just next = firstCandidate sums g.nodes | Nothing => pure out
      go left g out next

export
runSoAUnbox : (0 src : SourceGraph hw imports) -> {0 m : VerifiedModule PhPostDefunc imports} ->
              (1 job : Pipeline.Start ColumnsAt () m) ->
              Change src Nothing PhPostDefunc PhPostDefunc m.mod (\(r : Unboxed m) => unboxedModule r)
runSoAUnbox {hw} src job = takeInput job (\(Given checked) => runST (\s => do
    stats <- newSTRef {s} zeroSoAStats
    done <- sweep {stable = \f => firstCandidate checked.mod.sums f.nodes = Nothing} {task = \_ => Candidate}
                  src Nothing PhPostDefunc checked.mod (\f => pure (planned (firstCandidate checked.mod.sums f.nodes)))
                  (unbox checked.mod.sums stats) (\_ => pure ())
    pure (Revised (ColumnsReady (output done) !(readSTRef stats)) (evidence done))))
