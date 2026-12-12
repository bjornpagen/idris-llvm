-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Zero-allocation `Linear.ST` Struct-of-Arrays (SoA) column rewriter
||| (`applySoAPlanST`), per-column `OpArrayBuild` body slicer, and dead
||| peeled-`OpCon` pruner for `UOp.Pass.SoAUnbox`.
module UOp.Pass.SoAUnboxApply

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
import UOp.Pass.STTables
import UOp.Pass.SoAUnboxTypes
import UOp.Pass.SoAUnboxPlan

%hide Prelude.(>>)
%default total

-- 1. Mutable `Linear.ST` Rewriter State

record RwST (0 s : Type) where
  constructor MkRwST
  nextNode   : STRef s UOpId
  nextRgn    : STRef s RegionId
  newNodes   : STVec s UOpNode
  newRgns    : STVec s RegionNode
  stmtRepls  : STNatMap s (List UOpId)
  substMap   : STNatMap s UOpId
  deadNodes  : STBitSet s
  deadRgns   : STBitSet s
  peeledCons : STVec s UOpId

initRwST : STGraphIndex s -> ST s (RwST s)
initRwST gi = do
  nxtN <- newSTRef gi.nodeCap; nxtR <- newSTRef gi.rgnCap
  nVec <- newSTVec 32; rVec <- newSTVec 8
  sRep <- newSTNatMap gi.nodeCap; sMap <- newSTNatMap gi.nodeCap
  dN <- newSTBitSet gi.nodeCap; dR <- newSTBitSet gi.rgnCap; pC <- newSTVec 8
  pure (MkRwST nxtN nxtR nVec rVec sRep sMap dN dR pC)

allocRwIdST : RwST s -> ST s UOpId
allocRwIdST rw = do nid <- readSTRef rw.nextNode; writeSTRef rw.nextNode (S nid); pure nid

pushRwCheckedST : RwST s -> CheckedNode role -> ST s UOpId
pushRwCheckedST rw cn = do _ <- pushSTVec rw.newNodes cn.node; pure cn.node.nodeId

allocRwParamST : RwST s -> Ty -> RegionId -> Nat -> OwnershipMode -> ST s UOpId
allocRwParamST rw ty home slot mode = do nid <- allocRwIdST rw; pushRwCheckedST rw (mkParamNode nid ty home slot mode)

allocRwPureST : RwST s -> Bits16 -> Ty -> RegionId -> List UOpId -> (ins : Instruction) ->
                {auto 0 ok : opRole (instructionOp ins) = RolePure} -> ST s UOpId
allocRwPureST rw fl ty home srcs ins {ok} = do nid <- allocRwIdST rw; pushRwCheckedST rw (mkPureNode nid fl ty home srcs ins {ok})

allocRwStmtST : RwST s -> Bits16 -> Ty -> RegionId -> List UOpId -> (ins : Instruction) ->
                {auto 0 ok : opRole (instructionOp ins) = RoleStmt} -> ST s UOpId
allocRwStmtST rw fl ty home srcs ins {ok} = do nid <- allocRwIdST rw; pushRwCheckedST rw (mkStmtNode nid fl ty home srcs ins {ok})

allocRwTermST : RwST s -> Bits16 -> Ty -> RegionId -> List UOpId -> (ins : Instruction) ->
                {auto 0 ok : opRole (instructionOp ins) = RoleTerm} ->
                {auto 0 trOk : InstTrustedUnreachable ins} -> ST s UOpId
allocRwTermST rw fl ty home srcs ins {ok} {trOk} = do nid <- allocRwIdST rw; pushRwCheckedST rw (mkTermNode nid fl ty home srcs ins {ok} {trOk})

cloneRwNodeST : RwST s -> RegionId -> List UOpId -> UOpNode -> ST s UOpId
cloneRwNodeST rw home srcs nd = do
  nid <- allocRwIdST rw
  _ <- pushSTVec rw.newNodes ({ nodeId := nid, home := home, src := srcs } nd)
  pure nid

allocRwRgnIdST : RwST s -> ST s RegionId
allocRwRgnIdST rw = do rid <- readSTRef rw.nextRgn; writeSTRef rw.nextRgn (S rid); pure rid

-- 2. Per-Column `OpArrayBuild` Body Slicer (Zero `OpCon` Emitted)

mutual
  cloneBodyDepST : STNatMap s UOpNode -> RegionId -> RegionId -> Nat ->
                   UOpId -> STNatMap s UOpId -> RwST s -> ST s UOpId
  cloneBodyDepST _ _ _ Z u _ _ = pure u
  cloneBodyDepST nodeMap oldR newR (S fuel) u cmap rw = do
    mm <- lookupNatMap cmap u
    case mm of
      Just mapped => pure mapped
      Nothing => do
        mnd <- lookupNatMap nodeMap u
        case mnd of
          Nothing => pure u
          Just nd => ifST (nd.home /= oldR) (pure u) (case (nd.op, nd.arg, nd.src) of
            (OpField, ArgField sid 0 fidx, [baseId]) => do
              mbnd <- lookupNatMap nodeMap baseId
              case mbnd of
                Just bnd => case (bnd.op, bnd.arg) of
                  (OpCon, ArgCon sid' 0 0) =>
                    ifST (sid == sid')
                      (case listNth fidx bnd.src of
                        Just fArg => do res <- cloneBodyDepST nodeMap oldR newR fuel fArg cmap rw; insertNatMap cmap u res; pure res
                        Nothing   => cloneNormalST nodeMap oldR newR fuel nd cmap rw)
                      (cloneNormalST nodeMap oldR newR fuel nd cmap rw)
                  _ => cloneNormalST nodeMap oldR newR fuel nd cmap rw
                Nothing => cloneNormalST nodeMap oldR newR fuel nd cmap rw
            (OpTag, ArgNone, [baseId]) => do
              mbnd <- lookupNatMap nodeMap baseId
              case mbnd of
                Just bnd => case (bnd.op, bnd.arg) of
                  (OpCon, ArgCon _ cid 0) => do
                    cId <- allocRwPureST rw 0 (TInt W32 Unsigned) newR [] (InstConst (CBits W32 Unsigned (cast cid)))
                    insertNatMap cmap u cId; pure cId
                  _ => cloneNormalST nodeMap oldR newR fuel nd cmap rw
                Nothing => cloneNormalST nodeMap oldR newR fuel nd cmap rw
            _ => cloneNormalST nodeMap oldR newR fuel nd cmap rw)

  cloneNormalST : STNatMap s UOpNode -> RegionId -> RegionId -> Nat ->
                  UOpNode -> STNatMap s UOpId -> RwST s -> ST s UOpId
  cloneNormalST nodeMap oldR newR fuel nd cmap rw = do
    newSrcs <- cloneBodyDepListST nodeMap oldR newR fuel nd.src cmap rw
    newId <- cloneRwNodeST rw newR newSrcs nd
    insertNatMap cmap nd.nodeId newId; pure newId

  cloneBodyDepListST : STNatMap s UOpNode -> RegionId -> RegionId -> Nat ->
                       List UOpId -> STNatMap s UOpId -> RwST s -> ST s (List UOpId)
  cloneBodyDepListST _ _ _ _ [] _ _ = pure []
  cloneBodyDepListST nodeMap oldR newR fuel (s :: ss) cmap rw = do
    s' <- cloneBodyDepST nodeMap oldR newR fuel s cmap rw
    map (s' ::) (cloneBodyDepListST nodeMap oldR newR fuel ss cmap rw)

emitFieldChainST : RegionId -> UOpId -> List Nat -> FlatTree -> RwST s -> ST s (UOpId, List UOpId)
emitFieldChainST home startId startPath startTree rw = do
  out <- newSTVec 4; cur <- go startId startPath startTree out; fs <- toListSTVec out; pure (cur, fs)
  where
    go : UOpId -> List Nat -> FlatTree -> STVec s UOpId -> ST s UOpId
    go curId []        _            _   = pure curId
    go curId (f :: fs) (FTSum sid ts) out = case stepFieldList 0 f ts of
      Nothing => pure curId
      Just (_, subTree) => do
        fId <- allocRwPureST rw 0 (flatTreeTy subTree) home [curId] (InstField sid 0 f)
        _ <- pushSTVec out fId; go fId fs subTree out
    go curId _ _ _ = pure curId

resolveLeafInBodyST : STNatMap s UOpNode -> RegionId -> RegionId -> Nat ->
                      UOpId -> List Nat -> FlatTree ->
                      STNatMap s UOpId -> STVec s UOpId -> RwST s -> ST s UOpId
resolveLeafInBodyST _ _ _ Z curId _ _ _ _ _ = pure curId
resolveLeafInBodyST nodeMap oldR newR (S fuel) curId [] _ cmap _ rw =
  cloneBodyDepST nodeMap oldR newR (S fuel) curId cmap rw
resolveLeafInBodyST nodeMap oldR newR (S fuel) curId path@(f :: rest) curTree cmap extraFields rw = do
  mnd <- lookupNatMap nodeMap curId
  case mnd of
    Nothing => pure curId
    Just nd => case (nd.op, nd.arg, nd.src) of
      (OpCon, ArgCon sid 0 0, args) => case curTree of
        FTSum sid' ts => ifST (sid == sid')
          (case (listNth f args, stepFieldList 0 f ts) of
            (Just childId, Just (_, subT)) => resolveLeafInBodyST nodeMap oldR newR fuel childId rest subT cmap extraFields rw
            _ => fallback curId)
          (fallback curId)
        _ => fallback curId
      (OpWhere, ArgNone, [condId, tId, eId]) =>
        ifST (nd.home == oldR)
          (do c' <- cloneBodyDepST nodeMap oldR newR (S fuel) condId cmap rw
              t' <- resolveLeafInBodyST nodeMap oldR newR fuel tId path curTree cmap extraFields rw
              e' <- resolveLeafInBodyST nodeMap oldR newR fuel eId path curTree cmap extraFields rw
              let leafTy = case projectFieldPath 0 path curTree of Just (ProjLeaf _ sTy _) => sTy; _ => nd.ty
              allocRwPureST rw nd.flags leafTy newR [c', t', e'] InstWhere)
          (fallback curId)
      (OpField, ArgField sid 0 f0, [baseId]) => do
        mbnd <- lookupNatMap nodeMap baseId
        case mbnd of
          Just bnd => case (bnd.op, bnd.arg) of
            (OpCon, ArgCon sid' 0 0) =>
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

buildColumnArrayNodeST : STGraphIndex s -> Nat -> RegionId -> Nat -> RegionId ->
                         UOpId -> List UOpId -> FlatTree -> SoAColumn -> RwST s -> ST s UOpId
buildColumnArrayNodeST gi nodeBound homeRgn rank oldBodyR retVal exts rootTree col rw = do
  mBody <- lookupNatMap gi.rgnMap oldBodyR
  case mBody of
    Nothing => pure 0
    Just oldBody => do
      newR <- allocRwRgnIdST rw; cmap <- newSTNatMap gi.nodeCap; pVec <- newSTVec (length oldBody.params)
      slotRef <- newSTRef (the Nat 0)
      forEachST oldBody.params (\p => do
        slot0 <- readSTRef slotRef; writeSTRef slotRef (S slot0)
        mpnd <- lookupNatMap gi.nodeMap p
        let (ty, slot, mode) = case mpnd of
              Just pnd => case pnd.instr of
                InstParam sl m => (pnd.ty, sl, m)
                _              => (pnd.ty, slot0, UOp.ExtSym.Borrow)
              Nothing => (TInt W64 Signed, slot0, UOp.ExtSym.Borrow)
        np <- allocRwParamST rw ty newR slot mode
        insertNatMap cmap p np; _ <- pushSTVec pVec np; pure ())
      newParams <- toListSTVec pVec; bodyStartId <- readSTRef rw.nextNode; extraFields <- newSTVec 8
      leafId <- resolveLeafInBodyST gi.nodeMap oldBodyR newR nodeBound retVal col.fieldPath rootTree cmap extraFields rw
      curMax <- readSTRef rw.nextNode; seen <- newSTBitSet curMax; bStmts <- newSTVec (length oldBody.stmts)
      forEachST oldBody.stmts (\s => do
        mm <- lookupNatMap cmap s
        whenJustST mm (\m => whenST (m >= bodyStartId) (do
          was <- testBitST seen m; unlessST was (do setBitST seen m; _ <- pushSTVec bStmts m; pure ()))))
      baseStmts <- toListSTVec bStmts; exF <- toListSTVec extraFields
      termId <- allocRwTermST rw 0 TUnit newR [leafId] InstReturn
      _ <- pushSTVec rw.newRgns (mkChildRegion newR homeRgn RgnArrayBody newParams (baseStmts ++ exF) termId)
      allocRwStmtST rw 0 (TArray rank col.scalarTy) homeRgn exts (InstArrayBuild rank newR)

-- 3. Column Root, View, Read, Store, Drop & Dup Rewriters

emitRootColumnsST : STGraphIndex s -> Nat -> SoAPlan -> RwST s -> ST s (List UOpId)
emitRootColumnsST gi nodeBound plan rw = case plan.arrKind of
  AKBuild rank bodyR retVal exts => do
    cVec <- newSTVec (length plan.product.columns)
    forEachST plan.product.columns (\c => do
      cid <- buildColumnArrayNodeST gi nodeBound plan.homeRgn rank bodyR retVal exts plan.product.tree c rw
      _ <- pushSTVec cVec cid; pure ())
    colIds <- toListSTVec cVec
    bNodes <- lookupNatMapOr gi.rgnNodesMap bodyR []
    forEachST bNodes (\bn => setBitST rw.deadNodes bn.nodeId)
    setBitST rw.deadRgns bodyR; setBitST rw.deadNodes plan.rootId; insertNatMap rw.stmtRepls plan.rootId colIds
    pure colIds
  AKAlloc ak _ cntId => do
    cVec <- newSTVec (length plan.product.columns)
    forEachST plan.product.columns (\c => do
      cid <- allocRwStmtST rw 0 (colArrayTy plan.arrKind c.scalarTy) plan.homeRgn [cntId] (InstAlloc ak)
      _ <- pushSTVec cVec cid; pure ())
    colIds <- toListSTVec cVec
    setBitST rw.deadNodes plan.rootId; insertNatMap rw.stmtRepls plan.rootId colIds; pure colIds

emitColumnViewsST : List SoAColumn -> List ViewInfo -> STNatMap s (List UOpId) -> RwST s -> ST s ()
emitColumnViewsST cols vs arrCols rw = forEachST vs (\vi => do
  parentCols <- lookupNatMapOr arrCols vi.parentArr []
  vVec <- newSTVec (length cols)
  forEachST (zip cols parentCols) (\(c, p) => do
    vid <- allocRwPureST rw vi.flags (TArray vi.outRank c.scalarTy) vi.home (p :: vi.tailSrcs) (InstArrayView vi.outRank)
    _ <- pushSTVec vVec vid; pure ())
  viewCols <- toListSTVec vVec
  setBitST rw.deadNodes vi.viewId; insertNatMap rw.stmtRepls vi.viewId viewCols; insertNatMap arrCols vi.viewId viewCols)

distinctColIdxs : List LeafProjection -> List Nat
distinctColIdxs ls = reverse (foldl (\acc, lp => if elem lp.colIdx acc then acc else lp.colIdx :: acc) [] ls)

rewriteAllReadsST : STGraphIndex s -> List SoAColumn -> STNatMap s (List UOpId) -> List ElemReadInfo -> RwST s -> ST s Nat
rewriteAllReadsST gi cols arrCols rs rw = do
  cntRef <- newSTRef (the Nat 0)
  forEachST rs (\ri => do
    colArrs <- lookupNatMapOr arrCols ri.arrOrViewId []
    let reqCols = distinctColIdxs ri.leaves
    readMap <- newSTNatMap (length cols); rIdsVec <- newSTVec (length reqCols)
    forEachST reqCols (\ci => case (listNth ci colArrs, listNth ci cols) of
      (Just cArr, Just cMeta) => do
        rid <- ifST ri.isLoad
          (allocRwStmtST rw ri.flags cMeta.scalarTy ri.home (cArr :: ri.idxSrcs) (InstLoad LoadBorrow))
          (allocRwPureST rw ri.flags cMeta.scalarTy ri.home (cArr :: ri.idxSrcs) InstArrayIndex)
        insertNatMap readMap ci rid; _ <- pushSTVec rIdsVec rid; pure ()
      _ => pure ())
    readIds <- toListSTVec rIdsVec
    inStmts <- testBitST gi.stmtBits ri.readId
    ifST (ri.isLoad || inStmts)
      (do insertNatMap rw.stmtRepls ri.readId readIds
          forEachST ri.leaves (\lp => do
            nr <- lookupNatMapOr readMap lp.colIdx lp.projNodeId
            insertNatMap rw.substMap lp.projNodeId nr; insertNatMap rw.stmtRepls lp.projNodeId []; setBitST rw.deadNodes lp.projNodeId))
      (do curCap <- readSTRef rw.nextNode; placed <- newSTBitSet curCap
          forEachST ri.leaves (\lp => do
            nr <- lookupNatMapOr readMap lp.colIdx lp.projNodeId
            mlnd <- lookupNatMap gi.nodeMap lp.projNodeId
            inSt <- testBitST gi.stmtBits lp.projNodeId
            let sameHomeAnc = maybe False (\lnd => lnd.home == ri.home && inSt) mlnd
            wasPl <- testBitST placed nr
            ifST (sameHomeAnc && not wasPl)
              (do setBitST placed nr; insertNatMap rw.stmtRepls lp.projNodeId [nr])
              (insertNatMap rw.stmtRepls lp.projNodeId [])
            insertNatMap rw.substMap lp.projNodeId nr; setBitST rw.deadNodes lp.projNodeId))
    forEachST ri.deadFields (\df => do insertNatMap rw.stmtRepls df []; setBitST rw.deadNodes df)
    setBitST rw.deadNodes ri.readId; modifySTRef cntRef (+ length ri.leaves))
  readSTRef cntRef

resolveLeafInStoreST : STNatMap s UOpNode -> RegionId -> Nat -> UOpId -> List Nat -> FlatTree -> RwST s -> ST s (UOpId, List UOpId)
resolveLeafInStoreST _ _ Z curId _ _ _ = pure (curId, [])
resolveLeafInStoreST _ _ (S _) curId [] _ _ = pure (curId, [])
resolveLeafInStoreST nodeMap home (S fuel) curId path@(f :: rest) curTree rw = do
  mnd <- lookupNatMap nodeMap curId
  case mnd of
    Nothing => pure (curId, [])
    Just nd => case (nd.op, nd.arg, nd.src) of
      (OpCon, ArgCon sid 0 0, args) => case curTree of
        FTSum sid' ts => ifST (sid == sid')
          (case (listNth f args, stepFieldList 0 f ts) of
            (Just childId, Just (_, subT)) => do _ <- pushSTVec rw.peeledCons curId; resolveLeafInStoreST nodeMap home fuel childId rest subT rw
            _ => emitFieldChainST home curId path curTree rw)
          (emitFieldChainST home curId path curTree rw)
        _ => emitFieldChainST home curId path curTree rw
      _ => emitFieldChainST home curId path curTree rw

rewriteAllStoresST : STNatMap s UOpNode -> Nat -> FlatProduct -> List UOpId -> List StoreInfo -> RwST s -> ST s ()
rewriteAllStoresST nodeMap bound fp rootCols ss rw = forEachST ss (\si => do
  exF <- newSTVec 8; stIds <- newSTVec (length rootCols)
  forEachST (zip fp.columns rootCols) (\(c, cArr) => do
    (leafId, fIds) <- resolveLeafInStoreST nodeMap si.home bound si.valId c.fieldPath fp.tree rw
    forEachST fIds (\f => do _ <- pushSTVec exF f; pure ())
    stId <- allocRwStmtST rw si.flags TUnit si.home [cArr, si.idxId, leafId] (InstStore StoreRaw)
    _ <- pushSTVec stIds stId; pure ())
  ef <- toListSTVec exF; siL <- toListSTVec stIds
  insertNatMap rw.stmtRepls si.storeId (ef ++ siL); setBitST rw.deadNodes si.storeId)

rewritePerColOpST : List UOpId -> List a -> (a -> UOpId) -> (a -> UOpId -> ST s UOpId) -> RwST s -> ST s ()
rewritePerColOpST rootCols xs getId emitOne rw = forEachST xs (\x => do
  ids <- newSTVec (length rootCols)
  forEachST rootCols (\cArr => do nid <- emitOne x cArr; _ <- pushSTVec ids nid; pure ())
  idL <- toListSTVec ids; let oid = getId x
  insertNatMap rw.stmtRepls oid idL; setBitST rw.deadNodes oid)

-- 4. Dead Peeled-`OpCon` Pruner & Plan Application

pruneDeadPeeledConsST : Nat -> List UOpId -> FnGraph -> ST s FnGraph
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
          ss <- toListSTVec sOut; _ <- pushSTVec rOut ({ stmts := ss } rn); pure ())
        n1 <- toListSTVec nOut; r1 <- toListSTVec rOut; c1 <- toListSTVec remVec
        writeSTRef nodesRef n1; writeSTRef rgnsRef r1; writeSTRef candsRef c1; pure True)))
  ns <- readSTRef nodesRef; rs <- readSTRef rgnsRef; pure ({ nodes := ns, regions := rs } fg0)

remapSrcListST : STNatMap s UOpId -> List UOpId -> ST s (List UOpId)
remapSrcListST _ [] = pure []
remapSrcListST sub (u :: us) = do u' <- lookupNatMapOr sub u u; map (u' ::) (remapSrcListST sub us)

public export
applySoAPlanST : FnGraph -> STGraphIndex s -> SoAPlan -> ST s (FnGraph, SoABundle, SoAStats)
applySoAPlanST fg gi plan = do
  let nodeBound = S (length fg.nodes)
  rw <- initRwST gi
  rootCols <- emitRootColumnsST gi nodeBound plan rw
  arrCols <- newSTNatMap gi.nodeCap; insertNatMap arrCols plan.rootId rootCols
  emitColumnViewsST plan.product.columns plan.views arrCols rw
  readsRw <- rewriteAllReadsST gi plan.product.columns arrCols plan.reads rw
  rewriteAllStoresST gi.nodeMap nodeBound plan.product rootCols plan.stores rw
  rewritePerColOpST rootCols plan.drops (.dropId) (\dr, c => allocRwStmtST rw dr.flags TUnit dr.home [c] (InstDrop dr.dropKind)) rw
  rewritePerColOpST rootCols plan.dups  (.dupId)  (\dp, c => allocRwStmtST rw dp.flags TUnit dp.home [c] InstDup) rw
  newN <- toListSTVec rw.newNodes; newR <- toListSTVec rw.newRgns; peeled <- toListSTVec rw.peeledCons
  allNVec <- newSTVec (length fg.nodes + length newN)
  forEachST fg.nodes (\nd => do
    isD <- testBitST rw.deadNodes nd.nodeId
    unlessST isD (do ss <- remapSrcListST rw.substMap nd.src; _ <- pushSTVec allNVec ({ src := ss } nd); pure ()))
  forEachST newN (\nd => do ss <- remapSrcListST rw.substMap nd.src; _ <- pushSTVec allNVec ({ src := ss } nd); pure ())
  allRVec <- newSTVec (length fg.regions + length newR)
  forEachST fg.regions (\rn => do
    isD <- testBitST rw.deadRgns rn.rgnId
    unlessST isD (do
      stOut <- newSTVec (length rn.stmts)
      forEachST rn.stmts (\s => do
        mRepl <- lookupNatMap rw.stmtRepls s
        forEachST (fromMaybe [s] mRepl) (\u => do _ <- pushSTVec stOut u; pure ()))
      ss <- toListSTVec stOut; _ <- pushSTVec allRVec ({ stmts := ss } rn); pure ()))
  forEachST newR (\rn => do _ <- pushSTVec allRVec rn; pure ())
  allNodes <- toListSTVec allNVec; allRgns <- toListSTVec allRVec; curCap <- readSTRef rw.nextNode
  fgClean <- pruneDeadPeeledConsST curCap peeled ({ nodes := allNodes, regions := allRgns } fg)
  pure (fgClean, MkSoABundle plan.rootId rootCols, MkSoAStats 1 (length rootCols) readsRw (length plan.drops) 0)
