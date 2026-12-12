-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Producer-consumer pull-array fusion (`OpArrayBuild` -> `OpArrayIndex`),
||| `OpArrayBuild` materialization into `OpAlloc` + nested `OpRange` + `OpStore`
||| loops, and linear `TLArray` move verification in `Linear.ST`
||| (`STNatMap`, `STIdTable`, `STBitSet`, `STWorklist`, `STVec`).
module UOp.Pass.ArraysFuse

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- Arrays & Rangeify statistics

public export
record ArraysStats where
  constructor MkArraysStats
  arrayBuildsLowered, rangeLoopsTiled, larrayMovesVerified, gpuKernelsExtracted : Nat

public export
Eq ArraysStats where
  a == b = a.arrayBuildsLowered == b.arrayBuildsLowered && a.rangeLoopsTiled == b.rangeLoopsTiled
        && a.larrayMovesVerified == b.larrayMovesVerified && a.gpuKernelsExtracted == b.gpuKernelsExtracted

public export
Show ArraysStats where
  show s = "ArraysStats{builds=" ++ show s.arrayBuildsLowered ++ ", tiled=" ++ show s.rangeLoopsTiled
        ++ ", larrayMoves=" ++ show s.larrayMovesVerified ++ ", gpuKernels=" ++ show s.gpuKernelsExtracted ++ "}"

public export zeroArraysStats : ArraysStats; zeroArraysStats = MkArraysStats 0 0 0 0

-- Mutable `Linear.ST` arena state & O(1) graph helpers

record ArrST (0 s : Type) where
  constructor MkArrST
  nodes   : STNatMap s UOpNode
  rgns    : STNatMap s RegionNode
  nextNId : STRef s UOpId
  nextRId : STRef s RegionId

loadArrST : FnGraph -> ST s (ArrST s)
loadArrST fg = do
  let nCap = foldl (\m, n => max m (S n.nodeId)) 0 fg.nodes
      rCap = foldl (\m, r => max m (S r.rgnId)) (S fg.root) fg.regions
  nodes <- newSTNatMap nCap; rgns <- newSTNatMap rCap
  nextN <- newSTRef nCap; nextR <- newSTRef rCap
  forEachST fg.nodes (\nd => insertNatMap nodes nd.nodeId nd)
  forEachST fg.regions (\rn => insertNatMap rgns rn.rgnId rn)
  pure (MkArrST nodes rgns nextN nextR)

freshNodeIdST : ArrST s -> ST s UOpId
freshNodeIdST st = do nid <- readSTRef st.nextNId; writeSTRef st.nextNId (S nid); pure nid

freshParamST : ArrST s -> Ty -> RegionId -> Nat -> OwnershipMode -> ST s UOpId
freshParamST st ty home slot mode = do
  nid <- freshNodeIdST st
  insertNatMap st.nodes nid (mkParamNode nid ty home slot mode).node
  pure nid

freshPureST : ArrST s -> Bits16 -> Ty -> RegionId -> List UOpId -> (ins : Instruction) ->
              {auto 0 ok : opRole (instructionOp ins) = RolePure} -> ST s UOpId
freshPureST st fl ty home srcs ins {ok} = do
  nid <- freshNodeIdST st
  insertNatMap st.nodes nid (mkPureNode nid fl ty home srcs ins {ok}).node
  pure nid

freshStmtST : ArrST s -> Bits16 -> Ty -> RegionId -> List UOpId -> (ins : Instruction) ->
              {auto 0 ok : opRole (instructionOp ins) = RoleStmt} -> ST s UOpId
freshStmtST st fl ty home srcs ins {ok} = do
  nid <- freshNodeIdST st
  insertNatMap st.nodes nid (mkStmtNode nid fl ty home srcs ins {ok}).node
  pure nid

freshTermST : ArrST s -> Bits16 -> Ty -> RegionId -> List UOpId -> (ins : Instruction) ->
              {auto 0 ok : opRole (instructionOp ins) = RoleTerm} ->
              {auto 0 trOk : InstTrustedUnreachable ins} -> ST s UOpId
freshTermST st fl ty home srcs ins {ok} {trOk} = do
  nid <- freshNodeIdST st
  insertNatMap st.nodes nid (mkTermNode nid fl ty home srcs ins {ok} {trOk}).node
  pure nid

freshRgnIdST : ArrST s -> ST s RegionId
freshRgnIdST st = do rid <- readSTRef st.nextRId; writeSTRef st.nextRId (S rid); pure rid

remapListST : STNatMap s UOpId -> List UOpId -> ST s (List UOpId)
remapListST _ [] = pure []
remapListST mp (u :: us) = do u' <- lookupNatMapOr mp u u; map (u' ::) (remapListST mp us)

filterNotInBitsST : STBitSet s -> List UOpId -> ST s (List UOpId)
filterNotInBitsST _ [] = pure []
filterNotInBitsST bs (u :: us) = do
  dead <- testBitST bs u; rest <- filterNotInBitsST bs us
  pure (if dead then rest else u :: rest)

stmtUsesPureTransitivelyST : ArrST s -> RegionId -> UOpId -> UOpId -> ST s Bool
stmtUsesPureTransitivelyST st rgnId startId targetId =
  ifST (startId == targetId) (pure True) (do
    nCap <- readSTRef st.nextNId
    wl <- newVisitWorklist nCap; found <- newSTRef False
    _ <- pushWorklist wl startId
    drainVisitOnce wl (\u => do
      False <- readSTRef found | True => pure ()
      ifST (u == targetId) (writeSTRef found True) (do
        Just nd <- lookupNatMap st.nodes u | Nothing => pure ()
        whenST (nd.home == rgnId) (
          ifST (elem targetId nd.src) (writeSTRef found True)
            (forEachST nd.src (\s => do
              Just sn <- lookupNatMap st.nodes s | Nothing => pure ()
              whenST (sn.home == rgnId && opRole sn.op == RolePure) (do _ <- pushWorklist wl s; pure ()))))))
    readSTRef found)

insertStmtsBeforeUseST : ArrST s -> RegionNode -> UOpId -> List UOpId -> ST s RegionNode
insertStmtsBeforeUseST st rgn anchorId extra =
  ifST (isNil extra) (pure rgn) (do
    ss' <- insertIn (elem anchorId rgn.stmts) rgn.stmts
    pure ({ stmts := ss' } rgn))
  where
    insertIn : Bool -> List UOpId -> ST s (List UOpId)
    insertIn _ [] = pure extra
    insertIn True (s :: ss) =
      ifST (s == anchorId) (pure (extra ++ (s :: ss))) (map (s ::) (insertIn True ss))
    insertIn False (s :: ss) = do
      hit <- stmtUsesPureTransitivelyST st rgn.rgnId s anchorId
      ifST hit (pure (extra ++ (s :: ss))) (map (s ::) (insertIn False ss))

insertAfterStmt : UOpId -> List UOpId -> List UOpId -> List UOpId
insertAfterStmt _ extra [] = extra
insertAfterStmt anchor extra (s :: ss) =
  if s == anchor then s :: (extra ++ ss) else s :: insertAfterStmt anchor extra ss

rehomeBodyAndPruneST : ArrST s -> RegionNode -> RegionId -> STNatMap s UOpId -> List UOpId -> ST s ()
rehomeBodyAndPruneST st oldBody newHome substMap extraDead = do
  nCap <- readSTRef st.nextNId
  dead <- newSTBitSet nCap
  setBitST dead oldBody.term
  forEachST oldBody.params (setBitST dead)
  forEachST extraDead (setBitST dead)
  forEachBitST dead (deleteNatMap st.nodes)
  deleteNatMap st.rgns oldBody.rgnId
  allN <- valuesNatMap st.nodes
  forEachST allN (\nd => do
    let h1 = if nd.home == oldBody.rgnId then newHome else nd.home
    ss' <- remapListST substMap nd.src
    insertNatMap st.nodes nd.nodeId ({ home := h1, src := ss' } nd))
  allR <- valuesNatMap st.rgns
  forEachST allR (\rn => do
    let p1 = if rn.parent == Just oldBody.rgnId then Just newHome else rn.parent
    ps' <- filterNotInBitsST dead rn.params
    ss' <- filterNotInBitsST dead rn.stmts
    insertNatMap st.rgns rn.rgnId ({ parent := p1, params := ps', stmts := ss' } rn))

i64TyA : Ty
i64TyA = TInt W64 Signed

emitFlatIndexST : ArrST s -> RegionId -> List UOpId -> List UOpId -> ST s UOpId
emitFlatIndexST st home [] _ = freshPureST st 0 i64TyA home [] (InstConst (CBits W64 Signed 0))
emitFlatIndexST st home (i0 :: restIdxs) exts =
  case exts of
    [] => pure i0
    (_ :: eRest) => go i0 restIdxs eRest
  where
    go : UOpId -> List UOpId -> List UOpId -> ST s UOpId
    go flat [] _ = pure flat
    go flat _ [] = pure flat
    go flat (i :: is) (e :: es) = do
      mulId <- freshPureST st 0 i64TyA home [flat, e] (InstAlu AluMul)
      addId <- freshPureST st 0 i64TyA home [mulId, i] (InstAlu AluAdd)
      go addId is es

emitUnitRetST : ArrST s -> RegionId -> ST s UOpId
emitUnitRetST st r = do
  uc <- freshPureST st 0 TUnit r [] (InstConst CUnit)
  freshTermST st 0 TUnit r [uc] InstReturn

-- 1. Single-use producer-consumer pull-array fusion (`ArrayBuild` -> `ArrayIndex`)

findFusiblePairST : ArrST s -> STIdTable s Nat -> List UOpNode -> ST s (Maybe (UOpNode, UOpNode, RegionNode, UOpId))
findFusiblePairST _ _ [] = pure Nothing
findFusiblePairST st uses (n :: ns) =
  case (n.op, n.src) of
    (OpArrayIndex, prodId :: idxArgs) => do
      Just prod <- lookupNatMap st.nodes prodId | Nothing => findFusiblePairST st uses ns
      let InstArrayBuild rk bodyR = prod.instr | _ => findFusiblePairST st uses ns
      uCnt <- readIdTableOr uses prod.nodeId 0
      ifST (uCnt /= 1 || length idxArgs /= rk) (findFusiblePairST st uses ns) (do
        Just body <- lookupNatMap st.rgns bodyR | Nothing => findFusiblePairST st uses ns
        ifST (length body.params /= rk) (findFusiblePairST st uses ns) (do
          Just termNd <- lookupNatMap st.nodes body.term | Nothing => findFusiblePairST st uses ns
          case (termNd.instr, termNd.src) of
            (InstReturn, [retVal]) => pure (Just (n, prod, body, retVal))
            _                      => findFusiblePairST st uses ns))
    _ => findFusiblePairST st uses ns

public export
fuseOnePullArray : FnGraph -> Maybe FnGraph
fuseOnePullArray fg0 =
  if isNil fg0.nodes then Nothing
  else runST (\s => do
    st <- loadArrST {s} fg0; nCap <- readSTRef st.nextNId
    uses <- newSTIdTable nCap (the Nat 0)
    forEachST fg0.nodes (\nd => forEachST nd.src (\u => modifyIdTable uses u S))
    Just (idxNd, bldNd, bodyRn, retVal0) <- findFusiblePairST st uses fg0.nodes | Nothing => pure Nothing
    let idxArgs = case idxNd.src of (_ :: rs) => rs; [] => []
    substMap <- fromListNatMap nCap (zip bodyRn.params idxArgs)
    retVal <- lookupNatMapOr substMap retVal0 retVal0
    mhr <- lookupNatMap st.rgns idxNd.home
    whenJustST mhr (\hr => do hr' <- insertStmtsBeforeUseST st hr idxNd.nodeId bodyRn.stmts; insertNatMap st.rgns hr'.rgnId hr')
    insertNatMap substMap idxNd.nodeId retVal
    rehomeBodyAndPruneST st bodyRn idxNd.home substMap [idxNd.nodeId, bldNd.nodeId]
    ns <- valuesNatMap st.nodes; rs <- valuesNatMap st.rgns
    pure (Just ({ nodes := ns, regions := rs } fg0)))

-- 2. Materialize remaining `OpArrayBuild` into `OpAlloc` + nested `OpRange` + `OpStore`

findFirstArrayBuild : List UOpNode -> Maybe UOpNode
findFirstArrayBuild [] = Nothing
findFirstArrayBuild (n :: ns) = if n.op == OpArrayBuild then Just n else findFirstArrayBuild ns

arrayElemTy : Ty -> Ty
arrayElemTy (TArray _ e)  = e
arrayElemTy (TLArray _ e) = e
arrayElemTy _             = TF64

arrayEscapes : FnGraph -> UOpId -> Bool
arrayEscapes fg bldId = any escapesIn fg.nodes where
  escapesIn : UOpNode -> Bool
  escapesIn n = case (n.op, n.src) of (OpArrayIndex, _ :: rest) => elem bldId rest; _ => elem bldId n.src

emitExtentProductST : ArrST s -> RegionId -> List UOpId -> ST s UOpId
emitExtentProductST st home [] = freshPureST st 0 i64TyA home [] (InstConst (CBits W64 Signed 1))
emitExtentProductST st home (e0 :: es) = go e0 es where
  go : UOpId -> List UOpId -> ST s UOpId
  go acc [] = pure acc
  go acc (e :: rest) = do mId <- freshPureST st 0 i64TyA home [acc, e] (InstAlu AluMul); go mId rest

buildNestedRangesST : ArrST s -> RegionId -> List UOpId -> ST s (RegionId, Maybe UOpId, List UOpId)
buildNestedRangesST st home exts = go home Nothing [] exts where
  go : RegionId -> Maybe UOpId -> List UOpId -> List UOpId -> ST s (RegionId, Maybe UOpId, List UOpId)
  go dstR outerR idxsRev [] = pure (dstR, outerR, reverse idxsRev)
  go dstR outerR idxsRev (ext :: rest) = do
    rId <- freshRgnIdST st
    pId <- freshParamST st i64TyA rId 0 Borrow
    insertNatMap st.rgns rId (mkChildRegion rId dstR RgnRangeBody [pId] [] 0)
    rngId <- freshStmtST st 0 TUnit dstR [ext] (InstRange AxisLoop rId)
    outer1 <- case outerR of
      Nothing => pure (Just rngId)
      Just o  => do
        retId <- emitUnitRetST st dstR
        mPrev <- lookupNatMap st.rgns dstR
        whenJustST mPrev (\prev => insertNatMap st.rgns dstR ({ stmts := prev.stmts ++ [rngId], term := retId } prev))
        pure (Just o)
    go rId outer1 (pId :: idxsRev) rest

rewriteIndexUsersToLoadsST : ArrST s -> UOpId -> List UOpId -> ST s ()
rewriteIndexUsersToLoadsST st bldId exts = do
  allN <- valuesNatMap st.nodes
  idxIds <- newSTVec 8
  forEachST allN (\n => case (n.op, n.src) of
    (OpArrayIndex, s0 :: _) => whenST (s0 == bldId) (do _ <- pushSTVec idxIds n.nodeId; pure ())
    _ => pure ())
  ids <- toListSTVec idxIds
  forEachST ids (\uid => do
    Just snap <- lookupNatMap st.nodes uid | Nothing => pure ()
    let idxs = case snap.src of (_ :: rs) => rs; [] => []
    lf <- emitFlatIndexST st snap.home idxs exts
    insertNatMap st.nodes uid ({ instr := InstLoad LoadBorrow, src := [bldId, lf] } snap)
    Just rn <- lookupNatMap st.rgns snap.home | Nothing => pure ()
    unlessST (elem uid rn.stmts) (do
      rn' <- insertStmtsBeforeUseST st rn uid [uid]
      insertNatMap st.rgns snap.home rn'))

public export
lowerOneArrayBuild : FnGraph -> Maybe FnGraph
lowerOneArrayBuild fg0 =
  case findFirstArrayBuild fg0.nodes of
    Nothing => Nothing
    Just bldNd =>
      case bldNd.arg of
        ArgArrayBuild _ bodyR => runST (\s => do
          st <- loadArrST {s} fg0
          Just bodyRn <- lookupNatMap st.rgns bodyR | Nothing => pure Nothing
          Just termNd <- lookupNatMap st.nodes bodyRn.term | Nothing => pure Nothing
          let (elemVal0 :: _) = termNd.src | [] => pure Nothing
          let home = bldNd.home; exts = bldNd.src; elemTy = arrayElemTy bldNd.ty; escapes = arrayEscapes fg0 bldNd.nodeId
          totalId <- emitExtentProductST st home exts
          let allocTy = if escapes then bldNd.ty else TLArray 1 elemTy
          insertNatMap st.nodes bldNd.nodeId ({ ty := allocTy, instr := InstAlloc AllocHeapObject, src := [totalId] } bldNd)
          (dstRgn, mOuterRng, loopIdxs) <- buildNestedRangesST st home exts
          nCap <- readSTRef st.nextNId
          substMap <- fromListNatMap nCap (zip bodyRn.params loopIdxs)
          elemVal <- lookupNatMapOr substMap elemVal0 elemVal0
          flatId <- emitFlatIndexST st dstRgn loopIdxs exts
          stId <- freshStmtST st 0 TUnit dstRgn [bldNd.nodeId, flatId, elemVal] (InstStore StoreRaw)
          toInsert <- case mOuterRng of
            Nothing => pure (bodyRn.stmts ++ [stId])
            Just outerRng => do
              retId <- emitUnitRetST st dstRgn
              mir <- lookupNatMap st.rgns dstRgn
              whenJustST mir (\ir => insertNatMap st.rgns dstRgn ({ stmts := ir.stmts ++ bodyRn.stmts ++ [stId], term := retId } ir))
              pure [outerRng]
          mhr <- lookupNatMap st.rgns home
          whenJustST mhr (\hr => insertNatMap st.rgns home ({ stmts := insertAfterStmt bldNd.nodeId toInsert hr.stmts } hr))
          rehomeBodyAndPruneST st bodyRn dstRgn substMap []
          unlessST escapes (rewriteIndexUsersToLoadsST st bldNd.nodeId exts)
          ns <- valuesNatMap st.nodes; rs <- valuesNatMap st.rgns
          pure (Just ({ nodes := ns, regions := rs } fg0)))
        _ => Nothing

-- 3. Linear `TLArray` move algebra verification (`STBitSet` + `STNatMap`)

public export
verifyLinearMoves : FnGraph -> Nat
verifyLinearMoves fg =
  let nCap = foldl (\m, n => max m (S n.nodeId)) 0 fg.nodes
      rCap = foldl (\m, r => max m (S r.rgnId)) (S fg.root) fg.regions
  in runST (\s => do
       duped <- newSTBitSet {s} nCap; nodesTbl <- newSTNatMap nCap; rgnNodes <- newSTNatMap rCap
       forEachST fg.nodes (\nd => do
         insertNatMap nodesTbl nd.nodeId nd; consNatMap rgnNodes nd.home nd
         case (nd.op, nd.src) of (OpDup, x :: _) => setBitST duped x; _ => pure ())
       cntRef <- newSTRef (the Nat 0)
       forEachST fg.nodes (\n =>
         whenST (n.op == OpExchange || n.op == OpArrayUpdate) (
           case n.src of
             [] => pure ()
             (bufId :: restSrc) => do
               Just bufNd <- lookupNatMap nodesTbl bufId | Nothing => pure ()
               case bufNd.ty of
                 TLArray _ _ => do
                   isDup <- testBitST duped bufId
                   unlessST (isDup || elem bufId restSrc) (
                     case (n.op, n.arg) of
                       (OpArrayUpdate, ArgArrayUpdate updR) => do
                         inR <- lookupNatMapOr rgnNodes updR []
                         unlessST (any (\inNd => elem bufId inNd.src) inR) (modifySTRef cntRef S)
                       _ => modifySTRef cntRef S)
                 _ => pure ()))
       readSTRef cntRef)
