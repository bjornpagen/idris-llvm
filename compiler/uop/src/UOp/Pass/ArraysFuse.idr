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
  arrayBuildsLowered, larrayMovesVerified : Nat

public export
Eq ArraysStats where
  a == b = a.arrayBuildsLowered == b.arrayBuildsLowered && a.larrayMovesVerified == b.larrayMovesVerified

public export
Show ArraysStats where
  show s = "ArraysStats{builds=" ++ show s.arrayBuildsLowered ++ ", larrayMoves=" ++ show s.larrayMovesVerified ++ "}"

public export zeroArraysStats : ArraysStats; zeroArraysStats = MkArraysStats 0 0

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

-- An index already anchored in the spine keeps its position. Otherwise
-- the new load must precede the first statement that needs its value.
anchorLoadST : ArrST s -> RegionNode -> UOpId -> ST s ()
anchorLoadST st rgn uid =
  unlessST (elem uid rgn.stmts) (do
    ss' <- insertIn rgn.stmts
    insertNatMap st.rgns rgn.rgnId ({ stmts := ss' } rgn))
  where
    insertIn : List UOpId -> ST s (List UOpId)
    insertIn [] = pure [uid]
    insertIn (s :: ss) = do
      hit <- stmtUsesPureTransitivelyST st rgn.rgnId s uid
      ifST hit (pure (uid :: s :: ss)) (map (s ::) (insertIn ss))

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

-- An induction parameter denotes [0, extent) only inside its own
-- counted body. A recursive argument has no such evidence here.
indexDomainST : ArrST s -> STNatMap s UOpId -> UOpNode -> ST s ()
indexDomainST st bounds n = case (n.instr, n.src) of
  (InstRange _ body, [ext]) => bind body [ext]
  (InstReduce _ body, [ext, _]) => bind body [ext]
  (InstArrayBuild _ body, exts) => bind body exts
  _ => pure ()
  where
    bind : RegionId -> List UOpId -> ST s ()
    bind rid exts = do
      Just body <- lookupNatMap st.rgns rid | Nothing => pure ()
      forEachST (zip body.params exts) (\(iv, ext) => insertNatMap bounds iv ext)

record Pull where
  constructor MkPull
  access, producer : UOpId
  home : RegionId
  body : RegionNode
  bindings : List (UOpId, UOpId)
  value : UOpId

-- A single syntactic use may execute zero or many times. Only a body
-- with no anchored reads or statements can be skipped or duplicated.
-- Resolve every index before erasing the original indexing operation.
pullST : ArrST s -> STIdTable s Nat -> STNatMap s UOpId -> UOpNode -> ST s (Maybe Pull)
pullST st uses bounds n = do
  let (OpArrayIndex, prodId :: args) = (n.op, n.src) | _ => pure Nothing
  Just prod <- lookupNatMap st.nodes prodId | Nothing => pure Nothing
  let InstArrayBuild rank rid = prod.instr | _ => pure Nothing
  1 <- readIdTableOr uses prodId 0 | _ => pure Nothing
  Just body <- lookupNatMap st.rgns rid | Nothing => pure Nothing
  let [] = body.stmts | _ => pure Nothing
  Just term <- lookupNatMap st.nodes body.term | Nothing => pure Nothing
  let (InstReturn, [v]) = (term.instr, term.src) | _ => pure Nothing
  Just bindings <- bindAxes rank body.params args prod.src | Nothing => pure Nothing
  pure (Just (MkPull n.nodeId prodId n.home body bindings v))
  where
    literal : UOpId -> ST s (Maybe Integer)
    literal u = do
      Just nd <- lookupNatMap st.nodes u | Nothing => pure Nothing
      let InstConst (CBits W64 Signed raw) = nd.instr | _ => pure Nothing
      pure (Just (interpBits W64 Signed raw))

    binding : UOpId -> UOpId -> UOpId -> ST s (Maybe (UOpId, UOpId))
    binding p i e = do
      bound <- lookupNatMap bounds i
      if bound == Just e
        then pure (Just (p, i))
        else do
          Just v <- literal i | Nothing => pure Nothing
          Just k <- literal e | Nothing => pure Nothing
          pure (if 0 <= v && v < k then Just (p, i) else Nothing)

    -- Construct the substitution as we consume the rank. A partial
    -- zip cannot strand a parameter when the old body is deleted.
    bindAxes : Nat -> List UOpId -> List UOpId -> List UOpId ->
               ST s (Maybe (List (UOpId, UOpId)))
    bindAxes Z [] [] [] = pure (Just [])
    bindAxes (S rk) (p :: ps) (i :: is) (e :: es) = do
      Just pair <- binding p i e | Nothing => pure Nothing
      map (map (pair ::)) (bindAxes rk ps is es)
    bindAxes _ _ _ _ = pure Nothing

findPullST : ArrST s -> STIdTable s Nat -> STNatMap s UOpId -> List UOpNode -> ST s (Maybe Pull)
findPullST _ _ _ [] = pure Nothing
findPullST st uses bounds (n :: ns) = do
  Just p <- pullST st uses bounds n | Nothing => findPullST st uses bounds ns
  pure (Just p)

public export
fuseOnePullArray : FnGraph -> Maybe FnGraph
fuseOnePullArray fg0 = runST (\s => do
    st <- loadArrST {s} fg0; nCap <- readSTRef st.nextNId
    uses <- newSTIdTable nCap (the Nat 0)
    bounds <- newSTNatMap nCap
    forEachST fg0.nodes (\nd => do
      forEachST nd.src (\u => modifyIdTable uses u S)
      indexDomainST st bounds nd)
    Just p <- findPullST st uses bounds fg0.nodes | Nothing => pure Nothing
    substMap <- fromListNatMap nCap p.bindings
    retVal <- lookupNatMapOr substMap p.value p.value
    insertNatMap substMap p.access retVal
    rehomeBodyAndPruneST st p.body p.home substMap [p.access, p.producer]
    ns <- valuesNatMap st.nodes; rs <- valuesNatMap st.rgns
    pure (Just ({ nodes := ns, regions := rs } fg0)))

-- 2. Materialize remaining `OpArrayBuild` into `OpAlloc` + nested `OpRange` + `OpStore`

arrayElemTy : Ty -> Maybe Ty
arrayElemTy (TArray _ e)  = Just e
arrayElemTy (TLArray _ e) = Just e
arrayElemTy _             = Nothing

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
  forEachST allN (\n => case (n.instr, n.src) of
    (InstArrayIndex, src :: idxs) => whenST (src == bldId) (do
      lf <- emitFlatIndexST st n.home idxs exts
      insertNatMap st.nodes n.nodeId ({ instr := InstLoad LoadBorrow, src := [bldId, lf] } n)
      Just rn <- lookupNatMap st.rgns n.home | Nothing => pure ()
      anchorLoadST st rn n.nodeId)
    _ => pure ())

public export
lowerOneArrayBuild : FnGraph -> Maybe FnGraph
lowerOneArrayBuild fg0 =
  case find (\n => n.op == OpArrayBuild) fg0.nodes of
    Nothing => Nothing
    Just bldNd =>
      case bldNd.arg of
        ArgArrayBuild _ bodyR => runST (\s => do
          st <- loadArrST {s} fg0
          Just bodyRn <- lookupNatMap st.rgns bodyR | Nothing => pure Nothing
          Just termNd <- lookupNatMap st.nodes bodyRn.term | Nothing => pure Nothing
          let (InstReturn, [elemVal0]) = (termNd.instr, termNd.src) | _ => pure Nothing
          let Just elemTy = arrayElemTy bldNd.ty | Nothing => pure Nothing
          let home = bldNd.home; exts = bldNd.src; escapes = arrayEscapes fg0 bldNd.nodeId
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

-- Build lowering can change the buffer operand but never introduces an
-- exchange or update. Resolve only the original update IDs after lowering.
verifyLinearMoves : List UOpId -> FnGraph -> Nat
verifyLinearMoves [] _ = 0
verifyLinearMoves updates fg =
  let nCap = foldl (\m, n => max m (S n.nodeId)) 0 fg.nodes
      rCap = foldl (\m, r => max m (S r.rgnId)) (S fg.root) fg.regions
  in runST (\s => do
       duped <- newSTBitSet {s} nCap; nodesTbl <- newSTNatMap nCap; rgnNodes <- newSTNatMap rCap
       forEachST fg.nodes (\nd => do
         insertNatMap nodesTbl nd.nodeId nd; consNatMap rgnNodes nd.home nd
         case (nd.op, nd.src) of (OpDup, x :: _) => setBitST duped x; _ => pure ())
       cntRef <- newSTRef (the Nat 0)
       forEachST updates (\u => do
         Just n <- lookupNatMap nodesTbl u | Nothing => pure ()
         let (bufId :: restSrc) = n.src | [] => pure ()
         Just bufNd <- lookupNatMap nodesTbl bufId | Nothing => pure ()
         let TLArray _ _ = bufNd.ty | _ => pure ()
         isDup <- testBitST duped bufId
         unlessST (isDup || elem bufId restSrc) (
           case n.instr of
             InstArrayUpdate updR => do
               inR <- lookupNatMapOr rgnNodes updR []
               unlessST (any (\inNd => elem bufId inNd.src) inR) (modifySTRef cntRef S)
             _ => modifySTRef cntRef S))
       readSTRef cntRef)

-- Each successful rewrite consumes one build. Exhaust fusion before
-- choosing storage, then resolve move operands on the final graph.
lowerBuilds : Nat -> List UOpId -> FnGraph -> (FnGraph, ArraysStats)
lowerBuilds builds updates fg = fuse builds fg
  where
    finish : Nat -> FnGraph -> (FnGraph, ArraysStats)
    finish remaining g =
      (g, MkArraysStats (minus builds remaining) (verifyLinearMoves updates g))

    materialize : Nat -> FnGraph -> (FnGraph, ArraysStats)
    materialize Z g = finish 0 g
    materialize n@(S rest) g = case lowerOneArrayBuild g of
      Nothing => finish n g
      Just next => materialize rest next

    fuse : Nat -> FnGraph -> (FnGraph, ArraysStats)
    fuse Z g = finish 0 g
    fuse n@(S rest) g = case fuseOnePullArray g of
      Nothing => materialize n g
      Just next => fuse rest next

||| One traversal identifies the exact work before allocating mutable
||| tables. Only exchanges and updates can enter the private move list.
export
runArraysOnFn : FnGraph -> (FnGraph, ArraysStats)
runArraysOnFn fg = collect fg.nodes 0 []
  where
    collect : List UOpNode -> Nat -> List UOpId -> (FnGraph, ArraysStats)
    collect [] builds updates = lowerBuilds builds updates fg
    collect (u :: us) builds updates = case u.op of
      OpArrayBuild => collect us (S builds) updates
      OpExchange => collect us builds (u.nodeId :: updates)
      OpArrayUpdate => collect us builds (u.nodeId :: updates)
      _ => collect us builds updates
