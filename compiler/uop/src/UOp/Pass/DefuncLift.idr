-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Deepest-first lambda lifting (Step 3) and `__idris_apply_clos_<cid>`
||| dispatcher synthesis (Step 4) in rank-2 `Linear.ST`.
module UOp.Pass.DefuncLift

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.DefuncCollect
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

siteBefore : LambdaSite -> LambdaSite -> Bool
siteBefore a b =
  if a.depth /= b.depth then a.depth > b.depth
  else if a.fnIdx /= b.fnIdx then a.fnIdx < b.fnIdx
  else a.lamNodeId < b.lamNodeId

mergeSites : List (Nat, LambdaSite) -> List (Nat, LambdaSite) -> List (Nat, LambdaSite)
mergeSites [] ys = ys
mergeSites xs [] = xs
mergeSites (x :: xs) (y :: ys) =
  if siteBefore (Builtin.snd x) (Builtin.snd y)
    then x :: mergeSites xs (y :: ys)
    else y :: mergeSites (x :: xs) ys

mergePairs : List (List (Nat, LambdaSite)) -> List (List (Nat, LambdaSite))
mergePairs (a :: b :: rest) = mergeSites a b :: mergePairs rest
mergePairs xs               = xs

public export
sortLiftOrder : List LambdaSite -> List Nat
sortLiftOrder [] = []
sortLiftOrder lams =
  let runs = map (\x => [x]) (indexFrom 0 lams)
  in map Builtin.fst (go (S (length runs)) runs)
  where
    go : Nat -> List (List (Nat, LambdaSite)) -> List (Nat, LambdaSite)
    go _ []        = []
    go _ [only]    = only
    go Z (x :: _)  = x
    go (S k) xs    = go k (mergePairs xs)

public export
record OrigST (0 s : Type) where
  constructor MkOrigST
  graph      : FnGraph
  nodeTbl    : STTable s UOpNode
  rgnTbl     : STTable s RegionNode
  childTbl   : STTable s (List RegionId)
  nodesByRgn : STTable s (List UOpId)
  rgnLimit   : Nat
  rmNodes    : STBitSet s
  rmRgns     : STBitSet s
  zeroCap    : STBitSet s
  hasZeroCap : STRef s Bool
  dirty      : STRef s Bool

public export
mkOrigST : FnGraph -> ST s (OrigST s)
mkOrigST fg = do
  let nCap = maxNodeCap fg.nodes
      rCap = maxRgnCap fg.regions
  nt <- loadNodeTableST fg.nodes
  rt <- loadRgnTableST fg.regions
  ct <- newSTTable rCap
  forEachST (reverse fg.regions) (\rn =>
    whenJustST rn.parent (\p => modifyST ct p (\cur => Just (rn.rgnId :: fromMaybe [] cur))))
  br <- newSTTable rCap
  forEachST (reverse fg.nodes) (\nd =>
    modifyST br nd.home (\cur => Just (nd.nodeId :: fromMaybe [] cur)))
  rmN <- newSTBitSet nCap; rmR <- newSTBitSet rCap; zc <- newSTBitSet nCap
  hzc <- newSTRef False; drt <- newSTRef False
  pure (MkOrigST fg nt rt ct br (S (length fg.regions)) rmN rmR zc hzc drt)

collectLiveSubtreeST : OrigST s -> RegionId -> STBitSet s -> STVec s RegionId ->
                       STVec s RegionId -> ST s (List RegionId)
collectLiveSubtreeST st rootR vis stk out = do
  clearAllST vis; clearSTVec stk; clearSTVec out
  _ <- pushSTVec stk rootR
  whileFuelST st.rgnLimit (do
    mr <- popSTVec stk
    case mr of
      Nothing => pure False
      Just r  => do
        seen <- testBitST vis r
        unlessST seen (do
          setBitST vis r
          _ <- pushSTVec out r
          mkids <- lookupST st.childTbl r
          forEachST (reverse (fromMaybe [] mkids)) (\c => do
            rm <- testBitST st.rmRgns c
            unlessST rm (do _ <- pushSTVec stk c; pure ())))
        pure True)
  toListSTVec out

public export
liftOneLambdaST : Nat -> STTable s (OrigST s) -> STTable s LambdaSite -> STTable s ClosFamily ->
                  STTable s RegionId -> STTable s UOpId -> STVec s RegionId -> STVec s RegionId ->
                  STVec s UOpId -> Nat -> ST s (Maybe FnGraph)
liftOneLambdaST nextFnIdx origTbl lamsTbl famsTbl rMap nMap stk subRVec subNVec siteIdx = do
  mSite <- lookupST lamsTbl siteIdx
  case mSite of
    Nothing   => pure Nothing
    Just site => do
      mSt  <- lookupST origTbl site.fnIdx
      mFam <- lookupST famsTbl site.closId
      case (mSt, mFam) of
        (Just st, Just fam) => do
          vis <- newSTBitSet (maxRgnCap st.graph.regions)
          subRgns <- collectLiveSubtreeST st site.bodyRgn vis stk subRVec
          clearSTVec subNVec
          forEachST subRgns (\r => do
            mus <- lookupST st.nodesByRgn r
            forEachST (fromMaybe [] mus) (\u => do
              rm <- testBitST st.rmNodes u
              unlessST rm (do _ <- pushSTVec subNVec u; pure ())))
          subNodes <- toListSTVec subNVec
          clearST rMap; clearST nMap
          rIdxRef <- newSTRef (the Nat 0)
          forEachST subRgns (\oldR => do i <- readSTRef rIdxRef; insertST rMap oldR i; writeSTRef rIdxRef (S i))
          nIdxRef <- newSTRef (the Nat 0)
          forEachST subNodes (\oldU => do i <- readSTRef nIdxRef; insertST nMap oldU i; writeSTRef nIdxRef (S i))
          mBr <- lookupST st.rgnTbl site.bodyRgn
          liftedParams <- case mBr of
            Nothing => pure []
            Just br => mapListST (\pid => do
              mpn <- lookupST st.nodeTbl pid
              pure (case mpn of
                      Nothing => (TUnit, Owned)
                      Just pn => (pn.ty, case pn.arg of ArgParamSlot _ m => m; _ => Owned))) br.params
          let liftedRet = fromMaybe (fromMaybe TUnit fam.retTy) site.retTy
          hasZc <- readSTRef st.hasZeroCap
          liftedRgnsVec <- newSTVec (length subRgns)
          forEachST subRgns (\oldR => do
            mrn <- lookupST st.rgnTbl oldR
            whenJustST mrn (\rn => do
              newId <- lookupIdST rMap oldR
              par'  <- ifST (oldR == site.bodyRgn) (pure Nothing) (
                         case rn.parent of
                           Nothing => pure Nothing
                           Just p  => do pm <- lookupIdST rMap p; pure (Just pm))
              let knd' = if oldR == site.bodyRgn then RgnFnBody else rn.kind
              ps' <- mapListST (lookupIdST nMap) rn.params
              ssAcc <- newSTRef (the (List UOpId) [])
              forEachST rn.stmts (\su => do
                skip <- ifST hasZc (testBitST st.zeroCap su) (pure False)
                unlessST skip (do u' <- lookupIdST nMap su; modifySTRef ssAcc (u' ::)))
              ssRev <- readSTRef ssAcc
              tm'   <- lookupIdST nMap rn.term
              _ <- pushSTVec liftedRgnsVec (MkRegionNode newId par' knd' ps' (reverse ssRev) tm'); pure ()))
          liftedNodesVec <- newSTVec (length subNodes)
          forEachST subNodes (\oldU => do
            mnd <- lookupST st.nodeTbl oldU
            whenJustST mnd (\nd => do
              newId <- lookupIdST nMap oldU
              hm'   <- lookupIdST rMap nd.home
              ss'   <- mapListST (lookupIdST nMap) nd.src
              ag'   <- remapArgRegionsST rMap nd.arg
              _ <- pushSTVec liftedNodesVec (MkUOpNode newId nd.op nd.flags nd.ty hm' ss' ag'); pure ()))
          lRgns  <- toListSTVec liftedRgnsVec
          lNodes <- toListSTVec liftedNodesVec
          let liftedFn  = MkFnGraph site.liftedName liftedParams liftedRet 0 lNodes lRgns
              isZeroCap = isNil site.capTys
          -- Keep `nd.ty = TClosure cid` until Step 6 so Step 5 recognizes every OpApply.
          mLam <- lookupST st.nodeTbl site.lamNodeId
          whenJustST mLam (\lamNd =>
            let rew = if isZeroCap
                        then { op := OpConst, src := [], arg := ArgConst (CAtom fam.sumId site.ctorId) } lamNd
                        else { op := OpCon, arg := ArgCon fam.sumId site.ctorId 0 } lamNd
            in insertST st.nodeTbl site.lamNodeId rew)
          whenST isZeroCap (do setBitST st.zeroCap site.lamNodeId; writeSTRef st.hasZeroCap True)
          forEachST subNodes (setBitST st.rmNodes)
          forEachST subRgns  (setBitST st.rmRgns)
          writeSTRef st.dirty True
          insertST lamsTbl siteIdx ({ liftedFnIdx := nextFnIdx } site)
          pure (Just liftedFn)
        _ => pure Nothing

public export
finalizeOrigST : OrigST s -> ST s FnGraph
finalizeOrigST st = do
  d <- readSTRef st.dirty
  ifST (not d) (pure st.graph) (do
    nds' <- mapListST (\nd => do mv <- lookupST st.nodeTbl nd.nodeId; pure (fromMaybe nd mv)) st.graph.nodes
    hzc  <- readSTRef st.hasZeroCap
    rgs' <- ifST (not hzc) (pure st.graph.regions) (
              mapListST (\rn => do
                acc <- newSTRef (the (List UOpId) [])
                forEachST rn.stmts (\su => do
                  zc <- testBitST st.zeroCap su
                  unlessST zc (modifySTRef acc (su ::)))
                rev <- readSTRef acc
                pure ({ stmts := reverse rev } rn)) st.graph.regions)
    compactFnGraphST ({ nodes := nds', regions := rgs' } st.graph) st.rmNodes st.rmRgns)

public export
buildDispatcherST : ClosFamily -> STTable s LambdaSite -> ST s FnGraph
buildDispatcherST fam lamsTbl = do
  let aTys   = fromMaybe [] fam.argTys
      retT   = fromMaybe TUnit fam.retTy
      fnPars = (TSum fam.sumId, Owned) :: map (\t => (t, Owned)) aTys
  nextN    <- newSTRef (the Nat 0)
  nextR    <- newSTRef (the Nat 1)
  nodesVec <- newSTVec 16
  rgnsVec  <- newSTVec 8
  let addNode : Op -> Ty -> RegionId -> List UOpId -> ArgPayload -> ST s UOpId
      addNode o t h ss a = do
        nid <- readSTRef nextN; writeSTRef nextN (S nid)
        _ <- pushSTVec nodesVec (MkUOpNode nid o 0 t h ss a); pure nid
  closP <- addNode OpParam (TSum fam.sumId) 0 [] (ArgParamSlot 0 Owned)
  argPsVec <- newSTVec (length aTys)
  slotRef  <- newSTRef (the Nat 1)
  forEachST aTys (\t => do
    sl <- readSTRef slotRef; writeSTRef slotRef (S sl)
    p <- addNode OpParam t 0 [] (ArgParamSlot sl Owned); _ <- pushSTVec argPsVec p; pure ())
  argPs <- toListSTVec argPsVec
  let rootPs = closP :: argPs
      emitArm : RegionId -> LambdaSite -> ST s (List UOpId, UOpId)
      emitArm rid site = do
        fIdsVec <- newSTVec (length site.capTys)
        fiRef   <- newSTRef (the Nat 0)
        forEachST site.capTys (\ct => do
          fi <- readSTRef fiRef; writeSTRef fiRef (S fi)
          fid <- addNode OpField ct rid [closP] (ArgField fam.sumId site.ctorId fi)
          _ <- pushSTVec fIdsVec fid; pure ())
        fIds <- toListSTVec fIdsVec
        tcId <- addNode OpTailCall TUnit rid (argPs ++ fIds) (ArgCall site.liftedFnIdx site.liftedName)
        pure (fIds, tcId)
  case fam.lambdaIndices of
    [] => do
      crId <- addNode OpCrash TUnit 0 [] (ArgCrash CrashNoClauseMatched (MkLoc "" 0 0))
      nds <- toListSTVec nodesVec
      pure (MkFnGraph fam.dispatchName fnPars retT 0 nds [MkRegionNode 0 Nothing RgnFnBody rootPs [] crId])
    [onlyIdx] => do
      ms <- lookupST lamsTbl onlyIdx
      case ms of
        Nothing => do
          crId <- addNode OpCrash TUnit 0 [] (ArgCrash CrashNoClauseMatched (MkLoc "" 0 0))
          nds <- toListSTVec nodesVec
          pure (MkFnGraph fam.dispatchName fnPars retT 0 nds [MkRegionNode 0 Nothing RgnFnBody rootPs [] crId])
        Just site => do
          (stmts, termId) <- emitArm 0 site
          nds <- toListSTVec nodesVec
          pure (MkFnGraph fam.dispatchName fnPars retT 0 nds [MkRegionNode 0 Nothing RgnFnBody rootPs stmts termId])
    idxs@(_ :: _ :: _) => do
      tagId <- addNode OpTag (TInt W32 Unsigned) 0 [closP] ArgNone
      armsVec <- newSTVec (length idxs)
      forEachST idxs (\idx => do
        ms <- lookupST lamsTbl idx
        whenJustST ms (\site => do
          armId <- readSTRef nextR; writeSTRef nextR (S armId)
          (stmts, termId) <- emitArm armId site
          _ <- pushSTVec rgnsVec (MkRegionNode armId (Just 0) RgnSwitchArm [] stmts termId)
          _ <- pushSTVec armsVec (cast site.ctorId, armId); pure ()))
      defId <- readSTRef nextR; writeSTRef nextR (S defId)
      unrId <- addNode OpUnreachable TUnit defId [] (ArgUnreachable True)
      _ <- pushSTVec rgnsVec (MkRegionNode defId (Just 0) RgnSwitchArm [] [] unrId)
      arms <- toListSTVec armsVec
      swId <- addNode OpSwitch TUnit 0 [tagId] (ArgSwitch arms defId)
      nds <- toListSTVec nodesVec; rgs <- toListSTVec rgnsVec
      pure (MkFnGraph fam.dispatchName fnPars retT 0 nds (MkRegionNode 0 Nothing RgnFnBody rootPs [tagId] swId :: rgs))
