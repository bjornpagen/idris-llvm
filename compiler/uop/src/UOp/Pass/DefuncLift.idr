-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Deepest-first lambda lifting (Step 3) and `__idris_apply_clos_<cid>`
||| dispatcher synthesis (Step 4) in rank-2 `Linear.ST`.
module UOp.Pass.DefuncLift

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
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
liftOneLambdaST : Nat -> STTable s (OrigST s) -> STTable s LambdaSite -> STTable s ResolvedFamily ->
                  STTable s RegionId -> STTable s UOpId -> STVec s RegionId -> STVec s RegionId ->
                  STVec s UOpId -> Nat -> ST s (Either String FnGraph)
liftOneLambdaST nextFnIdx origTbl lamsTbl famsTbl rMap nMap stk subRVec subNVec siteIdx = do
  mSite <- lookupST lamsTbl siteIdx
  case mSite of
    Nothing   => pure (Left ("missing lambda site #" ++ show siteIdx))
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
          errRef <- newSTRef (the (Maybe String) Nothing)
          let reqR = requireRemapST errRef "region" rMap
              reqN = requireRemapST errRef "node" nMap
              -- Preserve exact declared OwnershipMode on both explicit args and captures
              -- parsed once at DefuncCollect (zero synthesized Owned defaults).
              liftedParams = site.argParams ++ site.capParams
              liftedRet    = fam.sig.retTy
          hasZc <- readSTRef st.hasZeroCap
          let skipStmt : UOpId -> ST s Bool
              skipStmt su = ifST hasZc (testBitST st.zeroCap su) (pure False)
          liftedRgnsVec <- newSTVec (length subRgns)
          forEachST subRgns (\oldR => do
            mrn <- lookupST st.rgnTbl oldR
            whenJustST mrn (\rn => do
              newId <- reqR oldR
              par'  <- ifST (oldR == site.bodyRgn) (pure Nothing) (
                         case rn.parent of
                           Nothing => pure Nothing
                           Just p  => map Just (reqR p))
              let knd' = if oldR == site.bodyRgn then RgnFnBody else rn.kind
              rn' <- remapRegionCheckedST errRef nMap rMap newId par' knd' (\_ => pure False) skipStmt rn
              _ <- pushSTVec liftedRgnsVec rn'; pure ()))
          liftedNodesVec <- newSTVec (length subNodes)
          forEachST subNodes (\oldU => do
            mnd <- lookupST st.nodeTbl oldU
            whenJustST mnd (\nd => do
              newId <- reqN oldU
              nd' <- remapNodeCheckedST errRef nMap rMap newId nd
              _ <- pushSTVec liftedNodesVec nd'; pure ()))
          mErr <- readSTRef errRef
          case mErr of
            Just err => pure (Left ("liftLambda(" ++ site.liftedName ++ "): " ++ err))
            Nothing  => do
              lRgns  <- toListSTVec liftedRgnsVec
              lNodes <- toListSTVec liftedNodesVec
              let liftedFn  = MkFnGraph site.liftedName liftedParams liftedRet 0 lNodes lRgns
                  isZeroCap = isNil site.capParams
              -- Keep `nd.ty = TClosure cid` until Step 6 so Step 5 recognizes every OpApply.
              mLam <- lookupST st.nodeTbl site.lamNodeId
              whenJustST mLam (\lamNd =>
                insertST st.nodeTbl site.lamNodeId (retargetLambdaToClosureCtor fam.sumId site.ctorId isZeroCap lamNd))
              whenST isZeroCap (do setBitST st.zeroCap site.lamNodeId; writeSTRef st.hasZeroCap True)
              forEachST subNodes (setBitST st.rmNodes)
              forEachST subRgns  (setBitST st.rmRgns)
              writeSTRef st.dirty True
              insertST lamsTbl siteIdx ({ liftedFnIdx := nextFnIdx } site)
              pure (Right liftedFn)
        _ => pure (Left ("missing origin graph or closure family for site #" ++ show siteIdx))

public export
finalizeOrigST : OrigST s -> ST s (Either String FnGraph)
finalizeOrigST st = do
  d <- readSTRef st.dirty
  ifST (not d) (pure (Right st.graph)) (do
    nds' <- mapListST (\nd => do mv <- lookupST st.nodeTbl nd.nodeId; pure (fromMaybe nd mv)) st.graph.nodes
    hzc  <- readSTRef st.hasZeroCap
    rgs' <- ifST (not hzc) (pure st.graph.regions) (
              mapListST (\rn => do
                acc <- newSTRef (the (List UOpId) [])
                forEachST rn.stmts (\su => do
                  zc <- testBitST st.zeroCap su
                  unlessST zc (modifySTRef acc (su ::)))
                rev <- readSTRef acc
                pure (withRegionStmts (reverse rev) rn)) st.graph.regions)
    compactFnGraphCheckedST (withGraphBody nds' rgs' st.graph) st.rmNodes st.rmRgns)

||| Synthesize `__idris_apply_clos_<cid>` from a validated `ResolvedFamily`.
|||
||| Linear forwarding invariants:
||| - Explicit parameters preserve `fam.sig.argParams` (`Borrow`, `Owned`, or
|||   shared `Unique`) verbatim — never clobbering declared modes to `Owned`.
||| - The closure environment parameter `closP` (slot 0) is ALWAYS `Owned`,
|||   NEVER fabricating `Unique` even when an arm unpacks a capture forwarded
|||   to a `Unique` capture parameter; `Perceus.checkUniquenessPromises` (RO)
|||   enforces exclusivity dynamically across `OpField` -> `closP`.
public export
buildDispatcherST : ResolvedFamily -> STTable s LambdaSite -> ST s FnGraph
buildDispatcherST fam lamsTbl = do
  let argSpecs = fam.sig.argParams
      retT     = fam.sig.retTy
      fnPars   = (TSum fam.sumId, Owned) :: argSpecs
  b <- newFnBuildST fam.dispatchName fnPars retT
  closP <- emitParamST b 0 0 (TSum fam.sumId) Owned
  argPsVec <- newSTVec (length argSpecs)
  slotRef  <- newSTRef (the Nat 1)
  forEachST argSpecs (\(t, m) => do
    sl <- readSTRef slotRef; writeSTRef slotRef (S sl)
    p <- emitParamST b 0 sl t m; _ <- pushSTVec argPsVec p; pure ())
  argPs <- toListSTVec argPsVec
  let rootPs = closP :: argPs
      emitArm : RegionId -> LambdaSite -> ST s (List UOpId, TermId)
      emitArm rid site = do
        fIdsVec <- newSTVec (length site.capParams)
        fiRef   <- newSTRef (the Nat 0)
        forEachST site.capParams (\(ct, _) => do
          fi <- readSTRef fiRef; writeSTRef fiRef (S fi)
          fid <- emitFieldST b rid fam.sumId site.ctorId fi ct closP
          _ <- pushSTVec fIdsVec fid; pure ())
        fIds <- toListSTVec fIdsVec
        tcId <- emitTailCallTermST b rid site.liftedFnIdx site.liftedName (argPs ++ fIds)
        pure (fIds, tcId)
      finishCrashRoot : ST s FnGraph
      finishCrashRoot = do
        crId <- emitCrashTermST b 0 CrashNoClauseMatched (MkLoc "" 0 0)
        addRootRegionST b 0 rootPs [] crId
        finishFnBuildST b 0
  case fam.lambdaIndices of
    [] => finishCrashRoot
    [onlyIdx] => do
      ms <- lookupST lamsTbl onlyIdx
      case ms of
        Nothing => finishCrashRoot
        Just site => do
          (stmts, termId) <- emitArm 0 site
          addRootRegionST b 0 rootPs stmts termId
          finishFnBuildST b 0
    idxs@(_ :: _ :: _) => do
      tagId <- emitTagST b 0 closP
      armsVec <- newSTVec (length idxs)
      armRgnsVec <- newSTVec (S (length idxs))
      forEachST idxs (\idx => do
        ms <- lookupST lamsTbl idx
        whenJustST ms (\site => do
          armId <- allocRegionIdST b
          (stmts, termId) <- emitArm armId site
          _ <- pushSTVec armRgnsVec (armId, stmts, termId)
          _ <- pushSTVec armsVec (cast site.ctorId, armId); pure ()))
      defId <- allocRegionIdST b
      unrId <- emitUnreachableTermST b defId
      arms <- toListSTVec armsVec
      swId <- emitSwitchTermST b 0 tagId arms defId
      addRootRegionST b 0 rootPs [tagId] swId
      armRgns <- toListSTVec armRgnsVec
      forEachST armRgns (\(armId, stmts, termId) => addChildRegionST b armId 0 RgnSwitchArm [] stmts termId)
      addChildRegionST b defId 0 RgnSwitchArm [] [] unrId
      finishFnBuildST b 0
