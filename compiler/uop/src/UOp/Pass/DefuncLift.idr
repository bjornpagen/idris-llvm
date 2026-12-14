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
  dirty      : STRef s Bool

public export
mkOrigST : FnGraph -> ST s (OrigST s)
mkOrigST fg = do
  let nCap = definitionCapacity fg
      rCap = regionCapacity fg
  nt <- loadNodeTblST fg.nodes
  rt <- loadRgnTblST fg.regions
  ct <- newSTTable rCap
  forEachST (reverse fg.regions) (\rn =>
    whenJustST rn.parent (\p => modifyST ct p (\cur => Just (rn.rgnId :: fromMaybe [] cur))))
  br <- newSTTable rCap
  forEachST (reverse fg.nodes) (\nd =>
    modifyST br nd.home (\cur => Just (nd.nodeId :: fromMaybe [] cur)))
  rmN <- newSTBitSet nCap; rmR <- newSTBitSet rCap; zc <- newSTBitSet nCap
  drt <- newSTRef False
  pure (MkOrigST fg nt rt ct br (S (length fg.regions)) rmN rmR zc drt)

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

export
extractBodyST : OrigST s -> LambdaSite -> Ty -> STTable s RegionId -> STTable s UOpId ->
                STVec s RegionId -> STVec s RegionId -> STVec s UOpId -> ST s (Either String FnGraph)
extractBodyST st site ty rMap nMap stk subRVec subNVec = do
  vis <- newSTBitSet (regionCapacity st.graph)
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
  nIdxRef <- newSTRef (the Nat 0)
  forEachST subNodes (numberValueST nIdxRef nMap)
  forEachST subRgns (\oldR => do
    numberValueST rIdxRef rMap oldR
    mr <- lookupST st.rgnTbl oldR
    whenJustST mr (\rn => forEachST rn.args (numberValueST nIdxRef nMap . argId)))
  let retain : UOpId -> ST s (List UOpId)
      retain u = do
        gone <- testBitST st.zeroCap u
        pure (if gone then [] else [u])
      move : RegionId -> ST s (Maybe RegionNode)
      move oldR = do
        Just r <- lookupST st.rgnTbl oldR | _ => pure Nothing
        let parent = if oldR == site.bodyRgn then {parent := Nothing, kind := RgnFnBody} r else r
        expandStmtsST retain parent >>= relocateRegionST nMap rMap
      bad = "liftLambda(" ++ site.liftedName ++ "): incomplete lexical relocation"
  Just root <- lookupST rMap site.bodyRgn | _ => pure (Left bad)
  Just lRgns <- mapStrictST move subRgns | _ => pure (Left bad)
  Just lNodes <- mapStrictST (\u => do
    Just nd <- lookupST st.nodeTbl u | _ => pure Nothing
    relocateNodeST nMap rMap nd) subNodes | _ => pure (Left bad)
  forEachST subNodes (setBitST st.rmNodes)
  forEachST subRgns (setBitST st.rmRgns)
  writeSTRef st.dirty True
  pure (Right (MkFnGraph site.liftedName ty root lNodes lRgns))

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
          Right liftedFn <- extractBodyST st site fam.sig.retTy rMap nMap stk subRVec subNVec
            | Left e => pure (Left e)
          let isZeroCap = isNil site.capParams
              bad = "missing lambda " ++ site.liftedName
          -- Applications still use the source family until all lambdas are lifted.
          Just lam <- lookupST st.nodeTbl site.lamNodeId | _ => pure (Left bad)
          insertST st.nodeTbl site.lamNodeId (retargetLambdaToClosureCtor fam.sumId site.ctorId isZeroCap lam)
          whenST isZeroCap (setBitST st.zeroCap site.lamNodeId)
          insertST lamsTbl siteIdx ({ liftedFnIdx := nextFnIdx } site)
          pure (Right liftedFn)
        _ => pure (Left ("missing origin graph or closure family for site #" ++ show siteIdx))

public export
finalizeOrigST : OrigST s -> ST s (Either String FnGraph)
finalizeOrigST st = do
  d <- readSTRef st.dirty
  ifST (not d) (pure (Right st.graph)) (do
    nds' <- mapListST (\nd => do mv <- lookupST st.nodeTbl nd.nodeId; pure (fromMaybe nd mv)) st.graph.nodes
    compactFnGraphCheckedST (withGraphNodes nds' st.graph) st.rmNodes st.rmRgns (testBitST st.zeroCap))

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
  b <- newFnBuildST fam.dispatchName fam.sig.retTy
  clos <- emitArgST b (TSum fam.sumId, Owned)
  args <- mapListST (emitArgST b) fam.sig.argParams
  let rootPs = clos :: args
      closP = clos.argId
      argPs = map argId args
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
      miss <- emitCrashTermST b defId CrashNoClauseMatched (MkLoc fam.dispatchName 0 0)
      arms <- toListSTVec armsVec
      swId <- emitSwitchTermST b 0 tagId arms defId
      addRootRegionST b 0 rootPs [tagId] swId
      armRgns <- toListSTVec armRgnsVec
      forEachST armRgns (\(armId, stmts, termId) => addChildRegionST b armId 0 RgnSwitchArm [] stmts termId)
      addChildRegionST b defId 0 RgnSwitchArm [] [] miss
      finishFnBuildST b 0
