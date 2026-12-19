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

-- Extract nested bodies before their enclosing body is detached.
public export
compareSites : LambdaSite -> LambdaSite -> Ordering
compareSites a b = case compare b.depth a.depth of
  EQ => case compare a.fnIdx b.fnIdx of
    EQ => compare a.lamNodeId b.lamNodeId
    ord => ord
  ord => ord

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
  pure (MkOrigST fg nt rt ct br (length fg.regions) rmN rmR zc)

-- Both kinds of lift attach each creation site to its source ordinal.
-- Nested sites share the same removal marks. Extraction still follows
-- depth order, and a missing owner fails at the corresponding site.
export
liftSourcesST : (a -> LambdaSite) -> List a -> List (Nat, FnGraph) -> ST s (STTable s (OrigST s))
liftSourcesST site sites indexed = do
  let size = length indexed
  owners <- newSTBitSet (max 1 size)
  forEachST sites (\x => setBitST owners (site x).fnIdx)
  sources <- newSTTable size
  forEachST indexed (\(i, fg) => do
    True <- testBitST owners i | False => pure ()
    source <- mkOrigST fg
    insertST sources i source)
  pure sources

-- Every region has one lexical parent. Marking detached regions during
-- collection excludes both earlier nested lifts and duplicate visits.
-- A failed relocation aborts the entire transformation.
collectLiveSubtreeST : OrigST s -> RegionId -> STVec s RegionId ->
                       STVec s RegionId -> ST s (List RegionId)
collectLiveSubtreeST st rootR stk out = do
  clearSTVec stk; clearSTVec out
  _ <- pushSTVec stk rootR
  whileFuelST st.rgnLimit (do
    mr <- popSTVec stk
    case mr of
      Nothing => pure False
      Just r  => do
        seen <- testBitST st.rmRgns r
        unlessST seen (do
          setBitST st.rmRgns r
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
  subRgns <- collectLiveSubtreeST st site.bodyRgn stk subRVec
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
  pure (Right (MkFnGraph site.liftedName ty root lNodes lRgns))

public export
liftOneLambdaST : STTable s (OrigST s) -> STTable s ResolvedFamily ->
                  STTable s RegionId -> STTable s UOpId -> STVec s RegionId -> STVec s RegionId ->
                  STVec s UOpId -> LambdaSite -> ST s (Either String FnGraph)
liftOneLambdaST origTbl famsTbl rMap nMap stk subRVec subNVec site = do
  let bad = "missing lambda " ++ site.liftedName
  Just st <- lookupST origTbl site.fnIdx | _ => pure (Left bad)
  Just fam <- lookupST famsTbl site.closId | _ => pure (Left bad)
  Right liftedFn <- extractBodyST st site fam.sig.resTy rMap nMap stk subRVec subNVec
    | Left e => pure (Left e)
  let isZeroCap = isNil site.capParams
  Just lam <- lookupST st.nodeTbl site.lamNodeId | _ => pure (Left bad)
  insertST st.nodeTbl site.lamNodeId (retargetLambdaToClosureCtor fam.sumId site.ctorId isZeroCap lam)
  whenST isZeroCap (setBitST st.zeroCap site.lamNodeId)
  pure (Right liftedFn)

public export
finalizeOrigST : OrigST s -> ST s (Either String FnGraph)
finalizeOrigST st = do
  Just nodes <- mapStrictST (lookupST st.nodeTbl . (.nodeId)) st.graph.nodes
    | _ => pure (Left ("lost a definition in @" ++ st.graph.fnName))
  compactFnGraphCheckedST (withGraphNodes nodes st.graph) st.rmNodes st.rmRgns (testBitST st.zeroCap)

buildDispatcherCoreST : Bool -> ResolvedFamily -> ST s FnGraph
buildDispatcherCoreST exactSingle fam = do
  b <- newFnBuildST fam.dispatchName fam.sig.resTy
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
        tcId <- emitTailCallTermST b rid site.liftedName (argPs ++ fIds)
        pure (fIds, tcId)
      finishCrashRoot : ST s FnGraph
      finishCrashRoot = do
        crId <- emitCrashTermST b 0 CrashNoClauseMatched (MkLoc "" 0 0)
        addRootRegionST b 0 rootPs [] crId
        finishFnBuildST b 0
      emitSwitch : List LambdaSite -> ST s FnGraph
      emitSwitch sites = do
        tagId <- emitTagST b 0 closP
        arms <- mapListST (\site => do
          armId <- allocRegionIdST b
          (stmts, termId) <- emitArm armId site
          pure (cast {to=Integer} site.ctorId, armId, stmts, termId)) sites
        defId <- allocRegionIdST b
        miss <- emitCrashTermST b defId CrashNoClauseMatched (MkLoc fam.dispatchName 0 0)
        swId <- emitSwitchTermST b 0 tagId (map (\(key,r,_,_) => (key,r)) arms) defId
        addRootRegionST b 0 rootPs [tagId] swId
        forEachST arms (\(_, armId, stmts, termId) => addChildRegionST b armId 0 RgnSwitchArm [] stmts termId)
        addChildRegionST b defId 0 RgnSwitchArm [] [] miss
        finishFnBuildST b 0
  case fam.sites of
    [] => finishCrashRoot
    -- A narrowed closure dispatcher with one reachable site has no runtime
    -- alternative, whereas a suspension still shares its sum with Running/Cached.
    [site] =>
      if exactSingle || site.ctorId == 0
        then do
          (stmts, termId) <- emitArm 0 site
          addRootRegionST b 0 rootPs stmts termId
          finishFnBuildST b 0
        else emitSwitch [site]
    sites => emitSwitch sites

||| Pass the owned environment separately from the declared arguments.
||| Forward every declared ownership mode unchanged.
public export
buildDispatcherST : ResolvedFamily -> ST s FnGraph
buildDispatcherST = buildDispatcherCoreST False

||| Build a closure dispatcher whose site list is proven exhaustive for its
||| callers, allowing any singleton site to project directly without a switch.
public export
buildClosureDispatcherST : ResolvedFamily -> ST s FnGraph
buildClosureDispatcherST = buildDispatcherCoreST True
