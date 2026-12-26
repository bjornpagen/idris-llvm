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
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- Extract nested bodies before their enclosing body is detached. The ids of
-- lifted functions follow the order of their sources in the module.
public export
compareSites : LambdaSite -> LambdaSite -> Ordering
compareSites a b = case compare b.depth a.depth of
  EQ => if a.source == b.source then compare a.lamNodeId b.lamNodeId else compare a.lifted b.lifted
  ord => ord

public export
record OrigST (0 s : Type) where
  constructor MkOrigST
  graph      : FnGraph
  nodeTbl    : STMap UOpId s UOpNode
  rgnTbl     : STMap RegionId s RegionNode
  childTbl   : STMap RegionId s (List RegionId)
  nodesByRgn : STMap RegionId s (List UOpId)
  rgnLimit   : Nat
  rmNodes    : STSet UOpId s
  rmRgns     : STSet RegionId s
  zeroCap    : STSet UOpId s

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
liftSourcesST : (a -> LambdaSite) -> List a -> UIRModule -> ST s (STMap FnId s (OrigST s))
liftSourcesST site sites m = do
  owners <- newSTBitSet m.nextFn
  forEachST sites (\x => setBitST owners (site x).source)
  sources <- newSTTable m.nextFn
  forEachST m.fns (\fg => do
    True <- testBitST owners fg.fnId | False => pure ()
    source <- mkOrigST fg
    insertST sources fg.fnId source)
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
extractBodyST : OrigST s -> LambdaSite -> Ty -> STMap RegionId s RegionId -> STMap UOpId s UOpId ->
                STVec s RegionId -> STVec s RegionId -> STVec s UOpId -> ST s (Either VerifyError FnGraph)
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
  rIdxRef <- newSTRef emptyBound
  nIdxRef <- newSTRef emptyBound
  forEachST subNodes (numberValueST nIdxRef nMap)
  forEachST subRgns (\oldR => do
    numberValueST rIdxRef rMap oldR
    mr <- lookupST st.rgnTbl oldR
    whenJustST mr (\rn => forEachST rn.args (numberValueST nIdxRef nMap . argId)))
  let retain : UOpId -> ST s (List UOpId)
      retain u = do
        gone <- testBitST st.zeroCap u
        pure (if gone then [] else [u])
      move : RegionId -> ST s (Either VerifyError RegionNode)
      move oldR = do
        Right r <- orMissing ErrMissingRegion (lookupST st.rgnTbl) oldR | Left err => pure (Left err)
        let parent = if oldR == site.bodyRgn then {parent := Nothing, kind := RgnFnBody} r else r
        expandStmtsST retain parent >>= relocateRegionST nMap rMap
  Right root <- orMissing ErrMissingRegion (lookupST rMap) site.bodyRgn | Left err => pure (Left err)
  Right lRgns <- mapCheckedST move subRgns | Left err => pure (Left err)
  Right lNodes <- mapCheckedST (\u => do
    Right nd <- orMissing ErrMissingNode (lookupST st.nodeTbl) u | Left err => pure (Left err)
    relocateNodeST nMap rMap nd) subNodes | Left err => pure (Left err)
  forEachST subNodes (setBitST st.rmNodes)
  pure (Right (MkFnGraph site.lifted site.liftedName ty root lNodes lRgns))

public export
liftOneLambdaST : STMap FnId s (OrigST s) -> STMap RegionId s RegionId -> STMap UOpId s UOpId ->
                  STVec s RegionId -> STVec s RegionId -> STVec s UOpId ->
                  (ResolvedFamily, LambdaSite) -> ST s (Either VerifyError FnGraph)
liftOneLambdaST origTbl rMap nMap stk subRVec subNVec (fam, site) = do
  let bad = Left (ErrMissingNode site.lamNodeId)
  Just st <- lookupST origTbl site.source | _ => pure bad
  Right liftedFn <- extractBodyST st site fam.sig.resTy rMap nMap stk subRVec subNVec
    | Left e => pure (Left e)
  let isZeroCap = isNil site.capParams
  Just lam <- lookupST st.nodeTbl site.lamNodeId | _ => pure bad
  insertST st.nodeTbl site.lamNodeId (retargetLambdaToClosureCtor fam.sumId site.ctorId isZeroCap lam)
  whenST isZeroCap (setBitST st.zeroCap site.lamNodeId)
  pure (Right liftedFn)

-- A function without a site keeps its graph.
export
finalizeSourcesST : STMap FnId s (OrigST s) -> List FnGraph -> ST s (Either VerifyError (List FnGraph))
finalizeSourcesST sources = mapCheckedST (\fg => do
  Just st <- lookupST sources fg.fnId | _ => pure (Right fg)
  Right nodes <- mapCheckedST (orMissing ErrMissingNode (lookupST st.nodeTbl) . (.nodeId)) fg.nodes
    | Left err => pure (Left (ErrInFunction fg.fnName err))
  compactFnGraphCheckedST (withGraphNodes nodes fg) st.rmNodes st.rmRgns (testBitST st.zeroCap))

buildDispatcherCoreST : Bool -> ResolvedFamily -> ST s FnGraph
buildDispatcherCoreST exactSingle fam = do
  b <- newFnBuildST fam.dispatcher fam.dispatchName fam.sig.resTy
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
        tcId <- emitTailCallTermST b rid site.lifted (argPs ++ fIds)
        pure (fIds, tcId)
      finishCrashRoot : ST s FnGraph
      finishCrashRoot = do
        crId <- emitCrashTermST b rootId CrashNoClauseMatched (MkLoc "" 0 0)
        addRootRegionST b rootId rootPs [] crId
        finishFnBuildST b rootId
      emitSwitch : List LambdaSite -> ST s FnGraph
      emitSwitch sites = do
        tagId <- emitTagST b rootId closP
        arms <- mapListST (\site => do
          armId <- allocRegionIdST b
          (stmts, termId) <- emitArm armId site
          pure (cast {to=Integer} site.ctorId, armId, stmts, termId)) sites
        defId <- allocRegionIdST b
        miss <- emitCrashTermST b defId CrashNoClauseMatched (MkLoc fam.dispatchName 0 0)
        swId <- emitSwitchTermST b rootId tagId (map (\(key,r,_,_) => (key,r)) arms) defId
        addRootRegionST b rootId rootPs [tagId] swId
        forEachST arms (\(_, armId, stmts, termId) => addChildRegionST b armId rootId RgnSwitchArm [] stmts termId)
        addChildRegionST b defId rootId RgnSwitchArm [] [] miss
        finishFnBuildST b rootId
  case fam.sites of
    [] => finishCrashRoot
    -- A narrowed closure dispatcher with one reachable site has no runtime
    -- alternative, whereas a suspension still shares its sum with Running/Cached.
    [site] =>
      if exactSingle || site.ctorId == 0
        then do
          (stmts, termId) <- emitArm rootId site
          addRootRegionST b rootId rootPs stmts termId
          finishFnBuildST b rootId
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
