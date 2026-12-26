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
import UOp.Pass
import UOp.Pass.DefuncCollect
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- Extract nested bodies before their enclosing body is detached. The ids of
-- lifted functions follow the order of their sources in the module.
compareSites : LambdaSite -> LambdaSite -> Ordering
compareSites a b = case compare b.depth a.depth of
  EQ => if a.source == b.source then compare a.lamNodeId b.lamNodeId else compare a.lifted b.lifted
  ord => ord

record OrigST (0 s : Type) where
  constructor MkOrigST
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
  -- Prepend both inventories. Draining each list onto its continuation
  -- restores the original sibling and definition orders.
  ct <- newSTTable rCap
  forEachST fg.regions (\r => whenJustST r.parent (\p => consNatMap ct p r.rgnId))
  br <- newSTTable rCap
  forEachST fg.nodes (\nd => consNatMap br nd.home nd.nodeId)
  rmN <- newSTBitSet nCap; rmR <- newSTBitSet rCap; zc <- newSTBitSet nCap
  pure (MkOrigST nt rt ct br (length fg.regions) rmN rmR zc)

-- Each region has one parent, so even the roots of previously detached
-- subtrees consume at most one visit each. Return reverse preorder.
detach : OrigST s -> Nat -> List RegionId -> List RegionId -> ST s (List RegionId)
detach _ _ [] rev = pure rev
detach _ Z _ rev = pure rev
detach st (S k) (r :: todo) rev = do
  False <- testBitST st.rmRgns r | True => detach st k todo rev
  setBitST st.rmRgns r
  children <- lookupNatMapOr st.childTbl r []
  detach st k (reverseOnto todo children) (r :: rev)

extractBodyST : OrigST s -> LambdaSite -> Ty -> STMap RegionId s RegionId -> STMap UOpId s UOpId ->
                ST s (Either VerifyError FnGraph)
extractBodyST st site ty rMap nMap = do
  rev <- detach st st.rgnLimit [site.bodyRgn] []
  let subRgns = reverse rev
  -- A definition belongs to exactly one home region.
  subNodes <- foldListST (\us, r => map (reverseOnto us) (lookupNatMapOr st.nodesByRgn r [])) [] rev
  rIdxRef <- newSTRef emptyBound
  nIdxRef <- newSTRef emptyBound
  forEachST subNodes (\u => numberValueST nIdxRef nMap u >> setBitST st.rmNodes u)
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
  -- Retire exactly the source keys numbered above, regardless of their high-water marks.
  forEachST subNodes (deleteST nMap)
  forEachST subRgns (\r => do
    deleteST rMap r
    whenJustST !(lookupST st.rgnTbl r) (\rn => forEachST rn.args (deleteST nMap . argId)))
  pure (Right (MkFnGraph site.lifted site.liftedName ty root lNodes lRgns))

-- Nested sites share removal marks. Finish all extractions in depth order
-- before compacting any owner. Delays already installed their payloads.
liftGroup : CloseStage -> (UIRModule, List (ResolvedFamily, LambdaSite)) ->
            ST s (Either VerifyError (List FnGraph, List FnGraph))
liftGroup _ (m, []) = pure (Right (m.fns, []))
liftGroup stage (m, sites) = do
  owners <- newSTBitSet m.nextFn
  forEachST sites (\(_, site) => setBitST owners site.source)
  sources <- newSTTable m.nextFn
  forEachST m.fns (\fg => whenST !(testBitST owners fg.fnId) (mkOrigST fg >>= insertST sources fg.fnId))
  regions <- newSTTable emptyBound
  nodes <- newSTTable emptyBound
  let extract : (ResolvedFamily, LambdaSite) -> ST s (Either VerifyError FnGraph)
      extract (fam, site) = do
        let atSite = ErrInFunction site.liftedName
            missing = ErrMissingNode site.lamNodeId
        Just st <- lookupST sources site.source
          | _ => pure (Left (case stage of Functions => atSite missing; Suspensions => missing))
        Right body <- extractBodyST st site fam.sig.resTy regions nodes
          | Left err => pure (Left (atSite err))
        case stage of
          Suspensions => pure (Right body)
          Functions => do
            Just lam <- lookupST st.nodeTbl site.lamNodeId | _ => pure (Left (atSite missing))
            let empty = isNil site.capParams
            insertST st.nodeTbl site.lamNodeId (retargetLambdaToClosureCtor fam.sumId site.ctorId empty lam)
            whenST empty (setBitST st.zeroCap site.lamNodeId)
            pure (Right body)
  Right lifted <- mapCheckedST extract (sortBy (\a, b => compareSites (snd a) (snd b)) sites)
    | Left err => pure (Left err)
  Right fs <- mapCheckedST (\fg => do
    Just st <- lookupST sources fg.fnId | _ => pure (Right fg)
    Right kept <- mapCheckedST (orMissing ErrMissingNode (lookupST st.nodeTbl) . (.nodeId)) fg.nodes
      | Left err => pure (Left (ErrInFunction fg.fnName err))
    compactFnGraphCheckedST (withGraphNodes kept fg) st.rmNodes st.rmRgns (testBitST st.zeroCap)) m.fns
    | Left err => pure (Left err)
  pure (Right (fs, lifted))

export
liftClosures : (1 work : ClosureWork (UIRModule, List (ResolvedFamily, LambdaSite))) ->
               ST s (Either VerifyError (List FnGraph, List FnGraph))
liftClosures work = fromClosures work (liftGroup Functions)

export
liftDelays : (1 work : DelayWork (UIRModule, List (ResolvedFamily, LambdaSite))) ->
             ST s (Either VerifyError (List FnGraph, List FnGraph))
liftDelays work = fromDelays work (liftGroup Suspensions)

dispatcherST : CloseStage -> ResolvedFamily -> ST s FnGraph
dispatcherST stage fam = do
  b <- newFnBuildST fam.dispatcher fam.dispatchName fam.sig.resTy
  clos <- emitArgST b (TSum fam.sumId, Owned)
  args <- mapListST (emitArgST b) fam.sig.argParams
  let rootPs = clos :: args
      closP = clos.argId
      argPs = map argId args
      emitArm : RegionId -> LambdaSite -> ST s (List UOpId, TermId)
      emitArm rid site = do
        (_, fields) <- foldListST (\(fi, rev), (ct, _) => do
          fid <- emitFieldST b rid fam.sumId site.ctorId fi ct closP
          pure (S fi, fid :: rev)) (0, []) site.capParams
        let fIds = reverse fields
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
    [site] => case stage of
      Suspensions => emitSwitch [site]
      Functions => do
        (stmts, termId) <- emitArm rootId site
        addRootRegionST b rootId rootPs stmts termId
        finishFnBuildST b rootId
    sites => emitSwitch sites

||| Pass the owned environment separately from the declared arguments.
||| Forward every declared ownership mode unchanged.
export
dispatchDelay : (1 work : DelayWork ResolvedFamily) -> ST s FnGraph
dispatchDelay work = fromDelays work (dispatcherST Suspensions)

||| Build a closure dispatcher whose site list is proven exhaustive for its
||| callers, allowing any singleton site to project directly without a switch.
export
dispatchClosure : (1 work : ClosureWork ResolvedFamily) -> ST s FnGraph
dispatchClosure work = fromClosures work (dispatcherST Functions)
