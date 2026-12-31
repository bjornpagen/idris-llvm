-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Deepest-first lambda lifting (Step 3) and `__idris_apply_clos_<cid>`
||| dispatcher synthesis (Step 4) in rank-2 `Linear.ST`.
module UOp.Pass.Defunc.Lift

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Pass.Defunc.Collect
import UOp.Pass.Rewrite.Rules
import UOp.Pass.Tail.Loop
import UOp.Switch
import UOp.Literal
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
detach : OrigST s -> Nat -> List RegionId -> List RegionId -> ST s (Either VerifyError (List RegionId))
detach _ _ [] rev = pure (Right rev)
detach _ Z (r :: _) _ = pure (Left (ErrOrphanRegion r))
detach st (S k) (r :: todo) rev = do
  False <- testBitST st.rmRgns r | True => detach st k todo rev
  setBitST st.rmRgns r
  children <- lookupNatMapOr st.childTbl r []
  detach st k (reverseOnto todo children) (r :: rev)

extractBodyST : OrigST s -> LambdaSite -> Ty -> STMap RegionId s RegionId -> STMap UOpId s UOpId ->
                ST s (Either VerifyError FnGraph)
extractBodyST st site ty rMap nMap = do
  Right rev <- detach st st.rgnLimit [site.bodyRgn] [] | Left err => pure (Left err)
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
liftGroup : CloseStage -> (p : (UIRModule, List (ResolvedFamily, LambdaSite))) ->
            ST s (Either VerifyError (fs : List FnGraph ** (DeltaRow (fst p).fns fs, List FnGraph)))
liftGroup _ (m, []) = pure (Right (m.fns ** (identityDelta m.fns, [])))
liftGroup stage (m, sites) = do
  owners <- newSTBitSet m.nextFn
  forEachST sites (\(_, site) => setBitST owners site.source)
  sources <- newSTTable m.nextFn
  maxRRef <- newSTRef (the (Bound Regions) emptyBound)
  maxNRef <- newSTRef (the (Bound Definitions) emptyBound)
  forEachST m.fns (\fg => whenST !(testBitST owners fg.fnId) $ do
    let rCap = regionCapacity fg
        nCap = definitionCapacity fg
    modifySTRef maxRRef (\b => if rCap.size > b.size then rCap else b)
    modifySTRef maxNRef (\b => if nCap.size > b.size then nCap else b)
    mkOrigST fg >>= insertST sources fg.fnId)
  regions <- newSTTable !(readSTRef maxRRef)
  nodes <- newSTTable !(readSTRef maxNRef)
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
      compactAll : (rem : List FnGraph) ->
                   ((fs : List FnGraph) -> DeltaRow rem fs -> (out : List FnGraph ** DeltaRow m.fns out)) ->
                   ST s (Either VerifyError (out : List FnGraph ** DeltaRow m.fns out))
      compactAll [] resume = pure (Right (resume [] DeltaNil))
      compactAll (fg :: rest) resume = case !(lookupST sources fg.fnId) of
        Nothing => compactAll rest (\fs, d => resume (fg :: fs) (DeltaKeep d))
        Just st => do
          Right kept <- mapCheckedST (orMissing ErrMissingNode (lookupST st.nodeTbl) . (.nodeId)) fg.nodes
            | Left err => pure (Left (ErrInFunction fg.fnName err))
          Right g <- compactFnGraphCheckedST (withGraphNodes kept fg) st.rmNodes st.rmRgns (testBitST st.zeroCap)
            | Left err => pure (Left err)
          compactAll rest (\fs, d => resume (g :: fs) (DeltaReplace d))
  Right lifted <- mapCheckedST extract (sortBy (\a, b => compareSites (snd a) (snd b)) sites)
    | Left err => pure (Left err)
  Right (fs ** delta) <- compactAll m.fns (\xs, d => (xs ** d)) | Left err => pure (Left err)
  pure (Right (fs ** (delta, lifted)))

export
liftClosures : (UIRModule, List (ResolvedFamily, LambdaSite)) ->
               ST s (Either VerifyError (List FnGraph, List FnGraph))
liftClosures x = map (map (\(fs ** (_, lifted)) => (fs, lifted))) (liftGroup Functions x)

export
liftDelays : (p : (UIRModule, List (ResolvedFamily, LambdaSite))) ->
             ST s (Either VerifyError (fs : List FnGraph ** (DeltaRow (fst p).fns fs, List FnGraph)))
liftDelays = liftGroup Suspensions

dispatcherST : DispatchKind stage -> ResolvedFamily -> ST s FnGraph
dispatcherST kind fam = do
  b <- newEmptyFnArenaST fam.dispatcher fam.dispatchName fam.sig.resTy
  clos <- freshArgST b (TSum fam.sumId) Owned
  args <- mapListST (\(t, m) => freshArgST b t m) fam.sig.argParams
  let rootPs = clos :: args
      closP = clos.argId
      argPs = map argId args
      emitArm : RegionId -> LambdaSite -> ST s (List UOpId, UOpId)
      emitArm rid site = do
        (_, fields) <- foldListST (\(fi, rev), (ct, _) => do
          fid <- appendFreshStmtST b ct rid [closP] (InstField fam.sumId site.ctorId fi)
          pure (S fi, fid :: rev)) (0, []) site.capParams
        let fIds = reverse fields
        tcId <- appendFreshTermST b rid (argPs ++ fIds) (InstTailCall site.lifted Nothing)
        pure (fIds, tcId)
      finishCrashRoot : ST s FnGraph
      finishCrashRoot = do
        crId <- appendFreshTermST b rootId [] (InstCrash CrashNoClauseMatched (MkLoc "" 0 0))
        putRegionST b (MkRegionNode rootId Nothing RgnFnBody rootPs [] [] crId)
        freezeFnArenaST b
      emitSwitch : List LambdaSite -> ST s FnGraph
      emitSwitch sites = do
        tagId <- appendFreshStmtST b (TInt W32 Unsigned) rootId [closP] InstTag
        let build : LambdaSite -> ST s (Integer, RegionId, List UOpId, UOpId)
            build site = do
              armId <- allotST b.nextRgn
              (stmts, termId) <- emitArm armId site
              pure (cast site.ctorId, armId, stmts, termId)
        arms <- mapListST build sites
        let keys : List (Integer,RegionId)
            keys = map (\(key,r,_,_) => (key,r)) arms
            finish : List (Integer,RegionId) -> RegionId -> ST s ()
            finish cases def = do
              swId <- appendFreshTermST b rootId [tagId] (InstSwitch cases def)
              putRegionST b (MkRegionNode rootId Nothing RgnFnBody rootPs [] [tagId] swId)
              forEachST arms (\(_, r, ss, term) => putRegionST b (MkRegionNode r (Just rootId) RgnSwitchArm [] [] ss term))
            -- A narrowed site count is never the constructor domain.
            covered : Maybe (ClosedSwitch (length sites) keys)
            covered = case kind of
              WholeClosure => closedSwitch (length sites) keys
              _ => Nothing
        case covered of
          Just (OmitArm rest def _ _) => finish rest def
          Nothing => do
            defId <- allotST b.nextRgn
            miss <- appendFreshTermST b defId [] (InstCrash CrashNoClauseMatched (MkLoc fam.dispatchName 0 0))
            finish keys defId
            putRegionST b (MkRegionNode defId (Just rootId) RgnSwitchArm [] [] [] miss)
        freezeFnArenaST b
  case fam.sites of
    [] => finishCrashRoot
    -- A narrowed closure dispatcher with one reachable site has no runtime
    -- alternative, whereas a suspension still shares its sum with Running/Cached.
    [site] => case kind of
      ResumeDelay => emitSwitch [site]
      _ => do
        (stmts, termId) <- emitArm rootId site
        putRegionST b (MkRegionNode rootId Nothing RgnFnBody rootPs [] stmts termId)
        freezeFnArenaST b
    sites => emitSwitch sites

export
dispatchDelay : ResolvedFamily -> ST s FnGraph
dispatchDelay = dispatcherST ResumeDelay

export
dispatchClosure : (DispatchKind Functions, ResolvedFamily) -> ST s FnGraph
dispatchClosure (kind, fam) = dispatcherST kind fam
