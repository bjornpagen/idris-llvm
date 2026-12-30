-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Interprocedural inlining, constructor specialization, and arm peeling with
||| dependency-scoped incremental invalidation and single final delta admission.
module UOp.Pass.Inline

import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Pass.Carrier
import UOp.Pass.Dce
import UOp.Pass.Graph
import public UOp.Pass.Inline.Rules
import public UOp.Pass.Inline.Specialize
import UOp.Pass.OptNotes
import UOp.Pass.Rewrite.Body
import UOp.Props
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

||| `Right True` = retire single-use body, `Right False` = copy non-cyclic body.
admitWholeBody : FnInlineInfo -> (tail, ret : Bool) -> (cnt : Nat) -> (cyclic : Bool) -> Either OptDeclineReason Bool
admitWholeBody info tail ret cnt cyc = case info.opClass of
  HardBlocked => Left DeclInlineSingleUseBlock
  _ => case (info.uniqueUse, info.hasExitVal) of
    (ConsumesUnique, _) => Left DeclInlineRetained
    (_, False) => Left DeclInlineNoExitVal
    _ => case info.opClass of
      SoftBlocked => if tail && not ret && cnt == 1 then Right True else Left DeclInlineHasBlockOp
      SingleDelay =>
        if ret then Left DeclInlineRetained
        else if cyc then Left DeclInlineSelfRec
        else Right False
      BranchingClean => case (info.scopeShape, ret) of
        (HasScopedArgs, False) => Left DeclInlineHasJoin
        (HasJoins, True) => if tail then (if cnt == 1 then Right True else Left DeclInlineSingleUseBlock) else Left DeclInlineRetained
        (_, False) => if cnt == 1 then Right True else Left DeclInlineSingleUseBlock
        _ => Left DeclInlineSingleUseBlock
      NonLeafClean => case (info.scopeShape, ret) of
        (HasScopedArgs, False) => Left DeclInlineHasJoin
        (HasJoins, True) => if tail then (if cyc then Left DeclInlineSelfRec else Right False) else Left DeclInlineRetained
        (_, False) => if cnt == 1 then Right True else if cyc then Left DeclInlineSelfRec else Right False
        (_, True) => if tail then (if cyc then Left DeclInlineSelfRec else Right False) else Left DeclInlineRetained
      LeafClean => case (info.scopeShape, ret) of
        (HasScopedArgs, False) => Left DeclInlineHasJoin
        (HasJoins, True) => if tail then (if cyc then Left DeclInlineSelfRec else Right False) else Left DeclInlineRetained
        (_, False) => if cnt == 1 then Right True else if cyc then Left DeclInlineSelfRec else Right False
        _ => if cyc then Left DeclInlineSelfRec else Right False
      HardBlocked => Left DeclInlineSingleUseBlock

specKeyOf : InlineSession s -> FnGraph -> ST s SpecKey
specKeyOf sess fg = map (originSpecKey . fromMaybe (baseOrigin fg)) (lookupST sess.origins fg.fnId)

cleanupAfterInlineST : InlineSession s -> SM.SortedMap UOpId OrigConId -> FnGraph ->
                       ST s (Either RewriteError (FnGraph, SM.SortedMap UOpId OrigConId, Nat, Nat))
cleanupAfterInlineST sess conMap fg = do
  Right (g1, mCnt) <- cleanLocalST InlineMemos fg | Left err => pure (Left err)
  Right (g2, j1) <- cleanLocalST (SimplifyJoins sess.rows) g1 | Left err => pure (Left err)
  Right f3 <- foldLocalST (LocalFields sess.rows) g2 | Left err => pure (Left err)
  Right f4 <- foldLocalST LocalSwitches f3.graph | Left err => pure (Left err)
  let MkCompactedMap c carried = compactInlineMap conMap f4.graph
  pure (Right (c, carried, mCnt, j1))

preserveFieldOwners : InlineSession s -> BodyIndex s -> UOpNode -> UOpId -> Maybe (PeelPlan UOpId) -> ST s (Maybe (PeelPlan UOpId))
preserveFieldOwners sess caller site arg plan@(Just (MkPeelPlan fields@(_ :: _) nodes _)) = do
  let exposed = \ty, u => (isManagedTy ty || isStrictlyLinearTy ty) && any ((== u) . fst) fields
      hasUniq : List (Ty, OwnershipMode) -> List UOpId -> Bool
      hasUniq ((t, m) :: ps) (u :: us) = (m == Unique && exposed t u) || hasUniq ps us
      hasUniq _ _ = False
  forwards <- anyListST (\nd => case directCall nd of Just ct => maybe (pure True) (\t => pure (hasUniq t.params nd.src)) !(lookupST sess.bodies ct.callee); _ => pure False) nodes
  ifST forwards (map (\u => if u then plan else Nothing) (onlyReader caller arg site.nodeId)) (pure plan)
preserveFieldOwners _ _ _ _ plan = pure plan

peelAtDefinition : InlineSession s -> FnGraph -> RegionNode -> Nat -> ST s Bool
peelAtDefinition sess cal root cid = do
  [tag] <- pure root.stmts | _ => pure False
  let known = map (\n => if n.nodeId == tag then knownTag n cid else n) cal.nodes
      roots = replaceRegion (retainBindings root []) cal.regions
  Right folded <- foldLocalST LocalSwitches (withGraphBody known roots cal) | Left _ => pure False
  True <- pure folded.changed | False => pure False
  calCons <- lookupNatMapOr sess.conOrigins cal.fnId SM.empty
  let MkCompactedMap g carried = compactInlineMap calCons folded.graph
  True <- pure (hasUniqueSumParam g) | False => pure False
  replaceBodyST sess cal.fnId g carried True
  modifySTRef sess.statsRef (\a => { armsPeeled $= S } a)
  pure True

data Expansion = Body Bool | Arm Nat RegionId (PeelPlan UOpId)

substitution : List UOpNode -> Bool
substitution = go True where
  go : Bool -> List UOpNode -> Bool
  go _ [] = True
  go free (n :: ns) = case n.op of
    OpReturn => go free ns; OpConst => go free ns
    op => free && opRole op == RolePure && go False ns

keepsDrops : BodyIndex s -> List UOpNode -> RegionNode -> UOpNode -> ST s Bool
keepsDrops scope usedNodes root n =
  let omitted = filter (\(p, _) => not (any (\nd => elem p.argId nd.src) usedNodes)) (zip root.args n.src)
      mayDrop = \(p, u) => case p.argMode of
        Borrow => pure True; Unique => pure False
        Owned => if independentValue p.argTy then pure True else do
          Just actual <- indexedNode scope u | _ => pure False
          InstConst (CAtom _ _) <- pure actual.instr | _ => pure False
          pure True
  in ifST !(allListST mayDrop omitted) (discardActuals scope (map snd omitted)) (pure False)

export
exposeOwnerCases : (FnId -> Bool) -> Demands -> Either VerifyError Demands
exposeOwnerCases protected d = runST (\s => do
  let m = demandProgram d
      owners = mapMaybe candidate m.fns
  False <- pure (null owners) | True => pure (Right d)
  bodies <- indexFnsST {s} m
  pending <- newSTTable {a=(FnGraph, List BlockArg, BodyIndex s, UOpNode)} m.nextFn
  edits <- newSTTable {a=BodyIndex s} m.nextFn
  changed <- newSTRef False; fault <- newSTRef (the (Maybe VerifyError) Nothing)
  let queue : FnGraph -> List BlockArg -> BodyIndex s -> List FnId -> UOpNode -> ST s (List FnId)
      queue f args ix todo n = case target f n of Nothing => pure todo; Just k => insertST pending k (f, args, ix, n) >> pure (k :: todo)
  seeds <- foldListST (\todo, (f, args) => do ix <- indexBody f; foldListST (queue f args ix) todo f.nodes) [] owners
  Right _ <- visitOnceCheckedST m.nextFn seeds (\k => do
    Just (f, args, ix, site) <- lookupST pending k | Nothing => pure []
    Just cal <- lookupST bodies k | Nothing => pure []
    False <- pure (any (isSelfCall k) cal.nodes || cal.retTy /= f.retTy) | True => pure []
    Just root <- pure (fastRootRegion cal) | Nothing => pure []
    Just info <- classifyCaseST bodies (indexedNode ix) args site cal root | Nothing => pure []
    Right True <- pure (admitWholeBody info True (not (privateBoundary d k)) (externalCalls d k) True) | _ => pure []
    True <- keepsDrops ix cal.nodes root site | False => pure []
    Just edit <- spliceAt ix cal site cal.root Nothing
      | Nothing => writeSTRef fault (Just (ErrInFunction f.fnName (ErrBadRootRegion site.home))) >> pure []
    publish ix edit; deleteST bodies k; insertST edits f.fnId ix; writeSTRef changed True
    foldListST (queue f args ix) [] (additions edit)) | Left k => pure (Left (ErrMissingFunction k))
  Nothing <- readSTRef fault | Just err => pure (Left err)
  True <- readSTRef changed | False => pure (Right d)
  let rows = constructorRows m.sums
  live <- filterListST (containsST bodies . (.fnId)) m.fns
  Right fs <- mapCheckedST (\f => do
    Just ix <- lookupST edits f.fnId | Nothing => pure (Right f)
    after <- readBody ix f
    Right folded <- foldLocalST (LocalFields rows) after | Left err => pure (Left (ErrInFunction f.fnName (invalid err)))
    pure (Right (compactInline folded.graph))) live | Left err => pure (Left err)
  pure (Right (observeCalls ({fns := fs} m))))
  where
    target : FnGraph -> UOpNode -> Maybe FnId
    target f n = case n.instr of
      InstTailCall k => if k /= f.fnId && externalCalls d k == 1 && privateBoundary d k && not (protected k) then Just k else Nothing
      _ => Nothing
    candidate : FnGraph -> Maybe (FnGraph, List BlockArg)
    candidate f = case (f.retTy, f.rootArgs) of
      (TSum sid, Just args) =>
        let owned = filter (\a => uniqueSumId a == Just sid) args
        in if not (null owned || protected f.fnId) && any (isJust . target f) f.nodes &&
              any (\n => n.op == OpField && any (\a => elem a.argId n.src) owned) f.nodes
           then Just (f, owned) else Nothing
      _ => Nothing
    invalid : RewriteError -> VerifyError
    invalid (ErrPureDepCycle v) = ErrCyclicPureDag v
    invalid (ErrRegionCycle r) = ErrCyclicRegionTree r
    invalid (ErrMalformedSpine r) = ErrBadRootRegion r
    invalid (ErrInvalidSplitPlan fn) = ErrMissingFunction fn
    invalid (ErrMissingRef v) = ErrMissingNode v
    invalid (UOp.Pass.Rewrite.Body.ErrMissingRegion r) = UOp.Arena.Error.ErrMissingRegion r

sweepCaller : InlineSession s -> Bool -> FnId -> ST s (Either RewriteError Bool)
sweepCaller sess countVisit i = do
  Just f <- lookupST sess.bodies i | Nothing => pure (Right False)
  recordDirtyVisitST sess i countVisit
  True <- pure (anyList isCallNode f.nodes) | False => pure (Right False)
  scope <- indexBody f; spliced <- newSTRef False; peeledDef <- newSTRef False
  callerKey <- specKeyOf sess f
  let visit : UOpId -> ST s ()
      visit u = do
        Just n <- indexedNode scope u | Nothing => pure ()
        let tail = n.op == OpTailCall
        Just ct <- pure (directCall n) | Nothing => pure ()
        Just cal <- lookupST sess.bodies ct.callee | Nothing => pure ()
        let ci = cal.fnId
            note = emitOptNoteST sess.optNotes PassInline f.fnName (SubjCallee cal.fnName)
        False <- pure (ci == f.fnId) | True => note (OptDeclined DeclInlineSelfRec)
        False <- isFixedSessST sess ci | True => note (OptDeclined DeclInlineFixed)
        Just info <- lookupST sess.infoTbl ci | Nothing => pure ()
        Just root <- pure (fastRootRegion cal) | Nothing => pure ()
        let (width, key) = case info.switchInput of { TagOf k _ => selectInput k n.src; _ => (length n.src, Nothing) }
        True <- pure (cal.retTy == (if tail then f.retTy else n.ty) && length root.args == width) | False => pure ()
        True <- originalSite scope u | False => pure ()
        count <- lookupNatMapOr sess.callCount ci 0
        retained <- isRetainedSessST sess ci; cyclic <- containsST sess.recursive ci
        False <- pure (case info.uniqueUse of ConsumesUnique => True; _ => False)
          | True => case (count, cyclic, info.switchInput, key) of
              (1, False, TagOf _ _, Just arg) => do
                Just (_, cid, _) <- indexedConstructor scope n.home arg | Nothing => note (OptDeclined DeclInlineRetained)
                ifST !(peelAtDefinition sess cal root cid) (writeSTRef peeledDef True >> note (OptApplied AppInlinePeel)) (note (OptDeclined DeclInlineRetained))
              _ => note (OptDeclined DeclInlineRetained)
        let whole = admitWholeBody info tail retained count cyclic
        peeled <- case (info.switchInput, key) of
          (TagOf _ p, Just arg) => do
            Just (sid, cid, fs) <- indexedConstructor scope n.home arg | Nothing => pure Nothing
            Just sw <- pure (find (\nd => nd.nodeId == root.term) cal.nodes) | Nothing => pure Nothing
            InstSwitch arms fall <- pure sw.instr | _ => pure Nothing
            let r = dispatch (cast cid) arms fall
            cand <- canPeelArmST cal r p sid cid (Just fs) (n.op == OpCall) False
            map (map (Arm cid r)) (preserveFieldOwners sess scope n arg cand)
          _ => pure Nothing
        Just choice <- pure (peeled <|> either (const Nothing) (Just . Body) whole)
          | Nothing => note (OptDeclined (either id (const DeclInlineSpliceFailed) whole))
        calKey <- specKeyOf sess cal
        let armKey = case choice of { Body _ => Nothing; Arm c _ _ => Just c }
            label = (callerKey, calKey, armKey)
            retiring = case (choice, retained) of (Body True, False) => True; _ => False
            usedNodes = case choice of Body _ => cal.nodes; Arm _ _ pl => pl.armNodes
            replicates = not (substitution cal.nodes)
        prior <- readSTRef sess.spentInlines
        False <- pure (replicates && isJust (SM.lookup label prior)) | True => note (OptDeclined DeclInlineHistorySeen)
        ifST !(keepsDrops scope usedNodes root n) (do
          mEdit <- case choice of Body _ => spliceAt scope cal n cal.root Nothing; Arm _ entry pl => spliceAt scope cal n entry (Just pl)
          Just edit <- pure mEdit | Nothing => note (OptDeclined DeclInlineSpliceFailed)
          calCons <- lookupNatMapOr sess.conOrigins ci SM.empty
          callerCons0 <- lookupNatMapOr sess.conOrigins i SM.empty
          let callerCons1 = foldl (\acc, (oldId, newId) => maybe acc (\orig => SM.insert newId orig acc) (SM.lookup oldId calCons))
                                  callerCons0 (spliceOriginMap edit)
          unlessST (null callerCons1) (insertST sess.conOrigins i callerCons1)
          targetsST (additions edit) (\j => addCallEdgeST sess i j 1)
          removeCallEdgeST sess (Just i) i ci 1
          whenST retiring (retireBodyST sess ci (Just i))
          note (OptApplied (case choice of Arm _ _ _ => AppInlinePeel; Body _ => if tail then AppInlineTail else AppInlineCall))
          modifySTRef sess.statsRef (\a => case choice of Arm _ _ _ => { armsPeeled $= S } a; Body _ => if tail then { tailCallsInlined $= S } a else { callsInlined $= S } a)
          whenST (replicates && not retiring) (modifySTRef sess.spentInlines (SM.insert label ()))
          modifySTRef sess.novelRound S; writeSTRef spliced True; publish scope edit) (note (OptDeclined DeclInlineRetained))
  forEachST f.regions (\r => forEachST r.stmts visit >> visit r.term)
  if !(readSTRef spliced)
    then do
      after <- readBody scope f
      callerCons <- lookupNatMapOr sess.conOrigins i SM.empty
      Right (clean, carriedCons, m, j) <- cleanupAfterInlineST sess callerCons after | Left err => pure (Left err)
      finishSpliceBodyST sess i clean carriedCons
      modifySTRef sess.statsRef (\a => { memosInlined $= (+ m), joinsSimplified $= (+ j) } a)
      pure (Right True)
    else do
      peeled <- readSTRef peeledDef
      pure (Right peeled)

ensureDenseST : FnId -> FnGraph -> SM.SortedMap UOpId OrigConId ->
                ST s (Either RewriteError (FnGraph, SM.SortedMap UOpId OrigConId, Bool))
ensureDenseST fn f origCons =
  if isDense f then pure (Right (f, origCons, False))
  else let entries = SM.toList origCons in
       case packWithSites f (map fst entries) of
         Left (Left _) => pure (Left (ErrInvalidSplitPlan fn))
         Left (Right u) => pure (Left (ErrMissingRef u))
         Right (p, moved) => pure (Right (p, SM.fromList (zip moved (map snd entries)), True))

prepareOneST : InlineSession s -> Bool -> FnId -> ST s (Either RewriteError ())
prepareOneST sess countVisit fn = do
  Just f <- lookupST sess.bodies fn | Nothing => pure (Right ())
  recordDirtyVisitST sess fn countVisit
  origCons <- lookupNatMapOr sess.conOrigins fn SM.empty
  Right (f1, cons1, packed) <- ensureDenseST fn f origCons | Left err => pure (Left err)
  Right folded <- foldLocalST (LocalFields sess.rows) f1 | Left err => pure (Left err)
  Right (g, j) <- cleanLocalST (SimplifyJoins sess.rows) folded.graph | Left err => pure (Left err)
  if not (packed || folded.changed || j > 0) then pure (Right ()) else do
    let MkCompactedMap out carried = if folded.changed || j > 0 then compactInlineMap cons1 g else MkCompactedMap f1 cons1
    whenST (j > 0) (modifySTRef sess.statsRef (\a => { joinsSimplified $= (+ j) } a))
    replaceBodyST sess fn out carried False
    pure (Right ())

finalMemoOneST : InlineSession s -> Bool -> FnId -> ST s (Either RewriteError ())
finalMemoOneST sess countVisit fn = do
  Just f <- lookupST sess.bodies fn | Nothing => pure (Right ())
  recordDirtyVisitST sess fn countVisit
  True <- pure (hasLocalMemo f) | False => pure (Right ())
  Right (fg1, m1) <- cleanLocalST InlineMemos f | Left err => pure (Left err)
  if m1 == 0 then pure (Right ()) else do
    origCons <- lookupNatMapOr sess.conOrigins fn SM.empty
    let MkCompactedMap out carried = compactInlineMap origCons fg1
    modifySTRef sess.statsRef (\a => { memosInlined $= (+ m1) } a)
    replaceBodyST sess fn out carried True
    pure (Right ())

runCheckedUnitST : (a -> ST s (Either e ())) -> List a -> ST s (Either e ())
runCheckedUnitST _ [] = pure (Right ())
runCheckedUnitST f (x :: xs) = do
  Right () <- f x | Left err => pure (Left err)
  runCheckedUnitST f xs

pinRetainedBaseST : InlineSession s -> ST s ()
pinRetainedBaseST sess = do
  rm <- readSTRef sess.retainedBaseSet
  forEachST (SM.toList rm) (\(u, ()) => whenST !(containsST sess.bodies u) (insertST sess.pinned u ()))

initFirstWaveST : InlineSession s -> ST s (Either RewriteError (List (List FnId)))
initFirstWaveST sess = do
  added0 <- toListSTVec sess.addedOrder
  let allIds = sess.origIds ++ added0
  Right () <- runCheckedUnitST (prepareOneST sess False) allIds | Left err => pure (Left err)
  refreshCarriersST sess
  curNext <- readSTRef sess.nextFn
  seedAct <- newSTVec 8
  forEachST sess.origIds (\fn => do
    True <- containsST sess.bodies fn | False => pure ()
    ret <- isRetainedSessST sess fn
    whenST (ret && within curNext fn) (ignore (pushSTVec seedAct fn)))
  Right activeView <- visitOnceCheckedST curNext !(toListSTVec seedAct) (\i => case !(lookupST sess.bodies i) of
    Nothing => pure []
    Just g => do
      insertST sess.infoTbl i !(classifyFnST (lookupST sess.bodies) g)
      cm <- lookupNatMapOr sess.calleeMult i SM.empty
      pure (filter (within curNext) (map fst (SM.toList cm)))) | Left badFn => pure (Left (ErrInvalidSplitPlan badFn))
  forEachST allIds (\fn => do
    True <- containsST sess.bodies fn | False => pure ()
    live <- memberVisited activeView fn
    unlessST live (retireBodyST sess fn Nothing))
  pinRetainedBaseST sess
  refreshCarriersST sess
  edges <- newSTIdTable curNext (the (List FnId) [])
  forEachST allIds (\fn => do
    True <- containsST sess.bodies fn | False => pure ()
    cm <- lookupNatMapOr sess.calleeMult fn SM.empty
    let cs = filter (within curNext) (map fst (SM.toList cm))
    writeIdTable edges fn cs)
  rawComps <- idComponentsST edges
  liveComps <- newSTVec (max 4 (length rawComps))
  forEachST rawComps (\comp => do
    live <- filterListST (containsST sess.bodies) comp
    case live of
      [] => pure ()
      [u] => do
        cm <- lookupNatMapOr sess.calleeMult u SM.empty
        whenST (isJust (SM.lookup u cm)) (insertST sess.recursive u ())
        ignore (pushSTVec liveComps [u])
      multi@(_ :: _ :: _) => do
        sid <- readSTRef sess.nextSccId
        writeSTRef sess.nextSccId (S sid)
        insertST sess.sccMembers sid multi
        forEachST multi (\u => insertST sess.sccOf u sid >> insertST sess.recursive u ())
        ignore (pushSTVec liveComps multi))
  ignore (takeDirtyST sess.prepDirty)
  ignore (takeDirtyST sess.inlineDirty)
  ignore (takeDirtyST sess.dirtySccs)
  ignore (takeDirtyST sess.deadQueue)
  ignore (takeDirtyST sess.deadSccQueue)
  map Right (toListSTVec liveComps)

settleComponentsST : InlineSession s -> Bool -> List (List FnId) -> ST s (Either RewriteError Nat)
settleComponentsST sess countVisit comps = do
  curNext <- readSTRef sess.nextFn
  let actions = curNext.size * sess.sumFactor
  settle actions 0 comps
  where
    drain : List FnId -> Nat -> ST s (Either RewriteError Nat)
    drain comp Z = pure (Right (length comp))
    drain comp (S k) = do
      Right did <- foldListST (\acc, i => case acc of
        Left e => pure (Left e)
        Right ch => map (map (ch ||)) (sweepCaller sess countVisit i)) (Right False) comp | Left e => pure (Left e)
      ifST did (drain comp k) (pure (Right 0))
    settle : Nat -> Nat -> List (List FnId) -> ST s (Either RewriteError Nat)
    settle _ n [] = pure (Right n)
    settle actions n (c :: cs) = do
      Right left <- drain c (S (length c * actions)) | Left e => pure (Left e)
      settle actions (n + left) cs

inlineWaveRoundST : InlineSession s -> Bool -> ST s (Either RewriteError Nat)
inlineWaveRoundST sess True = do
  Right comps <- initFirstWaveST sess | Left err => pure (Left err)
  Right residual <- settleComponentsST sess False comps | Left err => pure (Left err)
  refreshCarriersST sess
  drainDeadST sess
  memos <- takeDirtyST sess.memoDirty >>= sortByRankST sess
  Right () <- runCheckedUnitST (finalMemoOneST sess False) memos | Left err => pure (Left err)
  refreshCarriersST sess
  drainDeadST sess
  pure (Right residual)
inlineWaveRoundST sess False = do
  refreshCarriersST sess
  drainDeadST sess
  preps <- takeDirtyST sess.prepDirty >>= sortByRankST sess
  Right () <- runCheckedUnitST (prepareOneST sess True) preps | Left err => pure (Left err)
  refreshCarriersST sess
  drainDeadST sess
  pinRetainedBaseST sess
  rawInline <- takeDirtyST sess.inlineDirty
  liveInline <- filterListST (containsST sess.bodies) rawInline >>= sortByRankST sess
  comps <- dirtyComponentsST sess liveInline
  Right residual <- settleComponentsST sess True comps | Left err => pure (Left err)
  refreshCarriersST sess
  drainDeadST sess
  memos <- takeDirtyST sess.memoDirty >>= sortByRankST sess
  Right () <- runCheckedUnitST (finalMemoOneST sess True) memos | Left err => pure (Left err)
  refreshCarriersST sess
  drainDeadST sess
  pure (Right residual)

data RevDelta : (0 xs, ys : List FnGraph) -> Type where
  RDNil     : RevDelta [] []
  RDKeep    : {0 f : FnGraph} -> RevDelta xs ys -> RevDelta (f :: xs) (f :: ys)
  RDReplace : {0 f, g : FnGraph} -> RevDelta xs ys -> RevDelta (f :: xs) (g :: ys)
  RDDrop    : {0 f : FnGraph} -> RevDelta xs ys -> RevDelta (f :: xs) ys

unrevDelta : RevDelta xs ys -> DeltaRow accX accY -> DeltaRow (reverseOnto accX xs) (reverseOnto accY ys)
unrevDelta RDNil acc = acc
unrevDelta (RDKeep rest) acc = unrevDelta rest (DeltaKeep acc)
unrevDelta (RDReplace rest) acc = unrevDelta rest (DeltaReplace acc)
unrevDelta (RDDrop rest) acc = unrevDelta rest (DeltaDrop acc)

record FinalSnapshot (0 orig : List FnGraph) where
  constructor MkFinalSnapshot
  afterFns  : List FnGraph
  delta     : DeltaRow orig afterFns
  keptCount : Nat
  rechecked : Nat

buildFinalDeltaST : InlineSession s -> (added : List FnGraph) -> (orig : List FnGraph) -> ST s (FinalSnapshot orig)
buildFinalDeltaST sess added orig = go orig [] [] RDNil Refl 0 (length added) where
  go : (rem : List FnGraph) -> (0 doneRev : List FnGraph) -> (outRev : List FnGraph) ->
       RevDelta doneRev outRev -> (0 eqRev : reverseOnto rem doneRev = orig) ->
       Nat -> Nat -> ST s (FinalSnapshot orig)
  go [] doneRev outRev rd eqRev kept rech =
    pure (MkFinalSnapshot (reverseOnto added outRev)
           (replace {p = \xs => DeltaRow xs (reverseOnto added outRev)} eqRev (unrevDelta rd (DeltaAdd {added})))
           kept rech)
  go (f :: fs) doneRev outRev rd eqRev kept rech = case !(lookupST sess.bodies f.fnId) of
    Nothing => go fs (f :: doneRev) outRev (RDDrop rd) eqRev kept rech
    Just g => do
      isMod <- testBitST sess.modified f.fnId
      if not isMod
        then go fs (f :: doneRev) (f :: outRev) (RDKeep rd) eqRev (S kept) rech
        else go fs (f :: doneRev) (g :: outRev) (RDReplace rd) eqRev kept (S rech)

data SessionResult : (0 orig : List FnGraph) -> Type where
  UnchangedSession : InlineStats -> List OptNote -> InlineWorkCounts -> SessionResult orig
  ChangedSession   : Bound Functions -> FinalSnapshot orig -> InlineStats -> List OptNote -> InlineWorkCounts -> SessionResult orig

export
record Inlined (0 imports : RustRegistry) (0 roots : List1 FnId) where
  constructor Settled
  inlined : UIRModule
  linked : LinkedProof PhPostDefunc imports inlined
  0 entries : inlined.roots = roots
  counts : InlineStats
  notes : List OptNote
  work : InlineWorkCounts
  residual : Nat
  0 emptyFrontier : residual = 0

export (.inlinedModule) : Inlined imports roots -> UIRModule
(.inlinedModule) p = p.inlined
export (.inlinedLink) : (p : Inlined imports roots) -> LinkedProof PhPostDefunc imports p.inlinedModule
(.inlinedLink) p = p.linked
export 0 inlineRoots : (p : Inlined imports roots) -> p.inlinedModule.roots = roots
inlineRoots p = p.entries
export (.inlinedStats) : Inlined imports roots -> InlineStats
(.inlinedStats) p = p.counts
export (.inlinedNotes) : Inlined imports roots -> List OptNote
(.inlinedNotes) p = p.notes
export (.inlinedWork) : Inlined imports roots -> InlineWorkCounts
(.inlinedWork) p = p.work

runInliningWith : {0 imports : RustRegistry} -> {0 roots : List1 FnId} ->
                  OptNotesConfig -> (m0 : UIRModule) -> LinkedProof PhPostDefunc imports m0 ->
                  (0 rtEq : m0.roots = roots) -> Either InlineFailure (Inlined imports roots)
runInliningWith {imports} cfg m0 ok rtEq =
  let res : Either InlineFailure (SessionResult m0.fns)
      res = runST (\s => do
        sess <- initInlineSessionST {s} cfg m0
        Right specs0 <- planWorkersRoundST sess True False | Left err => pure (Left err)
        added0 <- toListSTVec sess.addedOrder
        let fnCount = length m0.fns + specs0
        conCount <- foldListST (\acc, fn => map (\m => acc + length (SM.toList m)) (lookupNatMapOr sess.conOrigins fn SM.empty)) 0 (sess.origIds ++ added0)
        let fuel = S (fnCount + fnCount * S conCount)
            loop : Bool -> Nat -> ST s (Either InlineFailure ())
            loop _ Z = pure (Left (InlineResidualFrontier 1))
            loop isFirst (S left) = do
              modifySTRef sess.workRef ({ roundsRun $= S })
              writeSTRef sess.novelRound 0
              Right residual <- inlineWaveRoundST sess isFirst | Left rwErr => pure (Left (InlineRewriteFailed rwErr))
              Yes _ <- pure (decEq residual 0) | No _ => pure (Left (InlineResidualFrontier residual))
              refreshCarriersST sess
              drainDeadST sess
              Right specs <- planWorkersRoundST sess False True | Left err => pure (Left err)
              novel <- readSTRef sess.novelRound
              if novel == 0 && specs == 0 then pure (Right ()) else loop False left
        Right () <- loop True fuel | Left err => pure (Left err)
        statsOut <- readSTRef sess.statsRef
        notesOut <- readOptNotesST sess.optNotes
        workOut <- readSTRef sess.workRef
        if not !(readSTRef sess.anyEdit)
          then pure (Right (UnchangedSession statsOut notesOut ({ linkAdmissions := 0, keptBodies := length m0.fns, recheckedBodies := 0 } workOut)))
          else do
            addedIds <- toListSTVec sess.addedOrder
            addedFns <- map reverse $ foldListST (\acc, fn => map (maybe acc (:: acc)) (lookupST sess.bodies fn)) (the (List FnGraph) []) addedIds
            snap <- buildFinalDeltaST sess addedFns m0.fns
            finalNext <- readSTRef sess.nextFn
            pure (Right (ChangedSession finalNext snap statsOut notesOut ({ linkAdmissions := 1, keptBodies := snap.keptCount, recheckedBodies := snap.rechecked } workOut))))
  in case res of
    Left err => Left err
    Right (UnchangedSession stats notes work) =>
      Right (Settled m0 ok rtEq stats notes work 0 Refl)
    Right (ChangedSession finalNext snap stats notes work) => do
      ok' <- mapFst InlineFailureAtLink (checkModuleDelta (UpgradeRefl PhPostDefunc) imports m0 ok m0.roots finalNext snap.afterFns snap.delta)
      Right (Settled (MkUIRModule m0.roots finalNext m0.sums m0.closures snap.afterFns) ok' rtEq stats notes work 0 Refl)

export runInlining : OptNotesConfig -> (p : Program PhPostDefunc imports) -> (d : Demands) ->
                     (0 observed : demandProgram d = programModule p) -> LinkedProof PhPostDefunc imports (programModule p) ->
                     Either InlineFailure (Inlined imports p.roots)
runInlining cfg p _ _ ok = runInliningWith cfg (programModule p) ok (programRoots p)
