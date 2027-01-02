-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Interprocedural inlining, constructor specialization, and arm peeling with
||| dependency-scoped incremental invalidation and single final delta admission.
module UOp.Pass.Inline

import Data.Either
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
import UOp.Pass.Rewrite.Engine
import UOp.Props
import UOp.Literal
import UOp.Types

%hide Prelude.(>>)
%default total

||| `Right True`: the only call takes the body whole, at no cost. `Right False`:
||| the call takes a copy, small enough to replace it. A retained function
||| carries a promise, which is judged at its calls: they stay.
admitWholeBody : FnInlineInfo -> (tail, ret : Bool) -> (cnt : Nat) -> (cyclic : Bool) -> Either OptDeclineReason Bool
admitWholeBody info tail ret cnt cyc = case (info.opClass, info.uniqueUse) of
  (HardBlocked, _) => Left DeclInlineSingleUseBlock
  (_, ConsumesUnique) => Left DeclInlineRetained
  (cls, _) => if not info.hasExitVal then Left DeclInlineNoExitVal else if ret then Left DeclInlineRetained else case cls of
    SoftBlocked => if tail && cnt == 1 then Right True else Left DeclInlineHasBlockOp
    _ => if cnt == 1 then Right True else copy
  where
    copy : Either OptDeclineReason Bool
    copy = if cyc then Left DeclInlineSelfRec else if info.size > copyLimit then Left DeclInlineTooLarge else Right False

specKeyOf : InlineSession s -> FnGraph -> ST s SpecKey
specKeyOf sess fg = map (originSpecKey . fromMaybe (baseOrigin fg)) (lookupST sess.origins fg.fnId)

cleanupAfterInlineST : InlineSession s -> SM.SortedMap UOpId OrigConId -> FnGraph ->
                       ST s (Either RewriteError (FnGraph, SM.SortedMap UOpId OrigConId, Nat, Nat))
cleanupAfterInlineST sess conMap fg = do
  Right (g1, mCnt) <- cleanLocalST InlineMemos fg | Left err => pure (Left err)
  Right (g2, j1) <- cleanLocalST (SimplifyJoins sess.rows) g1 | Left err => pure (Left err)
  Right folded <- foldLocalST sess.rows g2 | Left err => pure (Left err)
  let MkCompactedMap c carried = compactInlineMap conMap folded.graph
  pure (Right (c, carried, mCnt, j1))

data Expansion = Body Bool | Arm (Maybe InlineKey) RegionId (PeelPlan UOpId)

-- An argument that the body leaves out is dropped where the caller made it,
-- once ownership is laid out. Only a linear one must be used here.
keepsDrops : BodyIndex s -> List UOpNode -> RegionNode -> UOpNode -> ST s Bool
keepsDrops scope usedNodes root n =
  let omitted = filter (\(p, _) => not (any (\nd => elem p.argId nd.src) usedNodes)) (zip root.args n.src)
  in if any (\(p, _) => classifyCapture (p.argTy, p.argMode) == LinearCap) omitted then pure False
     else discardActuals scope (map snd omitted)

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
    Right folded <- foldLocalST rows after | Left err => pure (Left (ErrInFunction f.fnName (invalid err)))
    pure (Right (compactInline folded.graph))) live | Left err => pure (Left err)
  pure (Right (observeCalls ({fns := fs} m))))
  where
    target : FnGraph -> UOpNode -> Maybe FnId
    target f n = case n.instr of
      InstTailCall k _ => if k /= f.fnId && externalCalls d k == 1 && privateBoundary d k && not (protected k) then Just k else Nothing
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
    invalid (UOp.Pass.Rewrite.Engine.ErrMissingRegion r) = UOp.Arena.Error.ErrMissingRegion r

sweepCaller : InlineSession s -> Bool -> FnId -> ST s (Either RewriteError Bool)
sweepCaller sess countVisit i = do
  Just f <- lookupST sess.bodies i | Nothing => pure (Right False)
  recordDirtyVisitST sess i countVisit
  True <- pure (anyList isCallNode f.nodes) | False => pure (Right False)
  scope <- indexBody f; before <- readSTRef sess.novelRound
  callerKey <- specKeyOf sess f
  let visit : UOpId -> ST s (List UOpId)
      visit u = do
        Just n <- indexedNode scope u | Nothing => pure []
        let tail = n.op == OpTailCall
        Just ct <- pure (directCall n) | Nothing => pure []
        Just cal <- lookupST sess.bodies ct.callee | Nothing => pure []
        let ci = cal.fnId
            note = emitOptNoteST sess.optNotes PassInline f.fnName (SubjCallee cal.fnName)
            decline = \why => note (OptDeclined why) >> pure (the (List UOpId) [])
        False <- pure (ci == f.fnId) | True => decline DeclInlineSelfRec
        False <- isFixedSessST sess ci | True => decline DeclInlineFixed
        Just info <- lookupST sess.infoTbl ci | Nothing => pure []
        Just root <- pure (fastRootRegion cal) | Nothing => pure []
        let (width, key) = case info.switchInput of { TagOf k _ => selectInput k n.src; _ => (length n.src, Nothing) }
        True <- pure (cal.retTy == (if tail then f.retTy else n.ty) && length root.args == width) | False => pure []
        True <- originalSite scope u | False => pure []
        count <- lookupNatMapOr sess.callCount ci 0
        retained <- isRetainedSessST sess ci; cyclic <- containsST sess.recursive ci
        let whole = map Body (admitWholeBody info tail retained count cyclic)
        picked <- case (info.uniqueUse, info.switchInput, key) of
          (ConsumesUnique, _, _) => pure whole
          (_, TagOf _ p, Just arg) => do
            Just (sid, cid, fs) <- indexedConstructor scope n.home arg | Nothing => pure whole
            turn <- ifST cyclic (map (\k => Just (callerKey, k, cid)) (specKeyOf sess cal)) (pure Nothing)
            prior <- readSTRef sess.spentInlines
            let seen = maybe False (\k => isJust (SM.lookup k prior)) turn
            -- A spent arm can only affect the fallback or the reason for a decline.
            False <- pure (seen && isLeft whole && not (optNotesMatches sess.optNotes.cfg f.fnName)) | True => pure whole
            Just sw <- pure (find (\nd => nd.nodeId == root.term) cal.nodes) | Nothing => pure whole
            InstSwitch arms fall <- pure sw.instr | _ => pure whole
            let r = dispatch (cast cid) arms fall
            Just pl <- canPeelArmST cal r p sid cid fs (n.op == OpCall) | Nothing => pure whole
            pure (if seen then Left DeclInlineHistorySeen else Right (Arm turn r pl))
          _ => pure whole
        Right choice <- pure picked | Left why => decline why
        -- One call site in a recursive body can execute many times.
        -- Keep substantial closed sums available to the checked CAF pass.
        False <- (case (choice, n.src, n.ty) of
                    (Body True, [], TSum _) => if info.size > copyLimit then containsST sess.recursive i else pure False
                    _ => pure False) | True => decline DeclInlineTooLarge
        let retiring = case (choice, retained) of (Body True, False) => True; _ => False
            usedNodes = case choice of Body _ => cal.nodes; Arm _ _ pl => pl.armNodes
        ifST !(keepsDrops scope usedNodes root n) (do
          mEdit <- case choice of Body _ => spliceAt scope cal n cal.root Nothing; Arm _ entry pl => spliceAt scope cal n entry (Just pl)
          Just edit <- pure mEdit | Nothing => decline DeclInlineSpliceFailed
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
          whenJustST (case choice of Arm turn _ _ => turn; Body _ => Nothing) (\k => modifySTRef sess.spentInlines (SM.insert k ()))
          modifySTRef sess.novelRound S; publish scope edit
          pure (broughtIn edit)) (decline DeclInlineRetained)
      -- Going on into what a splice brings in moves a chain of sole callees
      -- once. What `steps` leaves is there for the next sweep.
      through : (steps : Nat) -> List UOpId -> ST s ()
      through _ [] = pure ()
      through Z us = forEachST us (ignore . visit)
      through (S less) (u :: us) = do
        new <- visit u
        if null new then through (S less) us else through less (new ++ us)
  functions <- map (.size) (readSTRef sess.nextFn)
  forEachST f.regions (\r => through (functions * sess.sumFactor) (r.stmts ++ [r.term]))
  if !(readSTRef sess.novelRound) /= before
    then do
      after <- readBody scope f
      callerCons <- lookupNatMapOr sess.conOrigins i SM.empty
      Right (clean, carriedCons, m, j) <- cleanupAfterInlineST sess callerCons after | Left err => pure (Left err)
      commitBodyST sess False False i clean carriedCons
      modifySTRef sess.statsRef (\a => { memosInlined $= (+ m), joinsSimplified $= (+ j) } a)
      pure (Right True)
    else pure (Right False)

ensureDenseST : FnId -> FnGraph -> SM.SortedMap UOpId OrigConId ->
                ST s (Either RewriteError (FnGraph, SM.SortedMap UOpId OrigConId, Bool))
ensureDenseST fn f origCons =
  if isDense f then pure (Right (f, origCons, False))
  else let entries = SM.toList origCons in
       case packWithSites f (map fst entries) of
         Left (Left _) => pure (Left (ErrInvalidSplitPlan fn))
         Left (Right u) => pure (Left (ErrMissingRef u))
         Right (p, moved) => pure (Right (p, SM.fromList (zip moved (map snd entries)), True))

-- Project a mutable handle or a flat record whose only owners are handles.
handleResult : ConstructorRows -> Ty -> Bool
handleResult rows t =
  let handle = \case TIORef _ => True; x => hasStoredExtent x
      flat = \xs => anyList handle xs && allList (\x => handle x || not (isManagedTy x)) xs
  in case t of
    TSum k => maybe False (\cs => slotCount cs == 1 && maybe False flat (slotAt 0 cs)) (SM.lookup k rows)
    TProd xs => flat xs
    _ => handle t

prepareOneST : InlineSession s -> Bool -> FnId -> ST s (Either RewriteError ())
prepareOneST sess countVisit fn = do
  Just f <- lookupST sess.bodies fn | Nothing => pure (Right ())
  recordDirtyVisitST sess fn countVisit
  origCons <- lookupNatMapOr sess.conOrigins fn SM.empty
  Right (f1, cons1, packed) <- ensureDenseST fn f origCons | Left err => pure (Left err)
  Right folded <- foldLocalST sess.rows f1 | Left err => pure (Left err)
  Right (g, j) <- cleanLocalST (SimplifyJoins sess.rows) folded.graph | Left err => pure (Left err)
  -- Remove unused sibling reads before pricing the accessor for inlining.
  let compact = folded.changed || j > 0 || case g.regions of
        [MkRegionNode _ _ _ [a] _ (_ :: _ :: _) _] =>
          allList (\n => n.op == OpReturn || n.op == OpField && n.src == [a.argId]) g.nodes && handleResult sess.rows g.retTy
        _ => False
  if not (packed || compact) then pure (Right ()) else do
    let MkCompactedMap out carried = if compact then compactInlineMap cons1 g else MkCompactedMap f1 cons1
    whenST (j > 0) (modifySTRef sess.statsRef (\a => { joinsSimplified $= (+ j) } a))
    commitBodyST sess False True fn out carried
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
    commitBodyST sess True True fn out carried
    pure (Right ())

runCheckedUnitST : (a -> ST s (Either e ())) -> List a -> ST s (Either e ())
runCheckedUnitST _ [] = pure (Right ())
runCheckedUnitST f (x :: xs) = do
  Right () <- f x | Left err => pure (Left err)
  runCheckedUnitST f xs

pinRetainedBaseST : InlineSession s -> ST s ()
pinRetainedBaseST sess = do
  rm <- readSTRef sess.retainedBase.items
  forEachST (SM.toList rm) (\(u, ()) => whenST !(containsST sess.bodies u) (insertST sess.pinned u ()))

-- A successful comparison constrains the immutable integer itself. In
-- particular a true "if p then q else p" entails q, but q alone cannot
-- discharge the whole conjunction.
checkedLower : FnGraph -> Maybe (Integer, UOpId, UOpId, UOpId)
checkedLower f = do
  [_,_,_] <- pure f.regions | _ => Nothing
  root <- fastRootRegion f
  let at : UOpId -> Maybe UOpNode
      at u = lookupNode u f.nodes
  sw <- at root.term
  (InstSwitch [(1,y)] n,[c]) <- pure (sw.instr,sw.src) | _ => Nothing
  yes <- lookupRegion y f.regions
  no <- lookupRegion n f.regions
  () <- guard (null yes.stmts && null no.stmts)
  ret <- at yes.term
  bad <- at no.term
  (InstReturn,[v],InstCrash CrashPremiseFalse _) <- pure (ret.instr,ret.src,bad.instr) | _ => Nothing
  sel <- at c
  () <- guard (sel.ty == TBool)
  test <- case (f.retTy,sel.instr,sel.src) of
    (TBig,InstWhere,[a,b,d]) => if a == d then at b else Nothing
    _ => Just sel
  (InstAlu AluSLe,[p,z]) <- pure (test.instr,test.src) | _ => Nothing
  cmp <- at p
  zero <- at z
  () <- guard (test.ty == TBool && zero.instr == InstConst (CBits W32 Signed 0))
  (InstExtCall (BuiltinCall SymBigCmp),[k,x]) <- pure (cmp.instr,cmp.src) | _ => Nothing
  lo <- at k
  InstConst (CBig lower) <- pure lo.instr | _ => Nothing
  pure (lower,x,v,p)

-- Never erase a caller's actual or the preceding successful check.
-- Collapse only a leaf whose entire remaining work is the redundant test.
dischargeLower : FnGraph -> RegionNode -> SM.SortedMap UOpId Integer -> Maybe FnGraph
dischargeLower f root known = do
  [a] <- pure root.args | _ => Nothing
  () <- guard (f.retTy == TUnit && classifyCapture (argSpec a) /= LinearCap)
  lower <- SM.lookup a.argId known
  (need,x,v,p) <- checkedLower f
  () <- guard (x == a.argId && lower >= need && root.stmts == [p])
  () <- guard (allList (\n => not (floatingRecipe n) || nodeDroppable n) f.nodes)
  unit <- lookupNode v f.nodes
  () <- guard (unit.instr == InstConst CUnit)
  let ret = (mkTermNode root.term f.root [v] InstReturn).node
  pure (compactInline ({nodes := [rehomeNode f.root unit,ret], regions := [{stmts := []} root]} f))

-- A checked result and a formal have disjoint SSA identities. Send each
-- actual once. Even inside a recursive component the former needs no incoming
-- facts. A formal cannot supply a fact until every call site has supplied it.
forwardLowerST : InlineSession s -> List (FnId,Integer) -> STVec s (List FnId) -> ST s ()
forwardLowerST _ [] _ = pure ()
forwardLowerST sess seeds comps = do
  counts <- newSTTable {a=SM.SortedMap Nat (Nat,Integer)} !(readSTRef sess.nextFn)
  let sources = SM.fromList seeds
      result : UOpNode -> Maybe (UOpId,Integer)
      result n = case n.instr of
        InstCall fn _ => map (n.nodeId,) (SM.lookup fn sources)
        _ => Nothing
      meet : (Nat,Integer) -> (Nat,Integer) -> (Nat,Integer)
      meet (i,x) (j,y) = (i+j,min x y)
      send : FnGraph -> SM.SortedMap UOpId Integer -> ST s ()
      send f known = forEachST f.nodes $ \n => whenJustST (directCall n) $ \ct =>
        forEachST (indexFrom 0 n.src) $ \(i,u) => whenJustST (SM.lookup u known) $ \k =>
          modifyST counts ct.callee (\m => Just (SM.insertWith meet i (1,k) (fromMaybe SM.empty m)))
  callers <- newSTRef (the (SM.SortedMap FnId ()) SM.empty)
  forEachST seeds (\(fn,_) => forEachLiveCallerSkip sess Nothing fn (\c => modifySTRef callers (SM.insert c ())))
  forEachST (SM.toList !(readSTRef callers)) $ \(fn,_) => do
    Just f <- lookupST sess.bodies fn | Nothing => pure ()
    send f (SM.fromList (mapMaybe result f.nodes))
  let forward : FnId -> ST s ()
      forward fn = do
        Just hits <- lookupST counts fn | Nothing => pure ()
        -- A specialization can acquire new callers through the worker cache.
        True <- pure (within sess.originals fn) | False => pure ()
        False <- isFixedSessST sess fn | True => pure ()
        Just f <- lookupST sess.bodies fn | Nothing => pure ()
        False <- pure (isGpuKernelFn f) | True => pure ()
        Just root <- pure (fastRootRegion f) | Nothing => pure ()
        calls <- lookupNatMapOr sess.callCount fn 0
        let arg : (Nat,BlockArg) -> Maybe (UOpId,Integer)
            arg (i,a) = do
              (n,k) <- SM.lookup i hits
              () <- guard (n == calls)
              pure (a.argId,k)
            known = SM.fromList (mapMaybe arg (indexFrom 0 root.args))
        unlessST (null known) $ case dischargeLower f root known of
          Just revised => commitBodyST sess False False fn revised SM.empty
          Nothing => send f known
  n <- lenSTVec comps
  forRangeST 0 n $ \i => whenJustST !(readSTVec comps (minus n (S i))) (\xs => forEachST xs forward)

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
  seeds <- newSTRef (the (List (FnId,Integer)) [])
  forEachST allIds (\fn => do
    Just f <- lookupST sess.bodies fn | Nothing => pure ()
    cm <- lookupNatMapOr sess.calleeMult fn SM.empty
    whenST (null cm && f.retTy == TBig) $ whenJustST (checkedLower f) $ \(k,x,v,_) =>
      whenST (x == v) (modifySTRef seeds ((fn,k) ::))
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
  forwardLowerST sess !(readSTRef seeds) liveComps
  ignore (takeDirtyST sess.prepDirty)
  ignore (takeDirtyST sess.inlineDirty)
  ignore (takeDirtyST sess.dirtySccs)
  ignore (takeDirtyST sess.deadQueue)
  ignore (takeDirtyST sess.deadSccQueue)
  map Right (toListSTVec liveComps)

||| Callees come before their callers, except one that its only caller absorbs
||| whole: settled first, every link of a chain would move all links below it.
settleComponentsST : InlineSession s -> Bool -> List (List FnId) -> ST s (Either RewriteError Nat)
settleComponentsST sess countVisit comps = do
  curNext <- readSTRef sess.nextFn
  let actions = curNext.size * sess.sumFactor
  moving <- filterListST absorbed comps
  staying <- filterListST (map not . absorbed) comps
  settle actions 0 (staying ++ reverse moving)
  where
    absorbed : List FnId -> ST s Bool
    absorbed [u] = do
      Just info <- lookupST sess.infoTbl u | Nothing => pure False
      count <- lookupNatMapOr sess.callCount u 0
      retained <- isRetainedSessST sess u; cyclic <- containsST sess.recursive u
      pure (case admitWholeBody info False retained count cyclic of Right True => True; _ => False)
    absorbed _ = pure False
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
  ChangedSession   : Bound Functions -> FinalSnapshot orig -> List (String, String) -> InlineStats -> List OptNote -> InlineWorkCounts -> SessionResult orig

export
record Inlined (0 imports : RustRegistry) (0 roots : List1 FnId) where
  constructor Settled
  inlined : UIRModule
  linked : LinkedProof PhPostDefunc imports inlined
  0 entries : inlined.roots = roots
  owners : List (String, String)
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
export (.specializations) : Inlined imports roots -> List (String, String)
(.specializations) p = p.owners
export (.inlinedStats) : Inlined imports roots -> InlineStats
(.inlinedStats) p = p.counts
export (.inlinedNotes) : Inlined imports roots -> List OptNote
(.inlinedNotes) p = p.notes
export (.inlinedWork) : Inlined imports roots -> InlineWorkCounts
(.inlinedWork) p = p.work

runInliningWith : {0 imports : RustRegistry} -> {0 roots : List1 FnId} ->
                  Bool -> OptNotesConfig -> (m0 : UIRModule) -> LinkedProof PhPostDefunc imports m0 ->
                  (0 rtEq : m0.roots = roots) -> Either InlineFailure (Inlined imports roots)
runInliningWith {imports} keepOrigins cfg m0 ok rtEq =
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
            -- Specialization records retain the first callee, even if its
            -- body was eliminated. Resolve it against the admitted input.
            owners <- ifST keepOrigins (foldListST (\acc, f => do
              Just source <- lookupST sess.origins f.fnId | Nothing => pure acc
              Just body <- pure (linkedBody ok source.origFn) | Nothing => pure acc
              pure ((f.fnName, (checkedGraph body).fnName) :: acc)) [] addedFns) (pure [])
            snap <- buildFinalDeltaST sess addedFns m0.fns
            finalNext <- readSTRef sess.nextFn
            pure (Right (ChangedSession finalNext snap owners statsOut notesOut ({ linkAdmissions := 1, keptBodies := snap.keptCount, recheckedBodies := snap.rechecked } workOut))))
  in case res of
    Left err => Left err
    Right (UnchangedSession stats notes work) =>
      Right (Settled m0 ok rtEq [] stats notes work 0 Refl)
    Right (ChangedSession finalNext snap owners stats notes work) => do
      ok' <- mapFst InlineFailureAtLink (checkModuleDelta (UpgradeRefl PhPostDefunc) imports m0 ok m0.roots finalNext snap.afterFns snap.delta)
      Right (Settled (MkUIRModule m0.roots finalNext m0.sums m0.closures snap.afterFns) ok' rtEq owners stats notes work 0 Refl)

export runInlining : {default False keepOrigins : Bool} -> OptNotesConfig -> (p : Program PhPostDefunc imports) -> (d : Demands) ->
                     (0 observed : demandProgram d = programModule p) -> LinkedProof PhPostDefunc imports (programModule p) ->
                     Either InlineFailure (Inlined imports p.roots)
runInlining {keepOrigins} cfg p _ _ ok = runInliningWith keepOrigins cfg (programModule p) ok (programRoots p)
