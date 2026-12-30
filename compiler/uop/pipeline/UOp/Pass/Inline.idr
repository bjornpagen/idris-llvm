-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Interprocedural inlining, constructor specialization, and arm peeling.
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

InlineSpent : Type
InlineSpent = SM.SortedMap InlineKey ()

record ConstructorPlan (0 imports : RustRegistry) (0 roots : List1 FnId) where
  constructor Planned
  program : Program PhPostDefunc imports
  linked : LinkedProof PhPostDefunc imports (programModule program)
  0 entries : program.roots = roots
  rows : ConstructorRows
  stats : InlineStats
  originals : Bound Functions
  fixed : List FnId
  origins : SM.SortedMap FnId SpecOrigin
  conOrigins : SM.SortedMap FnId (SM.SortedMap UOpId OrigConId)
  spentSpecs : SpecCache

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

record STInlineEnv (0 s : Type) where
  constructor MkSTInlineEnv
  sumTbl : ConstructorRows
  declared : Declarations
  origins : SM.SortedMap FnId SpecOrigin
  conOriginsRef : STRef s (SM.SortedMap FnId (SM.SortedMap UOpId OrigConId))
  fnsTbl : STMap FnId s (Function PhPostDefunc declared)
  fixed : STSet FnId s
  recursive : STSet FnId s
  pinned : STSet FnId s
  retainedBase : VisitedView FnId s
  callCountTbl : STMap FnId s Nat
  infoTbl : STMap FnId s FnInlineInfo
  statsRef : STRef s InlineStats
  optNotes : OptNoteLog s
  spentInlines : STRef s InlineSpent
  novelSpent : STRef s Nat

isRetainedST : STInlineEnv s -> FnId -> ST s Bool
isRetainedST env i = ifST !(memberVisited env.retainedBase i) (pure True) (ifST !(testBitST env.fixed i) (pure True) (testBitST env.pinned i))

specKeyOf : STInlineEnv s -> FnGraph -> SpecKey
specKeyOf env fg = originSpecKey (fromMaybe (baseOrigin fg) (SM.lookup fg.fnId env.origins))

graphAt : STInlineEnv s -> FnId -> ST s (Maybe FnGraph)
graphAt env fn = map (map (.graph)) (lookupST env.fnsTbl fn)

cleanupAfterInlineST : STInlineEnv s -> SM.SortedMap UOpId OrigConId -> FnGraph ->
                       ST s (Either RewriteError (FnGraph, SM.SortedMap UOpId OrigConId, Nat, Nat))
cleanupAfterInlineST env conMap fg = do
  Right (g1, mCnt) <- cleanLocalST InlineMemos fg | Left err => pure (Left err)
  Right (g2, j1) <- cleanLocalST (SimplifyJoins env.sumTbl) g1 | Left err => pure (Left err)
  Right f3 <- foldLocalST (LocalFields env.sumTbl) g2 | Left err => pure (Left err)
  Right f4 <- foldLocalST LocalSwitches f3.graph | Left err => pure (Left err)
  let MkCompactedMap c carried = compactInlineMap conMap f4.graph
  pure (Right (c, carried, mCnt, j1))

preserveFieldOwners : STInlineEnv s -> BodyIndex s -> UOpNode -> UOpId -> Maybe (PeelPlan UOpId) -> ST s (Maybe (PeelPlan UOpId))
preserveFieldOwners env caller site arg plan@(Just (MkPeelPlan fields@(_ :: _) nodes _)) = do
  let exposed = \ty, u => (isManagedTy ty || isStrictlyLinearTy ty) && any ((== u) . fst) fields
      hasUniq : List (Ty, OwnershipMode) -> List UOpId -> Bool
      hasUniq ((t, m) :: ps) (u :: us) = (m == Unique && exposed t u) || hasUniq ps us
      hasUniq _ _ = False
  forwards <- anyListST (\nd => case directCall nd of Just ct => maybe (pure True) (\t => pure (hasUniq t.params nd.src)) !(graphAt env ct.callee); _ => pure False) nodes
  ifST forwards (map (\u => if u then plan else Nothing) (onlyReader caller arg site.nodeId)) (pure plan)
preserveFieldOwners _ _ _ _ plan = pure plan

peelAtDefinition : STInlineEnv s -> FnGraph -> RegionNode -> Nat -> ST s Bool
peelAtDefinition env cal root cid = do
  [tag] <- pure root.stmts | _ => pure False
  let known = map (\n => if n.nodeId == tag then knownTag n cid else n) cal.nodes
      roots = replaceRegion (retainBindings root []) cal.regions
  Right folded <- foldLocalST LocalSwitches (withGraphBody known roots cal) | Left _ => pure False
  True <- pure folded.changed | False => pure False
  cons <- readSTRef env.conOriginsRef
  let fn = cal.fnId
      MkCompactedMap g carried = compactInlineMap (fromMaybe SM.empty (SM.lookup fn cons)) folded.graph
  True <- pure (hasUniqueSumParam g) | False => pure False
  targetsST cal.nodes (\k => modifyST env.callCountTbl k (Just . flip minus 1 . fromMaybe 0))
  targetsST g.nodes (\k => modifyST env.callCountTbl k (Just . S . fromMaybe 0))
  insertST env.fnsTbl fn (fresh g)
  insertST env.infoTbl fn !(classifyFnST (graphAt env) g)
  writeSTRef env.conOriginsRef (SM.insert fn carried cons)
  modifySTRef env.statsRef (\a => { armsPeeled $= S } a)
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

sweepCaller : STInlineEnv s -> FnId -> ST s (Either RewriteError Bool)
sweepCaller env i = do
  Just f <- graphAt env i | Nothing => pure (Right False)
  True <- pure (anyList isCallNode f.nodes) | False => pure (Right False)
  scope <- indexBody f; changed <- newSTRef False
  let callerKey = specKeyOf env f
      visit : UOpId -> ST s ()
      visit u = do
        Just n <- indexedNode scope u | Nothing => pure ()
        let tail = n.op == OpTailCall
        Just ct <- pure (directCall n) | Nothing => pure ()
        Just cal <- graphAt env ct.callee | Nothing => pure ()
        let ci = cal.fnId
            note = emitOptNoteST env.optNotes PassInline f.fnName (SubjCallee cal.fnName)
        False <- pure (ci == f.fnId) | True => note (OptDeclined DeclInlineSelfRec)
        False <- testBitST env.fixed ci | True => note (OptDeclined DeclInlineFixed)
        Just info <- lookupST env.infoTbl ci | Nothing => pure ()
        Just root <- pure (fastRootRegion cal) | Nothing => pure ()
        let (width, key) = case info.switchInput of { TagOf k _ => selectInput k n.src; _ => (length n.src, Nothing) }
        True <- pure (cal.retTy == (if tail then f.retTy else n.ty) && length root.args == width) | False => pure ()
        True <- originalSite scope u | False => pure ()
        count <- lookupNatMapOr env.callCountTbl ci 0
        retained <- isRetainedST env ci; cyclic <- testBitST env.recursive ci
        False <- pure (case info.uniqueUse of ConsumesUnique => True; _ => False)
          | True => case (count, cyclic, info.switchInput, key) of
              (1, False, TagOf _ _, Just arg) => do
                Just (_, cid, _) <- indexedConstructor scope n.home arg | Nothing => note (OptDeclined DeclInlineRetained)
                ifST !(peelAtDefinition env cal root cid) (writeSTRef changed True >> note (OptApplied AppInlinePeel)) (note (OptDeclined DeclInlineRetained))
              _ => note (OptDeclined DeclInlineRetained)
        let whole = admitWholeBody info tail retained count cyclic
        peeled <- case (info.switchInput, key) of
          (TagOf _ p, Just arg) => do
            Just (sid, cid, fs) <- indexedConstructor scope n.home arg | Nothing => pure Nothing
            Just sw <- pure (find (\nd => nd.nodeId == root.term) cal.nodes) | Nothing => pure Nothing
            InstSwitch arms fall <- pure sw.instr | _ => pure Nothing
            let r = dispatch (cast cid) arms fall
            cand <- canPeelArmST cal r p sid cid (Just fs) (n.op == OpCall) False
            map (map (Arm cid r)) (preserveFieldOwners env scope n arg cand)
          _ => pure Nothing
        Just choice <- pure (peeled <|> either (const Nothing) (Just . Body) whole)
          | Nothing => note (OptDeclined (either id (const DeclInlineSpliceFailed) whole))
        let armKey = case choice of { Body _ => Nothing; Arm c _ _ => Just c }
            label = (callerKey, specKeyOf env cal, armKey)
            retiring = case (choice, retained) of (Body True, False) => True; _ => False
            usedNodes = case choice of Body _ => cal.nodes; Arm _ _ pl => pl.armNodes
            replicates = not (substitution cal.nodes)
        prior <- readSTRef env.spentInlines
        False <- pure (replicates && isJust (SM.lookup label prior)) | True => note (OptDeclined DeclInlineHistorySeen)
        ifST !(keepsDrops scope usedNodes root n) (do
          mEdit <- case choice of Body _ => spliceAt scope cal n cal.root Nothing; Arm _ entry pl => spliceAt scope cal n entry (Just pl)
          Just edit <- pure mEdit | Nothing => note (OptDeclined DeclInlineSpliceFailed)
          if retiring then deleteST env.fnsTbl ci >> deleteST env.callCountTbl ci >> deleteST env.infoTbl ci
            else modifyST env.callCountTbl ci (Just . flip minus 1 . fromMaybe 0) >> targetsST (additions edit) (\j => modifyST env.callCountTbl j (Just . S . fromMaybe 0))
          note (OptApplied (case choice of Arm _ _ _ => AppInlinePeel; Body _ => if tail then AppInlineTail else AppInlineCall))
          modifySTRef env.statsRef (\a => case choice of Arm _ _ _ => { armsPeeled $= S } a; Body _ => if tail then { tailCallsInlined $= S } a else { callsInlined $= S } a)
          allCons <- readSTRef env.conOriginsRef
          let calCons = fromMaybe SM.empty (SM.lookup ci allCons)
              callerCons1 = foldl (\acc, (oldId, newId) => maybe acc (\orig => SM.insert newId orig acc) (SM.lookup oldId calCons))
                                  (fromMaybe SM.empty (SM.lookup i allCons)) (spliceOriginMap edit)
          writeSTRef env.conOriginsRef (SM.insert i callerCons1 allCons)
          whenST (replicates && not retiring) (modifySTRef env.spentInlines (SM.insert label ()))
          modifySTRef env.novelSpent S; writeSTRef changed True; publish scope edit) (note (OptDeclined DeclInlineRetained))
  forEachST f.regions (\r => forEachST r.stmts visit >> visit r.term)
  if not !(readSTRef changed) then pure (Right False) else do
    after <- readBody scope f
    targetsST after.nodes (\j => modifyST env.callCountTbl j (Just . flip minus 1 . fromMaybe 0))
    allCons <- readSTRef env.conOriginsRef
    Right (clean, carriedCons, m, j) <- cleanupAfterInlineST env (fromMaybe SM.empty (SM.lookup i allCons)) after | Left err => pure (Left err)
    writeSTRef env.conOriginsRef (SM.insert i carriedCons allCons)
    targetsST clean.nodes (\k => modifyST env.callCountTbl k (Just . S . fromMaybe 0))
    insertST env.fnsTbl i (fresh clean); insertST env.infoTbl i !(classifyFnST (graphAt env) clean)
    modifySTRef env.statsRef (\a => { memosInlined $= (+ m), joinsSimplified $= (+ j) } a)
    pure (Right True)

record Round (0 imports : RustRegistry) (0 roots : List1 FnId) where
  constructor Spliced
  program : Program PhPostDefunc imports
  retained : Maybe (LinkedProof PhPostDefunc imports (programModule program))
  0 entries : program.roots = roots
  counts : InlineStats
  promised : List FnId
  spent : InlineSpent
  cons : SM.SortedMap FnId (SM.SortedMap UOpId OrigConId)
  notes : List OptNote
  residual : Nat
  novel : Nat

compactTracked : STRef s (SM.SortedMap FnId (SM.SortedMap UOpId OrigConId)) -> FnGraph -> ST s FnGraph
compactTracked ref g = do
  origins <- readSTRef ref
  let MkCompactedMap c carried = compactInlineMap (fromMaybe SM.empty (SM.lookup g.fnId origins)) g
  writeSTRef ref (SM.insert g.fnId carried origins); pure c

inlineRound : OptNotesConfig -> ConstructorPlan imports roots -> (List FnId, InlineSpent) -> Either RewriteError (Round imports roots)
inlineRound noteCfg plan (pinned, priorSpent) = runST (\s => do
  let order = map (.graph.fnId) plan.program.bodies
  j0Ref <- newSTRef {s} (the Nat 0); anyEditRef <- newSTRef {s} False; conOriginsRef <- newSTRef {s} plan.conOrigins
  Right prepared <- mapCheckedST (\f => do
    start <- if isDense f.graph then pure (Right f) else do
      origins <- readSTRef conOriginsRef
      let fn = f.graph.fnId
          entries = SM.toList (fromMaybe SM.empty (SM.lookup fn origins))
      Right (packed, moved) <- pure (packWithSites f.graph (map fst entries))
        | Left (Left _) => pure (Left (ErrInvalidSplitPlan fn))
        | Left (Right u) => pure (Left (ErrMissingRef u))
      writeSTRef conOriginsRef (SM.insert fn (SM.fromList (zip moved (map snd entries))) origins)
      writeSTRef anyEditRef True; pure (Right (fresh packed))
    Right held <- pure start | Left err => pure (Left err)
    Right folded <- foldLocalST (LocalFields plan.rows) held.graph | Left err => pure (Left err)
    Right (g, j) <- cleanLocalST (SimplifyJoins plan.rows) folded.graph | Left err => pure (Left err)
    True <- pure (folded.changed || j > 0) | False => pure (Right held)
    modifySTRef j0Ref (+ j); writeSTRef anyEditRef True
    pure (Right (fresh !(compactTracked conOriginsRef g)))) plan.program.bodies | Left err => pure (Left err)
  let mod = programModule (withBodies plan.program plan.program.nextFn prepared)
  table <- newSTTable {a = Function PhPostDefunc plan.program.declared} mod.nextFn
  fixed <- newSTBitSet mod.nextFn; pinnedSet <- newSTBitSet mod.nextFn
  edges <- callEdgesST mod; retainedBase <- carriersST hasUniqueSumParam mod edges
  components <- callComponentsST edges; recursive <- newSTBitSet mod.nextFn
  forRecursiveST edges components (setBitST recursive)
  stats <- newSTRef ({ joinsSimplified := !(readSTRef j0Ref) } plan.stats)
  spentRef <- newSTRef priorSpent; novelRef <- newSTRef (the Nat 0)
  let env = MkSTInlineEnv plan.rows plan.program.declared plan.origins conOriginsRef table fixed recursive pinnedSet retainedBase
              !(newSTTable mod.nextFn) !(newSTTable mod.nextFn) stats !(newOptNoteLog noteCfg) spentRef novelRef
  forEachST plan.fixed (setBitST fixed); forEachST pinned (setBitST pinnedSet)
  seedAct <- newSTVec 8
  forEachST prepared (\f => do
    insertST table f.graph.fnId f
    whenST (within plan.originals f.graph.fnId && !(isRetainedST env f.graph.fnId) && within mod.nextFn f.graph.fnId) (ignore (pushSTVec seedAct f.graph.fnId)))
  Right activeView <- visitOnceCheckedST mod.nextFn !(toListSTVec seedAct) (\i => case !(graphAt env i) of
    Nothing => pure []
    Just g => do
      insertST env.infoTbl i !(classifyFnST (graphAt env) g); cs <- calleesST edges i
      forEachST cs (\j => modifyST env.callCountTbl j (Just . S . fromMaybe 0))
      pure (filter (within mod.nextFn) cs)) | Left badFn => pure (Left (ErrInvalidSplitPlan badFn))
  promised <- filterListST (\i => ifST !(memberVisited activeView i) (isRetainedST env i) (deleteST table i >> pure False)) order
  let actions = mod.nextFn.size * S (foldl (\n, (_, cs) => n + S (length cs)) 0 mod.sums)
      drain : List FnId -> Nat -> ST s (Either RewriteError Nat)
      drain comp Z = pure (Right (length comp))
      drain comp (S k) = do
        Right did <- foldListST (\acc, i => case acc of Left e => pure (Left e); Right ch => map (map (ch ||)) (sweepCaller env i)) (Right False) comp | Left e => pure (Left e)
        ifST did (writeSTRef anyEditRef True >> drain comp k) (pure (Right 0))
      settle : Nat -> List (List FnId) -> ST s (Either RewriteError Nat)
      settle n [] = pure (Right n)
      settle n (c :: cs) = do
        Right left <- drain c (S (length c * actions)) | Left e => pure (Left e)
        settle (n + left) cs
  Right residual <- settle 0 components | Left e => pure (Left e)
  live <- reachableST (.graph) mod.nextFn promised order table
  mFinalRef <- newSTRef (the Nat 0)
  Right final <- mapCheckedST (\f => do
    Right (fg1, m1) <- cleanLocalST InlineMemos f.graph | Left err => pure (Left err)
    modifySTRef mFinalRef (+ m1)
    ifST (m1 > 0) (map (Right . fresh) (compactTracked conOriginsRef fg1)) (pure (Right f))) live | Left err => pure (Left err)
  mFinal <- readSTRef mFinalRef; anyEdit <- readSTRef anyEditRef
  statsOut <- map (\a => { memosInlined $= (+ mFinal) } a) (readSTRef env.statsRef)
  spentOut <- readSTRef env.spentInlines
  originsOut <- readSTRef conOriginsRef
  notesOut <- readOptNotesST env.optNotes
  novelOut <- readSTRef env.novelSpent
  pure $ Right $
    if not anyEdit && mFinal == 0 && length live == length order
      then Spliced plan.program (Just plan.linked) plan.entries statsOut promised spentOut originsOut notesOut residual novelOut
      else Spliced (withBodies plan.program plan.program.nextFn final) Nothing plan.entries statsOut promised spentOut originsOut notesOut residual novelOut)

export
record Inlined (0 imports : RustRegistry) (0 roots : List1 FnId) where
  constructor Settled
  program : Program PhPostDefunc imports
  linked : LinkedProof PhPostDefunc imports (programModule program)
  0 entries : program.roots = roots
  counts : InlineStats
  notes : List OptNote
  residual : Nat
  0 emptyFrontier : residual = 0

refine : OptNotesConfig -> Nat -> (List FnId, InlineSpent) -> ConstructorPlan imports roots -> Either InlineFailure (Inlined imports roots)
refine _ Z _ _ = Left (InlineResidualFrontier 1)
refine cfg (S left) pinned plan = do
  round <- mapFst InlineRewriteFailed (inlineRound cfg plan pinned)
  Yes zeroRes <- pure (decEq round.residual 0) | No _ => Left (InlineResidualFrontier round.residual)
  ok <- maybe (mapFst InlineFailureAtLink (linkProgram round.program)) Right round.retained
  (q, more) <- planWorkersWith Planned cfg plan.origins round.cons plan.spentSpecs round.program
                  (observeCalls (programModule round.program)) (callsGraph (programModule round.program)) ok round.entries
  let notes = round.notes ++ more
  if round.novel == 0 && q.stats.specsCreated == 0
    then Right (Settled q.program q.linked q.entries (combineInlineStats round.counts q.stats) notes round.residual zeroRes)
    else map ({ counts $= combineInlineStats round.counts, notes $= (notes ++) }) (refine cfg left (round.promised, round.spent) q)

export (.inlinedModule) : Inlined imports roots -> UIRModule
(.inlinedModule) p = programModule p.program
export (.inlinedLink) : (p : Inlined imports roots) -> LinkedProof PhPostDefunc imports p.inlinedModule
(.inlinedLink) p = p.linked
export 0 inlineRoots : (p : Inlined imports roots) -> p.inlinedModule.roots = roots
inlineRoots p = trans (programRoots p.program) p.entries
export (.inlinedStats) : Inlined imports roots -> InlineStats
(.inlinedStats) p = p.counts
export (.inlinedNotes) : Inlined imports roots -> List OptNote
(.inlinedNotes) p = p.notes

export runInlining : OptNotesConfig -> (p : Program PhPostDefunc imports) -> (d : Demands) ->
                     (0 observed : demandProgram d = programModule p) -> LinkedProof PhPostDefunc imports (programModule p) ->
                     Either InlineFailure (Inlined imports p.roots)
runInlining cfg p d observed ok = do
  (plan, prior) <- planWorkersWith Planned cfg SM.empty (seedModuleCons (programModule p)) SM.empty p d observed ok Refl
  let fnCount = length (programModule plan.program).fns
      conCount = foldl (\acc, cm => acc + length (SM.toList cm)) 0 (map snd (SM.toList plan.conOrigins))
  map ({ notes $= (prior ++) }) (refine cfg (S (fnCount + fnCount * S conCount)) ([], SM.empty) plan)
