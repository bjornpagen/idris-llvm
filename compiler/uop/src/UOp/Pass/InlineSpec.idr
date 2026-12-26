-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Demand-driven constructor elimination and single-use fold fusion over a verified closed graph.
module UOp.Pass.InlineSpec

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.HashName
import UOp.Op
import UOp.Pass.Demand
import UOp.Pass.InlineClone
import UOp.Pass.InlineEnv
import UOp.Pass.InlineFuse
import UOp.Pass.InlineGraph
import UOp.Pass.InlineScore
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.Rewrite
import UOp.Rust
import UOp.Types

%hide Prelude.(>>)
%default total

-- The original prefix carries source obligations. Appended workers may have no caller.
export data ConstructorPlan = Planned UIRModule ConstructorRows InlineStats (Bound Functions) (List FnId)
export plannedConstructors : ConstructorPlan -> UIRModule
plannedConstructors (Planned m _ _ _ _) = m
export plannedRows : ConstructorPlan -> ConstructorRows
plannedRows (Planned _ rows _ _ _) = rows
export constructorStats : ConstructorPlan -> InlineStats
constructorStats (Planned _ _ stats _ _) = stats
export originalFunctions : ConstructorPlan -> Bound Functions
originalFunctions (Planned _ _ _ n _) = n
export fixedFunctions : ConstructorPlan -> List FnId
fixedFunctions (Planned _ _ _ _ fixed) = fixed
export passesToUniqueParam : (Ty -> UOpId -> Bool) -> List (Ty, OwnershipMode) -> List UOpId -> Bool
passesToUniqueParam pick ((t, m) :: ps) (u :: us) = (m == Unique && pick t u) || passesToUniqueParam pick ps us
passesToUniqueParam _ _ _ = False

data Survival = Retires | Survives
data Rec = Acyclic | SelfRec
data Work = MkWork Nat Nat Nat
data SpecReq = RouteTarget Bool | DirectSpec (Nat, Nat, Nat)
data Consumer : (0 rows : ConstructorRows) -> Type where
  Reads : (body : FnGraph) -> Survival -> Work -> Rec -> List (ConsumerSlot rows body.fnId (List (UOpNode, Nat))) -> Consumer rows
record Planner (0 s : Type) (rows : ConstructorRows) (env : TypeEnv) where
  constructor Search
  demands   : Demands
  originals : FnFacts (Maybe (FnGraph, Maybe Survival, Work))
  promised  : STSet FnId s
  consumers : STMap FnId s (Maybe (Consumer rows))
  heads     : STMap FnId s (Slots BlockArg, SwitchInput, Instruction, Nat)
  emit      : STRef s (SM.SortedMap (FnId, List (Maybe (Nat, Nat))) (Maybe (Worker, Work)), List FnGraph, (Nat, Bound Functions), InlineStats)
  routes    : STRef s (SM.SortedMap (FnId, Nat, (FnId, List (Maybe (Nat, Nat)))) (Maybe (Worker, Maybe (Consumer rows))))
  optNotes  : OptNoteLog s
  error     : STRef s (Maybe VerifyError)
measure : FnGraph -> Work
measure f = foldl (\(MkWork ft st cn), n => MkWork (S ft) (st + if n.op == OpSwitch then 8 else if n.op == OpCall || n.op == OpTailCall then 6 else if n.op == OpTag || n.op == OpField then 2 else 0)
  (if n.op == OpCon && not (isStaticCell n) then S cn else cn)) (MkWork (2 * length f.regions) 0 0) f.nodes
netAdded : Survival -> Nat -> Nat -> Nat
netAdded Retires orig new = minus new orig
netAdded Survives _ new = new
isSumTy : Ty -> Bool
isSumTy (TSum _) = True
isSumTy _ = False
isActiveSlot : ConsumerSlot rows cnm fwd -> Bool
isActiveSlot (PlainSlot _) = False
isActiveSlot _ = True
worthSpec : Survival -> Rec -> Work -> (Nat, Nat, Nat) -> Work -> Bool
worthSpec surv rec (MkWork ofo ost ocn) (opened, fStep, fDead) (MkWork sfo sst scn) =
  let elim = minus ost sst + fStep
      cells = if fStep > 0 then opened else minus opened (minus scn ocn)
      mult = case rec of
        Acyclic => 1
        SelfRec => if elim >= 8 then 4 else 2
  in (elim > 0 || cells > 0) && mult * elim + 12 * cells + minus ofo sfo + fDead >= netAdded surv ofo sfo
worthRoute : Survival -> Survival -> Work -> Work -> Work -> Nat -> List Work -> Bool
worthRoute _ _ _ _ _ _ [] = False
worthRoute ps cs (MkWork pfo _ pcn) (MkWork cfo cst _) (MkWork bfo _ bcn) pf ts =
  foldl (\a, (MkWork tfo tst _) => a + minus cst tst + minus cfo tfo) 0 ts + length ts * 6 + 12 * minus pcn bcn >= length ts * (netAdded ps pfo bfo + netAdded cs cfo pf)
consumerST : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> Survival -> FnGraph -> Work -> ST s (Maybe (Consumer rows))
consumerST {rows} {env} st surv f work = do
  Just root <- pure (fastRootRegion f) | Nothing => pure Nothing
  let (selfs, other) = partition (\n => maybe False ((== f.fnId) . (.callee)) (directCall n)) f.nodes
  mFold <- ifST (null selfs) (pure Nothing) (foldSlotST rows f root selfs)
  let slots = map (\(k, a) => fromMaybe (PlainSlot a) (invariantSlot selfs other k a <|> (mFold >>= \(sid ** wit) => matchFoldSlot k a sid wit))) (zip [0 .. length root.args] root.args)
  pure (if any isActiveSlot slots then Just (Reads f surv work (if null selfs then Acyclic else SelfRec) slots) else Nothing)
  where
    invariantSlot : List UOpNode -> List UOpNode -> Nat -> BlockArg -> Maybe (ConsumerSlot rows f.fnId (List (UOpNode, Nat)))
    invariantSlot selfs other k (MkBlockArg aid (TSum sid) am) = do
      om <- openMode am
      True <- pure (all (\sc => nthList k sc.src == Just aid && count (== aid) sc.src == 1) selfs) | False => Nothing
      (True, fwds) <- foldlM (\(seen, fs), n => if not (elem aid n.src) then pure (seen, fs) else case n.instr of
          InstTag => pure (True, fs)
          InstField s _ _ => if s == sid then pure (True, fs) else Nothing
          _ => if isCallNode n && count (== aid) n.src == 1 then map (\pos => (True, (n, pos) :: fs)) (findStmtIdx aid n.src) else Nothing) (False, []) other | _ => Nothing
      pure (ObservedSlot (MkBlockArg aid (TSum sid) am) sid om Refl fwds)
    invariantSlot _ _ _ _ = Nothing
-- Workers have no row: only a source body is specialized.
original : Planner s rows env -> UOpNode -> Maybe (FnGraph, Maybe Survival, Work)
original st n = directCall n >>= factAt st.originals . (.callee)
consumerAt : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> UOpNode -> ST s (Maybe (Consumer rows))
consumerAt st n = case original st n of
  Just (f, Just surv, fw) => lookupST st.consumers f.fnId >>= maybe (consumerST st surv f fw >>= (\c => insertST st.consumers f.fnId c >> pure c)) pure
  _ => pure Nothing
observesParts : Planner s rows env -> Nat -> OwnershipMode -> Nat -> List UOpId -> (UOpNode, Nat) -> ST s (Maybe (Nat, Nat))
observesParts st sumId mode cid fields (site, k) = do
  Just (f, Just _, MkWork fFoot _ _) <- pure (original st site) | _ => pure Nothing
  Just (formals, input, term, rgns) <- lookupST st.heads f.fnId >>= maybe (maybe (pure Nothing) (\(r, sw) => classifyFnST f >>= (\info => let h = (slotsOf r.args, info.switchInput, sw.instr, info.rgnCount) in insertST st.heads f.fnId h >> pure (Just h)))
    (fastRootRegion f >>= (\r => map (r,) (lookupNode r.term f.nodes)))) (pure . Just) | Nothing => pure Nothing
  Just (p, tgt) <- pure (do
      p@(MkBlockArg _ (TSum s) pm) <- slotAt k formals | _ => Nothing
      if s /= sumId || pm == Unique then Nothing else case (input, term) of
        (TagOf j _, InstSwitch arms fall) => if j == k then Just (p, Left (dispatch (cast cid) arms fall)) else Nothing
        (OtherSwitch, InstTailCall _) => if mode == Borrow && rgns == 1 then Just (p, Right f.root) else Nothing
        _ => Nothing) | Nothing => pure Nothing
  Just plan <- canPeelArmST f (either id id tgt) p.argId sumId cid (Just fields) (site.op == OpCall) True | Nothing => pure Nothing
  pure $ if null plan.substitutions || all (\n => maybe (not (isCallNode n)) (\(tgtFn, _, _) => not (passesToUniqueParam
    (\ty, u => (isSumTy ty || mode == Borrow) && any ((== u) . Builtin.fst) plan.substitutions) tgtFn.params n.src)) (original st n)) plan.armNodes
    then Just (let sg = 2 * length plan.substitutions in either (const (16 + sg, minus fFoot (length plan.armNodes + 2 * length plan.armRegions))) (const (6 + sg, 0)) tgt) else Nothing
openPayload : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> String -> (sid : Nat) ->
              {mode : OwnershipMode} -> OpenMode mode -> List (UOpNode, Nat) -> (n : UOpNode) -> Nat -> ST s (Maybe (CheckedPayload rows env mode sid n, (Nat, Nat, Nat)))
openPayload {rows} {env} {mode} st callerNm sid om fwds n uses = case checkPayload rows env om sid n uses of
  Left mWhy => maybe (pure Nothing) (\why => emitOptNoteST st.optNotes PassClosureSpec callerNm (SubjNode n.nodeId) (OptDeclined why) >> pure Nothing) mWhy
  Right pay => let (cid, vs) = payloadParts pay in mapStrictST (observesParts st sid mode cid vs) fwds >>= maybe
    (emitOptNoteST st.optNotes PassClosureSpec callerNm (SubjNode n.nodeId) (OptDeclined DeclClosMultiHopForward) >> pure Nothing)
    (\gs => let (stG, dead) = foldl (\(a, b), (x, y) => (a + x, b + y)) (the (Nat, Nat) (0, 0)) gs in pure (Just (pay, (if null vs then 0 else 1, stG, dead))))
argument : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> String -> CallScope s ->
           (ConsumerSlot rows cnm (List (UOpNode, Nat)), UOpId) -> ST s (ParamArg rows env, (Nat, Nat, Nat))
argument st callerNm scope (ObservedSlot a sid om eq fwds, u) = do
  let pass = (PassArg a u, (0, 0, 0))
  Just n <- lookupST scope.nodes u | Nothing => pure pass
  Just uses <- readIdTable scope.uses u | Nothing => pure pass
  maybe pass (\(pay, g) => (OpenArg a sid om pay eq, g)) <$> openPayload st callerNm sid om fwds n uses
argument _ _ _ (PlainSlot a, u) = pure (PassArg a u, (0, 0, 0))
argument _ _ _ (FoldingSlot a _ _ _, u) = pure (PassArg a u, (0, 0, 0))
register : Planner s rows env -> (Worker -> ST s (Either VerifyError FnGraph)) -> ST s (Maybe (Worker, FnGraph))
register st build = readSTRef st.emit >>= (\(sel, ws, (number, end), sts) => let (fn, next) = allot end; w = AtWorker fn ("__idris_demand_" ++ show number) in
    build w >>= either (\err => writeSTRef st.error (Just (ErrInFunction w.name err)) >> pure Nothing)
      (\f => writeSTRef st.emit (sel, f :: ws, (S number, next), sts) >> pure (Just (w, f))))
hasUniqueRgn : FnGraph -> Bool
hasUniqueRgn f = any (\r => any (\a => a.argMode == Unique) r.args) f.regions
keepsPromises : Planner s rows env -> FnGraph -> FnGraph -> ST s Bool
keepsPromises st orig spec = allListST (\n => maybe (pure True) (\ct => map (\p => not p || anyList (\m => map (.callee) (directCall m) == Just ct.callee) spec.nodes) (testBitST st.promised ct.callee))
  (directCall n)) orig.nodes
request : Planner s rows env -> Consumer rows -> List (ParamArg rows env) -> SpecReq -> ST s (Maybe (Worker, Work, Nat))
request st (Reads body surv origW rec _) args req = readSTRef st.emit >>= (\(sel0, ws0, ni0, sts0) =>
  let key = (body.fnId, map argShape args)
      (ret, okW) = case req of
        RouteTarget r => (r, const True)
        DirectSpec g => (True, worthSpec surv rec origW g)
  in case (req, SM.lookup key sel0) of
    (_, Just (Just (w, tw))) => pure (Just (w, tw, 0))
    (DirectSpec _, Just Nothing) => pure Nothing
    _ => register st (\w => specializeST w body args ret) >>= maybe (pure Nothing) (\(w, f) =>
      let sw@(MkWork sfo _ _) = measure f in (if okW sw then keepsPromises st body f else pure False) >>= \ok => ifST ok
        (modifySTRef st.emit (\(sel, ws, ni, sts) => (SM.insert key (Just (w, sw)) sel, ws, ni, { specsCreated $= S } sts)) >> pure (Just (w, sw, sfo)))
        (writeSTRef st.emit (SM.insert key Nothing sel0, ws0, ni0, sts0) >> pure Nothing)))
tailResult : Planner s rows env -> UOpNode -> Maybe UOpNode
tailResult st site = do
  True <- pure (site.op == OpTailCall) | False => Nothing
  (g, Just _, _) <- original st site | _ => Nothing
  ([r], [v]) <- pure (g.regions, concatMap (.stmts) g.regions) | _ => Nothing
  (ret, box) <- (,) <$> lookupNode r.term g.nodes <*> lookupNode v g.nodes
  InstCon s c FreshCell <- pure box.instr | _ => Nothing
  if r.rgnId == g.root && ret.instr == InstReturn && ret.src == [v] && length site.src == length r.args && length box.src == length r.args &&
     all (\(MkBlockArg aid aty mode, u) => aid == u && mode == Owned && not (isStrictlyLinearTy aty)) (zip r.args box.src)
    then Just (mkStmtNode box.nodeId (TSum s) box.home site.src (InstCon s c FreshCell)).node else Nothing
fuseProducer : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> CallScope s ->
               Consumer rows -> UOpNode -> List (ParamArg rows env) -> UOpId -> ST s (Maybe (UOpNode, Maybe (Consumer rows)))
fuseProducer st scope cal@(Reads calBody calSurv calW@(MkWork cfo _ _) _ calSlots) site args prev = do
  Just (first, producer) <- singleProducer scope site prev | Nothing => pure Nothing
  Just (srcFn, Just prodSurv, srcW@(MkWork pfo _ pcn)) <- pure (if producer == calBody.fnId then Nothing else factAt st.originals producer) | _ => pure Nothing
  False <- testBitST st.promised producer | True => pure Nothing
  Just (sid ** (mFwds, sp)) <- pure (splitFuse prev calSlots args) | Nothing => pure Nothing
  let (pos, shapes, carry) = splitMeta sp
      key = (producer, pos, (calBody.fnId, shapes))
  known <- readSTRef st.routes
  Just (target, next) <- maybe (readSTRef st.emit >>= (\snap => newSTRef (the (Nat, List Work) (0, [])) >>= (\staged => do
      let need = \sArgs, ret => request st cal sArgs (RouteTarget ret) >>= maybe (pure Nothing) (\(w, tw, addF) => modifySTRef staged (\(pf, ts) => (pf + addF, tw :: ts)) >> pure (Just w))
      fresh <- fuseExitsST srcFn calBody sp (\n, u => map (map Builtin.fst) (openPayload st srcFn.fnName sid ModeOwned (fromMaybe [] mFwds) n u)) (tailResult st) need (register st)
        >>= maybe (writeSTRef st.emit snap >> pure Nothing) (\(w, body, fk) => readSTRef staged >>= (\(pf, targets) =>
          let bw@(MkWork bfo _ bcn) = measure body
              ok = case fk of
                FusedSpine => if pcn > bcn then netAdded prodSurv pfo bfo + netAdded calSurv cfo pf <= pfo + cfo + 12 * minus pcn bcn else worthRoute prodSurv calSurv srcW calW bw pf targets
                RoutedExits => worthRoute prodSurv calSurv srcW calW bw pf targets
          in ifST ok (map (\mc => Just (w, mc)) (consumerST st Retires body bw)) (writeSTRef st.emit snap >> pure Nothing)))
      writeSTRef st.routes (SM.insert key fresh known) >> pure fresh)))
    (\hit => pure (map (\(w, mc) => (w, map (\(Reads b _ bw r sl) => Reads b Survives bw r sl) mc)) hit)) (SM.lookup key known) | Nothing => pure Nothing
  modifySTRef st.emit (\(sel, ws, ni, sts) => (sel, ws, ni, { dispatchesFused $= S } sts))
  pure (Just (retargetCall site target.self (first.src ++ carry), next))
visit : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> String -> CallScope s ->
        CallEdits s -> UOpNode -> Consumer rows -> List UOpId -> ST s ()
visit st callerNm scope edits site cal@(Reads calBody _ _ _ calSlots) previous = whenST (length site.src == length calSlots) $ do
  pairs <- mapListST (argument st callerNm scope) (zip calSlots site.src)
  let args = map Builtin.fst pairs
      gain = foldl (\(a, b, c), (x, y, z) => (a + x, b + y, c + z)) (the (Nat, Nat, Nat) (0, 0, 0)) (map Builtin.snd pairs)
      direct = whenST (any (isJust . argShape) args) (request st cal args (DirectSpec gain) >>= maybe (pure ()) (\(w, _, _) =>
        emitOptNoteST st.optNotes PassClosureSpec callerNm (SubjCallee calBody.fnName) (OptApplied AppClosureSpecialized) >> replaceCall edits (retargetCall site w.self (actuals args))))
  case previous of
    [] => direct
    p :: rest => fuseProducer st scope cal site args p >>= maybe direct (\(fresh, next) =>
      setBitST edits.removed p >> replaceCall edits fresh >> whenJustST next (\c => visit st callerNm scope edits fresh c rest))
planBody : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> FnGraph -> ST s FnGraph
planBody st f = ifST (not (anyList isCallNode f.nodes) || isGpuKernelFn f) (pure f) $ do
  (scope, edits) <- (,) <$> indexScope f <*> callEdits f
  visitCalls scope f (\site, rest => testBitST edits.removed site.nodeId >>= (\rem => unlessST rem (consumerAt st site >>= maybe (pure ()) (\cal => visit st f.fnName scope edits site cal rest))))
  map (maybe f conservativeDce) (editedCalls edits f)

export planConstructorDemandsWithNotes : {0 reg : RustRegistry} -> OptNotesConfig -> (0 base : VerifiedModule PhPostDefunc reg) ->
                                         WorkerInputs base -> Either VerifyError (ConstructorPlan, List OptNote)
planConstructorDemandsWithNotes noteCfg _ inputs = runST (\s => do
  let demands = workerDemands inputs
      m = demandProgram demands
      rows = constructorRows m.sums
      startId = foldl (\acc, f => if fastHasPrefix "__idris_demand_" f.fnName then maybe acc (max acc . S) (parseNatSuffix f.fnName 15) else acc) (length m.fns) m.fns
  promised <- carriersST {s} hasUniqueRgn m !(callEdgesST m)
  rows' <- mapListST (\f => do
    carries <- testBitST promised f.fnId
    let surv = if privateBoundary demands f.fnId && not (hasUniqueRgn f) then Just (if externalCalls demands f.fnId <= 1 && not carries then Retires else Survives) else Nothing
    pure (f.fnId, Just (f, surv, measure f))) m.fns
  err <- newSTRef (the (Maybe VerifyError) Nothing)
  st <- the (ST s (Planner s rows (moduleTypeEnv m))) (pure (Search demands (factsFrom Nothing m.nextFn rows') promised !(newSTTable m.nextFn) !(newSTTable m.nextFn)
    !(newSTRef (SM.empty, [], (startId, m.nextFn), emptyInlineStats)) !(newSTRef SM.empty) !(newOptNoteLog noteCfg) err))
  bodies <- mapListST (planBody st) m.fns
  readSTRef err >>= maybe (readSTRef st.emit >>= (\(_, ws, (_, end), sts) =>
    readOptNotesST st.optNotes >>= (\notes => pure (Right (Planned ({ fns := bodies ++ reverse ws, nextFn := end } m) rows sts m.nextFn
      (mapMaybe (\f => if privateBoundary demands f.fnId then Nothing else Just f.fnId) m.fns), notes))))) (pure . Left))
