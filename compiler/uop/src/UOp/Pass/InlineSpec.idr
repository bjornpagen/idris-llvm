-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Demand-driven constructor elimination and strict single-use fold fusion over
||| a verified closed graph. Requests originate at calls or producer exits.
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

-- The original prefix carries source obligations. A worker appended to
-- represent an intermediate continuation may have no caller at all.
export data ConstructorPlan = Planned UIRModule ConstructorRows InlineStats Nat (List Nat)
export plannedConstructors : ConstructorPlan -> UIRModule
plannedConstructors (Planned m _ _ _ _) = m
export plannedRows : ConstructorPlan -> ConstructorRows
plannedRows (Planned _ rows _ _ _) = rows
export constructorStats : ConstructorPlan -> InlineStats
constructorStats (Planned _ _ stats _ _) = stats
export originalCount : ConstructorPlan -> Nat
originalCount (Planned _ _ _ n _) = n
export fixedFunctions : ConstructorPlan -> List Nat
fixedFunctions (Planned _ _ _ _ fixed) = fixed
export passesToUniqueParam : (Ty -> UOpId -> Bool) -> List (Ty, OwnershipMode) -> List UOpId -> Bool
passesToUniqueParam pick ((t, m) :: ps) (u :: us) = (m == Unique && pick t u) || passesToUniqueParam pick ps us
passesToUniqueParam _ _ _ = False

data SlotKind : (0 rows : ConstructorRows) -> (0 sid : Nat) -> (0 cnm : String) -> Type where
  Observed : List (UOpNode, Nat) -> SlotKind rows sid cnm
  Folding  : SM.SortedMap Nat (StepArm rows sid cnm) -> SlotKind rows sid cnm
record Consumer (0 rows : ConstructorRows) where
  constructor Reads
  fnId  : Nat
  body  : FnGraph
  slots : List (BlockArg, Maybe (sid : Nat ** SlotKind rows sid body.fnName))
record Planner (0 s : Type) (rows : ConstructorRows) (env : TypeEnv) where
  constructor Search
  demands   : Demands
  originals : StrMap (Nat, FnGraph)
  consumers : STTable s (Maybe (Consumer rows))
  heads     : STTable s (Slots BlockArg, SwitchInput, Instruction)
  selected  : STRef s (SM.SortedMap (Nat, List (Maybe (Nat, Nat))) Worker)
  routes    : STRef s (SM.SortedMap (Nat, Nat, (Nat, List (Maybe (Nat, Nat)))) (Maybe (Worker, Maybe (Consumer rows))))
  workers   : STVec s FnGraph
  nextId    : STRef s Nat
  stats     : STRef s InlineStats
  optNotes  : OptNoteLog s
  error     : STRef s (Maybe String)

fitsLimits : Demands -> FnGraph -> (Nat, Nat) -> (Nat, Nat) -> Bool
fitsLimits d f (n1, r1) (n2, r2) =
  let (nl, rl) = if externalCalls d f.fnName <= 1 then (n1, r1) else (n2, r2) in length f.nodes <= nl && length f.regions <= rl
privateOrWorker : Demands -> String -> Bool
privateOrWorker d nm = privateBoundary d nm || symbolAvailable d nm
isSumTy : Ty -> Bool
isSumTy (TSum _) = True
isSumTy _ = False

consumerST : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> Nat -> FnGraph -> ST s (Maybe (Consumer rows))
consumerST {rows} {env} st i f = do
  True <- pure (privateOrWorker st.demands f.fnName && fitsLimits st.demands f (256, 16) (96, 8)) | False => pure Nothing
  Just root <- pure (fastRootRegion f) | Nothing => pure Nothing
  let (selfs, other) = partition (\n => maybe False ((== f.fnName) . (.callee)) (directCall n)) f.nodes
  mFold <- ifST (null selfs) (pure Nothing) (foldSlotST rows env f root selfs)
  let slots = map (\(k, a) => (a, invariantSlot selfs other k a <|>
        (mFold >>= \(idx, (sid ** arms)) => if idx == k then Just (sid ** Folding arms) else Nothing))) (zip [0 .. length root.args] root.args)
  pure (if any (isJust . Builtin.snd) slots then Just (Reads i f slots) else Nothing)
  where
    invariantSlot : List UOpNode -> List UOpNode -> Nat -> BlockArg -> Maybe (sid : Nat ** SlotKind rows sid f.fnName)
    invariantSlot selfs other k a = do
      (TSum sid, mode) <- pure (argSpec a) | _ => Nothing
      True <- pure (mode /= Unique && all (\sc => nthList k sc.src == Just a.argId && count (== a.argId) sc.src == 1) selfs) | False => Nothing
      (True, fwds) <- foldlM (\(seen, fs), n => if not (elem a.argId n.src) then pure (seen, fs) else case n.instr of
          InstTag => pure (True, fs)
          InstField s _ _ => if s == sid then pure (True, fs) else Nothing
          _ => if isCallNode n && count (== a.argId) n.src == 1
                 then map (\pos => (True, (n, pos) :: fs)) (findStmtIdx a.argId n.src) else Nothing) (False, []) other | _ => Nothing
      pure (sid ** Observed fwds)
consumerAt : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> UOpNode -> ST s (Maybe (Consumer rows))
consumerAt st n = case directCall n >>= (\ct => smLookup ct.callee st.originals) of
  Nothing => pure Nothing
  Just (i, f) => lookupST st.consumers i >>= maybe (consumerST st i f >>= (\found => insertST st.consumers i found >> pure found)) pure

observesParts : Planner s rows env -> Nat -> OwnershipMode -> Nat -> List UOpId -> (UOpNode, Nat) -> ST s Bool
observesParts st sumId mode cid fields (site, k) = do
  Just (i, f) <- pure (directCall site >>= (\ct => if privateBoundary st.demands ct.callee then smLookup ct.callee st.originals else Nothing)) | Nothing => pure False
  Just (formals, input, term) <- (lookupST st.heads i >>= maybe (do
      Just (r, sw) <- pure (fastRootRegion f >>= (\r => map (r,) (lookupNode r.term f.nodes))) | Nothing => pure Nothing
      info <- classifyFnST f
      let h = (slotsOf r.args, info.switchInput, sw.instr)
      insertST st.heads i h >> pure (Just h)) (pure . Just)) | Nothing => pure False
  Just (p, arm) <- pure (do
      p@(MkBlockArg _ (TSum s) pm) <- slotAt k formals | _ => Nothing
      True <- pure (s == sumId && pm /= Unique) | False => Nothing
      map (p,) $ case (input, term) of
        (TagOf j _, InstSwitch arms fall) => if j == k then Just (dispatch (cast cid) arms fall) else Nothing
        (OtherSwitch, InstTailCall _) => if mode == Borrow && length f.regions == 1 then Just f.root else Nothing
        _ => Nothing) | Nothing => pure False
  Just plan <- canPeelArmST f arm p.argId sumId cid (Just fields) (site.op == OpCall) True | Nothing => pure False
  pure (null plan.substitutions || all (\n => maybe True (\t => maybe False (\(_, target) =>
    not (passesToUniqueParam (\ty, u => (isSumTy ty || mode == Borrow) && any ((== u) . fst) plan.substitutions) target.params n.src))
    (smLookup t.callee st.originals)) (directCall n)) plan.armNodes)

openPayload : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> String -> (sid : Nat) ->
              (mode : OwnershipMode) -> List (UOpNode, Nat) -> (n : UOpNode) -> Nat -> ST s (Maybe (CheckedPayload rows env mode sid n))
openPayload {rows} {env} st callerNm sid mode fwds n uses = case checkPayload rows env mode sid n uses of
  Left mWhy => maybe (pure Nothing) decline mWhy
  Right pay => let (cid, vs) = payloadParts pay in
    ifST !(allListST (observesParts st sid mode cid vs) fwds) (pure (Just pay)) (decline DeclClosMultiHopForward)
  where
    decline : OptDeclineReason -> ST s (Maybe (CheckedPayload rows env mode sid n))
    decline why = emitOptNoteST st.optNotes PassClosureSpec callerNm (SubjNode n.nodeId) (OptDeclined why) >> pure Nothing
argument : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> String -> CallScope s ->
           ((BlockArg, Maybe (sid : Nat ** SlotKind rows sid cnm)), UOpId) -> ST s (ParamArg rows env)
argument st callerNm scope ((a, Just (sid ** Observed fwds)), u) = do
  Just n <- lookupST scope.nodes u | Nothing => pure (passArg a u)
  Just pay <- openPayload st callerNm sid a.argMode fwds n !(readIdTableOr scope.uses u 0) | Nothing => pure (passArg a u)
  pure (fromMaybe (passArg a u) (openArg a sid pay))
argument _ _ _ ((a, _), u) = pure (passArg a u)

register : Planner s rows env -> (Worker -> ST s (Maybe FnGraph)) -> ST s (Maybe (Worker, FnGraph))
register st build = do
  i <- readSTRef st.nextId
  let w = AtWorker i ("__idris_demand_" ++ show i)
  ifST (isJust (smLookup w.name st.originals) || not (symbolAvailable st.demands w.name))
    (writeSTRef st.error (Just ("duplicate worker " ++ w.name)) >> pure Nothing)
    (do Just f <- build w | Nothing => writeSTRef st.error (Just ("cannot lower worker " ++ w.name)) >> pure Nothing
        _ <- pushSTVec st.workers f
        writeSTRef st.nextId (S i) >> pure (Just (w, f)))
request : Planner s rows env -> Consumer rows -> List (ParamArg rows env) -> Bool -> ST s (Maybe Worker)
request st cal args retargetSelf = do
  let key = (cal.fnId, map argShape args)
  known <- readSTRef st.selected
  maybe (do Just (w, _) <- register st (\w => specializeST w cal.body args retargetSelf) | Nothing => pure Nothing
            writeSTRef st.selected (SM.insert key w known)
            modifySTRef st.stats (\a => { specsCreated $= S } a) >> pure (Just w)) (pure . Just) (SM.lookup key known)

tailResult : Planner s rows env -> UOpNode -> Maybe UOpNode
tailResult st site = do
  InstTailCall name <- pure site.instr | _ => Nothing
  (_, g) <- smLookup name st.originals
  [r] <- pure g.regions | _ => Nothing
  [v] <- pure r.stmts | _ => Nothing
  (ret, box) <- (,) <$> lookupNode r.term g.nodes <*> lookupNode v g.nodes
  InstCon s c FreshCell <- pure box.instr | _ => Nothing
  if privateBoundary st.demands name && r.rgnId == g.root && ret.instr == InstReturn && ret.src == [v] &&
     length site.src == length r.args && length box.src == length r.args &&
     all (\(a, u) => a.argId == u && a.argMode /= Borrow && not (isStrictlyLinearTy a.argTy)) (zip r.args box.src) &&
     (not (any uniqueSumArg r.args) || (classifyFn g).isLeafTiny1Rgn)
    then Just (mkStmtNode box.nodeId (TSum s) box.home site.src (InstCon s c FreshCell)).node else Nothing

fuseProducer : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> CallScope s ->
               (cal : Consumer rows) -> UOpNode -> List (ParamArg rows env) -> UOpId -> ST s (Maybe (UOpNode, Maybe (Consumer rows)))
fuseProducer st scope cal site args prev = do
  Just (first, name) <- singleProducer scope site prev | Nothing => pure Nothing
  Just (srcId, srcFn) <- pure (if name == cal.body.fnName then Nothing else smLookup name st.originals) | Nothing => pure Nothing
  Just (sid ** (kind, sp)) <- pure (splitOn prev cal.slots args) | Nothing => pure Nothing
  True <- pure (first.ty == TSum sid) | False => pure Nothing
  let (pos, shapes, carry) = splitMeta sp
      key = (srcId, pos, (cal.fnId, shapes))
      (mArms, fwds) = case kind of
        Observed fs => (Nothing, fs)
        Folding arms => (Just arms, [])
  known <- readSTRef st.routes
  Just (target, next) <- maybe (do
      fresh <- ifST (not (privateOrWorker st.demands srcFn.fnName) || (isJust mArms && any isJust shapes) ||
                     not (fitsLimits st.demands srcFn (192, 12) (64, 6))) (pure Nothing) $ do
        Just (w, body) <- fuseExitsST srcFn cal.body (if externalCalls st.demands srcFn.fnName <= 1 then 8 else 4) mArms sp
          (openPayload st srcFn.fnName sid Owned fwds) (tailResult st) (request st cal) (register st) | Nothing => pure Nothing
        pure (Just (w, !(consumerST st w.index body)))
      writeSTRef st.routes (SM.insert key fresh known) >> pure fresh) pure (SM.lookup key known) | Nothing => pure Nothing
  modifySTRef st.stats (\a => { dispatchesFused $= S } a)
  pure (Just (retargetCall site target.name (first.src ++ carry), next))

visit : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> String -> CallScope s ->
        CallEdits s -> UOpNode -> Consumer rows -> List UOpId -> ST s ()
visit st callerNm scope edits site cal previous = whenST (length site.src == length cal.slots) $ do
  args <- mapListST (argument st callerNm scope) (zip cal.slots site.src)
  let direct = whenST (any (isJust . argShape) args) (do
         Just w <- request st cal args True | Nothing => pure ()
         emitOptNoteST st.optNotes PassClosureSpec callerNm (SubjCallee cal.body.fnName) (OptApplied AppClosureSpecialized)
         replaceCall edits (retargetCall site w.name (actuals args)))
  case previous of
    [] => direct
    p :: rest => do
      Just (fresh, next) <- fuseProducer st scope cal site args p | Nothing => direct
      setBitST edits.removed p >> replaceCall edits fresh
      whenJustST next (\c => visit st callerNm scope edits fresh c rest)

planBody : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> FnGraph -> ST s FnGraph
planBody st f = ifST (not (any isCallNode f.nodes) || isGpuKernelFn f) (pure f) $ do
  scope <- indexScope f
  edits <- callEdits f
  visitCalls scope f (\site, rest => do
    False <- testBitST edits.removed site.nodeId | True => pure ()
    Just cal <- consumerAt st site | Nothing => pure ()
    visit st f.fnName scope edits site cal rest)
  map (maybe f conservativeDce) (editedCalls edits f)

export planConstructorDemandsWithNotes : {0 reg : RustRegistry} -> OptNotesConfig -> (0 base : VerifiedModule PhPostDefunc reg) ->
                                         WorkerInputs base -> Either String (ConstructorPlan, List OptNote)
planConstructorDemandsWithNotes noteCfg _ inputs = runST (\s => do
  let demands = workerDemands inputs
      m = demandProgram demands
      (n, originals, fixedRev) = foldl (\(i, om, fx), f =>
        (S i, smInsert f.fnName (i, f) om, if privateBoundary demands f.fnName then fx else i :: fx)) (0, smEmpty, []) m.fns
      rows = constructorRows m.sums
      startId = foldl (\acc, f => if fastHasPrefix "__idris_demand_" f.fnName
        then maybe acc (max acc . S) (parseNatSuffix f.fnName 15) else acc) n m.fns
  (workers, stats, noteLog, err) <- (,,,) <$> newSTVec {s} n <*> newSTRef emptyInlineStats <*> newOptNoteLog noteCfg <*> newSTRef (the (Maybe String) Nothing)
  st <- the (ST s (Planner s rows (moduleTypeEnv m))) (pure (Search demands originals !(newSTTable n) !(newSTTable n)
          !(newSTRef SM.empty) !(newSTRef SM.empty) workers !(newSTRef startId) stats noteLog err))
  bodies <- mapListST (planBody st) m.fns
  Nothing <- readSTRef err | Just msg => pure (Left msg)
  pure (Right (Planned ({ fns := bodies ++ !(toListSTVec workers) } m) rows !(readSTRef stats) n (reverse fixedRev), !(readOptNotesST noteLog))))
