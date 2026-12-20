-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Demand-driven constructor elimination over a closed graph. Every request
||| originates at a call or a producer exit in the input, never in a clone.
module UOp.Pass.InlineSpec

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.HashName
import UOp.Op
import UOp.Pass.Borrow
import UOp.Pass.Demand
import UOp.Pass.InlineClone
import UOp.Pass.InlineEnv
import UOp.Pass.InlineFuse
import UOp.Pass.InlineGraph
import UOp.Pass.InlineScore
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Types

%hide Prelude.(>>)
%default total

-- The original prefix carries source obligations. A worker appended to
-- represent an intermediate continuation may have no caller at all.
export
data ConstructorPlan = Planned UIRModule ConstructorRows InlineStats Nat (List Nat)

export
plannedConstructors : ConstructorPlan -> UIRModule
plannedConstructors (Planned m _ _ _ _) = m

export
plannedRows : ConstructorPlan -> ConstructorRows
plannedRows (Planned _ rows _ _ _) = rows

export
constructorStats : ConstructorPlan -> InlineStats
constructorStats (Planned _ _ stats _ _) = stats

export
originalCount : ConstructorPlan -> Nat
originalCount (Planned _ _ _ n _) = n

export
fixedFunctions : ConstructorPlan -> List Nat
fixedFunctions (Planned _ _ _ _ fixed) = fixed

export
passesToUniqueParam : (Ty -> UOpId -> Bool) -> List (Ty, OwnershipMode) -> List UOpId -> Bool
passesToUniqueParam pick ((t, m) :: ps) (u :: us) =
  (m == Unique && pick t u) || passesToUniqueParam pick ps us
passesToUniqueParam _ _ _ = False

-- A direct dispatcher may read just the fields of its selected arm. Keep
-- those edges until a concrete constructor supplies the tag and fields.
data Observation = Unused | Parts (List (UOpNode, Nat)) | Intact

record Slot where
  constructor Observed
  sumId : Nat
  mode : OwnershipMode
  forwards : List (UOpNode, Nat)

-- Every occurrence is visited, even the second use in one call. A self
-- edge contributes only at the original position. Comparing its count to
-- all self edges also catches an argument missing from an entire call.
record Use where
  constructor Uses
  ordinal : Nat
  family : Nat
  preserved : Nat
  observation : Observation

observe : Bool -> UOpNode -> Nat -> Use -> Use
observe self n k u = case u.observation of
  Intact => u
  _ => if self then
         if u.ordinal == k then { preserved $= S } u else intact
       else case n.instr of
         InstTag => parts
         InstField sid _ _ => if sid == u.family then parts else intact
         _ => if isCallNode n then forward else intact
  where
    intact : Use
    intact = { observation := Intact } u
    parts : Use
    parts = case u.observation of Unused => { observation := Parts [] } u; _ => u
    forward : Use
    forward = case u.observation of
      Unused => { observation := Parts [(n, k)] } u
      Parts ns => case ns of
        (prev, _) :: _ => if prev.nodeId == n.nodeId then intact
                          else { observation := Parts ((n, k) :: ns) } u
        [] => { observation := Parts [(n, k)] } u
      Intact => u

record DispatchHead where
  constructor Inspect
  formals : Slots BlockArg
  input : SwitchInput
  term : Instruction

record Consumer where
  constructor Reads
  fnId : Nat
  body : FnGraph
  slots : List (Maybe Slot)

||| A complete typed signature is fixed by the original callee and all
||| constructor choices together. Unobserved slots retain their original ABI.
Key : Type
Key = (Nat, List (Maybe (Nat, Nat)))

-- A continuation is identified by the consumer ABI, the producer and
-- the slot fed by its result. Actual node ids stay in the caller.
record Route where
  constructor Routed
  target : Worker
  next : Maybe Consumer

record Planner (0 s : Type) where
  constructor Search
  env : TypeEnv
  demands : Demands
  sums : ConstructorRows
  originals : StrMap (Nat, FnGraph)
  consumers : STTable s (Maybe Consumer)
  heads : STTable s DispatchHead
  selected : STRef s (SM.SortedMap Key Worker)
  routes : STRef s (SM.SortedMap (Nat, Nat, Key) (Maybe Route))
  workers : STVec s FnGraph
  nextId : STRef s Nat
  stats : STRef s InlineStats
  optNotes : OptNoteLog s
  error : STRef s (Maybe String)

-- Only specialize a consumer when cloning cannot trigger exponential code
-- growth: single-caller functions retire their original (bounded for clean
-- pass times), while shared multi-caller consumers must be compact.
consumerFits : Demands -> FnGraph -> Bool
consumerFits demands f =
  let nodes = length f.nodes
      rgns  = length f.regions
  in if externalCalls demands f.fnName <= 1
       then nodes <= 256 && rgns <= 16
       else nodes <= 96 && rgns <= 8

producerFits : Demands -> FnGraph -> Nat -> Bool
producerFits demands f exitCount =
  let nodes = length f.nodes
      rgns  = length f.regions
  in if externalCalls demands f.fnName <= 1
       then nodes <= 192 && rgns <= 12 && exitCount <= 8
       else nodes <= 64 && rgns <= 6 && exitCount <= 4

consumer : Planner s -> Nat -> FnGraph -> Maybe Consumer
consumer st i f = do
  True <- pure (privateBoundary st.demands f.fnName && consumerFits st.demands f) | False => Nothing
  root <- fastRootRegion f
  let tracked = start 0 SM.empty root.args
  False <- pure (null tracked) | True => Nothing
  let (edges, uses) = foldl recordUses (0, tracked) f.nodes
      slots = map (slot edges uses) root.args
  True <- pure (any isJust slots) | False => Nothing
  pure (Reads i f slots)
  where
    start : Nat -> SM.SortedMap UOpId Use -> List BlockArg -> SM.SortedMap UOpId Use
    start _ table [] = table
    start k table (a :: rest) =
      let next = case argSpec a of
            (_, Unique) => table
            (TSum s, _) => SM.insert a.argId (Uses k s 0 Unused) table
            _ => table
      in start (S k) next rest

    recordUses : (Nat, SM.SortedMap UOpId Use) -> UOpNode -> (Nat, SM.SortedMap UOpId Use)
    recordUses (count, uses) nd =
      let self = maybe False (\ct => ct.callee == f.fnName) (directCall nd)
          go : Nat -> SM.SortedMap UOpId Use -> List UOpId -> SM.SortedMap UOpId Use
          go _ acc [] = acc
          go k acc (v :: vs) =
            let next = case SM.lookup v acc of
                  Nothing => acc
                  Just u => SM.insert v (observe self nd k u) acc
            in go (S k) next vs
      in (if self then S count else count, go 0 uses nd.src)

    slot : Nat -> SM.SortedMap UOpId Use -> BlockArg -> Maybe Slot
    slot count uses a = do
      u <- SM.lookup a.argId uses
      True <- pure (u.preserved == count) | False => Nothing
      Parts edges <- pure u.observation | _ => Nothing
      pure (Observed u.family a.argMode edges)

consumerAt : Planner s -> UOpNode -> ST s (Maybe Consumer)
consumerAt st n = do
  Just ct <- pure (directCall n) | _ => pure Nothing
  Just (i, f) <- pure (smLookup ct.callee st.originals) | Nothing => pure Nothing
  cached <- lookupST st.consumers i
  case cached of
    Just found => pure found
    Nothing => do
      let found = consumer st i f
      insertST st.consumers i found
      pure found

-- A singleton dispatcher projects fields at its root without a tag switch.
-- A switch with a pure entry observes only its selected arm.
-- Do not expose a captured owner to a unique call across this boundary.
observesParts : Planner s -> Slot -> Nat -> List UOpId -> (UOpNode, Nat) -> ST s Bool
observesParts st slot cid fields (site, k) = do
  Just ct <- pure (directCall site) | _ => pure False
  let name = ct.callee
  Just (i, f) <- pure (smLookup name st.originals) | Nothing => pure False
  True <- pure (privateBoundary st.demands name) | False => pure False
  Just h <- (lookupST st.heads i >>= \case
    Just h => pure (Just h)
    Nothing => do
      Just root <- pure (fastRootRegion f) | Nothing => pure Nothing
      Just sw <- pure (lookupNode root.term f.nodes) | Nothing => pure Nothing
      info <- classifyFnST f
      let h = Inspect (slotsOf root.args) info.switchInput sw.instr
      insertST st.heads i h
      pure (Just h))
    | Nothing => pure False
  Just p <- pure (slotAt k h.formals) | Nothing => pure False
  (TSum s, mode) <- pure (argSpec p) | _ => pure False
  True <- pure (s == slot.sumId && mode /= Unique) | False => pure False
  Just arm <- pure (case (h.input, h.term) of
    (TagOf j _, InstSwitch arms fall) => if j == k then Just (dispatch (cast cid) arms fall) else Nothing
    (OtherSwitch, InstTailCall _) => if slot.mode == Borrow && length f.regions == 1 then Just f.root else Nothing
    _ => Nothing) | Nothing => pure False
  Just plan <- canPeelArmST f arm p.argId s cid (Just fields) (site.op == OpCall) True
    | Nothing => pure False
  pure (null plan.substitutions || all (respectsOwners plan) plan.armNodes)
  where
    respectsOwners : PeelPlan -> UOpNode -> Bool
    respectsOwners plan n = case directCall n of
      Just ct => case smLookup ct.callee st.originals of
        Nothing => False
        Just (_, target) =>
          let exposed = \t, u => (case t of TSum _ => True; _ => slot.mode == Borrow) &&
                                   any ((== u) . fst) plan.substitutions
          in not (passesToUniqueParam exposed target.params n.src)
      _ => True

-- A borrowed field may cross the call only as plain value data, with
-- neither an owner to retain nor a mutable handle to alias.
fieldAllowed : Planner s -> OwnershipMode -> Ty -> Bool
fieldAllowed _ Owned t = not (isStrictlyLinearTy t)
fieldAllowed st Borrow t = isUnboxedScalar t && isSendTy st.env t
fieldAllowed _ Unique _ = False

-- Only a freshly produced, unshared cell can surrender its ownership.
-- The atom case has no fields, so aliases cannot hide a child owner.
openValue : Planner s -> String -> Slot -> UOpNode -> Nat -> ST s Argument
openValue st callerNm slot n uses = do
  let intact = Pass n.nodeId
      sid = slot.sumId
  Just (s, c) <- pure (matchConOrAtom n) | Nothing => pure intact
  Just ts <- pure (fieldsAt st.sums sid c) | Nothing => pure intact
  ifST (isStaticCell n || sid /= s || n.ty /= TSum sid || length n.src /= length ts) (pure intact) $
    ifST (not (uses == 1 || null ts))
      (do emitOptNoteST st.optNotes PassClosureSpec callerNm (SubjNode n.nodeId) (OptDeclined DeclClosMultiUseVal)
          pure intact) $
    ifST (not (all (fieldAllowed st slot.mode) ts))
      (do emitOptNoteST st.optNotes PassClosureSpec callerNm (SubjNode n.nodeId) (OptDeclined DeclClosFieldNotAllowed)
          pure intact) $ do
      ok <- allListST (observesParts st slot c n.src) slot.forwards
      ifST ok
        (pure (Open (FieldsOf sid c ts) n.src))
        (do emitOptNoteST st.optNotes PassClosureSpec callerNm (SubjNode n.nodeId) (OptDeclined DeclClosMultiHopForward)
            pure intact)

argument : Planner s -> String -> CallScope s -> (Maybe Slot, UOpId) -> ST s Argument
argument _ _ _ (Nothing, u) = pure (Pass u)
argument st callerNm scope (Just slot, u) = do
  Just n <- lookupST scope.nodes u | Nothing => pure (Pass u)
  uses <- readIdTableOr scope.uses u 0
  openValue st callerNm slot n uses

-- The worker set grows monotonically. A hit shares a complete ABI and
-- never appends an entry or reprocesses its body.
register : Planner s -> (Worker -> ST s (Maybe FnGraph)) -> ST s (Maybe (Worker, FnGraph))
register st build = do
  i <- readSTRef st.nextId
  let w = AtWorker i ("__idris_demand_" ++ show i)
  ifST (isJust (smLookup w.name st.originals) || not (privateBoundary st.demands w.name))
    (do writeSTRef st.error (Just ("duplicate worker " ++ w.name)); pure Nothing)
    (do Just f <- build w
          | Nothing => do writeSTRef st.error (Just ("cannot lower worker " ++ w.name)); pure Nothing
        _ <- pushSTVec st.workers f
        writeSTRef st.nextId (S i)
        pure (Just (w, f)))

request : Planner s -> Consumer -> List Argument -> ST s (Maybe Worker)
request st cal args = do
  let key = (cal.fnId, map shape args)
  known <- readSTRef st.selected
  case SM.lookup key known of
    Just w => pure (Just w)
    Nothing => do
      Just (w, _) <- register st (\w => specializeST st.sums w cal.body args)
        | Nothing => pure Nothing
      writeSTRef st.selected (SM.insert key w known)
      modifySTRef st.stats (\a => { specsCreated $= S } a)
      pure (Just w)

-- A tail call to a constructor-only function is itself a constructor exit.
-- Its formals must be forwarded exactly once, in declaration order. There
-- is no body to inline and no expression to move across the transfer.
tailResult : Planner s -> UOpNode -> Maybe UOpNode
tailResult st site = do
  InstTailCall name <- pure site.instr | _ => Nothing
  Just (_, g) <- pure (smLookup name st.originals) | Nothing => Nothing
  [r] <- pure g.regions | _ => Nothing
  [v] <- pure r.stmts | _ => Nothing
  Just ret <- pure (lookupNode r.term g.nodes) | Nothing => Nothing
  Just box <- pure (lookupNode v g.nodes) | Nothing => Nothing
  InstCon s c FreshCell <- pure box.instr | _ => Nothing
  True <- pure (privateBoundary st.demands name && r.rgnId == g.root && ret.instr == InstReturn &&
         ret.src == [v] && forwards r.args box.src site.src &&
         (not (any uniqueSumArg r.args) || (classifyFn g).isLeafTiny1Rgn)) | False => Nothing
  pure (mkStmtNode box.nodeId (TSum s) box.home site.src (InstCon s c FreshCell)).node
  where
    forwards : List BlockArg -> List UOpId -> List UOpId -> Bool
    forwards [] [] [] = True
    forwards (a :: rest) (u :: us) (_ :: actuals) =
      a.argId == u && a.argMode /= Borrow && not (isStrictlyLinearTy a.argTy) &&
      forwards rest us actuals
    forwards _ _ _ = False

producerExits : Planner s -> Slot -> FnGraph -> ST s (Maybe (List ConstructorExit))
producerExits st slot f =
  ifST (f.retTy /= TSum slot.sumId || not (privateBoundary st.demands f.fnName) ||
        maybe True (any (isStrictlyLinearTy . argTy)) f.rootArgs ||
        any (\r => not (elem r.kind [RgnFnBody, RgnSwitchArm, RgnJoin])) f.regions)
    (pure Nothing) (do
      let ends = filter (\n => n.op == OpReturn || n.op == OpTailCall) f.nodes
      -- A single exit has no choice to distribute. Keep its fields and
      -- the caller's literals in the same scope for local substitution.
      -- A shared worker here would turn known tags into opaque parameters.
      case ends of
        _ :: _ :: _ =>
          ifST (producerFits st.demands f (length ends)) (do
            scope <- indexScope f
            mapStrictST (exit scope) ends)
            (pure Nothing)
        _ => pure Nothing)
  where
    exit : CallScope s -> UOpNode -> ST s (Maybe ConstructorExit)
    exit scope ret = do
      a@(Open _ _) <- (case (ret.instr, ret.src) of
        (InstReturn, [v]) => argument st f.fnName scope (Just slot, v)
        _ => case tailResult st ret of
          Just box => openValue st f.fnName slot box 1
          Nothing => pure (Pass ret.nodeId)) | _ => pure Nothing
      pure (Just (Yields ret.nodeId a))

-- Use the consumer argument position, not a distinguished first slot.
-- No search across intervening statements is legal for a strict producer.
record Transfer where
  constructor Via
  term : UOpNode
  sourceId : Nat
  source : FnGraph
  before : Nat
  destination : Slot

findProducer : Planner s -> CallScope s -> Consumer -> UOpNode -> UOpId -> ST s (Maybe Transfer)
findProducer st scope cal site prev = do
  Just (first, name) <- singleProducer scope site prev | Nothing => pure Nothing
  Just (i, f) <- pure (smLookup name st.originals) | Nothing => pure Nothing
  Just (k, slot) <- pure (locate 0 site.src cal.slots) | _ => pure Nothing
  -- Routing exits as tail calls cannot extend a producer's borrow lifetime.
  Owned <- pure slot.mode | _ => pure Nothing
  let rest = removeAt k cal.body.params
  ifST (first.ty /= TSum slot.sumId ||
        name == cal.body.fnName || any (\(t, m) => m /= Owned || isStrictlyLinearTy t) rest)
    (pure Nothing) (pure (Just (Via first i f k slot)))
  where
    locate : Nat -> List UOpId -> List (Maybe Slot) -> Maybe (Nat, Slot)
    locate k (u :: us) (s :: ss) = if u == prev then map (k,) s else locate (S k) us ss
    locate _ _ _ = Nothing

buildRoute : Planner s -> Consumer -> List Argument -> Transfer -> ST s (Maybe Route)
buildRoute st cal args tr = do
  Just exits <- producerExits st tr.destination tr.source | Nothing => pure Nothing
  let atExit : ConstructorExit -> ST s (Maybe (ConstructorExit, Worker))
      atExit e = do
        worker <- request st cal (setNth tr.before e.result args)
        pure (map (\w => (e, w)) worker)
  let extra = removeAt tr.before args
      carry = concatMap spec (zip extra (removeAt tr.before cal.body.params))
      slot = length (actuals (take tr.before args))
  Just targets <- mapStrictST atExit exits | Nothing => pure Nothing
  Just (w, body) <- register st (\w => pure (routeExits w tr.source cal.body.retTy carry targets slot))
    | Nothing => pure Nothing
  pure (Just (Routed w (consumer st w.index body)))
  where
    spec : (Argument, (Ty, OwnershipMode)) -> List (Ty, OwnershipMode)
    spec (Pass _, t) = [t]
    spec (Open c _, _) = map (\t => (t, Owned)) c.types

fused : Planner s -> Consumer -> UOpNode -> List Argument -> Transfer -> ST s (Maybe (UOpNode, Maybe Consumer))
fused st cal site args tr = do
  let extra = removeAt tr.before args
      key = (tr.sourceId, tr.before, (cal.fnId, map shape extra))
  known <- readSTRef st.routes
  Just route <- (case SM.lookup key known of
    Just existing => pure existing
    Nothing => do
      fresh <- buildRoute st cal args tr
      writeSTRef st.routes (SM.insert key fresh known)
      pure fresh) | Nothing => pure Nothing
  modifySTRef st.stats (\a => { dispatchesFused $= S } a)
  pure (Just (retargetCall site route.target.name (tr.term.src ++ actuals extra), route.next))

-- Consume only the adjacent, single-use producers in the original region.
-- Each transfer removes one statement. Generated code is never scanned
-- for more sites and identical suffixes share the same continuation.
visit : Planner s -> String -> CallScope s -> CallEdits s -> UOpNode -> Consumer -> List UOpId -> ST s ()
visit st callerNm scope edits site cal previous = do
  whenST (length site.src == length cal.slots) (do
    args <- mapListST (argument st callerNm scope) (zip cal.slots site.src)
    let direct = whenST (any (isJust . shape) args) (do
           Just w <- request st cal args | Nothing => pure ()
           emitOptNoteST st.optNotes PassClosureSpec callerNm (SubjCallee cal.body.fnName) (OptApplied AppClosureSpecialized)
           replaceCall edits (callWorker site w args))
    case previous of
      [] => direct
      p :: rest => do
        Just tr <- findProducer st scope cal site p | Nothing => direct
        Just (fresh, next) <- fused st cal site args tr | Nothing => direct
        setBitST edits.removed p
        replaceCall edits fresh
        whenJustST next (\c => visit st callerNm scope edits fresh c rest))

planBody : Planner s -> FnGraph -> ST s FnGraph
planBody st f =
  ifST (not (any isCallNode f.nodes) || isGpuKernelFn f)
    (pure f) (do
      scope <- indexScope f
      edits <- callEdits f
      visitCalls scope f (\site, rest => do
        False <- testBitST edits.removed site.nodeId | True => pure ()
        Just cal <- consumerAt st site | Nothing => pure ()
        visit st f.fnName scope edits site cal rest)
      map (maybe f conservativeDce) (editedCalls edits f))

export
planConstructorDemandsWithNotes : OptNotesConfig -> TypeEnv -> Demands -> Either String (ConstructorPlan, List OptNote)
planConstructorDemandsWithNotes noteCfg tenv demands = runST (\s => do
  let m = demandProgram demands
      (n, originals, fixed) = inventory 0 smEmpty [] m.fns
      sums = constructorRows m.sums
      startId = nextWorkerId m.fns n
  consumers <- newSTTable {s} n
  heads <- newSTTable n
  selected <- newSTRef (the (SM.SortedMap Key Worker) SM.empty)
  routes <- newSTRef (the (SM.SortedMap (Nat, Nat, Key) (Maybe Route)) SM.empty)
  workers <- newSTVec n
  next <- newSTRef startId
  stats <- newSTRef emptyInlineStats
  noteLog <- newOptNoteLog noteCfg
  err <- newSTRef (the (Maybe String) Nothing)
  let st = Search tenv demands sums originals consumers heads selected routes workers next stats noteLog err
  bodies <- mapListST (planBody st) m.fns
  Nothing <- readSTRef err | Just msg => pure (Left msg)
  additions <- toListSTVec workers
  counts <- readSTRef stats
  notes <- readOptNotesST noteLog
  pure (Right (Planned ({ fns := bodies ++ additions } m) sums counts n fixed, notes)))
  where
    inventory : Nat -> StrMap (Nat, FnGraph) -> List Nat -> List FnGraph ->
                (Nat, StrMap (Nat, FnGraph), List Nat)
    inventory i indexed fixed [] = (i, indexed, reverse fixed)
    inventory i indexed fixed (f :: fs) =
      let keep = if privateBoundary demands f.fnName then fixed else i :: fixed
      in inventory (S i) (smInsert f.fnName (i, f) indexed) keep fs

    nextWorkerId : List FnGraph -> Nat -> Nat
    nextWorkerId [] acc = acc
    nextWorkerId (f :: fs) acc =
      let acc' = if fastHasPrefix "__idris_demand_" f.fnName
                   then case parseNatSuffix f.fnName 15 of
                     Just k => max acc (S k)
                     Nothing => acc
                   else acc
      in nextWorkerId fs acc'

export
planConstructorDemands : TypeEnv -> Demands -> Either String ConstructorPlan
planConstructorDemands tenv demands = map Builtin.fst (planConstructorDemandsWithNotes OptNotesOff tenv demands)
