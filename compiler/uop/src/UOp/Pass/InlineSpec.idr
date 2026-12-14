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
import UOp.Op
import UOp.Pass.Borrow
import UOp.Pass.Demand
import UOp.Pass.InlineClone
import UOp.Pass.InlineEnv
import UOp.Pass.InlineFuse
import UOp.Pass.InlineGraph
import UOp.Pass.InlineScore
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

-- The original prefix carries source obligations. A worker appended to
-- represent an intermediate continuation may have no caller at all.
export
data ConstructorPlan = Planned UIRModule InlineStats Nat (List Nat) DropOrder

export
plannedConstructors : ConstructorPlan -> UIRModule
plannedConstructors (Planned m _ _ _ _) = m

export
constructorStats : ConstructorPlan -> InlineStats
constructorStats (Planned _ stats _ _ _) = stats

export
originalCount : ConstructorPlan -> Nat
originalCount (Planned _ _ n _ _) = n

export
fixedFunctions : ConstructorPlan -> List Nat
fixedFunctions (Planned _ _ _ fixed _) = fixed

export
plannedDrops : ConstructorPlan -> DropOrder
plannedDrops (Planned _ _ _ _ cleanup) = cleanup

export
passesToUniqueParam : (Ty -> UOpId -> Bool) -> List (Ty, OwnershipMode) -> List UOpId -> Bool
passesToUniqueParam pick ((t, m) :: ps) (u :: us) =
  (m == Unique && pick t u) || passesToUniqueParam pick ps us
passesToUniqueParam _ _ _ = False

-- A direct dispatcher may read just the fields of its selected arm. Keep
-- those edges until a concrete constructor supplies the tag and fields.
data Observation = Unused | Parts (List UOpNode) | Intact

record Slot where
  constructor Observed
  sumId : Nat
  mode : OwnershipMode
  formal : UOpId
  forwards : List UOpNode

observe : String -> Nat -> UOpId -> Nat -> Observation -> UOpNode -> Observation
observe _ _ _ _ Intact _ = Intact
observe owner k p sid prior n =
  case n.instr of
    InstCall _ name => edge name
    InstTailCall _ name => edge name
    InstTag => if n.src == [p] then readParts else prior
    InstField s _ _ => if s == sid && n.src == [p] then readParts else other
    _ => other
  where
    readParts : Observation
    readParts = case prior of Unused => Parts []; _ => prior
    other : Observation
    other = if elem p n.src then Intact else prior
    edge : String -> Observation
    edge name =
      case filter (== p) n.src of
        [] => if name == owner then Intact else prior
        [_] => if name == owner then (if nthList k n.src == Just p then prior else Intact)
               else case prior of
                 Unused => Parts [n]
                 Parts ns => Parts (n :: ns)
                 Intact => Intact
        _ => Intact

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
  drops : SM.SortedMap Nat Bool
  cleanup : DropOrder
  sums : STTable s (List (List Ty))
  originals : SM.SortedMap String (Nat, FnGraph)
  consumers : STTable s (Maybe Consumer)
  selected : STRef s (SM.SortedMap Key Worker)
  routes : STRef s (SM.SortedMap (Nat, Nat, Key) (Maybe Route))
  workers : STVec s FnGraph
  nextId : STRef s Nat
  stats : STRef s InlineStats
  error : STRef s (Maybe String)

movable : Planner s -> Ty -> Bool
movable st t = not (isStrictlyLinearTy t || hasEffectfulDropWithMap st.env st.drops t)

consumer : Planner s -> Nat -> FnGraph -> Maybe Consumer
consumer st i f = do
  True <- pure (privateBoundary st.demands f.fnName) | False => Nothing
  root <- fastRootRegion f
  let slots = inspect 0 root.args
  True <- pure (any isJust slots) | False => Nothing
  pure (Reads i f slots)
  where
    slot : Nat -> UOpId -> (Ty, OwnershipMode) -> Maybe Slot
    slot k p (TSum sid, mode) = do
      True <- pure (mode /= Unique && movable st (TSum sid)) | False => Nothing
      Parts edges <- pure (foldl (observe f.fnName k p sid) Unused f.nodes) | _ => Nothing
      pure (Observed sid mode p edges)
    slot _ _ _ = Nothing

    inspect : Nat -> List BlockArg -> List (Maybe Slot)
    inspect k (a :: rest) = slot k a.argId (argSpec a) :: inspect (S k) rest
    inspect _ [] = []

consumerAt : Planner s -> UOpNode -> ST s (Maybe Consumer)
consumerAt st n = do
  Just name <- pure (directCallee n) | _ => pure Nothing
  Just (i, f) <- pure (SM.lookup name st.originals) | Nothing => pure Nothing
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
observesParts : Planner s -> Slot -> Nat -> List UOpId -> UOpNode -> ST s Bool
observesParts st slot cid fields site = do
  Just name <- pure (directCallee site) | _ => pure False
  Just (_, f) <- pure (SM.lookup name st.originals) | Nothing => pure False
  True <- pure (privateBoundary st.demands name) | False => pure False
  Just root <- pure (fastRootRegion f) | Nothing => pure False
  Just sw <- pure (lookupNode root.term f.nodes) | Nothing => pure False
  info <- classifyFnST f
  let k = length (takeWhile (/= slot.formal) site.src)
  Just (TSum s, mode) <- pure (map argSpec (nthList k root.args)) | _ => pure False
  True <- pure (s == slot.sumId && mode /= Unique) | False => pure False
  Just arm <- pure (case (info.switchParamIdx, sw.instr) of
    (Just i, InstSwitch arms fall) => if i == k then Just (dispatch (cast cid) arms fall) else Nothing
    (Nothing, InstTailCall _ _) => if slot.mode == Borrow && length f.regions == 1 then Just f.root else Nothing
    _ => Nothing) | Nothing => pure False
  Just plan <- canPeelArmST f arm k s cid fields (site.op == OpCall) True
    | Nothing => pure False
  pure (null plan.substitutions || all (respectsOwners plan) plan.armNodes)
  where
    respectsOwners : PeelPlan -> UOpNode -> Bool
    respectsOwners plan n = case directCallee n of
      Just nm => case SM.lookup nm st.originals of
        Nothing => False
        Just (_, target) =>
          let exposed = \t, u => (case t of TSum _ => True; _ => slot.mode == Borrow) &&
                                   any ((== u) . fst) plan.substitutions
          in not (passesToUniqueParam exposed target.params n.src)
      _ => True

-- A borrowed field may cross the call only as plain value data, with
-- neither an owner to retain nor a mutable handle to alias.
fieldAllowed : Planner s -> OwnershipMode -> Ty -> Bool
fieldAllowed st Owned t = movable st t
fieldAllowed st Borrow t = isUnboxedScalar t && isSendTyWithMap st.env SM.empty t
fieldAllowed _ Unique _ = False

-- Only a freshly produced, unshared cell can surrender its ownership.
-- The atom case has no fields, so aliases cannot hide a child owner.
openValue : Planner s -> Slot -> UOpNode -> Nat -> ST s Argument
openValue st slot n uses = do
  let intact = Pass n.nodeId
      sid = slot.sumId
  Just (s, c) <- pure (matchConOrAtom n) | Nothing => pure intact
  Just cs <- lookupST st.sums sid | Nothing => pure intact
  Just ts <- pure (nthList c cs) | Nothing => pure intact
  True <- pure (n.flags == 0 && sid == s && n.ty == TSum sid &&
                length n.src == length ts && (uses == 1 || null ts) && all (fieldAllowed st slot.mode) ts)
    | False => pure intact
  ok <- allListST (observesParts st slot c n.src) slot.forwards
  pure $ if ok then Open (FieldsOf sid c ts) n.src else intact

record Scope (0 s : Type) where
  constructor Indexed
  nodes : STTable s UOpNode
  uses : STTable s Nat

indexScope : FnGraph -> ST s (Scope s)
indexScope f = do
  ns <- loadNodeTblST f.nodes
  counts <- newSTTable (definitionCapacity f)
  forEachST f.nodes (\n => forEachST n.src (\u =>
    modifyST counts u (\old => Just (S (fromMaybe 0 old)))))
  pure (Indexed ns counts)

argument : Planner s -> Scope s -> (Maybe Slot, UOpId) -> ST s Argument
argument _ _ (Nothing, u) = pure (Pass u)
argument st scope (Just slot, u) = do
  Just n <- lookupST scope.nodes u | Nothing => pure (Pass u)
  uses <- lookupOrST scope.uses u 0
  openValue st slot n uses

-- The worker set grows monotonically. A hit shares a complete ABI and
-- never appends an entry or reprocesses its body.
register : Planner s -> (Worker -> ST s (Maybe FnGraph)) -> ST s (Maybe (Worker, FnGraph))
register st build = do
  i <- readSTRef st.nextId
  let w = AtWorker i ("__idris_demand_" ++ show i)
  ifST (isJust (SM.lookup w.name st.originals) || not (privateBoundary st.demands w.name))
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
  InstTailCall _ name <- pure site.instr | _ => Nothing
  Just (_, g) <- pure (SM.lookup name st.originals) | Nothing => Nothing
  [r] <- pure g.regions | _ => Nothing
  [v] <- pure r.stmts | _ => Nothing
  Just ret <- pure (lookupNode r.term g.nodes) | Nothing => Nothing
  Just box <- pure (lookupNode v g.nodes) | Nothing => Nothing
  InstCon _ _ 0 <- pure box.instr | _ => Nothing
  True <- pure (privateBoundary st.demands name && site.flags == 0 && ret.instr == InstReturn &&
         ret.src == [v] && box.src == r.params && length r.params == length site.src &&
         all (\(t, mode) => mode /= Borrow && movable st t) g.params &&
         (not (hasUniqueSumParam g.params) || (classifyFn g).isLeafTiny1Rgn)) | False => Nothing
  pure ({ src := site.src } box)

producerExits : Planner s -> Slot -> FnGraph -> ST s (Maybe (List ConstructorExit))
producerExits st slot f =
  ifST (f.retTy /= TSum slot.sumId || not (privateBoundary st.demands f.fnName) ||
        not (all (movable st . fst) f.params) ||
        any (\r => not (elem r.kind [RgnFnBody, RgnSwitchArm, RgnJoin])) f.regions)
    (pure Nothing) (do
      let ends = filter (\n => n.op == OpReturn || n.op == OpTailCall) f.nodes
      -- A single exit has no choice to distribute. Keep its fields and
      -- the caller's literals in the same scope for local substitution.
      -- A shared worker here would turn known tags into opaque parameters.
      case ends of
        _ :: _ :: _ => do
          scope <- indexScope f
          mapStrictST (exit scope) ends
        _ => pure Nothing)
  where
    exit : Scope s -> UOpNode -> ST s (Maybe ConstructorExit)
    exit scope ret = do
      a@(Open _ _) <- (case (ret.instr, ret.src) of
        (InstReturn, [v]) => argument st scope (Just slot, v)
        _ => case tailResult st ret of
          Just box => openValue st slot box 1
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

findProducer : Planner s -> Scope s -> Consumer -> UOpNode -> UOpId -> ST s (Maybe Transfer)
findProducer st scope cal site prev = do
  SilentDrops <- pure st.cleanup | ObservableDrops => pure Nothing
  Just first <- lookupST scope.nodes prev | Nothing => pure Nothing
  InstCall _ name <- pure first.instr | _ => pure Nothing
  Just (i, f) <- pure (SM.lookup name st.originals) | Nothing => pure Nothing
  Just 1 <- lookupST scope.uses prev | _ => pure Nothing
  let k = length (takeWhile (/= prev) site.src)
  Just (Just slot) <- pure (nthList k cal.slots) | _ => pure Nothing
  -- Routing exits as tail calls cannot extend a producer's borrow lifetime.
  Owned <- pure slot.mode | _ => pure Nothing
  let rest = removeAt k cal.body.params
  ifST (first.flags /= 0 || first.home /= site.home || first.ty /= TSum slot.sumId ||
        name == cal.body.fnName || not (all (\(t, m) => m == Owned && movable st t) rest))
    (pure Nothing) (pure (Just (Via first i f k slot)))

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
  pure (Just (retargetCall site route.target.index route.target.name (tr.term.src ++ actuals extra), route.next))

record Edits (0 s : Type) where
  constructor Revisions
  changes : STTable s UOpNode
  removed : STBitSet s
  changed : STRef s Bool

-- Consume only the adjacent, single-use producers in the original region.
-- Each transfer removes one statement. Generated code is never scanned
-- for more sites and identical suffixes share the same continuation.
visit : Planner s -> Scope s -> Edits s -> UOpNode -> Consumer -> List UOpId -> ST s ()
visit st scope edits site cal previous = do
  whenST (length site.src == length cal.slots) (do
    let u = site.nodeId
    args <- mapListST (argument st scope) (zip cal.slots site.src)
    let direct = whenST (any (isJust . shape) args) (do
           Just w <- request st cal args | Nothing => pure ()
           insertST edits.changes u (directCall site w args)
           writeSTRef edits.changed True)
    case previous of
      [] => direct
      p :: rest => do
        Just tr <- findProducer st scope cal site p | Nothing => direct
        Just (fresh, next) <- fused st cal site args tr | Nothing => direct
        setBitST edits.removed p
        insertST edits.changes u fresh
        writeSTRef edits.changed True
        whenJustST next (\c => visit st scope edits fresh c rest))

planBody : Planner s -> FnGraph -> ST s FnGraph
planBody st f =
  ifST (not (any isCallNode f.nodes) || isGpuKernelFn f)
    (pure f) (do
      scope <- indexScope f
      let cap = definitionCapacity f
      changes <- newSTTable cap
      removed <- newSTBitSet cap
      changed <- newSTRef False
      let edits = Revisions changes removed changed
      forEachST f.regions (\r => scan scope edits (r.term :: reverse r.stmts))
      touched <- readSTRef changed
      ifST touched (do
        let keep = \u => map not (testBitST removed u)
        ns <- mapListST (\n => do
          live <- keep n.nodeId
          ifST live (lookupOrST changes n.nodeId n)
                    (pure (mkUnitTombstoneNode n.nodeId n.home))) f.nodes
        rs <- mapListST (\r => do
          stmts <- filterListST keep r.stmts
          pure (retainBindings r stmts)) f.regions
        pure (conservativeDce ({ nodes := ns, regions := rs } f))) (pure f))
  where
    scan : Scope s -> Edits s -> List UOpId -> ST s ()
    scan _ _ [] = pure ()
    scan scope edits (u :: rest) = do
      gone <- testBitST edits.removed u
      unlessST gone (do
        Just site <- lookupST scope.nodes u | Nothing => pure ()
        Just cal <- consumerAt st site | Nothing => pure ()
        visit st scope edits site cal rest)
      scan scope edits rest

export
planConstructorDemands : TypeEnv -> Demands -> Either String ConstructorPlan
planConstructorDemands tenv demands = runST (\s => do
  let m = demandProgram demands
      n = length m.fns
      numbered = number 0 m.fns
      originals = SM.fromList numbered
      fixed = mapMaybe (\(name, (i, _)) =>
        if privateBoundary demands name then Nothing else Just i) numbered
  sums <- buildSumCtorsTblST {s} m.sums
  consumers <- newSTTable n
  selected <- newSTRef (the (SM.SortedMap Key Worker) SM.empty)
  routes <- newSTRef (the (SM.SortedMap (Nat, Nat, Key) (Maybe Route)) SM.empty)
  workers <- newSTVec n
  next <- newSTRef n
  stats <- newSTRef emptyInlineStats
  err <- newSTRef (the (Maybe String) Nothing)
  let drops = computeDropMap tenv
      st = Search tenv demands drops (dropOrder tenv drops m) sums originals consumers selected routes workers next stats err
  bodies <- mapListST (planBody st) m.fns
  Nothing <- readSTRef err | Just msg => pure (Left msg)
  additions <- toListSTVec workers
  counts <- readSTRef stats
  pure (Right (Planned ({ fns := bodies ++ additions } m) counts n fixed st.cleanup)))
  where
    number : Nat -> List FnGraph -> List (String, (Nat, FnGraph))
    number _ [] = []
    number i (f :: fs) = (f.fnName, (i, f)) :: number (S i) fs
