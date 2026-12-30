-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Recognize constructor observers, interpret recursive producers in their
||| observer algebra, and search adjacent producer/fold calls for shared workers.
module UOp.Pass.Fold.Plan

import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.SortedSet as SS
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Carrier
import UOp.Pass.Graph
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Pass.Tail
import UOp.Props
import UOp.Typed
import UOp.Types

%hide Linear.ST.(>>)
%default total

-- 1. Observer DAG recognition

-- A recursive observation names the consumer of that child. Its sum
-- can differ from the enclosing sum, even within one recursive family.
public export
record Child where
  constructor Inspect
  value : UOpId
  position : Nat
  observer : FnId
  domain : Nat

public export
record Equation where
  constructor Observe
  payloads : List (UOpId, Nat)
  children : List Child
  code : List UOpNode
  returned : UOpId

export
record FoldSpec where
  constructor FoldBy
  sid : Nat
  result : Ty
  rules : Slots Equation
  basis : Maybe (AccumOp, ConstVal)

-- Only bound scalar values are ready. A recursive result replaces a
-- field at the observing call. The field itself is not a scalar.
record Cursor where
  constructor Reading
  ready : SM.SortedMap UOpId ()
  fields : List (UOpId, Nat)
  calls : List Child
  rev : List UOpNode

-- Retain exact operand order and widths. A proof of definedness local
-- to the consumer (for example a divisor guard) would have to move too.
plain : Ty -> Bool
plain t = t == TBig || (isUnboxedScalar t && not (isStrictlyLinearTy t))

movable : UOpNode -> Bool
movable n = plain n.ty && case n.instr of
  InstConst _ => True
  InstAlu op => not (aluRequiresNonZero op)
  InstCast op => not (castNeedsGuard op n.ty) && floatingRecipe n
  InstWhere => floatingRecipe n
  _ => False

observeArm : FnGraph -> (UOpId -> Maybe UOpNode) -> Nat -> Maybe (Nat, Slots Ty) ->
             UOpId -> RegionNode -> Maybe Equation
observeArm g fetch sid owner arg arm = do
  guard (arm.kind == RgnSwitchArm && null arm.args && null arm.decls && arm.parent == Just g.root)
  state <- foldlM statement (Reading SM.empty [] [] []) arm.stmts
  end <- fetch arm.term
  [v] <- pure end.src | _ => Nothing
  (out, final) <- case end.instr of
    InstReturn => map (MkPair v) (need state [v])
    InstTailCall fn => map (MkPair end.nodeId) (recur state fn end.nodeId v)
    _ => Nothing
  pure (Observe final.fields final.calls (reverse final.rev) out)
  where
    project : UOpNode -> Maybe (Nat, Ty)
    project n = do
      (cid, types) <- owner
      InstField s c i <- pure n.instr | _ => Nothing
      guard (s == sid && c == cid && n.src == [arg] && n.home == arm.rgnId)
      ty <- slotAt i types
      guard (ty == n.ty)
      pure (i, ty)

    recur : Cursor -> FnId -> UOpId -> UOpId -> Maybe Cursor
    recur state fn u v = do
      (i, TSum t) <- fetch v >>= project | _ => Nothing
      pure ({ready $= SM.insert u (), calls $= (Inspect u i fn t ::)} state)

    recordValue : UOpNode -> Cursor -> Either () Cursor
    recordValue n st =
      if movable n
        then Right ({ready $= SM.insert n.nodeId (), rev $= (n ::)} st)
        else Left ()

    need : Cursor -> List UOpId -> Maybe Cursor
    need st xs = either (const Nothing) Just $
      foldRecipes g.nodes fetch (\s, u => isJust (SM.lookup u s.ready)) (const ()) recordValue xs st

    statement : Cursor -> UOpId -> Maybe Cursor
    statement st u = do
      n <- fetch u
      case (n.instr, n.src) of
        (InstField {}, _) => do
          (i, t) <- project n
          pure (if plain t then {ready $= SM.insert u (), fields $= ((u,i) ::)} st else st)
        (InstCall fn, [v]) => do
          guard (n.ty == g.retTy)
          recur st fn u v
        (InstExtCall _, _) => do
          guard (isJust (classifyAccumComb n g.retTy))
          before <- need st n.src
          pure ({ready $= SM.insert u (), rev $= (n ::)} before)
        _ => Nothing

-- The seed is only an invitation to close a loop. The loop construction
-- checks every actual terminal and recurrence against it.
export
recognizeFold : SM.SortedMap Nat SumMeta -> FnGraph -> Maybe FoldSpec
recognizeFold sums g = do
  root <- fastRootRegion g
  [MkBlockArg x (TSum sid) Owned] <- pure root.args | _ => Nothing
  [tag] <- pure root.stmts | _ => Nothing
  guard (plain g.retTy && null root.decls)
  t <- find (\n => n.nodeId == tag) g.nodes
  guard (t.instr == InstTag && t.src == [x])
  sw <- find (\n => n.nodeId == root.term) g.nodes
  InstSwitch arms fallback <- pure sw.instr | _ => Nothing
  guard (sw.src == [tag])
  meta <- SM.lookup sid sums
  let nodes = SM.fromList (map (\n => (n.nodeId, n)) g.nodes)
      regions = SM.fromList (map (\r => (r.rgnId, r)) g.regions)
      -- The first occurrence is the dispatch edge for each label.
      entries = SM.fromList (reverse arms)
      fetch = SM.lookup' nodes
      route : Nat -> List Ty -> (RegionId, Maybe (Nat, List Ty))
      route cid fields = (fromMaybe fallback (SM.lookup (cast cid) entries), Just (cid, fields))
      routes = zipWith route [0 .. length meta.ctors] meta.ctors
      -- Only a single incoming constructor can justify a field projection.
      owners = SM.fromListWith (\_, _ => Nothing) routes
      one : (RegionId, Maybe (Nat, List Ty)) -> Maybe (RegionId, Equation)
      one (r, owner) = do
        arm <- SM.lookup r regions
        map (MkPair r) (observeArm g fetch sid (map (mapSnd slotsOf) owner) x arm)
  table <- SM.fromList <$> traverse one (SM.toList owners)
  rules <- traverse (\(r, _) => SM.lookup r table) routes
  let hint = do op <- head' (mapMaybe (\n => classifyAccumComb n g.retTy) g.nodes)
                seed <- head' (mapMaybe (\a => fetch a.returned >>= literal) rules)
                pure (op, seed)
  pure (FoldBy sid g.retTy (slotsOf rules) hint)
  where
    literal : UOpNode -> Maybe ConstVal
    literal n = case n.instr of InstConst k => Just k; _ => Nothing

-- 2. Producer interpretation in the observer's algebra

-- Bind the observer's formal values once at the actual constructor.
-- Only payloads are roots of the producer's scalar demand.
data Occurrence = BoundAt Equation (List UOpId) (SM.SortedMap UOpId UOpId)

-- A scalar observer may retain recursion. A closed loop also discharges
-- the continuation, so frame planning must preserve that stronger result.
public export
data FoldForm = ScalarWorker | ClosedLoop

-- Follow the actual return values into their producers. One definition
-- can feed many fields. It is evaluated once, and every consuming slot
-- keeps its own operand. A different observation of the same value
-- needs a product result and cannot overwrite this assignment.
record Frontier where
  constructor Visit
  work : List (UOpId, FnId)
  seen : SM.SortedMap UOpId FnId
  cells : SM.SortedMap UOpId Occurrence
  links : List (UOpId, (FnId, FnId))
  discarded : List UOpId

requireAt : Frontier -> UOpId -> FnId -> Maybe Frontier
requireAt st u fn = case SM.lookup u st.seen of
  Just prior => if prior == fn then Just st else Nothing
  Nothing => Just ({work $= ((u, fn) ::), seen $= SM.insert u fn} st)

record ReadingSlice where
  constructor ReadWith
  spec : FoldSpec
  cells : SM.SortedMap UOpId Occurrence
  links : List (UOpId, (FnId, FnId))

projected : SM.SortedMap FnId FoldSpec -> FnId -> FnGraph -> Maybe ReadingSlice
projected folds observer g = do
  spec <- SM.lookup observer folds
  _ <- guard (g.retTy == TSum spec.sid && all localRegion g.regions)
  first <- foldlM seed (Visit [] SM.empty SM.empty [] []) g.nodes
  _ <- guard (not (null first.work))
  let defs = SM.fromList (map (\n => (n.nodeId, n)) g.nodes)
      scheduled = foldl (\acc, r => foldl (flip SS.insert) acc r.stmts) SS.empty g.regions
  done <- drain defs scheduled spec.result g.nodes first
  _ <- guard (all (legal done) g.nodes)
  -- All discarded operands belong to this graph. Share one dependency walk.
  _ <- guard (fst (allFloatingDroppable (S (length g.nodes)) defs scheduled SM.empty done.discarded))
  pure (ReadWith spec done.cells (reverse done.links))
  where
    localRegion : RegionNode -> Bool
    localRegion r = null r.decls && (r.kind == RgnFnBody || (r.kind == RgnSwitchArm && null r.args))

    mutual
      allFloatingDroppable : Nat -> SM.SortedMap UOpId UOpNode -> SS.SortedSet UOpId ->
                             SM.SortedMap UOpId Bool -> List UOpId -> (Bool, SM.SortedMap UOpId Bool)
      allFloatingDroppable _ _ _ memo [] = (True, memo)
      allFloatingDroppable k defs scheduled memo (v :: vs) =
        let (ok, memo1) = floatingDroppable k defs scheduled memo v
        in if ok then allFloatingDroppable k defs scheduled memo1 vs else (False, memo1)

      floatingDroppable : Nat -> SM.SortedMap UOpId UOpNode -> SS.SortedSet UOpId ->
                          SM.SortedMap UOpId Bool -> UOpId -> (Bool, SM.SortedMap UOpId Bool)
      floatingDroppable Z _ _ memo _ = (False, memo)
      floatingDroppable (S k) defs scheduled memo u = case SM.lookup u memo of
        Just ok => (ok, memo)
        Nothing => if SS.contains u scheduled
          then (True, SM.insert u True memo)
          else case SM.lookup u defs of
            Nothing => (True, SM.insert u True memo)
            Just d => if not (floatingRecipe d && nodeDroppable d)
              then (False, SM.insert u False memo)
              else let (ok, memo1) = allFloatingDroppable k defs scheduled memo d.src
                   in (ok, SM.insert u ok memo1)

    seed : Frontier -> UOpNode -> Maybe Frontier
    seed st n = case (n.instr, n.src) of
      (InstReturn, [v]) => requireAt st v observer
      (InstTailCall _, _) => requireAt st n.nodeId observer
      _ => Just st

    enter : Ty -> Slots UOpId -> (Frontier, SM.SortedMap UOpId UOpId) ->
            Child -> Maybe (Frontier, SM.SortedMap UOpId UOpId)
    enter result xs (st, names) child = do
      f <- SM.lookup child.observer folds
      _ <- guard (f.sid == child.domain && f.result == result)
      v <- slotAt child.position xs
      next <- requireAt st v child.observer
      pure (next, SM.insert child.value v names)

    visit : SM.SortedMap UOpId UOpNode -> SS.SortedSet UOpId -> Ty -> Frontier -> FnId -> UOpNode -> Maybe Frontier
    visit defs scheduled result st name n = do
      f <- SM.lookup name folds
      let link = \callee => Just ({links $= ((n.nodeId, (callee, name)) ::)} st)
          observe = \s, c => do
            _ <- guard (s == f.sid)
            -- Reject erasing constructors containing strictly-linear fields (Bug #12a).
            _ <- guard (all (\u => maybe True (\d => not (isStrictlyLinearTy d.ty)) (SM.lookup u defs)) n.src)
            arm <- slotAt c f.rules
            _ <- guard (n.op /= OpConst || all floatingRecipe arm.code)
            let actual = slotsOf n.src
            fields <- traverse (\(u, i) => map (u,) (slotAt i actual)) arm.payloads
            -- Any unobserved field must be scheduled or transitively droppable (Q7).
            let observedIdxs = map snd arm.payloads ++ map (.position) arm.children
                unobserved = mapMaybe (\(i, u) => if elem i observedIdxs then Nothing else Just u)
                                      (zip [0 .. length n.src] n.src)
            (next, names) <- foldlM (enter result actual) (st, SM.fromList fields) arm.children
            pure ({cells $= SM.insert n.nodeId (BoundAt arm (map snd fields) names),
                   discarded $= (unobserved ++)} next)
      case n.instr of
        InstCall to => link to
        InstTailCall to => link to
        InstConst (CAtom s c) => observe s c
        InstCon s c FreshCell => observe s c
        _ => Nothing

    drain : SM.SortedMap UOpId UOpNode -> SS.SortedSet UOpId -> Ty -> List UOpNode -> Frontier -> Maybe Frontier
    drain defs scheduled t fuel st = case st.work of
      [] => Just st
      (v, name) :: pending => case fuel of
        [] => Nothing
        _ :: rest => do
          n <- SM.lookup v defs
          next <- visit defs scheduled t ({work := pending} st) name n
          drain defs scheduled t rest next

    legal : Frontier -> UOpNode -> Bool
    legal st n =
      let changed = \u => isJust (SM.lookup u st.seen) in
      case (n.instr, n.src) of
        (InstReturn, [v]) => changed v
        _ => case SM.lookup n.nodeId st.cells of
          Nothing => not (any changed n.src)
          Just (BoundAt _ fields _) => not (any changed fields)

record Output where
  constructor Projected
  fresh : Bound Definitions
  rev : List UOpNode
  sites : SM.SortedMap UOpId (List UOpId)
  aliases : SM.SortedMap UOpId UOpId

-- Instantiate the observer DAG once at this occurrence. A direct field
-- return contributes only a substitution. All scheduled operations take
-- the constructor's place in its region, including exact big arithmetic.
instantiate : UOpNode -> Occurrence -> Output -> Maybe Output
instantiate site (BoundAt arm _ inputs) out = do
  (names, built, stmts) <- foldlM copy (inputs, out, []) arm.code
  value <- SM.lookup arm.returned names
  let refs = if value == site.nodeId then built.aliases else SM.insert site.nodeId value built.aliases
  pure ({sites $= SM.insert site.nodeId (reverse stmts), aliases := refs} built)
  where
    copy : (SM.SortedMap UOpId UOpId, Output, List UOpId) -> UOpNode ->
           Maybe (SM.SortedMap UOpId UOpId, Output, List UOpId)
    copy (names, work, ss) n = do
      src <- remapSrcM (\v => SM.lookup v names) n.src
      let final = n.nodeId == arm.returned
          (u, fresh) = if final then (site.nodeId, work.fresh) else allot work.fresh
          next = relabelNode u site.home n src
          more = if opRole n.op == RoleStmt then u :: ss else ss
      pure (SM.insert n.nodeId u names, {fresh := fresh, rev $= (next ::)} work, more)

-- Close each identity path once using the single cycle-detecting resolver.
finish : FnGraph -> Output -> Maybe FnGraph
finish g out = runST (\s => do
  subst <- newSTNatMap {s} out.fresh
  vis <- newSTBitSet {s} out.fresh
  forEachST (SM.toList out.aliases) (\(k, v) => insertNatMap subst k v)
  let remapOne : UOpNode -> ST s (Maybe UOpNode)
      remapOne n = do
        Right ss <- resolveRemapCapST out.fresh subst vis (const (pure True)) n.src
          | Left _ => pure Nothing
        pure (Just (withNodeSrc n ss))
  Just ns <- mapStrictST remapOne (reverse out.rev) | Nothing => pure Nothing
  rs <- mapListST (expandStmtsST (\u => pure (fromMaybe [u] (SM.lookup u out.sites)))) g.regions
  pure (Just ({nodes := ns, regions := rs} g)))

closed : FnId -> UOpNode -> Bool
closed fn n = case n.instr of
  InstCon _ _ form => holeMask form == 0
  InstCall self => self == fn
  InstAlu op => elem op [AluAdd, AluSub, AluMul, AluAnd, AluOr, AluXor,
                         AluEq, AluNe, AluSLt, AluSLe, AluULt, AluULe]
  _ => elem n.op [OpConst, OpReturn, OpSwitch]

summarizeProducer : FnGraph -> FnId -> String -> ReadingSlice ->
                    SM.SortedMap (FnId, FnId) (FnId, String) -> Maybe (FnGraph, Ty, FoldForm)
summarizeProducer g fn name (ReadWith spec bodies links) workers = do
  root <- fastRootRegion g
  routes <- traverse (\(u, key) => map ((u,) . fst) (SM.lookup key workers)) links
  let targets = SM.fromList routes
      calls = filter (\n => n.op == OpCall) g.nodes
      whole = spec.result /= TBig && all (scalar . argSpec) root.args &&
              all (closed g.fnId) g.nodes &&
              all (\n => SM.lookup n.nodeId targets == Just fn) calls
      start = Projected (definitionCapacity g) [] SM.empty SM.empty
  out <- foldlM (lower bodies targets) start g.nodes
  worker <- finish ({fnId := fn, fnName := name, retTy := spec.result} g) out
  -- Only close fold into a loop when `whole == True` (prevents effect reordering, Bug #12b).
  case (if whole then spec.basis else Nothing) >>= (\(op, seed) => closeFold op seed worker) of
    Just (LoweredFold loop _ _) => pure (loop, spec.result, if isClosedLoop loop then ClosedLoop else ScalarWorker)
    Nothing => pure (normalizeDenseIds worker, spec.result, ScalarWorker)
  where
    scalar : (Ty, OwnershipMode) -> Bool
    scalar (TInt _ _, Owned) = True
    scalar (TBool, Owned) = True
    scalar _ = False

    lower : SM.SortedMap UOpId Occurrence -> SM.SortedMap UOpId FnId -> Output -> UOpNode -> Maybe Output
    lower bodies targets out n =
      let emit = \node => Just ({rev $= (node ::)} out) in
      case SM.lookup n.nodeId bodies of
        Just arm => instantiate n arm out
        Nothing => case SM.lookup n.nodeId targets of
          Nothing => emit n
          Just dest => case n.instr of
            InstCall _ => if isJust (SM.lookup n.nodeId out.aliases) then Just out else
              emit (mkStmtNode n.nodeId spec.result n.home n.src (InstCall dest) {result = Refl}).node
            InstTailCall _ => emit (mkTermNode n.nodeId n.home n.src (InstTailCall dest)).node
            _ => Nothing

-- 3. Demand-driven worker synthesis across adjacent producer/fold calls

PairKey : Type
PairKey = (FnId, FnId)

-- A relay changes the worker key, never the identity of the call retired.
record Request where
  constructor Fuse
  key : PairKey
  args : List UOpId
  create : UOpId
  original : FnId
  observe : UOpNode

record Sources where
  constructor SourceGraph
  defs : SM.SortedMap FnId FnGraph
  folds : SM.SortedMap FnId FoldSpec
  scope : Demands
  pairs : Nat

-- A pure argument permutation may expose the recursive producer through
-- an ordinary wrapper. Restrict copying and discarding to unboxed values.
relay : Sources -> FnGraph -> List UOpId -> Maybe (FnGraph, List UOpId)
relay sources f args = do
  [root] <- pure f.regions | _ => Nothing
  guard (null root.stmts && all (\(t, m) => isUnboxedScalar t && not (isStrictlyLinearTy t) && m /= Unique) f.params)
  t <- find (\n => n.nodeId == root.term) f.nodes
  InstTailCall target <- pure t.instr | _ => Nothing
  g <- SM.lookup target sources.defs
  let inputs = SM.fromList (zip root.params args)
  actual <- traverse (\u => SM.lookup u inputs) t.src
  pure (g, actual)

-- Discover adjacent sites on the spine, then allocate workers in the
-- original node order. Most bodies have no call to a candidate observer.
requests : Sources -> FnGraph -> List Request
requests sources g = if isGpuKernelFn g then [] else case mapMaybe reader g.nodes of
  [] => []
  observers => runST (\s => do
    scope <- indexScope {s} g
    adjacent <- newSTBitSet (definitionCapacity g)
    _ <- visitCalls scope g (\n, rest => case (n.src, rest) of
      ([u], v :: _) => whenST (u == v) (setBitST adjacent n.nodeId)
      _ => pure ())
    sites <- mapListST (\(n, u, name, spec) => do
      True <- testBitST adjacent n.nodeId | False => pure Nothing
      Just (make, producer) <- singleProducer scope n u | Nothing => pure Nothing
      pure (site n name spec make producer)) observers
    pure (mapMaybe id sites))
  where
    reader : UOpNode -> Maybe (UOpNode, UOpId, FnId, FoldSpec)
    reader read = do
      ct <- directCall read
      let observer = ct.callee
      [u] <- pure read.src | _ => Nothing
      spec <- SM.lookup observer sources.folds
      pure (read, u, observer, spec)

    site : UOpNode -> FnId -> FoldSpec -> UOpNode -> FnId -> Maybe Request
    site read observer spec make producer = do
      guard (make.ty == TSum spec.sid && privateBoundary sources.scope producer)
      f <- SM.lookup producer sources.defs
      let (body, args) = fromMaybe (f, make.src) (relay sources f make.src)
      guard (body.retTy == make.ty)
      pure (Fuse (body.fnId, observer) args make.nodeId producer read)

record Plan where
  constructor Workers
  next : Nat
  end : Bound Functions
  labels : SS.SortedSet String
  workers : SM.SortedMap PairKey (FnId, String)
  failed : SS.SortedSet PairKey
  generated : List FnGraph
  projected : SM.SortedMap FnId (Maybe (Ty, FoldForm))

Pending : Type
Pending = (Plan, List (PairKey, FnId, String))

-- Reserve the actual result before following children. Back edges
-- reach that same reservation, including between distinct sum types.
-- A failed family leaves no partially rewritten body in the next plan.
reserve : Pending -> PairKey -> Maybe (FnId, Pending)
reserve pending@(plan, todo) key = case SM.lookup key plan.workers of
  Just (fn, _) => Just (fn, pending)
  Nothing => do
    guard (not (SS.contains key plan.failed))
    let name = "__idris_fold_" ++ show plan.next
        (fn, end) = allot plan.end
    guard (not (SS.contains name plan.labels))
    let next = {next $= S, end := end, workers $= SM.insert key (fn, name)} plan
    pure (fn, next, (key, fn, name) :: todo)

-- Each visit charges one distinct element of the original product
-- space. Only demanded pairs acquire storage or generate code.
family : Sources -> Nat -> Pending -> Maybe Plan
family _ _ (plan, []) = Just plan
family _ Z (_, _ :: _) = Nothing
family sources (S fuel) (plan, ((producer, consumer), fn, name) :: rest) = do
  g <- SM.lookup producer sources.defs
  guard (privateBoundary sources.scope producer && not (isGpuKernelFn g) &&
         all (\(ty, mode) => mode == Owned && not (isStrictlyLinearTy ty)) g.params)
  slice <- projected sources.folds consumer g
  (next, todo) <- foldlM (\q, k => map snd (reserve q k)) (plan, rest) (map snd slice.links)
  (body, law) <- summarizeProducer g fn name slice next.workers
  let old = SM.insert producer Nothing (SM.insert consumer Nothing next.projected)
      laws = SM.insert fn (Just law) old
  family sources fuel (({generated $= (body ::), projected := laws} next), todo)

select : Sources -> PairKey -> Plan -> Either Plan (Plan, FnId)
select sources key plan = maybe (Left ({failed $= SS.insert key} plan)) Right $ do
  (fn, pending) <- reserve (plan, []) key
  next <- family sources sources.pairs pending
  pure (next, fn)

apply : Sources -> STFnArena s -> STSet UOpId s -> STRef s Bool -> Plan -> Request -> ST s Plan
apply sources arena removed dirty plan req = do
  let Right (next, w) = select sources req.key plan | Left next => pure next
  setBitST removed req.create
  putNodeST arena (retargetCall req.observe w req.args)
  writeSTRef dirty True
  pure ({ projected $= SM.insert req.original Nothing } next)

public export
data FoldRewriteRel : (0 beforeFns, afterBodies : List FnGraph) ->
                      (0 callerRel : List (FnGraph, FnGraph)) ->
                      (0 rewrittenIds : List FnId) -> Type where
  FRNil     : FoldRewriteRel [] [] [] []
  FRKeep    : (0 g : FnGraph) ->
              FoldRewriteRel bs as rel rids ->
              FoldRewriteRel (g :: bs) (g :: as) rel rids
  FRRewrite : (0 beforeFn, afterFn : FnGraph) ->
              (0 sameId : afterFn.fnId = beforeFn.fnId) ->
              FoldRewriteRel bs as rel rids ->
              FoldRewriteRel (beforeFn :: bs) (afterFn :: as) ((beforeFn, afterFn) :: rel) (beforeFn.fnId :: rids)

appendDeltaGen : DeltaRow xs ys -> (gen : List FnGraph) -> DeltaRow xs (ys ++ gen)
appendDeltaGen DeltaNil _ = DeltaAdd
appendDeltaGen (DeltaKeep rest) gen = DeltaKeep (appendDeltaGen rest gen)
appendDeltaGen (DeltaReplace rest) gen = DeltaReplace (appendDeltaGen rest gen)
appendDeltaGen (DeltaDrop rest) gen = DeltaDrop (appendDeltaGen rest gen)
appendDeltaGen DeltaAdd _ = DeltaAdd

public export
record FoldSynthesis (0 before : UIRModule) where
  constructor MkFoldSynthesis
  afterMod     : UIRModule
  observed     : List (FnGraph, Ty, FoldForm)
  retiredIds   : List FnId
  rewrittenIds : List FnId
  delta        : DeltaRow before.fns afterMod.fns
  0 preBodies  : List FnGraph
  0 generated  : List FnGraph
  0 callerRel  : List (FnGraph, FnGraph)
  0 rewriteRel : FoldRewriteRel before.fns preBodies callerRel rewrittenIds
  0 retirePart : FnPartition (preBodies ++ generated) afterMod.fns retiredIds
  0 sameRoots  : afterMod.roots = before.roots
  0 sameSums   : afterMod.sums = before.sums

record FoldWalkOut (0 rem : List FnGraph) where
  constructor MkFoldWalkOut
  plan         : Maybe Plan
  bodies       : List FnGraph
  rewrittenIds : List FnId
  delta        : DeltaRow rem bodies
  0 callerRel  : List (FnGraph, FnGraph)
  0 rel        : FoldRewriteRel rem bodies callerRel rewrittenIds

-- The verified frame plan retains both the public and internal entry.
-- No preliminary SCC walk is needed to predict their physical names.
rewriteOneCaller : Sources -> Lazy Plan -> Maybe Plan -> (g : FnGraph) ->
                   (Maybe Plan, Maybe (after : FnGraph ** after.fnId = g.fnId))
rewriteOneCaller sources initial prev g = case requests sources g of
  [] => (prev, Nothing)
  sites => runST (\s => do
    arena <- loadFnArenaST {s} g
    removed <- newSTBitSet (definitionCapacity g)
    dirty <- newSTRef False
    p <- foldListST (apply sources arena removed dirty) (fromMaybe initial prev) sites
    ifST !(readSTRef dirty)
      (do after <- compactFnArenaST arena removed
          case decEq after.fnId g.fnId of
            Yes sameId => pure (Just p, Just (after ** sameId))
            No _       => pure (Just p, Nothing))
      (pure (Just p, Nothing)))

walkFoldCallers : Sources -> Lazy Plan -> Maybe Plan -> (rem : List FnGraph) -> FoldWalkOut rem
walkFoldCallers _ _ prev [] = MkFoldWalkOut prev [] [] DeltaNil [] FRNil
walkFoldCallers sources initial prev (g :: gs) =
  case rewriteOneCaller sources initial prev g of
    (nextPlan, Nothing) =>
      let MkFoldWalkOut pOut bs rids delta cRel rel = walkFoldCallers sources initial nextPlan gs
      in MkFoldWalkOut pOut (g :: bs) rids (DeltaKeep delta) cRel (FRKeep g rel)
    (nextPlan, Just (after ** sameId)) =>
      let MkFoldWalkOut pOut bs rids delta cRel rel = walkFoldCallers sources initial nextPlan gs
      in MkFoldWalkOut pOut (after :: bs) (g.fnId :: rids) (DeltaReplace delta)
                       ((g, after) :: cRel) (FRRewrite g after sameId rel)

buildFolds : (demands : Demands) -> (m : UIRModule) -> Maybe (FoldSynthesis m)
buildFolds demands m = do
  let sums = foldl (\ix, (sid, cs) => SM.insert sid (MkSumMeta sid cs False) ix) SM.empty m.sums
      folds = SM.fromList (mapMaybe (\g => do
        spec <- recognizeFold sums g
        guard (privateBoundary demands g.fnId)
        pure (g.fnId, spec)) m.fns)
  guard (not (null folds))
  let count = length m.fns
      sources = SourceGraph (SM.fromList (map (\f => (f.fnId, f)) m.fns)) folds demands
                            (count * length (SM.toList folds))
      start = delay (Workers count m.nextFn (moduleLabels m) SM.empty SS.empty [] SM.empty)
  MkFoldWalkOut (Just plan) preBodies rewrittenIds preDelta callerRel rewriteRel <-
    pure (walkFoldCallers sources start Nothing m.fns)
    | _ => Nothing
  guard (not (null plan.generated))
  let gen = reverse plan.generated
      part = retireDetachedPartitionWith (privateBoundary demands) (\fn => isJust (SM.lookup fn plan.projected))
               (MkUIRModule m.roots plan.end m.sums m.closures (preBodies ++ gen))
      fullDelta = composeDelta (appendDeltaGen preDelta gen) part.delta
      obligation = \f => do
        Just (ty, form) <- SM.lookup f.fnId plan.projected | Nothing => Nothing
        pure (f, ty, form)
  pure (MkFoldSynthesis (MkUIRModule m.roots plan.end m.sums m.closures part.kept)
          (mapMaybe obligation part.kept) part.retired rewrittenIds fullDelta
          preBodies gen callerRel rewriteRel part.part Refl Refl)

export
synthesizeFolds : (calls : PromotedCalls imports) ->
                  Maybe (FoldSynthesis (demandProgram (originalCalls calls)))
synthesizeFolds calls = buildFolds (originalCalls calls) (demandProgram (originalCalls calls))
