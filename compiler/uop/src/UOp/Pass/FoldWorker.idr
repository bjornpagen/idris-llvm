-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Interpret a recursive construction in the algebra of its observer.
module UOp.Pass.FoldWorker

import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Pass
import UOp.Pass.STTables
import UOp.Pass.Borrow
import UOp.Pass.Layout
import UOp.Typed
import UOp.Op
import UOp.Pass.FoldState
import UOp.Pass.InlineGraph
import UOp.Pass.Tail
import UOp.Types

%hide Prelude.(>>)
%default total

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
  links : List (UOpId, (FnId,FnId))

requireAt : Frontier -> UOpId -> FnId -> Maybe Frontier
requireAt st u fn = case SM.lookup u st.seen of
  Just prior => if prior == fn then Just st else Nothing
  Nothing => Just ({work $= ((u,fn) ::), seen $= SM.insert u fn} st)

export
data Reading : (0 rules : SM.SortedMap FnId FoldSpec) -> (0 observer : FnId) -> (0 producer : FnGraph) -> Type where
  ReadWith : FoldSpec -> SM.SortedMap UOpId Occurrence -> List (UOpId, (FnId,FnId)) -> Reading rules observerKey producer

export
dependencies : Reading rules observerKey producer -> List (FnId,FnId)
dependencies (ReadWith _ _ links) = map snd links

export
projected : (folds : SM.SortedMap FnId FoldSpec) -> (observer : FnId) -> (g : FnGraph) -> Maybe (Reading folds observer g)
projected folds observer g = do
  spec <- SM.lookup observer folds
  _ <- guard (g.retTy == TSum spec.sid && all localRegion g.regions)
  first <- foldlM seed (Visit [] SM.empty SM.empty []) g.nodes
  _ <- guard (not (null first.work))
  let defs = SM.fromList (map (\n => (n.nodeId, n)) g.nodes)
  done <- drain defs spec.result g.nodes first
  _ <- guard (all (legal done) g.nodes)
  pure (ReadWith spec done.cells (reverse done.links))
  where
    localRegion : RegionNode -> Bool
    localRegion r = null r.decls && (r.kind == RgnFnBody || (r.kind == RgnSwitchArm && null r.args))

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

    visit : Ty -> Frontier -> FnId -> UOpNode -> Maybe Frontier
    visit result st name n = do
      f <- SM.lookup name folds
      let link = \callee => Just ({links $= ((n.nodeId, (callee, name)) ::)} st)
          observe = \s, c => do
            _ <- guard (s == f.sid)
            -- Reject erasing constructors containing strictly-linear fields (Bug #12a).
            _ <- guard (all (\u => maybe True (\d => not (isStrictlyLinearTy d.ty)) (SM.lookup u defs)) n.src)
            arm <- equation f c
            _ <- guard (n.op /= OpConst || all floatingRecipe arm.code)
            let actual = slotsOf n.src
            fields <- traverse (\(u, i) => map (u,) (slotAt i actual)) arm.payloads
            (next, names) <- foldlM (enter result actual) (st, SM.fromList fields) arm.children
            pure ({cells $= SM.insert n.nodeId (BoundAt arm (map snd fields) names)} next)
      case n.instr of
        InstCall to => link to
        InstTailCall to => link to
        InstConst (CAtom s c) => observe s c
        InstCon s c FreshCell => observe s c
        _ => Nothing

    drain : SM.SortedMap UOpId UOpNode -> Ty -> List UOpNode -> Frontier -> Maybe Frontier
    drain defs t fuel st = case st.work of
      [] => Just st
      (v, name) :: pending => case fuel of
        [] => Nothing
        _ :: rest => do
          n <- SM.lookup v defs
          next <- visit t ({work := pending} st) name n
          drain defs t rest next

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

-- Close each identity path once, independent of definition order.
-- A pending row belongs to this path, so revisiting it is a cycle.
finish : FnGraph -> Output -> Maybe FnGraph
finish g out = do
  let keys = SM.keys out.aliases
  roots <- foldlM (follow keys []) SM.empty keys
  let resolve = \u => fromMaybe (Just u) (SM.lookup u roots)
      splice = \u => fromMaybe [u] (SM.lookup u out.sites)
      update = \r => {stmts $= concatMap splice} r
  ns <- traverse (\n => map (withNodeSrc n) (remapSrcM resolve n.src)) (reverse out.rev)
  pure ({nodes := ns, regions $= map update} g)
  where
    follow : List UOpId -> List UOpId -> SM.SortedMap UOpId (Maybe UOpId) ->
             UOpId -> Maybe (SM.SortedMap UOpId (Maybe UOpId))
    follow room path rows u =
      let close = \v => foldl (\m, x => SM.insert x (Just v) m) rows path in
      case (SM.lookup u rows, SM.lookup u out.aliases) of
        (Just root, _) => map close root
        (_, Nothing) => Just (close u)
        (_, Just v) => case room of
          [] => Nothing
          _ :: rest => follow rest (u :: path) (SM.insert u Nothing rows) v

closed : FnId -> UOpNode -> Bool
closed fn n = case n.instr of
  InstCon _ _ form => holeMask form == 0
  InstCall self => self == fn
  InstAlu op => elem op [AluAdd, AluSub, AluMul, AluAnd, AluOr, AluXor,
                         AluEq, AluNe, AluSLt, AluSLe, AluULt, AluULe]
  _ => elem n.op [OpConst, OpReturn, OpSwitch]

export
summarizeProducer : (g : FnGraph) -> (0 rules : SM.SortedMap FnId FoldSpec) -> (0 observer : FnId) ->
                    FnId -> String -> Reading rules observer g ->
                    SM.SortedMap (FnId,FnId) (FnId, String) -> Maybe (FnGraph, Ty, FoldForm)
summarizeProducer g _ _ fn name (ReadWith spec bodies links) workers = do
  root <- fastRootRegion g
  routes <- traverse (\(u, key) => map ((u,) . fst) (SM.lookup key workers)) links
  let targets = SM.fromList routes
      calls = filter (\n => n.op == OpCall) g.nodes
      whole = spec.result /= TBig && all (scalar . argSpec) root.args &&
              all (closed g.fnId) g.nodes &&
              all (\n => SM.lookup n.nodeId targets == Just fn) calls
      start = Projected (definitionCapacity g) [] SM.empty SM.empty
  out <- foldlM (lower spec bodies targets) start g.nodes
  worker <- finish ({fnId := fn, fnName := name, retTy := spec.result} g) out
  -- Only close fold into a loop when `whole == True` (prevents effect reordering, Bug #12b).
  case (if whole then spec.basis else Nothing) >>= (\(op, seed) => closeFold (op, seed, worker)) of
    Just loop => pure (loop, spec.result, if isClosedLoop loop then ClosedLoop else ScalarWorker)
    Nothing => pure (normalizeDenseIds worker, spec.result, ScalarWorker)
  where
    scalar : (Ty, OwnershipMode) -> Bool
    scalar (TInt _ _, Owned) = True
    scalar (TBool, Owned) = True
    scalar _ = False

    lower : FoldSpec -> SM.SortedMap UOpId Occurrence -> SM.SortedMap UOpId FnId -> Output -> UOpNode -> Maybe Output
    lower spec bodies targets out n =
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
