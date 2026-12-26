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

-- Shared calls must agree on both control and observed payloads.
-- The recursive argument edges close those demands over every depth.
-- Each SSA definition is visited at most once, including on back edges.
observed : SM.SortedMap UOpId Occurrence -> FnGraph -> List BlockArg ->
           List (Slots UOpId) -> List Nat
observed rules g args calls = runST (\s => do
  let cap = definitionCapacity g
      slots = indexArgs g.regions
  defs <- loadNodeTblST {s} g.nodes
  work <- newVisitWorklist cap
  let push = \u => do _ <- pushWorklist work u; pure ()
  forEachST g.nodes (\n => case n.instr of
    InstSwitch _ _ => forEachST n.src push
    InstCon {} => whenJustST (SM.lookup n.nodeId rules) (\(BoundAt _ fields _) => forEachST fields push)
    _ => pure ())
  drainVisitOnce work (\u => do
    case SM.lookup u slots of
      Just (_, i, _) => forEachST calls (\actuals => whenJustST (slotAt i actuals) push)
      Nothing => do
        Just n <- lookupST defs u | Nothing => pure ()
        forEachST n.src push)
  positions work 0 args [])
  where
    positions : STWorklist UOpId s VisitOnce -> Nat -> List BlockArg -> List Nat -> ST s (List Nat)
    positions _ _ [] acc = pure (reverse acc)
    positions work i (arg :: rest) acc = do
      used <- isVisited work arg.argId
      positions work (S i) rest (if used then i :: acc else acc)

-- A second evaluation at the same observed arguments can only repeat
-- the first. Sharing stays in a single statement spine: the first call
-- must return before the second can execute, even for a partial producer.
sharedCalls : SM.SortedMap UOpId Occurrence -> FnGraph -> List BlockArg -> List UOpNode -> List (UOpId, UOpId)
sharedCalls rules g args calls =
  let rows = map (\n => (n.nodeId, slotsOf n.src)) calls
      byId = SM.fromList rows
      positions = observed rules g args (map snd rows)
      key : Slots UOpId -> List UOpId
      key = \actuals => mapMaybe (\i => slotAt i actuals) positions
      step : (SM.SortedMap (List UOpId) UOpId, List (UOpId, UOpId)) -> UOpId -> (SM.SortedMap (List UOpId) UOpId, List (UOpId, UOpId))
      step = \(seen, edits), u => case SM.lookup u byId of
        Nothing => (seen, edits)
        Just n => let actual = key n in case SM.lookup actual seen of
          Just prior => (seen, (u, prior) :: edits)
          Nothing => (SM.insert actual u seen, edits)
  in concatMap (\r => snd (foldl step (SM.empty, []) r.stmts)) g.regions

-- Control and termination must depend only on ordinary value arguments.
-- At this boundary, anything inspecting an intermediate cell, invoking
-- an unknown function, or carrying an ownership effect is outside the grammar.
closed : FnId -> UOpNode -> Bool
closed fn n = case n.instr of
  InstCon _ _ form => holeMask form == 0
  InstCall self => self == fn
  InstAlu op => elem op [AluAdd, AluSub, AluMul, AluAnd, AluOr, AluXor,
                                          AluEq, AluNe, AluSLt, AluSLe, AluULt, AluULe]
  _ => elem n.op [OpConst, OpReturn, OpSwitch]

-- The emitter and the algebraic model use the same transition.
applyAffine : Monad m => (mul, add : t -> t -> m t) -> (a,b,x : t) -> m t
applyAffine mul add a b x = do
  product <- mul a x
  add product b

composeAffine : Monad m => (mul, add : t -> t -> m t) -> (a,b,k,c : t) -> m (t,t)
composeAffine mul add a b k c = do
  offset <- applyAffine mul add a b c
  scale <- mul a k
  pure (scale, offset)

-- The two hypotheses say that word multiplication and addition project
-- the corresponding natural operations, including every intermediate wrap.
0 composeCorrect : (r : Nat -> t) -> (mul,add : t -> t -> t) ->
  (0 times : (u,v : Nat) -> mul (r u) (r v) = r (u*v)) ->
  (0 plus : (u,v : Nat) -> add (r u) (r v) = r (u+v)) ->
  (a,b,k,c,x : Nat) ->
  (let m = \u,v => Just (mul u v)
       p = \u,v => Just (add u v) in
     do (scale, offset) <- composeAffine m p (r a) (r b) (r k) (r c)
        applyAffine m p scale offset (r x)) =
  Just (r (a * (k * x + c) + b))
composeCorrect r mul add times plus a b k c x =
  rewrite times a k in
  rewrite times a c in
  rewrite plus (a*c) b in
  rewrite times (a*k) x in
  rewrite plus ((a*k)*x) (a*c+b) in
  rewrite multDistributesOverPlusRight a (k*x) c in
  rewrite multAssociative a k x in
  rewrite plusAssociative ((a*k)*x) (a*c) b in Refl

-- On natural representatives, the final projection needs no assumptions.
0 composeResidue : (n : Nat) -> (0 nz : NonZero n) -> (a,b,k,c,x : Nat) ->
  (do (scale, offset) <- composeAffine (\u,v => Just (u*v)) (\u,v => Just (u+v)) a b k c
      pure (modNatNZ (scale*x + offset) n nz)) =
  Just (modNatNZ (a * (k * x + c) + b) n nz)
composeResidue n nz a b k c x =
  cong (map (\v => modNatNZ v n nz))
       (composeCorrect id (*) (+) (\_,_ => Refl) (\_,_ => Refl) a b k c x)

-- In a terminal arm with one shared call, the return can be k*x+c.
-- Scalar arguments affect the offset. A literal factor changes the
-- coefficient as well. Evaluate both in the original word width.
affineLoop : Width -> Signedness -> FnGraph -> Maybe FnGraph
affineLoop w sign g = runST (\s => do
  arena <- loadFnArenaST {s} g
  coeff <- newSTTable (definitionCapacity g)
  Just body <- lookupRegionST arena g.root | Nothing => pure Nothing
  forEachST body.args (\a => insertST coeff a.argId (the Integer 0))
  let constant = \u => do
        Just n <- lookupNodeST arena u | Nothing => pure Nothing
        let InstConst (CBits _ _ k) = n.instr | _ => pure Nothing
        pure (Just k)
  forEachST g.nodes (\n => case (n.instr, n.src) of
    (InstConst _, _) => insertST coeff n.nodeId (the Integer 0)
    (InstCall _, _) => insertST coeff n.nodeId 1
    (InstAlu op, [u,v]) => do
      Just a <- lookupST coeff u | Nothing => pure ()
      Just b <- lookupST coeff v | Nothing => pure ()
      let put = insertST coeff n.nodeId
      case op of
        AluAdd => put (bitAdd w a b)
        AluSub => put (bitSub w a b)
        AluMul => do
          ifST (a == 0 && b == 0) (put 0) $ do
            Just k <- constant (if a == 0 then u else v) | Nothing => pure ()
            put (bitMul w k (if a == 0 then b else a))
        _ => pure ()
    _ => pure ())
  root <- allotST arena.nextRgn
  let literal = \r, x => appendFreshPureST arena (TInt w sign) r [] (InstConst (CBits w sign x))
  one <- literal root 1
  zero <- literal root 0
  scaleArg <- freshArgST arena g.retTy Owned
  offsetArg <- freshArgST arena g.retTy Owned
  enterLoopST arena root ({stmts := []} body) [] [(scaleArg, one), (offsetArg, zero)]
  let a = scaleArg.argId
      b = offsetArg.argId
  -- The pending continuation is y => a*y+b. Compose on descent, even
  -- when k wraps to zero, since the recursive computation can diverge.
  Just _ <- mapStrictST (\r => do
    let home = r.rgnId
        mul = \u, v => appendFreshPureST arena g.retTy home [u,v] (InstAlu AluMul)
        add = \u, v => appendFreshPureST arena g.retTy home [u,v] (InstAlu AluAdd)
    unlessST (home == g.root) (putRegionST arena ({stmts := []} r))
    Just t <- lookupNodeST arena r.term | Nothing => pure Nothing
    case (t.instr, t.src, r.stmts) of
      (InstSwitch _ _, _, []) => pure (Just ())
      (InstReturn, [v], ss) => do
        case ss of
          [] => do
            offset <- applyAffine mul add a b v
            putNodeST arena (mkTermNode t.nodeId t.home [offset] InstReturn).node
            pure (Just ())
          [u] => do
            Just call <- lookupNodeST arena u | Nothing => pure Nothing
            let True = call.instr == InstCall g.fnId | False => pure Nothing
            Just k <- lookupST coeff v | Nothing => pure Nothing
            -- The original expression evaluated at x=0 is the offset c.
            putNodeST arena (mkPureNode u (TInt w sign) home [] (InstConst (CBits w sign 0))).node
            factor <- literal home k
            (scale, offset) <- composeAffine mul add a b factor v
            putNodeST arena (mkTermNode r.term home (scale :: offset :: call.src) (InstJump g.root)).node
            pure (Just ())
          _ => pure Nothing
      _ => pure Nothing) g.regions | Nothing => pure Nothing
  map Just (freezeFnArenaST arena))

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

export
summarizeProducer : (g : FnGraph) -> (0 rules : SM.SortedMap FnId FoldSpec) -> (0 observer : FnId) ->
                    FnId -> String -> (1 work : Requested (Reading rules observer g)) ->
                    SM.SortedMap (FnId,FnId) (FnId, String) -> Maybe (FnGraph, Ty, FoldForm)
summarizeProducer g _ _ fn name work workers = fromRequest work (\(ReadWith spec bodies links) => do
  root <- fastRootRegion g
  routes <- traverse (\(u, key) => map ((u,) . fst) (SM.lookup key workers)) links
  let targets = SM.fromList routes
      calls = filter (\n => n.op == OpCall) g.nodes
      whole = spec.result /= TBig && all (scalar . argSpec) root.args &&
              all (closed g.fnId) g.nodes &&
              all (\n => SM.lookup n.nodeId targets == Just fn) calls
      aliases = if whole && length calls > 1 then SM.fromList (sharedCalls bodies g root.args calls) else SM.empty
      start = Projected (definitionCapacity g) [] (map (const []) aliases) aliases
  out <- foldlM (lower spec bodies targets) start g.nodes
  worker <- finish ({fnId := fn, fnName := name, retTy := spec.result} g) out
  case spec.basis >>= (\(op, seed) => closeFold (ProjectFold (op, seed, worker))) of
    Just loop => pure (loop, spec.result, if isClosedLoop loop then ClosedLoop else ScalarWorker)
    Nothing => do
      let body = normalizeDenseIds worker
      case (whole && not (null calls), spec.result) of
        (True, TInt w sign) => case affineLoop w sign body of
          Just loop => pure (loop, spec.result, ClosedLoop)
          Nothing => pure (body, spec.result, ScalarWorker)
        _ => pure (body, spec.result, ScalarWorker))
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
