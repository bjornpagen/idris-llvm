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

-- Shared calls must agree on both control and observed payloads.
-- The recursive argument edges close those demands over every depth.
-- Each SSA definition is visited at most once, including on back edges.
observed : Contribution -> FnGraph -> List BlockArg -> List UOpNode -> List Nat
observed weight g args calls = runST (\s => do
  let cap = definitionCapacity g
      slots = indexArgs g.regions
  defs <- loadNodeTblST {s} g.nodes
  work <- newVisitWorklist cap
  live <- newSTBitSet cap
  let push = \u => do _ <- pushWorklist work u; pure ()
  forEachST g.nodes (\n => case (n.instr, weight) of
    (InstSwitch _ _, _) => forEachST n.src push
    (InstCon _ _ _, Payload i) => whenJustST (nthList i n.src) push
    _ => pure ())
  drainVisitOnce work (\u => do
    case SM.lookup u slots of
      Just (_, i, _) => do
        setBitST live i
        forEachST calls (\call => whenJustST (nthList i call.src) push)
      Nothing => do
        Just n <- lookupST defs u | Nothing => pure ()
        forEachST n.src push)
  positions live 0 args [])
  where
    positions : STBitSet s -> Nat -> List BlockArg -> List Nat -> ST s (List Nat)
    positions _ _ [] acc = pure (reverse acc)
    positions live i (_ :: rest) acc = do
      used <- testBitST live i
      positions live (S i) rest (if used then i :: acc else acc)

-- A second evaluation at the same observed arguments can only repeat
-- the first. Sharing stays in a single statement spine: the first call
-- must return before the second can execute, even for a partial producer.
sharedCalls : Contribution -> FnGraph -> List BlockArg -> List UOpNode -> List (UOpId, UOpId)
sharedCalls weight g args calls =
  let positions = observed weight g args calls
      key : UOpNode -> List UOpId
      key = \n => mapMaybe (\i => nthList i n.src) positions
      step : (SM.SortedMap (List UOpId) UOpId, List (UOpId, UOpId)) -> UOpId -> (SM.SortedMap (List UOpId) UOpId, List (UOpId, UOpId))
      step = \(seen, edits), u => case lookupNode u calls of
        Nothing => (seen, edits)
        Just n => let actual = key n in case SM.lookup actual seen of
          Just prior => (seen, (u, prior) :: edits)
          Nothing => (SM.insert actual u seen, edits)
  in concatMap (\r => snd (foldl step (SM.empty, []) r.stmts)) g.regions

-- Control and termination must depend only on ordinary value arguments.
-- At this boundary, anything inspecting an intermediate cell, invoking
-- an unknown function, or carrying an ownership effect is outside the grammar.
closed : String -> UOpNode -> Bool
closed name n = case n.instr of
  InstCon _ _ form => holeMask form == 0
  InstCall self => self == name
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

-- In a terminal arm with just one shared call, an additive observation
-- has the form k*x+c in the result word. Count x through the expression
-- DAG once. Leaving an unknown coefficient out loses only this reduction.
affineLoop : Width -> Signedness -> FnGraph -> Maybe FnGraph
affineLoop w sign g = runST (\s => do
  arena <- loadFnArenaST {s} g
  coeff <- newSTTable (definitionCapacity g)
  forEachST g.nodes (\n => case (n.instr, n.src) of
    (InstConst _, _) => insertST coeff n.nodeId (the Integer 0)
    (InstCall _, _) => insertST coeff n.nodeId 1
    (InstAlu AluAdd, [u,v]) => do
      Just a <- lookupST coeff u | Nothing => pure ()
      Just b <- lookupST coeff v | Nothing => pure ()
      insertST coeff n.nodeId (bitAdd w a b)
    _ => pure ())
  root <- readSTRef arena.nextRgn
  let literal = \r, x => appendFreshPureST arena (TInt w sign) r [] (InstConst (CBits w sign x))
  Just body <- lookupRegionST arena g.root | Nothing => pure Nothing
  one <- literal root 1
  zero <- literal root 0
  scaleArg <- freshArgST arena g.retTy Owned
  offsetArg <- freshArgST arena g.retTy Owned
  _ <- enterLoopST arena ({stmts := []} body) [] [(scaleArg, one), (offsetArg, zero)]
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

export
summarizeProducer : FnGraph -> FoldSpec -> String -> Maybe (FnGraph, FoldForm)
summarizeProducer g spec name = do
  root <- fastRootRegion g
  _ <- guard (g.retTy == TSum spec.sid &&
         all (\r => r.kind == RgnFnBody || (r.kind == RgnSwitchArm && null r.args)) g.regions)
  let whole = not (isBigAccum spec.combine) && all (scalar . argSpec) root.args &&
              all (closed g.fnName) g.nodes
      calls = filter (\n => n.op == OpCall && directCallee n == Just g.fnName) g.nodes
  _ <- guard (not (null calls) && any (\n => n.op == OpCon) g.nodes && (whole || length spec.slots == 1))
  -- A general producer keeps its spine, including every original guard,
  -- read and unobserved call. Only its actual result cells are projected.
  let defs = SM.fromList (map (\n => (n.nodeId, n)) g.nodes)
      results = SM.fromList (map (\u => (u, ())) (concatMap (.src) (filter (\n => n.op == OpReturn) g.nodes)))
      selected = \n => whole || isJust (SM.lookup n.nodeId results)
      edits = if whole then sharedCalls spec.weight g root.args calls else []
      keep = \u => isNothing (lookupAssoc u edits)
      use = \u => fromMaybe u (lookupAssoc u edits)
      spine = \u => keep u && any (\n => n.nodeId == u) calls
      update = \r => if whole then { stmts $= filter spine } r else r
      nodes = map (\n => withNodeSrc n (remapSrc use n.src)) (filter (keep . (.nodeId)) g.nodes)
  (_, out) <- foldlM (lower whole defs selected) (definitionCapacity g, []) nodes
  let worker = { fnName := name, retTy := spec.result,
                 nodes := reverse out, regions := map update g.regions } g
  -- A single-use result needs only the ordinary accumulator. Repeated
  -- child occurrences can instead require a changing coefficient.
  case closeFold spec.combine spec.base worker of
    Just loop => pure (loop, if isClosedLoop loop then ClosedLoop else ScalarWorker)
    Nothing => do
      _ <- guard whole
      let body = normalizeDenseIds worker
      case (spec.result, accumInstr spec.combine) of
        (TInt w sign, InstAlu AluAdd) => case affineLoop w sign body of
          Just loop => pure (loop, ClosedLoop)
          Nothing => pure (body, ScalarWorker)
        _ => pure (body, ScalarWorker)
  where
    scalar : (Ty, OwnershipMode) -> Bool
    scalar (TInt _ _, Owned) = True
    scalar (TBool, Owned) = True
    scalar _ = False

    lower : Bool -> SM.SortedMap UOpId UOpNode -> (UOpNode -> Bool) ->
            (Nat, List UOpNode) -> UOpNode -> Maybe (Nat, List UOpNode)
    lower whole defs selected (next, acc) n = do
      let emit = \node => Just (next, node :: acc)
          constant = \u, x => (mkPureNode u (constTy x) n.home [] (InstConst x)).node
      case n.instr of
        InstConst (CAtom s c) => if not whole then emit n else do
          _ <- guard (s == spec.sid && c == spec.baseCtor)
          emit (constant n.nodeId spec.base)
        InstCall callee => if callee == g.fnName then do
            emit (mkStmtNode n.nodeId spec.result n.home n.src (InstCall name) {result = Refl}).node
          else emit n
        InstTailCall callee => do
          _ <- guard (callee == g.fnName)
          emit (mkTermNode n.nodeId n.home n.src (InstTailCall name)).node
        InstReturn => if whole then emit n else do
          [u] <- pure n.src | _ => Nothing
          a <- SM.lookup u defs
          case a.instr of
            InstConst (CAtom s c) => do
              _ <- guard (s == spec.sid && c == spec.baseCtor)
              pure (S next, (mkTermNode n.nodeId n.home [next] InstReturn).node :: constant next spec.base :: acc)
            InstCon _ _ FreshCell => emit n
            _ => Nothing
        InstCon s c form => if not (selected n) then emit n else do
          _ <- guard (s == spec.sid && c == spec.stepCtor && (form == FreshCell || (whole && form == StaticCell)))
          args <- traverse (\k => nthList k n.src) spec.slots
          -- Projecting away other fields must not hide a repeated
          -- reference to the same strict producer result.
          _ <- if whole then pure () else do
            [child] <- pure args | _ => Nothing
            call <- SM.lookup child defs
            _ <- guard (call.op == OpCall && directCallee call == Just g.fnName &&
                        length (filter (== child) n.src) == 1)
            pure ()
          (first, fresh, start) <- case spec.weight of
            Fixed x => Just (next, S next, [constant next x])
            Payload i => do
              src <- nthList i n.src
              pure (src, next, [])
          let add = \(prev, i, vs), x =>
                (i, S i, (accumNode spec.combine i n.home prev x).node :: vs)
          let (last, _, top :: more) = foldl add (first, fresh, start) args | _ => Nothing
          pure (last, relabelNode n.nodeId top.home top (sameSrc top.src) :: more ++ acc)
        _ => emit n
