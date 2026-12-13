-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Interpret a recursive construction in the algebra of its observer.
module UOp.Pass.FoldWorker

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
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
import UOp.Wire

%hide Prelude.(>>)
%default total

-- Only branch decisions can distinguish paths through a constructor
-- grammar. Follow their dependencies through the recursive arguments too.
-- Each SSA definition is visited at most once, including on back edges.
observed : FnGraph -> List UOpNode -> List Nat
observed g calls = runST (\s => do
  let cap = maxNodeCapI g.nodes
  defs <- loadNodeTblST {s} g.nodes
  work <- newVisitWorklist cap
  live <- newSTBitSet cap
  let push = \u => do _ <- pushWorklist work u; pure ()
  forEachST g.nodes (\n => whenST (n.op == OpSwitch) (forEachST n.src push))
  forEachST g.nodes (\_ => do
    Just u <- popVisitOnce work | Nothing => pure ()
    Just n <- lookupST defs u | Nothing => pure ()
    case n.instr of
      InstParam i _ => do
        setBitST live i
        forEachST calls (\call => whenJustST (nthList i call.src) push)
      _ => forEachST n.src push)
  filterListST (testBitST live) (map fst (zip [0 .. length g.params] g.params)))

-- A second evaluation at the same observed arguments can only repeat
-- the first. Sharing stays in a single statement spine: the first call
-- must return before the second can execute, even for a partial producer.
sharedCalls : FnGraph -> List UOpNode -> List (UOpId, UOpId)
sharedCalls g calls =
  let positions = observed g calls
      key : UOpNode -> List UOpId
      key = \n => mapMaybe (\i => nthList i n.src) positions
      step : (SM.SortedMap (List UOpId) UOpId, List (UOpId, UOpId)) -> UOpId -> (SM.SortedMap (List UOpId) UOpId, List (UOpId, UOpId))
      step = \(seen, edits), u => case lookupNode u calls of
        Nothing => (seen, edits)
        Just n => case SM.lookup (key n) seen of
          Just prior => (seen, (u, prior) :: edits)
          Nothing => (SM.insert (key n) u seen, edits)
  in concatMap (\r => snd (foldl step (SM.empty, []) r.stmts)) g.regions

-- Control and termination must depend only on ordinary value arguments.
-- At this boundary, anything inspecting an intermediate cell, invoking
-- an unknown function, or carrying an ownership effect is outside the grammar.
closed : String -> UOpNode -> Bool
closed name n = case n.instr of
  InstCon _ _ 0 => n.flags == 0 || n.flags == nfStaticCell
  InstCall _ self => self == name && n.flags == 0
  InstAlu op => n.flags == 0 && elem op [AluAdd, AluSub, AluMul, AluAnd, AluOr, AluXor,
                                          AluEq, AluNe, AluSLt, AluSLe, AluULt, AluULe]
  _ => n.flags == 0 && elem n.op [OpConst, OpParam, OpReturn, OpSwitch]

export
summarizeProducer : FnGraph -> FoldSpec -> Nat -> String -> Maybe FnGraph
summarizeProducer g spec index name = do
  TInt _ _ <- pure spec.result | _ => Nothing
  InstAlu op <- pure (accumInstr spec.combine) | _ => Nothing
  _ <- guard (g.retTy == TSum spec.sid && all scalar g.params &&
         all (\r => r.kind == RgnFnBody || (r.kind == RgnSwitchArm && null r.params)) g.regions &&
         all (closed g.fnName) g.nodes)
  let calls = filter (\n => n.op == OpCall) g.nodes
  _ <- guard (not (null calls) && any (\n => n.op == OpCon) g.nodes)
  let edits = sharedCalls g calls
      keep = \u => isNothing (lookupAssoc u edits)
      use = \u => fromMaybe u (lookupAssoc u edits)
      spine = \u => keep u && any (\n => n.nodeId == u) calls
      update = \r => { stmts $= filter spine } r
      nodes = map (\n => { src $= map use } n) (filter (keep . (.nodeId)) g.nodes)
  (_, out) <- foldlM (lower op) (maxNodeCapI g.nodes, []) nodes
  pure (normalizeDenseIds ({ fnName := name, retTy := spec.result,
                             nodes := reverse out, regions := map update g.regions } g))
  where
    scalar : (Ty, OwnershipMode) -> Bool
    scalar (TInt _ _, Owned) = True
    scalar (TBool, Owned) = True
    scalar _ = False

    lower : AluOp -> (Nat, List UOpNode) -> UOpNode -> Maybe (Nat, List UOpNode)
    lower op (next, acc) n = do
      let emit = \node => Just (next, node :: acc)
          constant = \u, x => (mkPureNode u 0 spec.result n.home [] (InstConst x)).node
      case n.instr of
        InstConst (CAtom s c) => do
          _ <- guard (s == spec.sid && c == spec.baseCtor)
          emit (constant n.nodeId spec.base)
        InstCall _ _ => emit (mkStmtNode n.nodeId 0 spec.result n.home n.src (InstCall index name)).node
        InstCon s c 0 => do
          _ <- guard (s == spec.sid && c == spec.stepCtor)
          args <- traverse (\k => nthList k n.src) spec.slots
          let add = \(i, vs), x =>
                (S i, (mkPureNode (S i) 0 spec.result n.home [i, x] (InstAlu op)).node :: vs)
          let (last, top :: more) = foldl add (next, [constant next spec.weight]) args
              | _ => Nothing
          pure (last, { nodeId := n.nodeId } top :: more ++ acc)
        _ => emit n
