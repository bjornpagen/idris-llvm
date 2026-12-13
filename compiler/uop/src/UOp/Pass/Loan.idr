-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| An immutable record supplies a list. An iteration inspects its head
||| and can advance only to its tail. The accumulator cannot originate
||| in the loan. All counters start at zero and only increment locally.
module UOp.Pass.Loan

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.TailLoop
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

-- The small adapter projects one field and hands ownership of a row
-- of immediate zeros to the loop. Its exact destination is checked in
-- the final linked graph, before the emitter substitutes the map.
record Seed where
  constructor Seeded
  spine : Nat
  body : FnGraph

seed : UIRModule -> Nat -> Nat -> FnGraph -> Maybe Seed
seed m source result f = do
  let [_, (TSum s, Borrow)] = f.params | _ => Nothing
  let [root] = f.regions | _ => Nothing
  let [_, x] = root.params | _ => Nothing
  let [xs] = root.stmts | _ => Nothing
  _ <- guard (s == source && length f.nodes == 5)
  Just [_] <- pure (lookup s m.sums) | _ => Nothing
  Just [fields@(_ :: _)] <- pure (lookup result m.sums) | _ => Nothing
  _ <- guard (all (== TBig) fields)
  MkUOpNode _ 0 (TSum seq) _ [arg] (InstField _ 0 _) <- at xs | _ => Nothing
  Just [[], [_, TSum next]] <- pure (lookup seq m.sums) | _ => Nothing
  MkUOpNode _ fl _ _ args (InstTailCall i name) <- at root.term | _ => Nothing
  let z :: _ = args | _ => Nothing
  _ <- guard (fl == nfMustTail && arg == x && seq == next &&
              args == map (const z) fields ++ [xs])
  MkUOpNode _ 0 _ _ [] (InstConst (CBig 0)) <- at z | _ => Nothing
  let g :: _ = drop i m.fns | _ => Nothing
  _ <- guard (g.fnName == name && g.retTy == TSum result &&
              g.params == map (\ty => (ty,Owned)) fields ++ [(TSum seq,Borrow)])
  pure (Seeded seq g)
  where
    at : Nat -> Maybe UOpNode
    at u = find (\n => n.nodeId == u) f.nodes

record View where
  constructor Indexed
  defs : DenseIndex UOpNode
  regions : DenseIndex RegionNode

node : View -> Nat -> Maybe UOpNode
node v u = denseLookup u v.defs

-- The only non-singleton projections are guarded by the matching tag
-- in the immediate parent. Another key or default targeting this arm
-- would invalidate the constructor premise.
guarded : UIRModule -> View -> RegionId -> UOpId -> Nat -> Nat -> Bool
guarded m v here arg s k = case lookup s m.sums of
  Just [_] => k == 0
  _ => fromMaybe False $ do
    r <- denseLookup here v.regions
    p <- r.parent
    parent <- denseLookup p v.regions
    MkUOpNode _ _ _ _ [tag] (InstSwitch arms def) <- node v parent.term | _ => Nothing
    MkUOpNode _ _ _ _ [x] InstTag <- node v tag | _ => Nothing
    pure (x == arg && def /= here &&
          filter (\(_,dest) => dest == here) arms == [(cast k,here)])

record Cursor where
  constructor Descend
  loop, empty : RegionId
  counters : List UOpId
  rest : UOpId

-- The root transfers its parameters once, and the loop exits
-- on Nil. All other exits are jumps; there are no other loops or joins.
enter : Seed -> View -> Nat -> Maybe Cursor
enter start v result = do
  root <- denseLookup start.body.root v.regions
  let [op] = root.stmts | _ => Nothing
  MkUOpNode _ fl _ _ args (InstLoop l) <- node v op | _ => Nothing
  MkUOpNode _ 0 _ _ init (InstJump target) <- node v root.term | _ => Nothing
  _ <- guard (fl == nfTrmcLoop && target == l && args == root.params && init == args)
  body <- denseLookup l v.regions
  let [test] = body.stmts | _ => Nothing
  MkUOpNode _ 0 _ _ [x] InstTag <- node v test | _ => Nothing
  MkUOpNode _ 0 _ _ [tag] (InstSwitch [(1,cons)] nil) <- node v body.term | _ => Nothing
  _ <- guard (test == tag && cons /= nil)
  done <- denseLookup nil v.regions
  let [make] = done.stmts | _ => Nothing
  MkUOpNode _ 0 _ _ fields (InstCon s 0 0) <- node v make | _ => Nothing
  MkUOpNode _ 0 _ _ out InstReturn <- node v done.term | _ => Nothing
  _ <- guard (s == result && out == [make] && body.params == fields ++ [x])
  cell <- denseLookup cons v.regions
  t <- find (\n => n.home == cons && n.src == [x] &&
                   n.instr == InstField start.spine 1 1) start.body.nodes
  _ <- guard (elem t.nodeId cell.stmts)
  pure (Descend l nil fields t.nodeId)

-- A step either retains all counters or replaces exactly one of them.
-- The old private counter is released after add, before jumping. In
-- particular a permission to release a counter never authorizes a
-- release or an increment of any reference read through the loan.
step : View -> Cursor -> RegionNode -> Bool
step v c r = fromMaybe False $ do
  term <- node v r.term
  case term.instr of
    InstSwitch _ _ => pure (all projection r.stmts)
    InstJump target => pure (target == c.loop &&
      ((term.src == c.counters ++ [c.rest] && all projection r.stmts) ||
       increment term.src))
    _ => Nothing
  where
    projection : Nat -> Bool
    projection u = case node v u of
      Just n => n.op == OpField || n.op == OpTag
      _ => False

    increment : List Nat -> Bool
    increment args = fromMaybe False $ do
      let [add,d] = r.stmts | _ => Nothing
      MkUOpNode _ _ _ _ [a,b] (InstExtCall sid name) <- node v add | _ => Nothing
      MkUOpNode _ _ _ _ [] (InstConst (CBig 1)) <- node v b | _ => Nothing
      MkUOpNode _ _ _ _ [x] (InstDrop DropFull) <- node v d | _ => Nothing
      let next = map (\u => if u == x then add else u) c.counters
      pure (resolveBuiltinSym sid name == Just SymBigAdd && a == x &&
            elem x c.counters && args == next ++ [c.rest])

-- Every statement is scheduled exactly once by the linked verifier.
-- The region grammar fixes their order; the positive instruction set
-- rules out latent effects, opaque calls and aliases in pure operands.
closed : UIRModule -> Seed -> View -> Cursor -> Nat -> UOpNode -> Bool
closed m start v c result n =
  case n.instr of
    InstLoop l => n.home == start.body.root && l == c.loop && n.flags == nfTrmcLoop
    _ => n.flags == 0 && case n.instr of
      InstParam _ _ => n.home == c.loop || n.home == start.body.root
      InstConst (CBig 1) => True
      InstConst _ => case n.ty of TInt _ _ => True; _ => False
      InstAlu op => elem op [AluAnd,AluEq,AluNe]
      InstTag => True
      InstField s k _ => case n.src of
        [x] => guarded m v n.home x s k && case n.ty of
          TSum _ => True
          TInt _ _ => True
          _ => False
        _ => False
      InstSwitch _ _ => True
      InstJump l => l == c.loop
      InstCon s 0 0 => n.home == c.empty && s == result
      InstReturn => n.home == c.empty
      InstExtCall sid name => resolveBuiltinSym sid name == Just SymBigAdd
      InstDrop DropFull => case n.src of
        [x] => elem x c.counters
        _ => False
      _ => False

ordered : Seed -> View -> Cursor -> RegionNode -> Bool
ordered start v c r =
  r.rgnId == start.body.root || r.rgnId == c.loop || r.rgnId == c.empty ||
  (r.kind == RgnSwitchArm && null r.params && step v c r)

index : Seed -> View
index start = Indexed (denseFromKeyed (.nodeId) start.body.nodes)
                      (denseFromKeyed (.rgnId) start.body.regions)

export
data Scan : (0 m : UIRModule) -> (0 source, result : Nat) -> (0 f : FnGraph) -> Type where
  Certified : (0 start : Seed) -> (0 v : View) -> (0 pos : Cursor) ->
              (0 initial : seed m source result f = Just start) ->
              (0 indexed : index start = v) ->
              (0 descending : enter start v result = Just pos) ->
              (0 linear : all (ordered start v pos) start.body.regions = True) ->
              (0 pureOps : all (closed m start v pos result) start.body.nodes = True) ->
              Scan m source result f

certify : (m : UIRModule) -> (0 source : Nat) -> (result : Nat) -> (0 f : FnGraph) ->
          (s : Seed) -> (0 start : seed m source result f = Just s) ->
          (v : View) -> (0 exact : index s = v) -> Maybe (Scan m source result f)
certify m source result f s start v exact with (enter s v result) proof down
  _ | Nothing = Nothing
  _ | Just pos with (all (ordered s v pos) s.body.regions) proof each
    _ | False = Nothing
    _ | True with (all (closed m s v pos result) s.body.nodes) proof pureOps
      _ | False = Nothing
      _ | True = Just (Certified s v pos start exact down each pureOps)

export
scan : (m : UIRModule) -> (source, result : Nat) -> (f : FnGraph) -> Maybe (Scan m source result f)
scan m source result f with (seed m source result f) proof start
  _ | Nothing = Nothing
  _ | Just s = certify m source result f s start (index s) Refl
