-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| An immutable record supplies a list. An iteration inspects its head
||| and can advance only to its tail. The accumulator cannot originate
||| in the loan. All counters start at zero and only increment locally.
module UOp.Pass.Loan

import Data.DPair
import Data.List
import Data.Nat
import Data.List.Quantifiers
import Data.Maybe
import UOp.Arena
import UOp.Switch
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
  selector : UOpNode
  body : FnGraph

seed : UIRModule -> Nat -> Nat -> FnGraph -> Maybe Seed
seed m source result f = do
  let [_, (TSum s, Borrow)] = f.params | _ => Nothing
  let [root] = f.regions | _ => Nothing
  let [_, x] = root.params | _ => Nothing
  let [xs] = root.stmts | _ => Nothing
  _ <- guard (s == source && null root.decls && all (\a => a.argFlags == 0) root.args)
  Just [_] <- pure (lookup s m.sums) | _ => Nothing
  Just [fields@(_ :: _)] <- pure (lookup result m.sums) | _ => Nothing
  _ <- guard (all (== TBig) fields)
  sel <- at xs
  let MkUOpNode _ 0 (TSum seq) _ [arg] (InstField owner 0 _) = sel | _ => Nothing
  Just [[], [_, TSum next]] <- pure (lookup seq m.sums) | _ => Nothing
  MkUOpNode _ fl _ _ args (InstTailCall _ name) <- at root.term | _ => Nothing
  let z :: _ = args | _ => Nothing
  _ <- guard (fl == nfMustTail && owner == source && arg == x && seq == next &&
              args == map (const z) fields ++ [xs])
  MkUOpNode _ 0 _ _ [] (InstConst (CBig 0)) <- at z | _ => Nothing
  _ <- guard (all (\n => elem n.nodeId [xs,z,root.term]) f.nodes)
  g <- find (\g => g.fnName == name) m.fns
  _ <- guard (g.retTy == TSum result &&
              g.params == map (\ty => (ty,Owned)) fields ++ [(TSum seq,Borrow)])
  pure (Seeded seq sel g)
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
    SoleKey ctor <- lookup here (switchEntries arms def) | _ => Nothing
    pure (x == arg && ctor == cast k)

record Cursor where
  constructor Descend
  loop, empty : RegionId
  counters : List UOpId
  rest, exitCell : UOpId

-- The root transfers its parameters once, and the loop exits
-- on Nil. All other exits are jumps; there are no other loops or joins.
enter : Seed -> View -> Nat -> Maybe Cursor
enter start v result = do
  root <- denseLookup start.body.root v.regions
  let [(0,l)] = root.decls | _ => Nothing
  let [] = root.stmts | _ => Nothing
  MkUOpNode _ 0 _ _ init (InstJump target) <- node v root.term | _ => Nothing
  _ <- guard (target == l && init == root.params)
  body <- denseLookup l v.regions
  Just EnterLoop <- pure (transferClass root.rgnId [] body) | _ => Nothing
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
  pure (Descend l nil fields t.nodeId make)

-- A missed optimization needs no refutation. A successful check returns
-- the facts for every member. Only the decision survives erasure.
public export
data Admission : (0 p : Type) -> Type where
  Admit : (0 evidence : p) -> Admission p
  Decline : Admission p

export
each : {0 p : a -> Type} -> ((x : a) -> Admission (p x)) ->
       (xs : List a) -> Admission (All p xs)
each {p} check xs = go xs (\proofs => proofs)
  where
    go : (ys : List a) -> (0 done : All p ys -> All p xs) -> Admission (All p xs)
    go [] done = Admit (done [])
    go (x :: ys) done = case check x of
      Decline => Decline
      Admit yes => go ys (\rest => done (yes :: rest))

-- The IDs are machine integers in generated code. Their magnitudes do
-- not determine the amount of work spent comparing operand vectors.
0 exactIds : (xs, ys : List Nat) -> (xs == ys) = True -> xs = ys
exactIds [] [] _ = Refl
exactIds [] (_ :: _) eq = absurd eq
exactIds (_ :: _) [] eq = absurd eq
exactIds (x :: xs) (y :: ys) eq with (x == y) proof same
  _ | False = absurd eq
  _ | True = cong2 (::) (equalNatSound x y same) (exactIds xs ys eq)

export
sameSlots : (xs, ys : List Nat) -> Admission (xs = ys)
sameSlots xs ys with (xs == ys) proof eq
  _ | True = Admit (exactIds xs ys eq)
  _ | False = Decline

projection : View -> Nat -> Bool
projection v u = case node v u of
  Just n => n.op == OpField || n.op == OpTag
  _ => False

-- An increment releases exactly one old private counter. The other
-- positions travel unchanged, even if the input record is shared.
increment : View -> Cursor -> RegionNode -> Maybe (UOpId, UOpId)
increment v c r = do
  let [add,d] = r.stmts | _ => Nothing
  MkUOpNode _ _ _ _ [a,b] (InstExtCall sid name) <- node v add | _ => Nothing
  MkUOpNode _ _ _ _ [] (InstConst (CBig 1)) <- node v b | _ => Nothing
  MkUOpNode _ _ _ _ [x] (InstDrop DropFull) <- node v d | _ => Nothing
  _ <- guard (resolveBuiltinSym sid name == Just SymBigAdd && a == x && elem x c.counters)
  pure (x, add)

-- A finite acyclic spine has distinct, aligned cells. Even one per
-- eight-byte slot in the entire 64-bit address space fits the positive
-- tagged range. The induction starts at zero in seed. A step with no
-- update only weakens the bound, a tick consumes one cell.
0 doubleRoom : (slots : Nat) -> LT (S slots) (S slots + S slots)
doubleRoom slots =
  rewrite sym (plusSuccRightSucc slots slots) in LTESucc (LTESucc (lteAddRight slots))

TickLimit : Type
TickLimit = {count, used, slots : Nat} -> LTE count used -> LTE (S used) (S slots) ->
            (LTE (S count) (S used), LT (S count) (S slots + S slots))

0 tick : TickLimit
tick {slots} bound room =
  let next = LTESucc bound in
  (next, transitive (LTESucc (transitive next room)) (doubleRoom slots))

updated : UOpId -> UOpId -> List UOpId -> List UOpId
updated x add = map (\u => if u == x then add else u)

data Change : View -> Cursor -> RegionNode -> List UOpId -> Type where
  Keep : (0 reads : all (projection v) r.stmts = True) -> Change v c r c.counters
  Tick : (0 one : increment v c r = Just (x,add)) ->
         (0 small : TickLimit) ->
         Change v c r (updated x add c.counters)

advance : (v : View) -> (c : Cursor) -> (r : RegionNode) -> Maybe (Subset (List UOpId) (Change v c r))
advance v c r with (all (projection v) r.stmts) proof reads
  _ | True = Just (Element c.counters (Keep reads))
  _ | False with (increment v c r) proof one
    _ | Nothing = Nothing
    _ | Just (x,add) = Just (Element (updated x add c.counters) (Tick one tick))

-- The entry, unique header and nil return are fixed by enter.
-- Linked switch edges enter strict children. Every other edge must
-- consume a cons and transfer its actual tail, even after a tick.
data Move : View -> Cursor -> RegionNode -> List UOpId -> Instruction -> Type where
  Child : (0 reads : all (projection v) r.stmts = True) -> Move v c r us (InstSwitch arms d)
  Shorter : (0 newer : List UOpId) -> (0 update : Change v c r newer) ->
            (0 transfer : l :: us = c.loop :: (newer ++ [c.rest])) ->
            Move v c r us (InstJump l)

data Progress : Seed -> View -> Cursor -> RegionNode -> Type where
  Fixed : (0 at : elem r.rgnId [s.body.root,c.loop,c.empty] = True) -> Progress s v c r
  Branch : (0 n : UOpNode) -> (0 seen : node v r.term = Just n) ->
           (0 next : Move v c r n.src n.instr) -> Progress s v c r

step : (v : View) -> (c : Cursor) -> (r : RegionNode) -> (n : UOpNode) ->
       Admission (Move v c r n.src n.instr)
step v c r (MkUOpNode _ _ _ _ _ (InstSwitch _ _)) with (all (projection v) r.stmts) proof reads
  _ | True = Admit (Child reads)
  _ | False = Decline
step v c r (MkUOpNode _ _ _ _ us (InstJump l)) =
  case advance v c r of
    Nothing => Decline
    Just (Element next altered) => case sameSlots (l :: us) (c.loop :: next ++ [c.rest]) of
      Admit exact => Admit (Shorter next altered exact)
      Decline => Decline
step _ _ _ _ = Decline

ordered : (s : Seed) -> (v : View) -> (c : Cursor) -> (r : RegionNode) ->
          Admission (Progress s v c r)
ordered s v c r =
  if valid s.body.root c.loop r then inspect s v c r else Decline
  where
    valid : RegionId -> RegionId -> RegionNode -> Bool
    valid entry head r =
      (r.rgnId == entry || null r.decls) &&
      (if r.rgnId == entry || r.rgnId == head then all (\a => a.argFlags == 0) r.args
       else r.kind == RgnSwitchArm && null r.args)

    inspect : (s : Seed) -> (v : View) -> (c : Cursor) -> (r : RegionNode) ->
              Admission (Progress s v c r)
    inspect s v c r with (elem r.rgnId [s.body.root,c.loop,c.empty]) proof fixed
      _ | True = Admit (Fixed fixed)
      _ | False with (node v r.term) proof seen
        _ | Nothing = Decline
        _ | Just n = case step v c r n of
          Decline => Decline
          Admit move => Admit (Branch n seen move)

-- Every statement is scheduled exactly once by the linked verifier.
-- The region grammar fixes their order; the positive instruction set
-- rules out latent effects, opaque calls and aliases in pure operands.
closed : UIRModule -> View -> Cursor -> Nat -> UOpNode -> Bool
closed m v c result n =
  n.flags == 0 && case n.instr of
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
      InstCon s 0 0 => n.home == c.empty && n.nodeId == c.exitCell &&
                       s == result && n.src == c.counters
      InstReturn => n.home == c.empty
      InstExtCall sid name => resolveBuiltinSym sid name == Just SymBigAdd
      InstDrop DropFull => case n.src of
        [x] => elem x c.counters
        _ => False
      _ => False

index : Seed -> View
index start = Indexed (denseFromKeyed (.nodeId) start.body.nodes)
                      (denseFromKeyed (.rgnId) start.body.regions)

-- Only an immediate or one reserved destination can cross the worker
-- boundary. The latter denotes the exact projection, loop and exit cell.
public export
data Production = ByValue | IntoCell UOpNode FnGraph UOpId CtorLayout

destination : LayoutTable -> Nat -> Cursor -> Maybe CtorLayout
destination layouts result c = do
  info <- findSum result layouts
  cell <- findCtor 0 info
  let CRPayload _ _ _ slots@(_ :: _) = cell.repr | _ => Nothing
  _ <- guard (map (.ty) slots == map (const TBig) c.counters)
  pure cell

export
data Scan : (0 m : UIRModule) -> (0 layouts : LayoutTable) -> (0 source, result : Nat) ->
            (0 f : FnGraph) -> (whereTo : Production) -> Type where
  Certified : {0 result : Nat} -> (0 start : Seed) -> (0 v : View) -> (0 pos : Cursor) ->
              (0 initial : seed m source result f = Just start) ->
              (0 indexed : index start = v) ->
              (0 descending : enter start v result = Just pos) ->
              (0 linear : All (Progress start v pos) start.body.regions) ->
              (0 pureOps : all (closed m v pos result) start.body.nodes = True) ->
              (0 layout : destination layouts result pos = Just cell) ->
              Scan m layouts source result f (IntoCell start.selector start.body pos.exitCell cell)

certify : (m : UIRModule) -> (layouts : LayoutTable) -> (0 source : Nat) -> (result : Nat) ->
          (0 f : FnGraph) -> (s : Seed) -> (0 start : seed m source result f = Just s) ->
          (v : View) -> (0 exact : index s = v) ->
          Maybe (Subset Production (Scan m layouts source result f))
certify m layouts source result f s start v exact with (enter s v result) proof down
  _ | Nothing = Nothing
  _ | Just pos with (each (ordered s v pos) s.body.regions)
    _ | Decline = Nothing
    _ | Admit progress with (all (closed m v pos result) s.body.nodes) proof pureOps
      _ | False = Nothing
      _ | True with (destination layouts result pos) proof layout
        _ | Nothing = Nothing
        _ | Just cell = Just (Element (IntoCell s.selector s.body pos.exitCell cell)
                              (Certified s v pos start exact down progress pureOps layout))

export
scan : (m : UIRModule) -> (layouts : LayoutTable) -> (source, result : Nat) -> (f : FnGraph) ->
       Maybe (Subset Production (Scan m layouts source result f))
scan m layouts source result f with (seed m source result f) proof start
  _ | Nothing = Nothing
  _ | Just s = certify m layouts source result f s start (index s) Refl
