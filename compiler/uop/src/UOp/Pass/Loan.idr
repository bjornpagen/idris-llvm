-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A worker borrows immutable rows. Its physical positions start at
||| zero. Only the owner can relocate a result to the caller's counter.
module UOp.Pass.Loan

import Concurrent.Parallel
import public Concurrent.Proof
import Data.DPair
import Data.List
import Data.Nat
import Data.List.Quantifiers
import Data.Maybe
import Data.SortedMap as SM
import UOp.Arena
import UOp.Switch
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.TailLoop
import UOp.Typed
import UOp.Types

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
  let [root] = f.regions | _ => Nothing
  row <- case root.args of
    [x] => Just x
    [_, x] => Just x
    _ => Nothing
  let (TSum s, Borrow) = argSpec row | _ => Nothing
  let [xs] = root.stmts | _ => Nothing
  _ <- guard (s == source && null root.decls)
  Just [_] <- pure (Data.List.lookup s m.sums) | _ => Nothing
  Just [fields@(_ :: _)] <- pure (Data.List.lookup result m.sums) | _ => Nothing
  _ <- guard (all (== TBig) fields)
  sel <- at xs
  let (TSum seq, [arg], InstField owner 0 _) = viewNode sel | _ => Nothing
  Just [[], [_, TSum next]] <- pure (Data.List.lookup seq m.sums) | _ => Nothing
  (_, args, InstTailCall name) <- map viewNode (at root.term) | _ => Nothing
  let z :: _ = args | _ => Nothing
  _ <- guard (owner == source && arg == row.argId && seq == next &&
              args == map (const z) fields ++ [xs])
  (_, [], InstConst (CBig 0)) <- map viewNode (at z) | _ => Nothing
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
  defs : SM.SortedMap UOpId UOpNode
  regions : SM.SortedMap RegionId RegionNode

node : View -> Nat -> Maybe UOpNode
node v u = SM.lookup u v.defs

-- Project a variant only when every way into this arm selects it.
guarded : UIRModule -> View -> RegionId -> UOpId -> Nat -> Nat -> Bool
guarded m v here arg s k = case Data.List.lookup s m.sums of
  Just [_] => k == 0
  Nothing => False
  Just cs => fromMaybe False $ do
    r <- SM.lookup here v.regions
    p <- r.parent
    parent <- SM.lookup p v.regions
    (_, [tag], InstSwitch arms def) <- map viewNode (node v parent.term) | _ => Nothing
    (_, [x], InstTag) <- map viewNode (node v tag) | _ => Nothing
    pure (x == arg && armCtor (length cs) here arms def == Just k)

record Cursor where
  constructor Descend
  loop, empty : RegionId
  counters : List UOpId
  rest, exitCell : UOpId

-- The root transfers its parameters once, and the loop exits
-- on Nil. All other exits are jumps; there are no other loops or joins.
enter : Seed -> View -> Nat -> Maybe Cursor
enter start v result = do
  root <- SM.lookup start.body.root v.regions
  let [(0,l)] = root.decls | _ => Nothing
  let [] = root.stmts | _ => Nothing
  (_, init, InstJump target) <- map viewNode (node v root.term) | _ => Nothing
  _ <- guard (target == l && init == root.params)
  body <- SM.lookup l v.regions
  Just EnterLoop <- pure (transferClass root.rgnId [] body) | _ => Nothing
  let [test] = body.stmts | _ => Nothing
  (_, [x], InstTag) <- map viewNode (node v test) | _ => Nothing
  (_, [tag], InstSwitch [(1,cons)] nil) <- map viewNode (node v body.term) | _ => Nothing
  _ <- guard (test == tag && cons /= nil)
  done <- SM.lookup nil v.regions
  let [make] = done.stmts | _ => Nothing
  (_, fields, InstCon s 0 FreshCell) <- map viewNode (node v make) | _ => Nothing
  (_, out, InstReturn) <- map viewNode (node v done.term) | _ => Nothing
  _ <- guard (s == result && out == [make] && body.params == fields ++ [x])
  cell <- SM.lookup cons v.regions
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
  (_, [a,b], InstExtCall (BuiltinCall SymBigAdd)) <- map viewNode (node v add) | _ => Nothing
  (_, [], InstConst (CBig 1)) <- map viewNode (node v b) | _ => Nothing
  (_, [x], InstDrop DropFull) <- map viewNode (node v d) | _ => Nothing
  _ <- guard (a == x && elem x c.counters)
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
            ( LTE (S count) (S used), LT (S count) (S slots + S slots)
            , S (S count + S count) = S (S (S (count + count))) )

0 tick : TickLimit
tick {count} {slots} bound room =
  let next = LTESucc bound in
  ( next, transitive (LTESucc (transitive next room)) (doubleRoom slots)
  , cong (S . S) (sym (plusSuccRightSucc count count)) )

-- Decode the predecessor of a nonzero word. A pair of successors
-- increments the displacement without changing the low-bit decision.
0 fieldsOf : Nat -> (Bool,Nat)
fieldsOf Z = (True,0)
fieldsOf (S Z) = (False,0)
fieldsOf (S (S k)) = map S (fieldsOf k)

0 unpack : (i : Nat) -> (fieldsOf (i+i) = (True,i), fieldsOf (S (i+i)) = (False,i))
unpack Z = (Refl, Refl)
unpack (S i) =
  rewrite sym (plusSuccRightSucc i i) in
  (cong (map S) (fst (unpack i)), cong (map S) (snd (unpack i)))

public export
0 ownerOrdinal : (s -> Nat -> s) -> (s -> s) -> s -> Maybe Nat -> Maybe s
ownerOrdinal add done z (Just (S k)) = case fieldsOf k of
  (True,i) => Just (add z i)
  (False,n) => Just (done (add z n))
ownerOrdinal _ _ _ _ = Nothing

0 translated : (step, done : s -> s) -> (add : s -> Nat -> s) -> (z : s) ->
               ((i : Nat) -> add z i = advanceBy step z i) -> (n : Nat) -> (hit : Maybe Nat) ->
               ownerOrdinal add done z (Just (ownerCode n hit)) =
               Just (selectAt step done z n hit)
translated step done add z direct n Nothing =
  rewrite snd (unpack n) in cong (Just . done) (direct n)
translated step done add z direct n (Just i) =
  rewrite fst (unpack i) in cong Just (direct i)

-- The row decision at the final definition must pay the call recorded
-- by the source scan. Bounds alone would also accept a plausible lie.
-- Coverage supplies its exact words and the gate retires every claim.
public export
0 RetireAs : String -> String -> Type
RetireAs expected emitted =
  {0 a, s : Type} -> {0 reply : Maybe Nat} ->
  (invoke : String -> a -> Bool) -> (step, done : s -> s) -> (add : s -> Nat -> s) ->
  ((x : s) -> add x 0 = x) -> ((x : s) -> (i : Nat) -> add x (S i) = step (add x i)) ->
  (z : s) -> (xs : List a) ->
  Retirement.Answer (invoke emitted) xs reply ->
  ownerOrdinal add done z reply =
  Just (Retirement.search (invoke expected) step done z xs)

export
0 retireAs : {0 expected, emitted : String} -> expected = emitted -> RetireAs expected emitted
retireAs {expected} Refl invoke step done add base next z xs answer =
  rewrite Retirement.answerCode (invoke expected) xs answer in
  trans (translated step done add z (displacement step add base next z)
            (length xs) (firstFailure (Retirement.checkBit (invoke expected)) 0 xs))
        (cong Just (byOffset (invoke expected) step done z xs))

-- The allocation bound is strict. Even the doubled SUCCESS word
-- fits. No logical starting value or end enters this machine bound.
0 twice : (x,y : Nat) -> LTE x y -> LTE (x + x) (y + y)
twice Z y _ = LTEZero
twice (S x) (S y) (LTESucc le) =
  rewrite sym (plusSuccRightSucc x x) in
  rewrite sym (plusSuccRightSucc y y) in LTESucc (LTESucc (twice x y le))

public export
OffsetRoom : Type
OffsetRoom = (i,count,slots : Nat) -> LTE i count -> LT count slots ->
             (S i + S i = S (S (i + i)), LTE (S i + S i) (slots + slots))

export
0 offsetFits : OffsetRoom
offsetFits i count slots hit room =
  (cong S (sym (plusSuccRightSucc i i)), twice (S i) slots (transitive (LTESucc hit) room))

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

step : (v : View) -> (c : Cursor) -> (r : RegionNode) ->
       (us : List UOpId) -> (ins : Instruction) -> Admission (Move v c r us ins)
step v c r _ (InstSwitch _ _) with (all (projection v) r.stmts) proof reads
  _ | True = Admit (Child reads)
  _ | False = Decline
step v c r us (InstJump l) =
  case advance v c r of
    Nothing => Decline
    Just (Element next altered) => case sameSlots (l :: us) (c.loop :: next ++ [c.rest]) of
      Admit exact => Admit (Shorter next altered exact)
      Decline => Decline
step _ _ _ _ _ = Decline

ordered : (s : Seed) -> (v : View) -> (c : Cursor) -> (r : RegionNode) ->
          Admission (Progress s v c r)
ordered s v c r =
  if valid s.body.root c.loop r then inspect s v c r else Decline
  where
    valid : RegionId -> RegionId -> RegionNode -> Bool
    valid entry head r =
      r.rgnId == entry || (null r.decls &&
        (r.rgnId == head || (r.kind == RgnSwitchArm && null r.args)))

    inspect : (s : Seed) -> (v : View) -> (c : Cursor) -> (r : RegionNode) ->
              Admission (Progress s v c r)
    inspect s v c r with (elem r.rgnId [s.body.root,c.loop,c.empty]) proof fixed
      _ | True = Admit (Fixed fixed)
      _ | False with (node v r.term) proof seen
        _ | Nothing = Decline
        _ | Just n = case step v c r n.src n.instr of
          Decline => Decline
          Admit move => Admit (Branch n seen move)

-- Every statement is scheduled exactly once by the linked verifier.
-- The region grammar fixes their order; the positive instruction set
-- rules out latent effects, opaque calls and aliases in pure operands.
closed : UIRModule -> View -> Cursor -> Nat -> UOpNode -> Bool
closed m v c result n =
  case n.instr of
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
      InstCon s 0 FreshCell => n.home == c.empty && n.nodeId == c.exitCell &&
                       s == result && n.src == c.counters
      InstReturn => n.home == c.empty
      InstExtCall (BuiltinCall SymBigAdd) => True
      InstDrop DropFull => case n.src of
        [x] => elem x c.counters
        _ => False
      _ => False

index : FnGraph -> View
index f = Indexed (foldl (\acc,n => SM.insert n.nodeId n acc) SM.empty f.nodes)
                  (foldl (\acc,r => SM.insert r.rgnId r acc) SM.empty f.regions)

-- A conditional projection is licensed at its own occurrence. In
-- particular a sibling switch on another argument cannot prove it.
export
guardedReads : UIRModule -> FnGraph -> Bool
guardedReads m f = all (allowed (index f)) f.nodes
  where
    allowed : View -> UOpNode -> Bool
    allowed v n = case n.instr of
      InstField s k _ => case n.src of
        [x] => guarded m v n.home x s k
        _ => False
      _ => True

destination : LayoutTable -> Nat -> Cursor -> Maybe CtorLayout
destination layouts result c = do
  info <- findSum result layouts
  cell <- findCtor 0 info
  let CRPayload _ _ _ slots@(_ :: _) = cell.repr | _ => Nothing
  _ <- guard (map (.ty) slots == map (const TBig) c.counters)
  pure cell

-- Only the zero-seeded entry of this exact body can use immediate ticks.
-- Its ordinary callers may supply arbitrary heap counters.
export
data CounterScan : (0 m : UIRModule) -> (0 layouts : LayoutTable) -> (0 source, result : Nat) ->
                   (0 f : FnGraph) -> UOpNode -> FnGraph -> UOpId -> CtorLayout -> Type where
  Certified : {0 result : Nat} -> (0 start : Seed) -> (0 v : View) -> (0 pos : Cursor) ->
              (0 initial : seed m source result f = Just start) ->
              (0 indexed : index start.body = v) ->
              (0 descending : enter start v result = Just pos) ->
              (0 linear : All (Progress start v pos) start.body.regions) ->
              (0 pureOps : all (closed m v pos result) start.body.nodes = True) ->
              (0 layout : destination layouts result pos = Just cell) ->
              CounterScan m layouts source result f start.selector start.body pos.exitCell cell

public export
data Production : Type where
  ByValue : Production
  IntoCell : (selector : UOpNode) -> (body : FnGraph) -> (make : UOpId) -> (cell : CtorLayout) ->
             {0 counted : CounterScan m layouts source result f selector body make cell} -> Production

export
data Scan : (0 m : UIRModule) -> (0 layouts : LayoutTable) -> (0 source, result : Nat) ->
            (0 f : FnGraph) -> (whereTo : Production) -> Type where
  Selected : (0 counted : CounterScan m layouts source result f sel g make cell) ->
             Scan m layouts source result f (IntoCell sel g make cell {counted})

certify : (m : UIRModule) -> (layouts : LayoutTable) -> (0 source : Nat) -> (result : Nat) ->
          (0 f : FnGraph) -> (s : Seed) -> (0 start : seed m source result f = Just s) ->
          (v : View) -> (0 exact : index s.body = v) ->
          Maybe (Subset Production (Scan m layouts source result f))
certify m layouts source result f s start v exact with (enter s v result) proof down
  _ | Nothing = Nothing
  _ | Just pos with (each (ordered s v pos) s.body.regions)
    _ | Decline = Nothing
    _ | Admit progress with (all (closed m v pos result) s.body.nodes) proof pureOps
      _ | False = Nothing
      _ | True with (destination layouts result pos) proof layout
        _ | Nothing = Nothing
        _ | Just cell =
          let 0 counted = Certified s v pos start exact down progress pureOps layout
          in Just (Element (IntoCell s.selector s.body pos.exitCell cell {counted}) (Selected counted))

export
scan : (m : UIRModule) -> (layouts : LayoutTable) -> (source, result : Nat) -> (f : FnGraph) ->
       Maybe (Subset Production (Scan m layouts source result f))
scan m layouts source result f with (seed m source result f) proof start
  _ | Nothing = Nothing
  _ | Just s = certify m layouts source result f s start (index s.body) Refl
