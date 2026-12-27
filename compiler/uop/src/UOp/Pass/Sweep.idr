-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Sweep

import Data.List
import Data.Maybe
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.Eval
import UOp.ExtSym
import UOp.Op
import UOp.Pass.DefuncTypes
import UOp.Pass.InlineGraph
import UOp.Pass.Layout
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

public export
data Verdict : (0 stable, task : Type) -> Type where
  Reuse : (0 why : stable) -> Verdict stable task
  Run : task -> Verdict stable task

export
planned : (job : Maybe a) -> Verdict (job = Nothing) a
planned Nothing = Reuse Refl
planned (Just work) = Run work

-- A site is local to its function and revision. One group relates the
-- whole consumed spine to its successors, including retained operands.
export
data Group = Sites FnId (List UOpId) (List UOpId) (List UOpId)

public export
copied : HwTarget -> UIRModule -> List Nat
copied hw m = [s.sumId | s <- (computeLayouts m hw).sums, not s.needsRC]

-- Both parameters have already been demanded, in order. No intervening
-- statement, other use, open field, reference credit or transfer survives
-- this contraction. The return keeps its own id, not the projection's.
export
data Rule : (0 at : Phase) -> (0 plain : List Nat) -> (0 before, after : FnGraph) -> (0 sites : Group) -> Type where
  Head : {0 args : List BlockArg} ->
         (0 params : args = [MkBlockArg x TBool a, MkBlockArg y TBool b]) ->
         (0 apart : nub [x,y,u,v,t] = [x,y,u,v,t]) ->
         (0 storage : elem sid plain = True) ->
         (0 box : readNode u (TSum sid) r [x,y] (InstCon sid cid FreshCell) = Right con) ->
         (0 read : readNode v TBool r [u] (InstField sid cid 0) = Right field) ->
         (0 give : readNode t TUnit r [v] InstReturn = Right ret) ->
         (0 law : HeadSteps sid cid con field ret (mkTermNode t r [x] InstReturn).node) ->
         Rule PhPostArrays plain (MkFnGraph fn name TBool r [con,field,ret] [MkRegionNode r Nothing RgnFnBody args [] [u,v] t])
                    (MkFnGraph fn name TBool r [(mkTermNode t r [x] InstReturn).node]
                               [MkRegionNode r Nothing RgnFnBody args [] [] t])
                    (Sites fn [x,y] [u,v,t] [t])

-- There is no public constructor taking a replacement graph.
export
data Edit : (0 at : Phase) -> (0 plain : List Nat) -> (0 f : FnGraph) -> Type where
  Same : Edit p plain f
  Used : {0 group : Group} -> (g : FnGraph) -> (0 paid : Rule p plain f g group) -> Edit p plain f

export keep : Edit p plain f
keep = Same

export offer : {0 group : Group} -> (g : FnGraph) -> (0 paid : Rule p plain f g group) -> Edit p plain f
offer = Used

data Examined : (0 n : UOpNode) -> Type where
  Fields : (u : UOpId) -> (ty : Ty) -> (r : RegionId) -> (xs : List UOpId) -> (i : Instruction) ->
           (0 eq : readNode u ty r xs i = Right n) -> Examined n

examine : (n : UOpNode) -> Examined n
examine n = Fields n.nodeId n.ty n.home n.src n.instr (allocatedReadback n)

0 exact : {0 x, y : UOpNode} -> Right {a = NodeReadError} x = Right y -> x = y
exact Refl = Refl

export
project : (plain : List Nat) -> (f : FnGraph) -> Maybe (Edit PhPostArrays plain f)
project plain (MkFnGraph fn name TBool r [con,field,ret]
  [MkRegionNode region Nothing RgnFnBody [MkBlockArg x TBool a,MkBlockArg y TBool b] [] [u,v] t]) = do
  let Fields i (TSum sid) h [first,second] (InstCon s cid FreshCell) box = examine con | _ => Nothing
  let Fields j TBool k [p] (InstField s' c 0) read = examine field | _ => Nothing
  let Fields z TUnit l [q] InstReturn give = examine ret | _ => Nothing
  Yes Refl <- pure (decEq [i,j,z,first,second,p,q] [u,v,t,x,y,u,v]) | No _ => Nothing
  Yes Refl <- pure (decEq [region,h,k,l] [r,r,r,r]) | No _ => Nothing
  Yes Refl <- pure (decEq [s,s',c] [sid,sid,cid]) | No _ => Nothing
  Yes apart <- pure (decEq (nub [x,y,u,v,t]) [x,y,u,v,t]) | No _ => Nothing
  IsTrue ok <- pure (decideBool (elem sid plain)) | IsFalse _ => Nothing
  let args = [MkBlockArg x TBool a,MkBlockArg y TBool b]
      out = MkFnGraph fn name TBool r [(mkTermNode t r [x] InstReturn).node] [MkRegionNode r Nothing RgnFnBody args [] [] t]
  let 0 steps : HeadSteps sid cid con field ret (mkTermNode t r [x] InstReturn).node =
        rewrite sym (exact box) in rewrite sym (exact read) in rewrite sym (exact give) in headSteps sid cid r x y u v t
  Just (Used out (Head {x} {y} {a} {b} {sid} {cid} Refl apart ok box read give steps))
project _ _ = Nothing

-- The cursor indexes the unconsumed suffix and the actual reversed result.
-- Skipping or entering without change shares the old body. Only a rule
-- can add a group, and every group names exactly the slot it discharges.
data Sweep : (0 at : Phase) -> (0 plain : List Nat) -> (0 stable, task : FnGraph -> Type) ->
             (0 input, rest, rev : List FnGraph) -> (0 groups : List Group) -> Type where
  Begin : Sweep p plain a b xs xs [] []
  Skipped : (0 prev : Sweep p plain a b xs (f :: fs) acc ds) -> (0 why : a f) ->
            Sweep p plain a b xs fs (f :: acc) ds
  Kept : (0 prev : Sweep p plain a b xs (f :: fs) acc ds) -> (0 job : b f) ->
         Sweep p plain a b xs fs (f :: acc) ds
  Changed : (0 prev : Sweep p plain a b xs (f :: fs) acc ds) -> (0 job : b f) -> (0 rule : Rule p plain f g d) ->
            Sweep p plain a b xs fs (g :: acc) (d :: ds)

-- No closure table alone is insufficient. Preparation can still pack
-- sparse ids, remove owned formals or project a memo capture.
export
defuncIdle : UIRModule -> Bool
defuncIdle m = null m.closures && allList (allList (closedTys Functions) . snd) m.sums &&
               allList ready m.fns
  where
    settled : RegionNode -> Bool
    settled r = case r.kind of
      RgnLambda => False
      RgnMemo => null r.args
      RgnFnBody => not (anyList (\a => a.argMode == Owned) r.args)
      _ => True
    ready : FnGraph -> Bool
    ready f = allList settled f.regions && packedSource f && allClosed Functions f &&
              allList (allowedInPhase PhPostDefunc . (.op)) f.nodes

-- Every pull consumes a build and an index. Even with no pulls, an
-- exchange or update owes a move check. Reuse the worker's exact demand.
export
arrayWork : FnGraph -> Maybe (Nat, List UOpId)
arrayWork f = scan f.nodes 0 0 []
  where
    scan : List UOpNode -> Nat -> Nat -> List UOpId -> Maybe (Nat, List UOpId)
    scan [] b r us = case (min b r, us) of
      (0, []) => Nothing
      job => Just job
    scan (n :: ns) b r us = case n.op of
      OpArrayBuild => scan ns (S b) r us
      OpArrayIndex => scan ns b (S r) us
      OpExchange => scan ns b r (n.nodeId :: us)
      OpArrayUpdate => scan ns b r (n.nodeId :: us)
      _ => scan ns b r us

-- Joining edges requires the same world, target, phase and entire middle
-- module. The two sparse group lists stay in their own coordinate systems.
export
data Revision : {0 world : Type} -> (0 w : world) -> (0 hw : HwTarget) ->
                (0 p, q : Phase) -> (0 before, after : UIRModule) -> Type where
  Still : Revision w hw p p m m
  Chain : (0 left : Revision w hw p q x y) -> (0 right : Revision w hw q r y z) -> Revision w hw p r x z
  Bodies : {0 m : UIRModule} -> (0 trace : Sweep p (copied hw m) a b m.fns [] rev groups) ->
           Revision w hw p p m ({ fns := reverse rev } m)
  NoClosures : (0 v : VerifiedModule PhPreDefunc imports) -> (0 idle : defuncIdle v.mod = True) ->
               Revision w hw PhPreDefunc PhPostDefunc v.mod v.mod
  NoPulls : {0 m : UIRModule} -> (0 idle : allList (isNothing . arrayWork) m.fns = True) ->
            Revision w hw PhPostDefunc PhPostArrays m m

export
0 alreadyClosed : (v : VerifiedModule PhPreDefunc imports) -> defuncIdle v.mod = True -> out = v.mod ->
                  Revision w hw PhPreDefunc PhPostDefunc v.mod out
alreadyClosed v idle Refl = NoClosures v idle

export
0 noArrayWork : (m : UIRModule) -> allList (isNothing . arrayWork) m.fns = True ->
                Revision w hw PhPostDefunc PhPostArrays m m
noArrayWork m idle = NoPulls idle

export
0 unchanged : Revision w hw p p m m
unchanged = Still

export
0 compose : Revision w hw p q x y -> Revision w hw q r y z -> Revision w hw p r x z
compose first second = Chain first second

public export
record Completed {0 world : Type} (0 w : world) (0 hw : HwTarget) (0 p : Phase) (0 input : UIRModule) where
  constructor Closed
  output : UIRModule
  0 evidence : Revision w hw p p input output

export
followedBy : (first : Completed w hw p input) -> Completed w hw p (output first) -> Completed w hw p input
followedBy (Closed _ left) (Closed out right) = Closed out (compose left right)

-- The only way to extend the cursor for Run is to consume the worker's
-- answer. The proof disappears, including all the unchanged slots.
export
sweep : {0 stable, task : FnGraph -> Type} -> (0 w : world) -> (0 hw : HwTarget) -> (0 p : Phase) -> (input : UIRModule) ->
        (decide : (f : FnGraph) -> ST s (Verdict (stable f) (task f))) ->
        (worker : (f : FnGraph) -> task f -> ST s (Edit p (copied hw input) f)) ->
        (changed : FnId -> ST s ()) -> ST s (Completed w hw p input)
sweep {stable} {task} w hw p input decide worker changed = walk input.fns [] Begin
  where
    walk : (fs, acc : List FnGraph) -> {0 ds : List Group} ->
           (0 trace : Sweep p (copied hw input) stable task input.fns fs acc ds) -> ST s (Completed w hw p input)
    walk [] acc trace = pure (Closed ({ fns := reverse acc } input) (Bodies trace))
    walk (f :: fs) acc trace = decide f >>= \case
      Reuse why => walk fs (f :: acc) (Skipped trace why)
      Run job => worker f job >>= \case
        Same => walk fs (f :: acc) (Kept trace job)
        Used g rule => changed f.fnId >> walk fs (g :: acc) (Changed trace job rule)
