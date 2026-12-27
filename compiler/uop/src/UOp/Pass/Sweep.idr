-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Sweep

import Control.Relation
import Control.WellFounded
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Front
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

export planned : (job : Maybe a) -> Verdict (job = Nothing) a
planned Nothing = Reuse Refl
planned (Just work) = Run work

-- Each group names retained operands and both spines in its function.
export
data Group = Sites FnId (List UOpId) (List UOpId) (List UOpId)

public export
plainAt : Maybe LayoutTable -> HwTarget -> UIRModule -> List Nat
plainAt place hw m = mapMaybe (\s => if s.needsRC then Nothing else Just s.sumId)
                               (fromMaybe (computeLayouts m hw) place).sums

public export copied : HwTarget -> UIRModule -> List Nat
copied = plainAt Nothing

-- Both parameters have already been demanded. This logical contraction
-- cannot cross placement even if both tables name the same plain sums.
export
data Rule : (0 place : Maybe LayoutTable) -> (0 at : Phase) -> (0 plain : List Nat) ->
            (0 before, after : FnGraph) -> (0 sites : Group) -> Type where
  Head : {0 args : List BlockArg} ->
         (0 params : args = [MkBlockArg x TBool a, MkBlockArg y TBool b]) ->
         (0 apart : nub [x,y,u,v,t] = [x,y,u,v,t]) ->
         (0 storage : elem sid plain = True) ->
         (0 box : readNode u (TSum sid) r [x,y] (InstCon sid cid FreshCell) = Right con) ->
         (0 read : readNode v TBool r [u] (InstField sid cid 0) = Right field) ->
         (0 give : readNode t TUnit r [v] InstReturn = Right ret) ->
         (0 law : HeadSteps sid cid con field ret (mkTermNode t r [x] InstReturn).node) ->
         Rule Nothing PhPostArrays plain (MkFnGraph fn name TBool r [con,field,ret] [MkRegionNode r Nothing RgnFnBody args [] [u,v] t])
                    (MkFnGraph fn name TBool r [(mkTermNode t r [x] InstReturn).node]
                               [MkRegionNode r Nothing RgnFnBody args [] [] t])
                    (Sites fn [x,y] [u,v,t] [t])

-- There is no public constructor taking a replacement graph.
export
data Edit : (0 place : Maybe LayoutTable) -> (0 at : Phase) -> (0 plain : List Nat) -> (0 f : FnGraph) -> Type where
  Same : Edit place p plain f
  Used : {0 group : Group} -> (g : FnGraph) -> (0 paid : Rule place p plain f g group) -> Edit place p plain f

export keep : Edit place p plain f
keep = Same

export offer : {0 group : Group} -> (g : FnGraph) -> (0 paid : Rule place p plain f g group) -> Edit place p plain f
offer = Used

data Examined : (0 n : UOpNode) -> Type where
  Fields : (u : UOpId) -> (ty : Ty) -> (r : RegionId) -> (xs : List UOpId) -> (i : Instruction) ->
           (0 eq : readNode u ty r xs i = Right n) -> Examined n

examine : (n : UOpNode) -> Examined n
examine n = Fields n.nodeId n.ty n.home n.src n.instr (allocatedReadback n)

0 exact : (n : UOpNode) -> readNode n.nodeId n.ty n.home n.src n.instr = Right m -> m = n
exact n read = case trans (sym read) (allocatedReadback n) of Refl => Refl

export
project : (plain : List Nat) -> (f : FnGraph) -> Maybe (Edit Nothing PhPostArrays plain f)
project plain (MkFnGraph fn name TBool r [con,field,ret]
  [MkRegionNode region Nothing RgnFnBody [MkBlockArg x TBool a,MkBlockArg y TBool b] [] [u,v] t]) = do
  let Fields i (TSum sid) h [first,second] (InstCon s cid FreshCell) box = examine con | _ => Nothing
  let Fields j TBool k [p] (InstField s' c 0) read = examine field | _ => Nothing
  let Fields z TUnit l [q] InstReturn give = examine ret | _ => Nothing
  Yes ids <- pure (decEq [i,j,z,first,second,p,q] [u,v,t,x,y,u,v]) | No _ => Nothing
  Yes homes <- pure (decEq [region,h,k,l] [r,r,r,r]) | No _ => Nothing
  Yes tags <- pure (decEq [s,s',c] [sid,sid,cid]) | No _ => Nothing
  Yes apart <- pure (decEq (nub [x,y,u,v,t]) [x,y,u,v,t]) | No _ => Nothing
  IsTrue ok <- pure (decideBool (elem sid plain)) | IsFalse _ => Nothing
  pure (issue sid cid ids homes tags apart ok box read give)
  where
    issue : (sid, cid : Nat) ->
            (0 ids : [i,j,z,first,second,p,q] = [u,v,t,x,y,u,v]) ->
            (0 homes : [home,h,k,l] = [r,r,r,r]) -> (0 tags : [s,s',c] = [sid,sid,cid]) ->
            (0 apart : nub [x,y,u,v,t] = [x,y,u,v,t]) -> (0 ok : elem sid plain = True) ->
            (0 box : readNode i (TSum sid) h [first,second] (InstCon s cid FreshCell) = Right con) ->
            (0 read : readNode j TBool k [p] (InstField s' c 0) = Right field) ->
            (0 give : readNode z TUnit l [q] InstReturn = Right ret) ->
            Edit Nothing PhPostArrays plain (MkFnGraph fn name TBool r [con,field,ret]
              [MkRegionNode home Nothing RgnFnBody [MkBlockArg x TBool a,MkBlockArg y TBool b] [] [u,v] t])
    issue sid cid Refl Refl Refl apart ok box read give =
      let 0 steps : HeadSteps sid cid con field ret (mkTermNode t r [x] InstReturn).node =
            rewrite exact (allocatedNode u (TSum sid) r [x,y] (InstCon sid cid FreshCell)) box in
            rewrite exact (allocatedNode v TBool r [u] (InstField sid cid 0)) read in
            rewrite exact (mkTermNode t r [v] InstReturn).node give in headSteps sid cid r x y u v t
      in Used (MkFnGraph fn name TBool r [(mkTermNode t r [x] InstReturn).node]
                [MkRegionNode r Nothing RgnFnBody [MkBlockArg x TBool a,MkBlockArg y TBool b] [] [] t])
              (Head {fn} {name} {a} {b} Refl apart ok box read give steps)
project _ _ = Nothing

-- Only a rule changes the consumed slot. The other two cases share the body.
data Sweep : (0 place : Maybe LayoutTable) -> (0 at : Phase) -> (0 plain : List Nat) -> (0 stable, task : FnGraph -> Type) ->
             (0 input, rest, rev : List FnGraph) -> (0 groups : List Group) -> Type where
  Begin : Sweep place p plain a b xs xs [] []
  Kept : (0 prev : Sweep place p plain a b xs (f :: fs) acc ds) -> (0 reason : Verdict (a f) (b f)) ->
         Sweep place p plain a b xs fs (f :: acc) ds
  Changed : (0 prev : Sweep place p plain a b xs (f :: fs) acc ds) -> (0 job : b f) -> (0 rule : Rule place p plain f g d) ->
            Sweep place p plain a b xs fs (g :: acc) (d :: ds)

-- No closure table alone is insufficient. Preparation can still pack
-- sparse ids, remove owned formals or project a memo capture.
export defuncIdle : UIRModule -> Bool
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
export arrayWork : FnGraph -> Maybe (Nat, List UOpId)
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

-- Composition shares a translation, a placement and the entire intermediate module.
export
data Revision : {0 hw : HwTarget} -> {0 imports : RustRegistry} -> (0 src : SourceGraph hw imports) ->
                (0 place : Maybe LayoutTable) -> (0 p, q : Phase) -> (0 before, after : UIRModule) -> Type where
  Still : Revision src place p p m m
  Chain : (0 left : Revision src place p q x y) -> (0 right : Revision src place q r y z) -> Revision src place p r x z
  Bodies : {0 src : SourceGraph hw imports} -> {0 m : UIRModule} -> {0 rev : List FnGraph} ->
           (0 trace : Sweep place p (plainAt place hw m) a b m.fns [] rev groups) ->
           Revision src place p p m (MkUIRModule m.roots m.nextFn m.sums m.closures (reverse rev))
  NoClosures : (0 src : SourceGraph hw imports) -> (0 idle : defuncIdle src.input.mod = True) ->
               Revision src Nothing PhPreDefunc PhPostDefunc src.input.mod src.input.mod
  NoPulls : {0 m : UIRModule} -> (0 idle : allList (Data.Maybe.isNothing . Sweep.arrayWork) m.fns = True) ->
            Revision src Nothing PhPostDefunc PhPostArrays m m

export 0 revisionRoots : {0 x, y : UIRModule} -> Revision src place p q x y -> y.roots = x.roots
revisionRoots Still = Refl
revisionRoots (Chain left right) = trans (revisionRoots right) (revisionRoots left)
revisionRoots (Bodies _) = Refl
revisionRoots (NoClosures _ _) = Refl
revisionRoots (NoPulls _) = Refl

export
0 alreadyClosed : (src : SourceGraph hw imports) -> defuncIdle src.input.mod = True -> out = src.input.mod ->
                  Revision src Nothing PhPreDefunc PhPostDefunc src.input.mod out
alreadyClosed src idle Refl = NoClosures src idle

export
0 noArrayWork : (m : UIRModule) -> allList (Data.Maybe.isNothing . Sweep.arrayWork) m.fns = True ->
                Revision src Nothing PhPostDefunc PhPostArrays m m
noArrayWork m idle = NoPulls idle

export 0 unchanged : Revision src place p p m m
unchanged = Still

export 0 compose : Revision src place p q x y -> Revision src place q r y z -> Revision src place p r x z
compose first second = Chain first second

public export
record Completed (0 src : SourceGraph hw imports) (0 place : Maybe LayoutTable) (0 p : Phase) (0 input : UIRModule) where
  constructor Closed
  output : UIRModule
  0 evidence : Revision src place p p input output

export
followedBy : (first : Completed src place p input) -> Completed src place p (output first) -> Completed src place p input
followedBy (Closed _ left) (Closed out right) = Closed out (compose left right)

-- A run advances only by consuming the worker's answer.
export
sweep : {0 stable, task : FnGraph -> Type} -> (0 src : SourceGraph hw imports) ->
        (0 place : Maybe LayoutTable) -> (0 p : Phase) -> (input : UIRModule) ->
        (decide : (f : FnGraph) -> ST s (Verdict (stable f) (task f))) ->
        (worker : (f : FnGraph) -> task f -> ST s (Edit place p (plainAt place hw input) f)) ->
        (changed : FnId -> ST s ()) -> ST s (Completed src place p input)
sweep {hw} {stable} {task} src place p input decide worker changed = walk input.fns [] Begin
  where
    walk : (fs, acc : List FnGraph) -> {0 ds : List Group} ->
           (0 trace : Sweep place p (plainAt place hw input) stable task input.fns fs acc ds) -> ST s (Completed src place p input)
    walk [] acc trace = pure (Closed (MkUIRModule input.roots input.nextFn input.sums input.closures (reverse acc)) (Bodies trace))
    walk (f :: fs) acc trace = decide f >>= \case
      Reuse why => walk fs (f :: acc) (Kept trace (Reuse why))
      Run job => worker f job >>= \case
        Same => walk fs (f :: acc) (Kept trace (Run job))
        Used g rule => changed f.fnId >> walk fs (g :: acc) (Changed trace job rule)
