-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Constructor payloads, join arguments and switch splicing.
module UOp.Pass.Inline.Fold

import Data.DPair
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Inline.Graph
import UOp.Pass.Rewrite.Pure
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- Calls and jumps agree on what a constructor supplies. The consumer
-- decides separately whether those values can cross its boundary.
public export
data ConstructorPayload : (0 rows : ConstructorRows) -> (0 sid : Nat) -> (0 nd : UOpNode) -> Type where
  MkPayload : (c : Nat) -> (fs : List (Ty, UOpId)) ->
              (0 _ : fieldsAt rows sid c = Just (map Builtin.fst fs)) ->
              (0 _ : (map Builtin.snd fs = nd.src,
                      Either (nd.instr = InstCon sid c FreshCell)
                             (fs = [], nd.instr = InstConst (CAtom sid c)))) ->
              ConstructorPayload rows sid nd

pairFields : (ts : List Ty) -> (us : List UOpId) ->
             Maybe (Subset (List (Ty, UOpId)) (\fs => (map Builtin.fst fs = ts, map Builtin.snd fs = us)))
pairFields [] [] = Just (Element [] (Refl, Refl))
pairFields (t :: ts) (u :: us) = do
  Element fs facts <- pairFields ts us
  Just (Element ((t, u) :: fs) (cong (t ::) (Builtin.fst facts), cong (u ::) (Builtin.snd facts)))
pairFields _ _ = Nothing

export
matchPayload : (rows : ConstructorRows) -> (sid : Nat) -> (n : UOpNode) ->
               Maybe (ConstructorPayload rows sid n)
matchPayload rows sid n with (n.instr) proof ins
  _ | InstConst (CAtom s c) with (decNat s sid)
    _ | No _ = Nothing
    _ | Yes same with (fieldsAt rows sid c) proof shape
      _ | Just [] with (n.src) proof args
        _ | [] = Just (MkPayload c [] shape
                        (sym args, Right (Refl, trans ins (cong (\i => InstConst (CAtom i c)) same))))
        _ | _ :: _ = Nothing
      _ | _ = Nothing
  _ | InstCon s c FreshCell with (decNat s sid)
    _ | No _ = Nothing
    _ | Yes same with (fieldsAt rows sid c) proof shape
      _ | Nothing = Nothing
      _ | Just ts = do
        Element fs facts <- pairFields ts n.src
        Just (MkPayload c fs (trans shape (cong Just (sym (Builtin.fst facts))))
                (Builtin.snd facts, Left (trans ins (cong (\i => InstCon i c FreshCell) same))))
  _ | _ = Nothing

export
knownTag : UOpNode -> Nat -> UOpNode
knownTag nd cid = mkConstNode nd.nodeId nd.home (CBits W32 Unsigned (cast cid))

-- A tail splice always continues in the surviving region. Even a run of
-- nested constant switches therefore needs just one lookup per home.
export
movedHome : STMap RegionId s RegionId -> RegionId -> ST s RegionId
movedHome moves r = lookupNatMapOr moves r r

export
movedParent : STMap RegionId s RegionId -> RegionNode -> ST s RegionNode
movedParent moves rn = do
  let Just p = rn.parent | Nothing => pure rn
  Just owner <- lookupST moves p | Nothing => pure rn
  pure (reparentRegion (Just owner) rn)

export
spliceArm : STMap RegionId s RegionId -> STMap RegionId s RegionNode ->
            RegionId -> RegionId -> ST s (Maybe (List SpineItem, UOpId))
spliceArm moves regions into arm = do
  Just r <- lookupST regions arm | Nothing => pure Nothing
  let Just p = r.parent | Nothing => pure Nothing
  owner <- movedHome moves p
  let True = arm /= into && null r.args && owner == into | False => pure Nothing
  let Right body = orderedSpine r | Left _ => pure Nothing
  insertST moves arm into
  deleteST regions arm
  pure (Just (body, r.term))

-- A direct consumer receives one product. A consumer consisting solely
-- of a tag switch distributes products to its existing child regions.
data Receiver = Direct RegionId | SelectTag UOpId (List (Integer, RegionId)) RegionId

record JoinIndex (0 s : Type) where
  constructor IndexJoins
  defs : STMap UOpId s Definition
  readers : STMap UOpId s (List UOpId)
  incoming : STMap RegionId s (List UOpNode)
  blocks : STMap RegionId s RegionNode
  sizes : STMap RegionId s Nat

receiver : JoinIndex s -> RegionNode -> UOpId -> ST s Receiver
receiver ix r arg = do
  let keep = Direct r.rgnId
  let ([t], []) = (r.stmts, r.decls) | _ => pure keep
  -- Unscheduled expressions also belong to the selector's scope.
  Just 2 <- lookupST ix.sizes r.rgnId | _ => pure keep
  Just (Result tag) <- lookupST ix.defs t | _ => pure keep
  True <- pure (tag.instr == InstTag && tag.src == [arg]) | False => pure keep
  Just [u] <- lookupST ix.readers t | _ => pure keep
  True <- pure (u == r.term) | False => pure keep
  Just (Result term) <- lookupST ix.defs u | _ => pure keep
  let InstSwitch arms d = term.instr | _ => pure keep
  pure (SelectTag t arms d)

record Transfer where
  constructor SendFields
  jump : UOpNode
  target : RegionId
  tag : Nat
  fields : List (Ty, UOpId)

-- Only the box is disposable. Its arguments stay in their original
-- schedule and travel on precisely the edge which used to carry it.
transfer : ConstructorRows -> JoinIndex s -> Nat -> Receiver -> UOpNode -> ST s (Maybe Transfer)
transfer rows ix sid dest jump = do
  let [u] = jump.src | _ => pure Nothing
  Just (Result n) <- lookupST ix.defs u | _ => pure Nothing
  Just [use] <- lookupST ix.readers u | _ => pure Nothing
  True <- pure (use == jump.nodeId && n.home == jump.home) | False => pure Nothing
  let Just (MkPayload c fs _ _) = matchPayload rows sid n | Nothing => pure Nothing
  True <- allListST (\(t, v) => do
    True <- pure (independentValue t) | False => pure False
    Just def <- lookupST ix.defs v | Nothing => pure False
    pure (defTy def == t && case def of Argument _ a => a.argMode /= Unique; Result _ => True)) fs
    | False => pure Nothing
  let to = case dest of Direct r => r; SelectTag _ arms d => dispatch (cast c) arms d
  pure (Just (SendFields jump to c fs))

record JoinEdits (0 s : Type) where
  constructor Pending
  fresh : STRef s (Bound Definitions)
  labels : STMap RegionId s RegionNode
  split : STMap RegionId s (List RegionId)
  jumps : STMap UOpId s UOpNode
  subst : STMap UOpId s UOpId

-- Require one constructor per destination, including the default. No
-- mutation of the graph or its identifier supply until all uses agree.
openInput : ConstructorRows -> JoinIndex s -> JoinEdits s -> Nat ->
            (RegionNode, BlockArg, Nat) -> ST s Nat
openInput rows ix out count (r, a, sid) = do
  Just js@(_ :: _ :: _) <- lookupST ix.incoming r.rgnId | _ => pure count
  Just uses <- lookupST ix.readers a.argId | Nothing => pure count
  dest <- receiver ix r a.argId
  Just edges <- mapStrictST (transfer rows ix sid dest) js | Nothing => pure count
  let shapes = SM.fromList (map (\e => (e.target, e)) edges)
      (targets, projections) = case dest of
        Direct j => ([j], uses)
        SelectTag t arms d => (switchTargets arms d, filter (/= t) uses)
  True <- pure (allList (\e => map (.tag) (SM.lookup e.target shapes) == Just e.tag) edges)
    | False => pure count
  next <- newSTRef !(readSTRef out.fresh)
  Just forms <- mapStrictST (\j => do
    let Just edge = SM.lookup j shapes | Nothing => pure Nothing
    Just b <- lookupST ix.blocks j | Nothing => pure Nothing
    True <- pure (case dest of
      Direct _ => True
      SelectTag _ _ _ => b.kind == RgnSwitchArm && null b.args && b.parent == Just r.rgnId)
      | False => pure Nothing
    start <- readSTRef next
    let args = freshArgs start (map (\(t, _) => (t, a.argMode)) edge.fields)
    writeSTRef next (spanning (.argId) start args)
    pure (Just ({kind := RgnJoin, parent := r.parent, args := args} b, edge.tag))) targets
    | Nothing => pure count
  let params = SM.fromList (map (\(b, c) => (b.rgnId, (c, slotsOf b.args))) forms)
  Just fields <- mapStrictST (\u => do
    Just (Result n) <- lookupST ix.defs u | _ => pure Nothing
    let InstField s0 c i = n.instr | _ => pure Nothing
    let Just (k, args) = SM.lookup n.home params | Nothing => pure Nothing
    let Just p = slotAt i args | Nothing => pure Nothing
    pure (if s0 == sid && c == k && p.argTy == n.ty then Just (u, p.argId) else Nothing)) projections
    | Nothing => pure count
  writeSTRef out.fresh !(readSTRef next)
  forEachST fields (\(u, v) => insertST out.subst u v)
  forEachST forms (\(b, _) => insertST out.labels b.rgnId b)
  forEachST edges (\e => insertST out.jumps e.jump.nodeId
    (mkTermNode e.jump.nodeId e.jump.home (map Builtin.snd e.fields) (InstJump e.target)).node)
  case dest of
    Direct _ => pure ()
    SelectTag _ _ _ => insertST out.split r.rgnId targets
  pure (S count)

-- All edits use original identities, introducing only fresh block
-- arguments. Ordinary compaction retires dead cells and carries origins.
export
openJoinInputsST : ConstructorRows -> FnGraph -> ST s (FnGraph, Nat)
openJoinInputsST rows g = do
  let eligible : RegionNode -> Maybe (RegionNode, BlockArg, Nat)
      eligible r = case (r.kind, r.args) of
        (RgnJoin, [a@(MkBlockArg _ (TSum sid) mode)]) =>
          if mode == Unique then Nothing else Just (r, a, sid)
        _ => Nothing
      candidates = mapMaybe eligible g.regions
  False <- pure (null candidates) | True => pure (g, 0)
  let nCap = definitionCapacity g
      rCap = regionCapacity g
  ix <- pure (IndexJoins !(newSTTable nCap) !(newSTTable nCap) !(newSTTable rCap)
                         !(newSTTable rCap) !(newSTTable rCap))
  forEachST g.regions (\r => do
    insertST ix.blocks r.rgnId r
    forEachST r.args (\a => insertST ix.defs a.argId (Argument r.rgnId a)))
  forEachST g.nodes (\n => do
    insertST ix.defs n.nodeId (Result n)
    indexReaders ix.readers n
    modifyST ix.sizes n.home (Just . S . fromMaybe 0)
    case n.instr of InstJump j => consNatMap ix.incoming j n; _ => pure ())
  out <- pure (Pending !(newSTRef nCap) !(newSTTable rCap) !(newSTTable rCap)
                       !(newSTTable nCap) !(newSTTable nCap))
  count <- foldListST (openInput rows ix out) 0 candidates
  False <- pure (count == 0) | True => pure (g, 0)
  ns <- mapListST (\n => do
    False <- containsST out.split n.home | True => pure Nothing
    False <- containsST out.subst n.nodeId | True => pure Nothing
    v <- lookupNatMapOr out.jumps n.nodeId n
    inputs <- remapSrcM (\u => lookupNatMapOr out.subst u u) v.src
    pure (Just (withNodeSrc v inputs))) g.nodes
  rs <- mapListST (\r => do
    False <- containsST out.split r.rgnId | True => pure Nothing
    b <- lookupNatMapOr out.labels r.rgnId r
    ds <- mapListST (\(at, j) => map (map (at,)) (lookupNatMapOr out.split j [j])) b.decls
    ss <- filterListST (map not . containsST out.subst) b.stmts
    pure (Just (retainBindings ({decls := concat ds} b) ss))) g.regions
  pure (withGraphBody (catMaybes ns) (catMaybes rs) g, count)
