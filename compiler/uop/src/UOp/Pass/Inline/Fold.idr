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

record JoinState (0 s : Type) where
  constructor MkJoinState
  nm      : STMap UOpId s UOpNode
  ps      : STMap UOpId s BlockArg
  rm      : STMap RegionId s RegionNode
  subst   : STMap UOpId s UOpId
  split   : STSet RegionId s
  nCapRef : STRef s (Bound Definitions)
  readers : STMap UOpId s (List UOpId)
  incoming : STMap RegionId s (List UOpNode)
  sizes   : STMap RegionId s Nat

receiver : JoinState s -> RegionNode -> UOpId -> ST s Receiver
receiver st r arg = do
  let keep = Direct r.rgnId
  let ([t], []) = (r.stmts, r.decls) | _ => pure keep
  -- Unscheduled expressions also belong to the selector's scope.
  Just 2 <- lookupST st.sizes r.rgnId | _ => pure keep
  Just tag <- lookupST st.nm t | _ => pure keep
  True <- pure (tag.instr == InstTag && tag.src == [arg]) | False => pure keep
  Just [u] <- lookupST st.readers t | _ => pure keep
  True <- pure (u == r.term) | False => pure keep
  Just term <- lookupST st.nm u | _ => pure keep
  let InstSwitch arms d = term.instr | _ => pure keep
  pure (SelectTag t arms d)

record Transfer where
  constructor SendFields
  jump : UOpNode
  target : RegionId
  tag : Nat
  fields : List (Ty, UOpId)

resolveFieldST : JoinState s -> UOpId -> ST s (Maybe UOpId)
resolveFieldST st u =
  ifST !(containsST st.subst u)
    (do cap <- readSTRef st.nCapRef
        vis <- newSTBitSet cap
        map (either (const Nothing) Just) (resolveChainST cap st.subst vis (const (pure True)) u))
    (pure (Just u))

-- Only the box is disposable. Its arguments stay in their original
-- schedule and travel on precisely the edge which used to carry it.
transfer : ConstructorRows -> JoinState s -> Nat -> Receiver -> UOpNode -> ST s (Maybe Transfer)
transfer rows st sid dest jump = do
  let [u] = jump.src | _ => pure Nothing
  Just n <- lookupST st.nm u | _ => pure Nothing
  Just [use] <- lookupST st.readers u | _ => pure Nothing
  True <- pure (use == jump.nodeId && n.home == jump.home) | False => pure Nothing
  let Just (MkPayload c fs _ _) = matchPayload rows sid n | Nothing => pure Nothing
  Just resolved <- mapStrictST (\(t, v0) => do
    True <- pure (independentValue t) | False => pure Nothing
    Just v <- resolveFieldST st v0 | Nothing => pure Nothing
    Just ty <- lookupValueTyST st.nm st.ps v | Nothing => pure Nothing
    okMode <- map (maybe True (\a => a.argMode /= Unique)) (lookupST st.ps v)
    pure (if ty == t && okMode then Just (t, v) else Nothing)) fs
    | Nothing => pure Nothing
  let to = case dest of Direct r => r; SelectTag _ arms d => dispatch (cast c) arms d
  pure (Just (SendFields jump to c resolved))

-- Require one constructor per destination, including the default. No
-- mutation of the graph or its identifier supply until all uses agree.
openInput : ConstructorRows -> JoinState s -> Nat -> (RegionNode, BlockArg, Nat) -> ST s Nat
openInput rows st count (r, a, sid) = do
  Just js@(_ :: _ :: _) <- lookupST st.incoming r.rgnId | _ => pure count
  Just uses <- lookupST st.readers a.argId | Nothing => pure count
  dest <- receiver st r a.argId
  Just edges <- mapStrictST (transfer rows st sid dest) js | Nothing => pure count
  let shapes = SM.fromList (map (\e => (e.target, e)) edges)
      (targets, projections) = case dest of
        Direct j => ([j], uses)
        SelectTag t arms d => (switchTargets arms d, filter (/= t) uses)
  True <- pure (allList (\e => map (.tag) (SM.lookup e.target shapes) == Just e.tag) edges)
    | False => pure count
  next <- newSTRef !(readSTRef st.nCapRef)
  Just forms <- mapStrictST (\j => do
    let Just edge = SM.lookup j shapes | Nothing => pure Nothing
    Just b <- lookupST st.rm j | Nothing => pure Nothing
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
    Just n <- lookupST st.nm u | _ => pure Nothing
    let InstField s0 c i = n.instr | _ => pure Nothing
    let Just (k, args) = SM.lookup n.home params | Nothing => pure Nothing
    let Just p = slotAt i args | Nothing => pure Nothing
    pure (if s0 == sid && c == k && p.argTy == n.ty then Just (u, p.argId) else Nothing)) projections
    | Nothing => pure count
  writeSTRef st.nCapRef !(readSTRef next)
  forEachST fields (\(u, v) => do
    insertST st.subst u v
    whenJustST !(lookupST st.readers u) (\rs => do
      modifyST st.readers v (\old => Just (rs ++ fromMaybe [] old))
      deleteST st.readers u))
  forEachST forms (\(b, _) => do
    ss <- filterListST (map not . containsST st.subst) b.stmts
    let dropped = minus (length b.stmts) (length ss)
    whenST (dropped > 0) (modifyST st.sizes b.rgnId (map (\n => minus n dropped)))
    insertST st.rm b.rgnId (retainBindings b ss)
    forEachST b.args (\arg => insertST st.ps arg.argId arg))
  deleteST st.incoming r.rgnId
  forEachST edges (\e => do
    let newJump = (mkTermNode e.jump.nodeId e.jump.home (map Builtin.snd e.fields) (InstJump e.target)).node
    insertST st.nm e.jump.nodeId newJump
    consNatMap st.incoming e.target newJump
    case e.jump.src of
      [oldCon] => forEachST e.fields (\(_, v) =>
        modifyST st.readers v (\old => Just (e.jump.nodeId :: filter (/= oldCon) (fromMaybe [] old))))
      _ => forEachST e.fields (\(_, v) => consNatMap st.readers v e.jump.nodeId))
  case dest of
    Direct _ => pure ()
    SelectTag _ _ _ => do
      setBitST st.split r.rgnId
      whenJustST r.parent (\pId => whenJustST !(lookupST st.rm pId) (\parent => do
        ds <- mapListST (\(at, j) => pure (if j == r.rgnId then map (at,) targets else [(at, j)])) parent.decls
        insertST st.rm pId ({ decls := concat ds } parent)))
  pure (S count)

-- All edits mutate `nm`/`ps`/`rm`/`subst`/`split`/`nCapRef` in place,
-- introducing only fresh block arguments. Phase 2 reads the updated tables.
export
openJoinsInPlaceST : ConstructorRows -> STMap UOpId s UOpNode -> STMap UOpId s BlockArg ->
                     STMap RegionId s RegionNode -> STMap UOpId s UOpId -> STSet RegionId s ->
                     STRef s (Bound Definitions) -> FnGraph -> ST s Nat
openJoinsInPlaceST rows nm ps rm subst split nCapRef g = do
  let eligible : RegionNode -> Maybe (RegionNode, BlockArg, Nat)
      eligible r = case (r.kind, r.args) of
        (RgnJoin, [a@(MkBlockArg _ (TSum sid) mode)]) =>
          if mode == Unique then Nothing else Just (r, a, sid)
        _ => Nothing
      candidates = mapMaybe eligible g.regions
  False <- pure (null candidates) | True => pure 0
  nCap <- readSTRef nCapRef
  let rCap = regionCapacity g
  st <- pure (MkJoinState nm ps rm subst split nCapRef !(newSTTable nCap) !(newSTTable rCap) !(newSTTable rCap))
  forEachST g.nodes (\n => do
    indexReaders st.readers n
    modifyST st.sizes n.home (Just . S . fromMaybe 0)
    case n.instr of InstJump j => consNatMap st.incoming j n; _ => pure ())
  foldListST (openInput rows st) 0 candidates
