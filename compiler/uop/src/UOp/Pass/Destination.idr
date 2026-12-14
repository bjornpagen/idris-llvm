-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A TRMC destination is a single missing field in a fresh constructor.
||| Its owner can move up a constructor chain before the next iteration.
module UOp.Pass.Destination

import Data.Bits
import Data.Fin
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Pass.Demand
import UOp.Pass.InlineUtil
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Pass.TailLoop

%default total

storedField : LayoutTable -> Nat -> Nat -> Nat -> Ty -> Maybe FieldSlot
storedField layouts sid cid i ty = do
  layout <- findSum sid layouts
  ctor <- findCtor cid layout
  slot <- findLogicalField i ctor
  guard (slot.ty == ty && slot.byteSize /= 0)
  pure slot

-- An unchanged reuse field does not receive its operand. It cannot carry
-- a newly constructed child, even when their types and sizes agree.
export
enclosingField : LayoutTable -> UOpNode -> UOpNode -> Maybe (Nat, List UOpId)
enclosingField layouts cell child = do
  (sid, cid, skip, fields) <- case (cell.instr, cell.src) of
    (InstCon s c FreshCell, fs) => Just (s, c, the Bits64 0, fs)
    (InstReuse s c plan, _ :: fs) => Just (s, c, reuseMask plan, fs)
    _ => Nothing
  guard (cell.ty == TSum sid)
  i <- findStmtIdx child.nodeId fields
  guard (maybe True (\k => not (testBit skip k)) (natToFin i 64))
  _ <- storedField layouts sid cid i child.ty
  pure (i, fields)

export
destinationMask : LayoutTable -> Nat -> Nat -> Nat -> Ty -> Maybe Bits64
destinationMask layouts sid cid i ty = do
  k <- natToFin i 64
  _ <- storedField layouts sid cid i ty
  pure (shiftL 1 k)

-- A loop starts with its stack slot empty. Each iteration owns exactly
-- one outstanding destination, initially the stack slot itself. A worker
-- instead receives a private, partially built root and its outstanding
-- destination together. Neither part may be observed by general code.
data Scope = Entry | Local RegionId UOpId UOpId | Worker UOpId UOpId

-- A split can forward a destination through a wrapper call, suspend the
-- pair in one checked frame, or bind it in a different parameter order.
public export
record Handoff where
  constructor Handover
  resume : Maybe (UOpId, UOpId)
  saved : SM.SortedMap UOpId (UOpId, UOpId)
  wrapper : Maybe UOpId
  restored : List UOpId
  exits : Maybe (String, String)

public export
localOnly : Handoff
localOnly = Handover Nothing SM.empty Nothing [] Nothing

current : Scope -> Maybe UOpId
current Entry = Nothing
current (Local _ _ h) = Just h
current (Worker _ h) = Just h

ordinary : Scope -> List UOpId -> Bool
ordinary Entry _ = True
ordinary (Local _ root h) xs = not (elem root xs || elem h xs)
ordinary (Worker root h) xs = not (elem root xs || elem h xs)

-- The payload moves with the partial cell. Its initialized fields
-- remain readable at the handoff that keeps this root alive.
data Progress = Clear | Fresh UOpNode | Open UOpNode UOpId (List UOpId)
              | Advanced UOpId (List UOpId) | Filled | Taken UOpId

Check : Type -> Type
Check = Either OwnershipError

record Body where
  constructor InBody
  layouts : LayoutTable
  graph : FnGraph
  scope : Scope
  nodes : DenseIndex (UOpNode, Nat)
  callees : Callees
  handoff : Maybe Handoff

instruction : Body -> UOpId -> Check (UOpNode, Nat)
instruction b u = maybe (Left (ErrUnverifiedCredit u "missing destination instruction")) Right
                        (denseLookup u b.nodes)

step : Body -> Bool -> Progress -> UOpId -> Check Progress
step b active state u = do
  (n, uses) <- instruction b u
  let result = b.graph.retTy
      safe = ordinary b.scope n.src
      invalid : Check Progress
      invalid = Left (ErrUnverifiedCredit u "invalid TRMC constructor or destination use")
  case (state, n.instr, n.src) of
    (Clear, InstCon _ _ (OpenFields _ _), _) =>
      if safe && active && uses == 2 then Right (Fresh n) else invalid
    (Fresh cell, InstHole (HoleField i), [c]) => do
      InstCon sid cid (OpenFields mask _) <- pure cell.instr | _ => invalid
      THolePtr payload <- pure n.ty | _ => invalid
      if c == cell.nodeId && uses == 1 && (isJust b.handoff || payload == result) &&
         cell.ty == TSum sid && destinationMask b.layouts sid cid i payload == Just mask
        then Right (Open cell u cell.src) else invalid
    (_, InstHole HoleFill, [h, v]) => do
      True <- pure (active && current b.scope == Just h && ordinary b.scope [v]) | False => invalid
      case state of
        Clear => Right Filled
        Open cell next payload => if cell.nodeId == v then Right (Advanced next payload) else invalid
        _ => Left (ErrDoubleHoleFillStatic h)
    (Filled, InstHole HoleTake, [h]) => case b.scope of
      Local _ root _ => if h == root && uses == 1 then Right (Taken u) else invalid
      _ => invalid
    (_, InstHole HoleTake, [h]) => Left (ErrPrematureHoleTake h)
    (_, InstHole _, _) => invalid
    (Clear, InstFrameOp FrameFieldStore _, _) =>
      if safe then Right Clear else do
        (Just row, Worker root cursor) <- pure (b.handoff, b.scope) | _ => invalid
        Just region <- pure (lookupRegion n.home b.graph.regions) | Nothing => invalid
        if SM.lookup region.term row.saved == Just (root, cursor) then Right Clear else invalid
    (Clear, InstCall name, r :: h :: rest) =>
      if safe then Right Clear else do
        (Just row, Worker root cursor) <- pure (b.handoff, b.scope) | _ => invalid
        if row.wrapper == Just u && map fst row.exits == Just name &&
           root == r && cursor == h && ordinary b.scope rest then Right Clear else invalid
    _ => case state of
      Clear => if safe then Right Clear else invalid
      Open cell next payload => do
        True <- pure (safe && uses == 1) | False => invalid
        Just (i, fields) <- pure (enclosingField b.layouts n cell) | Nothing => invalid
        Right (Open n next (removeAt i fields ++ payload))
      _ => invalid

workerHead : (Ty, OwnershipMode) -> (Ty, OwnershipMode) -> Bool
workerHead (r, Owned) h = h == (THolePtr r, Owned)
workerHead _ _ = False

-- Frame dispatch can change a worker's result, but never its destination pair.
workerTarget : Body -> String -> Maybe Ty
workerTarget b name = do
  sig <- SM.lookup name b.callees
  r :: h :: _ <- pure sig.params | _ => Nothing
  guard (workerHead r h && (isJust b.handoff || fst r == sig.retTy))
  pure (fst r)

-- Switch arms are checked independently in the same incoming scope.
-- Returning discharges a root. Only a back edge may keep it unfinished.
finish : Body -> Bool -> Progress -> UOpNode -> Bool
finish b active state t =
  let clean = ordinary b.scope in
  case (active, b.scope, t.instr, state, t.src) of
    (True, Local _ _ _, InstReturn, Taken u, [v]) => u == v
    (True, Worker root _, InstReturn, Filled, [v]) => root == v
    (True, Local label _ h, InstJump dest, _, next :: rest) =>
      dest == label && forwards h next && clean rest
    (True, Worker root h, InstTailCall name, _, xs) =>
      case (b.handoff, state, xs) of
        (Just row, Clear, _) => case SM.lookup t.nodeId row.saved of
          Just p => p == (root, h) && clean xs
          Nothing => direct root h name xs
        (Just row, Filled, [r]) => r == root && map snd row.exits == Just name
        _ => direct root h name xs
    (True, Worker _ _, InstReturn, Clear, _) => isJust (b.handoff >>= wrapper)
    (True, Entry, InstTailCall name, Open cell field _, r :: next :: rest) =>
      workerTarget b name == Just cell.ty && r == cell.nodeId && next == field
    (_, _, InstSwitch _ _, Clear, _) => clean t.src
    (_, _, InstCrash _ _, Clear, _) => clean t.src
    (False, _, _, Clear, _) => clean t.src
    (_, Entry, _, Clear, _) => True
    _ => False
  where
    forwards : UOpId -> UOpId -> Bool
    forwards h next = case state of
      Clear => h == next
      Advanced dest _ => dest == next
      _ => False

    direct : UOpId -> UOpId -> String -> List UOpId -> Bool
    direct root h name (r :: next :: rest) =
      name == maybe b.graph.fnName fst (b.handoff >>= exits)
        && r == root && forwards h next && ordinary b.scope rest
    direct _ _ _ _ = False

isHole : Ty -> Bool
isHole (THolePtr _) = True
isHole _ = False

export
workerInput : FnGraph -> Maybe (Ty, (UOpId, UOpId))
workerInput fg = do
  r :: h :: _ <- fg.rootArgs | _ => Nothing
  guard (workerHead (argSpec r) (argSpec h))
  pure (r.argTy, r.argId, h.argId)

export
workerPair : FnGraph -> Maybe (UOpId, UOpId)
workerPair fg = do
  (ty, pair) <- workerInput fg
  guard (ty == fg.retTy)
  pure pair

scopeOf : String -> FnGraph -> DenseIndex (UOpNode, Nat) -> Check Scope
scopeOf entry fg nodes = do
  Just root <- pure (lookupRegion fg.root fg.regions)
    | Nothing => Left (ErrUnverifiedCredit fg.root "missing destination entry")
  let invalid : Check Scope
      invalid = Left (ErrUnverifiedCredit root.term "invalid TRMC entry or public worker")
  case (root.stmts, root.decls, root.args) of
    ([u], [(1, k)], _) => do
      Just (n, _) <- pure (denseLookup u nodes) | Nothing => invalid
      (InstHole HoleRoot, [], True) <- pure (n.instr, n.src, n.ty == THolePtr fg.retTy) | _ => invalid
      Just (t, _) <- pure (denseLookup root.term nodes) | Nothing => invalid
      (InstJump dest, x :: xs) <- pure (t.instr, t.src) | _ => invalid
      Just loop <- pure (lookupRegion k fg.regions) | Nothing => invalid
      h :: _ <- pure loop.args | _ => invalid
      let scope = Local k u h.argId
      if loop.kind == RgnLoop && k == dest && x == u && ordinary scope xs &&
         argSpec h == (n.ty, Owned) then Right scope else invalid
    (_, [], r :: h :: _) =>
      if isJust (workerPair fg) then if exposedRoot entry fg then invalid else Right (Worker r.argId h.argId)
      else Right Entry
    (_, [], _) => Right Entry
    _ => invalid

-- Each terminal names a single transfer. This is read backing for that
-- edge alone, never a credit, a spill or part of the loop invariant.
Payloads : Type
Payloads = SS.SortedSet (UOpId, UOpId)

inspect : LayoutTable -> String -> Callees -> Maybe Handoff -> FnGraph -> Check Payloads
inspect layouts entry sigs lifted fg = do
  let (ns, regions) = runST (\s => do
        uses <- countNodeUsesTableST {s} (definitionCapacity fg) fg.nodes
        rs <- fromListNatMap (length fg.regions) (map (\r => (r.rgnId, r)) fg.regions)
        returns <- computeFnRetRgnsST rs fg.regions (regionCapacity fg)
        nodes <- mapListST (\n => do count <- readIdTableOr uses n.nodeId 0; pure (n, count)) fg.nodes
        blocks <- mapListST (\r => do active <- testBitST returns r.rgnId; pure (r, active)) fg.regions
        pure (denseFromKeyed (nodeId . fst) nodes, blocks))
  scope <- case lifted of
    Nothing => scopeOf entry fg ns
    Just row => case row.resume <|> map snd (workerInput fg) of
      Just (r, h) => Right (Worker r h)
      Nothing => scopeOf entry fg ns
  let b = InBody layouts fg scope ns sigs lifted
  foldlM (\_, n => case n.instr of
    InstHole _ => Right ()
    InstFrameOp FrameFieldLoad _ => if isHole n.ty && not (maybe False (\h => elem n.nodeId h.restored) lifted)
      then Left (ErrUnverifiedCredit n.nodeId "unpaired destination load") else Right ()
    _ => if isHole n.ty || (floatingRecipe n && not (ordinary scope n.src))
           then Left (ErrUnverifiedCredit n.nodeId "destination escapes its scope")
           else Right ()) () fg.nodes
  foldlM (block b) SS.empty regions
  where
    block : Body -> Payloads -> (RegionNode, Bool) -> Check Payloads
    block b held (rn, active) = do
      let bad = Left (ErrUnverifiedCredit rn.term "incomplete TRMC destination transfer")
      False <- pure (any (\a => isHole a.argTy && current b.scope /= Just a.argId) rn.args)
        | True => bad
      if rn.rgnId == fg.root && not (null rn.decls) then Right held else do
        True <- pure (null rn.decls) | False => bad
        end <- foldlM (step b active) Clear rn.stmts
        (t, _) <- instruction b rn.term
        True <- pure (finish b active end t) | False => bad
        let payload : List UOpId
            payload = case end of
              Open _ _ fields => fields
              Advanced _ fields => fields
              _ => []
        Right (foldl (\acc, field => SS.insert (rn.term, field) acc) held payload)

needs : FnGraph -> Bool
needs g = isHole g.retTy || any (any (isHole . argTy) . args) g.regions ||
          any (\n => isHole n.ty || case n.instr of
            InstCon _ _ (OpenFields _ _) => True
            InstHole _ => True
            _ => False) g.nodes

-- The credit checker can charge a take to the completed root only on
-- this graph. A detached function cannot certify its incoming worker edges.
export
data Destinations : (0 g : FnGraph) -> Type where
  Closed : (0 none : needs g = False) -> Destinations g
  Checked : (held : Payloads) -> (0 ok : inspect table entry sigs lifted g = Right held) -> Destinations g

export
anchored : Destinations g -> UOpNode -> UOpId -> Bool
anchored (Closed _) _ _ = False
anchored (Checked held _) t u = SS.contains (t.nodeId, u) held

export
relocated : LayoutTable -> Callees -> Handoff -> (g : FnGraph) ->
            Either OwnershipError (Destinations g)
relocated table sigs row g with (needs g) proof none
  _ | False = Right (Closed none)
  _ | True with (inspect table "" sigs (Just row) g) proof ok
    _ | Left err = Left err
    _ | Right held = Right (Checked held ok)

export
standalone : (g : FnGraph) -> Either OwnershipError (Destinations g)
standalone g with (needs g) proof none
  _ | False = Right (Closed none)
  _ | True = Left (ErrUnverifiedCredit g.root "destinations need a linked ownership check")

-- Structural and operand typing come from the linked graph. Verify the
-- residual linear protocol before any frame transformation hides edges.
export
verifyDestinations : {0 p : FnGraph -> Type} -> LayoutTable -> (m : UIRModule) ->
                     LinkedProof ph imports m ->
                     ((g : FnGraph) -> Destinations g -> Either OwnershipError (p g)) ->
                     Either (String, OwnershipError) (All p m.fns)
verifyDestinations layouts m linked check =
  go (linkedSignatures linked) m.fns
  where
    verify : Callees -> (g : FnGraph) -> Check (p g)
    verify sigs g with (needs g) proof none
      _ | False = check g (Closed none)
      _ | True with (inspect layouts m.entryName sigs Nothing g) proof ok
        _ | Left err = Left err
        _ | Right held = check g (Checked held ok)

    go : Callees -> (gs : List FnGraph) ->
         Either (String, OwnershipError) (All p gs)
    go _ [] = Right []
    go ws (g :: gs) = do
      Right head <- pure (verify ws g) | Left err => Left (g.fnName, err)
      rest <- go ws gs
      Right (head :: rest)
