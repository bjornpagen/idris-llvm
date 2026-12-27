-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A TRMC destination is a single missing field in a fresh constructor.
||| Its owner can move up a constructor chain before the next iteration.
module UOp.Pass.Destination

import Concurrent.Parallel
import Data.Bits
import Data.Fin
import Data.List
import Data.List1
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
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
  guard (sumHasHeapCell layout.repr)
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
  exits : Maybe (FnId, FnId)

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
  roots : List1 FnId
  graph : FnGraph
  scope : Scope
  nodes : DenseIndex UOpId (UOpNode, Nat)
  callees : Callees
  handoff : Maybe Handoff

instruction : Body -> UOpId -> Check (UOpNode, Nat)
instruction b u = maybe (Left (ErrUnverifiedCredit u CFMissingDestinationInstr)) Right
                        (denseLookup u b.nodes)

step : Body -> Bool -> Progress -> UOpId -> Check Progress
step b active state u = do
  (n, uses) <- instruction b u
  let result = b.graph.retTy
      safe = ordinary b.scope n.src
      invalid : Check Progress
      invalid = Left (ErrUnverifiedCredit u CFInvalidDestinationUse)
  case (state, n.instr, n.src) of
    (Clear, InstCon _ _ (OpenFields _ _), _) =>
      if safe && active && uses == 2 then Right (Fresh n) else invalid
    (Clear, InstReuse _ _ (OpenReuse _ _ _), _) =>
      if safe && active && uses == 2 then Right (Fresh n) else invalid
    (Fresh cell, InstHole (HoleField i), [c]) => do
      let badOpen : Check (Nat, Nat, Bits64)
          badOpen = Left (ErrUnverifiedCredit u CFInvalidDestinationUse)
      (sid, cid, mask) <- case cell.instr of
        InstCon s k (OpenFields m _) => Right (s, k, m)
        InstReuse s k (OpenReuse _ keep m) =>
          if prim__and_Bits64 keep m == 0 then Right (s, k, m) else badOpen
        _ => badOpen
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
    (Clear, InstCall callee, r :: h :: rest) =>
      if safe then Right Clear else do
        (Just row, Worker root cursor) <- pure (b.handoff, b.scope) | _ => invalid
        if row.wrapper == Just u && map fst row.exits == Just callee &&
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
workerTarget : Body -> FnId -> Maybe Ty
workerTarget b callee = do
  sig <- lookupCallee callee b.callees
  r :: h :: _ <- pure sig.params | _ => Nothing
  guard (workerHead r h && (isJust b.handoff || fst r == sig.retTy) && not (elem callee b.roots))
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
    (True, Worker root h, InstTailCall callee, _, xs) =>
      case (b.handoff, state, xs) of
        (Just row, Clear, _) => case SM.lookup t.nodeId row.saved of
          Just p => p == (root, h) && clean xs
          Nothing => direct root h callee xs
        (Just row, Filled, [r]) => r == root && map snd row.exits == Just callee
        _ => direct root h callee xs
    (True, Worker _ _, InstReturn, Clear, _) => isJust (b.handoff >>= wrapper)
    (True, Entry, InstTailCall callee, Open cell field _, r :: next :: rest) =>
      workerTarget b callee == Just cell.ty && r == cell.nodeId && next == field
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

    direct : UOpId -> UOpId -> FnId -> List UOpId -> Bool
    direct root h callee (r :: next :: rest) =
      let same = callee == maybe b.graph.fnId fst (b.handoff >>= exits)
          handoff = case (b.handoff >>= exits, state) of
            (Nothing, Clear) => workerTarget b callee == Just b.graph.retTy
            _ => False
      in (same || handoff) && r == root && forwards h next && ordinary b.scope rest
    direct _ _ _ _ = False

isHole : Ty -> Bool
isHole (THolePtr _) = True
isHole _ = False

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

scopeOf : List1 FnId -> Maybe Handoff -> FnGraph -> DenseIndex UOpId (UOpNode, Nat) -> Check Scope
scopeOf roots lifted fg nodes = do
  Just root <- pure (lookupRegion fg.root fg.regions)
    | Nothing => Left (ErrUnverifiedEntry fg.root CFMissingDestinationEntry)
  let invalid : Check Scope
      invalid = Left (ErrUnverifiedCredit root.term CFInvalidDestinationEntry)
      worker = \(r, h) => if exposedRoot roots fg then invalid else Right (Worker r h)
  Nothing <- pure (lifted >>= \row => row.resume <|> map snd (workerInput fg))
    | Just pair => worker pair
  let isEntryDup : UOpId -> UOpId -> Bool
      isEntryDup holeId d = case denseLookup d nodes of
        Just (dn, _) => dn.instr == InstDup && all (\v => v /= holeId && any (\a => a.argId == v) root.args) dn.src
        Nothing => False
  case (root.stmts, root.decls, root.args) of
    (u :: dups, [(dOff, k)], _) => do
      True <- pure (dOff == S (length dups) && all (isEntryDup u) dups) | False => invalid
      Just (n, _) <- pure (denseLookup u nodes) | Nothing => invalid
      (InstHole HoleRoot, [], True) <- pure (n.instr, n.src, n.ty == THolePtr fg.retTy) | _ => invalid
      Just (t, _) <- pure (denseLookup root.term nodes) | Nothing => invalid
      (InstJump dest, x :: xs) <- pure (t.instr, t.src) | _ => invalid
      Just loop <- pure (lookupRegion k fg.regions) | Nothing => invalid
      h :: _ <- pure loop.args | _ => invalid
      let scope = Local k u h.argId
      if loop.kind == RgnLoop && k == dest && x == u && ordinary scope xs &&
         argSpec h == (n.ty, Owned) then Right scope else invalid
    (_, [], _) => maybe (Right Entry) worker (workerPair fg)
    _ => invalid

-- Each terminal names a single transfer. This is read backing for that
-- edge alone, never a credit, a spill or part of the loop invariant.
Payloads : Type
Payloads = SS.SortedSet (UOpId, UOpId)

inspect : LayoutTable -> List1 FnId -> Callees -> Maybe Handoff -> FnGraph -> Check Payloads
inspect layouts roots sigs lifted fg = do
  let (ns, regions) = runST (\s => do
        uses <- countNodeUsesTableST {s} (definitionCapacity fg) fg.nodes
        rs <- fromListNatMap (regionCapacity fg) (map (\r => (r.rgnId, r)) fg.regions)
        returns <- computeFnRetRgnsST rs fg.regions (regionCapacity fg)
        nodes <- mapListST (\n => map (n,) (map (fromMaybe 0) (readIdTable uses n.nodeId))) fg.nodes
        blocks <- mapListST (\r => do active <- testBitST returns r.rgnId; pure (r, active)) fg.regions
        pure (denseFromKeyed (nodeId . fst) nodes, blocks))
  scope <- scopeOf roots lifted fg ns
  let b = InBody layouts roots fg scope ns sigs lifted
  foldlM (\_, n => case n.instr of
    InstHole _ => Right ()
    InstFrameOp FrameFieldLoad _ => if isHole n.ty && not (maybe False (\h => elem n.nodeId h.restored) lifted)
      then Left (ErrUnverifiedCredit n.nodeId CFUnpairedDestinationLoad) else Right ()
    _ => if isHole n.ty || (floatingRecipe n && not (ordinary scope n.src))
           then Left (ErrUnverifiedCredit n.nodeId CFDestinationEscapesScope)
           else Right ()) () fg.nodes
  foldlM (block b) SS.empty regions
  where
    block : Body -> Payloads -> (RegionNode, Bool) -> Check Payloads
    block b held (rn, active) = do
      let bad = Left (ErrUnverifiedCredit rn.term CFIncompleteDestinationTransfer)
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

-- A node can carry a destination in its result or manipulate one without
-- returning it. An open constructor still owes a field to the caller.
public export
data Event = Release | Dispose | Shallow | Pending | Skip

public export
event : Ty -> Instruction -> Event
event (THolePtr _) _ = Pending
event _ (InstCon _ _ (OpenFields _ _)) = Pending
event _ (InstHole _) = Pending
event _ (InstReset ReleaseFields) = Release
event _ (InstReset (TakeFields _ _)) = Shallow
event _ (InstDrop DropFull) = Dispose
event _ _ = Skip

public export
opens : Event -> Bool
opens Pending = True
opens _ = False

public export
0 Ordinary : UOpNode -> Type
Ordinary n = opens (event n.ty n.instr) = False

public export
shallowReset : Event -> Bool
shallowReset Shallow = True
shallowReset _ = False

public export
takesFields : UOpNode -> Bool
takesFields n = shallowReset (event n.ty n.instr)

hasHoleBinder : FnGraph -> Bool
hasHoleBinder g = isHole g.retTy || any (any (isHole . argTy) . args) g.regions

0 NoDestination : FnGraph -> Type
NoDestination g = (hasHoleBinder g = False, All (\n => Ordinary n) g.nodes)

-- Only a shallow reset needs a tag. Keep its exact source order, even
-- when a destination forces the full initialization check.
public export
record PendingChecks (0 g : FnGraph) where
  constructor Surveyed
  ordinaryRows : ErasedDec (All (\n => Ordinary n) g.nodes)
  shallowResets : List UOpNode
  0 exactResets : filter Destination.takesFields g.nodes = shallowResets

export
pendingChecks : (g : FnGraph) -> PendingChecks g
pendingChecks g = go g.nodes [] id id Refl
  where
    go : (xs, acc : List UOpNode) ->
         (0 build : All (\n => Ordinary n) xs -> All (\n => Ordinary n) g.nodes) ->
         (0 skip : All (\n => Ordinary n) g.nodes -> All (\n => Ordinary n) xs) ->
         (0 kept : filter Destination.takesFields g.nodes =
                   reverseOnto (filter Destination.takesFields xs) acc) -> PendingChecks g
    go [] acc build _ kept = Surveyed (EYes (build [])) (reverseOnto [] acc) kept
    go (n :: rest) acc build skip kept with (event n.ty n.instr) proof tag
      _ | Pending =
        Surveyed (ENo (\all => case skip all of yes :: _ => absurd (trans (sym (cong opens tag)) yes)))
                 (reverseOnto (filter Destination.takesFields rest) acc) kept
      _ | Shallow = go rest (n :: acc) (\tail => build (cong opens tag :: tail))
                          (\all => case skip all of _ :: tail => tail) kept
      _ | Release = go rest acc (\tail => build (cong opens tag :: tail))
                          (\all => case skip all of _ :: tail => tail) kept
      _ | Dispose = go rest acc (\tail => build (cong opens tag :: tail))
                          (\all => case skip all of _ :: tail => tail) kept
      _ | Skip = go rest acc (\tail => build (cong opens tag :: tail))
                       (\all => case skip all of _ :: tail => tail) kept

checkedRows : (g : FnGraph) -> ErasedDec (All (\n => Ordinary n) g.nodes) -> ErasedDec (NoDestination g)
checkedRows g rows with (hasHoleBinder g)
  _ | True = ENo (\e => absurd (fst e))
  _ | False = case rows of
    EYes yes => EYes (Refl, yes)
    ENo bad => ENo (\e => bad (snd e))

destinationFree : (g : FnGraph) -> PendingChecks g -> ErasedDec (NoDestination g)
destinationFree g facts = checkedRows g facts.ordinaryRows

-- The credit checker can charge a take to the completed root only on
-- this graph. A detached function cannot certify its incoming worker edges.
export
data Destinations : (0 g : FnGraph) -> Type where
  Closed : (0 none : NoDestination g) -> Destinations g
  Checked : (held : Payloads) -> (0 ok : inspect table roots sigs lifted g = Right held) -> Destinations g

export
anchored : Destinations g -> UOpNode -> UOpId -> Bool
anchored (Closed _) _ _ = False
anchored (Checked held _) t u = SS.contains (t.nodeId, u) held

export
relocated : LayoutTable -> List1 FnId -> Callees -> Handoff -> (g : FnGraph) -> PendingChecks g ->
            Either OwnershipError (Destinations g)
relocated table roots sigs row g facts with (destinationFree g facts)
  _ | EYes evidence = Right (Closed evidence)
  _ | ENo _ with (inspect table roots sigs (Just row) g) proof ok
    _ | Left err = Left err
    _ | Right held = Right (Checked held ok)

initialGate : (g : FnGraph) -> ErasedDec (NoDestination g) ->
          (Destinations g -> Either OwnershipError ()) -> Either OwnershipError ()
initialGate g found check with (found)
  _ | ENo _ = Left (ErrOwnershipInFunction g.fnName
                    (ErrUnverifiedEntry g.root CFDestinationsNeedLinkedCheck))
  _ | EYes evidence = case check (Closed evidence) of
    Left err => Left (ErrOwnershipInFunction g.fnName err)
    Right () => Right ()

export
initialRow : (g : FnGraph) -> (Destinations g -> Either OwnershipError ()) -> Either OwnershipError ()
initialRow g check = initialGate g (destinationFree g (pendingChecks g)) check

export
measuredRow : (g : FnGraph) -> ErasedDec (All (\n => Ordinary n) g.nodes) ->
              (Destinations g -> Either OwnershipError ()) -> Either OwnershipError ()
measuredRow g rows check = initialGate g (checkedRows g rows) check

0 unique : (p,q : a = b) -> p = q
unique Refl Refl = Refl

0 agreeRows : (p,q : All (\n => Ordinary n) xs) -> p = q
agreeRows [] [] = Refl
agreeRows (t :: a) (u :: b) = rewrite unique t u in rewrite agreeRows a b in Refl

0 agree : (g : FnGraph) -> (l,r : ErasedDec (NoDestination g)) ->
          (check : Destinations g -> Either OwnershipError ()) ->
          initialGate g l check = initialGate g r check
agree g (ENo _) (ENo _) check = Refl
agree g (EYes x) (ENo no) _ = void (no x)
agree g (ENo no) (EYes y) _ = void (no y)
agree g (EYes (t,x)) (EYes (u,y)) check =
  rewrite unique t u in rewrite agreeRows x y in Refl

export
0 measuredExactly : (g : FnGraph) -> (rows : ErasedDec (All (\n => Ordinary n) g.nodes)) ->
                    (check : Destinations g -> Either OwnershipError ()) ->
                    measuredRow g rows check = initialRow g check
measuredExactly g rows check = agree g (checkedRows g rows) (destinationFree g (pendingChecks g)) check

named : String -> Check a -> Either (String, OwnershipError) a
named name (Left err) = Left (name, err)
named _ (Right v) = Right v

0 failedRow : {0 err : OwnershipError} -> the (Check ()) (Left err) = Right () -> Void
failedRow Refl impossible

-- Structural and operand typing come from the linked graph. Verify the
-- residual linear protocol before any frame transformation hides edges.
export
linkedRow : LayoutTable -> List1 FnId -> Callees -> (g : FnGraph) -> PendingChecks g ->
            (Destinations g -> Either OwnershipError a) -> Either (String, OwnershipError) a
linkedRow layouts roots sigs g facts check with (destinationFree g facts)
  _ | EYes evidence = named g.fnName (check (Closed evidence))
  _ | ENo _ with (inspect layouts roots sigs Nothing g) proof ok
    _ | Left err = Left (g.fnName, err)
    _ | Right held = named g.fnName (check (Checked held ok))

-- An early success already excludes open destinations. Reuse it only
-- for the identical charge operation, on this exact function.
export
0 initialPaid : (layouts : LayoutTable) -> (roots : List1 FnId) -> (sigs : Callees) ->
                (g : FnGraph) -> (check : Destinations g -> Either OwnershipError ()) ->
                initialRow g check = Right () -> linkedRow layouts roots sigs g (pendingChecks g) check = Right ()
initialPaid layouts roots sigs g check paid with (destinationFree g (pendingChecks g))
  _ | ENo _ = void (failedRow paid)
  _ | EYes evidence with (check (Closed evidence))
    _ | Left _ = void (failedRow paid)
    _ | Right () = Refl
