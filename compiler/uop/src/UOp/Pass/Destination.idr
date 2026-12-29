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
import Data.SortedMap as SM
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Pass.Inline.Util
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Pass.Tail.Loop

%default total

storedField : LayoutTable -> Nat -> Nat -> Nat -> Ty -> Maybe FieldSlot
storedField layouts sid cid i ty = do
  layout <- findSum sid layouts
  guard (sumHasHeapCell layout.repr)
  ctor <- findCtor cid layout
  slot <- findLogicalField i ctor
  guard (slot.ty == ty && slot.byteSize /= 0)
  pure slot

-- Unchanged reuse fields do not receive their operand and cannot hold a new child.
-- Fail closed for field indices >= 64 (beyond the 64-bit mask width).
export
enclosingField : LayoutTable -> UOpNode -> UOpNode -> Maybe (Nat, List UOpId)
enclosingField layouts cell child = do
  (sid, cid, skip, fields) <- case (cell.instr, cell.src) of
    (InstCon s c FreshCell, fs) => Just (s, c, the Bits64 0, fs)
    (InstReuse s c plan, _ :: fs) => Just (s, c, reuseMask plan, fs)
    _ => Nothing
  guard (cell.ty == TSum sid)
  i <- findStmtIdx child.nodeId fields
  k <- natToFin i 64
  guard (not (testBit skip k))
  _ <- storedField layouts sid cid i child.ty
  pure (i, fields)

-- Field transfer records and shared constructor-tag inference.

public export
record FieldTransfer where
  constructor Transfer
  fieldIdx     : Nat
  projectionId : UOpId
  dupId        : UOpId

export
transferSlots : LayoutTable -> KnownTag -> List FieldSlot
transferSlots layouts kt = filter (requiresCredit layouts . (.ty)) (ctorFields kt.ctor)

public export
transferred : Nat -> List FieldTransfer -> Maybe UOpId
transferred i xs = map projectionId (find (\x => x.fieldIdx == i) xs)

||| Infer proven non-atom heap constructor tag for `xId` inside `rgnId` via
||| direct producers, single-ctor sums, explicit switch arms, and sole default arms.
public export
inferKnownTagST : LayoutTable -> STMap UOpId s UOpNode -> STMap UOpId s BlockArg -> STMap RegionId s RegionNode ->
                  Nat -> RegionId -> UOpId -> ST s (Maybe KnownTag)
inferKnownTagST layouts nMap args rMap maxSteps rgnId xId = do
  Just (TSum sid) <- lookupValueTyST nMap args xId | _ => pure Nothing
  producer <- lookupST nMap xId
  False <- pure (maybe False isImmortalVal producer) | True => pure Nothing
  let Just si = findSum sid layouts | Nothing => pure Nothing
  cid <- knownCtorIdST si (lookupST nMap) (lookupST rMap) maxSteps rgnId xId
  pure (cid >>= mkKnownTag layouts sid)

export
destinationMask : LayoutTable -> Nat -> Nat -> Nat -> Ty -> Maybe Bits64
destinationMask layouts sid cid i ty = do
  k <- natToFin i 64
  _ <- storedField layouts sid cid i ty
  pure (shiftL 1 k)

data Scope = Entry | Local RegionId UOpId UOpId | Worker UOpId UOpId

public export
record Handoff where
  constructor Handover
  resume      : Maybe (UOpId, UOpId)
  saved       : SM.SortedMap UOpId (UOpId, UOpId)
  -- The worker receives the destination at the call, but its result comes
  -- back through the sentinel slot. The call itself returns unit.
  wrapper     : Maybe (UOpId, UOpId)
  restored    : List UOpId
  exits       : Maybe (FnId, FnId)
  expectedRet : Maybe Ty

public export
localOnly : Handoff
localOnly = Handover Nothing SM.empty Nothing [] Nothing Nothing

current : Scope -> Maybe UOpId
current Entry = Nothing
current (Local _ _ h) = Just h
current (Worker _ h) = Just h

ordinary : Scope -> List UOpId -> Bool
ordinary Entry _ = True
ordinary (Local _ root h) xs = not (elem root xs || elem h xs)
ordinary (Worker root h) xs = not (elem root xs || elem h xs)

data Progress = Clear | Fresh UOpNode | Open UOpNode UOpId (List UOpId)
              | Advanced UOpId (List UOpId) | Filled | Taken UOpId

Check : Type -> Type
Check = Either OwnershipError

record Body where
  constructor InBody
  layouts : LayoutTable
  roots   : List1 FnId
  graph   : FnGraph
  scope   : Scope
  nodes   : DenseIndex UOpId (UOpNode, Nat)
  regions : DenseIndex RegionId RegionNode
  callees : Callees
  handoff : Maybe Handoff

instruction : Body -> UOpId -> Check (UOpNode, Nat)
instruction b u = maybe (Left (ErrUnverifiedCredit u CFMissingDestinationInstr)) Right
                        (denseLookup u b.nodes)

step : Body -> Bool -> Progress -> UOpId -> Check Progress
step b active state u = do
  (n, uses) <- instruction b u
  let safe = ordinary b.scope n.src
      invalid : Check Progress
      invalid = Left (ErrUnverifiedCredit u CFInvalidDestinationUse)
  case (state, n.instr, n.src) of
    (Clear, InstCon _ _ (OpenFields _ _), _) =>
      if safe && active && uses == 2 then Right (Fresh n) else invalid
    (Clear, InstReuse _ _ (OpenReuse _ _ _), _) =>
      if safe && active && uses == 2 then Right (Fresh n) else invalid
    (Fresh cell, InstHole (HoleField i), [c]) => do
      let badOpen = Left (ErrUnverifiedCredit u CFInvalidDestinationUse)
      (sid, cid, mask) <- case cell.instr of
        InstCon s k (OpenFields m _) => Right (s, k, m)
        InstReuse s k (OpenReuse _ keep m) =>
          if prim__and_Bits64 keep m == 0 then Right (s, k, m) else badOpen
        _ => badOpen
      THolePtr payload <- pure n.ty | _ => invalid
      if c == cell.nodeId && uses == 1 && payload == fromMaybe b.graph.retTy (b.handoff >>= (.expectedRet)) &&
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
    (Clear, InstFrameOp FrameFieldStore _, [base, val]) =>
      if safe then Right Clear else do
        (Just row, Worker root cursor) <- pure (b.handoff, b.scope) | _ => invalid
        Just region <- pure (denseLookup n.home b.regions) | Nothing => invalid
        if ordinary b.scope [base] && (val == root || val == cursor) &&
           SM.lookup region.term row.saved == Just (root, cursor)
          then Right Clear else invalid
    (Clear, InstCall callee, r :: h :: rest) =>
      if safe then Right Clear else do
        (Just row, Worker root cursor) <- pure (b.handoff, b.scope) | _ => invalid
        if map fst row.wrapper == Just u && map fst row.exits == Just callee &&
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

workerTarget : Body -> FnId -> Maybe Ty
workerTarget b callee = do
  sig <- lookupCallee callee b.callees
  r :: h :: _ <- pure sig.params | _ => Nothing
  guard (workerHead r h && fst r == fromMaybe sig.retTy (b.handoff >>= (.expectedRet)) && not (elem callee b.roots))
  pure (fst r)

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
    (True, Worker _ _, InstReturn, Clear, [v]) =>
      map snd (b.handoff >>= (.wrapper)) == Just v && clean [v]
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

scopeOf : List1 FnId -> Maybe Handoff -> FnGraph -> DenseIndex UOpId (UOpNode, Nat) ->
           DenseIndex RegionId RegionNode -> Check Scope
scopeOf roots lifted fg nodes regIdx = do
  Just root <- pure (denseLookup fg.root regIdx)
    | Nothing => Left (ErrUnverifiedEntry fg.root CFMissingDestinationEntry)
  let invalid = Left (ErrUnverifiedCredit root.term CFInvalidDestinationEntry)
      worker = \(r, h) => if exposedRoot roots fg then invalid else Right (Worker r h)
  Nothing <- pure (lifted >>= \row => row.resume <|> map snd (workerInput fg))
    | Just pair => worker pair
  let isEntryDup : UOpId -> UOpId -> Bool
      isEntryDup holeId d = case denseLookup d nodes of
        Just (dn, _) => dn.instr == InstDup && allList (\v => v /= holeId && anyList (\a => a.argId == v) root.args) dn.src
        Nothing => False
  case (root.stmts, root.decls, root.args) of
    (u :: dups, [(dOff, k)], _) => do
      True <- pure (dOff == S (length dups) && allList (isEntryDup u) dups) | False => invalid
      Just (n, _) <- pure (denseLookup u nodes) | Nothing => invalid
      (InstHole HoleRoot, [], True) <- pure (n.instr, n.src, n.ty == THolePtr fg.retTy) | _ => invalid
      Just (t, _) <- pure (denseLookup root.term nodes) | Nothing => invalid
      (InstJump dest, x :: xs) <- pure (t.instr, t.src) | _ => invalid
      Just loop <- pure (denseLookup k regIdx) | Nothing => invalid
      h :: _ <- pure loop.args | _ => invalid
      let scope = Local k u h.argId
      if loop.kind == RgnLoop && k == dest && x == u && ordinary scope xs &&
         argSpec h == (n.ty, Owned) then Right scope else invalid
    (_, [], _) => maybe (Right Entry) worker (workerPair fg)
    _ => invalid

-- A transfer keeps the constructor's fields readable. A crash instead
-- consumes the current destination, never reading the unfilled field.
-- Only a split worker also carries a credit for its unfinished root.
data Passage = Carries (SS.SortedSet UOpId) | AbortLocal UOpId | AbortWorker UOpId UOpId

Payloads : Type
Payloads = SM.SortedMap UOpId Passage

inspect : LayoutTable -> List1 FnId -> Callees -> Maybe Handoff -> FnGraph -> Check Payloads
inspect layouts roots sigs lifted fg = do
  let (ns, regions) = runST (\s => do
        uses <- countNodeUsesTableST {s} (definitionCapacity fg) fg.nodes
        rs <- fromListNatMap (regionCapacity fg) (map (\r => (r.rgnId, r)) fg.regions)
        returns <- computeFnRetRgnsST rs fg.regions (regionCapacity fg)
        nodes <- mapListST (\n => map (n,) (map (fromMaybe 0) (readIdTable uses n.nodeId))) fg.nodes
        blocks <- mapListST (\r => map (r,) (testBitST returns r.rgnId)) fg.regions
        pure (denseFromKeyed (nodeId . fst) nodes, blocks))
  let regIdx = denseFromKeyed (.rgnId) fg.regions
  scope <- scopeOf roots lifted fg ns regIdx
  let b = InBody layouts roots fg scope ns regIdx sigs lifted
  foldlM (\_, n => case n.instr of
    InstHole _ => Right ()
    InstFrameOp FrameFieldLoad _ => if isHole n.ty && not (maybe False (\h => elem n.nodeId h.restored) lifted)
      then Left (ErrUnverifiedCredit n.nodeId CFUnpairedDestinationLoad) else Right ()
    _ => if isHole n.ty || (floatingRecipe n && not (ordinary scope n.src))
           then Left (ErrUnverifiedCredit n.nodeId CFDestinationEscapesScope)
           else Right ()) () fg.nodes
  foldlM (block b) SM.empty regions
  where
    onlyJoins : DenseIndex RegionId RegionNode -> RegionNode -> Bool
    onlyJoins regIdx rn = allList (\(_, rid) => maybe False (\r => r.kind == RgnJoin) (denseLookup rid regIdx)) rn.decls

    block : Body -> Payloads -> (RegionNode, Bool) -> Check Payloads
    block b held (rn, active) = do
      let bad = Left (ErrUnverifiedCredit rn.term CFIncompleteDestinationTransfer)
      False <- pure (anyList (\a => isHole a.argTy && current b.scope /= Just a.argId) rn.args)
        | True => bad
      -- Only a Local entry header (already validated by scopeOf) may skip its body.
      -- Lifted Worker roots with imported RgnJoin declarations are checked in full.
      let skipLocal = case b.scope of
            Local _ _ _ => rn.rgnId == fg.root && not (null rn.decls)
            _ => False
      if skipLocal then Right held else do
        let declsOk = null rn.decls || (rn.rgnId == fg.root && isJust b.handoff && onlyJoins b.regions rn)
        True <- pure declsOk | False => bad
        end <- foldlM (step b active) Clear rn.stmts
        (t, _) <- instruction b rn.term
        True <- pure (finish b active end t) | False => bad
        let recordExit = \exit => SM.insert rn.term exit held
        Right $ case (end, active, t.instr, b.scope) of
          (Open _ _ fields, _, _, _) => recordExit (Carries (SS.fromList fields))
          (Advanced _ fields, _, _, _) => recordExit (Carries (SS.fromList fields))
          (Clear, True, InstCrash _ _, Local _ _ h) => recordExit (AbortLocal h)
          (Clear, True, InstCrash _ _, Worker root h) => recordExit (AbortWorker root h)
          _ => held

public export
data Event = Release | Dispose | Shallow | Pending | Skip

public export
event : Ty -> Instruction -> Event
event (THolePtr _) _ = Pending
event _ (InstCon _ _ (OpenFields _ _)) = Pending
event _ (InstReuse _ _ (OpenReuse _ _ _)) = Pending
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
takesFields : UOpNode -> Bool
takesFields n = case event n.ty n.instr of
  Shallow => True
  _ => False

hasHoleBinder : FnGraph -> Bool
hasHoleBinder g = isHole g.retTy || anyList (anyList (isHole . argTy) . args) g.regions

0 NoDestination : FnGraph -> Type
NoDestination g = (hasHoleBinder g = False, All (\n => Ordinary n) g.nodes)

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

-- Bind Destinations explicitly to (table, roots, sigs, lifted) so proofs
-- checked against a different LayoutTable or Handoff cannot be reused.
export
data Destinations : (0 table : LayoutTable) -> (0 roots : List1 FnId) ->
                    (0 sigs : Callees) -> (0 lifted : Maybe Handoff) -> (0 g : FnGraph) -> Type where
  Closed  : {0 roots : List1 FnId} -> (0 none : NoDestination g) -> Destinations table roots sigs lifted g
  Checked : {0 roots : List1 FnId} -> (held : Payloads) -> (0 ok : inspect table roots sigs lifted g = Right held) ->
            Destinations table roots sigs lifted g

export
anchored : {0 roots : List1 FnId} -> Destinations table roots sigs lifted g -> UOpNode -> UOpId -> Bool
anchored (Closed _) _ _ = False
anchored (Checked held _) t u = case SM.lookup t.nodeId held of
  Just (Carries fields) => SS.contains u fields
  _ => False

export
abortCredits : {0 roots : List1 FnId} -> Destinations table roots sigs lifted g -> UOpId -> List UOpId
abortCredits (Closed _) _ = []
abortCredits (Checked held _) term = case SM.lookup term held of
  Just (AbortLocal h) => [h]
  Just (AbortWorker root h) => [root, h]
  _ => []

export
relocated : (table : LayoutTable) -> (roots : List1 FnId) -> (sigs : Callees) ->
            (row : Handoff) -> (g : FnGraph) -> PendingChecks g ->
            Either OwnershipError (Destinations table roots sigs (Just row) g)
relocated table roots sigs row g facts with (checkedRows g facts.ordinaryRows)
  _ | EYes evidence = Right (Closed evidence)
  _ | ENo _ with (inspect table roots sigs (Just row) g) proof ok
    _ | Left err = Left err
    _ | Right held = Right (Checked held ok)

export
initialRow : {0 table : LayoutTable} -> {0 roots : List1 FnId} -> {0 sigs : Callees} ->
             (g : FnGraph) -> (Destinations table roots sigs Nothing g -> Either OwnershipError ()) ->
             Either OwnershipError ()
initialRow g check with (checkedRows g (pendingChecks g).ordinaryRows)
  _ | ENo _ = Left (ErrOwnershipInFunction g.fnName (ErrUnverifiedEntry g.root CFDestinationsNeedLinkedCheck))
  _ | EYes evidence = either (Left . ErrOwnershipInFunction g.fnName) Right (check (Closed evidence))

export
linkedRow : (layouts : LayoutTable) -> (roots : List1 FnId) -> (sigs : Callees) ->
            (g : FnGraph) -> PendingChecks g ->
            (Destinations layouts roots sigs Nothing g -> Either OwnershipError a) ->
            Either (String, OwnershipError) a
linkedRow layouts roots sigs g facts check with (checkedRows g facts.ordinaryRows)
  _ | EYes evidence = either (\e => Left (g.fnName, e)) Right (check (Closed evidence))
  _ | ENo _ with (inspect layouts roots sigs Nothing g) proof ok
    _ | Left err = Left (g.fnName, err)
    _ | Right held = either (\e => Left (g.fnName, e)) Right (check (Checked held ok))

public export
0 initialPaid : (table : LayoutTable) -> (roots : List1 FnId) -> (sigs : Callees) ->
                (g : FnGraph) -> (check : Destinations table roots sigs Nothing g -> Either OwnershipError ()) ->
                initialRow {table} {roots} {sigs} g check = Right () ->
                linkedRow table roots sigs g (pendingChecks g) check = Right ()
initialPaid table roots sigs g check eq with (checkedRows g (pendingChecks g).ordinaryRows)
  _ | ENo _ = absurd eq
  _ | EYes evidence with (check (Closed evidence))
    _ | Left _ = absurd eq
    _ | Right () = Refl
