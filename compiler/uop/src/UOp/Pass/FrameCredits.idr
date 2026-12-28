-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A saved word transports the residual rights of the suspended call.
||| Link each receipt to the actual save, selected arm and restored binders.
module UOp.Pass.FrameCredits

import Concurrent.Parallel
import Data.DPair
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Pass.Destination
import UOp.Pass.ExpandReuse
import UOp.Pass.FrameCycles
import UOp.Pass.Layout

%hide Linear.ST.(>>)
%default total

-- The verifier can inspect a loan but cannot issue one.
failing "Delivered is private"
  issueOwnLoan : let _ = Delivered in ()

Check : Type -> Type
Check = Either OwnershipError

record View where
  constructor Indexed
  graph : FnGraph
  nodes : DenseIndex UOpId Definition
  blocks : DenseIndex RegionId RegionNode
  cases : SM.SortedMap Integer RegionId
  depth : Nat
  needsOrigins : Bool

index : FnGraph -> View
index g =
  let nodes = indexDefinitions g
      blocks = denseFromKeyed (.rgnId) g.regions
      root = denseLookup g.root blocks
      keys = case root >>= (\r => denseLookup r.term nodes) of
        Just (Result n) => case n.instr of
          InstSwitch arms _ => SM.fromList arms
          _ => SM.empty
        _ => SM.empty
  in Indexed g nodes blocks keys (length g.regions) (any usesOrigin g.nodes)
  where
    usesOrigin : UOpNode -> Bool
    usesOrigin n = case n.instr of
      InstReset (TakeFields _ _) => True
      InstReuse _ _ plan => reuseMask plan /= 0
      _ => False

node : View -> UOpId -> Maybe UOpNode
node g u = case denseLookup u g.nodes of Just (Result n) => Just n; _ => Nothing

root : View -> Maybe RegionNode
root g = denseLookup g.graph.root g.blocks

frameNode : View -> UOpId -> FrameKind -> Nat -> Maybe UOpNode
frameNode g u kind off = do
  n <- node g u
  guard (n.instr == InstFrameOp kind off)
  pure n

frame : View -> UOpId -> FrameKind -> Nat -> Maybe (List UOpId)
frame g u kind off = map (.src) (frameNode g u kind off)

literal : View -> UOpId -> Nat -> Maybe ()
literal g u i = do
  n <- node g u
  guard (n.instr == InstConst (CBits W64 Signed (maskBits W64 (cast i))))

relative : View -> UOpId -> Nat -> UOpId -> Maybe ()
relative g top amount p = do
  (_, [x, k], InstAlu AluSub) <- map viewNode (node g p) | _ => Nothing
  guard (x == top)
  literal g k amount

-- Only the packer can create a layout. Its proof covers bounds and
-- alignment. Here the actual machine operands must agree with that layout.
slots : {0 table : LayoutTable} -> View -> (UOpId -> Maybe ()) -> View -> (UOpId -> Maybe ()) -> Activation table -> Maybe ()
slots writer writeBase reader readBase a = go a.fields a.stores a.actuals a.loads
  where
    go : List (Spill table) -> List UOpId -> List UOpId -> List UOpId -> Maybe ()
    go [] [] [] [] = Just ()
    go (f :: fs) (s :: ss) (x :: xs) (v :: vs) = do
      [p, u] <- frame writer s FrameFieldStore f.offset | _ => Nothing
      load <- frameNode reader v FrameFieldLoad f.offset
      [q] <- pure load.src | _ => Nothing
      actual <- denseLookup u writer.nodes
      guard (u == x && defTy actual == f.ty && load.ty == f.ty)
      writeBase p
      readBase q
      go fs ss xs vs
    go _ _ _ _ = Nothing

-- A physical site can be copied along a shared join. The saving IDs
-- then change, while every copy resumes at the same dispatcher arm.
record Route where
  constructor Routed
  enter, leave : List UOpId
  exitId : UOpId
  params : List UOpId

route : {0 table : LayoutTable} -> SM.SortedMap FnId View -> Activation table -> Maybe Route
route gs a = do
  caller <- SM.lookup a.caller gs
  disp <- SM.lookup a.dispatch gs
  entry <- root disp
  [ret] <- pure entry.args | _ => Nothing
  [top, selector] <- pure entry.stmts | _ => Nothing
  [] <- frame disp top FrameTop 0 | _ => Nothing
  [ptr] <- frame disp selector FrameFieldLoad 0 | _ => Nothing
  relative disp top wordBytes ptr
  sw <- node disp entry.term
  guard (ret.argMode == Owned && sw.src == [selector] && SM.lookup (cast a.tag) disp.cases == Just a.arm)
  arm <- denseLookup a.arm disp.blocks
  out <- node disp arm.term
  site <- node caller a.site
  home <- denseLookup site.home caller.blocks
  let readBase = relative disp top a.bytes
      observed = top :: selector :: arm.stmts
  case a.continuation of
    Sentinel worker => do
      base :: mark :: call :: rest <- pure home.stmts | _ => Nothing
      pop :: loads <- pure (reverse rest) | _ => Nothing
      InstCall callee <- pure site.instr | _ => Nothing
      guard (callee == worker && a.tag == 0 && call == site.nodeId && reverse loads == a.loads &&
             a.stores == arm.stmts && a.actuals == map (const ret.argId) a.stores &&
             caller.graph.retTy == ret.argTy && out.op == OpReturn)
      push caller base mark
      [] <- frame caller pop FramePop a.bytes | _ => Nothing
      slots disp readBase caller (\p => guard (p == base)) a
      pure (Routed (base :: mark :: rest) observed arm.term [])
    action => do
      mark :: rest <- pure (reverse home.stmts) | _ => Nothing
      let (stores, earlier) = splitAt (length a.stores) rest
      base :: _ <- pure earlier | _ => Nothing
      pop :: loads <- pure (reverse arm.stmts) | _ => Nothing
      guard (a.tag /= 0 && site.op == OpTailCall && home.term == a.site &&
             reverse stores == a.stores && reverse loads == a.loads && out.op == OpTailCall)
      push caller base mark
      [] <- frame disp pop FramePop a.bytes | _ => Nothing
      slots caller (\p => guard (p == base)) disp readBase a
      names <- bind action out ret
      pure (Routed (base :: mark :: a.stores) observed arm.term names)
  where
    push : View -> UOpId -> UOpId -> Maybe ()
    push g base mark = do
      [] <- frame g base FramePush a.bytes | _ => Nothing
      [p, k] <- frame g mark FrameFieldStore a.tagOffset | _ => Nothing
      guard (p == base)
      literal g k a.tag

    bind : Continuation -> UOpNode -> BlockArg -> Maybe (List UOpId)
    bind (Continue target) out ret = do
      InstTailCall fn <- pure out.instr | _ => Nothing
      args <- SM.lookup target gs >>= root
      guard (target == fn && out.src == a.loads ++ [ret.argId] &&
             map argSpec args.args == map (\f => (f.ty, slotMode f.role)) a.fields ++ [argSpec ret])
      pure (take (length a.fields) args.params)
    bind Inlined _ _ = Just []
    bind (Sentinel _) _ _ = Nothing

record Coverage where
  constructor Covered
  checked : SS.SortedSet UOpId
  rights : FrameRights
  passed : Handoff

empty : Coverage
empty = Covered SS.empty noFrameRights localOnly

Claims : Type
Claims = SM.SortedMap FnId Coverage

update : FnId -> (Coverage -> Coverage) -> Claims -> Claims
update fn add all = SM.insert fn (add (fromMaybe empty (SM.lookup fn all))) all

seen : List UOpId -> Coverage -> Coverage
seen us c = {checked $= \set => foldl (flip SS.insert) set us} c

-- Reject conflicting overwrites when registering credits, targets, or origins.
insertBy : Ord k => (v -> v -> Bool) -> (k -> OwnershipError) -> k -> v -> SM.SortedMap k v -> Check (SM.SortedMap k v)
insertBy same err k v m = case SM.lookup k m of
  Nothing => Right (SM.insert k v m)
  Just prev => if same prev v then Right m else Left (err k)

insertUnique : (Ord k, Eq v) => (k -> OwnershipError) -> k -> v -> SM.SortedMap k v -> Check (SM.SortedMap k v)
insertUnique = insertBy (==)

insertAllUnique : (Ord k, Eq v) => (k -> OwnershipError) -> List (k, v) -> SM.SortedMap k v -> Check (SM.SortedMap k v)
insertAllUnique err [] m = Right m
insertAllUnique err ((k, v) :: rest) m = insertUnique err k v m >>= insertAllUnique err rest

-- A frame slot takes a whole value even when several references to
-- that value are live. The number of real references is conserved,
-- including the non-null fact for a shallow RESET crossing the call.
receive : List UOpId -> List (Maybe Credit) -> Coverage -> Check Coverage
receive ids counts c = do
  m <- insertAllUnique (`ErrUnverifiedCredit` CFFrameSlotCountChanged) (zip ids counts) c.rights.received
  Right ({rights.received := m} c)

send : UOpId -> List UOpId -> List (Maybe Credit) -> Coverage -> Check Coverage
send term ids counts c =
  let moved = mapMaybe (\(u, k) => map (MkPair u) k) (zip ids counts)
  in map (\m => {rights.sent := m} c) (insertUnique (`ErrUnverifiedCredit` CFFrameSlotCountChanged) term moved c.rights.sent)

updateM : FnId -> (Coverage -> Check Coverage) -> Claims -> Check Claims
updateM fn add all = map (\c => SM.insert fn c all) (add (fromMaybe empty (SM.lookup fn all)))

record Suspension (0 table : LayoutTable) (0 sigs : Callees) where
  constructor AtCall
  0 suspendedBody : FnGraph
  siteCredits : CallCredits table sigs suspendedBody
  originView : Maybe View

Sources : LayoutTable -> Callees -> Type
Sources table sigs = SM.SortedMap FnId (Suspension table sigs)

collectSource : {0 table : LayoutTable} -> {0 sigs : Callees} ->
                SS.SortedSet FnId -> SS.SortedSet FnId -> Sources table sigs ->
                (g : FnGraph ** CallCredits table sigs g) -> Sources table sigs
collectSource suspended need sources (g ** cs) =
  if SS.contains g.fnId suspended
    then let view = if SS.contains g.fnId need then Just (index g) else Nothing
         in SM.insert g.fnId (AtCall g cs view) sources
    else sources

-- Synthetic sentinel rows have no suspended call.
suspends : {0 table : LayoutTable} -> Activation table -> Bool
suspends a = case a.continuation of Sentinel _ => False; Inlined => True; Continue _ => True

amounts : {0 table : LayoutTable} -> {0 sigs : Callees} -> Maybe (Suspension table sigs) -> Activation table -> Check (List (Maybe Credit))
amounts origin a =
  if not (suspends a) then traverse result a.fields else do
    Just input <- pure origin | Nothing => Left (ErrUnverifiedCredit a.site CFMissingSuspensionSource)
    traverse (saved input.siteCredits) a.fields
  where
    -- Sentinel results carry exactly one owned credit (`Held 1`); reject any other Held count.
    result : Spill table -> Check (Maybe Credit)
    result f = case f.role of
      Held 1 => Right (Just (Copies 0))
      Held _ => Left (ErrUnverifiedCredit f.source CFFrameSlotCountChanged)
      _      => Right Nothing

    saved : CallCredits table sigs g -> Spill table -> Check (Maybe Credit)
    saved cs f = case f.role of
      Plain => Right Nothing
      role => do
        amount <- remainingAmount cs a.callId f.source
        let k = quantity amount
            expected = case role of Held n => n; _ => 0
        if k /= expected || (k == 0 && slotMode role == Owned)
          then Left (ErrUnverifiedCredit f.source CFFrameSlotCountChanged)
          else Right amount

Targets : Type
Targets = SM.SortedMap FnId (FnId, FnId)

target : {0 table : LayoutTable} -> SM.SortedMap FnId View -> Activation table -> Maybe (UOpId, FnId, FnId, FnId)
target graphs a = do
  Sentinel worker <- pure a.continuation | _ => Nothing
  g <- SM.lookup a.caller graphs
  _ <- workerPair g.graph
  pure (a.site, a.original, worker, a.dispatch)

-- Worker and resume functions return unit to the machine. Their destinations
-- carry the result of the original function, even across a call of another type.
destinations : {0 table : LayoutTable} -> Ty -> Targets -> Activation table -> Route -> Claims -> Check Claims
destinations result targets a r all = case (a.continuation, a.destinations) of
  (Sentinel worker, []) => do
    let exits = SM.lookup a.original targets
        framed = update worker (\c => {passed.expectedRet := Just result, passed.exits := exits} c) all
    Just ends <- pure exits | Nothing => Right framed
    [value] <- pure a.loads | _ => bad
    Right $ update a.caller (\c => {passed.wrapper := Just (a.site, value), passed.exits := Just ends} c) framed
  (Continue fn, []) => Right $ update fn (\c => {passed.expectedRet := Just result} c) all
  (Inlined, []) => Right all
  (Continue fn, [(owner, cursor)]) => do
    Just ends <- pure (SM.lookup a.original targets) | Nothing => bad
    let move : List UOpId -> Maybe (UOpId, UOpId)
        move ids = let renamed = zip (map (.source) a.fields) ids
                   in [| MkPair (lookup owner renamed) (lookup cursor renamed) |]
    Just pair <- pure (move a.actuals) | Nothing => bad
    Just (_, h) <- pure (move a.loads) | Nothing => bad
    Just incoming <- pure (move r.params) | Nothing => bad
    s1 <- updateM a.caller (\c => map (\m => {passed.saved := m} c)
            (insertUnique (\k => ErrUnverifiedCredit k CFBrokenFrameDestination) a.site pair c.passed.saved)) all
    Right $ update a.dispatch (\c => {passed.restored $= (h ::)} c)
          $ update fn (\c => {passed.resume := Just incoming, passed.exits := Just ends, passed.expectedRet := Just result} c) s1
  _ => bad
  where
    bad : Check Claims
    bad = Left (ErrUnverifiedCredit a.site CFBrokenFrameDestination)

needsOrigin : {0 table : LayoutTable} -> SM.SortedMap FnId View -> Activation table -> Bool
needsOrigin graphs a = case a.continuation of
  Continue fn => maybe False (.needsOrigins) (SM.lookup fn graphs)
  Sentinel _ => False
  Inlined => False

inherit : {0 table : LayoutTable} -> LayoutTable -> Maybe View -> Activation table -> Route -> Coverage -> Check Coverage
inherit layouts original a r c = case original of
  Nothing => Right c
  Just g => case node g a.callId of
    Nothing => Right c
    Just site => do
      let row = zip a.fields r.params
          names = SM.fromList (zip (map (.source) a.fields) r.params)
      fields <- insertAllUnique (\k => ErrUnverifiedCredit k CFBrokenFrameDestination) (mapMaybe (project g names) row) SM.empty
      -- Both tags resolve through this one layout table.
      tags <- foldlM (\m, (k,t) => insertBy sameTag (\u => ErrUnverifiedCredit u CFBrokenFrameDestination) k t m)
                     SM.empty (mapMaybe (tag g site.home) row)
      saved  <- insertAllUnique (\k => ErrUnverifiedCredit k CFBrokenFrameDestination) (mapMaybe (origin g) row) SM.empty
      Right ({rights.origins := FromCall tags fields saved} c)
  where
    origin : View -> (Spill table, UOpId) -> Maybe (UOpId, UOpNode)
    origin g (f, u) = do
      n <- node g f.source
      guard (n.op == OpReset || n.op == OpField)
      pure (u, n)

    project : View -> SM.SortedMap UOpId UOpId -> (Spill table, UOpId) -> Maybe (UOpId, SlotKey)
    project g names (f, u) = do
      n <- node g f.source
      (x, rest) <- projection (Result n)
      owner <- SM.lookup x names
      pure (u, owner, rest)

    sameTag : KnownTag -> KnownTag -> Bool
    sameTag x y = x.sumId == y.sumId && x.ctorId == y.ctorId

    tag : View -> RegionId -> (Spill table, UOpId) -> Maybe (UOpId, KnownTag)
    tag g region (f, u) = do
      TSum sid <- pure f.ty | _ => Nothing
      si <- findSum sid layouts
      cid <- runST (\s => knownCtorIdST {s} si (\v => pure (node g v))
                         (\k => pure (denseLookup k g.blocks)) g.depth region f.source)
      known <- mkKnownTag layouts sid cid
      pure (u, known)

recordSite : {0 sigs : Callees} -> (layouts : LayoutTable) -> Callees -> Sources layouts sigs -> Targets -> SM.SortedMap FnId View ->
             Claims -> Activation layouts -> Check Claims
recordSite layouts linked sources targets graphs all a = do
  let named = maybe id (\g => ErrOwnershipInFunction g.graph.fnName) (SM.lookup a.caller graphs)
  Just r <- pure (route graphs a)
    | Nothing => Left (named (ErrUnverifiedCredit a.site CFInvalidFrameRoute))
  Just source <- pure (lookupCallee a.original linked)
    | Nothing => Left (named (ErrUnverifiedCredit a.site CFMissingSuspensionSource))
  let origin = SM.lookup a.original sources
  counts <- amounts origin a
  start <- mapFst named (destinations source.retTy targets a r (update a.dispatch (seen r.leave) (update a.caller (seen r.enter) all)))
  case a.continuation of
    Sentinel _ => do
      s1 <- updateM a.dispatch (send r.exitId a.actuals counts) start
      updateM a.caller (receive a.loads counts) s1
    action => do
      s1 <- updateM a.caller (send a.site a.actuals counts) start
      restored <- updateM a.dispatch (receive a.loads counts) s1
      case action of
        Continue target =>
          let Element extra _ = dispatchCredits counts in do
          s2 <- updateM a.dispatch (send r.exitId a.loads extra) restored
          updateM target (\c => receive r.params counts c >>= inherit layouts (origin >>= originView) a r) s2
        _ => Right restored

auditFrames : {0 sigs : Callees} -> (layouts : LayoutTable) -> (counted : Counted layouts sigs originalGraph) -> (m : UIRModule) ->
              LinkedProof PhPostFrames imports m -> FrameLoans layouts sigs originalGraph counted m -> Check ()
auditFrames layouts counted m linked loans = do
  let rows = activations loans
      suspended = SS.fromList (map (.original) (filter suspends rows))
      participating : Activation layouts -> List FnId
      participating = \a => a.caller :: a.dispatch :: (case a.continuation of Continue fn => [fn]; _ => [])
      used = SS.fromList (concatMap participating rows)
      graphs = SM.fromList (mapMaybe (\g => if SS.contains g.fnId used
                                then Just (g.fnId, index g) else Nothing) m.fns)
      need = SS.fromList (map (.original) (filter (needsOrigin graphs) rows))
      sources = foldl (collectSource suspended need) SM.empty (countedRows counted)
  targets <- foldlM (\m, (site, orig, pair) => insertUnique (\_ => ErrUnverifiedCredit site CFBrokenFrameDestination) orig pair m)
               SM.empty (mapMaybe (target graphs) rows)
  claims <- foldlM (recordSite layouts (linkedSignatures linked) sources targets graphs) SM.empty rows
  firstResult (\f => mapFst (ErrOwnershipInFunction f.graph.fnName) (audit claims (linkedSignatures linked) f))
              (fragments loans)
  where
    audit : Claims -> Callees -> Fragment layouts -> Check ()
    audit claims sigs (Built g grants via) = do
      let c = fromMaybe empty (SM.lookup g.fnId claims)
      Nothing <- pure (find (\n => n.op == OpFrameOp && not (SS.contains n.nodeId c.checked)) g.nodes)
        | Just n => Left (ErrUnverifiedCredit n.nodeId CFUnmatchedFrameOp)
      let facts = pendingChecks g
      ok <- relocated layouts m.roots sigs c.passed g facts
      pins <- foldlM (\mp, grant => let (u, roots) = terminalGrant grant in insertUnique (\k => ErrUnverifiedCredit k CFUnmatchedFrameOp) u roots mp) SM.empty grants
      let rights = { grants := pins, via := via } c.rights
      verifyRestored rights layouts sigs g facts ok

export
data FrameReceipt : {0 table : LayoutTable} -> {0 sigs : Callees} -> {0 original : UIRModule} ->
                    {0 counted : Counted table sigs original} -> (0 linked : LinkedProof PhPostFrames imports m) ->
                    (0 loans : FrameLoans table sigs original counted m) -> Type where
  Paid : {0 table : LayoutTable} -> {0 sigs : Callees} -> {0 original : UIRModule} ->
         {0 counted : Counted table sigs original} -> {0 linked : LinkedProof PhPostFrames imports m} ->
         {0 loans : FrameLoans table sigs original counted m} -> (0 ok : auditFrames table counted m linked loans = Right ()) -> FrameReceipt linked loans

export
verifyFrameCredits : {0 sigs : Callees} -> (layouts : LayoutTable) -> (counted : Counted layouts sigs original) -> (m : UIRModule) ->
  (linked : LinkedProof PhPostFrames imports m) -> (loans : FrameLoans layouts sigs original counted m) ->
  Either OwnershipError (FrameReceipt linked loans)
verifyFrameCredits layouts counted m linked loans with (auditFrames layouts counted m linked loans) proof ok
  _ | Left err = Left err
  _ | Right () = Right (Paid ok)
