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
import UOp.Pass.Borrow
import UOp.Pass.Destination
import UOp.Pass.ExpandReuse
import UOp.Pass.FrameCycles
import UOp.Pass.Layout

%hide Linear.ST.(>>)
%default total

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
slots : View -> (UOpId -> Maybe ()) -> View -> (UOpId -> Maybe ()) -> Activation -> Maybe ()
slots writer writeBase reader readBase a = go a.fields a.stores a.actuals a.loads
  where
    go : List (Spill a.packing) -> List UOpId -> List UOpId -> List UOpId -> Maybe ()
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

route : SM.SortedMap FnId View -> Activation -> Maybe Route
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
    Sentinel => do
      base :: mark :: call :: rest <- pure home.stmts | _ => Nothing
      pop :: loads <- pure (reverse rest) | _ => Nothing
      InstCall _ <- pure site.instr | _ => Nothing
      guard (a.tag == 0 && call == site.nodeId && reverse loads == a.loads &&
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
    bind Sentinel _ _ = Nothing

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

-- A frame slot takes a whole value even when several references to
-- that value are live. The number of real references is conserved,
-- including the non-null fact for a shallow RESET crossing the call.
receive : List UOpId -> List (Maybe Credit) -> Coverage -> Coverage
receive ids counts c = {rights.received $= SM.insertFrom (zip ids counts)} c

send : UOpId -> List UOpId -> List (Maybe Credit) -> Coverage -> Coverage
send term ids counts c =
  let moved = mapMaybe (\(u, k) => map (MkPair u) k) (zip ids counts)
  in {rights.sent $= SM.insert term moved} c

record Suspension (0 table : LayoutTable) where
  constructor AtCall
  0 suspendedBody : FnGraph
  siteCredits : CallCredits table suspendedBody
  originView : Maybe View

Sources : LayoutTable -> Type
Sources table = SM.SortedMap FnId (Suspension table)

-- Keep a source index only when a resumed operation needs its tag or
-- projection facts. Credit accounting alone retains no body reference.
collectSource : SS.SortedSet FnId -> SS.SortedSet FnId -> Sources table ->
                (g : FnGraph ** CallCredits table g) -> Sources table
collectSource suspended need sources (g ** cs) =
  if SS.contains g.fnId suspended
    then let view = if SS.contains g.fnId need then Just (index g) else Nothing
         in SM.insert g.fnId (AtCall g cs view) sources
    else sources

-- Synthetic sentinel rows have no suspended call.
suspends : Activation -> Bool
suspends a = case a.continuation of Sentinel => False; Inlined => True; Continue _ => True

amounts : Maybe (Suspension table) -> Activation -> Check (List (Maybe Credit))
amounts origin a =
  if not (suspends a) then Right (map result a.fields) else do
    Just input <- pure origin | Nothing => Left (ErrUnverifiedCredit a.site CFMissingSuspensionSource)
    traverse (saved input.siteCredits) a.fields
  where
    result : Spill a.packing -> Maybe Credit
    result f = case f.role of Held _ => Just (Copies 0); _ => Nothing

    saved : CallCredits table g -> Spill a.packing -> Check (Maybe Credit)
    saved cs f = case f.role of
      Plain => Right Nothing
      role => do
        amount <- remainingAmount cs a.callId f.source
        let k = quantity amount
            expected = case role of Held n => n; _ => 0
        if k /= expected || (k == 0 && slotMode role == Owned)
          then Left (ErrUnverifiedCredit f.source CFFrameSlotCountChanged)
          else Right amount

-- A worker returns through the dispatcher for its own result type.
-- Its continuation may have an unrelated name and parameter order.
Targets : Type
Targets = SM.SortedMap FnId (FnId, FnId)

target : SM.SortedMap FnId View -> Activation -> Maybe (FnId, FnId, FnId)
target graphs a = do
  Sentinel <- pure a.continuation | _ => Nothing
  g <- SM.lookup a.caller graphs
  _ <- workerPair g.graph
  n <- node g a.site
  InstCall fn <- pure n.instr | _ => Nothing
  pure (a.original, fn, a.dispatch)

destinations : Targets -> Activation -> Route -> Claims -> Check Claims
destinations targets a r all = case (a.continuation, a.destinations) of
  (Sentinel, []) => case SM.lookup a.original targets of
    Nothing => Right all
    Just ends => Right $ update (fst ends) (\c => {passed.exits := Just ends} c)
                       $ update a.caller (\c => {passed.wrapper := Just a.site, passed.exits := Just ends} c) all
  (_, []) => Right all
  (Continue fn, [(owner, cursor)]) => do
    Just ends <- pure (SM.lookup a.original targets) | Nothing => bad
    let move : List UOpId -> Maybe (UOpId, UOpId)
        move ids = let renamed = zip (map (.source) a.fields) ids
                   in [| MkPair (lookup owner renamed) (lookup cursor renamed) |]
    Just pair <- pure (move a.actuals) | Nothing => bad
    Just (_, h) <- pure (move a.loads) | Nothing => bad
    Just incoming <- pure (move r.params) | Nothing => bad
    Right $ update a.caller (\c => {passed.saved $= SM.insert a.site pair} c)
          $ update a.dispatch (\c => {passed.restored $= (h ::)} c)
          $ update fn (\c => {passed.resume := Just incoming, passed.exits := Just ends} c) all
  _ => bad
  where
    bad : Check Claims
    bad = Left (ErrUnverifiedCredit a.site CFBrokenFrameDestination)

-- A shallow reset after resumption may rely on a tag selected before
-- suspension. Recover only facts established at the original call and
-- rename both ends of a FIELD together. No credit is created here.
needsOrigin : SM.SortedMap FnId View -> Activation -> Bool
needsOrigin graphs a = case a.continuation of
  Continue fn => maybe False (.needsOrigins) (SM.lookup fn graphs)
  Sentinel => False
  Inlined => False

inherit : LayoutTable -> Maybe View -> Activation -> Route -> Coverage -> Coverage
inherit layouts original a r c = case original of
  Nothing => c
  Just g => case node g a.callId of
    Nothing => c
    Just site =>
      let row = zip a.fields r.params
          names = SM.fromList (zip (map (.source) a.fields) r.params)
          fields = SM.fromList (mapMaybe (project g names) row)
          tags = SM.fromList (mapMaybe (tag g site.home) row)
          saved = SM.fromList (mapMaybe (origin g) row)
      in {rights.origins := FromCall tags fields saved} c
  where
    origin : View -> (Spill a.packing, UOpId) -> Maybe (UOpId, UOpNode)
    origin g (f, u) = do
      n <- node g f.source
      guard (n.op == OpReset || n.op == OpField)
      pure (u, n)

    project : View -> SM.SortedMap UOpId UOpId -> (Spill a.packing, UOpId) -> Maybe (UOpId, SlotKey)
    project g names (f, u) = do
      n <- node g f.source
      (x, rest) <- projection (Result n)
      owner <- SM.lookup x names
      pure (u, owner, rest)

    tag : View -> RegionId -> (Spill a.packing, UOpId) -> Maybe (UOpId, KnownTag)
    tag g region (f, u) = do
      TSum sid <- pure f.ty | _ => Nothing
      si <- findSum sid layouts
      cid <- runST (\s => findKnownCtorIdST {s} si (\v => pure (node g v))
                         (\k => pure (denseLookup k g.blocks)) g.depth region f.source)
      known <- mkKnownTag layouts sid cid
      pure (u, known)

recordSite : (layouts : LayoutTable) -> Sources layouts -> Targets -> SM.SortedMap FnId View ->
             Claims -> Activation -> Check Claims
recordSite layouts sources targets graphs all a = do
  let named = maybe id (\g => ErrOwnershipInFunction g.graph.fnName) (SM.lookup a.caller graphs)
  Just r <- pure (route graphs a)
    | Nothing => Left (named (ErrUnverifiedCredit a.site CFInvalidFrameRoute))
  let origin = SM.lookup a.original sources
  counts <- amounts origin a
  start <- mapFst named (destinations targets a r (update a.dispatch (seen r.leave) (update a.caller (seen r.enter) all)))
  case a.continuation of
    Sentinel =>
      Right (update a.caller (receive a.loads counts)
            (update a.dispatch (send r.exitId a.actuals counts) start))
    action =>
      let saved = update a.caller (send a.site a.actuals counts) start
          restored = update a.dispatch (receive a.loads counts) saved in
      case action of
        Continue target =>
          -- A normal Owned transfer already pays one credit per actual.
          let Element extra _ = dispatchCredits counts in
          Right (update target (inherit layouts (origin >>= originView) a r . receive r.params counts)
                (update a.dispatch (send r.exitId a.loads extra) restored))
        _ => Right restored

auditFrames : (layouts : LayoutTable) -> (counted : Counted layouts originalGraph) -> (m : UIRModule) ->
              LinkedProof PhPostFrames imports m -> FrameLoans layouts originalGraph counted m -> Check ()
auditFrames layouts counted m linked loans = do
  let rows = activations loans
      suspended = SS.fromList (map (.original) (filter suspends rows))
      participating : Activation -> List FnId
      participating = \a => a.caller :: a.dispatch :: (case a.continuation of Continue fn => [fn]; _ => [])
      used = SS.fromList (concatMap participating rows)
      graphs = SM.fromList (mapMaybe (\g => if SS.contains g.fnId used
                                then Just (g.fnId, index g) else Nothing) m.fns)
      need = SS.fromList (map (.original) (filter (needsOrigin graphs) rows))
      targets = SM.fromList (mapMaybe (target graphs) rows)
      sources = foldl (collectSource suspended need) SM.empty (countedRows counted)
  claims <- foldlM (recordSite layouts sources targets graphs) SM.empty rows
  firstResult (\f => mapFst (ErrOwnershipInFunction f.graph.fnName) (audit claims (linkedSignatures linked) f))
              (fragments loans)
  where
    audit : Claims -> Callees -> Fragment -> Check ()
    audit claims sigs (Built g grants via) = do
      let c = fromMaybe empty (SM.lookup g.fnId claims)
      Nothing <- pure (find (\n => n.op == OpFrameOp && not (SS.contains n.nodeId c.checked)) g.nodes)
        | Just n => Left (ErrUnverifiedCredit n.nodeId CFUnmatchedFrameOp)
      let facts = pendingChecks g
      ok <- relocated layouts m.roots sigs c.passed g facts
      let pins = foldl (\m, grant => let (u, roots) = terminalGrant grant in SM.insert u roots m) SM.empty grants
          rights = { grants := pins, via := via } c.rights
      verifyRestored rights layouts sigs g facts ok

export
data FrameReceipt : (0 linked : LinkedProof PhPostFrames imports m) ->
                    (0 loans : FrameLoans table original counted m) -> Type where
  Paid : (0 ok : auditFrames table counted m linked loans = Right ()) -> FrameReceipt linked loans

export
verifyFrameCredits : (layouts : LayoutTable) -> (counted : Counted layouts original) -> (m : UIRModule) ->
  (linked : LinkedProof PhPostFrames imports m) -> (loans : FrameLoans layouts original counted m) ->
  Either OwnershipError (FrameReceipt linked loans)
verifyFrameCredits layouts counted m linked loans with (auditFrames layouts counted m linked loans) proof ok
  _ | Left err = Left err
  _ | Right () = Right (Paid ok)
