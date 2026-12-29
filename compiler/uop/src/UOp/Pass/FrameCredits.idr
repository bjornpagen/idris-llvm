-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A saved word transports the residual rights of the suspended call.
||| Link each receipt directly through the CheckedBody views of both LinkedProofs.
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

frameOp : CheckedBody ph ds -> UOpId -> FrameKind -> Nat -> Maybe UOpNode
frameOp cb u kind off = do
  n <- bodyNode cb u
  guard (n.instr == InstFrameOp kind off)
  pure n

frameSrc : CheckedBody ph ds -> UOpId -> FrameKind -> Nat -> Maybe (List UOpId)
frameSrc cb u kind off = map (.src) (frameOp cb u kind off)

lit64 : CheckedBody ph ds -> UOpId -> Nat -> Maybe ()
lit64 cb u i = do
  n <- bodyNode cb u
  guard (n.instr == InstConst (CBits W64 Signed (maskBits W64 (cast i))))

relBase : CheckedBody ph ds -> UOpId -> Nat -> UOpId -> Maybe ()
relBase cb top amount p = do
  (_, [x, k], InstAlu AluSub) <- map viewNode (bodyNode cb p) | _ => Nothing
  guard (x == top)
  lit64 cb k amount

-- Only the packer can create a layout; here actual machine operands must agree with it.
slots : {0 table : LayoutTable} -> CheckedBody ph1 ds1 -> (UOpId -> Maybe ()) ->
        CheckedBody ph2 ds2 -> (UOpId -> Maybe ()) -> Activation table -> Maybe ()
slots writer writeBase reader readBase a = go a.fields a.stores a.actuals a.loads
  where
    go : List (Spill table) -> List UOpId -> List UOpId -> List UOpId -> Maybe ()
    go [] [] [] [] = Just ()
    go (f :: fs) (s :: ss) (x :: xs) (v :: vs) = do
      [p, u] <- frameSrc writer s FrameFieldStore f.offset | _ => Nothing
      load <- frameOp reader v FrameFieldLoad f.offset
      [q] <- pure load.src | _ => Nothing
      actual <- bodyDef writer u
      guard (u == x && defTy actual == f.ty && load.ty == f.ty)
      writeBase p
      readBase q
      go fs ss xs vs
    go _ _ _ _ = Nothing

record Route where
  constructor Routed
  enter, leave : List UOpId
  exitId : UOpId
  params : List UOpId

route : {0 table : LayoutTable} -> {0 ph : Phase} ->
        (linked : LinkedProof ph imports m) -> SM.SortedMap FnId (SM.SortedMap Integer RegionId) ->
        Activation table -> Maybe Route
route linked cases a = do
  caller <- linkedBody linked a.caller
  disp <- linkedBody linked a.dispatch
  let dg = checkedGraph disp
  entry <- bodyRegion disp dg.root
  [ret] <- pure entry.args | _ => Nothing
  [top, selector] <- pure entry.stmts | _ => Nothing
  [] <- frameSrc disp top FrameTop 0 | _ => Nothing
  [ptr] <- frameSrc disp selector FrameFieldLoad 0 | _ => Nothing
  relBase disp top wordBytes ptr
  sw <- bodyNode disp entry.term
  dCases <- SM.lookup a.dispatch cases
  guard (ret.argMode == Owned && sw.src == [selector] && SM.lookup (cast a.tag) dCases == Just a.arm)
  arm <- bodyRegion disp a.arm
  out <- bodyNode disp arm.term
  site <- bodyNode caller a.site
  home <- bodyRegion caller site.home
  let readBase = relBase disp top a.bytes
      observed = top :: selector :: arm.stmts
  case a.continuation of
    Sentinel worker => do
      base :: mark :: call :: rest <- pure home.stmts | _ => Nothing
      pop :: loads <- pure (reverse rest) | _ => Nothing
      InstCall callee <- pure site.instr | _ => Nothing
      guard (callee == worker && a.tag == 0 && call == site.nodeId && reverse loads == a.loads &&
             a.stores == arm.stmts && a.actuals == map (const ret.argId) a.stores &&
             (checkedGraph caller).retTy == ret.argTy && out.op == OpReturn)
      push caller base mark
      [] <- frameSrc caller pop FramePop a.bytes | _ => Nothing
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
      [] <- frameSrc disp pop FramePop a.bytes | _ => Nothing
      slots caller (\p => guard (p == base)) disp readBase a
      names <- bind action out ret
      pure (Routed (base :: mark :: a.stores) observed arm.term names)
  where
    push : CheckedBody ph (linkedDeclarations linked) -> UOpId -> UOpId -> Maybe ()
    push cb base mark = do
      [] <- frameSrc cb base FramePush a.bytes | _ => Nothing
      [p, k] <- frameSrc cb mark FrameFieldStore a.tagOffset | _ => Nothing
      guard (p == base)
      lit64 cb k a.tag

    bind : Continuation -> UOpNode -> BlockArg -> Maybe (List UOpId)
    bind (Continue target) out ret = do
      InstTailCall fn <- pure out.instr | _ => Nothing
      tcb <- linkedBody linked target
      args <- bodyRegion tcb (checkedGraph tcb).root
      guard (target == fn && out.src == a.loads ++ [ret.argId] &&
             map argSpec args.args == map (\f => (f.ty, slotMode f.role)) a.fields ++ [argSpec ret])
      pure (take (length a.fields) args.params)
    bind Inlined _ _ = Just []
    bind (Sentinel _) _ _ = Nothing

record Coverage where
  constructor Covered
  checked : SS.SortedSet UOpId
  rights  : FrameRights
  passed  : Handoff

emptyCov : Coverage
emptyCov = Covered SS.empty noFrameRights localOnly

Claims : Type
Claims = SM.SortedMap FnId Coverage

putBy : Ord k => (v -> v -> Bool) -> (k -> OwnershipError) -> k -> v -> SM.SortedMap k v -> Check (SM.SortedMap k v)
putBy same err k v m = case SM.lookup k m of
  Nothing => Right (SM.insert k v m)
  Just prev => if same prev v then Right m else Left (err k)

putUnique : (Ord k, Eq v) => (k -> OwnershipError) -> k -> v -> SM.SortedMap k v -> Check (SM.SortedMap k v)
putUnique = putBy (==)

putAllUnique : (Ord k, Eq v) => (k -> OwnershipError) -> List (k, v) -> SM.SortedMap k v -> Check (SM.SortedMap k v)
putAllUnique err [] m = Right m
putAllUnique err ((k, v) :: rest) m = putUnique err k v m >>= putAllUnique err rest

setAgree : Eq a => UOpId -> Maybe a -> a -> Check (Maybe a)
setAgree _ Nothing v = Right (Just v)
setAgree site (Just prev) v =
  if prev == v then Right (Just prev) else Left (ErrUnverifiedCredit site CFBrokenFrameDestination)

claim : FnId -> (Coverage -> Check Coverage) -> Claims -> Check Claims
claim fn f m = map (\c => SM.insert fn c m) (f (fromMaybe emptyCov (SM.lookup fn m)))

claimPure : FnId -> (Coverage -> Coverage) -> Claims -> Claims
claimPure fn f m = SM.insert fn (f (fromMaybe emptyCov (SM.lookup fn m))) m

markSeen : List UOpId -> Coverage -> Coverage
markSeen us c = {checked $= \s => foldl (flip SS.insert) s us} c

receive : List UOpId -> List (Maybe Credit) -> Coverage -> Check Coverage
receive ids counts c = do
  m <- putAllUnique (`ErrUnverifiedCredit` CFFrameSlotCountChanged) (zip ids counts) c.rights.received
  Right ({rights.received := m} c)

send : UOpId -> List UOpId -> List (Maybe Credit) -> Coverage -> Check Coverage
send term ids counts c =
  let moved = mapMaybe (\(u, k) => map (MkPair u) k) (zip ids counts)
  in map (\m => {rights.sent := m} c) (putUnique (`ErrUnverifiedCredit` CFFrameSlotCountChanged) term moved c.rights.sent)

amounts : {0 table : LayoutTable} -> {0 sigs : Callees} ->
          Maybe (g : FnGraph ** CallCredits table sigs g) -> Activation table -> Check (List (Maybe Credit))
amounts origin a = case a.continuation of
  Sentinel _ => traverse result a.fields
  _ => do
    Just (_ ** cs) <- pure origin | Nothing => Left (ErrUnverifiedCredit a.site CFMissingSuspensionSource)
    traverse (saved cs) a.fields
  where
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

setDest : UOpId -> Maybe (UOpId, UOpId) -> Maybe (FnId, FnId) -> Maybe Ty ->
          Maybe (UOpId, UOpId) -> Coverage -> Check Coverage
setDest site res ex ret wrap c = do
  r' <- maybe (Right c.passed.resume) (setAgree site c.passed.resume) res
  e' <- maybe (Right c.passed.exits) (setAgree site c.passed.exits) ex
  t' <- maybe (Right c.passed.expectedRet) (setAgree site c.passed.expectedRet) ret
  w' <- maybe (Right c.passed.wrapper) (setAgree site c.passed.wrapper) wrap
  Right ({passed.resume := r', passed.exits := e', passed.expectedRet := t', passed.wrapper := w'} c)

usesOrigin : FnGraph -> Bool
usesOrigin g = any (\n => case n.instr of
  InstReset (TakeFields _ _) => True
  InstReuse _ _ plan => reuseMask plan /= 0
  _ => False) g.nodes

inherit : {0 table : LayoutTable} -> LayoutTable -> CheckedBody ph ds -> Activation table ->
          Route -> Coverage -> Check Coverage
inherit layouts cb a r c = case bodyNode cb a.callId of
  Nothing => Right c
  Just site => do
    let row = zip a.fields r.params
        names = SM.fromList (zip (map (.source) a.fields) r.params)
        depth = bodyRegionCount cb
        bad = \k => ErrUnverifiedCredit k CFBrokenFrameDestination
    fields <- putAllUnique bad (mapMaybe (project names) row) c.rights.origins.fields
    tags   <- foldlM (\m, (k, t) => putBy sameTag bad k t m) c.rights.origins.tags (mapMaybe (tag depth site.home) row)
    saved  <- putAllUnique bad (mapMaybe origin row) c.rights.origins.saved
    Right ({rights.origins := FromCall tags fields saved} c)
  where
    origin : (Spill table, UOpId) -> Maybe (UOpId, UOpNode)
    origin (f, u) = do n <- bodyNode cb f.source; guard (n.op == OpReset || n.op == OpField); pure (u, n)

    project : SM.SortedMap UOpId UOpId -> (Spill table, UOpId) -> Maybe (UOpId, SlotKey)
    project names (f, u) = do
      n <- bodyNode cb f.source
      (x, rest) <- projection (Result n)
      owner <- SM.lookup x names
      pure (u, owner, rest)

    sameTag : KnownTag -> KnownTag -> Bool
    sameTag x y = x.sumId == y.sumId && x.ctorId == y.ctorId

    tag : Nat -> RegionId -> (Spill table, UOpId) -> Maybe (UOpId, KnownTag)
    tag depth region (f, u) = do
      TSum sid <- pure f.ty | _ => Nothing
      si <- findSum sid layouts
      cid <- runST (\s => knownCtorIdST {s} si (pure . bodyNode cb) (pure . bodyRegion cb) depth region f.source)
      known <- mkKnownTag layouts sid cid
      pure (u, known)

destinations : {0 table : LayoutTable} -> Ty -> SM.SortedMap FnId (FnId, FnId) ->
               Activation table -> Route -> Claims -> Check Claims
destinations result targets a r all = case (a.continuation, a.destinations) of
  (Sentinel worker, []) => do
    let exits = SM.lookup a.original targets
    s1 <- claim worker (setDest a.site Nothing exits (Just result) Nothing) all
    case (exits, a.loads) of
      (Nothing, _) => Right s1
      (Just ends, [value]) => claim a.caller (setDest a.site Nothing (Just ends) Nothing (Just (a.site, value))) s1
      _ => bad
  (Continue fn, []) => claim fn (setDest a.site Nothing Nothing (Just result) Nothing) all
  (Inlined, []) => Right all
  (Continue fn, [(owner, cursor)]) => do
    Just ends <- pure (SM.lookup a.original targets) | Nothing => bad
    let move : List UOpId -> Maybe (UOpId, UOpId)
        move ids = let ren = zip (map (.source) a.fields) ids in [| MkPair (lookup owner ren) (lookup cursor ren) |]
    Just pair <- pure (move a.actuals) | Nothing => bad
    Just (_, h) <- pure (move a.loads) | Nothing => bad
    Just incoming <- pure (move r.params) | Nothing => bad
    s1 <- claim a.caller (\c => map (\m => {passed.saved := m} c)
            (putUnique (\k => ErrUnverifiedCredit k CFBrokenFrameDestination) a.site pair c.passed.saved)) all
    claim fn (setDest a.site (Just incoming) (Just ends) (Just result) Nothing)
      (claimPure a.dispatch (\c => {passed.restored $= (h ::)} c) s1)
  _ => bad
  where
    bad : Check Claims
    bad = Left (ErrUnverifiedCredit a.site CFBrokenFrameDestination)

auditFrames : {0 sigs : Callees} -> (layouts : LayoutTable) ->
              (counted : Counted layouts sigs original) ->
              (prior : LinkedProof PhPostTRMC imports original) -> (m : UIRModule) ->
              (linked : LinkedProof PhPostFrames imports m) ->
              FrameLoans layouts sigs original counted m -> Check ()
auditFrames layouts counted prior m linked loans = do
  let rows = activations loans
      suspends = \a => case a.continuation of Sentinel _ => False; _ => True
      suspended = SS.fromList (map (.original) (filter suspends rows))
      sources = SM.fromList [ (g.fnId, p) | p@(g ** _) <- countedRows counted, SS.contains g.fnId suspended ]
      dispCases = SM.fromList (mapMaybe (\fn => do
        cb <- linkedBody linked fn
        rn <- bodyRegion cb (checkedGraph cb).root
        Just (InstSwitch arms _) <- pure (map (.instr) (bodyNode cb rn.term)) | _ => Nothing
        pure (fn, SM.fromList arms)) (Prelude.toList (SS.fromList (map (.dispatch) rows))))
      targets = mapMaybe (\a => do
        Sentinel worker <- pure a.continuation | _ => Nothing
        cb <- linkedBody linked a.caller
        _ <- workerPair (checkedGraph cb)
        pure (a.site, a.original, worker, a.dispatch)) rows
  tgtMap <- foldlM (\mp, (site, orig, pair) => putUnique (\_ => ErrUnverifiedCredit site CFBrokenFrameDestination) orig pair mp) SM.empty targets
  claims <- foldlM (recordSite sources tgtMap dispCases) SM.empty rows
  firstResult (\f => mapFst (ErrOwnershipInFunction f.graph.fnName) (audit claims (linkedSignatures linked) f))
              (fragments loans)
  where
    recordSite : SM.SortedMap FnId (g : FnGraph ** CallCredits layouts sigs g) ->
                 SM.SortedMap FnId (FnId, FnId) -> SM.SortedMap FnId (SM.SortedMap Integer RegionId) ->
                 Claims -> Activation layouts -> Check Claims
    recordSite sources tgtMap dispCases all a = do
      let named = maybe id (\cb => ErrOwnershipInFunction (checkedGraph cb).fnName) (linkedBody linked a.caller)
      Just r <- pure (route linked dispCases a)
        | Nothing => Left (named (ErrUnverifiedCredit a.site CFInvalidFrameRoute))
      Just source <- pure (lookupCallee a.original (linkedSignatures linked))
        | Nothing => Left (named (ErrUnverifiedCredit a.site CFMissingSuspensionSource))
      counts <- amounts (SM.lookup a.original sources) a
      start <- mapFst named (destinations source.retTy tgtMap a r
                 (claimPure a.dispatch (markSeen r.leave) (claimPure a.caller (markSeen r.enter) all)))
      case a.continuation of
        Sentinel _ =>
          claim a.dispatch (send r.exitId a.actuals counts) start >>= claim a.caller (receive a.loads counts)
        action => do
          restored <- claim a.caller (send a.site a.actuals counts) start >>= claim a.dispatch (receive a.loads counts)
          case action of
            Continue target =>
              let Element extra _ = dispatchCredits counts
                  needOrig = maybe False (usesOrigin . checkedGraph) (linkedBody linked target)
              in claim a.dispatch (send r.exitId a.loads extra) restored >>=
                 claim target (\c => receive r.params counts c >>= \c1 =>
                   case (needOrig, linkedBody prior a.original) of
                     (True, Just origCb) => inherit layouts origCb a r c1
                     _ => Right c1)
            _ => Right restored

    audit : Claims -> Callees -> Fragment layouts -> Check ()
    audit claims sigs (Built g pins via) = do
      let c = fromMaybe emptyCov (SM.lookup g.fnId claims)
      Nothing <- pure (find (\n => n.op == OpFrameOp && not (SS.contains n.nodeId c.checked)) g.nodes)
        | Just n => Left (ErrUnverifiedCredit n.nodeId CFUnmatchedFrameOp)
      let facts = pendingChecks g
      ok <- relocated layouts m.roots sigs c.passed g facts
      pinMap <- foldlM (\mp, (u, roots) => putUnique (`ErrUnverifiedCredit` CFUnmatchedFrameOp) u roots mp) SM.empty pins
      verifyRestored ({ grants := pinMap, via := via } c.rights) layouts sigs g facts ok

export
data FrameReceipt : {0 table : LayoutTable} -> {0 sigs : Callees} -> {0 original : UIRModule} ->
                    {0 counted : Counted table sigs original} ->
                    (0 prior : LinkedProof PhPostTRMC imports original) ->
                    (0 linked : LinkedProof PhPostFrames imports m) ->
                    (0 loans : FrameLoans table sigs original counted m) -> Type where
  Paid : {0 table : LayoutTable} -> {0 sigs : Callees} -> {0 original : UIRModule} ->
         {0 counted : Counted table sigs original} ->
         {0 prior : LinkedProof PhPostTRMC imports original} ->
         {0 linked : LinkedProof PhPostFrames imports m} ->
         {0 loans : FrameLoans table sigs original counted m} ->
         (0 ok : auditFrames table counted prior m linked loans = Right ()) ->
         FrameReceipt prior linked loans

export
verifyFrameCredits : {0 sigs : Callees} -> (layouts : LayoutTable) ->
                     (counted : Counted layouts sigs original) ->
                     (prior : LinkedProof PhPostTRMC imports original) -> (m : UIRModule) ->
                     (linked : LinkedProof PhPostFrames imports m) ->
                     (loans : FrameLoans layouts sigs original counted m) ->
                     Either OwnershipError (FrameReceipt prior linked loans)
verifyFrameCredits layouts counted prior m linked loans
  with (auditFrames layouts counted prior m linked loans) proof ok
  _ | Left err = Left err
  _ | Right () = Right (Paid ok)
