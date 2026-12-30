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
  checked   : SS.SortedSet UOpId
  rights    : FrameRights
  inherited : Maybe Origins
  passed    : Handoff

emptyCov : Coverage
emptyCov = Covered SS.empty noFrameRights Nothing localOnly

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

-- Consume the derived obligations exactly once. A repeated site cannot
-- stand in for a missing site with the same grant.
matchSites : Eq a => (UOpId -> OwnershipError) -> List (UOpId, a) -> List (UOpId, a) ->
             Check (SM.SortedMap UOpId a)
matchSites err expected actual = do
  table <- foldlM add SM.empty expected
  rest <- foldlM takeSite table actual
  case SM.toList rest of
    [] => Right table
    (u, _) :: _ => Left (err u)
  where
    add : SM.SortedMap UOpId a -> (UOpId, a) -> Check (SM.SortedMap UOpId a)
    add table (u, value) = case SM.lookup u table of
      Just _ => Left (err u)
      Nothing => Right (SM.insert u value table)

    takeSite : SM.SortedMap UOpId a -> (UOpId, a) -> Check (SM.SortedMap UOpId a)
    takeSite table (u, value) =
      if SM.lookup u table == Just value then Right (SM.delete u table) else Left (err u)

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

export
mergeOrigins : UOpId -> Maybe Origins -> Origins -> Either OwnershipError Origins
mergeOrigins _ Nothing next = Right next
mergeOrigins site (Just prev) next =
  if sameOrigins prev next then Right prev
  else Left (ErrUnverifiedCredit site CFBrokenFrameDestination)

-- Single-pass frame rebinding: verifies every claimed SlotOrigin against the
-- original CheckedBody (failing closed on missing callId or forged claims)
-- and resolves Via loan dependencies from the same name map.
rebindActivation : {0 table : LayoutTable} -> LayoutTable -> CheckedBody ph ds ->
                   Activation table -> List UOpId ->
                   Check (List (UOpId, (UOpId, List UOpId)), Origins)
rebindActivation layouts origCb a params = do
  Just site <- pure (bodyNode origCb a.callId)
    | Nothing => Left (ErrUnverifiedCredit a.site CFMissingSuspensionSource)
  let depth = bodyRegionCount origCb
      bad = \k => ErrUnverifiedCredit k CFBrokenFrameDestination
      names = SM.fromList (zip (map (.source) a.fields) params)
  (revVia, tags, fields, tagOf, saved) <-
    foldlM (rebindOne site.home depth bad names)
           ([], SM.empty, SM.empty, SM.empty, SM.empty) (zip a.fields params)
  Right (reverse revVia, FromCall tags fields tagOf saved)
  where
    tagKind : TagOrigin -> (Nat, Nat, Bool)
    tagKind (KnownProducer k) = (k.sumId, k.ctorId, True)
    tagKind (KnownArm k) = (k.sumId, k.ctorId, False)

    rebindOne : RegionId -> Nat -> (UOpId -> OwnershipError) -> SM.SortedMap UOpId UOpId ->
                ( List (UOpId, (UOpId, List UOpId))
                , SM.SortedMap UOpId TagOrigin
                , SM.SortedMap UOpId SlotKey
                , SM.SortedMap UOpId UOpId
                , SM.SortedMap UOpId UOpNode ) ->
                (Spill table, UOpId) ->
                Check ( List (UOpId, (UOpId, List UOpId))
                      , SM.SortedMap UOpId TagOrigin
                      , SM.SortedMap UOpId SlotKey
                      , SM.SortedMap UOpId UOpId
                      , SM.SortedMap UOpId UOpNode )
    rebindOne region depth bad names (revVia, tags, fields, tagOf, saved) (f, u) = do
      revVia' <- case f.role of
        Via x xs => case (SM.lookup x names, traverse (`SM.lookup` names) xs) of
          (Just x', Just xs') => Right ((u, (x', xs')) :: revVia)
          _ => Left (ErrUnverifiedCredit f.source CFMissingSuspensionSource)
        _ => Right revVia
      tags' <- case f.origin.tag of
        Nothing => Right tags
        Just claimed => do
          let (expSum, expCtor, wantProd) = tagKind claimed
          TSum sid <- pure f.ty | _ => Left (bad f.source)
          True <- pure (sid == expSum) | False => Left (bad f.source)
          Just si <- pure (findSum sid layouts) | Nothing => Left (bad f.source)
          Just cid <- pure (runST (\s => knownCtorIdST {s} si (pure . bodyNode origCb) (pure . bodyRegion origCb) depth region f.source))
            | Nothing => Left (bad f.source)
          True <- pure (cid == expCtor) | False => Left (bad f.source)
          Just known <- pure (mkKnownTag layouts sid cid) | Nothing => Left (bad f.source)
          let isProd = case bodyNode origCb f.source of
                Just n => n.op == OpCon || n.op == OpReuse
                Nothing => False
          True <- pure (isProd == wantProd) | False => Left (bad f.source)
          let verified = if isProd then KnownProducer known else KnownArm known
          putBy sameTagOrigin bad u verified tags
      fields' <- case f.origin.projected of
        Nothing => Right fields
        Just key@(cell, rest) => do
          True <- pure ((bodyNode origCb f.source >>= projection . Result) == Just key)
            | False => Left (bad f.source)
          case SM.lookup cell names of
            Just owner => putUnique bad u (owner, rest) fields
            Nothing => Right fields
      tagOf' <- case f.origin.tagOf of
        Nothing => Right tagOf
        Just subj => do
          Just nd <- pure (bodyNode origCb f.source) | Nothing => Left (bad f.source)
          (_, [x], InstTag) <- pure (viewNode nd) | _ => Left (bad f.source)
          True <- pure (x == subj) | False => Left (bad f.source)
          case SM.lookup subj names of
            Just subj' => putUnique bad u subj' tagOf
            Nothing => Right tagOf
      saved' <- case f.origin.savedNode of
        Nothing => Right saved
        Just nd => do
          Just actual <- pure (bodyNode origCb f.source) | Nothing => Left (bad f.source)
          True <- pure (actual == nd && (actual.op == OpReset || actual.op == OpField))
            | False => Left (bad f.source)
          putUnique bad u actual saved
      Right (revVia', tags', fields', tagOf', saved')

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
      (sources, origSigsUnchanged) = foldCounted counted (SM.empty, True) $ \(saved, same), g, paid =>
        ( if SS.contains g.fnId suspended then SM.insert g.fnId (g ** paid) saved else saved
        , same && sameSig (lookupCallee g.fnId (linkedSignatures prior))
                          (lookupCallee g.fnId (linkedSignatures linked)) )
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
  claimsAndMaps <- foldlM (recordSite sources tgtMap dispCases) (SM.empty, SM.empty, SM.empty) rows
  let (claims, expPinsMap, expViaMap) = claimsAndMaps
  firstResult (\f => mapFst (ErrOwnershipInFunction f.graph.fnName)
                            (audit origSigsUnchanged claims expPinsMap expViaMap (linkedSignatures linked) f))
              (fragments loans)
  where
    sameSig : Maybe FnSig -> Maybe FnSig -> Bool
    sameSig (Just a) (Just b) = a.fnId == b.fnId && a.params == b.params && a.retTy == b.retTy
    sameSig Nothing Nothing   = True
    sameSig _ _               = False

    PinMap : Type
    PinMap = SM.SortedMap FnId (List (UOpId, List UOpId))

    ViaMap : Type
    ViaMap = SM.SortedMap FnId (List (UOpId, (UOpId, List UOpId)))

    recordSite : SM.SortedMap FnId (g : FnGraph ** CallCredits layouts sigs g) ->
                 SM.SortedMap FnId (FnId, FnId) -> SM.SortedMap FnId (SM.SortedMap Integer RegionId) ->
                 (Claims, PinMap, ViaMap) -> Activation layouts -> Check (Claims, PinMap, ViaMap)
    recordSite sources tgtMap dispCases (all, expPins, expVia) a = do
      let named = maybe id (\cb => ErrOwnershipInFunction (checkedGraph cb).fnName) (linkedBody linked a.caller)
      Just r <- pure (route linked dispCases a)
        | Nothing => Left (named (ErrUnverifiedCredit a.site CFInvalidFrameRoute))
      Just source <- pure (lookupCallee a.original (linkedSignatures linked))
        | Nothing => Left (named (ErrUnverifiedCredit a.site CFMissingSuspensionSource))
      counts <- amounts (SM.lookup a.original sources) a
      start <- mapFst named (destinations source.retTy tgtMap a r
                 (claimPure a.dispatch (markSeen r.leave) (claimPure a.caller (markSeen r.enter) all)))
      case a.continuation of
        Sentinel _ => do
          next <- claim a.dispatch (send r.exitId a.actuals counts) start >>= claim a.caller (receive a.loads counts)
          Right (next, expPins, expVia)
        action => do
          let expPins' = SM.insertWith (++) a.caller [(a.site, a.actuals)] expPins
          restored <- claim a.caller (send a.site a.actuals counts) start >>= claim a.dispatch (receive a.loads counts)
          case action of
            Continue target => do
              let Element extra _ = dispatchCredits counts
                  -- The dispatcher records loans by prepending each borrowed load.
                  borrowed = foldl (\pins, (slot, u) =>
                               if slotMode slot.role == Borrow then u :: pins else pins) [] (zip a.fields a.loads)
                  pins = if null borrowed then expPins'
                         else SM.insertWith (++) a.dispatch [(r.exitId, borrowed)] expPins'
              Just origCb <- pure (linkedBody prior a.original)
                | Nothing => Left (named (ErrUnverifiedCredit a.site CFMissingSuspensionSource))
              (viaEntries, orig) <- mapFst named (rebindActivation layouts origCb a r.params)
              let expVia' = SM.insertWith (++) target viaEntries expVia
              next <- claim a.dispatch (send r.exitId a.loads extra) restored >>=
                      claim target (\c => do
                        c1 <- receive r.params counts c
                        merged <- mergeOrigins a.site c1.inherited orig
                        Right ({ rights.origins := merged, inherited := Just merged } c1))
              Right (next, pins, expVia')
            _ => Right (restored, expPins', expVia)

    audit : Bool -> Claims -> PinMap -> ViaMap -> Callees -> Fragment layouts -> Check ()
    audit origSigsUnchanged claims expPinsMap expViaMap sigs (Built g pins via) = do
      let c = fromMaybe emptyCov (SM.lookup g.fnId claims)
      Nothing <- pure (find (\n => n.op == OpFrameOp && not (SS.contains n.nodeId c.checked)) g.nodes)
        | Just n => Left (ErrUnverifiedCredit n.nodeId CFUnmatchedFrameOp)
      let expPins = fromMaybe [] (SM.lookup g.fnId expPinsMap)
          expVia  = fromMaybe [] (SM.lookup g.fnId expViaMap)
      if origSigsUnchanged && isNothing (SM.lookup g.fnId claims) &&
         null pins && null via && null expPins && null expVia &&
         map checkedGraph (linkedBody prior g.fnId) == Just g
        then Right ()
        else do
          let facts = pendingChecks g
          ok <- relocated layouts m.roots sigs c.passed g facts
          pinMap <- matchSites (`ErrUnverifiedCredit` CFUnmatchedFrameOp) expPins pins
          _ <- matchSites (`ErrUnverifiedCredit` CFMissingSuspensionSource) expVia via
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
