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
import UOp.Literal
import UOp.Types
import UOp.Pass.Destination
import UOp.Pass.ExpandReuse
import UOp.Pass.FrameCycles
import UOp.Pass.Layout
import UOp.Pass.STTables

%hide Linear.ST.(>>)
%default total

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
        (linked : LinkedProof ph imports m) -> Maybe (SM.SortedMap Integer RegionId) ->
        Activation table -> Maybe Route
route linked mCases a = do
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
  dCases <- mCases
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
      InstCall callee _ <- pure site.instr | _ => Nothing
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
      InstTailCall fn _ <- pure out.instr | _ => Nothing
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
matchSites : Eq a => (UOpId -> OwnershipError) -> SM.SortedMap UOpId a -> List (UOpId, a) ->
             Check (SM.SortedMap UOpId a)
matchSites err expected actual = do
  rest <- foldlM takeSite expected actual
  case SM.toList rest of
    [] => Right expected
    (u, _) :: _ => Left (err u)
  where
    takeSite : SM.SortedMap UOpId a -> (UOpId, a) -> Check (SM.SortedMap UOpId a)
    takeSite table (u, value) =
      if SM.lookup u table == Just value then Right (SM.delete u table) else Left (err u)

setAgree : Eq a => UOpId -> Maybe a -> a -> Check (Maybe a)
setAgree _ Nothing v = Right (Just v)
setAgree site (Just prev) v =
  if prev == v then Right (Just prev) else Left (ErrUnverifiedCredit site CFBrokenFrameDestination)

claimST : STMap FnId s Coverage -> FnId -> (Coverage -> Check Coverage) -> ST s (Check ())
claimST tbl fn f = do
  cur <- lookupNatMapOr tbl fn emptyCov
  case f cur of
    Left err => pure (Left err)
    Right next => do insertST tbl fn next; pure (Right ())

claimPureST : STMap FnId s Coverage -> FnId -> (Coverage -> Coverage) -> ST s ()
claimPureST tbl fn f = do
  cur <- lookupNatMapOr tbl fn emptyCov
  insertST tbl fn (f cur)

forEachOkST : (a -> ST s (Check ())) -> List a -> ST s (Check ())
forEachOkST _ [] = pure (Right ())
forEachOkST f (x :: xs) = do
  Right () <- f x | Left err => pure (Left err)
  forEachOkST f xs

0 tailEq : {0 u, v : FnGraph} -> {0 us, vs : List FnGraph} -> (u :: us) = (v :: vs) -> us = vs
tailEq Refl = Refl

0 nilNeqCons : {0 x : FnGraph} -> {0 xs : List FnGraph} -> [] = (x :: xs) -> Void
nilNeqCons Refl impossible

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

destinationsST : {0 table : LayoutTable} -> STMap FnId s Coverage ->
                 Ty -> Maybe (FnId, FnId) -> Activation table -> Route -> ST s (Check ())
destinationsST claims result exits a r = case (a.continuation, a.destinations) of
  (Sentinel worker, []) => do
    Right () <- claimST claims worker (setDest a.site Nothing exits (Just result) Nothing)
      | Left err => pure (Left err)
    case (exits, a.loads) of
      (Nothing, _) => pure (Right ())
      (Just ends, [value]) => claimST claims a.caller (setDest a.site Nothing (Just ends) Nothing (Just (a.site, value)))
      _ => pure bad
  (Continue fn, []) => claimST claims fn (setDest a.site Nothing Nothing (Just result) Nothing)
  (Inlined, []) => pure (Right ())
  (Continue fn, [(owner, cursor)]) => do
    Just ends <- pure exits | Nothing => pure bad
    let move : List UOpId -> Maybe (UOpId, UOpId)
        move ids = let ren = zip (map (.source) a.fields) ids in [| MkPair (lookup owner ren) (lookup cursor ren) |]
    Just pair <- pure (move a.actuals) | Nothing => pure bad
    Just (_, h) <- pure (move a.loads) | Nothing => pure bad
    Just incoming <- pure (move r.params) | Nothing => pure bad
    Right () <- claimST claims a.caller (\c => map (\mp => {passed.saved := mp} c)
                  (putUnique (\k => ErrUnverifiedCredit k CFBrokenFrameDestination) a.site pair c.passed.saved))
      | Left err => pure (Left err)
    claimPureST claims a.dispatch (\c => {passed.restored $= (h ::)} c)
    claimST claims fn (setDest a.site (Just incoming) (Just ends) (Just result) Nothing)
  _ => pure bad
  where
    bad : Check ()
    bad = Left (ErrUnverifiedCredit a.site CFBrokenFrameDestination)

auditFrames : {0 sigs : Callees} -> (layouts : LayoutTable) ->
              (counted : Counted layouts sigs original) ->
              (prior : LinkedProof PhPostTRMC imports original) -> (m : UIRModule) ->
              (linked : LinkedProof PhPostFrames imports m) ->
              FrameLoans layouts sigs original counted m -> Check ()
auditFrames layouts counted prior m linked loans = runST $ \s => do
  let rows = activations loans
  suspended <- newSTTable {s} {a = ()} m.nextFn
  forEachST rows (\a => case a.continuation of
    Sentinel _ => pure ()
    _ => insertST suspended a.original ())
  sourcesTbl <- newSTTable {s} {a = (g : FnGraph ** CallCredits layouts sigs g)} m.nextFn
  origSameRef <- newSTRef True
  forCountedST counted (\g, paid => do
    whenST !(containsST suspended g.fnId) (insertST sourcesTbl g.fnId (g ** paid))
    whenST !(readSTRef origSameRef) $
      unlessST (sameSig (lookupCallee g.fnId (linkedSignatures prior))
                        (lookupCallee g.fnId (linkedSignatures linked)))
        (writeSTRef origSameRef False))
  origSigsUnchanged <- readSTRef origSameRef
  dispCasesTbl <- newSTTable {s} {a = SM.SortedMap Integer RegionId} m.nextFn
  forEachST rows (\a => unlessST !(containsST dispCasesTbl a.dispatch) $ do
    let mArms = do
          cb <- linkedBody linked a.dispatch
          rn <- bodyRegion cb (checkedGraph cb).root
          Just (InstSwitch arms _) <- pure (map (.instr) (bodyNode cb rn.term)) | _ => Nothing
          pure (SM.fromList arms)
    whenJustST mArms (insertST dispCasesTbl a.dispatch))
  tgtTbl <- newSTTable {s} {a = (FnId, FnId)} m.nextFn
  Right () <- forEachOkST (\a => case a.continuation of
    Sentinel worker => case linkedBody linked a.caller >>= workerPair . checkedGraph of
      Nothing => pure (Right ())
      Just _ => do
        let pair = (worker, a.dispatch)
        case !(lookupST tgtTbl a.original) of
          Nothing => do insertST tgtTbl a.original pair; pure (Right ())
          Just prev => if prev == pair then pure (Right ())
                       else pure (Left (ErrUnverifiedCredit a.site CFBrokenFrameDestination))
    _ => pure (Right ())) rows | Left err => pure (Left err)
  claimsTbl <- newSTTable {s} {a = Coverage} m.nextFn
  expPinsTbl <- newSTTable {s} {a = SM.SortedMap UOpId (List UOpId)} m.nextFn
  expViaTbl <- newSTTable {s} {a = SM.SortedMap UOpId (UOpId, List UOpId)} m.nextFn
  Right () <- forEachOkST (recordSiteST sourcesTbl tgtTbl dispCasesTbl claimsTbl expPinsTbl expViaTbl) rows
    | Left err => pure (Left err)
  auditRowsST origSigsUnchanged claimsTbl expPinsTbl expViaTbl (linkedSignatures linked)
              (fragments loans) (frameGraphsExact loans) (frameDelta loans)
  where
    sameSig : Maybe FnSig -> Maybe FnSig -> Bool
    sameSig (Just a) (Just b) = a.fnId == b.fnId && a.params == b.params && a.retTy == b.retTy
    sameSig Nothing Nothing   = True
    sameSig _ _               = False

    addCallerSiteST : {0 s : Type} -> STMap FnId s (SM.SortedMap UOpId (List UOpId)) -> FnId -> UOpId -> List UOpId -> ST s (Check ())
    addCallerSiteST tbl fn u val = do
      cur <- lookupNatMapOr tbl fn SM.empty
      case SM.lookup u cur of
        Just _  => pure (Left (ErrUnverifiedCredit u CFUnmatchedFrameOp))
        Nothing => do insertST tbl fn (SM.insert u val cur); pure (Right ())

    addSharedSiteST : {0 s : Type} -> Eq a => (UOpId -> OwnershipError) -> STMap FnId s (SM.SortedMap UOpId a) ->
                      FnId -> UOpId -> a -> ST s (Check ())
    addSharedSiteST err tbl fn u val = do
      cur <- lookupNatMapOr tbl fn SM.empty
      case putUnique err u val cur of
        Left e => pure (Left e)
        Right next => do insertST tbl fn next; pure (Right ())

    recordSiteST : {0 s : Type} -> STMap FnId s (g : FnGraph ** CallCredits layouts sigs g) ->
                   STMap FnId s (FnId, FnId) -> STMap FnId s (SM.SortedMap Integer RegionId) ->
                   STMap FnId s Coverage ->
                   STMap FnId s (SM.SortedMap UOpId (List UOpId)) ->
                   STMap FnId s (SM.SortedMap UOpId (UOpId, List UOpId)) ->
                   Activation layouts -> ST s (Check ())
    recordSiteST sourcesTbl tgtTbl dispCasesTbl claimsTbl expPinsTbl expViaTbl a = do
      let named = maybe id (\cb => ErrOwnershipInFunction (checkedGraph cb).fnName) (linkedBody linked a.caller)
      mCases <- lookupST dispCasesTbl a.dispatch
      Just r <- pure (route linked mCases a)
        | Nothing => pure (Left (named (ErrUnverifiedCredit a.site CFInvalidFrameRoute)))
      Just source <- pure (lookupCallee a.original (linkedSignatures linked))
        | Nothing => pure (Left (named (ErrUnverifiedCredit a.site CFMissingSuspensionSource)))
      mSrc <- lookupST sourcesTbl a.original
      Right counts <- pure (amounts mSrc a) | Left err => pure (Left err)
      claimPureST claimsTbl a.caller (markSeen r.enter)
      claimPureST claimsTbl a.dispatch (markSeen r.leave)
      exits <- lookupST tgtTbl a.original
      Right () <- map (mapFst named) (destinationsST claimsTbl source.retTy exits a r)
        | Left err => pure (Left err)
      case a.continuation of
        Sentinel _ => do
          Right () <- claimST claimsTbl a.dispatch (send r.exitId a.actuals counts) | Left err => pure (Left err)
          claimST claimsTbl a.caller (receive a.loads counts)
        action => do
          Right () <- map (mapFst named) (addCallerSiteST expPinsTbl a.caller a.site a.actuals)
            | Left err => pure (Left err)
          Right () <- claimST claimsTbl a.caller (send a.site a.actuals counts) | Left err => pure (Left err)
          Right () <- claimST claimsTbl a.dispatch (receive a.loads counts) | Left err => pure (Left err)
          case action of
            Continue target => do
              let extra = dispatchCredits counts
                  -- The dispatcher records loans by prepending each borrowed load.
                  borrowed = foldl (\pins, (slot, u) =>
                               if slotMode slot.role == Borrow then u :: pins else pins) [] (zip a.fields a.loads)
              Right () <- ifST (null borrowed) (pure (the (Check ()) (Right ())))
                            (map (mapFst named) (addSharedSiteST (`ErrUnverifiedCredit` CFUnmatchedFrameOp) expPinsTbl a.dispatch r.exitId borrowed))
                | Left err => pure (Left err)
              Just origCb <- pure (linkedBody prior a.original)
                | Nothing => pure (Left (named (ErrUnverifiedCredit a.site CFMissingSuspensionSource)))
              Right (viaEntries, orig) <- pure (mapFst named (rebindActivation layouts origCb a r.params))
                | Left err => pure (Left err)
              Right () <- map (mapFst named) (forEachOkST (\(u, dep) =>
                            addSharedSiteST (`ErrUnverifiedCredit` CFMissingSuspensionSource) expViaTbl target u dep) viaEntries)
                | Left err => pure (Left err)
              Right () <- claimST claimsTbl a.dispatch (send r.exitId a.loads extra) | Left err => pure (Left err)
              claimST claimsTbl target (\c => do
                c1 <- receive r.params counts c
                merged <- mergeOrigins a.site c1.inherited orig
                Right ({ rights.origins := merged, inherited := Just merged } c1))
            _ => pure (Right ())

    auditST : {0 s : Type} -> Bool -> Bool -> STMap FnId s Coverage ->
              STMap FnId s (SM.SortedMap UOpId (List UOpId)) ->
              STMap FnId s (SM.SortedMap UOpId (UOpId, List UOpId)) ->
              Callees -> Fragment layouts -> ST s (Check ())
    auditST kept origSigsUnchanged claimsTbl expPinsTbl expViaTbl sigs (Built g pins via) = do
      mc <- lookupST claimsTbl g.fnId
      mExpPins <- lookupST expPinsTbl g.fnId
      mExpVia <- lookupST expViaTbl g.fnId
      -- A `DeltaKeep` row is identical to its `PhPostTRMC` predecessor (which
      -- forbids `OpFrameOp` by phase), so skip deep equality and node scans.
      if kept && origSigsUnchanged && isNothing mc && null pins && null via &&
         maybe True (isNothing . SM.leftMost) mExpPins &&
         maybe True (isNothing . SM.leftMost) mExpVia
        then pure (Right ())
        else pure $ do
          let c = fromMaybe emptyCov mc
          Nothing <- pure (find (\n => n.op == OpFrameOp && not (SS.contains n.nodeId c.checked)) g.nodes)
            | Just n => Left (ErrUnverifiedCredit n.nodeId CFUnmatchedFrameOp)
          let expPins = fromMaybe SM.empty mExpPins
              expVia  = fromMaybe SM.empty mExpVia
          if origSigsUnchanged && isNothing mc &&
             null pins && null via && isNothing (SM.leftMost expPins) && isNothing (SM.leftMost expVia) &&
             map checkedGraph (linkedBody prior g.fnId) == Just g
            then Right ()
            else do
              let facts = pendingChecks g
              ok <- relocated layouts m.roots sigs c.passed g facts
              pinMap <- matchSites (`ErrUnverifiedCredit` CFUnmatchedFrameOp) expPins pins
              _ <- matchSites (`ErrUnverifiedCredit` CFMissingSuspensionSource) expVia via
              verifyRestored ({ grants := pinMap, via := via } c.rights) layouts sigs g facts ok

    auditRowsST : {0 s : Type} -> {0 xs, ys : List FnGraph} -> Bool -> STMap FnId s Coverage ->
                  STMap FnId s (SM.SortedMap UOpId (List UOpId)) ->
                  STMap FnId s (SM.SortedMap UOpId (UOpId, List UOpId)) ->
                  Callees -> (rs : List (Fragment layouts)) ->
                  (0 exact : map Fragment.graph rs = ys) ->
                  DeltaRow xs ys -> ST s (Check ())
    auditRowsST _ _ _ _ _ [] _ DeltaNil = pure (Right ())
    auditRowsST _ _ _ _ _ (_ :: _) exact DeltaNil = void (nilNeqCons (sym exact))
    auditRowsST same c p v sigs rs exact (DeltaDrop d) = auditRowsST same c p v sigs rs exact d
    auditRowsST same c p v sigs (r :: rs) exact (DeltaKeep d) = do
      Right () <- map (mapFst (ErrOwnershipInFunction r.graph.fnName)) (auditST True same c p v sigs r)
        | Left err => pure (Left err)
      auditRowsST same c p v sigs rs (tailEq exact) d
    auditRowsST same c p v sigs (r :: rs) exact (DeltaReplace d) = do
      Right () <- map (mapFst (ErrOwnershipInFunction r.graph.fnName)) (auditST False same c p v sigs r)
        | Left err => pure (Left err)
      auditRowsST same c p v sigs rs (tailEq exact) d
    auditRowsST same c p v sigs rs _ DeltaAdd =
      forEachOkST (\r => map (mapFst (ErrOwnershipInFunction r.graph.fnName)) (auditST False same c p v sigs r)) rs
    auditRowsST _ _ _ _ _ [] exact (DeltaKeep _) = void (nilNeqCons exact)
    auditRowsST _ _ _ _ _ [] exact (DeltaReplace _) = void (nilNeqCons exact)

export
data FrameReceipt : {0 table : LayoutTable} -> {0 sigs : Callees} -> {0 original : UIRModule} ->
                    {0 counted : Counted table sigs original} ->
                    (0 prior : LinkedProof PhPostTRMC imports original) ->
                    (0 linked : LinkedProof PhPostFrames imports m) ->
                    (0 loans : FrameLoans table sigs original counted m) -> Type where
  Paid : FrameReceipt prior linked loans

export
verifyFrameCredits : {0 sigs : Callees} -> (layouts : LayoutTable) ->
                     (counted : Counted layouts sigs original) ->
                     (prior : LinkedProof PhPostTRMC imports original) -> (m : UIRModule) ->
                     (linked : LinkedProof PhPostFrames imports m) ->
                     (loans : FrameLoans layouts sigs original counted m) ->
                     Either OwnershipError (FrameReceipt prior linked loans)
verifyFrameCredits layouts counted prior m linked loans =
  Paid <$ auditFrames layouts counted prior m linked loans
