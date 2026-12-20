-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Interprocedural inlining and arm peeling over the selected constructor
||| workers. Function names and signatures are fixed throughout this stage.
module UOp.Pass.Inline

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Demand
import public UOp.Pass.InlineUtil
import public UOp.Pass.InlineGraph
import public UOp.Pass.InlineScore
import public UOp.Pass.InlineFold
import public UOp.Pass.InlineSwitch
import public UOp.Pass.InlineJoin
import public UOp.Pass.InlineMemo
import public UOp.Pass.InlineCaf
import public UOp.Pass.InlineEnv
import public UOp.Pass.InlineSpec
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.ProfileHints
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- A retained constructor keeps its fields shared. Substituting a field
-- into a remaining unique call would hide the parent from ownership analysis.
preserveFieldOwners : STInlineEnv s -> BodyIndex s -> UOpNode -> UOpId ->
                      Maybe PeelPlan -> ST s (Maybe PeelPlan)
preserveFieldOwners env caller site arg plan@(Just (MkPeelPlan fields@(_ :: _) nodes _)) = do
  let exposed : Ty -> UOpId -> Bool
      exposed (TSum _) u = any ((== u) . fst) fields
      exposed _ _ = False
  forwards <- anyListST (\nd => case directCall nd of
    Just ct => do
      Just i <- pure (smLookup ct.callee env.fnByName) | Nothing => pure True
      Just target <- lookupST env.fnsTbl i | Nothing => pure True
      pure (passesToUniqueParam exposed target.params nd.src)
    _ => pure False) nodes
  ifST forwards (do
    unique <- onlyReader caller arg site.nodeId
    pure (if unique then plan else Nothing)) (pure plan)
preserveFieldOwners _ _ _ _ plan = pure plan

data Expansion = Body Bool | Arm Nat RegionId PeelPlan

bound : BodyIndex s -> RegionNode -> UOpId -> ST s Bool
bound scope root u = do
  Just v <- indexedNode scope u | Nothing => pure (isJust (parameterAt root u))
  pure (not (floatingRecipe v))

-- Only the discriminant may be pending. In a verified graph every other
-- non-recipe at this tail site is an already executed binding. Replacing
-- the call by the switch demands the same closure at the same point.
closesCycle : STInlineEnv s -> BodyIndex s -> Nat -> FnGraph -> FnGraph -> UOpNode ->
              SwitchInput -> Maybe UOpId -> ST s Bool
closesCycle env scope ci caller cal n (ForwardTo _ name) (Just key) = do
  True <- pure (n.op == OpTailCall && name == caller.fnName) | False => pure False
  False <- testBitST env.retained ci | True => pure False
  True <- pure (count (== key) n.src == 1) | False => pure False
  Just root <- indexedRegion scope caller.root | Nothing => pure False
  True <- onlyCallerSite scope cal.fnName | False => pure False
  allListST (\u => if u == key then pure True else bound scope root u) n.src
closesCycle _ _ _ _ _ _ _ _ = pure False

-- A permutation can close a recursive edge even when several arms use
-- the same forwarding body. Every operand must already be bound, since
-- reordering a pending recipe could change the first strict demand.
forwardsArgs : BodyIndex s -> FnGraph -> FnGraph -> UOpNode -> ST s Bool
forwardsArgs scope caller cal site = do
  [r] <- pure cal.regions | _ => pure False
  False <- pure (case r.stmts of _ :: _ :: _ => True; _ => False) | True => pure False
  Just term <- pure (lookupNode r.term cal.nodes) | Nothing => pure False
  True <- pure (term.instr == InstTailCall caller.fnName && null r.decls &&
                caller.retTy == cal.retTy && all (\a => a.argMode /= Unique) r.args)
    | False => pure False
  Just root <- indexedRegion scope caller.root | Nothing => pure False
  Just from <- pure (forward r.stmts (SM.fromList (map (\a => (a.argId,argSpec a)) r.args)))
    | Nothing => pure False
  True <- pure (bijection from term.src root.args) | False => pure False
  allListST (bound scope root) site.src
  where
    -- An immutable update and its literal operands stay at this exact
    -- tail site. It replaces one input slot and must itself be used once.
    forward : List UOpId -> SM.SortedMap UOpId (Ty, OwnershipMode) ->
              Maybe (SM.SortedMap UOpId (Ty, OwnershipMode))
    forward [] slots = Just slots
    forward [u] slots = do
      n <- lookupNode u cal.nodes
      InstExtCall (BuiltinCall sym) <- pure n.instr | _ => Nothing
      let s = builtinExtSym sym
      True <- pure (immutableLeaf n.ty && canEliminate s.effects && all ((== Borrow) . snd) s.params)
        | False => Nothing
      let literal = \v => case map (.instr) (lookupNode v cal.nodes) of
            Just (InstConst _) => True
            _ => False
      [x] <- pure (filter (not . literal) n.src) | _ => Nothing
      True <- pure (SM.lookup x slots == Just (n.ty, Owned)) | False => Nothing
      pure (SM.insert u (n.ty, Owned) (SM.delete x slots))
    forward _ _ = Nothing

    bijection : SM.SortedMap UOpId (Ty, OwnershipMode) -> List UOpId -> List BlockArg -> Bool
    bijection rest [] [] = null rest
    bijection rest (u :: us) (a :: args) =
      SM.lookup u rest == Just (argSpec a) && bijection (SM.delete u rest) us args
    bijection _ _ _ = False

-- A projection followed by construction can expose a copy of an intact
-- record. Each exclusive input must be fresh here and have exactly one
-- use, including duplicate occurrences at this site. Keep the original
-- proof root and move no pending computation into the consumer.
unpackFresh : BodyIndex s -> FnGraph -> FnGraph -> UOpNode -> ST s Bool
unpackFresh scope caller cal site = do
  [r] <- pure cal.regions | _ => pure False
  True <- pure (any uniqueSumArg r.args && all recordStep cal.nodes) | False => pure False
  Just root <- indexedRegion scope caller.root | Nothing => pure False
  allListST (input root) (zip r.args site.src)
  where
    recordStep : UOpNode -> Bool
    recordStep n = case n.instr of
      InstField _ _ _ => True
      InstCon _ _ FreshCell => True
      InstReturn => True
      _ => False

    input : RegionNode -> (BlockArg, UOpId) -> ST s Bool
    input root (p,u) = case p.argMode of
      Unique => do
        Just n <- indexedNode scope u | Nothing => pure False
        InstCon _ _ FreshCell <- pure n.instr | _ => pure False
        True <- pure (n.home == site.home) | False => pure False
        onlyReader scope u site.nodeId
      _ => bound scope root u

-- Expose an immediate consumer only when it observes the components of
-- one fresh result. Its original proof root stays in the environment.
unpackResult : STInlineEnv s -> Nat -> BodyIndex s -> FnGraph -> FnGraph -> UOpNode -> ST s Bool
unpackResult env owner scope caller cal site = do
  Just r <- pure (fastRootRegion cal) | Nothing => pure False
  True <- pure (all (\b => elem b.kind [RgnFnBody, RgnSwitchArm, RgnJoin]) cal.regions)
    | False => pure False
  [(p, u)] <- pure (filter (\(p,_) => p.argMode == Unique) (zip r.args site.src)) | _ => pure False
  Just producer <- indexedNode scope u | Nothing => pure False
  InstCall _ <- pure producer.instr | _ => pure False
  True <- pure (producer.home == site.home) | False => pure False
  Just (_, _, info, _) <- findCalleeTargetST env owner producer producer.ty | Nothing => pure False
  Just key <- pure info.product | Nothing => pure False
  Just body <- indexedRegion scope site.home | Nothing => pure False
  True <- pure (take 1 (reverse body.stmts) == [u]) | False => pure False
  True <- onlyCallerSite scope cal.fnName | False => pure False
  True <- onlyReader scope u site.nodeId | False => pure False
  Just root <- indexedRegion scope caller.root | Nothing => pure False
  let established = \v => if isJust (parameterAt body v) then pure True else bound scope root v
  True <- allListST established (producer.src ++ site.src) | False => pure False
  let uses = filter (\n => elem p.argId n.src) cal.nodes
      projection = \n => case n.instr of
        InstField s c _ => n.home == r.rgnId && key == (s,c)
        _ => False
  pure (not (null uses) && all projection uses)

-- A tail copy of a retained helper preserves every uniqueness promise when
-- no non-root region introduces a Unique sum parameter and every root Unique
-- sum parameter is either already bound to a Unique sum parameter of `caller`
-- or cannot acquire a known constructor tag or propagate a promise in `cal`
-- (multi-constructor sum used only in a non-newtype fresh constructor that
-- flows solely to `InstReturn`, or at a Unique sum parameter of a retained,
-- non-identity, non-leaf-inlinable direct callee).
preservesUniqueParamsST : STInlineEnv s -> FnGraph -> FnGraph -> UOpNode -> ST s Bool
preservesUniqueParamsST env caller cal site =
  if not (all (\r => r.rgnId == cal.root || not (any uniqueSumArg r.args)) cal.regions)
    then pure False
    else case (fastRootRegion caller, fastRootRegion cal) of
      (Just cRoot, Just calRoot) => checkArgs cRoot.args calRoot.args site.src
      _ => pure False
  where
    callerUnique : List BlockArg -> UOpId -> Bool
    callerUnique cArgs arg = any (\a => a.argId == arg && uniqueSumArg a) cArgs

    allUniquePositions : UOpId -> List (Ty, OwnershipMode) -> List UOpId -> Bool
    allUniquePositions _ [] [] = True
    allUniquePositions p ((TSum _, Unique) :: ps) (_ :: xs) = allUniquePositions p ps xs
    allUniquePositions p (_ :: ps) (x :: xs) = x /= p && allUniquePositions p ps xs
    allUniquePositions _ _ _ = False

    isZeroUnitTy : Ty -> Bool
    isZeroUnitTy TUnit = True
    isZeroUnitTy (TSum zsid) =
      case fieldsAt env.sumTbl zsid 0 of
        Just [] => isNothing (fieldsAt env.sumTbl zsid 1)
        _ => False
    isZeroUnitTy _ = False

    hasTwoNonZeroFields : List Ty -> Bool
    hasTwoNonZeroFields fs =
      case filter (not . isZeroUnitTy) fs of
        (_ :: _ :: _) => True
        _ => False

    notNewtypeWrapper : Nat -> Bool
    notNewtypeWrapper csid =
      isJust (fieldsAt env.sumTbl csid 1)
        || maybe False hasTwoNonZeroFields (fieldsAt env.sumTbl csid 0)

    returnedFreshCon : Nat -> UOpId -> List UOpNode -> Bool
    returnedFreshCon Z _ _ = False
    returnedFreshCon (S _) _ [] = True
    returnedFreshCon (S fuel) u (nd :: rest) =
      if not (elem u nd.src) then returnedFreshCon (S fuel) u rest
      else case nd.instr of
        InstReturn => returnedFreshCon (S fuel) u rest
        InstCon csid _ FreshCell =>
          notNewtypeWrapper csid
            && returnedFreshCon fuel nd.nodeId cal.nodes
            && returnedFreshCon (S fuel) u rest
        _ => False

    fixedBoundary : FnInlineInfo -> Bool
    fixedBoundary tInfo =
      not tInfo.isLeafTiny1Rgn
        && not tInfo.isLeafTinySwitch
        && not tInfo.isTinyLam1Rgn
        && not tInfo.isTinyDelay
        && isNothing tInfo.product

    safeUseST : UOpId -> UOpNode -> ST s Bool
    safeUseST p n =
      if not (elem p n.src) then pure True
      else case n.instr of
        InstCon csid _ FreshCell =>
          pure (notNewtypeWrapper csid
                && returnedFreshCon (S (length cal.nodes)) n.nodeId cal.nodes)
        InstCall nm     => calleeTakesUnique nm
        InstTailCall nm => calleeTakesUnique nm
        _               => pure False
      where
        calleeTakesUnique : String -> ST s Bool
        calleeTakesUnique nm = case smLookup nm env.fnByName of
          Nothing => pure False
          Just i => do
            True <- testBitST env.retained i | False => pure False
            Just target <- lookupST env.fnsTbl i | Nothing => pure False
            False <- pure (isUniqueIdentityFn target) | True => pure False
            isFixed <- testBitST env.fixed i
            okBoundary <- ifST isFixed (pure True) (do
              Just tInfo <- lookupST env.infoTbl i | Nothing => pure False
              pure (fixedBoundary tInfo))
            pure (okBoundary && allUniquePositions p target.params n.src)

    opaqueInCalST : Nat -> UOpId -> ST s Bool
    opaqueInCalST sid p =
      if isJust (fieldsAt env.sumTbl sid 1)
        then allListST (safeUseST p) cal.nodes
        else pure False

    checkArgs : List BlockArg -> List BlockArg -> List UOpId -> ST s Bool
    checkArgs _ [] [] = pure True
    checkArgs cArgs (MkBlockArg p (TSum sid) Unique :: ps) (arg :: args) = do
      ok <- if callerUnique cArgs arg then pure True else opaqueInCalST sid p
      if ok then checkArgs cArgs ps args else pure False
    checkArgs cArgs (_ :: ps) (_ :: args) = checkArgs cArgs ps args
    checkArgs _ _ _ = pure False

-- Only an unshared complete body may retire its original function. A
-- proof root still pays for its original body even with a single caller.
-- Keep giant multi-arm dispatchers from absorbing non-tiny single-use tail
-- callees: a `musttail` jump costs one branch, whereas splicing hundreds of
-- large arms inflates frames, drags non-cyclic callees into cyclic SCCs,
-- and triggers superlinear backend codegen.
wholeBody : ProfileHints -> String -> FnInlineInfo -> FnGraph -> Nat -> Nat -> Nat -> Bool -> Bool -> Bool -> Maybe Expansion
wholeBody prof callerNm info cal callerNodes callerRgns count tail retained uniqueOk =
  let hotCaller = fnHotness prof callerNm == HotHint
      callerFits = (callerNodes <= 256 && callerRgns <= 16)
                   || (hotCaller && callerNodes <= 384 && callerRgns <= 32) in
  if tail then
    let calSmall = length cal.nodes <= 48 && length cal.regions <= 4
        single = not retained && count == 1 && not info.hasSingleUseBlock && (calSmall || callerFits)
        safeRetainedCopy = retained && callerFits && length cal.nodes <= 48 && length cal.regions <= 8
                           && uniqueOk && (info.isTrivialTail || info.isTinyCaseSwitch) in
    if single || info.isLeafTiny1Rgn || info.isLeafTinySwitch || info.isTinyLam1Rgn
       || (not retained && (info.isTrivialTail || info.isTinyCaseSwitch))
       || safeRetainedCopy
      then Just (Body single) else Nothing
  else
    let stmts = maybe 0 (\r => length r.stmts) (fastRootRegion cal)
        calTinySw = length cal.nodes <= 24 && length cal.regions <= 4
        callerFits = callerNodes <= 256 && callerRgns <= 16
        single = not retained && count == 1 &&
                 (info.isSingleUse1Rgn || (info.isSingleUseSwitch && (calTinySw || callerFits)))
        leaf = info.isLeafTiny1Rgn && (stmts <= 16 || count <= 16)
        branches = info.isLeafTinySwitch && info.hasExitVal &&
                   (info.hasMemoForce || count <= 16 || length cal.nodes <= 32)
    in if single || leaf || branches || (callerFits && info.isTinyLam1Rgn) || info.isTinyDelay || (not retained && info.isTrivialTail) then Just (Body single) else Nothing

-- Payloads here are immutable observations of constructors, never SSA ids.
-- A join preserves a tag on unanimous arrivals. Keep all of their producer
-- rows so a later projection can ask the same question at one exact slot.
data Value = Unknown | Cells Nat Nat (List Nat)

agree : List Value -> Value
agree [] = Unknown
agree [x] = x
agree (Unknown :: _) = Unknown
agree (Cells sid cid rows :: xs) =
  case traverse compatible xs of
    Nothing => Unknown
    Just more => Cells sid cid (map fst (SM.toList (foldl add SM.empty (rows :: more))))
  where
    compatible : Value -> Maybe (List Nat)
    compatible (Cells s c rs) = if sid == s && cid == c then Just rs else Nothing
    compatible Unknown = Nothing
    add : SM.SortedMap Nat () -> List Nat -> SM.SortedMap Nat ()
    add = foldl (\seen, i => SM.insert i () seen)

record KnownArm where
  constructor DispatchAt
  site : UOpId
  operand : UOpId
  sumId : Nat
  ctorId : Nat

-- A second visit can consume only the observations just proved on this
-- snapshot. An empty list of proved calls never means "scan all calls".
data Sites = LocalCalls | Inherited (List KnownArm) (SM.SortedMap UOpId Nat)

-- Splicing can reveal further observations of the same value. Record the
-- value's tag once and discharge all reads before cleanup renumbers ids.
applyTags : Sites -> FnGraph -> (FnGraph, Bool)
applyTags LocalCalls g = (g, False)
applyTags (Inherited _ facts) g =
  let tags = SM.fromList (mapMaybe readTag g.nodes)
      live = \u => isNothing (SM.lookup u tags)
      replace = \n => maybe n (knownTag n) (SM.lookup n.nodeId tags)
  in if null tags then (g, False) else
       ({ nodes $= map replace, regions $= map (\r => retainBindings r (filter live r.stmts)) } g, True)
  where
    readTag : UOpNode -> Maybe (UOpId, Nat)
    readTag n = case (n.instr, n.src) of
      (InstTag, [v]) => map (\c => (n.nodeId, c)) (SM.lookup v facts)
      _ => Nothing

peel : STInlineEnv s -> BodyIndex s -> Maybe UOpId -> FnGraph -> FnInlineInfo ->
       UOpNode -> Maybe KnownArm -> ST s (Maybe Expansion)
peel env scope key cal info site known = do
  TagOf _ p <- pure info.switchInput | _ => pure Nothing
  Just arg <- pure key | Nothing => pure Nothing
  Just (sid, cid, fields) <- case known of
    Just arm => do
      live <- originalSite scope arg
      pure (if live && arg == arm.operand then Just (arm.sumId, arm.ctorId, Nothing) else Nothing)
    Nothing => do
      local <- indexedConstructor scope site.home arg
      pure (map (\(s,c,fields) => (s,c,Just fields)) local)
    | Nothing => pure Nothing
  Just root <- pure (fastRootRegion cal) | Nothing => pure Nothing
  Just sw <- pure (lookupNode root.term cal.nodes) | Nothing => pure Nothing
  InstSwitch arms fall <- pure sw.instr | _ => pure Nothing
  let r = dispatch (cast cid) arms fall
  candidate <- canPeelArmST cal r p sid cid fields (site.op == OpCall) False
  plan <- preserveFieldOwners env scope site arg candidate
  pure (map (Arm cid r) plan)

-- A recursive edge can reappear after cleanup. Distinguish each known
-- constructor arm from a complete body, independently of renumbered SSA ids.
Action : Type
Action = (Nat, Maybe Nat)

-- A leaf removes a direct call without adding one. It can reappear when
-- inlining another case block exposes an independent call to the same leaf.
data Progress = Stable | FewerCalls | Expanded

record Sweep (0 s : Type) where
  constructor Scanning
  scope : BodyIndex s
  source : FnGraph
  curNodes : STRef s Nat
  curRgns : STRef s Nat
  prior : SM.SortedMap Action ()
  history : STRef s (SM.SortedMap Action ())
  changed : STRef s Progress

-- Explain why `wholeBody` declined a candidate callee (only evaluated when
-- `--opt-notes` is enabled and matches the caller).
explainInlineDecline : FnInlineInfo -> Nat -> Bool -> Bool -> OptDeclineReason
explainInlineDecline info count tail retained =
  if retained && (count == 1 || info.isTrivialTail || info.isTinyCaseSwitch) then DeclInlineRetained
  else if info.hasSingleUseBlock then DeclInlineSingleUseBlock
  else if info.hasBlockOp then DeclInlineHasBlockOp
  else if info.hasJoinRgn && not (tail && info.isTinyCaseSwitch) then DeclInlineHasJoin
  else if not info.hasExitVal then DeclInlineNoExitVal
  else DeclInlineMultiUseTooLarge count info.rgnCount info.nodeCount

-- Untrusted profile-guided inlining boost: when a loaded profile identifies a
-- hot caller -> callee edge, allow inlining a copy (`Body False`) of a clean
-- moderate-sized callee even across joins or multiple call sites. Never retires
-- a retained function, never bypasses `hasSingleUseBlock` or `hasBlockOp`, and
-- never bypasses `preservesUniqueParamsST` for a callee with Unique sum params.
hotProfileChoice : ProfileHints -> String -> FnGraph -> FnInlineInfo -> Nat -> Nat -> Bool -> Bool -> Maybe Expansion
hotProfileChoice prof callerNm cal info callerNodes callerRgns tail uniqueOk =
  if isHotCallEdge prof callerNm cal.fnName
     && callerNodes <= 384 && callerRgns <= 24
     && not info.hasSingleUseBlock && not info.hasBlockOp
     && info.hasExitVal && info.rgnCount <= 20 && info.nodeCount <= 128
     && (not (hasUniqueSumParam cal) || (tail && uniqueOk))
    then Just (Body False)
    else Nothing

visit : STInlineEnv s -> Nat -> Sweep s -> Maybe KnownArm -> UOpId -> ST s ()
visit env owner sweep arm u = do
  Just n <- indexedNode sweep.scope u | Nothing => pure ()
  let caller = sweep.source
      tail = n.op == OpTailCall
  mTarget <- findCalleeTargetST env owner n (if tail then caller.retTy else n.ty)
  Just (ci, cal, info, key) <- pure mTarget
    | Nothing =>
        whenST (optNotesMatches env.optNotes.cfg caller.fnName) $
          whenJustST (directCall n) (\ct =>
            whenJustST (smLookup ct.callee env.fnByName) (\tci =>
              ifST (tci == owner)
                (emitOptNoteST env.optNotes PassInline caller.fnName (SubjCallee ct.callee) (OptDeclined DeclInlineSelfRec))
                (whenST !(testBitST env.fixed tci)
                  (emitOptNoteST env.optNotes PassInline caller.fnName (SubjCallee ct.callee) (OptDeclined DeclInlineFixed)))))
  True <- originalSite sweep.scope u | False => pure ()
  count <- lookupOrST env.callCountTbl ci 0
  retained <- testBitST env.retained ci
  cNodes <- readSTRef sweep.curNodes
  cRgns  <- readSTRef sweep.curRgns
  (mChoice, hotBoosted) <- case arm of
    Just _ => map (\x => (x, False)) (peel env sweep.scope key cal info n arm)
    Nothing => do
      uniqueOk <- ifST (tail && retained
                        && (info.isTrivialTail || info.isTinyCaseSwitch
                            || isHotCallEdge env.profile caller.fnName cal.fnName))
                    (preservesUniqueParamsST env caller cal n)
                    (pure False)
      case wholeBody env.profile caller.fnName info cal cNodes cRgns count tail retained uniqueOk of
        Just w => pure (Just w, False)
        Nothing => do
          cyclic <- closesCycle env sweep.scope ci caller cal n info.switchInput key
          forward <- ifST (tail && not retained && not cyclic)
                       (forwardsArgs sweep.scope caller cal n) (pure False)
          rebuild <- ifST (tail && retained && count == 1)
                       (unpackFresh sweep.scope caller cal n) (pure False)
          unpack <- ifST (tail && retained && not rebuild && not info.hasSingleUseBlock)
                     (unpackResult env owner sweep.scope caller cal n) (pure False)
          split <- case (tail,info.product) of
            (False, Just ctor) => do
              Just root <- indexedRegion sweep.scope caller.root | Nothing => pure False
              True <- allListST (bound sweep.scope root) n.src | False => pure False
              onlyFields sweep.scope n ctor
            _ => pure False
          ifST (cyclic || forward || rebuild || unpack || split)
            (pure (Just (Body False), False))
            (do peeled <- peel env sweep.scope key cal info n Nothing
                case peeled of
                  Just p => pure (Just p, False)
                  Nothing => case hotProfileChoice env.profile caller.fnName cal info cNodes cRgns tail uniqueOk of
                    Just hp => pure (Just hp, True)
                    Nothing => pure (Nothing, False))
  Just choice <- pure mChoice
    | Nothing =>
        emitOptNoteST env.optNotes PassInline caller.fnName (SubjCallee cal.fnName)
          (OptDeclined (explainInlineDecline info count tail retained))
  let label : Action
      label = (ci, case choice of Body _ => Nothing; Arm c _ _ => Just c)
      leaf = case choice of
        Body _ => info.isLeafTiny1Rgn || info.isLeafTinySwitch || isJust info.product
        Arm _ _ _ => False
  -- Every sibling in the snapshot sees the same history. Only a descendant
  -- exposed by this expansion can re-enter the action on a later sweep.
  ifST (leaf || isNothing (SM.lookup label sweep.prior)) (do
    mEdit <- case choice of
      Body _ => spliceAt sweep.scope cal n cal.root Nothing
      Arm _ entry plan => spliceAt sweep.scope cal n entry (Just plan)
    Just edit <- pure mEdit
      | Nothing =>
          emitOptNoteST env.optNotes PassInline caller.fnName (SubjCallee cal.fnName) (OptDeclined DeclInlineSpliceFailed)
    let retire = case choice of Body unique => unique; Arm _ _ _ => False
    retireOrDecST env ci retire (additions edit)
    -- Once the cycle closes, do not copy the same switch into its
    -- non-recursive entry. Its call count and graph remain authoritative.
    case (info.switchInput, choice) of
      (ForwardTo _ _, Body False) => deleteST env.infoTbl ci
      _ => pure ()
    let appKind : OptAppliedKind
        appKind = if hotBoosted then AppInlineHotBoost
                  else case choice of
                    Arm _ _ _ => AppInlinePeel
                    Body _ => if tail then AppInlineTail else AppInlineCall
    emitOptNoteST env.optNotes PassInline caller.fnName (SubjCallee cal.fnName) (OptApplied appKind)
    modifySTRef env.statsRef (\a => case choice of
      Arm _ _ _ => { armsPeeled $= S } a
      Body _ => if tail then { tailCallsInlined $= S } a else { callsInlined $= S } a)
    ifST leaf
      (modifySTRef sweep.changed (\p => case p of Stable => FewerCalls; _ => p))
      (modifySTRef sweep.history (SM.insert label ()) >> writeSTRef sweep.changed Expanded)
    modifySTRef sweep.curNodes (+ length cal.nodes)
    modifySTRef sweep.curRgns (+ length cal.regions)
    publish sweep.scope edit)
    (emitOptNoteST env.optNotes PassInline caller.fnName (SubjCallee cal.fnName) (OptDeclined DeclInlineHistorySeen))

-- Process every site in the snapshot, even when an earlier splice moves
-- it to a join. Only a new action can expose another set of sites.
sweepCaller : STInlineEnv s -> Nat -> STRef s (SM.SortedMap Action ()) -> Sites -> ST s Progress
sweepCaller env i history sites = do
  Just f <- lookupST env.fnsTbl i | Nothing => pure Stable
  True <- pure (case sites of LocalCalls => any isCallNode f.nodes; _ => True) | False => pure Stable
  scope <- indexBody f
  curNodes <- newSTRef (length f.nodes)
  curRgns  <- newSTRef (length f.regions)
  prior <- readSTRef history
  changed <- newSTRef Stable
  let sweep = Scanning scope f curNodes curRgns prior history changed
  case sites of
    LocalCalls => forEachST f.regions (\r => do
      forEachST r.stmts (visit env i sweep Nothing)
      visit env i sweep Nothing r.term)
    Inherited atoms _ => forEachST atoms (\a => visit env i sweep (Just a) a.site)
  progress <- readSTRef changed
  after <- case progress of
    Stable => pure f
    _ => readBody scope f
  live <- case (sites, progress) of
    (_, Stable) => pure sites
    (LocalCalls, _) => pure sites
    (Inherited _ facts, _) => do
      current <- filterListST (originalSite scope . fst) (SM.toList facts)
      pure (Inherited [] (SM.fromList current))
  let (body, tagged) = applyTags live after
  ifST (case progress of Stable => tagged; _ => True) (do
    subCallCountsST env body.nodes
    (clean, m, j) <- cleanupAfterInlineST env body
    addCallCountsST env clean.nodes
    insertST env.fnsTbl i clean
    info <- classifyFnST clean
    insertST env.infoTbl i info
    modifySTRef env.statsRef (\a => { memosInlined $= (+ m), joinsSimplified $= (+ j) } a)
    pure progress) (pure Stable)

record Supply (0 s : Type) where
  constructor Origins
  nodes : STTable s UOpNode
  values : STTable s Value
  payloads : STVec s (Slots Value)
  arrivals : STTable s (List UOpId)

-- The inlet of a join is the simultaneous assignment on every jump,
-- including repeated uses of the same actual. Loop entry is different.
-- An unrecognised or cyclic arrival contributes Unknown, never a seed.
arrivalsAt : FnGraph -> ST s (STTable s (List UOpId))
arrivalsAt g = do
  incoming <- newSTTable 0
  whenST (any (\r => r.kind == RgnJoin && not (null r.args)) g.regions) (do
    joins <- newSTTable (regionCapacity g)
    forEachST g.regions (\r => whenST (r.kind == RgnJoin) (insertST joins r.rgnId r.args))
    forEachST g.nodes (\n => do
      InstJump r <- pure n.instr | _ => pure ()
      Just args <- lookupST joins r | Nothing => pure ()
      send incoming args n.src))
  pure incoming
  where
    send : STTable s (List UOpId) -> List BlockArg -> List UOpId -> ST s ()
    send into (a :: rest) (v :: vs) = do
      case a.argTy of
        TSum _ => consNatMap into a.argId v
        _ => pure ()
      send into rest vs
    send _ _ _ = pure ()

-- A producer is stored once, even in a shared DAG. Projection follows
-- direct slots of that producer set without expanding other subtrees.
resolve : Supply s -> Nat -> UOpId -> ST s Value
resolve _ Z _ = pure Unknown
resolve ix (S depth) u = do
  Nothing <- lookupST ix.values u | Just v => pure v
  insertST ix.values u Unknown
  let child = resolve ix depth
  v <- case !(lookupST ix.nodes u) of
    Nothing => do
      Just inputs <- lookupST ix.arrivals u | Nothing => pure Unknown
      map agree (mapListST child inputs)
    Just n => case (matchConOrAtom n, n.instr, n.src) of
      (Just (s, c), _, []) => pure (Cells s c [])
      (Just (s, c), _, xs) => do
        fields <- mapListST child xs
        row <- pushSTVec ix.payloads (slotsOf fields)
        pure (Cells s c [row])
      (_, InstField s c k, [p]) => do
        Cells a b rows <- child p | _ => pure Unknown
        True <- pure (s == a && c == b) | False => pure Unknown
        Just projections <- mapStrictST (\i => do
          row <- readSTVec ix.payloads i
          pure (row >>= slotAt k)) rows | Nothing => pure Unknown
        pure (agree projections)
      _ => pure Unknown
  insertST ix.values u v
  pure v

-- Inlining exposes the actual environment of a recursive consumer. A
-- single outside edge establishes its initial values. The induction step
-- keeps precisely the formals preserved by every self edge, including
-- ordinary non-tail recursion. A changed slot is unknown from the outset.
inherit : FnGraph -> List Value -> STTable s Value -> ST s ()
inherit g args vs = do
  Just root <- pure (fastRootRegion g) | Nothing => pure ()
  forEachST (zip root.params args) (\(u, v) => insertST vs u v)
  forEachST (mapMaybe selfArgs g.nodes) (\xs =>
    forEachST (zip root.params xs) (\(u, x) => unlessST (u == x) (deleteST vs u)))
  where
    selfArgs : UOpNode -> Maybe (List UOpId)
    selfArgs n = case directCall n of
      Just ct => if ct.callee == g.fnName then Just n.src else Nothing
      _ => Nothing

-- Walk callers first over a frozen graph. A missing input (including a
-- backedge in a mutual component) conveys no information. Compute all
-- evidence before the first splice can change a call or renumber a node.
supplies : STInlineEnv s -> List (List Nat) -> ST s (List (Nat, Sites))
supplies env components = do
  fs <- toListST env.fnsTbl
  let d = observeCalls (MkUIRModule env.entryName env.sums [] (map snd fs))
  inputs <- newSTTable env.fnCount
  payloads <- newSTVec 0
  work <- newSTRef (the (List (Nat, Sites)) [])
  forEachST (reverse components) (\group => forEachST group (\i => do
    Just g <- lookupST env.fnsTbl i | Nothing => pure ()
    incoming <- lookupST inputs i
    whenST (isJust incoming || any (isJust . matchConOrAtom) g.nodes) (do
      ns <- loadNodeTblST g.nodes
      let capacity = definitionCapacity g
      vs <- newSTTable capacity
      arrivals <- arrivalsAt g
      whenJustST incoming (\args => inherit g args vs)
      atoms <- newSTRef (the (List KnownArm) [])
      tags <- newSTRef (the (SM.SortedMap UOpId Nat) SM.empty)
      let value = resolve (Origins ns vs payloads arrivals) (S capacity)
          observe : UOpId -> ST s ()
          observe u = do
            v <- value u
            case v of
              Unknown => pure ()
              Cells _ c _ => modifySTRef tags (SM.insert u c)
      forEachST g.regions (\r => forEachST (r.stmts ++ [r.term]) (\id => do
        Just n <- lookupST ns id | Nothing => pure ()
        whenST (n.op == OpTag) (forEachST n.src observe)
        Just ct <- pure (directCall n) | _ => pure ()
        let name = ct.callee
        True <- pure (name /= g.fnName) | False => pure ()
        Just j <- pure (smLookup name env.fnByName) | Nothing => pure ()
        whenST (externalCalls d name == 1 && privateBoundary d name) (do
          pinned <- testBitST env.retained j
          unlessST pinned (do
            args <- mapListST value n.src
            whenST (any known args) (insertST inputs j args)))
        Just info <- lookupST env.infoTbl j | Nothing => pure ()
        TagOf _ _ <- pure info.switchInput | _ => pure ()
        (_, Just u) <- pure (callInputs info.switchInput n.src) | _ => pure ()
        -- A direct producer already went through the local ownership
        -- check. Never retry a rejected field substitution through tags.
        a <- lookupST ns u
        Nothing <- pure (a >>= matchConOrAtom) | Just _ => pure ()
        Cells sid cid rows <- value u | _ => pure ()
        False <- ifST (null rows) (pure False) (testBitST env.retained j) | True => pure ()
        modifySTRef tags (SM.insert u cid)
        modifySTRef atoms (DispatchAt n.nodeId u sid cid ::)))
      found <- readSTRef atoms
      -- A selected arm may read another argument that was only forwarded
      -- at the original site. Carry all invariant formals into that splice.
      unlessST (null found) (do
        Just root <- pure (fastRootRegion g) | Nothing => pure ()
        forEachST root.params observe)
      folded <- readSTRef tags
      unlessST (null found && null folded)
        (modifySTRef work ((i, Inherited (reverse found) folded) ::)))))
  readSTRef work
  where
    known : Value -> Bool
    known Unknown = False
    known _ = True

runInlinePeelST : STInlineEnv s -> List (List Nat) -> ST s ()
runInlinePeelST env components = do
  -- During one caller's expansion every other body is fixed or retired.
  -- Each has at most one root switch and one complete-body action. Each
  -- expanding sweep consumes at least one distinct action. Between them
  -- each leaf-only sweep strictly decreases the current number of calls.
  let width = foldl (\n, (_, ctors) => max n (length ctors)) 0 env.sums
      actions = env.fnCount * S width
  forEachST components (\component =>
    let sz = length component in
    if sz >= 2 && sz <= 8
      then do
        -- Small multi-node SCC (e.g. mutual tail-recursion through `case_block_in_*`
        -- helpers): a caller visited before its helper cannot see cleaned-up
        -- `memo_delay`s (`&&`/`||`). Re-sweep up to 2 passes with persistent
        -- per-member history so helper cleanup exposes cycle-collapsing tail inlines.
        histories <- newSTTable env.fnCount
        forEachST component (\i => do
          h <- newSTRef (the (SM.SortedMap Action ()) SM.empty)
          insertST histories i h)
        whileFuelST 2 (do
          anyChanged <- newSTRef False
          forEachST component (\i => do
            Just h <- lookupST histories i | Nothing => pure ()
            whileFuelST (S actions) (do
              Just g <- lookupST env.fnsTbl i | Nothing => pure False
              ch <- expand h i g.nodes
              whenST ch (writeSTRef anyChanged True)
              pure ch))
          readSTRef anyChanged)
      else
        forEachST component (\i => do
          history <- newSTRef (the (SM.SortedMap Action ()) SM.empty)
          whileFuelST (S actions) (do
            Just g <- lookupST env.fnsTbl i | Nothing => pure False
            expand history i g.nodes)))
  pending <- supplies env components
  forEachST pending (\(i, atoms) => do
    history <- newSTRef (the (SM.SortedMap Action ()) SM.empty)
    _ <- sweepCaller env i history atoms
    whileFuelST (S actions) (do
      Just g <- lookupST env.fnsTbl i | Nothing => pure False
      expand history i g.nodes))
  where
    expand : STRef s (SM.SortedMap Action ()) -> Nat -> List UOpNode -> ST s Bool
    expand _ _ [] = pure False
    expand history i (_ :: rest) = do
      case !(sweepCaller env i history LocalCalls) of
        Stable => pure False
        Expanded => pure True
        FewerCalls => expand history i rest

||| A constructor plan is required even for a module with no eligible sites.
export
inlineModuleWithOpts : OptNotesConfig -> ProfileHints -> ConstructorPlan -> StrMap () ->
                       (UIRModule, InlineStats, StrMap (), List OptNote)
inlineModuleWithOpts noteCfg prof plan pinned = runST (\s => do
  let mod0 = plannedConstructors plan
      sumTbl = plannedRows plan
  initFnsVec <- newSTVec {s} (length mod0.fns)
  j0Ref      <- newSTRef (the Nat 0)
  forEachST mod0.fns (\fg => do
    let g1 = normalizeDenseIds fg
    (g2, c2)  <- foldLocalConFieldsST sumTbl g1
    (g3, j)   <- simplifyJoinsST g2
    (g3b, c3) <- ifConvertPureSwitchesST g3
    (g4, c4)  <- collapseBoolSwitchesST g3b
    let g5 = if c2 || j > 0 || c3 || c4 then conservativeDce g4 else g4
    modifySTRef j0Ref (+ j)
    _ <- pushSTVec initFnsVec g5; pure ())
  initFns <- toListSTVec initFnsVec
  j0      <- readSTRef j0Ref
  let extraRetained : Nat -> List FnGraph -> List Nat -> List Nat
      extraRetained _ [] acc = acc
      extraRetained i (f :: fs) acc =
        extraRetained (S i) fs (if isJust (smLookup f.fnName pinned) then i :: acc else acc)
  (env, components) <- buildInitialEnvWithOptsST noteCfg prof ({ fns := initFns } mod0) sumTbl
               ({ joinsSimplified := j0 } (constructorStats plan)) (originalCount plan)
               (fixedFunctions plan) (extraRetained 0 initFns [])
  nextPinnedRef <- newSTRef pinned
  forRangeST 0 env.fnCount (\i => whenST !(testBitST env.retained i) $
    whenJustST !(lookupST env.fnsTbl i) (\fg => modifySTRef nextPinnedRef (smInsert fg.fnName ())))
  runInlinePeelST env components
  mod2 <- compactLiveFunctionsST env
  finalVec  <- newSTVec (length mod2.fns)
  mFinalRef <- newSTRef (the Nat 0)
  forEachST mod2.fns (\fg => do
    (fg1, m1) <- inlineNonEscapingMemosST fg
    let fg2 = if m1 > 0 then conservativeDce fg1 else fg1
    modifySTRef mFinalRef (+ m1)
    _ <- pushSTVec finalVec fg2; pure ())
  fnsFinal <- toListSTVec finalVec
  mFinal   <- readSTRef mFinalRef
  st0      <- readSTRef env.statsRef
  nextPinned <- readSTRef nextPinnedRef
  notes    <- readOptNotesST env.optNotes
  pure ({ fns := fnsFinal } mod2, { memosInlined $= (+ mFinal) } st0, nextPinned, notes))

export
inlineModuleRetained : ConstructorPlan -> StrMap () -> (UIRModule, InlineStats, StrMap ())
inlineModuleRetained plan pinned =
  let (m, st, np, _) = inlineModuleWithOpts OptNotesOff emptyProfileHints plan pinned
  in (m, st, np)

export
inlineModuleWithStats : ConstructorPlan -> (UIRModule, InlineStats)
inlineModuleWithStats plan =
  let (m, st, _) = inlineModuleRetained plan smEmpty
  in (m, st)
