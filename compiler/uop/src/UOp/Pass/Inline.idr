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
import UOp.Rust
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- A retained constructor keeps its fields shared. Substituting a field
-- into a remaining unique call would hide the parent from ownership analysis.
preserveFieldOwners : STInlineEnv s -> BodyIndex s -> UOpNode -> UOpId ->
                      Maybe (PeelPlan UOpId) -> ST s (Maybe (PeelPlan UOpId))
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

data Expansion = Body Bool | Arm Nat RegionId (PeelPlan UOpId)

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
  Just key <- pure (carriedProduct info) | Nothing => pure False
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

-- Whole-body admissibility (legality) is checked once purely from body,
-- effect, scope, ownership, and use facts — never from spelling, profile, or
-- size. Erased 0-quantity proofs make illegal transitions unrepresentable
-- with zero runtime traversal or wrapper overhead.
0 LegalOp : OpClass -> Type
LegalOp HardBlocked = Void
LegalOp _           = ()

0 LegalUse : UniqueUse -> Type
LegalUse ConsumesUnique = Void
LegalUse _              = ()

data Admitted : (0 op : OpClass) -> (0 u : UniqueUse) -> (0 ex : Bool) ->
                (0 ret : Bool) -> (0 cnt : Nat) -> Type where
  AdmitRetire : (0 _ : LegalOp op) -> (0 _ : LegalUse u) -> (0 _ : ex = True) ->
                (softTail : Bool) -> Admitted op u ex False 1
  AdmitCopy   : (0 _ : LegalOp op) -> (0 _ : LegalUse u) -> (0 _ : ex = True) ->
                Admitted op u ex ret cnt

0 admittedSound : Admitted op u ex ret cnt -> (LegalOp op, LegalUse u, ex = True)
admittedSound (AdmitRetire o u e _) = (o, u, e)
admittedSound (AdmitCopy o u e)     = (o, u, e)

admitClean : (0 _ : LegalOp op) -> (0 _ : LegalUse u) -> Bool ->
             ScopeShape -> (tail, ret : Bool) -> (cnt : Nat) ->
             Either OptDeclineReason (Admitted op u True ret cnt)
admitClean _   _   _     HasScopedArgs False _     _ = Left DeclInlineHasJoin
admitClean _   _   _     HasJoins      False True  _ = Left DeclInlineRetained
admitClean okO okU _     HasJoins      False False _ = Right (AdmitCopy okO okU Refl)
admitClean okO okU _     _             _     False 1 = Right (AdmitRetire okO okU Refl False)
admitClean okO okU _     _             _     False _ = Right (AdmitCopy okO okU Refl)
admitClean okO okU True  _             _     True  _ = Right (AdmitCopy okO okU Refl)
admitClean okO okU False _             True  True  _ = Right (AdmitCopy okO okU Refl)
admitClean _   _   False _             False True  _ = Left DeclInlineRetained

admitOp : (op : OpClass) -> (0 _ : LegalUse u) -> (ex : Bool) ->
          ScopeShape -> (tail, ret : Bool) -> (cnt : Nat) ->
          Either OptDeclineReason (Admitted op u ex ret cnt)
admitOp HardBlocked  _   _     _  _    _     _ = Left DeclInlineSingleUseBlock
admitOp _            _   False _  _    _     _ = Left DeclInlineNoExitVal
admitOp SoftBlocked  okU True  _  True False 1 = Right (AdmitRetire () okU Refl True)
admitOp SoftBlocked  _   True  _  _    _     _ = Left DeclInlineHasBlockOp
admitOp SingleDelay  okU True  _  _    False _ = Right (AdmitCopy () okU Refl)
admitOp SingleDelay  _   True  _  _    True  _ = Left DeclInlineRetained
admitOp NonLeafClean okU True  sc tail ret   c = admitClean () okU False sc tail ret c
admitOp LeafClean    okU True  sc tail ret   c = admitClean () okU True  sc tail ret c

admitWholeBody : (info : FnInlineInfo) -> (tail, ret : Bool) -> (cnt : Nat) ->
                 Either OptDeclineReason (Admitted info.opClass info.uniqueUse info.hasExitVal ret cnt)
admitWholeBody (MkFnInlineInfo HardBlocked _ _ _ _ _ _ _ _ _ _) _ _ _ = Left DeclInlineSingleUseBlock
admitWholeBody (MkFnInlineInfo _ _ ConsumesUnique _ _ _ _ _ _ _ _) _ _ _ = Left DeclInlineRetained
admitWholeBody (MkFnInlineInfo op sc NoUnique _ ex _ _ _ _ _ _) t r c = admitOp op () ex sc t r c
admitWholeBody (MkFnInlineInfo op sc Preserved _ ex _ _ _ _ _ _) t r c = admitOp op () ex sc t r c
admitWholeBody (MkFnInlineInfo op sc (Carries _ _) _ ex _ _ _ _ _ _) t r c = admitOp op () ex sc t r c
admitWholeBody (MkFnInlineInfo op sc Forwarded _ ex _ _ _ _ _ _) t r c = admitOp op () ex sc t r c

-- Profitability / cost over an already-checked `Admitted` witness.
priceWholeBody : (info : FnInlineInfo) -> (tail, ret : Bool) ->
                 (cnt, cNodes, cRgns : Nat) -> (hotCaller, hotEdge : Bool) ->
                 Admitted info.opClass info.uniqueUse info.hasExitVal ret cnt ->
                 Either OptDeclineReason (Expansion, Bool)
priceWholeBody info tail ret cnt cNodes cRgns hotCaller hotEdge adm =
  let fits = (cNodes <= 256 && cRgns <= 16) || (tail && hotCaller && cNodes <= 384 && cRgns <= 32)
      small = info.nodeCount <= 48 && info.rgnCount <= 4
      retTailOk = ret && tail && fits && info.rgnCount <= 8 && info.nodeCount <= 48
                  && (cnt == 1 || (case info.uniqueUse of
                       Forwarded => cnt <= 4
                       _ => False))
      copyOk = (info.isLeafTiny1Rgn && (tail || info.rootStmts <= 16 || cnt <= 16)) || retTailOk
               || (case (info.opClass, info.scopeShape, info.rootShape) of
                    (LeafClean, TreeRegions, _) =>
                      isLeafPreserved info.uniqueUse && info.rgnCount >= 2 && info.rgnCount <= 8
                      && info.nodeCount <= 40 && (tail || info.hasMemoForce || cnt <= 16 || info.nodeCount <= 32)
                    (SingleDelay, _, _) => info.nodeCount <= 12
                    (_, _, RootTrivialTail) => info.nodeCount <= 8 && (not ret || (tail && fits))
                    (_, SingleRegion, RootReturn) =>
                      not ret && info.rootStmts <= 2 && info.nodeCount <= 8 && cnt <= 4 && (tail || fits)
                    _ => False)
      hotOk = hotEdge && cNodes <= 384 && cRgns <= 24 && info.rgnCount <= 20 && info.nodeCount <= 128 && (not ret || tail)
      tooBig = Left (case (tail, info.scopeShape) of
        (False, HasJoins) => DeclInlineHasJoin
        _ => DeclInlineMultiUseTooLarge cnt info.rgnCount info.nodeCount)
      tryCopy = \ok => if ok && copyOk then Right (Body False, False)
                       else if hotOk then Right (Body False, True) else tooBig
  in case adm of
    AdmitRetire _ _ _ True => if small || fits then Right (Body True, False) else tooBig
    AdmitRetire _ _ _ False =>
      let retireOk = if tail then small || fits else case info.scopeShape of
            SingleRegion => info.nodeCount <= 80 || fits
            TreeRegions  => info.rgnCount <= 16 && info.nodeCount <= 80
                            && ((info.nodeCount <= 24 && info.rgnCount <= 4) || fits)
            _            => False
      in if retireOk then Right (Body True, False) else tryCopy True
    AdmitCopy _ _ _ => tryCopy (case (tail, info.scopeShape) of
      (False, HasJoins) => False
      _ => True)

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

visit : STInlineEnv s -> Nat -> Sweep s -> Maybe KnownArm -> UOpId -> ST s ()
visit env owner sweep arm u = do
  Just n <- indexedNode sweep.scope u | Nothing => pure ()
  let caller = sweep.source
      tail = n.op == OpTailCall
      note = \nm, out => emitOptNoteST env.optNotes PassInline caller.fnName (SubjCallee nm) out
  mTarget <- findCalleeTargetST env owner n (if tail then caller.retTy else n.ty)
  Just (ci, cal, info, key) <- pure mTarget
    | Nothing =>
        whenST (optNotesMatches env.optNotes.cfg caller.fnName) $
          whenJustST (directCall n) (\ct =>
            whenJustST (smLookup ct.callee env.fnByName) (\tci =>
              ifST (tci == owner) (note ct.callee (OptDeclined DeclInlineSelfRec))
                (whenST !(testBitST env.fixed tci) (note ct.callee (OptDeclined DeclInlineFixed)))))
  True <- originalSite sweep.scope u | False => pure ()
  count <- lookupOrST env.callCountTbl ci 0
  retained <- testBitST env.retained ci
  cNodes <- readSTRef sweep.curNodes
  cRgns  <- readSTRef sweep.curRgns
  let wholeRes = admitWholeBody info tail retained count
                 >>= priceWholeBody info tail retained count cNodes cRgns
                       (fnHotness env.profile caller.fnName == HotHint)
                       (isHotCallEdge env.profile caller.fnName cal.fnName)
      notHard = case info.opClass of
        HardBlocked => False
        _ => True
  (mChoice, hotBoosted) <- ifST (retained && not env.allowRetained) (pure (Nothing, False)) $ case arm of
    Just _ => map (\x => (x, False)) (peel env sweep.scope key cal info n arm)
    Nothing =>
      case wholeRes of
        Right (w, False) => pure (Just w, False)
        _ => do
          cyclic <- closesCycle env sweep.scope ci caller cal n info.switchInput key
          forward <- ifST (tail && not retained && not cyclic)
                       (forwardsArgs sweep.scope caller cal n) (pure False)
          rebuild <- ifST (tail && retained && count == 1)
                       (unpackFresh sweep.scope caller cal n) (pure False)
          unpack <- ifST (tail && retained && not rebuild && notHard)
                     (unpackResult env owner sweep.scope caller cal n) (pure False)
          split <- case (tail, carriedProduct info) of
            (False, Just ctor) => do
              Just root <- indexedRegion sweep.scope caller.root | Nothing => pure False
              True <- allListST (bound sweep.scope root) n.src | False => pure False
              onlyFields sweep.scope n ctor
            _ => pure False
          ifST (cyclic || forward || rebuild || unpack || split) (pure (Just (Body False), False)) $
            map (maybe (case wholeRes of
                          Right (hp, True) => (Just hp, True)
                          _ => (Nothing, False)) (\p => (Just p, False)))
                (peel env sweep.scope key cal info n Nothing)
  Just choice <- pure mChoice
    | Nothing => note cal.fnName (OptDeclined (if retained && not env.allowRetained then DeclInlineRetained
                   else either id (const (DeclInlineMultiUseTooLarge count info.rgnCount info.nodeCount)) wholeRes))
  let label : Action
      label = (ci, case choice of
        Body _ => Nothing
        Arm c _ _ => Just c)
      leaf = case (choice, info.opClass) of
        (Body _, LeafClean) => True
        _ => False
  -- Every sibling in the snapshot sees the same history. Only a descendant
  -- exposed by this expansion can re-enter the action on a later sweep.
  ifST (leaf || isNothing (SM.lookup label sweep.prior)) (do
    mEdit <- case choice of
      Body _ => spliceAt sweep.scope cal n cal.root Nothing
      Arm _ entry plan => spliceAt sweep.scope cal n entry (Just plan)
    Just edit <- pure mEdit | Nothing => note cal.fnName (OptDeclined DeclInlineSpliceFailed)
    whenST retained (writeSTRef env.copiedRetained True)
    retireOrDecST env ci (case choice of
      Body unique => unique
      Arm _ _ _ => False) (additions edit)
    -- Once the cycle closes, do not copy the same switch into its
    -- non-recursive entry. Its call count and graph remain authoritative.
    case (info.switchInput, choice) of
      (ForwardTo _ _, Body False) => deleteST env.infoTbl ci
      _ => pure ()
    note cal.fnName (OptApplied (if hotBoosted then AppInlineHotBoost else case choice of
      Arm _ _ _ => AppInlinePeel
      Body _ => if tail then AppInlineTail else AppInlineCall))
    modifySTRef env.statsRef (\a => case choice of
      Arm _ _ _ => { armsPeeled $= S } a
      Body _ => if tail then { tailCallsInlined $= S } a else { callsInlined $= S } a)
    ifST leaf
      (modifySTRef sweep.changed (\p => case p of
        Stable => FewerCalls
        _ => p))
      (modifySTRef sweep.history (SM.insert label ()) >> writeSTRef sweep.changed Expanded)
    modifySTRef sweep.curNodes (+ length cal.nodes)
    modifySTRef sweep.curRgns (+ length cal.regions)
    publish sweep.scope edit)
    (note cal.fnName (OptDeclined DeclInlineHistorySeen))

-- Process every site in the snapshot, even when an earlier splice moves
-- it to a join. Only a new action can expose another set of sites.
sweepCaller : STInlineEnv s -> Nat -> STRef s (SM.SortedMap Action ()) -> Sites -> ST s Progress
sweepCaller env i history sites = do
  Just f <- lookupST env.fnsTbl i | Nothing => pure Stable
  True <- pure (case sites of LocalCalls => anyList isCallNode f.nodes; _ => True) | False => pure Stable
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
  live <- case (progress, sites) of
    (Stable, _) => pure sites
    (_, Inherited _ facts) => map (Inherited [] . SM.fromList) (filterListST (originalSite scope . fst) (SM.toList facts))
    _ => pure sites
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
  nodes : STMap UOpId s UOpNode
  values : STMap UOpId s Value
  payloads : STVec s (Slots Value)
  arrivals : STMap UOpId s (List UOpId)

-- The inlet of a join is the simultaneous assignment on every jump,
-- including repeated uses of the same actual. Loop entry is different.
-- An unrecognised or cyclic arrival contributes Unknown, never a seed.
arrivalsAt : FnGraph -> ST s (STMap UOpId s (List UOpId))
arrivalsAt g = do
  incoming <- newSTTable emptyBound
  whenST (any (\r => r.kind == RgnJoin && not (null r.args)) g.regions) (do
    joins <- newSTTable (regionCapacity g)
    forEachST g.regions (\r => whenST (r.kind == RgnJoin) (insertST joins r.rgnId r.args))
    forEachST g.nodes (\n => do
      InstJump r <- pure n.instr | _ => pure ()
      Just args <- lookupST joins r | Nothing => pure ()
      forEachST (zip args n.src) (\(a, v) => case a.argTy of
        TSum _ => consNatMap incoming a.argId v
        _ => pure ())))
  pure incoming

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
inherit : FnGraph -> List Value -> STMap UOpId s Value -> ST s ()
inherit g args vs = do
  Just root <- pure (fastRootRegion g) | Nothing => pure ()
  forEachST (zip root.params args) (\(u, v) => insertST vs u v)
  forEachST g.nodes (\n => whenJustST (directCall n) (\ct => whenST (ct.callee == g.fnName) $
    forEachST (zip root.params n.src) (\(u, x) => unlessST (u == x) (deleteST vs u))))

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
    whenST (isJust incoming || anyList (isJust . matchConOrAtom) g.nodes) (do
      ns <- loadNodeTblST g.nodes
      let capacity = definitionCapacity g
      vs <- newSTTable capacity
      arrivals <- arrivalsAt g
      whenJustST incoming (\args => inherit g args vs)
      atoms <- newSTRef (the (List KnownArm) [])
      tags <- newSTRef (the (SM.SortedMap UOpId Nat) SM.empty)
      let value = resolve (Origins ns vs payloads arrivals) (S capacity.size)
          observe : UOpId -> ST s ()
          observe u = value u >>= \v => case v of
            Cells _ c _ => modifySTRef tags (SM.insert u c)
            Unknown => pure ()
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
      drain : STRef s (SM.SortedMap Action ()) -> Nat -> ST s Bool
      drain h i = do
        did <- newSTRef False
        whileFuelST (S actions) (do
          Just g <- lookupST env.fnsTbl i | Nothing => pure False
          ch <- expand h i g.nodes
          whenST ch (writeSTRef did True)
          pure ch)
        readSTRef did
  -- Small multi-node SCCs (e.g. mutual tail-recursion through lifted helpers)
  -- get 2 passes with persistent per-member history so cleanup exposes tail inlines.
  forEachST components (\component => do
    let sz = length component
    hs <- mapListST (\i => map (i,) (newSTRef (the (SM.SortedMap Action ()) SM.empty))) component
    whileFuelST (if sz >= 2 && sz <= 8 then 2 else 1) (do
      anyChanged <- newSTRef False
      forEachST hs (\(i, h) => whenST !(drain h i) (writeSTRef anyChanged True))
      readSTRef anyChanged))
  pending <- supplies env components
  forEachST pending (\(i, atoms) => do
    h <- newSTRef (the (SM.SortedMap Action ()) SM.empty)
    _ <- sweepCaller env i h atoms
    ignore (drain h i))
  where
    expand : STRef s (SM.SortedMap Action ()) -> Nat -> List UOpNode -> ST s Bool
    expand _ _ [] = pure False
    expand history i (_ :: rest) = do
      case !(sweepCaller env i history LocalCalls) of
        Stable => pure False
        Expanded => pure True
        FewerCalls => expand history i rest

||| A verified linked constructor plan is required even for a module with no eligible sites.
export
inlineModuleWithOpts : {0 reg : RustRegistry} -> OptNotesConfig -> ProfileHints -> Bool ->
                       (p : ConstructorPlan) ->
                       (0 ok : LinkedProof PhPostDefunc reg (plannedConstructors p)) ->
                       StrMap () ->
                       (UIRModule, InlineStats, StrMap (), List OptNote, Bool)
inlineModuleWithOpts noteCfg prof allowRet plan _ pinned = runST (\s => do
  let mod0 = plannedConstructors plan
      sumTbl = plannedRows plan
  j0Ref <- newSTRef {s} (the Nat 0)
  initFns <- mapListST (\fg => do
    (g2, c2)  <- foldLocalConFieldsST sumTbl (normalizeDenseIds fg)
    (g3, j)   <- simplifyJoinsST g2
    (g3b, c3) <- ifConvertPureSwitchesST g3
    (g4, c4)  <- collapseBoolSwitchesST g3b
    modifySTRef j0Ref (+ j)
    pure (if c2 || j > 0 || c3 || c4 then conservativeDce g4 else g4)) mod0.fns
  (env, components) <- buildInitialEnvWithOptsST noteCfg prof allowRet ({ fns := initFns } mod0) sumTbl
               ({ joinsSimplified := !(readSTRef j0Ref) } (constructorStats plan)) (originalCount plan)
               (fixedFunctions plan)
               (mapMaybe (\(i, f) => map (const i) (smLookup f.fnName pinned)) (zip [0 .. length initFns] initFns))
  nextPinnedRef <- newSTRef pinned
  forRangeST 0 env.fnCount (\i => whenST !(testBitST env.retained i) $
    whenJustST !(lookupST env.fnsTbl i) (\fg => modifySTRef nextPinnedRef (smInsert fg.fnName ())))
  runInlinePeelST env components
  mod2 <- compactLiveFunctionsST env
  mFinalRef <- newSTRef (the Nat 0)
  fnsFinal <- mapListST (\fg => do
    (fg1, m1) <- inlineNonEscapingMemosST fg
    modifySTRef mFinalRef (+ m1)
    pure (if m1 > 0 then conservativeDce fg1 else fg1)) mod2.fns
  mFinal <- readSTRef mFinalRef
  pure ({ fns := fnsFinal } mod2, { memosInlined $= (+ mFinal) } !(readSTRef env.statsRef),
        !(readSTRef nextPinnedRef), !(readOptNotesST env.optNotes), !(readSTRef env.copiedRetained)))
