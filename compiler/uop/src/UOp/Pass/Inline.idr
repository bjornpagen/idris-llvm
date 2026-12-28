-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Interprocedural inlining, constructor specialization, and arm peeling.
||| Single optimization path: whole-body inlining goes strictly through
||| `Admitted`; fold fusion lives solely in `FoldPlan`/`FoldWorker`; local
||| switch/if-conversion lives solely in `Rewrite`.
module UOp.Pass.Inline

import Control.WellFounded
import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.SortedSet as SS
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Module
import UOp.Pass.Dce
import UOp.Pass.Carrier
import UOp.Pass.InlineClone
import public UOp.Pass.InlineEnv
import UOp.Pass.InlineFold
import public UOp.Pass.InlineGraph
import UOp.Pass.InlineMemo
import public UOp.Pass.InlineScore
import public UOp.Pass.InlineUtil
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.Rewrite
import UOp.Pass.RewritePure
import UOp.Pass.STTables
import UOp.Props
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

public export
data InlineFailure
  = DemandFailure VerifyError
  | PlanFailure VerifyError
  | InlineFailureAtLink VerifyError
  | InlineResidualFrontier Nat
  | InlineRewriteFailed RewriteError

public export
Show InlineFailure where
  show (DemandFailure e) = "cannot plan constructor demand: " ++ show e
  show (PlanFailure e) = "verify failed at constructor-plan(PostDefunc): " ++ show e
  show (InlineFailureAtLink e) = "verify failed at inline(PostDefunc): " ++ show e
  show (InlineResidualFrontier n) = "inline frontier non-empty at stop: " ++ show n
  show (InlineRewriteFailed e) = "local rewrite failed during inline: " ++ show e

UMap : Type -> Type
UMap = SM.SortedMap UOpId

isSelfCall : FnId -> UOpNode -> Bool
isSelfCall nm n = maybe False ((== nm) . (.callee)) (directCall n)

-- Non-Unique ownership modes and sealed constructor payloads.
data OpenMode : OwnershipMode -> Type where
  ModeOwned  : OpenMode Owned
  ModeBorrow : OpenMode Borrow

openMode : (m : OwnershipMode) -> Maybe (OpenMode m)
openMode Owned = Just ModeOwned
openMode Borrow = Just ModeBorrow
openMode Unique = Nothing

fieldAllowed : TypeEnv -> {0 m : OwnershipMode} -> OpenMode m -> Ty -> Bool
fieldAllowed _ ModeOwned t = not (isStrictlyLinearTy t)
fieldAllowed env ModeBorrow t = isUnboxedScalar t && isSendTy env t

checkPayload : (rows : ConstructorRows) -> (env : TypeEnv) -> {0 mode : OwnershipMode} -> OpenMode mode ->
               (sid : Nat) -> (n : UOpNode) -> Nat ->
               Either (Maybe OptDeclineReason) (ConstructorPayload rows sid n)
checkPayload rows env om sid n uses = case matchPayload rows sid n of
  Nothing => Left Nothing
  Just p@(MkPayload _ [] _ _) => Right p
  Just p@(MkPayload _ fs _ _) =>
    if uses /= 1 then Left (Just DeclClosMultiUseVal)
    else if all (fieldAllowed env om . Builtin.fst) fs then Right p
    else Left (Just DeclClosFieldNotAllowed)

data ParamArg : (0 rows : ConstructorRows) -> (0 env : TypeEnv) -> Type where
  PassArg : (formal : BlockArg) -> UOpId -> ParamArg rows env
  OpenArg : (formal : BlockArg) -> (sid : Nat) -> (origSite : OrigConId) ->
            {0 nd : UOpNode} -> (0 _ : OpenMode formal.argMode) ->
            ConstructorPayload rows sid nd -> (0 _ : formal.argTy = TSum sid) -> ParamArg rows env

argFormal : ParamArg rows env -> BlockArg
argFormal (PassArg a _) = a
argFormal (OpenArg a _ _ _ _ _) = a

argOpening : ParamArg rows env -> Maybe (Nat, Nat, Nat, OrigConId)
argOpening (PassArg _ _) = Nothing
argOpening (OpenArg _ sid site _ (MkPayload c pfs _ _) _) = Just (sid, c, length pfs, site)

actuals : List (ParamArg rows env) -> List UOpId
actuals [] = []
actuals (PassArg _ u :: ps) = u :: actuals ps
actuals (OpenArg _ _ _ _ (MkPayload _ fs _ _) _ :: ps) = map Builtin.snd fs ++ actuals ps

fieldSpec : OwnershipMode -> (Ty, UOpId) -> (Ty, OwnershipMode)
fieldSpec m (t, _) = (t, m)

record Worker where
  constructor AtWorker
  self : FnId
  name : String

bindFormals : Bound Definitions -> List BlockArg -> List (ParamArg rows env) ->
              Maybe (List BlockArg, List (UOpId, Nat, Nat, OrigConId, List UOpId))
bindFormals _ [] [] = Just ([], [])
bindFormals fresh (ra :: ras) (p :: rest) =
  let fa = argFormal p in
  if fa.argId /= ra.argId || argSpec fa /= argSpec ra then Nothing else case p of
    PassArg a _ => map (\(fs, os) => (a :: fs, os)) (bindFormals fresh ras rest)
    OpenArg a sid site _ (MkPayload cid pfs _ _) _ =>
      let fs = freshArgs fresh (map (fieldSpec a.argMode) pfs)
      in map (\(mfs, mos) => (fs ++ mfs, (a.argId, sid, cid, site, map argId fs) :: mos))
             (bindFormals (spanning (.argId) fresh fs) ras rest)
bindFormals _ _ _ = Nothing

specializeST : Worker -> FnGraph -> List (ParamArg rows env) ->
               SM.SortedMap UOpId OrigConId ->
               ST s (Either InlineFailure (FnGraph, SM.SortedMap UOpId OrigConId))
specializeST w f args calConMap = do
  Just (formals, opened) <- pure (fastRootRegion f >>= (\r => bindFormals (definitionCapacity f) r.args args))
    | Nothing => pure (Left (PlanFailure (ErrInFunction w.name (ErrBadRootRegion f.root))))
  let om = SM.fromList (map (\o@(u, _, _, _, _) => (u, o)) opened)
      (sub, tags) = foldl (\st@(sb, tg), n => case (n.instr, n.src) of
        (InstTag, [p]) => maybe st (\(_, _, c, _, _) => (sb, SM.insert n.nodeId c tg)) (SM.lookup p om)
        (InstField s c fi, [p]) => maybe st (\fv => (SM.insert n.nodeId fv sb, tg))
          (SM.lookup p om >>= (\(_, os, oc0, _, fs) => if os == s && oc0 == c then listNth fi fs else Nothing))
        _ => st) (the (UMap UOpId, UMap Nat) (SM.empty, SM.empty)) f.nodes
      nodes1 = mapMaybe (\n => case SM.lookup n.nodeId tags of
        Just c => Just (knownTag n c)
        Nothing => if isJust (SM.lookup n.nodeId sub) then Nothing
                   else let n1 = withNodeSrc n (remapSrc (\u => fromMaybe u (SM.lookup u sub)) n.src)
                        in Just $ if isSelfCall f.fnId n1
                                    then retargetCall n1 w.self (concatMap (\u => maybe [u] (\(_, _, _, _, fs) => fs) (SM.lookup u om)) n1.src)
                                    else n1) f.nodes
      rgns1 = map (\r => let r1 = retainBindings r (filter (\u => isNothing (SM.lookup u sub) && isNothing (SM.lookup u tags)) r.stmts)
                         in if r1.rgnId == f.root then { args := formals } r1 else r1) f.regions
  Right folded <- foldLocalST LocalSwitches (MkFnGraph w.self w.name f.retTy f.root nodes1 rgns1)
    | Left rwErr => pure (Left (InlineRewriteFailed rwErr))
  let g2 = folded.graph
      unused = if null opened then om else foldl (\m, n => foldl (flip SM.delete) m n.src) om g2.nodes
      rebuilt = filter (\(u, _, _, _, _) => isNothing (SM.lookup u unused)) opened
      conMap1 = foldl (\m, (u, _, _, site, _) => SM.insert u site m) calConMap rebuilt
  pure . Right $ (, conMap1) $ case (rebuilt, fastRootRegion g2) of
    (need@(_ :: _), Just r0) =>
      let built = map (\(u, s, c, _, fs) => if null fs
                        then ((mkPureNode u (TSum s) g2.root [] (InstConst (CAtom s c))).node, Nothing)
                        else ((mkStmtNode u (TSum s) g2.root fs (InstCon s c FreshCell)).node, Just u)) need
      in { nodes := map Builtin.fst built ++ g2.nodes
         , regions := replaceRegion (insertBindings r0 (mapMaybe Builtin.snd built ++ r0.stmts)) g2.regions } g2
    _ => g2

seedFnCons : FnGraph -> SM.SortedMap UOpId OrigConId
seedFnCons fg = foldl (\acc, nd =>
  if isJust (matchConOrAtom nd) then SM.insert nd.nodeId (fg.fnId, nd.nodeId) acc else acc) SM.empty fg.nodes

seedModuleCons : UIRModule -> SM.SortedMap FnId (SM.SortedMap UOpId OrigConId)
seedModuleCons m = foldl (\acc, fg => SM.insert fg.fnId (seedFnCons fg) acc) SM.empty m.fns

baseOrigin : FnGraph -> SpecOrigin
baseOrigin f = baseOriginOf f.fnId (maybe 0 (length . (.args)) (fastRootRegion f))

-- Single constructor-specialization planner (duplicate fold-fusion tower deleted).
data ConsumerSlot : (0 rows : ConstructorRows) -> Type where
  PlainSlot    : BlockArg -> ConsumerSlot rows
  ObservedSlot : (a : BlockArg) -> (sid : Nat) -> OpenMode a.argMode ->
                 (0 _ : a.argTy = TSum sid) -> ConsumerSlot rows

isActiveSlot : ConsumerSlot rows -> Bool
isActiveSlot (PlainSlot _) = False
isActiveSlot _ = True

-- Inlining can retire the last call and its worker. The key stays spent,
-- but only a surviving body may supply the target of another call.
data Reservation = RetiredSpec | LiveSpec Worker

SpecCache : Type
SpecCache = SM.SortedMap SpecKey Reservation

carrySpec : FnFacts (Maybe (FnGraph, Bool)) -> Reservation -> Reservation
carrySpec _ RetiredSpec = RetiredSpec
carrySpec bodies live@(LiveSpec w) = maybe RetiredSpec (const live) (factAt bodies w.self)

InlineSpent : Type
InlineSpent = SM.SortedMap InlineKey ()

record ConstructorPlan (0 imports : RustRegistry) (0 roots : List1 FnId) where
  constructor Planned
  program : Program PhPostDefunc imports
  linked : LinkedProof PhPostDefunc imports (programModule program)
  0 entries : program.roots = roots
  rows : ConstructorRows
  stats : InlineStats
  originals : Bound Functions
  fixed : List FnId
  origins : SM.SortedMap FnId SpecOrigin
  conOrigins : SM.SortedMap FnId (SM.SortedMap UOpId OrigConId)
  spentSpecs : SpecCache
  newSpecs : Nat

record Planner (0 s : Type) (rows : ConstructorRows) (env : TypeEnv) where
  constructor Search
  nameFor   : FnId -> String
  originals : FnFacts (Maybe (FnGraph, Bool))
  promised  : VisitedView FnId s
  consumers : STMap FnId s (Maybe (List (ConsumerSlot rows)))
  emit      : STRef s (SpecCache, List FnGraph, Bound Functions, InlineStats,
                       SM.SortedMap FnId SpecOrigin, SM.SortedMap FnId (SM.SortedMap UOpId OrigConId), Nat)
  optNotes  : OptNoteLog s
  error     : STRef s (Maybe InlineFailure)

-- The positional index occurs once per self call. A second occurrence of
-- the same formal must be off-position, which retires it permanently.
data SlotUse = Watching Nat Nat Nat Bool

consumerST : {rows : ConstructorRows} -> FnGraph -> ST s (Maybe (List (ConsumerSlot rows)))
consumerST f = do
  Just root <- pure (fastRootRegion f) | Nothing => pure Nothing
  let seed : (Nat, BlockArg) -> Maybe (UOpId, SlotUse)
      seed (k, MkBlockArg aid (TSum sid) _) = Just (aid, Watching k sid 0 False)
      seed _ = Nothing
      candidates = mapMaybe seed (indexFrom 0 root.args)
  False <- pure (null candidates) | True => pure Nothing
  uses <- fromListNatMap (spanning Builtin.fst emptyBound candidates) candidates
  calls <- foldListST (\num, n =>
    if isSelfCall f.fnId n then do
      forEachST (indexFrom 0 n.src) (\(i, u) => modifyST uses u (\cur => do
        Watching k sid hits seen <- cur
        if i == k then Just (Watching k sid (S hits) seen) else Nothing))
      pure (S num)
    else do
      forEachST n.src (\u => modifyST uses u (\cur => do
        Watching k sid hits _ <- cur
        let seen = Just (Watching k sid hits True)
        case n.instr of
          InstTag => seen
          InstField s _ _ => if s == sid then seen else Nothing
          _ => Nothing))
      pure num) Z f.nodes
  let classify : BlockArg -> ST s (ConsumerSlot rows)
      classify a@(MkBlockArg aid (TSum sid) am) = do
        Just (Watching _ _ hits True) <- lookupST uses aid | _ => pure (PlainSlot a)
        Just om <- pure (openMode am) | Nothing => pure (PlainSlot a)
        pure (if hits == calls then ObservedSlot (MkBlockArg aid (TSum sid) am) sid om Refl else PlainSlot a)
      classify a = pure (PlainSlot a)
  slots <- mapListST classify root.args
  pure (if any isActiveSlot slots then Just slots else Nothing)

argument : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> String -> CallScope s ->
           SM.SortedMap UOpId OrigConId -> UOpNode -> ((ConsumerSlot rows, (FormalPath, List OrigConId)), UOpId) -> ST s (ParamArg rows env)
argument st callerNm scope callerCons site ((ObservedSlot a sid om eq, (_, ancSites)), u) = do
  let pass = PassArg a u
  -- Require `n.home == site.home` so outer constructors are never opened inside loops (Bug #9d).
  Just n <- lookupST scope.nodes u | Nothing => pure pass
  True <- pure (n.home == site.home) | False => pure pass
  Just uses <- readIdTable scope.uses u | Nothing => pure pass
  -- Look up exact input `OrigConId` for `u` (fail closed if absent); admit two distinct
  -- concrete `Cons` cells while rejecting any recursive backedge reusing the same `OrigConId`.
  Just origSite <- pure (SM.lookup u callerCons) | Nothing => pure pass
  case checkPayload rows env om sid n uses of
    Left mWhy => maybe (pure ()) (\why => emitOptNoteST st.optNotes PassClosureSpec callerNm (SubjNode n.nodeId) (OptDeclined why)) mWhy >> pure pass
    Right pay =>
      if admitConOpening origSite ancSites
        then pure (OpenArg a sid origSite om pay eq)
        else pure pass
argument _ _ _ _ _ ((PlainSlot a, _), u) = pure (PassArg a u)

hasUniqueRgn : FnGraph -> Bool
hasUniqueRgn f = any (\r => any (\a => a.argMode == Unique) r.args) f.regions

keepsPromises : Planner s rows env -> FnGraph -> FnGraph -> ST s Bool
keepsPromises st orig spec = do
  needed <- foldListST (\acc, n => do
    Just ct <- pure (directCall n) | Nothing => pure acc
    if !(memberVisited st.promised ct.callee) then pure (SM.insert ct.callee () acc) else pure acc) SM.empty orig.nodes
  pure (null needed || null (foldl (\acc, n => maybe acc (\ct => SM.delete ct.callee acc) (directCall n)) needed spec.nodes))

requestSpec : Planner s rows env -> FnGraph -> List (ParamArg rows env) -> ST s (Maybe Worker)
requestSpec st body args = do
  let slotOps = map argOpening args
  True <- pure (any isJust slotOps) | False => pure Nothing
  (sel, ws, end, sts, origs, conMap, nov) <- readSTRef st.emit
  let calOrigin = fromMaybe (baseOrigin body) (SM.lookup body.fnId origs)
      newPat = mergeSpecPatPositional calOrigin.pat calOrigin.slotPaths slotOps
      key = (calOrigin.origFn, newPat)
  case SM.lookup key sel of
    Just (LiveSpec w) => pure (Just w)
    prior => do
      let (fn, next) = allot end
          w = AtWorker fn (st.nameFor fn)
          calCons = fromMaybe SM.empty (SM.lookup body.fnId conMap)
      Right (made, madeCons) <- specializeST w body args calCons
        | Left err => writeSTRef st.error (Just err) >> pure Nothing
      let MkCompactedMap f carriedCons = compactInlineMap madeCons made
          newOrigin = MkSpecOrigin calOrigin.origFn newPat (extendSlotPositional calOrigin.slotPaths slotOps)
      if not !(keepsPromises st body f) then pure Nothing
        else do
          writeSTRef st.emit (SM.insert key (LiveSpec w) sel, f :: ws, next, { specsCreated $= S } sts,
                              SM.insert fn newOrigin origs, SM.insert fn carriedCons conMap, maybe (S nov) (const nov) prior)
          pure (Just w)

planBody : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> CallEdges s m -> STRef s Bool ->
           {ds : Declarations} -> Function PhPostDefunc ds -> ST s (Function PhPostDefunc ds)
planBody st edges editedRef held = do
  let f = held.graph
  False <- pure (null !(calleesST edges f.fnId) || isGpuKernelFn f) | True => pure held
  -- New workers have fresh identities. Original constructor sites stay
  -- fixed during this sweep, and a call can never be one of those sites.
  (_, _, _, _, known, sites, _) <- readSTRef st.emit
  Just callerCons <- pure (SM.lookup f.fnId sites) | Nothing => pure held
  False <- pure (null callerCons) | True => pure held
  scope <- indexScope f
  changed <- newSTRef False
  visitCalls scope f (\site, _ => do
    Just ct <- pure (directCall site) | Nothing => pure ()
    Just (cal, True) <- pure (factAt st.originals ct.callee) | _ => pure ()
    mc <- lookupST st.consumers cal.fnId >>= maybe (consumerST cal >>= (\c => insertST st.consumers cal.fnId c >> pure c)) pure
    whenJustST mc (\calSlots => whenST (length site.src == length calSlots) $ do
      let calOrigin = fromMaybe (baseOrigin cal) (SM.lookup cal.fnId known)
      -- Positional check ensures `calOrigin.slotPaths` aligns 1-to-1 with `calSlots` and `site.src`.
      whenST (length calOrigin.slotPaths == length calSlots) $ do
        args <- mapListST (argument st f.fnName scope callerCons site) (zip (zip calSlots calOrigin.slotPaths) site.src)
        whenJustST !(requestSpec st cal args) (\w =>
          emitOptNoteST st.optNotes PassClosureSpec f.fnName (SubjCallee cal.fnName) (OptApplied AppClosureSpecialized) >>
          writeSTRef changed True >>
          insertST scope.nodes site.nodeId (retargetCall site w.self (actuals args)))))
  True <- readSTRef changed | False => pure held
  writeSTRef editedRef True
  ns <- mapListST (\n => lookupNatMapOr scope.nodes n.nodeId n) f.nodes
  (sel, ws, end, sts, origs, conMap, nov) <- readSTRef st.emit
  let MkCompactedMap c carried = compactInlineMap callerCons ({ nodes := ns } f)
  writeSTRef st.emit (sel, ws, end, sts, origs, SM.insert f.fnId carried conMap, nov)
  pure (fresh c)

planWorkersWith : OptNotesConfig -> SM.SortedMap FnId SpecOrigin ->
                  SM.SortedMap FnId (SM.SortedMap UOpId OrigConId) -> SpecCache ->
                  (p : Program PhPostDefunc imports) -> (demands : Demands) ->
                  (0 observed : demandProgram demands = programModule p) ->
                  LinkedProof PhPostDefunc imports (programModule p) -> (0 pinned : p.roots = roots) ->
                  Either InlineFailure (ConstructorPlan imports roots, List OptNote)
planWorkersWith cfg priorOrigins priorCons priorSpecs p demands observed valid pinned =
  runST (\s => do
    let m = programModule p
        used = moduleLabels m
        label = \fn => freshLabel used ("__idris_demand_" ++ show fn.ordinal)
        rows = constructorRows m.sums
    edges <- callEdgesST {s} m
    promised <- carriersST hasUniqueRgn m edges
    (targets, fixed) <- foldListST (\(ts, roots), f =>
      let local = privateBoundary demands f.fnId
      in pure ((f.fnId, Just (f, local && not (hasUniqueRgn f))) :: ts, if local then roots else f.fnId :: roots)) ([], []) m.fns
    err <- newSTRef (the (Maybe InlineFailure) Nothing)
    let current = factsFrom Nothing m.nextFn targets
    st <- pure (Search {rows} {env = moduleTypeEnvOf m} label current promised !(newSTTable m.nextFn)
      !(newSTRef (map (carrySpec current) priorSpecs, [], m.nextFn, emptyInlineStats, priorOrigins, priorCons, 0)) !(newOptNoteLog cfg) err)
    editedRef <- newSTRef False
    bodies <- mapListST (planBody st edges editedRef) p.bodies
    Nothing <- readSTRef err | Just e => pure (Left e)
    (specs, ws, end, stats, origins, conMap, nov) <- readSTRef st.emit
    anyEdited <- readSTRef editedRef
    if nov == 0 && not anyEdited
      then pure (Right (Planned p valid pinned rows stats m.nextFn fixed origins conMap specs 0, !(readOptNotesST st.optNotes)))
      else do
        let updated = bodies ++ map fresh (reverse ws)
        Right ok' <- pure (linkProgram (withBodies p end updated)) | Left e => pure (Left (PlanFailure e))
        pure (Right (Planned (withBodies p end updated) ok' pinned rows stats m.nextFn fixed origins conMap specs nov, !(readOptNotesST st.optNotes))))

-- Each join splices one ordered block. Its left statement count determines
-- the declaration shift on the right, independent of how merges associate.
-- The erased node count pays for one tail-recursive flattening traversal.
data JoinRope : Nat -> Nat -> Type where
  JLeaf : (ss : List UOpId) -> List (Nat, RegionId) -> JoinRope 1 (length ss)
  JCat  : {0 n, m, b : Nat} -> {a : Nat} ->
          JoinRope n a -> JoinRope m b -> JoinRope (S (n + m)) (a + b)

data JoinStack : Nat -> Type where
  JNil  : JoinStack 0
  JCons : {0 n, m, w : Nat} -> Nat -> JoinRope n w -> JoinStack m -> JoinStack (n + m)

record LiveRgn where
  constructor MkLiveRgn
  0 size  : Nat
  stmtLen : Nat
  rope    : JoinRope size stmtLen
  term    : UOpId

initLiveRgn : RegionNode -> LiveRgn
initLiveRgn rn = MkLiveRgn 1 (length rn.stmts) (JLeaf rn.stmts rn.decls) rn.term

splice : LiveRgn -> LiveRgn -> LiveRgn
splice (MkLiveRgn n a l _) (MkLiveRgn m b r t) = MkLiveRgn (S (n + m)) (a + b) (JCat l r) t

flattenJoin : LiveRgn -> (List UOpId, List (Nat, RegionId))
flattenJoin (MkLiveRgn n _ r _) =
  go (JCons 0 r JNil) (sizeAccessible (n + 0)) [] []
  where
    revShift : Nat -> List (Nat, RegionId) -> List (Nat, RegionId) -> List (Nat, RegionId)
    revShift _ [] acc = acc
    revShift base ((i, k) :: ds) acc = revShift base ds ((base + i, k) :: acc)

    go : {0 rem : Nat} -> JoinStack rem -> (0 _ : Accessible LT rem) ->
         List UOpId -> List (Nat, RegionId) -> (List UOpId, List (Nat, RegionId))
    go JNil _ ss ds = (reverse ss, reverse ds)
    go (JCons {m} base (JLeaf xs ys) stk) (Access rec) ss ds =
      go stk (rec m reflexive) (reverseOnto ss xs) (revShift base ys ds)
    go (JCons {m} base (JCat {n = nl} {m = nr} {a} l r) stk) (Access rec) ss ds =
      go (JCons base l (JCons (base + a) r stk))
         (rec (nl + (nr + m)) (rewrite plusAssociative nl nr m in reflexive)) ss ds

-- Tail-recursive path-compressing representative lookup. Clears only touched
-- bits on both success and failure (zero dense fillSlots clears per lookup).
resolveHomeST : Bound Regions -> STMap RegionId s RegionId -> STSet RegionId s ->
                RegionId -> ST s (Either RegionId RegionId)
resolveHomeST rCap homeMap vis start = go rCap.size [] start
  where
    finish : List RegionId -> RegionId -> ST s (Either RegionId RegionId)
    finish path root = do
      forEachST path (\x => insertST homeMap x root)
      forEachST path (clearBitST vis)
      pure (Right root)

    go : Nat -> List RegionId -> RegionId -> ST s (Either RegionId RegionId)
    go Z path cur = forEachST path (clearBitST vis) >> pure (Left cur)
    go (S fuel) path cur = do
      False <- testBitST vis cur | True => forEachST path (clearBitST vis) >> pure (Left cur)
      case !(lookupST homeMap cur) of
        Nothing => finish path cur
        Just next =>
          if next == cur then finish path cur else do
            setBitST vis cur
            go fuel (cur :: path) next

-- Distinguishes a legal join backedge (`Right True`), a non-descendant (`Right False`),
-- a missing parent region (`Left (ErrMissingRegion ...)`), and a genuine ancestor
-- cycle (`Left (ErrRegionCycle ...)`). Shares `homeVis` cleanly (zero dense clears).
isLiveDescST : Bound Regions -> STMap RegionId s RegionId -> STSet RegionId s ->
               STSet RegionId s -> STMap RegionId s RegionNode ->
               RegionId -> RegionId -> ST s (Either RewriteError Bool)
isLiveDescST rCap homeMap homeVis ancVis rm start target = go (S rCap.size) [] start
  where
    go : Nat -> List RegionId -> RegionId -> ST s (Either RewriteError Bool)
    go Z trail cur = forEachST trail (clearBitST ancVis) >> pure (Left (ErrRegionCycle cur))
    go (S fuel) trail cur = do
      Right liveCur <- resolveHomeST rCap homeMap homeVis cur
        | Left cyc => forEachST trail (clearBitST ancVis) >> pure (Left (ErrRegionCycle cyc))
      if liveCur == target
        then forEachST trail (clearBitST ancVis) >> pure (Right True)
        else do
          Just rn <- lookupST rm liveCur
            | Nothing => forEachST trail (clearBitST ancVis) >> pure (Left (ErrMissingRegion liveCur))
          False <- testBitST ancVis liveCur
            | True => forEachST trail (clearBitST ancVis) >> pure (Left (ErrRegionCycle liveCur))
          case rn.parent of
            Nothing => forEachST trail (clearBitST ancVis) >> pure (Right False)
            Just p  => setBitST ancVis liveCur >> go fuel (liveCur :: trail) p

data MergeOutcome = NoMerge | MergedNoPush | MergedPushed

simplifyJoinsST : ConstructorRows -> FnGraph -> ST s (Either RewriteError (FnGraph, Nat))
simplifyJoinsST rows original =
  if not (anyList (\nd => nd.op == OpJump) original.nodes)
    then pure (Right (original, 0))
    else do
      (fg0, opened) <- openJoinInputsST rows original
      let rCap = regionCapacity fg0
          nCap = definitionCapacity fg0
      nm <- loadNodeTblST fg0.nodes
      ps <- argumentTableST nCap fg0.regions
      rm <- loadRgnTblST fg0.regions
      rq <- collectReachableRegionsST childRegionsOfNode rCap nm rm fg0.root
      liveBufs <- newSTTable rCap
      anchors <- newSTTable nCap
      predOne <- newSTTable rCap
      predCnt <- newSTTable rCap
      homeMap <- newSTTable rCap
      homeVis <- newSTBitSet rCap
      ancVis <- newSTBitSet rCap
      deadRgns <- newSTBitSet rCap
      deadTerms <- newSTBitSet nCap
      subst <- newSTTable nCap
      substVis <- newSTBitSet nCap
      removed <- newSTBitSet nCap
      queued <- newSTBitSet rCap
      candQueue <- newSTVec (max 4 (length fg0.regions))
      mergesRef <- newSTRef (the Nat 0)
      liveJoinsRef <- newSTRef (the Nat 0)
      seedCountRef <- newSTRef (the Nat 0)
      -- Tally predecessor counts across ALL regions (even unreachable blocks prevent unsafe deletion).
      forEachST fg0.regions (\rn =>
        whenJustST !(lookupST nm rn.term) (\tn => case tn.instr of
          InstJump j => do
            c <- lookupNatMapOr predCnt j (the Nat 0)
            insertST predCnt j (S c)
            insertST predOne j rn.rgnId
          _ => pure ()))
      -- Single indexed pass over reachable regions to seed buffers, anchors, live join count, and worklist.
      forEachST rq (\r => whenJustST !(lookupST rm r) (\rn => do
        whenST (rn.kind == RgnJoin && r /= fg0.root) (modifySTRef liveJoinsRef S)
        insertST liveBufs r (initLiveRgn rn)
        forEachST rn.stmts (\u => insertST anchors u r)
        forEachST rn.decls (\(_, jr) =>
          whenJustST !(lookupST rm jr) (\trn =>
            whenST (trn.kind == RgnJoin && jr /= fg0.root) $ do
              False <- testBitST queued jr | True => pure ()
              setBitST queued jr
              ignore (pushSTVec candQueue jr)
              modifySTRef seedCountRef S))))
      let ready = readyValuesST nm ps nCap (\u => map (const True) <$> lookupST anchors u)
          tryMerge : RegionId -> ST s (Either RewriteError MergeOutcome)
          tryMerge jr = do
            False <- testBitST deadRgns jr | True => pure (Right NoMerge)
            Just target <- lookupST rm jr | Nothing => pure (Right NoMerge)
            True <- pure (target.kind == RgnJoin && jr /= fg0.root) | False => pure (Right NoMerge)
            1 <- lookupNatMapOr predCnt jr (the Nat 0) | _ => pure (Right NoMerge)
            Just rawPred <- lookupST predOne jr | Nothing => pure (Right NoMerge)
            Right predId <- resolveHomeST rCap homeMap homeVis rawPred | Left cyc => pure (Left (ErrRegionCycle cyc))
            False <- pure (predId == jr) | True => pure (Right NoMerge)
            Right isDesc <- isLiveDescST rCap homeMap homeVis ancVis rm predId jr | Left err => pure (Left err)
            False <- pure isDesc | True => pure (Right NoMerge)
            Just predBuf <- lookupST liveBufs predId | Nothing => pure (Right NoMerge)
            Just bodyBuf <- lookupST liveBufs jr | Nothing => pure (Right NoMerge)
            Just jmp <- lookupST nm predBuf.term | Nothing => pure (Right NoMerge)
            let (InstJump jTgt) = jmp.instr | _ => pure (Right NoMerge)
            True <- pure (jTgt == jr && length jmp.src == length target.args) | False => pure (Right NoMerge)
            True <- ready jmp.src | False => pure (Right NoMerge)
            forEachST (zip target.params jmp.src) (\(p, a) => insertST subst p a >> setBitST removed p)
            setBitST deadTerms predBuf.term
            setBitST deadRgns jr
            insertST homeMap jr predId
            insertST liveBufs predId (splice predBuf bodyBuf)
            pushedRef <- newSTRef False
            whenJustST !(lookupST nm bodyBuf.term) (\bTerm => case bTerm.instr of
              InstJump nextJ => do
                insertST predOne nextJ predId
                whenJustST !(lookupST rm nextJ) (\nrn =>
                  whenST (nrn.kind == RgnJoin && nextJ /= fg0.root) $ do
                    False <- testBitST deadRgns nextJ | True => pure ()
                    False <- testBitST queued nextJ | True => pure ()
                    setBitST queued nextJ
                    ignore (pushSTVec candQueue nextJ)
                    writeSTRef pushedRef True)
              _ => pure ())
            modifySTRef mergesRef S
            pushed <- readSTRef pushedRef
            pure (Right (if pushed then MergedPushed else MergedNoPush))
          -- Exact lexicographic descent on (liveLeft, pend): dequeuing consumes 1 pending item;
          -- re-enqueue happens ONLY after strictly retiring 1 previously-live RgnJoin.
          -- Neither a failed queue read nor an exhausted live count is treated as normal success.
          drainQueue : (liveLeft : Nat) -> (pend : Nat) -> (qIdx : Nat) -> ST s (Either RewriteError ())
          drainQueue _ Z _ = pure (Right ())
          drainQueue liveLeft (S pend) qIdx = do
            Just jr <- readSTVec candQueue qIdx
              | Nothing => pure (Left (ErrMalformedSpine fg0.root))
            clearBitST queued jr
            Right outcome <- tryMerge jr | Left err => pure (Left err)
            case outcome of
              NoMerge => drainQueue liveLeft pend (S qIdx)
              MergedNoPush => case liveLeft of
                Z => pure (Left (ErrRegionCycle jr))
                S l => drainQueue l pend (S qIdx)
              MergedPushed => case liveLeft of
                Z => pure (Left (ErrRegionCycle jr))
                S l => drainQueue l (S pend) (S qIdx)
      liveInit <- readSTRef liveJoinsRef
      seedCount <- readSTRef seedCountRef
      qLen <- lenSTVec candQueue
      if qLen /= seedCount
        then pure (Left (ErrMalformedSpine fg0.root))
        else do
          Right () <- drainQueue liveInit seedCount 0 | Left err => pure (Left err)
          merges <- readSTRef mergesRef
          if merges == 0
            then pure (Right (fg0, opened))
            else do
              let hOf : RegionId -> ST s (Either RewriteError RegionId)
                  hOf h = map (mapFst ErrRegionCycle) (resolveHomeST rCap homeMap homeVis h)
                  alive = map not . testBitST removed
                  relabelAll : List UOpNode -> List UOpNode -> ST s (Either RewriteError (List UOpNode))
                  relabelAll [] acc = pure (Right (reverse acc))
                  relabelAll (nd :: rest) acc = do
                    Right h <- hOf nd.home | Left err => pure (Left err)
                    if !(testBitST deadTerms nd.nodeId)
                      then relabelAll rest (mkUnitTombstoneNode nd.nodeId h :: acc)
                      else case !(resolveRemapCapST nCap subst substVis alive nd.src) of
                        Left badU => pure (Left (ErrPureDepCycle badU))
                        Right remapped => relabelAll rest (relabelNode nd.nodeId h nd remapped :: acc)
                  rebuildRgns : List RegionNode -> List RegionNode -> ST s (Either RewriteError (List RegionNode))
                  rebuildRgns [] acc = pure (Right (reverse acc))
                  rebuildRgns (r :: rest) acc = do
                    if !(testBitST deadRgns r.rgnId) then rebuildRgns rest acc else do
                      mp <- case r.parent of
                        Nothing => pure (Right Nothing)
                        Just p => map (map Just) (hOf p)
                      Right p' <- pure mp | Left err => pure (Left err)
                      buf <- lookupNatMapOr liveBufs r.rgnId (initLiveRgn r)
                      let (flatS, flatD) = flattenJoin buf
                      ds <- filterListST (\(_, k) => map not (testBitST deadRgns k)) flatD
                      rebuildRgns rest (MkRegionNode r.rgnId p' r.kind r.args ds flatS buf.term :: acc)
              Right nds' <- relabelAll fg0.nodes [] | Left err => pure (Left err)
              Right rgs' <- rebuildRgns fg0.regions [] | Left err => pure (Left err)
              pure (Right ({ nodes := nds', regions := rgs' } fg0, opened + merges))

-- Whole-body admissibility (erased 0-quantity proofs; zero raw-Bool bypasses).
0 LegalOp : OpClass -> Type
LegalOp HardBlocked = Void
LegalOp _ = ()

0 LegalUse : UniqueUse -> Type
LegalUse ConsumesUnique = Void
LegalUse _ = ()

-- Retiring a single-use worker moves its body. Copying recursive bodies
-- instead multiplies every path around the component, even from a caller
-- outside it. A known constructor can still select just one arm.
data Admitted : (0 op : OpClass) -> (0 u : UniqueUse) -> (0 ex : Bool) -> (0 ret : Bool) -> (0 cnt : Nat) -> (0 cyclic : Bool) -> Type where
  AdmitRetire : (0 _ : LegalOp op) -> (0 _ : LegalUse u) -> (0 _ : ex = True) -> Admitted op u ex False 1 cyclic
  AdmitCopy   : (0 _ : LegalOp op) -> (0 _ : LegalUse u) -> (0 _ : ex = True) -> Admitted op u ex ret cnt False

admitUse : (op : OpClass) -> ScopeShape -> (0 allowed : LegalUse u) ->
           (tail, ret : Bool) -> (cnt : Nat) -> (cyclic : Bool) -> Either OptDeclineReason (Admitted op u True ret cnt cyclic)
admitUse HardBlocked _ _ _ _ _ _ = Left DeclInlineSingleUseBlock
admitUse SoftBlocked _ use True False 1 _ = Right (AdmitRetire () use Refl)
admitUse SoftBlocked _ _ _ _ _ _ = Left DeclInlineHasBlockOp
admitUse SingleDelay _ _ _ False _ True = Left DeclInlineSelfRec
admitUse SingleDelay _ use _ False _ False = Right (AdmitCopy () use Refl)
admitUse SingleDelay _ _ _ True _ _ = Left DeclInlineRetained
admitUse _ HasScopedArgs _ False _ _ _ = Left DeclInlineHasJoin
admitUse _ HasJoins _ False True _ _ = Left DeclInlineRetained
admitUse NonLeafClean _ use _ False 1 _ = Right (AdmitRetire () use Refl)
admitUse LeafClean _ use _ False 1 _ = Right (AdmitRetire () use Refl)
admitUse NonLeafClean _ _ False True _ _ = Left DeclInlineRetained
admitUse _ _ _ _ _ _ True = Left DeclInlineSelfRec
admitUse NonLeafClean _ use _ _ _ False = Right (AdmitCopy () use Refl)
admitUse LeafClean _ use _ _ _ False = Right (AdmitCopy () use Refl)

admitWholeBody : (info : FnInlineInfo) -> (tail, ret : Bool) -> (cnt : Nat) -> (cyclic : Bool) ->
                 Either OptDeclineReason (Admitted info.opClass info.uniqueUse info.hasExitVal ret cnt cyclic)
admitWholeBody (MkFnInlineInfo HardBlocked _ _ _ _ _) _ _ _ _ = Left DeclInlineSingleUseBlock
admitWholeBody (MkFnInlineInfo _ _ ConsumesUnique _ _ _) _ _ _ _ = Left DeclInlineRetained
admitWholeBody (MkFnInlineInfo _ _ _ False _ _) _ _ _ _ = Left DeclInlineNoExitVal
admitWholeBody (MkFnInlineInfo op sc NoUnique True _ _) t r c cyc = admitUse op sc () t r c cyc
admitWholeBody (MkFnInlineInfo op sc Preserved True _ _) t r c cyc = admitUse op sc () t r c cyc

-- Keyed on canonical `(callerSpecKey, calleeSpecKey, armKey)` so newly minted
-- duplicate IDs cannot bypass history AND distinct specialized workers (`L`/`R`)
-- sharing an ancestor `origFn` do NOT suppress each other (HQ R2 review).
record STInlineEnv (0 s : Type) where
  constructor MkSTInlineEnv
  roots : List1 FnId
  end : Bound Functions
  sumTbl : ConstructorRows
  declared : Declarations
  origins : SM.SortedMap FnId SpecOrigin
  conOriginsRef : STRef s (SM.SortedMap FnId (SM.SortedMap UOpId OrigConId))
  fnsTbl : STMap FnId s (Function PhPostDefunc declared)
  fixed : STSet FnId s
  recursive : STSet FnId s
  pinned : STSet FnId s
  retainedBase : VisitedView FnId s
  callCountTbl : STMap FnId s Nat
  infoTbl : STMap FnId s FnInlineInfo
  statsRef : STRef s InlineStats
  optNotes : OptNoteLog s
  spentInlines : STRef s InlineSpent
  novelSpent : STRef s Nat

isRetainedST : STInlineEnv s -> FnId -> ST s Bool
isRetainedST env i =
  ifST !(memberVisited env.retainedBase i) (pure True) $
    ifST !(testBitST env.fixed i) (pure True) (testBitST env.pinned i)

specKeyOf : STInlineEnv s -> FnGraph -> SpecKey
specKeyOf env fg = originSpecKey (fromMaybe (baseOrigin fg) (SM.lookup fg.fnId env.origins))

graphAt : STInlineEnv s -> FnId -> ST s (Maybe FnGraph)
graphAt env fn = map (map (.graph)) (lookupST env.fnsTbl fn)

cleanupAfterInlineST : STInlineEnv s -> SM.SortedMap UOpId OrigConId -> FnGraph ->
                       ST s (Either RewriteError (FnGraph, SM.SortedMap UOpId OrigConId, Nat, Nat))
cleanupAfterInlineST env conMap fg = do
  (g1, mCnt) <- inlineNonEscapingMemosST fg
  Right (g2, j1) <- simplifyJoinsST env.sumTbl g1 | Left err => pure (Left err)
  Right f3 <- foldLocalST (LocalFields env.sumTbl) g2 | Left err => pure (Left err)
  Right f4 <- foldLocalST LocalSwitches f3.graph | Left err => pure (Left err)
  let MkCompactedMap c carried = compactInlineMap conMap f4.graph
  pure (Right (c, carried, mCnt, j1))

preserveFieldOwners : STInlineEnv s -> BodyIndex s -> UOpNode -> UOpId -> Maybe (PeelPlan UOpId) -> ST s (Maybe (PeelPlan UOpId))
preserveFieldOwners env caller site arg plan@(Just (MkPeelPlan fields@(_ :: _) nodes _)) = do
  -- Guard ALL managed + strictly-linear types (TBuilder, THolePtr, TReuseTok), Bug #9f.
  let exposed = \ty, u => (isManagedTy ty || isStrictlyLinearTy ty) && any ((== u) . fst) fields
      hasUniq : List (Ty, OwnershipMode) -> List UOpId -> Bool
      hasUniq ((t, m) :: ps) (u :: us) = (m == Unique && exposed t u) || hasUniq ps us
      hasUniq _ _ = False
  forwards <- anyListST (\nd => case directCall nd of
    Just ct => maybe (pure True) (\t => pure (hasUniq t.params nd.src)) !(graphAt env ct.callee)
    _ => pure False) nodes
  ifST forwards (map (\u => if u then plan else Nothing) (onlyReader caller arg site.nodeId)) (pure plan)
preserveFieldOwners _ _ _ _ plan = pure plan

-- An exclusive call is a proof obligation at the memory boundary. For a
-- private callee with a single incoming edge we can specialize the switch
-- at its definition. Keep the call, the formal and every projection there.
peelAtDefinition : STInlineEnv s -> FnGraph -> RegionNode -> Nat -> ST s Bool
peelAtDefinition env cal root cid = do
  [tag] <- pure root.stmts | _ => pure False
  let known = map (\n => if n.nodeId == tag then knownTag n cid else n) cal.nodes
      roots = replaceRegion (retainBindings root []) cal.regions
  Right folded <- foldLocalST LocalSwitches (withGraphBody known roots cal) | Left _ => pure False
  True <- pure folded.changed | False => pure False
  cons <- readSTRef env.conOriginsRef
  let fn = cal.fnId
      MkCompactedMap g carried = compactInlineMap (fromMaybe SM.empty (SM.lookup fn cons)) folded.graph
  True <- pure (hasUniqueSumParam g) | False => pure False
  targetsST cal.nodes (\k => modifyST env.callCountTbl k (Just . flip minus 1 . fromMaybe 0))
  targetsST g.nodes (\k => modifyST env.callCountTbl k (Just . S . fromMaybe 0))
  insertST env.fnsTbl fn (fresh g)
  insertST env.infoTbl fn !(classifyFnST (graphAt env) g)
  writeSTRef env.conOriginsRef (SM.insert fn carried cons)
  modifySTRef env.statsRef (\a => { armsPeeled $= S } a)
  pure True

data Expansion = Body Bool | Arm Nat RegionId (PeelPlan UOpId)

keepsDrops : BodyIndex s -> List UOpNode -> RegionNode -> UOpNode -> ST s Bool
keepsDrops scope usedNodes root n =
  allListST (\(param, actual) =>
    if param.argMode == Borrow || any (\nd => elem param.argId nd.src) usedNodes then pure True
    else case !(indexedNode scope actual) of
      Nothing => pure (independentValue param.argTy && param.argMode /= Unique)
      Just nd => pure (independentValue nd.ty && param.argMode /= Unique && nodeDroppable nd)) (zip root.args n.src)

-- Ownership is mandatory, even with optimization disabled. A private case
-- continuation can split the last use of an exclusive cell from its rebuild.
-- Move each such body once. It has one incoming edge and no self edge, so
-- the move conserves every other call count, including mutual recursion.
export
exposeOwnerCases : (FnId -> Bool) -> Demands -> Either VerifyError Demands
exposeOwnerCases protected d = runST (\s => do
  let m = demandProgram d
      owners = mapMaybe candidate m.fns
  False <- pure (null owners) | True => pure (Right d)
  bodies <- indexFnsST {s} m
  pending <- newSTTable {a=(FnGraph, List BlockArg, BodyIndex s, UOpNode)} m.nextFn
  edits <- newSTTable {a=BodyIndex s} m.nextFn
  changed <- newSTRef False
  fault <- newSTRef (the (Maybe VerifyError) Nothing)
  let queue : FnGraph -> List BlockArg -> BodyIndex s -> List FnId -> UOpNode -> ST s (List FnId)
      queue f args ix todo n = case target f n of
        Nothing => pure todo
        Just k => insertST pending k (f, args, ix, n) >> pure (k :: todo)
  seeds <- foldListST (\todo,(f,args) => do
    ix <- indexBody f
    foldListST (queue f args ix) todo f.nodes) [] owners
  Right _ <- visitOnceCheckedST m.nextFn seeds (\k => do
    Just (f,args,ix,site) <- lookupST pending k | Nothing => pure []
    Just cal <- lookupST bodies k | Nothing => pure []
    False <- pure (any (isSelfCall k) cal.nodes || cal.retTy /= f.retTy) | True => pure []
    Just root <- pure (fastRootRegion cal) | Nothing => pure []
    Just info <- classifyCaseST bodies (indexedNode ix) args site cal root | Nothing => pure []
    retained <- pure (not (privateBoundary d k))
    count <- pure (externalCalls d k)
    Right (AdmitRetire _ _ _) <- pure (admitWholeBody info True retained count True)
      | _ => pure []
    True <- keepsDrops ix cal.nodes root site | False => pure []
    Just edit <- spliceAt ix cal site cal.root Nothing
      | Nothing => writeSTRef fault (Just (ErrInFunction f.fnName (ErrBadRootRegion site.home))) >> pure []
    publish ix edit
    deleteST bodies k
    insertST edits f.fnId ix
    writeSTRef changed True
    foldListST (queue f args ix) [] (additions edit))
      | Left k => pure (Left (ErrMissingFunction k))
  Nothing <- readSTRef fault | Just err => pure (Left err)
  True <- readSTRef changed | False => pure (Right d)
  let rows = constructorRows m.sums
  live <- filterListST (containsST bodies . (.fnId)) m.fns
  Right fs <- mapCheckedST (\f => do
    Just ix <- lookupST edits f.fnId | Nothing => pure (Right f)
    after <- readBody ix f
    Right folded <- foldLocalST (LocalFields rows) after
      | Left err => pure (Left (ErrInFunction f.fnName (invalid err)))
    pure (Right (compactInline folded.graph))) live | Left err => pure (Left err)
  pure (Right (observeCalls ({fns := fs} m))))
  where
    target : FnGraph -> UOpNode -> Maybe FnId
    target f n = case n.instr of
      InstTailCall k => if k /= f.fnId && externalCalls d k == 1 && privateBoundary d k && not (protected k)
                          then Just k else Nothing
      _ => Nothing
    candidate : FnGraph -> Maybe (FnGraph, List BlockArg)
    candidate f = case (f.retTy, f.rootArgs) of
      (TSum sid, Just args) =>
        let owned = filter (\a => uniqueSumId a == Just sid) args in
        if not (null owned || protected f.fnId) && any (isJust . target f) f.nodes &&
           any (\n => n.op == OpField && any (\a => elem a.argId n.src) owned) f.nodes
          then Just (f, owned) else Nothing
      _ => Nothing
    invalid : RewriteError -> VerifyError
    invalid (ErrPureDepCycle v) = ErrCyclicPureDag v
    invalid (ErrRegionCycle r) = ErrCyclicRegionTree r
    invalid (ErrMalformedSpine r) = ErrBadRootRegion r
    invalid (ErrInvalidSplitPlan fn) = ErrMissingFunction fn
    invalid (ErrMissingRef v) = ErrMissingNode v
    invalid (UOp.Pass.Rewrite.ErrMissingRegion r) = UOp.Arena.ErrMissingRegion r

sweepCaller : STInlineEnv s -> FnId -> ST s (Either RewriteError Bool)
sweepCaller env i = do
  Just f <- graphAt env i | Nothing => pure (Right False)
  True <- pure (anyList isCallNode f.nodes) | False => pure (Right False)
  scope <- indexBody f
  changed <- newSTRef False
  let callerKey = specKeyOf env f
      visit : UOpId -> ST s ()
      visit u = do
        Just n <- indexedNode scope u | Nothing => pure ()
        let tail = n.op == OpTailCall
        Just ct <- pure (directCall n) | Nothing => pure ()
        Just cal <- graphAt env ct.callee | Nothing => pure ()
        let ci = cal.fnId
            note = emitOptNoteST env.optNotes PassInline f.fnName (SubjCallee cal.fnName)
        False <- pure (ci == f.fnId) | True => note (OptDeclined DeclInlineSelfRec)
        False <- testBitST env.fixed ci | True => note (OptDeclined DeclInlineFixed)
        Just info <- lookupST env.infoTbl ci | Nothing => pure ()
        Just root <- pure (fastRootRegion cal) | Nothing => pure ()
        let (width, key) = case info.switchInput of
              TagOf k _ => selectInput k n.src
              _ => (length n.src, Nothing)
        True <- pure (cal.retTy == (if tail then f.retTy else n.ty) && length root.args == width) | False => pure ()
        True <- originalSite scope u | False => pure ()
        count <- lookupNatMapOr env.callCountTbl ci 0
        retained <- isRetainedST env ci
        cyclic <- testBitST env.recursive ci
        -- Consuming a Unique parameter cannot be justified by a projection
        -- in the selected arm. Substitution could erase that very use.
        False <- pure (case info.uniqueUse of ConsumesUnique => True; _ => False)
          | True => case (count, cyclic, info.switchInput, key) of
              (1, False, TagOf _ _, Just arg) => do
                Just (_, cid, _) <- indexedConstructor scope n.home arg | Nothing => note (OptDeclined DeclInlineRetained)
                ifST !(peelAtDefinition env cal root cid)
                  (writeSTRef changed True >> note (OptApplied AppInlinePeel)) (note (OptDeclined DeclInlineRetained))
              _ => note (OptDeclined DeclInlineRetained)
        let whole = admitWholeBody info tail retained count cyclic
        choiceAt <- case whole of
          Right (AdmitRetire _ _ _) => pure (Just (Body True))
          Right (AdmitCopy _ _ _) => pure (Just (Body False))
          Left _ => case (info.switchInput, key) of
            (TagOf _ p, Just arg) => do
              Just (sid, cid, fs) <- indexedConstructor scope n.home arg | Nothing => pure Nothing
              Just sw <- pure (lookupNode root.term cal.nodes) | Nothing => pure Nothing
              InstSwitch arms fall <- pure sw.instr | _ => pure Nothing
              let r = dispatch (cast cid) arms fall
              cand <- canPeelArmST cal r p sid cid (Just fs) (n.op == OpCall) False
              map (map (Arm cid r)) (preserveFieldOwners env scope n arg cand)
            _ => pure Nothing
        Just choice <- pure choiceAt | Nothing => note (OptDeclined (either id (const DeclInlineSpliceFailed) whole))
        let armKey = case choice of Body _ => Nothing; Arm c _ _ => Just c
            label = (callerKey, specKeyOf env cal, armKey)
            usedNodes = case choice of Body _ => cal.nodes; Arm _ _ pl => pl.armNodes
        prior <- readSTRef env.spentInlines
        -- The drop check scans the selected body. A spent edge cannot
        -- introduce new drops because it cannot splice again.
        Nothing <- pure (SM.lookup label prior) | Just _ => note (OptDeclined DeclInlineHistorySeen)
        safeDrops <- keepsDrops scope usedNodes root n
        ifST safeDrops (do
          mEdit <- case choice of
            Body _ => spliceAt scope cal n cal.root Nothing
            Arm _ entry pl => spliceAt scope cal n entry (Just pl)
          Just edit <- pure mEdit | Nothing => note (OptDeclined DeclInlineSpliceFailed)
          case (choice, retained) of
            (Body True, False) => deleteST env.fnsTbl ci >> deleteST env.callCountTbl ci >> deleteST env.infoTbl ci
            _ => do
              modifyST env.callCountTbl ci (Just . flip minus 1 . fromMaybe 0)
              targetsST (additions edit) (\j => modifyST env.callCountTbl j (Just . S . fromMaybe 0))
          note (OptApplied (case choice of Arm _ _ _ => AppInlinePeel; Body _ => if tail then AppInlineTail else AppInlineCall))
          modifySTRef env.statsRef (\a => case choice of
            Arm _ _ _ => { armsPeeled $= S } a
            Body _ => if tail then { tailCallsInlined $= S } a else { callsInlined $= S } a)
          -- Transport callee `OrigConId`s onto fresh cloned nodes in the caller via `spliceOriginMap`.
          allCons <- readSTRef env.conOriginsRef
          let calCons = fromMaybe SM.empty (SM.lookup ci allCons)
              callerCons0 = fromMaybe SM.empty (SM.lookup i allCons)
              callerCons1 = foldl (\acc, (oldId, newId) =>
                maybe acc (\orig => SM.insert newId orig acc) (SM.lookup oldId calCons)) callerCons0 (spliceOriginMap edit)
          writeSTRef env.conOriginsRef (SM.insert i callerCons1 allCons)
          modifySTRef env.spentInlines (SM.insert label ())
          modifySTRef env.novelSpent S
          writeSTRef changed True
          publish scope edit) (note (OptDeclined DeclInlineRetained))
  forEachST f.regions (\r => forEachST r.stmts visit >> visit r.term)
  did <- readSTRef changed
  if not did then pure (Right False) else do
    after <- readBody scope f
    targetsST after.nodes (\j => modifyST env.callCountTbl j (Just . flip minus 1 . fromMaybe 0))
    allCons <- readSTRef env.conOriginsRef
    Right (clean, carriedCons, m, j) <- cleanupAfterInlineST env (fromMaybe SM.empty (SM.lookup i allCons)) after
      | Left err => pure (Left err)
    writeSTRef env.conOriginsRef (SM.insert i carriedCons allCons)
    targetsST clean.nodes (\k => modifyST env.callCountTbl k (Just . S . fromMaybe 0))
    insertST env.fnsTbl i (fresh clean)
    insertST env.infoTbl i !(classifyFnST (graphAt env) clean)
    modifySTRef env.statsRef (\a => { memosInlined $= (+ m), joinsSimplified $= (+ j) } a)
    pure (Right True)

record Round (0 imports : RustRegistry) (0 roots : List1 FnId) where
  constructor Spliced
  program : Program PhPostDefunc imports
  retained : Maybe (LinkedProof PhPostDefunc imports (programModule program))
  0 entries : program.roots = roots
  counts : InlineStats
  promised : List FnId
  spent : InlineSpent
  cons : SM.SortedMap FnId (SM.SortedMap UOpId OrigConId)
  notes : List OptNote
  residual : Nat
  novel : Nat

inlineRound : OptNotesConfig -> ConstructorPlan imports roots -> (List FnId, InlineSpent) ->
              Either RewriteError (Round imports roots)
inlineRound noteCfg plan (pinned, priorSpent) = runST (\s => do
  let order = map (.graph.fnId) plan.program.bodies
  j0Ref <- newSTRef {s} (the Nat 0)
  anyEditRef <- newSTRef {s} False
  conOriginsRef <- newSTRef {s} plan.conOrigins
  prepErr <- newSTRef (the (Maybe RewriteError) Nothing)
  prepared <- mapListST (\f => do
    start <- if isDense f.graph then pure f else do
      origins <- readSTRef conOriginsRef
      let fn = f.graph.fnId
          entries = SM.toList (fromMaybe SM.empty (SM.lookup fn origins))
      Right (packed, moved) <- pure (packWithSites f.graph (map fst entries))
        | Left (Left _) => writeSTRef prepErr (Just (ErrInvalidSplitPlan fn)) >> pure f
        | Left (Right u) => writeSTRef prepErr (Just (ErrMissingRef u)) >> pure f
      let carried = SM.fromList (zip moved (map snd entries))
      writeSTRef conOriginsRef (SM.insert fn carried origins)
      writeSTRef anyEditRef True
      pure (fresh packed)
    case !(foldLocalST (LocalFields plan.rows) start.graph) of
      Left err => writeSTRef prepErr (Just err) >> pure start
      Right f2 => case !(simplifyJoinsST plan.rows f2.graph) of
        Left err => writeSTRef prepErr (Just err) >> pure start
        Right (g3, j) => do
          modifySTRef j0Ref (+ j)
          ifST (f2.changed || j > 0) (do
            writeSTRef anyEditRef True
            allCons <- readSTRef conOriginsRef
            let MkCompactedMap c carried = compactInlineMap (fromMaybe SM.empty (SM.lookup f.graph.fnId allCons)) g3
            writeSTRef conOriginsRef (SM.insert f.graph.fnId carried allCons)
            pure (fresh c)) (pure start)) plan.program.bodies
  case !(readSTRef prepErr) of
    Just err => pure (Left err)
    Nothing => do
      let mod = programModule (withBodies plan.program plan.program.nextFn prepared)
      table <- newSTTable {a = Function PhPostDefunc plan.program.declared} mod.nextFn
      fixed <- newSTBitSet mod.nextFn
      pinnedSet <- newSTBitSet mod.nextFn
      edges <- callEdgesST mod
      retainedBase <- carriersST hasUniqueSumParam mod edges
      components <- callComponentsST edges
      recursive <- newSTBitSet mod.nextFn
      forRecursiveST edges components (setBitST recursive)
      j0 <- readSTRef j0Ref
      stats <- newSTRef ({ joinsSimplified := j0 } plan.stats)
      spentRef <- newSTRef priorSpent
      novelRef <- newSTRef (the Nat 0)
      let env = MkSTInlineEnv mod.roots mod.nextFn plan.rows plan.program.declared plan.origins conOriginsRef table fixed recursive pinnedSet retainedBase
                  !(newSTTable mod.nextFn) !(newSTTable mod.nextFn) stats !(newOptNoteLog noteCfg) spentRef novelRef
      forEachST plan.fixed (setBitST fixed)
      forEachST pinned (setBitST pinnedSet)
      seedAct <- newSTVec 8
      forEachST prepared (\f => do
        insertST table f.graph.fnId f
        whenST (within plan.originals f.graph.fnId && !(isRetainedST env f.graph.fnId) && within mod.nextFn f.graph.fnId)
          (ignore (pushSTVec seedAct f.graph.fnId)))
      Right activeView <- visitOnceCheckedST mod.nextFn !(toListSTVec seedAct) (\i => case !(graphAt env i) of
        Nothing => pure []
        Just g => do
          insertST env.infoTbl i !(classifyFnST (graphAt env) g)
          cs <- calleesST edges i
          forEachST cs (\j => modifyST env.callCountTbl j (Just . S . fromMaybe 0))
          pure (filter (within mod.nextFn) cs))
        | Left badFn => pure (Left (ErrInvalidSplitPlan badFn))
      promised <- filterListST (\i => ifST !(memberVisited activeView i) (isRetainedST env i)
        (deleteST table i >> pure False)) order
      let actions = mod.nextFn.size * S (foldl (\n, (_, cs) => n + S (length cs)) 0 mod.sums)
      residualRef <- newSTRef (the Nat 0)
      rwErrRef <- newSTRef (the (Maybe RewriteError) Nothing)
      forEachST components (\comp => whenST (isNothing !(readSTRef rwErrRef)) $ do
        let drainComp : Nat -> ST s Bool
            drainComp Z = pure False
            drainComp (S k) = do
              res <- foldListST (\acc, i => case acc of
                Left e => pure (Left e)
                Right ch => map (map (ch ||)) (sweepCaller env i)) (Right False) comp
              case res of
                Left e => writeSTRef rwErrRef (Just e) >> pure True
                Right did => ifST did (writeSTRef anyEditRef True >> drainComp k) (pure True)
        settled <- drainComp (S (length comp * actions))
        unlessST settled (modifySTRef residualRef (+ length comp)))
      case !(readSTRef rwErrRef) of
        Just err => pure (Left err)
        Nothing => do
          residual <- readSTRef residualRef
          live <- reachableST (.graph) mod.nextFn promised order table
          mFinalRef <- newSTRef (the Nat 0)
          final <- mapListST (\f => do
            (fg1, m1) <- inlineNonEscapingMemosST f.graph
            modifySTRef mFinalRef (+ m1)
            ifST (m1 > 0) (do
              allCons <- readSTRef conOriginsRef
              let MkCompactedMap c carried = compactInlineMap (fromMaybe SM.empty (SM.lookup f.graph.fnId allCons)) fg1
              writeSTRef conOriginsRef (SM.insert f.graph.fnId carried allCons)
              pure (fresh c)) (pure f)) live
          mFinal <- readSTRef mFinalRef
          anyEdit <- readSTRef anyEditRef
          statsOut <- map (\a => { memosInlined $= (+ mFinal) } a) (readSTRef env.statsRef)
          spentOut <- readSTRef env.spentInlines
          consOut <- readSTRef conOriginsRef
          notesOut <- readOptNotesST env.optNotes
          novOut <- readSTRef env.novelSpent
          if not anyEdit && mFinal == 0 && length live == length order
            then pure (Right (Spliced plan.program (Just plan.linked) plan.entries statsOut promised spentOut consOut notesOut residual novOut))
            else pure (Right (Spliced (withBodies plan.program plan.program.nextFn final) Nothing plan.entries statsOut promised spentOut consOut notesOut residual novOut)))

export
record Inlined (0 imports : RustRegistry) (0 roots : List1 FnId) where
  constructor Settled
  program : Program PhPostDefunc imports
  linked : LinkedProof PhPostDefunc imports (programModule program)
  0 entries : program.roots = roots
  counts : InlineStats
  notes : List OptNote
  residual : Nat
  0 emptyFrontier : residual = 0

refine : OptNotesConfig -> Nat -> (List FnId, InlineSpent) -> ConstructorPlan imports roots ->
         Either InlineFailure (Inlined imports roots)
refine _ Z _ _ = Left (InlineResidualFrontier 1)
refine cfg (S left) pinned plan = do
  round <- mapFst InlineRewriteFailed (inlineRound cfg plan pinned)
  Yes zeroRes <- pure (decEq round.residual 0)
    | No _ => Left (InlineResidualFrontier round.residual)
  ok <- case round.retained of
    Just linked => Right linked
    Nothing => mapFst InlineFailureAtLink (linkProgram round.program)
  (q, more) <- planWorkersWith cfg plan.origins round.cons plan.spentSpecs round.program
                  (observeCalls (programModule round.program)) (callsGraph (programModule round.program)) ok round.entries
  let notes = round.notes ++ more
  if q.newSpecs == 0 && round.novel == 0
    then Right (Settled q.program q.linked q.entries (combineInlineStats round.counts q.stats) notes round.residual zeroRes)
    else do
      out <- refine cfg left (round.promised, round.spent) q
      Right ({ counts $= combineInlineStats round.counts, notes $= (notes ++) } out)

export (.inlinedModule) : Inlined imports roots -> UIRModule
(.inlinedModule) p = programModule p.program
export (.inlinedLink) : (p : Inlined imports roots) -> LinkedProof PhPostDefunc imports p.inlinedModule
(.inlinedLink) p = p.linked
export 0 inlineRoots : (p : Inlined imports roots) -> p.inlinedModule.roots = roots
inlineRoots p = trans (programRoots p.program) p.entries
export (.inlinedStats) : Inlined imports roots -> InlineStats
(.inlinedStats) p = p.counts
export (.inlinedNotes) : Inlined imports roots -> List OptNote
(.inlinedNotes) p = p.notes

export
runInlining : OptNotesConfig -> (p : Program PhPostDefunc imports) -> (d : Demands) ->
              (0 observed : demandProgram d = programModule p) ->
              LinkedProof PhPostDefunc imports (programModule p) ->
              Either InlineFailure (Inlined imports p.roots)
runInlining cfg p d observed ok = do
  (plan, prior) <- planWorkersWith cfg SM.empty (seedModuleCons (programModule p)) SM.empty p d observed ok Refl
  let m = programModule plan.program
      bound = S (foldl (\acc, cm => acc + length (SM.toList cm)) (length m.fns) (map snd (SM.toList plan.conOrigins)))
  done <- refine cfg bound ([], SM.empty) plan
  Right ({ notes $= (prior ++) } done)
