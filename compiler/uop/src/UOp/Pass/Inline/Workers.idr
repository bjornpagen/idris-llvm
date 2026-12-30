-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Inline.Workers

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Module
import UOp.Pass.Dce
import UOp.Pass.Carrier
import public UOp.Pass.Inline.Env
import UOp.Pass.Inline.Fold
import public UOp.Pass.Inline.Graph
import UOp.Pass.Layout.Representation
import UOp.Pass.OptNotes
import UOp.Pass.Rewrite.Body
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

export
isSelfCall : FnId -> UOpNode -> Bool
isSelfCall nm n = maybe False ((== nm) . (.callee)) (directCall n)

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

bindFormals : Bound Definitions -> List BlockArg -> List (ParamArg rows env) ->
              Maybe (List BlockArg, List (UOpId, Nat, Nat, OrigConId, List UOpId))
bindFormals _ [] [] = Just ([], [])
bindFormals fresh (ra :: ras) (p :: rest) =
  let fa = argFormal p in
  if fa.argId /= ra.argId || argSpec fa /= argSpec ra then Nothing else case p of
    PassArg a _ => map (\(fs, os) => (a :: fs, os)) (bindFormals fresh ras rest)
    OpenArg a sid site _ (MkPayload cid pfs _ _) _ =>
      let fs = freshArgs fresh (map (\(t, _) => (t, a.argMode)) pfs)
      in map (\(mfs, mos) => (fs ++ mfs, (a.argId, sid, cid, site, map argId fs) :: mos))
             (bindFormals (spanning (.argId) fresh fs) ras rest)
bindFormals _ _ _ = Nothing

specializeST : FnId -> String -> FnGraph -> List (ParamArg rows env) ->
               SM.SortedMap UOpId OrigConId ->
               ST s (Either InlineFailure (FnGraph, SM.SortedMap UOpId OrigConId))
specializeST fn name f args calConMap = do
  Just (formals, opened) <- pure (fastRootRegion f >>= (\r => bindFormals (definitionCapacity f) r.args args))
    | Nothing => pure (Left (PlanFailure (ErrInFunction name (ErrBadRootRegion f.root))))
  let om = SM.fromList (map (\o@(u, _, _, _, _) => (u, o)) opened)
      (sub, tags) = foldl (\st@(sb, tg), n => case (n.instr, n.src) of
        (InstTag, [p]) => maybe st (\(_, _, c, _, _) => (sb, SM.insert n.nodeId c tg)) (SM.lookup p om)
        (InstField s c fi, [p]) => maybe st (\fv => (SM.insert n.nodeId fv sb, tg))
          (SM.lookup p om >>= (\(_, os, oc0, _, fs) => if os == s && oc0 == c then listNth fi fs else Nothing))
        _ => st) (the (SM.SortedMap UOpId UOpId, SM.SortedMap UOpId Nat) (SM.empty, SM.empty)) f.nodes
      nodes1 = mapMaybe (\n => case SM.lookup n.nodeId tags of
        Just c => Just (knownTag n c)
        Nothing => if isJust (SM.lookup n.nodeId sub) then Nothing
                   else let n1 = withNodeSrc n (remapSrc (\u => fromMaybe u (SM.lookup u sub)) n.src)
                        in Just $ if isSelfCall f.fnId n1
                                    then retargetCall n1 fn (concatMap (\u => maybe [u] (\(_, _, _, _, fs) => fs) (SM.lookup u om)) n1.src)
                                    else n1) f.nodes
      rgns1 = map (\r => let r1 = retainBindings r (filter (\u => isNothing (SM.lookup u sub) && isNothing (SM.lookup u tags)) r.stmts)
                         in if r1.rgnId == f.root then { args := formals } r1 else r1) f.regions
  Right folded <- foldLocalST LocalSwitches (MkFnGraph fn name f.retTy f.root nodes1 rgns1)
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

export
seedModuleCons : UIRModule -> SM.SortedMap FnId (SM.SortedMap UOpId OrigConId)
seedModuleCons m = foldl (\acc, fg => SM.insert fg.fnId (seedFnCons fg) acc) SM.empty m.fns

export
baseOrigin : FnGraph -> SpecOrigin
baseOrigin f = baseOriginOf f.fnId (maybe 0 (length . (.args)) (fastRootRegion f))

-- A forwarded value survives the opening. Only atoms can be rematerialized
-- at another call without introducing a fresh allocation or another owner.
data DemandUse = Inspect | ForwardAtom

data ConsumerSlot : (0 rows : ConstructorRows) -> Type where
  PlainSlot    : BlockArg -> ConsumerSlot rows
  ObservedSlot : DemandUse -> (a : BlockArg) -> (sid : Nat) -> OpenMode a.argMode ->
                 (0 _ : a.argTy = TSum sid) -> ConsumerSlot rows

isActiveSlot : ConsumerSlot rows -> Bool
isActiveSlot (PlainSlot _) = False
isActiveSlot _ = True

-- Inlining can retire the last call and its worker. The key stays spent,
-- but only a surviving body may supply the target of another call.
export data Reservation = RetiredSpec | LiveSpec FnId

public export
SpecCache : Type
SpecCache = SM.SortedMap SpecKey Reservation

carrySpec : FnFacts (Maybe (FnGraph, Bool)) -> Reservation -> Reservation
carrySpec _ RetiredSpec = RetiredSpec
carrySpec bodies live@(LiveSpec fn) = maybe RetiredSpec (const live) (factAt bodies fn)

record Planner (0 s : Type) (rows : ConstructorRows) (env : TypeEnv) where
  constructor Search
  nameFor   : FnId -> String
  originals : FnFacts (Maybe (FnGraph, Bool))
  promised  : VisitedView FnId s
  consumers : STMap FnId s (Maybe (List (ConsumerSlot rows)))
  emit      : STRef s (SpecCache, List FnGraph, Bound Functions, InlineStats,
                       SM.SortedMap FnId SpecOrigin, SM.SortedMap FnId (SM.SortedMap UOpId OrigConId))
  optNotes  : OptNoteLog s
  error     : STRef s (Maybe InlineFailure)

-- The positional index occurs once per self call. A second occurrence of
-- the same formal must be off-position, which retires it permanently.
data SlotUse = Watching Nat Nat Nat (Maybe DemandUse)

consumerST : {rows : ConstructorRows} -> FnGraph -> ST s (Maybe (List (ConsumerSlot rows)))
consumerST f = do
  Just root <- pure (fastRootRegion f) | Nothing => pure Nothing
  let seed : (Nat, BlockArg) -> Maybe (UOpId, SlotUse)
      seed (k, MkBlockArg aid (TSum sid) _) = Just (aid, Watching k sid 0 Nothing)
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
        Watching k sid hits prev <- cur
        let seen = Just (Watching k sid hits (prev <|> Just Inspect))
        case n.instr of
          InstTag => seen
          InstCall _ => Just (Watching k sid hits (Just ForwardAtom))
          InstField s _ _ => if s == sid then seen else Nothing
          _ => Nothing))
      pure num) Z f.nodes
  let classify : BlockArg -> ST s (ConsumerSlot rows)
      classify a@(MkBlockArg aid (TSum sid) am) = do
        Just (Watching _ _ hits (Just use)) <- lookupST uses aid | _ => pure (PlainSlot a)
        False <- pure (case (use, calls) of (ForwardAtom, Z) => True; _ => False) | _ => pure (PlainSlot a)
        Just om <- pure (openMode am) | Nothing => pure (PlainSlot a)
        pure (if hits == calls then ObservedSlot use (MkBlockArg aid (TSum sid) am) sid om Refl else PlainSlot a)
      classify a = pure (PlainSlot a)
  slots <- mapListST classify root.args
  pure (if any isActiveSlot slots then Just slots else Nothing)

-- Trace a singleton projection only through a fresh, single-use wrapper.
-- Its one input must be a literal, so this cannot discard a strict sibling.
openingNode : CallScope s -> DemandUse -> UOpNode -> ST s (Maybe UOpNode)
openingNode scope use n = case (n.instr, n.src) of
  (InstField sid cid 0, [base]) => do
    Just 1 <- readIdTable scope.uses base | _ => pure Nothing
    Just parent <- lookupST scope.nodes base | _ => pure Nothing
    (InstCon t c FreshCell, [x]) <- pure (parent.instr, parent.src) | _ => pure Nothing
    True <- pure (t == sid && c == cid && parent.home == n.home) | _ => pure Nothing
    Just leaf <- lookupST scope.nodes x | _ => pure Nothing
    InstConst (CAtom _ _) <- pure leaf.instr | _ => pure Nothing
    pure (Just leaf)
  (InstConst (CAtom _ _), _) => pure (Just n)
  _ => pure $ case use of Inspect => Just n; ForwardAtom => Nothing

argument : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> String -> CallScope s ->
           SM.SortedMap UOpId OrigConId -> UOpNode -> ((ConsumerSlot rows, (FormalPath, List OrigConId)), UOpId) -> ST s (ParamArg rows env)
argument st callerNm scope callerCons site ((ObservedSlot use a sid om eq, (_, ancSites)), u) = do
  let pass = PassArg a u
  -- Opening an outer constructor in a loop would consume it repeatedly.
  Just actual <- lookupST scope.nodes u | Nothing => pure pass
  True <- pure (actual.home == site.home) | False => pure pass
  Just n <- openingNode scope use actual | Nothing => pure pass
  True <- pure (n.home == site.home) | False => pure pass
  Just uses <- readIdTable scope.uses u | Nothing => pure pass
  -- A backedge cannot reopen the same concrete allocation site.
  Just origSite <- pure (SM.lookup n.nodeId callerCons) | Nothing => pure pass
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

requestSpec : Planner s rows env -> FnGraph -> List (ParamArg rows env) -> ST s (Maybe FnId)
requestSpec st body args = do
  let slotOps = map argOpening args
  True <- pure (any isJust slotOps) | False => pure Nothing
  (sel, ws, end, sts, origs, conMap) <- readSTRef st.emit
  let calOrigin = fromMaybe (baseOrigin body) (SM.lookup body.fnId origs)
      newPat = mergeSpecPatPositional calOrigin.pat calOrigin.slotPaths slotOps
      key = (calOrigin.origFn, newPat)
  case SM.lookup key sel of
    Just (LiveSpec w) => pure (Just w)
    _ => do
      let (fn, next) = allot end
          calCons = fromMaybe SM.empty (SM.lookup body.fnId conMap)
      Right (made, madeCons) <- specializeST fn (st.nameFor fn) body args calCons
        | Left err => writeSTRef st.error (Just err) >> pure Nothing
      let MkCompactedMap f carriedCons = compactInlineMap madeCons made
          newOrigin = MkSpecOrigin calOrigin.origFn newPat (extendSlotPositional calOrigin.slotPaths slotOps)
      if not !(keepsPromises st body f) then pure Nothing
        else do
          writeSTRef st.emit (SM.insert key (LiveSpec fn) sel, f :: ws, next, { specsCreated $= S } sts,
                              SM.insert fn newOrigin origs, SM.insert fn carriedCons conMap)
          pure (Just fn)

planBody : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> CallEdges s m -> STRef s Bool ->
           {ds : Declarations} -> Function PhPostDefunc ds -> ST s (Function PhPostDefunc ds)
planBody st edges editedRef held = do
  let f = held.graph
  False <- pure (null !(calleesST edges f.fnId) || isGpuKernelFn f) | True => pure held
  -- New workers have fresh identities. Original constructor sites stay
  -- fixed during this sweep, and a call can never be one of those sites.
  (_, _, _, _, known, sites) <- readSTRef st.emit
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
      whenST (length calOrigin.slotPaths == length calSlots) $ do
        args <- mapListST (argument st f.fnName scope callerCons site) (zip (zip calSlots calOrigin.slotPaths) site.src)
        whenJustST !(requestSpec st cal args) (\fn =>
          emitOptNoteST st.optNotes PassClosureSpec f.fnName (SubjCallee cal.fnName) (OptApplied AppClosureSpecialized) >>
          writeSTRef changed True >>
          insertST scope.nodes site.nodeId (retargetCall site fn (actuals args)))))
  True <- readSTRef changed | False => pure held
  writeSTRef editedRef True
  ns <- mapListST (\n => lookupNatMapOr scope.nodes n.nodeId n) f.nodes
  (sel, ws, end, sts, origs, conMap) <- readSTRef st.emit
  let MkCompactedMap c carried = compactInlineMap callerCons ({ nodes := ns } f)
  writeSTRef st.emit (sel, ws, end, sts, origs, SM.insert f.fnId carried conMap)
  pure (fresh c)

-- Supply the private plan constructor at the call site. The only changed
-- program that can reach it here has passed linkage with the original roots.
export
planWorkersWith : ((q : Program PhPostDefunc imports) -> LinkedProof PhPostDefunc imports (programModule q) ->
                   (0 pinned : q.roots = roots) -> ConstructorRows -> InlineStats -> Bound Functions ->
                   List FnId -> SM.SortedMap FnId SpecOrigin -> SM.SortedMap FnId (SM.SortedMap UOpId OrigConId) ->
                   SpecCache -> plan) ->
                  OptNotesConfig -> SM.SortedMap FnId SpecOrigin ->
                  SM.SortedMap FnId (SM.SortedMap UOpId OrigConId) -> SpecCache ->
                  (p : Program PhPostDefunc imports) -> (demands : Demands) ->
                  (0 observed : demandProgram demands = programModule p) ->
                  LinkedProof PhPostDefunc imports (programModule p) -> (0 pinned : p.roots = roots) ->
                  Either InlineFailure (plan, List OptNote)
planWorkersWith make cfg priorOrigins priorCons priorSpecs p demands observed valid pinned =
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
      !(newSTRef (map (carrySpec current) priorSpecs, [], m.nextFn, emptyInlineStats, priorOrigins, priorCons)) !(newOptNoteLog cfg) err)
    editedRef <- newSTRef False
    bodies <- mapListST (planBody st edges editedRef) p.bodies
    Nothing <- readSTRef err | Just e => pure (Left e)
    (specs, ws, end, stats, origins, conMap) <- readSTRef st.emit
    anyEdited <- readSTRef editedRef
    if not anyEdited
      then pure (Right (make p valid pinned rows stats m.nextFn fixed origins conMap specs, !(readOptNotesST st.optNotes)))
      else do
        let updated = bodies ++ map fresh (reverse ws)
        Right ok' <- pure (linkProgram (withBodies p end updated)) | Left e => pure (Left (PlanFailure e))
        pure (Right (make (withBodies p end updated) ok' pinned rows stats m.nextFn fixed origins conMap specs, !(readOptNotesST st.optNotes))))
