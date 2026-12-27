-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Interprocedural inlining, constructor specialization, and arm peeling.
||| Single optimization path: whole-body inlining goes strictly through
||| `Admitted`; fold fusion lives solely in `FoldPlan`/`FoldWorker`; local
||| switch/if-conversion lives solely in `Rewrite`.
module UOp.Pass.Inline

import Control.WellFounded
import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass
import UOp.Pass.Dce
import UOp.Pass.Demand
import UOp.Pass.InlineClone
import public UOp.Pass.InlineCaf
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
import UOp.Pass.Sweep
import UOp.Props
import UOp.Rust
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

eqJust : ((x, y : a) -> Dec (x = y)) -> (m : Maybe a) -> (v : a) -> Maybe (m = Just v)
eqJust d (Just x) v with (d x v)
  eqJust d (Just x) x | Yes Refl = Just Refl
  eqJust d (Just x) v | No _ = Nothing
eqJust _ Nothing _ = Nothing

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

zipExactFst : (ts : List Ty) -> List UOpId -> Maybe (fs : List (Ty, UOpId) ** map Builtin.fst fs = ts)
zipExactFst [] [] = Just ([] ** Refl)
zipExactFst (t :: ts) (u :: us) = map (\(fs ** eq) => ((t, u) :: fs ** cong (t ::) eq)) (zipExactFst ts us)
zipExactFst _ _ = Nothing

0 FreshIf : List a -> UOpNode -> Nat -> Nat -> Type
FreshIf [] _ _ _ = Unit
FreshIf (_ :: _) nd sid cid = nd.instr = InstCon sid cid FreshCell

data CheckedPayload : (0 rows : ConstructorRows) -> (0 env : TypeEnv) -> (0 mode : OwnershipMode) ->
                      (0 sid : Nat) -> (0 nd : UOpNode) -> Type where
  MkPayload : (ctorId : Nat) -> (fields : List (Ty, UOpId)) ->
              (0 _ : fieldsAt rows sid ctorId = Just (map Builtin.fst fields)) ->
              (0 _ : FreshIf fields nd sid ctorId) -> CheckedPayload rows env mode sid nd

checkPayload : (rows : ConstructorRows) -> (env : TypeEnv) -> {0 mode : OwnershipMode} -> OpenMode mode ->
               (sid : Nat) -> (n : UOpNode) -> Nat ->
               Either (Maybe OptDeclineReason) (CheckedPayload rows env mode sid n)
checkPayload rows env om sid n uses with (n.instr) proof insEq
  _ | InstConst (CAtom s c) = case decNat s sid of
    Yes Refl => maybe (Left Nothing) (\rOk => Right (MkPayload c [] rOk ())) (eqJust decEqTyList (fieldsAt rows sid c) [])
    No _ => Left Nothing
  _ | InstCon s c FreshCell = case decNat s sid of
    Yes Refl => case fieldsAt rows sid c of
      Just ts => case zipExactFst ts n.src of
        Just ([] ** fe) => Right (MkPayload c [] (replace {p = \u => fieldsAt rows sid c = Just u} (sym fe) Refl) ())
        Just ((x :: xs) ** fe) =>
          if uses /= 1 then Left (Just DeclClosMultiUseVal)
          else if not (all (fieldAllowed env om) ts) then Left (Just DeclClosFieldNotAllowed)
          else Right (MkPayload c (x :: xs) (replace {p = \u => fieldsAt rows sid c = Just u} (sym fe) Refl) insEq)
        Nothing => Left Nothing
      Nothing => Left Nothing
    No _ => Left Nothing
  _ | _ = Left Nothing

data ParamArg : (0 rows : ConstructorRows) -> (0 env : TypeEnv) -> Type where
  PassArg : (formal : BlockArg) -> UOpId -> ParamArg rows env
  OpenArg : (formal : BlockArg) -> (sid : Nat) -> (origSite : OrigConId) ->
            {0 nd : UOpNode} -> (0 _ : OpenMode formal.argMode) ->
            CheckedPayload rows env formal.argMode sid nd -> (0 _ : formal.argTy = TSum sid) -> ParamArg rows env

argFormal : ParamArg rows env -> BlockArg
argFormal (PassArg a _) = a
argFormal (OpenArg a _ _ _ _ _) = a

argShape : ParamArg rows env -> Maybe (Nat, Nat)
argShape (PassArg _ _) = Nothing
argShape (OpenArg _ sid _ (MkPayload c _ _ _) _) = Just (sid, c)

argOpening : ParamArg rows env -> Maybe (Nat, Nat, Nat, OrigConId)
argOpening (PassArg _ _) = Nothing
argOpening (OpenArg _ sid site (MkPayload c pfs _ _) _) = Just (sid, c, length pfs, site)

actuals : List (ParamArg rows env) -> List UOpId
actuals [] = []
actuals (PassArg _ u :: ps) = u :: actuals ps
actuals (OpenArg _ _ _ (MkPayload _ fs _ _) _ :: ps) = map Builtin.snd fs ++ actuals ps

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
                 (0 _ : a.argTy = TSum sid) -> List (UOpNode, Nat) -> ConsumerSlot rows

isActiveSlot : ConsumerSlot rows -> Bool
isActiveSlot (PlainSlot _) = False
isActiveSlot _ = True

SpecCache : Type
SpecCache = SM.SortedMap SpecKey (Maybe Worker)

InlineSpent : Type
InlineSpent = SM.SortedMap InlineKey ()

record ConstructorPlan (0 imports : RustRegistry) where
  constructor Planned
  program : Program PhPostDefunc imports
  0 linked : LinkedProof PhPostDefunc imports (programModule program)
  rows : ConstructorRows
  stats : InlineStats
  deltas : EditDeltas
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
  consumers : STMap FnId s (Maybe (FnGraph, List (ConsumerSlot rows)))
  emit      : STRef s (SpecCache, List FnGraph, Bound Functions, InlineStats, EditDeltas,
                       SM.SortedMap FnId SpecOrigin, SM.SortedMap FnId (SM.SortedMap UOpId OrigConId), Nat)
  optNotes  : OptNoteLog s
  error     : STRef s (Maybe InlineFailure)

consumerST : {rows : ConstructorRows} -> FnGraph -> ST s (Maybe (FnGraph, List (ConsumerSlot rows)))
consumerST f = do
  Just root <- pure (fastRootRegion f) | Nothing => pure Nothing
  let (selfs, other) = partition (\n => isSelfCall f.fnId n) f.nodes
      inv : Nat -> BlockArg -> Maybe (ConsumerSlot rows)
      inv k (MkBlockArg aid (TSum sid) am) = do
        om <- openMode am
        True <- pure (all (\sc => listNth k sc.src == Just aid && count (== aid) sc.src == 1) selfs) | False => Nothing
        (True, fwds) <- foldlM (\(seen, fs), n => if not (elem aid n.src) then pure (seen, fs) else case n.instr of
          InstTag => pure (True, fs)
          InstField s _ _ => if s == sid then pure (True, fs) else Nothing
          _ => if isCallNode n && count (== aid) n.src == 1
                 then map (\pos => (True, (n, pos) :: fs)) (findStmtIdx aid n.src) else Nothing) (False, []) other
          | _ => Nothing
        pure (ObservedSlot (MkBlockArg aid (TSum sid) am) sid om Refl fwds)
      inv _ _ = Nothing
      slots = map (\(k, a) => fromMaybe (PlainSlot a) (inv k a)) (zip [0 .. length root.args] root.args)
  pure (if any isActiveSlot slots then Just (f, slots) else Nothing)

argument : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> String -> CallScope s ->
           SM.SortedMap UOpId OrigConId -> UOpNode -> ((ConsumerSlot rows, (FormalPath, List OrigConId)), UOpId) -> ST s (ParamArg rows env)
argument st callerNm scope callerCons site ((ObservedSlot a sid om eq [], (_, ancSites)), u) = do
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
argument _ _ _ _ _ ((s, _), u) = pure (PassArg (case s of PlainSlot a => a; ObservedSlot a _ _ _ _ => a) u)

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
  snap@(sel, _, _, _, _, origs, conMap, _) <- readSTRef st.emit
  let calOrigin = fromMaybe (baseOrigin body) (SM.lookup body.fnId origs)
      slotOps = map argOpening args
      newPat = mergeSpecPatPositional calOrigin.pat calOrigin.slotPaths slotOps
      key = (calOrigin.origFn, newPat)
  Nothing <- pure (SM.lookup key sel) | Just known => pure known
  let (_, ws, end, sts, dlts, origs, conMap, nov) = snap
      (fn, next) = allot end
      w = AtWorker fn (st.nameFor fn)
      calCons = fromMaybe SM.empty (SM.lookup body.fnId conMap)
  Right (made, madeCons) <- specializeST w body args calCons
    | Left err => writeSTRef st.error (Just err) >> pure Nothing
  let MkCompactedMap f carriedCons = compactInlineMap madeCons made
      newOrigin = MkSpecOrigin calOrigin.origFn newPat (extendSlotPositional calOrigin.slotPaths slotOps)
  if not !(keepsPromises st body f) then writeSTRef st.emit snap >> pure Nothing
    else do
      let d1 = addDeltas dlts ({ clonesCreated := 1, defsAdded := length f.nodes } zeroDeltas)
      writeSTRef st.emit (SM.insert key (Just w) sel, f :: ws, next, { specsCreated $= S } sts, d1,
                          SM.insert fn newOrigin origs, SM.insert fn carriedCons conMap, S nov)
      pure (Just w)

planBody : {rows : ConstructorRows} -> {env : TypeEnv} -> Planner s rows env -> CallEdges s m -> STRef s Bool ->
           {ds : Declarations} -> Function PhPostDefunc ds -> ST s (Function PhPostDefunc ds)
planBody st edges editedRef held = do
  let f = held.graph
  False <- pure (null !(calleesST edges f.fnId) || isGpuKernelFn f) | True => pure held
  scope <- indexScope f
  edits <- callEdits f
  visitCalls scope f (\site, _ => unlessST !(testBitST edits.removed site.nodeId) $ do
    Just ct <- pure (directCall site) | Nothing => pure ()
    Just (cal, True) <- pure (factAt st.originals ct.callee) | _ => pure ()
    mc <- lookupST st.consumers cal.fnId >>= maybe (consumerST cal >>= (\c => insertST st.consumers cal.fnId c >> pure c)) pure
    whenJustST mc (\(calBody, calSlots) => whenST (length site.src == length calSlots) $ do
      (_, _, _, _, _, origs, conMap, _) <- readSTRef st.emit
      let calOrigin = fromMaybe (baseOrigin calBody) (SM.lookup calBody.fnId origs)
          callerCons = fromMaybe SM.empty (SM.lookup f.fnId conMap)
      -- Positional check ensures `calOrigin.slotPaths` aligns 1-to-1 with `calSlots` and `site.src`.
      whenST (length calOrigin.slotPaths == length calSlots) $ do
        args <- mapListST (argument st f.fnName scope callerCons site) (zip (zip calSlots calOrigin.slotPaths) site.src)
        whenST (any (isJust . argShape) args) $ whenJustST !(requestSpec st calBody args) (\w =>
          emitOptNoteST st.optNotes PassClosureSpec f.fnName (SubjCallee calBody.fnName) (OptApplied AppClosureSpecialized) >>
          writeSTRef editedRef True >>
          replaceCall edits (retargetCall site w.self (actuals args)))))
  case !(editedCalls edits f) of
    Nothing => pure held
    Just g => do
      (sel, ws, end, sts, dlts, origs, conMap, nov) <- readSTRef st.emit
      let MkCompactedMap c carried = compactInlineMap (fromMaybe SM.empty (SM.lookup f.fnId conMap)) g
      writeSTRef st.emit (sel, ws, end, sts, dlts, origs, SM.insert f.fnId carried conMap, nov)
      pure (fresh c)

planWorkersWith : (0 src : SourceGraph hw registry) -> OptNotesConfig -> (imports : RustRegistry) ->
                 {auto 0 same : registry = imports} -> {0 before : UIRModule} ->
                 SM.SortedMap FnId SpecOrigin ->
                 SM.SortedMap FnId (SM.SortedMap UOpId OrigConId) ->
                 SpecCache ->
                 (input : Program PhPostDefunc imports) -> (demands : Demands) ->
                 (0 ok : LinkedProof PhPostDefunc imports (programModule input)) ->
                 (0 discovered : Revision src Nothing Nothing PhPostDefunc PhPostDefunc before (programModule input)) ->
                 (FnId -> String) ->
                 Either InlineFailure (Change {a=(ConstructorPlan imports, List OptNote)} src Nothing Nothing
                   PhPostDefunc PhPostDefunc before (\r => programModule (fst r).program))
planWorkersWith src cfg imports priorOrigins priorCons priorSpecs p demands valid discovered label =
  runST (\s => do
    let m = programModule p
        rows = constructorRows m.sums
    edges <- callEdgesST {s} m
    promised <- carriersST hasUniqueRgn m edges
    (targets, fixed) <- foldListST (\(ts, roots), f =>
      let local = privateBoundary demands f.fnId
      in pure ((f.fnId, Just (f, local && not (hasUniqueRgn f))) :: ts, if local then roots else f.fnId :: roots)) ([], []) m.fns
    err <- newSTRef (the (Maybe InlineFailure) Nothing)
    st <- pure (Search {rows} {env = moduleTypeEnvOf m} label (factsFrom Nothing m.nextFn targets) promised !(newSTTable m.nextFn)
      !(newSTRef (priorSpecs, [], m.nextFn, emptyInlineStats, zeroDeltas, priorOrigins, priorCons, 0)) !(newOptNoteLog cfg) err)
    editedRef <- newSTRef False
    bodies <- mapListST (planBody st edges editedRef) p.bodies
    Nothing <- readSTRef err | Just e => pure (Left e)
    (specs, ws, end, stats, deltas, origins, conMap, nov) <- readSTRef st.emit
    anyEdited <- readSTRef editedRef
    if nov == 0 && not anyEdited
      then pure (Right (Revised (Planned p ok rows stats deltas m.nextFn fixed origins conMap specs 0, !(readOptNotesST st.optNotes)) discovered))
      else do
        let made = withBodies p end (bodies ++ map fresh (reverse ws))
        Right ok' <- pure (linkProgram made) | Left e => pure (Left (PlanFailure e))
        pure (Right (Revised (Planned made ok' rows stats deltas m.nextFn fixed origins conMap specs nov, !(readOptNotesST st.optNotes))
                             (compose discovered))))

planWorkers : (0 src : SourceGraph hw registry) -> OptNotesConfig -> (imports : RustRegistry) ->
              {auto 0 same : registry = imports} ->
              (input : Program PhPostDefunc imports) ->
              (0 ok : LinkedProof PhPostDefunc imports (programModule input)) ->
              Either InlineFailure (Change {a=(ConstructorPlan imports, List OptNote)} src Nothing Nothing
                PhPostDefunc PhPostDefunc (programModule input) (\r => programModule (fst r).program))
planWorkers src cfg imports input valid = do
  let used = moduleLabels (programModule input)
      label = \fn => freshLabel used ("__idris_demand_" ++ show fn.ordinal)
  Revised result discovered <- mapFst DemandFailure (discoverDemands src imports label input valid)
  let p = plannedProgram result
      demands = plannedDemands result
  ok <- mapFst PlanFailure (linkProgram p)
  planWorkersWith src cfg imports SM.empty (seedModuleCons (programModule p)) SM.empty p demands ok discovered label

-- Single-pass indexed join merger (HQ 07:42 & 07:57 UTC): O(1)-merge size-indexed
-- StmtRope/DeclRope with erased tree indices, strictly tail-recursive O(1)-stack
-- flatteners (zero impossible clauses or silent Z truncation), 1 table build, zero
-- dense clears per lookup, lexicographic (liveLeft, pend) worklist termination,
-- fail-closed errors, and 1 final node relabel + region flatten pass.
data StmtRope : Nat -> Type where
  SLeaf : List UOpId -> StmtRope 1
  SCat  : {0 n, m : Nat} -> StmtRope n -> StmtRope m -> StmtRope (S (n + m))

data StmtStack : Nat -> Type where
  SNil  : StmtStack 0
  SCons : {0 n, m : Nat} -> StmtRope n -> StmtStack m -> StmtStack (n + m)

data DeclRope : Nat -> Type where
  DLeaf : List (Nat, RegionId) -> DeclRope 1
  DCat  : {0 n, m : Nat} -> DeclRope n -> Nat -> DeclRope m -> DeclRope (S (n + m))

data DeclStack : Nat -> Type where
  DNil  : DeclStack 0
  DCons : {0 n, m : Nat} -> Nat -> DeclRope n -> DeclStack m -> DeclStack (n + m)

revPush : List a -> List a -> List a
revPush [] acc = acc
revPush (x :: xs) acc = revPush xs (x :: acc)

record SomeStmtRope where
  constructor MkStmtRope
  0 size : Nat
  rope   : StmtRope size

record SomeDeclRope where
  constructor MkDeclRope
  0 size : Nat
  rope   : DeclRope size

flattenStmts : SomeStmtRope -> List UOpId
flattenStmts (MkStmtRope n r) = reverse (go n (sizeAccessible n) (replace {p = StmtStack} (plusZeroRightNeutral n) (SCons r SNil)) [])
  where
    go : (0 rem : Nat) -> (0 _ : Accessible LT rem) -> StmtStack rem -> List UOpId -> List UOpId
    go 0 _ SNil acc = acc
    go (S m) (Access rec) (SCons {m} (SLeaf xs) stk) acc =
      go m (rec m reflexive) stk (revPush xs acc)
    go (S ((nl + nr) + m)) (Access rec) (SCons {m} (SCat {n = nl} {m = nr} l r) stk) acc =
      go ((nl + nr) + m) (rec ((nl + nr) + m) reflexive)
         (replace {p = StmtStack} (plusAssociative nl nr m) (SCons l (SCons r stk))) acc

flattenDecls : SomeDeclRope -> List (Nat, RegionId)
flattenDecls (MkDeclRope n r) = reverse (go n (sizeAccessible n) (replace {p = DeclStack} (plusZeroRightNeutral n) (DCons 0 r DNil)) [])
  where
    revShift : Nat -> List (Nat, RegionId) -> List (Nat, RegionId) -> List (Nat, RegionId)
    revShift _ [] acc = acc
    revShift base ((i, k) :: ds) acc = revShift base ds ((base + i, k) :: acc)

    go : (0 rem : Nat) -> (0 _ : Accessible LT rem) -> DeclStack rem -> List (Nat, RegionId) -> List (Nat, RegionId)
    go 0 _ DNil acc = acc
    go (S m) (Access rec) (DCons {m} base (DLeaf ds) stk) acc =
      go m (rec m reflexive) stk (revShift base ds acc)
    go (S ((nl + nr) + m)) (Access rec) (DCons {m} base (DCat {n = nl} {m = nr} l lLen r) stk) acc =
      go ((nl + nr) + m) (rec ((nl + nr) + m) reflexive)
         (replace {p = DeclStack} (plusAssociative nl nr m) (DCons base l (DCons (base + lLen) r stk))) acc

record LiveRgn where
  constructor MkLiveRgn
  stmts   : SomeStmtRope
  decls   : SomeDeclRope
  stmtLen : Nat
  term    : UOpId

initLiveRgn : RegionNode -> LiveRgn
initLiveRgn rn = MkLiveRgn (MkStmtRope 1 (SLeaf rn.stmts)) (MkDeclRope 1 (DLeaf rn.decls)) (length rn.stmts) rn.term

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

simplifyJoinsST : FnGraph -> ST s (Either RewriteError (FnGraph, Nat))
simplifyJoinsST fg0 =
  if not (anyList (\nd => nd.op == OpJump) fg0.nodes)
    then pure (Right (fg0, 0))
    else do
      let rCap = regionCapacity fg0
          nCap = definitionCapacity fg0
      nm <- loadNodeTblST fg0.nodes
      ps <- argumentTableST nCap fg0.regions
      rm <- loadRgnTblST fg0.regions
      rq <- collectReachableRegionsST rCap nm rm fg0.root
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
            let MkStmtRope sn1 sr1 = predBuf.stmts
                MkStmtRope sn2 sr2 = bodyBuf.stmts
                MkDeclRope dn1 dr1 = predBuf.decls
                MkDeclRope dn2 dr2 = bodyBuf.decls
                newStmts = MkStmtRope (S (sn1 + sn2)) (SCat sr1 sr2)
                newDecls = MkDeclRope (S (dn1 + dn2)) (DCat dr1 predBuf.stmtLen dr2)
                newLen = predBuf.stmtLen + bodyBuf.stmtLen
            forEachST (zip target.params jmp.src) (\(p, a) => insertST subst p a >> setBitST removed p)
            setBitST deadTerms predBuf.term
            setBitST deadRgns jr
            insertST homeMap jr predId
            insertST liveBufs predId (MkLiveRgn newStmts newDecls newLen bodyBuf.term)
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
            then pure (Right (fg0, 0))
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
                      let flatS = flattenStmts buf.stmts
                          flatD = flattenDecls buf.decls
                      ds <- filterListST (\(_, k) => map not (testBitST deadRgns k)) flatD
                      rebuildRgns rest (MkRegionNode r.rgnId p' r.kind r.args ds flatS buf.term :: acc)
              Right nds' <- relabelAll fg0.nodes [] | Left err => pure (Left err)
              Right rgs' <- rebuildRgns fg0.regions [] | Left err => pure (Left err)
              pure (Right ({ nodes := nds', regions := rgs' } fg0, merges))

-- Whole-body admissibility (erased 0-quantity proofs; zero raw-Bool bypasses).
0 LegalOp : OpClass -> Type
LegalOp HardBlocked = Void
LegalOp _ = ()

0 LegalUse : UniqueUse -> Type
LegalUse ConsumesUnique = Void
LegalUse _ = ()

data Admitted : (0 op : OpClass) -> (0 u : UniqueUse) -> (0 ex : Bool) -> (0 ret : Bool) -> (0 cnt : Nat) -> Type where
  AdmitRetire : (0 _ : LegalOp op) -> (0 _ : LegalUse u) -> (0 _ : ex = True) -> Admitted op u ex False 1
  AdmitCopy   : (0 _ : LegalOp op) -> (0 _ : LegalUse u) -> (0 _ : ex = True) -> Admitted op u ex ret cnt

admitWholeBody : (info : FnInlineInfo) -> (tail, ret : Bool) -> (cnt : Nat) ->
                 Either OptDeclineReason (Admitted info.opClass info.uniqueUse info.hasExitVal ret cnt)
admitWholeBody (MkFnInlineInfo HardBlocked _ _ _ _ _) _ _ _ = Left DeclInlineSingleUseBlock
admitWholeBody (MkFnInlineInfo _ _ ConsumesUnique _ _ _) _ _ _ = Left DeclInlineRetained
admitWholeBody (MkFnInlineInfo _ _ _ False _ _) _ _ _ = Left DeclInlineNoExitVal
admitWholeBody (MkFnInlineInfo SoftBlocked _ _ True _ _) tail ret cnt =
  case (tail, ret, cnt) of (True, False, 1) => Right (AdmitRetire () () Refl); _ => Left DeclInlineHasBlockOp
admitWholeBody (MkFnInlineInfo SingleDelay _ _ True _ _) _ False _ = Right (AdmitCopy () () Refl)
admitWholeBody (MkFnInlineInfo SingleDelay _ _ True _ _) _ True _ = Left DeclInlineRetained
admitWholeBody (MkFnInlineInfo op sc _ True _ _) t r c = case (op, sc, t, r, c) of
  (NonLeafClean, HasScopedArgs, False, _, _) => Left DeclInlineHasJoin
  (LeafClean, HasScopedArgs, False, _, _) => Left DeclInlineHasJoin
  (NonLeafClean, HasJoins, False, True, _) => Left DeclInlineRetained
  (LeafClean, HasJoins, False, True, _) => Left DeclInlineRetained
  (NonLeafClean, _, _, False, 1) => Right (AdmitRetire () () Refl)
  (LeafClean, _, _, False, 1) => Right (AdmitRetire () () Refl)
  (NonLeafClean, _, _, False, _) => Right (AdmitCopy () () Refl)
  (LeafClean, _, _, False, _) => Right (AdmitCopy () () Refl)
  (LeafClean, _, _, True, _) => Right (AdmitCopy () () Refl)
  (NonLeafClean, _, True, True, _) => Right (AdmitCopy () () Refl)
  _ => Left DeclInlineRetained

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
  pinned : STSet FnId s
  retainedBase : VisitedView FnId s
  callCountTbl : STMap FnId s Nat
  infoTbl : STMap FnId s FnInlineInfo
  statsRef : STRef s InlineStats
  deltasRef : STRef s EditDeltas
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
  Right (g2, j1) <- simplifyJoinsST g1 | Left err => pure (Left err)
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

data Expansion = Body Bool | Arm Nat RegionId (PeelPlan UOpId)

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
              OtherSwitch => (length n.src, Nothing)
              TagOf k _ => selectInput k n.src
        True <- pure (cal.retTy == (if tail then f.retTy else n.ty) && length root.args == width) | False => pure ()
        True <- originalSite scope u | False => pure ()
        count <- lookupNatMapOr env.callCountTbl ci 0
        retained <- isRetainedST env ci
        let whole = admitWholeBody info tail retained count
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
        -- Never bypass spent-key history (Bug #9a); guard dropped actuals on ALL inlines (Bug #9c).
        safeDrops <- allListST (\(param, actual) =>
          if param.argMode == Borrow || any (\nd => elem param.argId nd.src) usedNodes then pure True
          else case !(indexedNode scope actual) of
            Nothing => pure (independentValue param.argTy && param.argMode /= Unique)
            Just nd => pure (independentValue nd.ty && param.argMode /= Unique && instrDroppable nd.instr)) (zip root.args n.src)
        ifST (isNothing (SM.lookup label prior) && safeDrops) (do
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
          modifySTRef env.deltasRef (\d => addDeltas d (MkEditDeltas 0 (length (additions edit)) 1 0 0 0 0 0 1))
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
          publish scope edit) (note (OptDeclined DeclInlineHistorySeen))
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
    insertST env.infoTbl i !(classifyFnST clean)
    modifySTRef env.statsRef (\a => { memosInlined $= (+ m), joinsSimplified $= (+ j) } a)
    modifySTRef env.deltasRef (\d => addDeltas d (MkEditDeltas j 0 0 0 m 0 0 0 0))
    pure (Right True)

inlineRound : (0 src : SourceGraph hw reg) -> OptNotesConfig -> (plan : ConstructorPlan reg) ->
              (List FnId, InlineSpent) ->
              Either RewriteError
                (Change {a=(Program PhPostDefunc reg, InlineStats, EditDeltas, (List FnId, InlineSpent, SM.SortedMap FnId (SM.SortedMap UOpId OrigConId)), List OptNote, Nat, Nat)}
                  src Nothing Nothing PhPostDefunc PhPostDefunc (programModule plan.program) (\r => programModule (fst r)))
inlineRound src noteCfg plan (pinned, priorSpent) = runST (\s => do
  let p0 = plan.program
      order = map (.graph.fnId) p0.bodies
  j0Ref <- newSTRef {s} (the Nat 0)
  anyEditRef <- newSTRef {s} False
  conOriginsRef <- newSTRef {s} plan.conOrigins
  prepErr <- newSTRef (the (Maybe RewriteError) Nothing)
  prepared <- mapListST (\f => do
    let dr = denseReplacement f.graph
        start = maybe f fresh dr
    whenST (isJust dr) (writeSTRef anyEditRef True)
    case !(foldLocalST (LocalFields plan.rows) start.graph) of
      Left err => writeSTRef prepErr (Just err) >> pure start
      Right f2 => case !(simplifyJoinsST f2.graph) of
        Left err => writeSTRef prepErr (Just err) >> pure start
        Right (g3, j) => do
          modifySTRef j0Ref (+ j)
          ifST (f2.changed || j > 0) (do
            writeSTRef anyEditRef True
            allCons <- readSTRef conOriginsRef
            let MkCompactedMap c carried = compactInlineMap (fromMaybe SM.empty (SM.lookup f.graph.fnId allCons)) g3
            writeSTRef conOriginsRef (SM.insert f.graph.fnId carried allCons)
            pure (fresh c)) (pure start)) p0.bodies
  case !(readSTRef prepErr) of
    Just err => pure (Left err)
    Nothing => do
      let mod = programModule (withBodies p0 p0.nextFn prepared)
      table <- newSTTable {a = Function PhPostDefunc p0.declared} mod.nextFn
      fixed <- newSTBitSet mod.nextFn
      pinnedSet <- newSTBitSet mod.nextFn
      edges <- callEdgesST mod
      retainedBase <- carriersST hasUniqueSumParam mod edges
      components <- callComponentsST edges
      j0 <- readSTRef j0Ref
      stats <- newSTRef ({ joinsSimplified := j0 } plan.stats)
      deltas <- newSTRef (addDeltas plan.deltas ({ defsRemoved := j0 } zeroDeltas))
      spentRef <- newSTRef priorSpent
      novelRef <- newSTRef (the Nat 0)
      let env = MkSTInlineEnv mod.roots mod.nextFn plan.rows p0.declared plan.origins conOriginsRef table fixed pinnedSet retainedBase
                  !(newSTTable mod.nextFn) !(newSTTable mod.nextFn) stats deltas !(newOptNoteLog noteCfg) spentRef novelRef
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
          insertST env.infoTbl i !(classifyFnST g)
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
          mFinal <- readSTRef mFinalRef
          anyEdit <- readSTRef anyEditRef
          statsOut <- map (\a => { memosInlined $= (+ mFinal) } a) (readSTRef env.statsRef)
          deltasOut <- map (\d => addDeltas d ({ allocsRemoved := mFinal } zeroDeltas)) (readSTRef env.deltasRef)
          spentOut <- readSTRef env.spentInlines
          consOut <- readSTRef conOriginsRef
          notesOut <- readOptNotesST env.optNotes
          novOut <- readSTRef env.novelSpent
          if not anyEdit && mFinal == 0 && length live == length order
            then pure (Right (Revised (p0, statsOut, deltasOut, (promised, spentOut, consOut), notesOut, residual, novOut) (unchanged plan.linked)))
            else pure (Right (Revised (withBodies p0 p0.nextFn final, statsOut, deltasOut, (promised, spentOut, consOut), notesOut, residual, novOut))))

record Batch (0 imports : RustRegistry) where
  constructor Settled
  program : Program PhPostDefunc imports
  0 linked : LinkedProof PhPostDefunc imports (programModule program)
  counts : InlineStats
  deltas : EditDeltas
  notes : List OptNote
  residual : Nat
  0 emptyFrontier : residual = 0

refine : (0 src : SourceGraph hw reg) -> OptNotesConfig -> (imports : RustRegistry) ->
         {auto 0 same : reg = imports} -> Nat -> (List FnId, InlineSpent) -> (plan : ConstructorPlan imports) ->
         Either InlineFailure (Change {a=Batch imports} src Nothing Nothing PhPostDefunc PhPostDefunc
           (programModule plan.program) (\out => programModule out.program))
refine _ _ _ Z _ _ = Left (InlineResidualFrontier 1)
refine src cfg imports (S left) pinned plan = do
  Revised (m, stats, deltas, (nextPromised, nextSpent, nextCons), notes, residual, novelSpent) spliced <-
    mapFst InlineRewriteFailed (inlineRound src cfg plan pinned)
  case decEq residual 0 of
    No _ => Left (InlineResidualFrontier residual)
    Yes zeroRes => do
      ok <- mapFst InlineFailureAtLink (linkProgram m)
      let used = moduleLabels (programModule m)
          label = \fn => freshLabel used ("__idris_demand_" ++ show fn.ordinal)
      Revised (q, more) workers <- planWorkersWith src cfg imports plan.origins nextCons plan.spentSpecs m (observeCalls (programModule m)) ok (unchanged ok) label
      let 0 path = compose spliced workers
          didWork = q.newSpecs > 0 || novelSpent > 0
      if not didWork
        then Right (Revised (Settled q.program q.linked stats (addDeltas deltas q.deltas) (notes ++ more) residual zeroRes) path)
        else do
          Revised out later <- refine src cfg imports left (nextPromised, nextSpent) q
          Right (Revised (Settled out.program out.linked (combineInlineStats stats out.counts)
                                (addDeltas (addDeltas deltas q.deltas) out.deltas)
                                (notes ++ more ++ out.notes) out.residual out.emptyFrontier) (compose path later))

export
record Inlined (0 imports : RustRegistry) (0 input : Program PhPostDefunc imports) where
  constructor Selected
  final : Batch imports

export (.inlinedModule) : Inlined imports input -> (m : UIRModule ** LinkedProof PhPostDefunc imports m)
(.inlinedModule) p = (programModule p.final.program ** p.final.linked)
export (.inlinedStats) : Inlined imports input -> InlineStats
(.inlinedStats) p = p.final.counts
export (.inlinedDeltas) : Inlined imports input -> EditDeltas
(.inlinedDeltas) p = p.final.deltas
export (.inlinedNotes) : Inlined imports input -> List OptNote
(.inlinedNotes) p = p.final.notes

export
runInlining : (0 src : SourceGraph hw reg) -> (cfg : OptNotesConfig) -> (imports : RustRegistry) ->
              {auto 0 same : reg = imports} -> {0 p : Program PhPostDefunc imports} ->
              (1 job : Pipeline.Start StartInline cfg p) ->
              (0 ok : LinkedProof PhPostDefunc imports (programModule p)) ->
              Either InlineFailure (Change {a=Inlined imports p} src Nothing Nothing PhPostDefunc PhPostDefunc
                (programModule p) (\result => fst result.inlinedModule))
runInlining src cfg imports job ok = takeInput job (\(Given program) => do
  Revised (plan, prior) a <- planWorkers src cfg imports program ok
  let m = programModule plan.program
      -- Runtime budget derived from distinct original constructor occurrences and functions;
      -- non-empty residual frontiers ALWAYS fail closed with `InlineResidualFrontier`.
      bound = S (foldl (\acc, cm => acc + length (SM.toList cm)) (length m.fns) (map snd (SM.toList plan.conOrigins)))
  Revised done b <- refine src cfg imports bound ([], SM.empty) plan
  Right (Revised (Selected ({ notes $= (prior ++) } done)) (compose a b)))
