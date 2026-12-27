-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Transfer a result to its sole consumer, retaining the producer's ownership obligations.
module UOp.Pass.DirectResult

import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.List1
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass
import UOp.Pass.Demand
import UOp.Pass.ExpandReuse
import UOp.Pass.FoldPlan
import UOp.Pass.FrameCredits
import UOp.Pass.FrameCycles
import UOp.Pass.InlineGraph
import UOp.Pass.Layout
import UOp.Pass.Perceus
import UOp.Pass.STTables
import UOp.Pass.StaticPromote
import UOp.Pass.Tail
import UOp.Pass.TailLoop
import UOp.Proofs.Eval
import UOp.Typed
import UOp.Types

%default total

public export
record Exit where
  constructor Returns
  ctor : Nat
  cell : UOpId
  term : UOpNode
  fields : List UOpId

public export
record Producer where
  constructor Produces
  body : FnGraph
  sid : Nat
  exits : List Exit

allocates : Nat -> UOpNode -> Bool
allocates sid n = n.ty == TSum sid && (n.op == OpCon || n.op == OpReuse) && not (isImmortalVal n)

-- A nullary exit selects a continuation without transferring a cell.
-- A payload exit must own the fields at the very end of its activation.
producer : FnGraph -> Maybe Producer
producer g = do
  TSum sid <- pure g.retTy | _ => Nothing
  -- A fixed borrow may keep an owner live until after the call. Only
  -- inferred borrows are recomputed against every new tail edge.
  args <- g.rootArgs
  guard (all (\a => a.argMode /= Borrow) args &&
         all (\r => elem r.kind [RgnFnBody, RgnSwitchArm, RgnJoin]) g.regions && all returnsHere g.nodes)
  let cells = filter (\n => n.ty == g.retTy && (n.op == OpCon || n.op == OpReuse || n.op == OpConst)) g.nodes
      made = length (filter (allocates sid) cells)
  guard (made /= 0)
  let nm = SM.fromList (map (\n => (n.nodeId, n)) cells)
      rm = SM.fromList (map (\r => (r.rgnId, r)) g.regions)
  es <- traverse (exit nm rm sid) (filter (\n => n.op == OpReturn) g.nodes)
  guard (made == foldl (\k, e => if null e.fields then k else S k) Z es)
  let cs = SS.fromList (map (.cell) es)
  guard (all (\n => n.op == OpReturn || not (any (SS.contains' cs) n.src)) g.nodes)
  pure (Produces g sid es)
  where
    returnsHere : UOpNode -> Bool
    returnsHere n = case directCall n of
      Just ct => (ct.kind == TailCall) == (ct.callee == g.fnId)
      Nothing => True
    exit : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat -> UOpNode -> Maybe Exit
    exit nm rm sid ret = do
      [v] <- pure ret.src | _ => Nothing
      con <- SM.lookup v nm
      case con.instr of
        InstConst (CAtom s cid) => Returns cid v ret [] <$ guard (s == sid)
        InstCon s cid FreshCell => do
          guard (s == sid && con.home == ret.home && not (null con.src))
          r <- SM.lookup ret.home rm
          guard (r.term == ret.nodeId && last' r.stmts == Just v)
          pure (Returns cid v ret con.src)
        _ => Nothing

-- The continuation of each constructor consists of a straight-line block.
-- Its projections bind fields by position, independently of projection order.
public export
record ExitBody where
  constructor Resume
  result : Exit
  binders : SM.SortedMap UOpId UOpId
  code : List UOpNode
  stmts : List UOpId
  term : UOpId

public export
record Transfer where
  constructor Connect
  site : UOpNode
  start : FnGraph
  worker : Producer
  captures : List (UOpId, Ty)
  literals : List UOpNode
  branches : List ExitBody

continuation : Nat -> UOpId -> Exit -> List UOpNode -> List UOpId -> UOpId -> Maybe ExitBody
continuation sid call e ns ss t = do
  end <- lookupNode t ns
  guard (elem end.op [OpReturn, OpTailCall, OpCrash] && all (null . childRegionsOfNode) ns)
  let (fields, code) = partition (\n => elem call n.src) ns
  -- Bind every occurrence to its original value. Absent fields have
  -- already executed. Repeated fields share the definition and will
  -- acquire individual credits in the same pass as any other use.
  bs <- SM.fromList <$> traverse (bindField (slotsOf e.fields)) fields
  pure (Resume e bs code (filter (\u => isNothing (SM.lookup u bs)) ss) t)
  where
    bindField : Slots UOpId -> UOpNode -> Maybe (UOpId, UOpId)
    bindField slots n = do
      InstField s c i <- pure n.instr | _ => Nothing
      guard (s == sid && c == e.ctor && n.src == [call])
      v <- slotAt i slots
      pure (n.nodeId, v)

-- Every live branch must be matched by exactly one producer exit. Sharing
-- branch bodies would require cloning code or inventing missing fields.
caseArms : FnGraph -> RegionNode -> Producer -> UOpId -> UOpId -> Maybe (List ExitBody)
caseArms g root p call tag = do
  tagNd <- lookupNode tag g.nodes
  guard (tagNd.instr == InstTag && tagNd.src == [call])
  sw <- lookupNode root.term g.nodes
  InstSwitch as def <- pure sw.instr | _ => Nothing
  guard (sw.src == [tag] && all (\n => n.nodeId == root.term || not (elem tag n.src)) g.nodes)
  let labels = SM.fromList (reverse as)
      targets = map (\e => fromMaybe def (SM.lookup (cast e.ctor) labels)) p.exits
  guard (length (Prelude.toList (SS.fromList targets)) == length targets && S (length targets) == length g.regions)
  let regions = SM.fromList (map (\r => (r.rgnId, r)) g.regions)
      homes = foldl (\m, n => SM.insertWith (++) n.home [n] m) SM.empty (reverse g.nodes)
      arm = \(e, r) => do
        rn <- SM.lookup r regions
        guard (rn.kind == RgnSwitchArm && rn.parent == Just g.root && null rn.args)
        ns <- SM.lookup r homes
        continuation p.sid call e ns rn.stmts rn.term
  traverse arm (zip p.exits targets)

-- A static field crossing the cut must remain a literal in the worker.
-- Carrying its address as a parameter would break the enclosing constant.
captureClosure : FnGraph -> RegionNode -> List UOpNode -> List UOpId -> List UOpId ->
                 (List (UOpId, Ty), List UOpNode)
captureClosure g root kept pre used = runST (\s => do
  needed <- newSTBitSet {s} (definitionCapacity g)
  _ <- forEachST used (setBitST needed)
  defs <- loadNodeTblST kept
  cells <- staticDependencies (lookupST defs) needed pre
  _ <- forEachST cells (clearBitST needed . (.nodeId))
  inputs <- filterListST (testBitST needed . argId) root.args
  values <- filterListST (testBitST needed . (.nodeId)) kept
  let (lits, rest) = partition isImmortalVal values
  pure (map (\a => (a.argId, a.argTy)) inputs ++ map (\n => (n.nodeId,n.ty)) rest, lits ++ cells))

-- Only closed root suffixes move. Everything evaluated before the call
-- stays in the caller, including strict computations whose results die.
plan : FnGraph -> UOpNode -> Producer -> Maybe Transfer
plan g call p = do
  root <- fastRootRegion g
  guard (null root.decls)
  let (pre, _ :: post) = break (== call.nodeId) root.stmts | _ => Nothing
  let early = SS.fromList pre
      kept = filter (\n => n.home == g.root && (SS.contains n.nodeId early || (n.op == OpConst && isImmortalVal n))) g.nodes
      ids = SS.fromList (root.params ++ map (.nodeId) kept)
      known = SS.contains' ids
  guard (all (\n => null (childRegionsOfNode n) && all known n.src) kept && all known call.src)
  let later = filter (\n => n.home == g.root && n.nodeId /= call.nodeId && not (known n.nodeId)) g.nodes
  ks <- case (p.exits, g.regions, post) of
    ([e], [_], _) => map (\k => [k]) (continuation p.sid call.nodeId e later (filter (not . known) post) root.term)
    (_, _, [tag]) => do
      guard (all (\n => elem n.nodeId [tag, root.term]) later)
      caseArms g root p call.nodeId tag
    _ => Nothing
  let used = concatMap (\k => concatMap (.src) k.code) ks
      (env, lits) = captureClosure g root kept pre used
      start = { nodes := kept, regions := [{ stmts := pre, term := call.nodeId } root] } g
  pure (Connect call start p env lits ks)

||| A transfer that does not fit the worker's graph, or a promise that the
||| finished module no longer keeps. The name is the promised function.
public export
data DirectError
  = BrokenTransfer VerifyError
  | LostTail String String
  | LostWorker String
  | LostIncoming String
  | LostResult String Ty Ty
  | LostLoop String
  | RebuiltSum String Nat

export
Show DirectError where
  show (BrokenTransfer err) = show err
  show (LostTail owner callee) = owner ++ " lost its tail transfer to " ++ callee
  show (LostWorker name) = name ++ " lost its worker"
  show (LostIncoming name) = name ++ " lost its incoming transfer"
  show (LostResult name ty got) = name ++ " lost its observed result " ++ show ty ++ ", got " ++ show got
  show (LostLoop name) = name ++ " lost its closed scalar loop after frame lowering"
  show (RebuiltSum name sid) = name ++ " rebuilt sum#" ++ show sid ++ " after direct return lowering"

||| Coupled direct-result transfer record capturing input exit, sole call site,
||| selected branch bodies, exact captures, ownership transfer parameters, and
||| before/after caller & worker graphs together (HQ 16:46 UTC).
public export
record DirectTransferStep where
  constructor MkDirectTransferStep
  callerId       : FnId
  workerId       : FnId
  sid            : Nat
  beforeSite     : UOpNode
  afterSiteId    : UOpId
  exits          : List Exit
  branches       : List ExitBody
  captures       : List (UOpId, Ty)
  stableCaptures : List (UOpId, UOpId)
  carriedArgs    : List UOpId
  extraParams    : List BlockArg
  literals       : List UOpNode
  callerBefore   : FnGraph
  callerAfter    : FnGraph
  workerBefore   : FnGraph
  workerAfter    : FnGraph
  callerPackMap  : List (UOpId, UOpId)

public export
record FoldSynthesisStep where
  constructor MkFoldSynthesisStep
  beforeMod  : UIRModule
  afterMod   : UIRModule
  generated  : List (FnGraph, Ty, FoldForm)
  retiredIds : List FnId

-- The only outputs of a successful plan are a tail transfer and the
-- worker's branch bodies. The intermediate result has no value slot.
lower : FnGraph -> Transfer -> Either DirectError DirectTransferStep
lower origCaller tr = let g = tr.worker.body in mapFst (BrokenTransfer . ErrInFunction g.fnName) $ do
  Just root <- pure (fastRootRegion g) | Nothing => Left (ErrMissingRegion g.root)
  let steps = mapMaybe (\n => if n.op == OpTailCall then Just (slotsOf n.src) else Nothing) g.nodes
      captured = SS.fromList (map fst tr.captures)
      stable = SM.fromList (mapMaybe (invariant captured steps) (zip [0 .. length root.args] (zip tr.site.src root.args)))
      carry = filter (\(u, _) => isNothing (SM.lookup u stable)) tr.captures
      args = map fst carry
      params = freshArgs (definitionCapacity g) (map (\(_, t) => (t, Owned)) carry)
      extras = map argId params
      moved = map (.nodeId) tr.literals ++ concatMap (\k => map (.nodeId) k.code) tr.branches
      (names, _) = foldl (\(m, end), u => let (v, next) = allot end in (SM.insert u v m, next))
                         (SM.insertFrom (zip args extras) stable, spanning argId (definitionCapacity g) params) moved
      rename = \u => known u (SM.lookup u names)
      removed = SM.fromList (concatMap (\k => [(k.result.cell, Nothing), (k.result.term.nodeId, Just k)]) tr.branches)
      keep = filter (\n => isNothing (SM.lookup n.nodeId removed)) g.nodes
      recur : UOpNode -> Either VerifyError UOpNode
      recur n = case n.instr of
        InstTailCall name =>
          if length n.src == length root.args
            then Right (mkTermNode n.nodeId n.home (n.src ++ extras) (InstTailCall name)).node
            else Left (ErrArityMismatch n.nodeId (length root.args) (length n.src))
        _ => Right n
      fixRegion = \r => case SM.lookup r.term removed of
        Just (Just k) => do
          rest <- traverse rename k.stmts
          end <- rename k.term
          Right ({ stmts $= (++ rest), term := end } (retainBindings r (filter (/= k.result.cell) r.stmts)))
        _ => Right r
      jump = (mkTermNode tr.site.nodeId tr.start.root (tr.site.src ++ args) (InstTailCall g.fnId)).node
  constants <- traverse (move rename g.root) tr.literals
  blocks <- traverse (\k => traverse (move (\u => known u (SM.lookup u names <|> SM.lookup u k.binders))
                                           k.result.term.home) k.code) tr.branches
  let cells = map (.nodeId) (filter (\n => n.op == OpCon) constants)
      bind : RegionNode -> RegionNode
      bind = \r => if r.rgnId == g.root
                      then { args $= (++ params) } (insertBindings r (cells ++ r.stmts)) else r
  regions <- traverse (map bind . fixRegion) g.regions
  rebuilt <- traverse recur keep
  let workerAfter = normalizeDenseIds ({ retTy := tr.start.retTy, nodes := rebuilt ++ constants ++ concat blocks,
                                         regions := regions } g)
      callerAfter = { nodes $= (++ [jump]) } tr.start
  pure (MkDirectTransferStep
          origCaller.fnId g.fnId tr.worker.sid tr.site tr.site.nodeId
          tr.worker.exits tr.branches tr.captures (SM.toList stable) args params tr.literals
          origCaller callerAfter g workerAfter [])
  where
    invariant : SS.SortedSet UOpId -> List (Slots UOpId) -> (Nat, (UOpId, BlockArg)) -> Maybe (UOpId, UOpId)
    invariant captured steps (i, (v, param)) = do
      guard (SS.contains v captured && param.argMode /= Unique && not (isStrictlyLinearTy param.argTy))
      guard (all (\xs => slotAt i xs == Just param.argId) steps)
      pure (v, param.argId)

    known : UOpId -> Maybe a -> Either VerifyError a
    known u = maybe (Left (ErrMissingNode u)) Right

    move : (UOpId -> Either VerifyError UOpId) -> RegionId -> UOpNode -> Either VerifyError UOpNode
    move rename home n = [| (\u, xs => relabelNode u home n xs) (rename n.nodeId) (remapSrcM rename n.src) |]

-- A framed observation keeps its scalar interface. A transfer must remain a tail edge.
public export
data ReturnLaw = TransferFields Nat | ObserveAs Ty FoldForm
public export
Footprint : Type
Footprint = SM.SortedMap FnId (String, ReturnLaw)

public export
record RoutePlan where
  constructor MkRoutePlan
  selected    : Demands
  obligations : Footprint
  foldStep    : Maybe FoldSynthesisStep
  transfers   : List DirectTransferStep

routes : PromotedCalls imports -> Either DirectError (Maybe RoutePlan)

export
data DirectReturns : (0 src : SourceGraph hw imports) -> (0 calls : PromotedCalls imports) -> (0 selected : Demands) -> Type where
  CheckedReturns : (laws : Footprint) ->
    (0 linked : LinkedProof PhPostArrays imports (demandProgram selected)) ->
    (0 exact : map (fromMaybe (originalCalls calls, SM.empty) . map (\p => (p.selected, p.obligations))) (routes calls) = Right (selected, laws)) ->
    DirectReturns src calls selected

export
0 directReturnsOk : DirectReturns src calls selected -> LinkedProof PhPostArrays imports (demandProgram selected)
directReturnsOk (CheckedReturns _ ok _) = ok

export isDirectTransfer : DirectReturns src calls selected -> FnId -> Bool
isDirectTransfer (CheckedReturns promised _ _) fn = case SM.lookup fn promised of
  Just (_, TransferFields _) => True
  _ => False

auditReturns : {0 table : LayoutTable} -> {0 sigs : Callees} -> DirectReturns src calls selected -> (m : UIRModule) -> FrameLoans table sigs original credits m -> Either DirectError ()
auditReturns (CheckedReturns promised _ _) m loans =
  if null promised then Right () else do
    let wrappers = mapMaybe sentinel (activations loans)
        callers = SS.fromList (map (.caller) wrappers)
        seen = SM.fromList [(g.fnId, g) | g <- m.fns, SS.contains g.fnId callers || isJust (SM.lookup g.fnId promised)]
        entries = SM.fromList (mapMaybe (entry seen) wrappers)
    reached <- runST (\s => do
      incoming <- newSTRef {s} (Right SS.empty)
      forEachST m.fns (\f => forEachCallST f (\callee, tail =>
        modifySTRef incoming (\state => state >>= visit entries f callee tail)))
      readSTRef incoming)
    traverse_ (check seen reached) (SM.toList promised)
  where
    -- Only the sentinel's actual call identifies the worker behind a scalar wrapper.
    sentinel : Activation table -> Maybe (Activation table)
    sentinel a = do
      Sentinel <- pure a.continuation | _ => Nothing
      (_, ObserveAs _ ScalarWorker) <- SM.lookup a.original promised | _ => Nothing
      pure a
    entry : SM.SortedMap FnId FnGraph -> Activation table -> Maybe (FnId, FnId)
    entry seen a = do
      wrapper <- SM.lookup a.caller seen
      InstCall target <- map (.instr) (lookupNode a.site wrapper.nodes) | _ => Nothing
      pure (target, a.original)

    visit : SM.SortedMap FnId FnId -> FnGraph -> FnId -> Bool -> SS.SortedSet FnId -> Either DirectError (SS.SortedSet FnId)
    visit entries f callee tail acc = let owner = f.fnId in case SM.lookup callee promised of
      Nothing => Right $ case SM.lookup callee entries of
        Just outer => if tail && owner /= outer && owner /= callee then SS.insert outer acc else acc
        Nothing => acc
      Just (name, law) => do
        case law of
          TransferFields _ => unless tail (Left (LostTail f.fnName name))
          ObserveAs _ _ => Right ()
        Right (if owner == callee then acc else SS.insert callee acc)

    check : SM.SortedMap FnId FnGraph -> SS.SortedSet FnId -> (FnId, String, ReturnLaw) -> Either DirectError ()
    check seen reached (fn, name, law) = do
      Just g <- pure (SM.lookup fn seen) | Nothing => Left (LostWorker name)
      unless (SS.contains fn reached) (Left (LostIncoming name))
      case law of
        ObserveAs ty form => do
          when (g.retTy /= ty) (Left (LostResult name ty g.retTy))
          case form of
            ScalarWorker => Right ()
            ClosedLoop => unless (isClosedLoop g) (Left (LostLoop name))
        TransferFields sid =>
          when (g.retTy == TSum sid || any (allocates sid) g.nodes) (Left (RebuiltSum name sid))

record Changes where
  constructor Changed
  bodies : SM.SortedMap FnId FnGraph
  obligations : Footprint
  steps : List DirectTransferStep

collectPackMapST : STIdTable UOpId s Nat -> List Definition -> ST s (List (UOpId, UOpId))
collectPackMapST _ [] = pure []
collectPackMapST ranks (d :: ds) = do
  let u = defId d
  mNew <- relocate ranks u
  rest <- collectPackMapST ranks ds
  pure $ case mNew of
    Just v  => (u, v) :: rest
    Nothing => rest

syncPackedStepsST : FnId -> String -> FnGraph -> List (UOpId, UOpId) ->
                    (UOpId -> ST s (Maybe UOpId)) ->
                    List DirectTransferStep -> ST s (Either DirectError (List DirectTransferStep))
syncPackedStepsST _ _ _ _ _ [] = pure (Right [])
syncPackedStepsST origId origName packed renMap lookupNew (st :: rest) =
  if st.callerId /= origId then
    map (map (st ::)) (syncPackedStepsST origId origName packed renMap lookupNew rest)
  else do
    Just sidAfter <- lookupNew st.beforeSite.nodeId
      | Nothing => pure (Left (LostTail origName st.workerAfter.fnName))
    let st' = { callerAfter := packed, afterSiteId := sidAfter, callerPackMap := renMap } st
    map (map (st' ::)) (syncPackedStepsST origId origName packed renMap lookupNew rest)

-- Pack the caller once and record the exact node-ID renaming witness alongside
-- each lowered step's post-packing `afterSiteId` (HQ 17:00 UTC).
packCallerWithSteps : FnId -> FnGraph -> List DirectTransferStep ->
                      Either DirectError (FnGraph, List DirectTransferStep)
packCallerWithSteps origId preNorm steps = runST (\s => do
  let ds = definitionsOf preNorm
  ifST (isDense preNorm)
    (let idMap = map (\d => (defId d, defId d)) ds
     in map (map (preNorm,)) (syncPackedStepsST origId preNorm.fnName preNorm idMap (\u => pure (Just u)) steps))
    (do ns <- rankLive {s} defId ds (idExtent defId ds emptyBound) (\_ => pure True)
        rs <- rankLive (.rgnId) preNorm.regions (idExtent (.rgnId) preNorm.regions emptyBound) (\_ => pure True)
        Right packed <- packGraphST preNorm ns rs pure
          | Left err => pure (Left (BrokenTransfer err))
        renMap <- collectPackMapST ns.ranks ds
        map (map (packed,)) (syncPackedStepsST origId preNorm.fnName packed renMap (relocate ns.ranks) steps)))

export
routeDirect : Demands -> Either DirectError (Maybe (Demands, Footprint, List DirectTransferStep))
routeDirect demands = do
  let m = demandProgram demands
      workers = SM.fromList (mapMaybe candidate m.fns)
  if null workers then pure Nothing else do
    -- A frame split would replace the promised transfer with a dispatcher call.
    let groups = nonTailGroups m
        framed = SM.fromList groups
        eligible = \g => isNothing (SM.lookup g.fnId framed) && not (isGpuKernelFn g)
        direct = foldl (\ws, (fn, _) => SM.delete fn ws) workers groups
    changes <- foldlM (process direct) (Changed SM.empty SM.empty []) (filter eligible m.fns)
    let body = \g => fromMaybe g (SM.lookup g.fnId changes.bodies)
    if null changes.obligations then pure Nothing
      else pure (Just (observeCalls ({ fns $= map body } m), changes.obligations, reverse changes.steps))
  where
    candidate : FnGraph -> Maybe (FnId, Producer)
    candidate f = if soleConsumer demands f.fnId then (f.fnId,) <$> producer f else Nothing

    siteAt : Changes -> FnGraph -> (UOpNode, Producer) -> Maybe Transfer
    siteAt done original (n, p) = do
      guard (isNothing (SM.lookup p.body.fnId done.bodies))
      let g = fromMaybe original (SM.lookup original.fnId done.bodies)
          safe = not . isStrictlyLinearTy
      guard (n.ty == p.body.retTy && n.ty /= g.retTy && safe n.ty)
      t <- plan g n p
      guard (all (safe . snd) t.captures && all (safe . (.ty)) t.literals &&
             all (\k => not (any (allocates p.sid) k.code)) t.branches)
      pure t

    process : SM.SortedMap FnId Producer -> Changes -> FnGraph -> Either DirectError Changes
    process workers done g = do
      Nothing <- pure (SM.lookup g.fnId done.bodies) | Just _ => Right done
      Just root <- pure (fastRootRegion g) | Nothing => Right done
      let select : UOpNode -> Maybe (UOpId, UOpNode, Producer)
          select = \n => do
            InstCall j <- pure n.instr | _ => Nothing
            guard (n.home == g.root)
            (\worker => (n.nodeId, n, worker)) <$> SM.lookup j workers
          calls = SM.fromList (mapMaybe select g.nodes)
          visit = \acc, u => case SM.lookup u calls >>= siteAt acc g of
            Nothing => Right acc
            Just t => do
              step <- lower g t
              let fs = SM.insert g.fnId step.callerAfter (SM.insert step.workerId step.workerAfter acc.bodies)
              Right (Changed fs (SM.insert step.workerId (step.workerAfter.fnName, TransferFields step.sid) acc.obligations) (step :: acc.steps))
      if null calls then Right done else do
        out <- foldlM visit done (reverse root.stmts)
        case SM.lookup g.fnId out.bodies of
          Nothing => Right out
          Just preNorm => do
            (packedCaller, synced) <- packCallerWithSteps g.fnId preNorm out.steps
            pure ({ bodies $= SM.insert g.fnId packedCaller, steps := synced } out)

-- Strict sole-call predicate: recursive self-edges in `target` must be
-- tail calls, and the unique external edge is a DirectCall at `(ownerId, siteId)` (HQ 17:00 UTC).
public export
0 StrictSoleCall : (0 target, ownerId : FnId) -> (0 siteId : UOpId) -> FnGraph -> UOpNode -> Type
StrictSoleCall target ownerId siteId fg nd =
  case directCall nd of
    Nothing => ()
    Just ct => if ct.callee == target
                 then Either (fg.fnId = target, ct.kind = TailCall)
                             (fg.fnId = ownerId, nd.nodeId = siteId, ct.kind = DirectCall)
                 else ()

0 strictToWeakNode : {0 target, ownerId : FnId} -> {0 siteId : UOpId} ->
                     {0 fg : FnGraph} -> {0 nd : UOpNode} ->
                     StrictSoleCall target ownerId siteId fg nd ->
                     NoOtherCallToNode target ownerId siteId fg nd
strictToWeakNode {nd} h with (directCall nd)
  _ | Nothing = ()
  _ | Just ct with (ct.callee == target)
    _ | False = ()
    _ | True  = case h of
      Left (eqSelf, _) => Left eqSelf
      Right rhs        => Right rhs

0 mapAllNodes : {0 p, q : FnGraph -> UOpNode -> Type} ->
                {0 fg : FnGraph} -> {0 ns : List UOpNode} ->
                ({0 nd : UOpNode} -> p fg nd -> q fg nd) ->
                All (p fg) ns -> All (q fg) ns
mapAllNodes _ [] = []
mapAllNodes f (x :: xs) = f x :: mapAllNodes f xs

0 strictToWeakAll : {0 target, ownerId : FnId} -> {0 siteId : UOpId} ->
                    {0 fns : List FnGraph} ->
                    All (\fg => All (StrictSoleCall target ownerId siteId fg) fg.nodes) fns ->
                    All (\fg => All (NoOtherCallToNode target ownerId siteId fg) fg.nodes) fns
strictToWeakAll [] = []
strictToWeakAll (x :: xs) = mapAllNodes strictToWeakNode x :: strictToWeakAll xs

-- Constructive structural certifier matching A1's `UOp.Proofs.Eval` predicates
-- and HQ 17:00 UTC requirements: positive observed site, distinct caller/worker,
-- tail-only self edges, packing renaming witness, and `caller.params` equality.
public export
record DirectTransferStructural (0 before, after : UIRModule)
                                (0 callerId, workerId : FnId)
                                (0 beforeSiteId, afterSiteId : UOpId)
                                (0 sid : Nat) (0 packRen : List (UOpId, UOpId)) where
  constructor MkDirectTransferStructural
  0 workerBefore   : FnGraph
  0 workerAfter    : FnGraph
  0 callerBefore   : FnGraph
  0 callerAfter    : FnGraph
  0 workerBFound   : find (\f => f.fnId == workerId) before.fns = Just workerBefore
  0 workerAFound   : find (\f => f.fnId == workerId) after.fns  = Just workerAfter
  0 callerBFound   : find (\f => f.fnId == callerId) before.fns = Just callerBefore
  0 callerAFound   : find (\f => f.fnId == callerId) after.fns  = Just callerAfter
  0 distinctFns    : Not (callerId = workerId)
  0 observedSite   : (nd : UOpNode ** (Elem nd callerBefore.nodes, nd.nodeId = beforeSiteId,
                                       directCall nd = Just (MkCallTarget DirectCall workerId)))
  0 strictUnique   : All (\fg => All (StrictSoleCall workerId callerId beforeSiteId fg) fg.nodes) before.fns
  0 soleObserver   : SoleObserver before callerId workerId beforeSiteId
  0 tailEdge       : TailTransferEdge after callerId workerId afterSiteId
  0 sitePackedOk   : lookup beforeSiteId packRen = Just afterSiteId
  0 callerParamsEq : callerAfter.params = callerBefore.params
  0 rootRetFixed   : callerAfter.retTy = callerBefore.retTy
  0 workerOldSum   : workerBefore.retTy = TSum sid
  0 workerNewRet   : workerAfter.retTy = callerBefore.retTy
  0 workerNotSum   : (workerAfter.retTy == TSum sid) = False
  0 noRebuiltSum   : NoFreshSumAlloc sid workerAfter

decNotElem : DecEq a => (x : a) -> (xs : List a) -> Maybe (Subset () (\_ => Not (Elem x xs)))
decNotElem _ [] = Just (Element () (\case {}))
decNotElem x (y :: ys) = case decEq x y of
  Yes _ => Nothing
  No neq => do
    Element () rest <- decNotElem x ys
    pure (Element () (\case Here => neq Refl; There el => rest el))

decEqCallKind : (a, b : CallKind) -> Dec (a = b)
decEqCallKind DirectCall DirectCall = Yes Refl
decEqCallKind TailCall   TailCall   = Yes Refl
decEqCallKind DirectCall TailCall   = No (\case Refl impossible)
decEqCallKind TailCall   DirectCall = No (\case Refl impossible)

decEqParam : (a, b : (Ty, OwnershipMode)) -> Dec (a = b)
decEqParam (t1, m1) (t2, m2) = case (decEqTy t1 t2, decEq m1 m2) of
  (Yes Refl, Yes Refl) => Yes Refl
  (No neq, _) => No (\case Refl => neq Refl)
  (_, No neq) => No (\case Refl => neq Refl)

decEqParams : (xs, ys : List (Ty, OwnershipMode)) -> Dec (xs = ys)
decEqParams [] [] = Yes Refl
decEqParams (x :: xs) (y :: ys) = case (decEqParam x y, decEqParams xs ys) of
  (Yes Refl, Yes Refl) => Yes Refl
  (No neq, _) => No (\case Refl => neq Refl)
  (_, No neq) => No (\case Refl => neq Refl)
decEqParams [] (_ :: _) = No (\case Refl impossible)
decEqParams (_ :: _) [] = No (\case Refl impossible)

checkAllE : {0 p : a -> Type} ->
            ((x : a) -> Either DirectError (Subset () (\_ => p x))) ->
            (xs : List a) -> Either DirectError (Subset () (\_ => All p xs))
checkAllE _ [] = Right (Element () [])
checkAllE f (x :: xs) = do
  Element () px <- f x
  Element () ps <- checkAllE f xs
  Right (Element () (px :: ps))

findFnChecked : (mod : UIRModule) -> (fid : FnId) -> String ->
                Either DirectError (fg : FnGraph ** find (\f => f.fnId == fid) mod.fns = Just fg)
findFnChecked mod fid nm with (find (\f => f.fnId == fid) mod.fns) proof eq
  _ | Nothing = Left (LostWorker nm)
  _ | Just fg = Right (fg ** eq)

checkStrictSoleCall : (target, ownerId : FnId) -> (siteId : UOpId) ->
                      (fg : FnGraph) -> (nd : UOpNode) ->
                      Either DirectError (Subset () (\_ => StrictSoleCall target ownerId siteId fg nd))
checkStrictSoleCall target ownerId siteId fg nd with (directCall nd)
  _ | Nothing = Right (Element () ())
  _ | Just ct with (ct.callee == target)
    _ | False = Right (Element () ())
    _ | True  = case (decEq fg.fnId target, decEqCallKind ct.kind TailCall) of
      (Yes eqSelf, Yes eqTail) => Right (Element () (Left (eqSelf, eqTail)))
      _ => case (decEq fg.fnId ownerId, decEq nd.nodeId siteId, decEqCallKind ct.kind DirectCall) of
        (Yes eqO, Yes eqS, Yes eqK) => Right (Element () (Right (eqO, eqS, eqK)))
        _ => Left (LostIncoming fg.fnName)

checkOnlyTailCall : (target : FnId) -> (fg : FnGraph) -> (nd : UOpNode) ->
                    Either DirectError (Subset () (\_ => OnlyTailCallToNode target fg nd))
checkOnlyTailCall target fg nd with (directCall nd)
  _ | Nothing = Right (Element () ())
  _ | Just ct with (ct.callee == target)
    _ | False = Right (Element () ())
    _ | True  = case decEqCallKind ct.kind TailCall of
      Yes eqK => Right (Element () eqK)
      No _    => Left (LostTail fg.fnName (show target))

findCallElem : (kind : CallKind) -> (siteId : UOpId) -> (workerId : FnId) -> (ns : List UOpNode) ->
               Maybe (nd : UOpNode ** (Elem nd ns, nd.nodeId = siteId, directCall nd = Just (MkCallTarget kind workerId)))
findCallElem _ _ _ [] = Nothing
findCallElem kind siteId workerId (n :: ns) with (directCall n) proof dc
  _ | Just (MkCallTarget k target) =
    case (decEqCallKind k kind, decEq n.nodeId siteId, decEq target workerId) of
      (Yes eqK, Yes eqS, Yes eqT) => Just (n ** (Here, eqS, rewrite dc in rewrite eqK in rewrite eqT in Refl))
      _ => map (\(m ** (el, p1, p2)) => (m ** (There el, p1, p2))) (findCallElem kind siteId workerId ns)
  _ | _ = map (\(m ** (el, p1, p2)) => (m ** (There el, p1, p2))) (findCallElem kind siteId workerId ns)

checkSitePacked : (beforeId, afterId : UOpId) -> (ren : List (UOpId, UOpId)) -> String -> String ->
                  Either DirectError (Subset () (\_ => lookup beforeId ren = Just afterId))
checkSitePacked beforeId afterId ren cName wName with (lookup beforeId ren) proof lk
  _ | Nothing  = Left (LostTail cName wName)
  _ | Just got = case decEq got afterId of
    Yes eq => Right (Element () (rewrite lk in cong Just eq))
    No _   => Left (LostTail cName wName)

checkNoFreshAlloc : (sid : Nat) -> (workerName : String) -> (nd : UOpNode) ->
                    Either DirectError (Subset () (\_ => NotAllocatesSum sid nd))
checkNoFreshAlloc sid workerName nd with (nodeAllocatesSum sid nd.instr)
  _ | False = Right (Element () Refl)
  _ | True  = Left (RebuiltSum workerName sid)

export
checkDirectTransferStructural :
  (before, after : UIRModule) -> (step : DirectTransferStep) ->
  Either DirectError
    (Subset () (\_ => DirectTransferStructural before after step.callerId step.workerId
                        step.beforeSite.nodeId step.afterSiteId step.sid step.callerPackMap))
checkDirectTransferStructural before after step = do
  let wName = step.workerAfter.fnName
      cName = step.callerBefore.fnName
  No distinct <- pure (decEq step.callerId step.workerId)
    | Yes _ => Left (LostIncoming (cName ++ " == " ++ wName))
  Just (Element () notRootB) <- pure (decNotElem step.workerId (forget before.roots))
    | Nothing => Left (LostWorker (wName ++ " is a module root"))
  Just (Element () notRootA) <- pure (decNotElem step.workerId (forget after.roots))
    | Nothing => Left (LostWorker (wName ++ " is a module root"))
  (wb ** wbFound) <- findFnChecked before step.workerId wName
  (wa ** waFound) <- findFnChecked after  step.workerId wName
  (cb ** cbFound) <- findFnChecked before step.callerId cName
  (ca ** caFound) <- findFnChecked after  step.callerId cName
  Just obsSite <- pure (findCallElem DirectCall step.beforeSite.nodeId step.workerId cb.nodes)
    | Nothing => Left (LostIncoming cName)
  Element () strictUniq <- checkAllE (\fg => checkAllE (checkStrictSoleCall step.workerId step.callerId step.beforeSite.nodeId fg) fg.nodes) before.fns
  Just (tNd ** (tEl, tSiteEq, tCallEq)) <- pure (findCallElem TailCall step.afterSiteId step.workerId ca.nodes)
    | Nothing => Left (LostTail cName wName)
  Element () allTail <- checkAllE (\fg => checkAllE (checkOnlyTailCall step.workerId fg) fg.nodes) after.fns
  Element () packedOk <- checkSitePacked step.beforeSite.nodeId step.afterSiteId step.callerPackMap cName wName
  Yes paramsEq <- pure (decEqParams ca.params cb.params)
    | No _ => Left (LostResult cName cb.retTy ca.retTy)
  Yes rootRetEq <- pure (decEqTy ca.retTy cb.retTy)
    | No _ => Left (LostResult cName cb.retTy ca.retTy)
  Yes wOldSum <- pure (decEqTy wb.retTy (TSum step.sid))
    | No _ => Left (LostResult wName (TSum step.sid) wb.retTy)
  Yes wNewRet <- pure (decEqTy wa.retTy cb.retTy)
    | No _ => Left (LostResult wName cb.retTy wa.retTy)
  let wNotSumOk : Either DirectError (Subset () (\_ => (wa.retTy == TSum step.sid) = False))
      wNotSumOk with (wa.retTy == TSum step.sid)
        _ | False = Right (Element () Refl)
        _ | True  = Left (RebuiltSum wName step.sid)
  Element () wNotSum <- wNotSumOk
  Element () noAlloc <- checkAllE (checkNoFreshAlloc step.sid wName) wa.nodes
  let 0 weakUniq = strictToWeakAll strictUniq
  Right (Element () (MkDirectTransferStructural
    wb wa cb ca wbFound waFound cbFound caFound
    distinct obsSite strictUniq
    (MkSoleObserver notRootB (cb ** cbFound) (wb ** wbFound) weakUniq)
    (MkTailTransferEdge notRootA (ca ** tNd ** (caFound, tEl, tSiteEq, tCallEq)) (wa ** waFound) allTail)
    packedOk paramsEq rootRetEq wOldSum wNewRet wNotSum noAlloc))

routes calls = do
  Just (m, observed) <- pure (synthesizeFolds calls)
    | Nothing => map (map (\(out, laws, steps) => MkRoutePlan out laws Nothing steps)) (routeDirect (originalCalls calls))
  let beforeMod = demandProgram (originalCalls calls)
      afterIds = SS.fromList (map (.fnId) m.fns)
      retired = filter (\fid => not (SS.contains fid afterIds)) (map (.fnId) beforeMod.fns)
      fStep = MkFoldSynthesisStep beforeMod m observed retired
      next = observeCalls m
  routed <- routeDirect next
  let (out, transfers, steps) = fromMaybe (next, SM.empty, []) routed
      laws = foldl (\acc, (f, ty, form) => SM.insert f.fnId (f.fnName, ObserveAs ty form) acc) transfers observed
  pure (Just (MkRoutePlan out laws (Just fStep) steps))

export
routeResults : (imports : RustRegistry) -> (0 src : SourceGraph hw imports) -> (calls : PromotedCalls imports) ->
  Either DirectError (Change {a=(d : Demands ** DirectReturns src calls d)} src Nothing Nothing
    PhPostArrays PhPostArrays (demandProgram (originalCalls calls)) (\r => demandProgram (fst r)))
routeResults imports src calls with (routes calls) proof exact
  _ | Left err = Left err
  _ | Right Nothing =
    Right (Revised (originalCalls calls ** CheckedReturns SM.empty (promotedCallsOk calls) (rewrite exact in Refl))
                   (unchanged (promotedCallsOk calls)))
  _ | Right (Just plan) = do
    let outMod = demandProgram plan.selected
        baseMod = maybe (demandProgram (originalCalls calls)) (.afterMod) plan.foldStep
    _ <- mapFst BrokenTransfer (checkLinked PhPostArrays imports outMod)
    traverse_ (checkDirectTransferStructural baseMod outMod) plan.transfers
    -- @A5 Sweep + @A1 Eval boundary: structural evidence & single after-linkage verified;
    -- awaiting A5 coupled SimSweep constructor and A1 ModuleSim bridge to issue commitModuleStep.
    Left (LostTail "direct-results" "awaiting A5 Sweep coupled SimSweep + A1 ModuleSim bridge for commitModuleStep")

-- The initial charge covers the owned rows. The residual check certifies
-- the entire edited spine before tail lowering changes it again.
public export
record MemoryPath (0 src : SourceGraph hw imports) (0 table : LayoutTable) (0 sigs : Callees)
                  (0 input : UIRModule) (0 counted : UIRModule) (0 credits : Counted table sigs counted) where
  constructor Accounted
  0 owned : VerifiedModule PhPostMemory imports
  0 allocated : Revision src (Just table) (Just table) PhPostArrays PhPostMemory input owned.mod
  0 unique : checkUniquenessPromises owned.mod owned.linked = Right ()
  0 charged : Charged table owned.mod.roots (linkedSignatures owned.linked) owned.mod.fns
  0 edited : BodyRevision NoShallow owned.mod.fns
  0 reused : Revision src (Just table) (Just table) PhPostMemory PhPostMemory owned.mod (revisedModule owned.mod edited)
  0 verified : LinkedProof PhPostMemory imports (revisedModule owned.mod edited)
  0 balanced : (checkSpecializations table owned.mod owned.linked charged edited verified).fst = Right ()
  0 loops : Revision src (Just table) (Just table) PhPostMemory PhPostTRMC (revisedModule owned.mod edited) counted
  0 valid : LinkedProof PhPostTRMC imports counted
  0 countedExactly : verifySpecializations table counted valid = Right credits

export
data DirectReceipt : {0 src : SourceGraph hw imports} -> {0 sigs : Callees} ->
                     (0 returns : DirectReturns src calls selected) ->
                     (0 linked : LinkedProof PhPostFrames imports m) -> (0 loans : FrameLoans table sigs original credits m) -> Type where
  Settled : {0 src : SourceGraph hw imports} -> {0 sigs : Callees} -> {0 linked : LinkedProof PhPostFrames imports m} ->
    (0 returns : DirectReturns src calls selected) -> (0 loans : FrameLoans table sigs original credits m) ->
    (0 path : MemoryPath src table sigs (demandProgram selected) original credits) -> (0 paid : FrameReceipt linked loans) ->
    (0 ok : auditReturns returns m loans = Right ()) -> DirectReceipt returns linked loans

export 0 directMemory : {0 sigs : Callees} -> {0 returns : DirectReturns src calls selected} -> {0 loans : FrameLoans table sigs original credits m} ->
                        DirectReceipt returns linked loans ->
                        Revision src (Just table) (Just table) PhPostArrays PhPostTRMC (demandProgram selected) original
directMemory (Settled _ _ path _ _) = compose path.allocated (compose path.reused path.loops)

export
checkDirectReturns : {0 src : SourceGraph hw imports} -> {0 sigs : Callees} -> (returns : DirectReturns src calls selected) ->
  (m : UIRModule) -> {0 linked : LinkedProof PhPostFrames imports m} -> (loans : FrameLoans table sigs original credits m) ->
  (0 path : MemoryPath src table sigs (demandProgram selected) original credits) -> (0 paid : FrameReceipt linked loans) ->
  Either DirectError (DirectReceipt returns linked loans)
checkDirectReturns returns m loans path paid with (auditReturns returns m loans) proof ok
  _ | Left err = Left err
  _ | Right () = Right (Settled returns loans path paid ok)
