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
import UOp.Pass.Sweep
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

relocateAllST : STIdTable UOpId s Nat -> String -> List (UOpId, String) ->
                ST s (Either DirectError (List UOpId))
relocateAllST _ _ [] = pure (Right [])
relocateAllST ranks callerName ((u, wName) :: rest) = do
  Just v <- relocate ranks u | Nothing => pure (Left (LostTail callerName wName))
  map (map (v ::)) (relocateAllST ranks callerName rest)

-- Single caller-local dense pack producer (HQ 17:20 UTC).
-- Never materializes a full-function renaming table; relocates only this caller's sites.
public export
packCallerRun : (preNorm : FnGraph) -> (sites : List (UOpId, String)) ->
                Either DirectError (FnGraph, List UOpId)
packCallerRun preNorm sites = runST (\s => do
  let ds = definitionsOf preNorm
  ns <- rankLive {s} defId ds (idExtent defId ds emptyBound) (\_ => pure True)
  rs <- rankLive (.rgnId) preNorm.regions (idExtent (.rgnId) preNorm.regions emptyBound) (\_ => pure True)
  Right packed <- packGraphST preNorm ns rs pure
    | Left err => pure (Left (BrokenTransfer err))
  map (map (packed,)) (relocateAllST ns.ranks preNorm.fnName sites))

||| Shared minimal input/output-bound packing relocation witness (HQ 17:20 UTC).
||| Private constructors bind `(preNorm, packed, beforeSite, afterSite)` to the
||| actual dense pack producer (`isDense` / `packCallerRun`).
export
data PackedCallerSite : (0 preNorm, packed : FnGraph) -> (0 beforeSite, afterSite : UOpId) -> Type where
  PackedIdentity : {0 preNorm : FnGraph} -> {0 site : UOpId} ->
                   (0 dense : isDense preNorm = True) ->
                   PackedCallerSite preNorm preNorm site site
  PackedDense    : {0 preNorm, packed : FnGraph} ->
                   {0 sites : List (UOpId, String)} -> {0 afterSites : List UOpId} ->
                   {0 beforeSite, afterSite : UOpId} -> {0 wName : String} ->
                   (0 notDense : isDense preNorm = False) ->
                   (0 exactPack : packCallerRun preNorm sites = Right (packed, afterSites)) ->
                   (0 atSite : Elem ((beforeSite, wName), afterSite) (zip sites afterSites)) ->
                   PackedCallerSite preNorm packed beforeSite afterSite

record PendingTransfer where
  constructor MkPendingTransfer
  callerId         : FnId
  workerId         : FnId
  callerName       : String
  workerName       : String
  sid              : Nat
  beforeSite       : UOpId
  0 exits          : List Exit
  0 branches       : List ExitBody
  0 captures       : List (UOpId, Ty)
  0 stableCaptures : List (UOpId, UOpId)
  0 carriedArgs    : List UOpId
  0 extraParams    : List BlockArg
  0 literals       : List UOpNode

||| Coupled direct-result transfer record capturing runtime IDs/names and erased
||| exit, branch, capture, parameter, and input/output-bound packing witness
||| facts without copying per-transfer `FnGraph`s or rename maps (HQ 17:06 / 17:20 UTC).
public export
record DirectTransferStep where
  constructor MkDirectTransferStep
  callerId         : FnId
  workerId         : FnId
  callerName       : String
  workerName       : String
  sid              : Nat
  beforeSite       : UOpId
  afterSite        : UOpId
  0 exits          : List Exit
  0 branches       : List ExitBody
  0 captures       : List (UOpId, Ty)
  0 stableCaptures : List (UOpId, UOpId)
  0 carriedArgs    : List UOpId
  0 extraParams    : List BlockArg
  0 literals       : List UOpNode
  0 callerPrePack  : FnGraph
  0 callerPacked   : FnGraph
  0 packedSite     : PackedCallerSite callerPrePack callerPacked beforeSite afterSite

-- The only outputs of a successful plan are a tail transfer and the
-- worker's branch bodies. The intermediate result has no value slot.
lower : FnGraph -> Transfer -> Either DirectError (FnGraph, FnGraph, PendingTransfer)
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
  pure (callerAfter, workerAfter,
        MkPendingTransfer
          origCaller.fnId g.fnId origCaller.fnName g.fnName tr.worker.sid tr.site.nodeId
          tr.worker.exits tr.branches tr.captures (SM.toList stable) args params tr.literals)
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
record RoutePlan (0 before : UIRModule) where
  constructor MkRoutePlan
  selected    : Demands
  obligations : Footprint
  foldSynth   : Maybe (FoldSynthesis before)
  transfers   : List DirectTransferStep

routes : (calls : PromotedCalls imports) ->
         Either DirectError (Maybe (RoutePlan (demandProgram (originalCalls calls))))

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

finishStep : (p : PendingTransfer) -> (afterId : UOpId) ->
             (0 pre, pk : FnGraph) -> (0 wit : PackedCallerSite pre pk p.beforeSite afterId) ->
             DirectTransferStep
finishStep p afterId pre pk wit =
  MkDirectTransferStep
    p.callerId p.workerId p.callerName p.workerName p.sid p.beforeSite afterId
    p.exits p.branches p.captures p.stableCaptures p.carriedArgs p.extraParams p.literals
    pre pk wit

bindPackedLocal : {0 preNorm, packed : FnGraph} ->
                  {0 sites : List (UOpId, String)} -> {0 afterSites : List UOpId} ->
                  (0 notDense : isDense preNorm = False) ->
                  (0 exactPack : packCallerRun preNorm sites = Right (packed, afterSites)) ->
                  (sts : List PendingTransfer) -> (as : List UOpId) ->
                  (0 liftZip : {0 x : ((UOpId, String), UOpId)} ->
                               Elem x (zip (map (\p => (p.beforeSite, p.workerName)) sts) as) ->
                               Elem x (zip sites afterSites)) ->
                  Either DirectError (List DirectTransferStep)
bindPackedLocal _ _ [] [] _ = Right []
bindPackedLocal notDense exactPack (p :: ps) (a :: as) liftZip = do
  rest <- bindPackedLocal notDense exactPack ps as (\el => liftZip (There el))
  Right (finishStep p a preNorm packed (PackedDense notDense exactPack (liftZip Here)) :: rest)
bindPackedLocal _ _ _ _ _ = Left (LostTail "direct-results" "packed site count mismatch")

-- Pack the caller once and bind each local step directly to the actual
-- `(preNorm, packed)` dense pack producer without materializing a rename map.
-- Returns `(packedCaller, revSyncedLocal)` so `process` appends with `reverseOnto`.
packCallerWithLocalSteps : (preNorm : FnGraph) -> (localPending : List PendingTransfer) ->
                           Either DirectError (FnGraph, List DirectTransferStep)
packCallerWithLocalSteps preNorm localPending with (isDense preNorm) proof denseEq
  _ | True =
    Right (preNorm, map (\p => finishStep p p.beforeSite preNorm preNorm (PackedIdentity denseEq)) (reverse localPending))
  _ | False = packWith (reverse localPending) denseEq
  where
    packWith : (localRev : List PendingTransfer) -> (0 notDense : isDense preNorm = False) ->
               Either DirectError (FnGraph, List DirectTransferStep)
    packWith localRev notDense with (packCallerRun preNorm (map (\p => (p.beforeSite, p.workerName)) localRev)) proof packEq
      _ | Left err = Left err
      _ | Right (packed, afterSites) = map (packed,) (bindPackedLocal notDense packEq localRev afterSites id)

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
          visit = \(acc, localSteps), u => case SM.lookup u calls >>= siteAt acc g of
            Nothing => Right (acc, localSteps)
            Just t => do
              (callerAfter, workerAfter, step) <- lower g t
              let fs = SM.insert g.fnId callerAfter (SM.insert step.workerId workerAfter acc.bodies)
              Right (Changed fs (SM.insert step.workerId (step.workerName, TransferFields step.sid) acc.obligations) acc.steps,
                     step :: localSteps)
      if null calls then Right done else do
        (out, localSteps) <- foldlM visit (done, []) (reverse root.stmts)
        case localSteps of
          [] => Right out
          _  => case SM.lookup g.fnId out.bodies of
            Nothing => Right out
            Just preNorm => do
              (packedCaller, revSynced) <- packCallerWithLocalSteps preNorm localSteps
              pure ({ bodies $= SM.insert g.fnId packedCaller
                    , steps := reverseOnto out.steps revSynced } out)

0 eqNatTrue' : (a, b : Nat) -> (a == b) = True -> a = b
eqNatTrue' Z     Z     _  = Refl
eqNatTrue' (S a) (S b) eq = cong S (eqNatTrue' a b eq)
eqNatTrue' Z     (S _) eq = absurd eq
eqNatTrue' (S _) Z     eq = absurd eq

0 eqIdTrue : (a, b : Id space) -> (a == b) = True -> a = b
eqIdTrue a b eq = ordinalInjective (eqNatTrue' a.ordinal b.ordinal eq)

0 mapAllNodes : {0 p, q : FnGraph -> UOpNode -> Type} ->
                {0 fg : FnGraph} -> {0 ns : List UOpNode} ->
                ({0 nd : UOpNode} -> p fg nd -> q fg nd) ->
                All (p fg) ns -> All (q fg) ns
mapAllNodes _ [] = []
mapAllNodes f (x :: xs) = f x :: mapAllNodes f xs

-- Expected transfer key indexed by unique `workerId` for O(|M| log T) single-pass
-- batch certification (HQ 17:06 UTC).
public export
record WorkerExpect where
  constructor MkWorkerExpect
  callerId   : FnId
  workerId   : FnId
  sid        : Nat
  beforeSite : UOpId
  afterSite  : UOpId

decEqWorkerExpect : (a, b : WorkerExpect) -> Dec (a = b)
decEqWorkerExpect (MkWorkerExpect c1 w1 s1 b1 a1) (MkWorkerExpect c2 w2 s2 b2 a2) =
  case (decEq c1 c2, decEq w1 w2, decEq s1 s2, decEq b1 b2, decEq a1 a2) of
    (Yes Refl, Yes Refl, Yes Refl, Yes Refl, Yes Refl) => Yes Refl
    (No neq, _, _, _, _) => No (\case Refl => neq Refl)
    (_, No neq, _, _, _) => No (\case Refl => neq Refl)
    (_, _, No neq, _, _) => No (\case Refl => neq Refl)
    (_, _, _, No neq, _) => No (\case Refl => neq Refl)
    (_, _, _, _, No neq) => No (\case Refl => neq Refl)

expectOf : DirectTransferStep -> WorkerExpect
expectOf st = MkWorkerExpect st.callerId st.workerId st.sid st.beforeSite st.afterSite

public export
0 BatchBeforeNodeOk : SM.SortedMap FnId WorkerExpect -> FnGraph -> UOpNode -> Type
BatchBeforeNodeOk wm fg nd =
  case directCall nd of
    Nothing => ()
    Just ct => case SM.lookup ct.callee wm of
      Nothing  => ()
      Just exp => Either (fg.fnId = exp.workerId, ct.kind = TailCall)
                         (fg.fnId = exp.callerId, nd.nodeId = exp.beforeSite, ct.kind = DirectCall)

public export
0 BatchAfterNodeOk : SM.SortedMap FnId WorkerExpect -> FnGraph -> UOpNode -> Type
BatchAfterNodeOk wm fg nd =
  case directCall nd of
    Nothing => ()
    Just ct => case SM.lookup ct.callee wm of
      Nothing => ()
      Just _  => ct.kind = TailCall

public export
0 AllocOkNode : Maybe WorkerExpect -> UOpNode -> Type
AllocOkNode Nothing    _  = ()
AllocOkNode (Just exp) nd = NotAllocatesSum exp.sid nd

public export
0 AllocOkNodes : Maybe WorkerExpect -> List UOpNode -> Type
AllocOkNodes Nothing    _  = ()
AllocOkNodes (Just exp) ns = All (NotAllocatesSum exp.sid) ns

public export
0 BatchNoAllocOk : SM.SortedMap FnId WorkerExpect -> FnGraph -> Type
BatchNoAllocOk wm fg = AllocOkNodes (SM.lookup fg.fnId wm) fg.nodes

export
0 batchToNoOtherCallNode : {0 wm : SM.SortedMap FnId WorkerExpect} ->
                           {0 st : DirectTransferStep} ->
                           {0 fg : FnGraph} -> {0 nd : UOpNode} ->
                           SM.lookup st.workerId wm = Just (expectOf st) ->
                           BatchBeforeNodeOk wm fg nd ->
                           NoOtherCallToNode st.workerId st.callerId st.beforeSite fg nd
batchToNoOtherCallNode {wm} {st} {nd} lk h with (directCall nd)
  _ | Nothing = ()
  _ | Just ct with (ct.callee == st.workerId) proof eqB
    _ | False = ()
    _ | True  =
      let 0 eqM : SM.lookup ct.callee wm = Just (expectOf st)
          eqM = trans (cong (\c => SM.lookup c wm) (eqIdTrue ct.callee st.workerId eqB)) lk
      in replace {p = \m => case m of
                              Nothing  => ()
                              Just exp => Either (fg.fnId = exp.workerId, ct.kind = TailCall)
                                                 (fg.fnId = exp.callerId, nd.nodeId = exp.beforeSite, ct.kind = DirectCall)} eqM h

export
0 batchToNoOtherCall : {0 wm : SM.SortedMap FnId WorkerExpect} ->
                       {0 st : DirectTransferStep} ->
                       {0 fns : List FnGraph} ->
                       SM.lookup st.workerId wm = Just (expectOf st) ->
                       All (\fg => All (BatchBeforeNodeOk wm fg) fg.nodes) fns ->
                       All (\fg => All (NoOtherCallToNode st.workerId st.callerId st.beforeSite fg) fg.nodes) fns
batchToNoOtherCall _ [] = []
batchToNoOtherCall lk (x :: xs) = mapAllNodes (batchToNoOtherCallNode lk) x :: batchToNoOtherCall lk xs

export
0 batchToAfterTailNode : {0 wm : SM.SortedMap FnId WorkerExpect} ->
                       {0 st : DirectTransferStep} ->
                       {0 fg : FnGraph} -> {0 nd : UOpNode} ->
                       SM.lookup st.workerId wm = Just (expectOf st) ->
                       BatchAfterNodeOk wm fg nd ->
                       OnlyTailCallToNode st.workerId fg nd
batchToAfterTailNode {wm} {st} {nd} lk h with (directCall nd)
  _ | Nothing = ()
  _ | Just ct with (ct.callee == st.workerId) proof eqB
    _ | False = ()
    _ | True  =
      let 0 eqM : SM.lookup ct.callee wm = Just (expectOf st)
          eqM = trans (cong (\c => SM.lookup c wm) (eqIdTrue ct.callee st.workerId eqB)) lk
      in replace {p = \m => case m of Nothing => (); Just _ => ct.kind = TailCall} eqM h

export
0 batchToAfterTail : {0 wm : SM.SortedMap FnId WorkerExpect} ->
                   {0 st : DirectTransferStep} ->
                   {0 fns : List FnGraph} ->
                   SM.lookup st.workerId wm = Just (expectOf st) ->
                   All (\fg => All (BatchAfterNodeOk wm fg) fg.nodes) fns ->
                   All (\fg => All (OnlyTailCallToNode st.workerId fg) fg.nodes) fns
batchToAfterTail _ [] = []
batchToAfterTail lk (x :: xs) = mapAllNodes (batchToAfterTailNode lk) x :: batchToAfterTail lk xs

export
0 batchToNoFreshAlloc : {0 wm : SM.SortedMap FnId WorkerExpect} ->
                      {0 st : DirectTransferStep} ->
                      {0 wa : FnGraph} -> {0 fns : List FnGraph} ->
                      wa.fnId = st.workerId ->
                      SM.lookup st.workerId wm = Just (expectOf st) ->
                      All (\fg => BatchNoAllocOk wm fg) fns ->
                      Elem wa fns ->
                      NoFreshSumAlloc st.sid wa
batchToNoFreshAlloc {wm} {st} {wa} eqId lk (h :: _) Here =
  let 0 eqM : SM.lookup wa.fnId wm = Just (expectOf st)
      eqM = trans (cong (\f => SM.lookup f wm) eqId) lk
  in replace {p = \m => AllocOkNodes m wa.nodes} eqM h
batchToNoFreshAlloc eqId lk (_ :: hs) (There el) = batchToNoFreshAlloc eqId lk hs el

export
0 notElemFromMap : {0 xs : List FnId} -> {0 x : FnId} -> {0 v : Type} ->
                 {0 m : SM.SortedMap FnId v} -> {0 val : v} ->
                 All (\r => SM.lookup r m = Nothing) xs ->
                 SM.lookup x m = Just val ->
                 Not (Elem x xs)
notElemFromMap (h :: _)  lk Here      = absurd (trans (sym h) lk)
notElemFromMap (_ :: hs) lk (There el) = notElemFromMap hs lk el

-- Positive membership references populated during the single module scan (HQ 17:20 UTC).
public export
record LocatedFn (0 fns : List FnGraph) where
  constructor MkLocatedFn
  fn      : FnGraph
  0 inFns : Elem fn fns

public export
record LocatedSite (0 fns : List FnGraph) (0 kind : CallKind) where
  constructor MkLocatedSite
  owner      : FnGraph
  node       : UOpNode
  callee     : FnId
  0 ownerIn  : Elem owner fns
  0 nodeIn   : Elem node owner.nodes
  0 callEq   : directCall node = Just (MkCallTarget kind callee)

public export
record TransferStepCert (0 before, after : UIRModule)
                        (0 wm : SM.SortedMap FnId WorkerExpect)
                        (0 st : DirectTransferStep) where
  constructor MkTransferStepCert
  0 workerKeyEq    : SM.lookup st.workerId wm = Just (expectOf st)
  0 distinctFns    : Not (st.callerId = st.workerId)
  0 workerBefore   : FnGraph
  0 workerAfter    : FnGraph
  0 callerBefore   : FnGraph
  0 callerAfter    : FnGraph
  0 obsNode        : UOpNode
  0 tailNode       : UOpNode
  0 workerBIn      : Elem workerBefore before.fns
  0 workerBId      : workerBefore.fnId = st.workerId
  0 workerAIn      : Elem workerAfter after.fns
  0 workerAId      : workerAfter.fnId = st.workerId
  0 callerBIn      : Elem callerBefore before.fns
  0 callerBId      : callerBefore.fnId = st.callerId
  0 callerAIn      : Elem callerAfter after.fns
  0 callerAId      : callerAfter.fnId = st.callerId
  0 obsNodeIn      : Elem obsNode callerBefore.nodes
  0 obsSiteEq      : obsNode.nodeId = st.beforeSite
  0 obsCallEq      : directCall obsNode = Just (MkCallTarget DirectCall st.workerId)
  0 tailNodeIn     : Elem tailNode callerAfter.nodes
  0 tailSiteEq     : tailNode.nodeId = st.afterSite
  0 tailCallEq     : directCall tailNode = Just (MkCallTarget TailCall st.workerId)
  0 packedSite     : PackedCallerSite st.callerPrePack st.callerPacked st.beforeSite st.afterSite
  0 callerSpecsEq  : RootParamSpecs callerAfter = RootParamSpecs callerBefore
  0 rootRetFixed   : callerAfter.retTy = callerBefore.retTy
  0 workerOldSum   : workerBefore.retTy = TSum st.sid
  0 workerNewRet   : workerAfter.retTy = callerBefore.retTy
  0 workerNotSum   : (workerAfter.retTy == TSum st.sid) = False

-- Sealed single-pass batch certificate with positive Elem membership in `before`/`after`.
-- Runtime cost: O(|M_before| log T + |M_after| log T + T log T).
export
data DirectTransferBatch : (0 before, after : UIRModule) -> (0 steps : List DirectTransferStep) -> Type where
  MkDirectTransferBatch :
    (0 wm : SM.SortedMap FnId WorkerExpect) ->
    (0 beforeRootsOk : All (\r => SM.lookup r wm = Nothing) (forget before.roots)) ->
    (0 afterRootsOk  : All (\r => SM.lookup r wm = Nothing) (forget after.roots)) ->
    (0 beforeAll     : All (\fg => All (BatchBeforeNodeOk wm fg) fg.nodes) before.fns) ->
    (0 afterAll      : All (\fg => All (BatchAfterNodeOk wm fg) fg.nodes) after.fns) ->
    (0 noAllocAll    : All (\fg => BatchNoAllocOk wm fg) after.fns) ->
    (0 stepCerts     : All (TransferStepCert before after wm) steps) ->
    DirectTransferBatch before after steps

0 getAllElem : {0 p : a -> Type} -> {0 x : a} -> {0 xs : List a} ->
               Elem x xs -> All p xs -> p x
getAllElem Here       (h :: _)  = h
getAllElem (There el) (_ :: hs) = getAllElem el hs

export
0 batchToSoleObserver : {0 before, after : UIRModule} -> {0 steps : List DirectTransferStep} ->
                        {0 st : DirectTransferStep} ->
                        (0 uniqBefore : DistinctFnIds before.fns) ->
                        (0 inSteps : Elem st steps) ->
                        DirectTransferBatch before after steps ->
                        SoleObserver before st.callerId st.workerId st.beforeSite
batchToSoleObserver uniqBefore inSteps (MkDirectTransferBatch _ bRoots _ bAll _ _ certs) =
  let 0 cert = getAllElem inSteps certs
      0 notRoot = notElemFromMap bRoots cert.workerKeyEq
      0 cHit = findUniqueFn before.fns uniqBefore cert.callerBefore cert.callerBIn st.callerId cert.callerBId
      0 wHit = findUniqueFn before.fns uniqBefore cert.workerBefore cert.workerBIn st.workerId cert.workerBId
      0 uniq = batchToNoOtherCall cert.workerKeyEq bAll
  in MkSoleObserver cert.distinctFns notRoot
       (cert.callerBefore ** cert.obsNode ** (cHit, cert.obsNodeIn, cert.obsSiteEq, cert.obsCallEq))
       (cert.workerBefore ** wHit)
       uniq

export
0 batchToTailTransferEdge : {0 before, after : UIRModule} -> {0 steps : List DirectTransferStep} ->
                            {0 st : DirectTransferStep} ->
                            (0 uniqAfter : DistinctFnIds after.fns) ->
                            (0 inSteps : Elem st steps) ->
                            DirectTransferBatch before after steps ->
                            TailTransferEdge after st.callerId st.workerId st.afterSite
batchToTailTransferEdge uniqAfter inSteps (MkDirectTransferBatch _ _ aRoots _ aAll _ certs) =
  let 0 cert = getAllElem inSteps certs
      0 notRoot = notElemFromMap aRoots cert.workerKeyEq
      0 cHit = findUniqueFn after.fns uniqAfter cert.callerAfter cert.callerAIn st.callerId cert.callerAId
      0 wHit = findUniqueFn after.fns uniqAfter cert.workerAfter cert.workerAIn st.workerId cert.workerAId
      0 allTail = batchToAfterTail cert.workerKeyEq aAll
  in MkTailTransferEdge notRoot
       (cert.callerAfter ** cert.tailNode ** (cHit, cert.tailNodeIn, cert.tailSiteEq, cert.tailCallEq))
       (cert.workerAfter ** wHit)
       allTail

decEqCallKind : (a, b : CallKind) -> Dec (a = b)
decEqCallKind DirectCall DirectCall = Yes Refl
decEqCallKind TailCall   TailCall   = Yes Refl
decEqCallKind DirectCall TailCall   = No (\case Refl impossible)
decEqCallKind TailCall   DirectCall = No (\case Refl impossible)

checkRootParamSpecs : (ca, cb : FnGraph) ->
                      Either DirectError (Subset () (\_ => RootParamSpecs ca = RootParamSpecs cb))
checkRootParamSpecs ca cb with (ca.rootArgs) | (cb.rootArgs)
  _ | Just xs | Just ys = case argumentAgreement xs ys of
    EYes eq => Right (Element () (cong Just eq))
    ENo _   => Left (LostResult ca.fnName cb.retTy ca.retTy)
  _ | Nothing | _ = Left (BrokenTransfer (ErrInFunction ca.fnName (ErrMissingRegion ca.root)))
  _ | _ | Nothing = Left (BrokenTransfer (ErrInFunction cb.fnName (ErrMissingRegion cb.root)))

checkAllE : {0 p : a -> Type} ->
            ((x : a) -> Either DirectError (Subset () (\_ => p x))) ->
            (xs : List a) -> Either DirectError (Subset () (\_ => All p xs))
checkAllE _ [] = Right (Element () [])
checkAllE f (x :: xs) = do
  Element () px <- f x
  Element () ps <- checkAllE f xs
  Right (Element () (px :: ps))

buildWorkerMap : List DirectTransferStep -> Either DirectError (SM.SortedMap FnId WorkerExpect)
buildWorkerMap = go SM.empty
  where
    go : SM.SortedMap FnId WorkerExpect -> List DirectTransferStep ->
         Either DirectError (SM.SortedMap FnId WorkerExpect)
    go wm [] = Right wm
    go wm (st :: rest) =
      if isJust (SM.lookup st.workerId wm)
        then Left (LostIncoming st.workerName)
        else go (SM.insert st.workerId (expectOf st) wm) rest

checkNotInWorkerMap : (wm : SM.SortedMap FnId WorkerExpect) -> (rs : List FnId) ->
                      Either DirectError (Subset () (\_ => All (\r => SM.lookup r wm = Nothing) rs))
checkNotInWorkerMap _ [] = Right (Element () [])
checkNotInWorkerMap wm (r :: rs) with (SM.lookup r wm) proof lk
  _ | Just _  = Left (LostWorker ("root#" ++ show r))
  _ | Nothing = do
    Element () rest <- checkNotInWorkerMap wm rs
    Right (Element () (lk :: rest))

insertFirst : Ord k => k -> v -> SM.SortedMap k v -> SM.SortedMap k v
insertFirst k v m = if isJust (SM.lookup k m) then m else SM.insert k v m

checkBeforeNode : {0 allFns : List FnGraph} ->
                  (wm : SM.SortedMap FnId WorkerExpect) -> (fg : FnGraph) ->
                  (0 ownerIn : Elem fg allFns) ->
                  (obs : SM.SortedMap FnId (LocatedSite allFns DirectCall)) ->
                  (nd : UOpNode) -> (0 ndIn : Elem nd fg.nodes) ->
                  Either DirectError (SM.SortedMap FnId (LocatedSite allFns DirectCall),
                    Subset () (\_ => BatchBeforeNodeOk wm fg nd))
checkBeforeNode wm fg ownerIn obs nd ndIn with (directCall nd) proof dc
  _ | Nothing = Right (obs, Element () ())
  _ | Just ct with (SM.lookup ct.callee wm)
    _ | Nothing  = Right (obs, Element () ())
    _ | Just exp = case (decEq fg.fnId exp.workerId, decEqCallKind ct.kind TailCall) of
      (Yes eqSelf, Yes eqTail) => Right (obs, Element () (Left (eqSelf, eqTail)))
      _ => case (decEq fg.fnId exp.callerId, decEq nd.nodeId exp.beforeSite, decEqCallKind ct.kind DirectCall) of
        (Yes eqC, Yes eqS, Yes eqK) =>
          let 0 callEq : directCall nd = Just (MkCallTarget DirectCall ct.callee)
              callEq = case ct of MkCallTarget _ _ => rewrite dc in rewrite eqK in Refl
          in Right (insertFirst ct.callee (MkLocatedSite fg nd ct.callee ownerIn ndIn callEq) obs,
                    Element () (Right (eqC, eqS, eqK)))
        _ => Left (LostIncoming fg.fnName)

checkBeforeFnNodes : {0 allFns : List FnGraph} ->
                     (wm : SM.SortedMap FnId WorkerExpect) -> (fg : FnGraph) ->
                     (0 ownerIn : Elem fg allFns) ->
                     (obs : SM.SortedMap FnId (LocatedSite allFns DirectCall)) ->
                     (ns : List UOpNode) ->
                     (0 liftNd : {0 x : UOpNode} -> Elem x ns -> Elem x fg.nodes) ->
                     Either DirectError (SM.SortedMap FnId (LocatedSite allFns DirectCall),
                       Subset () (\_ => All (BatchBeforeNodeOk wm fg) ns))
checkBeforeFnNodes _ _ _ obs [] _ = Right (obs, Element () [])
checkBeforeFnNodes wm fg ownerIn obs (nd :: ns) liftNd = do
  (obs1, Element () p) <- checkBeforeNode wm fg ownerIn obs nd (liftNd Here)
  (obs2, Element () ps) <- checkBeforeFnNodes wm fg ownerIn obs1 ns (\el => liftNd (There el))
  Right (obs2, Element () (p :: ps))

scanBeforePass : {0 allFns : List FnGraph} ->
                 (wm : SM.SortedMap FnId WorkerExpect) ->
                 (bFns : SM.SortedMap FnId (LocatedFn allFns)) ->
                 (obs : SM.SortedMap FnId (LocatedSite allFns DirectCall)) ->
                 (fns : List FnGraph) ->
                 (0 liftFn : {0 x : FnGraph} -> Elem x fns -> Elem x allFns) ->
                 Either DirectError (SM.SortedMap FnId (LocatedFn allFns),
                   SM.SortedMap FnId (LocatedSite allFns DirectCall),
                   Subset () (\_ => All (\fg => All (BatchBeforeNodeOk wm fg) fg.nodes) fns))
scanBeforePass _ bFns obs [] _ = Right (bFns, obs, Element () [])
scanBeforePass wm bFns obs (fg :: fns) liftFn = do
  let 0 fgIn = liftFn Here
      bFns1 = if isJust (SM.lookup fg.fnId wm) then insertFirst fg.fnId (MkLocatedFn fg fgIn) bFns else bFns
  (obs1, Element () p) <- checkBeforeFnNodes wm fg fgIn obs fg.nodes id
  (bFns2, obs2, Element () ps) <- scanBeforePass wm bFns1 obs1 fns (\el => liftFn (There el))
  Right (bFns2, obs2, Element () (p :: ps))

checkNotAllocNode : (sid : Nat) -> (fnName : String) -> (nd : UOpNode) ->
                    Either DirectError (Subset () (\_ => NotAllocatesSum sid nd))
checkNotAllocNode sid fnName nd with (nodeAllocatesSum sid nd.instr)
  _ | False = Right (Element () Refl)
  _ | True  = Left (RebuiltSum fnName sid)

checkAllocOpt : (mExp : Maybe WorkerExpect) -> (fnName : String) -> (nd : UOpNode) ->
                Either DirectError (Subset () (\_ => AllocOkNode mExp nd))
checkAllocOpt Nothing    _      _  = Right (Element () ())
checkAllocOpt (Just exp) fnName nd = checkNotAllocNode exp.sid fnName nd

checkAfterNode : {0 allFns : List FnGraph} ->
                 (wm : SM.SortedMap FnId WorkerExpect) -> (fg : FnGraph) ->
                 (0 ownerIn : Elem fg allFns) ->
                 (mExp : Maybe WorkerExpect) ->
                 (tails : SM.SortedMap FnId (LocatedSite allFns TailCall)) ->
                 (nd : UOpNode) -> (0 ndIn : Elem nd fg.nodes) ->
                 Either DirectError (SM.SortedMap FnId (LocatedSite allFns TailCall),
                   Subset () (\_ => (BatchAfterNodeOk wm fg nd, AllocOkNode mExp nd)))
checkAfterNode wm fg ownerIn mExp tails nd ndIn = do
  Element () aOk <- checkAllocOpt mExp fg.fnName nd
  checkCall tails aOk
  where
    checkCall : (tails : SM.SortedMap FnId (LocatedSite allFns TailCall)) ->
                (0 aOk : AllocOkNode mExp nd) ->
                Either DirectError (SM.SortedMap FnId (LocatedSite allFns TailCall),
                  Subset () (\_ => (BatchAfterNodeOk wm fg nd, AllocOkNode mExp nd)))
    checkCall ts aOk with (directCall nd) proof dc
      _ | Nothing = Right (ts, Element () ((), aOk))
      _ | Just ct with (SM.lookup ct.callee wm)
        _ | Nothing  = Right (ts, Element () ((), aOk))
        _ | Just exp = case decEqCallKind ct.kind TailCall of
          No _ => Left (LostTail fg.fnName (show ct.callee))
          Yes eqK =>
            let ts1 = if fg.fnId == exp.callerId && nd.nodeId == exp.afterSite
                        then let 0 callEq : directCall nd = Just (MkCallTarget TailCall ct.callee)
                                 callEq = case ct of MkCallTarget _ _ => rewrite dc in rewrite eqK in Refl
                             in insertFirst ct.callee (MkLocatedSite fg nd ct.callee ownerIn ndIn callEq) ts
                        else ts
            in Right (ts1, Element () (eqK, aOk))

checkAfterFnNodes : {0 allFns : List FnGraph} ->
                    (wm : SM.SortedMap FnId WorkerExpect) -> (fg : FnGraph) ->
                    (0 ownerIn : Elem fg allFns) ->
                    (mExp : Maybe WorkerExpect) ->
                    (tails : SM.SortedMap FnId (LocatedSite allFns TailCall)) ->
                    (ns : List UOpNode) ->
                    (0 liftNd : {0 x : UOpNode} -> Elem x ns -> Elem x fg.nodes) ->
                    Either DirectError (SM.SortedMap FnId (LocatedSite allFns TailCall),
                      Subset () (\_ => (All (BatchAfterNodeOk wm fg) ns, AllocOkNodes mExp ns)))
checkAfterFnNodes _  _  _       Nothing    tails [] _ = Right (tails, Element () ([], ()))
checkAfterFnNodes _  _  _       (Just _)   tails [] _ = Right (tails, Element () ([], []))
checkAfterFnNodes wm fg ownerIn Nothing    tails (nd :: ns) liftNd = do
  (tails1, Element () (pCall, _)) <- checkAfterNode wm fg ownerIn Nothing tails nd (liftNd Here)
  (tails2, Element () (psCall, _)) <- checkAfterFnNodes wm fg ownerIn Nothing tails1 ns (\el => liftNd (There el))
  Right (tails2, Element () (pCall :: psCall, ()))
checkAfterFnNodes wm fg ownerIn (Just exp) tails (nd :: ns) liftNd = do
  (tails1, Element () (pCall, pAlloc)) <- checkAfterNode wm fg ownerIn (Just exp) tails nd (liftNd Here)
  (tails2, Element () (psCall, psAlloc)) <- checkAfterFnNodes wm fg ownerIn (Just exp) tails1 ns (\el => liftNd (There el))
  Right (tails2, Element () (pCall :: psCall, pAlloc :: psAlloc))

scanAfterPass : {0 allFns : List FnGraph} ->
                (wm : SM.SortedMap FnId WorkerExpect) ->
                (aFns : SM.SortedMap FnId (LocatedFn allFns)) ->
                (tails : SM.SortedMap FnId (LocatedSite allFns TailCall)) ->
                (fns : List FnGraph) ->
                (0 liftFn : {0 x : FnGraph} -> Elem x fns -> Elem x allFns) ->
                Either DirectError (SM.SortedMap FnId (LocatedFn allFns),
                  SM.SortedMap FnId (LocatedSite allFns TailCall),
                  Subset () (\_ => (All (\fg => All (BatchAfterNodeOk wm fg) fg.nodes) fns,
                                    All (\fg => BatchNoAllocOk wm fg) fns)))
scanAfterPass _ aFns tails [] _ = Right (aFns, tails, Element () ([], []))
scanAfterPass wm aFns tails (fg :: fns) liftFn = do
  let 0 fgIn = liftFn Here
      mExp = SM.lookup fg.fnId wm
      aFns1 = if isJust mExp then insertFirst fg.fnId (MkLocatedFn fg fgIn) aFns else aFns
  (tails1, Element () (pCall, pAlloc)) <- checkAfterFnNodes wm fg fgIn mExp tails fg.nodes id
  (aFns2, tails2, Element () (psCall, psAlloc)) <- scanAfterPass wm aFns1 tails1 fns (\el => liftFn (There el))
  Right (aFns2, tails2, Element () (pCall :: psCall, pAlloc :: psAlloc))

lookupMapChecked : (k : FnId) -> (m : SM.SortedMap FnId a) -> DirectError ->
                   Either DirectError (v : a ** SM.lookup k m = Just v)
lookupMapChecked k m err with (SM.lookup k m) proof lk
  _ | Nothing = Left err
  _ | Just v  = Right (v ** lk)

checkIdEq : (got, want : FnId) -> DirectError -> Either DirectError (Subset () (\_ => got = want))
checkIdEq got want err = case decEq got want of
  Yes eq => Right (Element () eq)
  No _   => Left err

checkStepCert : {0 before, after : UIRModule} ->
                (wm : SM.SortedMap FnId WorkerExpect) ->
                (bFns : SM.SortedMap FnId (LocatedFn before.fns)) ->
                (aFns : SM.SortedMap FnId (LocatedFn after.fns)) ->
                (obs : SM.SortedMap FnId (LocatedSite before.fns DirectCall)) ->
                (tails : SM.SortedMap FnId (LocatedSite after.fns TailCall)) ->
                (st : DirectTransferStep) ->
                Either DirectError (Subset () (\_ => TransferStepCert before after wm st))
checkStepCert wm bFns aFns obs tails st = do
  (gotExp ** expLk) <- lookupMapChecked st.workerId wm (LostWorker st.workerName)
  Yes expEq <- pure (decEqWorkerExpect gotExp (expectOf st))
    | No _ => Left (LostIncoming st.workerName)
  No distinct <- pure (decEq st.callerId st.workerId)
    | Yes _ => Left (LostIncoming (st.callerName ++ " == " ++ st.workerName))
  (wbLoc ** _) <- lookupMapChecked st.workerId bFns (LostWorker st.workerName)
  (waLoc ** _) <- lookupMapChecked st.workerId aFns (LostWorker st.workerName)
  (obsLoc ** _) <- lookupMapChecked st.workerId obs (LostIncoming st.callerName)
  (tailLoc ** _) <- lookupMapChecked st.workerId tails (LostTail st.callerName st.workerName)
  Element () wbId <- checkIdEq wbLoc.fn.fnId st.workerId (LostWorker st.workerName)
  Element () waId <- checkIdEq waLoc.fn.fnId st.workerId (LostWorker st.workerName)
  Element () cbId <- checkIdEq obsLoc.owner.fnId st.callerId (LostIncoming st.callerName)
  Element () caId <- checkIdEq tailLoc.owner.fnId st.callerId (LostTail st.callerName st.workerName)
  Yes obsSiteEq <- pure (decEq obsLoc.node.nodeId st.beforeSite)
    | No _ => Left (LostIncoming st.callerName)
  Yes obsCalleeEq <- pure (decEq obsLoc.callee st.workerId)
    | No _ => Left (LostIncoming st.callerName)
  Yes tailSiteEq <- pure (decEq tailLoc.node.nodeId st.afterSite)
    | No _ => Left (LostTail st.callerName st.workerName)
  Yes tailCalleeEq <- pure (decEq tailLoc.callee st.workerId)
    | No _ => Left (LostTail st.callerName st.workerName)
  Element () specsEq <- checkRootParamSpecs tailLoc.owner obsLoc.owner
  Yes rootRetEq <- pure (decEqTy tailLoc.owner.retTy obsLoc.owner.retTy)
    | No _ => Left (LostResult st.callerName obsLoc.owner.retTy tailLoc.owner.retTy)
  Yes wOldSum <- pure (decEqTy wbLoc.fn.retTy (TSum st.sid))
    | No _ => Left (LostResult st.workerName (TSum st.sid) wbLoc.fn.retTy)
  Yes wNewRet <- pure (decEqTy waLoc.fn.retTy obsLoc.owner.retTy)
    | No _ => Left (LostResult st.workerName obsLoc.owner.retTy waLoc.fn.retTy)
  let wNotSumOk : Either DirectError (Subset () (\_ => (waLoc.fn.retTy == TSum st.sid) = False))
      wNotSumOk with (waLoc.fn.retTy == TSum st.sid)
        _ | False = Right (Element () Refl)
        _ | True  = Left (RebuiltSum st.workerName st.sid)
  Element () wNotSum <- wNotSumOk
  Right (Element () (MkTransferStepCert
    (rewrite expLk in cong Just expEq) distinct
    wbLoc.fn waLoc.fn obsLoc.owner tailLoc.owner obsLoc.node tailLoc.node
    wbLoc.inFns wbId waLoc.inFns waId obsLoc.ownerIn cbId tailLoc.ownerIn caId
    obsLoc.nodeIn obsSiteEq (rewrite obsCalleeEq in obsLoc.callEq)
    tailLoc.nodeIn tailSiteEq (rewrite tailCalleeEq in tailLoc.callEq)
    st.packedSite specsEq rootRetEq wOldSum wNewRet wNotSum))

export
certifyDirectTransfers : (before, after : UIRModule) -> (steps : List DirectTransferStep) ->
                         Either DirectError (Subset () (\_ => DirectTransferBatch before after steps))
certifyDirectTransfers before after steps = do
  wm <- buildWorkerMap steps
  Element () bRootsOk <- checkNotInWorkerMap wm (forget before.roots)
  Element () aRootsOk <- checkNotInWorkerMap wm (forget after.roots)
  (bFns, obs, Element () bAll) <- scanBeforePass wm SM.empty SM.empty before.fns id
  (aFns, tails, Element () (aAll, noAllocAll)) <- scanAfterPass wm SM.empty SM.empty after.fns id
  Element () certs <- checkAllE (checkStepCert wm bFns aFns obs tails) steps
  Right (Element () (MkDirectTransferBatch wm bRootsOk aRootsOk bAll aAll noAllocAll certs))

routes calls = do
  Just fs <- pure (synthesizeFolds calls)
    | Nothing => map (map (\(out, laws, steps) => MkRoutePlan out laws Nothing steps)) (routeDirect (originalCalls calls))
  let next = observeCalls fs.afterMod
  routed <- routeDirect next
  let (out, transfers, steps) = fromMaybe (next, SM.empty, []) routed
      laws = foldl (\acc, (f, ty, form) => SM.insert f.fnId (f.fnName, ObserveAs ty form) acc) transfers fs.observed
  pure (Just (MkRoutePlan out laws (Just fs) steps))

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
        baseMod = maybe (demandProgram (originalCalls calls)) (.afterMod) plan.foldSynth
    _ <- mapFst BrokenTransfer (checkLinked PhPostArrays imports outMod)
    Element () _batch <- certifyDirectTransfers baseMod outMod plan.transfers
    -- HQ 17:17 UTC: awaiting @A1 LegalEntry-generalized step law (for FnModLaw),
    -- @A5 tied FoldSynthesis before/after partition, and @A5 unified single
    -- ModuleStep/CoupledStep commit boundary (no fake FnModLaw or unchanged pass-through).
    Left (LostTail "direct-results" "awaiting HQ 17:17 A1 LegalEntry step law + A5 tied FoldSynthesis & unified commit")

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
