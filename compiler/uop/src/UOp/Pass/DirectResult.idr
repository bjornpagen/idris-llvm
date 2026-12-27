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

||| Coupled direct-result transfer record capturing runtime IDs/names and erased
||| exit, branch, capture, parameter, and packing-witness facts without copying
||| per-transfer `FnGraph`s or full-function rename maps (HQ 16:46 / 17:00 / 17:06 UTC).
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
  0 packRelocate   : UOpId -> Maybe UOpId
  0 sitePackedOk   : packRelocate beforeSite = Just afterSite

-- The only outputs of a successful plan are a tail transfer and the
-- worker's branch bodies. The intermediate result has no value slot.
lower : FnGraph -> Transfer -> Either DirectError (FnGraph, FnGraph, DirectTransferStep)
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
        MkDirectTransferStep
          origCaller.fnId g.fnId origCaller.fnName g.fnName tr.worker.sid tr.site.nodeId tr.site.nodeId
          tr.worker.exits tr.branches tr.captures (SM.toList stable) args params tr.literals
          Just Refl)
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
  foldMid     : Maybe UIRModule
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

checkSitePacked : (beforeId, afterId : UOpId) -> (ren : SM.SortedMap UOpId UOpId) -> String -> String ->
                  Either DirectError (Subset () (\_ => SM.lookup beforeId ren = Just afterId))
checkSitePacked beforeId afterId ren cName wName with (SM.lookup beforeId ren) proof lk
  _ | Nothing  = Left (LostTail cName wName)
  _ | Just got = case decEq got afterId of
    Yes eq => Right (Element () (rewrite lk in cong Just eq))
    No _   => Left (LostTail cName wName)

buildLocalMapST : STIdTable UOpId s Nat -> String ->
                  List DirectTransferStep ->
                  ST s (Either DirectError (SM.SortedMap UOpId UOpId, List (DirectTransferStep, UOpId)))
buildLocalMapST ranks callerName = go SM.empty []
  where
    go : SM.SortedMap UOpId UOpId -> List (DirectTransferStep, UOpId) ->
         List DirectTransferStep ->
         ST s (Either DirectError (SM.SortedMap UOpId UOpId, List (DirectTransferStep, UOpId)))
    go m acc [] = pure (Right (m, acc))
    go m acc (st :: rest) = do
      Just afterId <- relocate ranks st.beforeSite
        | Nothing => pure (Left (LostTail callerName st.workerName))
      go (SM.insert st.beforeSite afterId m) ((st, afterId) :: acc) rest

bindLocalProofs : (localMap : SM.SortedMap UOpId UOpId) ->
                  List (DirectTransferStep, UOpId) ->
                  List DirectTransferStep ->
                  Either DirectError (List DirectTransferStep)
bindLocalProofs _ [] acc = Right acc
bindLocalProofs localMap ((st, afterId) :: rest) acc = do
  Element () ok <- checkSitePacked st.beforeSite afterId localMap st.callerName st.workerName
  let st' = { afterSite := afterId
            , packRelocate := \u => SM.lookup u localMap
            , sitePackedOk := ok } st
  bindLocalProofs localMap rest (st' :: acc)

-- Pack the caller once and relocate only THIS caller's local steps using
-- `ns.ranks`, keeping only the caller's actual site map (HQ 17:00 / 17:06 UTC).
-- Returns `(packedCaller, revSyncedLocal)` so `process` appends with `reverseOnto`.
packCallerWithLocalSteps : FnGraph -> List DirectTransferStep ->
                           Either DirectError (FnGraph, List DirectTransferStep)
packCallerWithLocalSteps preNorm localSteps = runST (\s => do
  let ds = definitionsOf preNorm
  ifST (isDense preNorm)
    (pure (Right (preNorm, reverse localSteps)))
    (do ns <- rankLive {s} defId ds (idExtent defId ds emptyBound) (\_ => pure True)
        rs <- rankLive (.rgnId) preNorm.regions (idExtent (.rgnId) preNorm.regions emptyBound) (\_ => pure True)
        Right packed <- packGraphST preNorm ns rs pure
          | Left err => pure (Left (BrokenTransfer err))
        Right (localMap, pairs) <- buildLocalMapST ns.ranks preNorm.fnName localSteps
          | Left err => pure (Left err)
        pure (map (\synced => (packed, reverse synced)) (bindLocalProofs localMap pairs []))))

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
0 BatchNoAllocOk : SM.SortedMap FnId WorkerExpect -> FnGraph -> Type
BatchNoAllocOk wm fg =
  case SM.lookup fg.fnId wm of
    Nothing  => ()
    Just exp => NoFreshSumAlloc exp.sid fg

export
0 batchToStrictSoleNode : {0 wm : SM.SortedMap FnId WorkerExpect} ->
                        {0 st : DirectTransferStep} ->
                        {0 fg : FnGraph} -> {0 nd : UOpNode} ->
                        SM.lookup st.workerId wm = Just (expectOf st) ->
                        BatchBeforeNodeOk wm fg nd ->
                        StrictSoleCall st.workerId st.callerId st.beforeSite fg nd
batchToStrictSoleNode {wm} {st} {nd} lk h with (directCall nd)
  _ | Nothing = ()
  _ | Just ct with (ct.callee == st.workerId) proof eqB
    _ | False = ()
    _ | True  = rewrite eqIdTrue ct.callee st.workerId eqB in rewrite lk in h

export
0 batchToStrictSole : {0 wm : SM.SortedMap FnId WorkerExpect} ->
                    {0 st : DirectTransferStep} ->
                    {0 fns : List FnGraph} ->
                    SM.lookup st.workerId wm = Just (expectOf st) ->
                    All (\fg => All (BatchBeforeNodeOk wm fg) fg.nodes) fns ->
                    All (\fg => All (StrictSoleCall st.workerId st.callerId st.beforeSite fg) fg.nodes) fns
batchToStrictSole _ [] = []
batchToStrictSole lk (x :: xs) = mapAllNodes (batchToStrictSoleNode lk) x :: batchToStrictSole lk xs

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
    _ | True  = rewrite eqIdTrue ct.callee st.workerId eqB in rewrite lk in h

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
batchToNoFreshAlloc eqId lk (h :: _)  Here      = rewrite sym eqId in rewrite lk in h
batchToNoFreshAlloc eqId lk (_ :: hs) (There el) = batchToNoFreshAlloc eqId lk hs el

export
0 notElemFromMap : {0 xs : List FnId} -> {0 x : FnId} -> {0 v : Type} ->
                 {0 m : SM.SortedMap FnId v} -> {0 val : v} ->
                 All (\r => SM.lookup r m = Nothing) xs ->
                 SM.lookup x m = Just val ->
                 Not (Elem x xs)
notElemFromMap (h :: _)  lk Here      = absurd (trans (sym h) lk)
notElemFromMap (_ :: hs) lk (There el) = notElemFromMap hs lk el

public export
record TransferStepCert (0 wm : SM.SortedMap FnId WorkerExpect)
                        (0 beforeFns, afterFns : SM.SortedMap FnId FnGraph)
                        (0 obsSites, tailSites : SM.SortedMap FnId UOpNode)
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
  0 workerBFound   : SM.lookup st.workerId beforeFns = Just workerBefore
  0 workerAFound   : SM.lookup st.workerId afterFns  = Just workerAfter
  0 callerBFound   : SM.lookup st.callerId beforeFns = Just callerBefore
  0 callerAFound   : SM.lookup st.callerId afterFns  = Just callerAfter
  0 obsFound       : SM.lookup st.workerId obsSites  = Just obsNode
  0 tailFound      : SM.lookup st.workerId tailSites = Just tailNode
  0 obsSiteEq      : obsNode.nodeId = st.beforeSite
  0 obsCallEq      : directCall obsNode = Just (MkCallTarget DirectCall st.workerId)
  0 tailSiteEq     : tailNode.nodeId = st.afterSite
  0 tailCallEq     : directCall tailNode = Just (MkCallTarget TailCall st.workerId)
  0 sitePackedOk   : st.packRelocate st.beforeSite = Just st.afterSite
  0 callerParamsEq : callerAfter.params = callerBefore.params
  0 rootRetFixed   : callerAfter.retTy = callerBefore.retTy
  0 workerOldSum   : workerBefore.retTy = TSum st.sid
  0 workerNewRet   : workerAfter.retTy = callerBefore.retTy
  0 workerNotSum   : (workerAfter.retTy == TSum st.sid) = False

-- Sealed single-pass batch certificate for all direct transfers in one route step.
-- Runtime cost: O(|M_before| log T + |M_after| log T + T log T).
export
data DirectTransferBatch : (0 before, after : UIRModule) -> (0 steps : List DirectTransferStep) -> Type where
  MkDirectTransferBatch :
    (0 wm : SM.SortedMap FnId WorkerExpect) ->
    (0 beforeFns : SM.SortedMap FnId FnGraph) ->
    (0 afterFns  : SM.SortedMap FnId FnGraph) ->
    (0 obsSites  : SM.SortedMap FnId UOpNode) ->
    (0 tailSites : SM.SortedMap FnId UOpNode) ->
    (0 beforeRootsOk : All (\r => SM.lookup r wm = Nothing) (forget before.roots)) ->
    (0 afterRootsOk  : All (\r => SM.lookup r wm = Nothing) (forget after.roots)) ->
    (0 beforeAll     : All (\fg => All (BatchBeforeNodeOk wm fg) fg.nodes) before.fns) ->
    (0 afterAll      : All (\fg => All (BatchAfterNodeOk wm fg) fg.nodes) after.fns) ->
    (0 noAllocAll    : All (\fg => BatchNoAllocOk wm fg) after.fns) ->
    (0 stepCerts     : All (TransferStepCert wm beforeFns afterFns obsSites tailSites) steps) ->
    DirectTransferBatch before after steps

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

buildWorkerMap : List DirectTransferStep ->
                 Either DirectError (SM.SortedMap FnId WorkerExpect, SS.SortedSet FnId)
buildWorkerMap = go SM.empty SS.empty
  where
    go : SM.SortedMap FnId WorkerExpect -> SS.SortedSet FnId -> List DirectTransferStep ->
         Either DirectError (SM.SortedMap FnId WorkerExpect, SS.SortedSet FnId)
    go wm seen [] = Right (wm, seen)
    go wm seen (st :: rest) =
      if isJust (SM.lookup st.workerId wm)
        then Left (LostIncoming st.workerName)
        else go (SM.insert st.workerId (expectOf st) wm)
                (SS.insert st.callerId (SS.insert st.workerId seen))
                rest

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

checkBeforeNode : (wm : SM.SortedMap FnId WorkerExpect) -> (fg : FnGraph) ->
                  (obs : SM.SortedMap FnId UOpNode) -> (nd : UOpNode) ->
                  Either DirectError (SM.SortedMap FnId UOpNode, Subset () (\_ => BatchBeforeNodeOk wm fg nd))
checkBeforeNode wm fg obs nd with (directCall nd)
  _ | Nothing = Right (obs, Element () ())
  _ | Just ct with (SM.lookup ct.callee wm)
    _ | Nothing  = Right (obs, Element () ())
    _ | Just exp = case (decEq fg.fnId exp.workerId, decEqCallKind ct.kind TailCall) of
      (Yes eqSelf, Yes eqTail) => Right (obs, Element () (Left (eqSelf, eqTail)))
      _ => case (decEq fg.fnId exp.callerId, decEq nd.nodeId exp.beforeSite, decEqCallKind ct.kind DirectCall) of
        (Yes eqC, Yes eqS, Yes eqK) =>
          Right (insertFirst ct.callee nd obs, Element () (Right (eqC, eqS, eqK)))
        _ => Left (LostIncoming fg.fnName)

checkBeforeFnNodes : (wm : SM.SortedMap FnId WorkerExpect) -> (fg : FnGraph) ->
                     (obs : SM.SortedMap FnId UOpNode) -> (ns : List UOpNode) ->
                     Either DirectError (SM.SortedMap FnId UOpNode,
                       Subset () (\_ => All (BatchBeforeNodeOk wm fg) ns))
checkBeforeFnNodes _ _ obs [] = Right (obs, Element () [])
checkBeforeFnNodes wm fg obs (nd :: ns) = do
  (obs1, Element () p) <- checkBeforeNode wm fg obs nd
  (obs2, Element () ps) <- checkBeforeFnNodes wm fg obs1 ns
  Right (obs2, Element () (p :: ps))

scanBeforePass : (wm : SM.SortedMap FnId WorkerExpect) -> (interesting : SS.SortedSet FnId) ->
                 (bFns : SM.SortedMap FnId FnGraph) -> (obs : SM.SortedMap FnId UOpNode) ->
                 (fns : List FnGraph) ->
                 Either DirectError (SM.SortedMap FnId FnGraph, SM.SortedMap FnId UOpNode,
                   Subset () (\_ => All (\fg => All (BatchBeforeNodeOk wm fg) fg.nodes) fns))
scanBeforePass _ _ bFns obs [] = Right (bFns, obs, Element () [])
scanBeforePass wm interesting bFns obs (fg :: fns) = do
  let bFns1 = if SS.contains fg.fnId interesting then insertFirst fg.fnId fg bFns else bFns
  (obs1, Element () p) <- checkBeforeFnNodes wm fg obs fg.nodes
  (bFns2, obs2, Element () ps) <- scanBeforePass wm interesting bFns1 obs1 fns
  Right (bFns2, obs2, Element () (p :: ps))

checkAfterNode : (wm : SM.SortedMap FnId WorkerExpect) -> (fg : FnGraph) ->
                 (mExp : Maybe WorkerExpect) ->
                 (tails : SM.SortedMap FnId UOpNode) -> (nd : UOpNode) ->
                 Either DirectError (SM.SortedMap FnId UOpNode,
                   Subset () (\_ => (BatchAfterNodeOk wm fg nd,
                                     maybe () (\exp => NotAllocatesSum exp.sid nd) mExp)))
checkAfterNode wm fg mExp tails nd = do
  let allocOk : Either DirectError (Subset () (\_ => maybe () (\exp => NotAllocatesSum exp.sid nd) mExp))
      allocOk = case mExp of
        Nothing  => Right (Element () ())
        Just exp => case nodeAllocatesSum exp.sid nd.instr of
          False => Right (Element () Refl)
          True  => Left (RebuiltSum fg.fnName exp.sid)
  Element () aOk <- allocOk
  checkCall tails aOk
  where
    checkCall : (tails : SM.SortedMap FnId UOpNode) ->
                (0 aOk : maybe () (\exp => NotAllocatesSum exp.sid nd) mExp) ->
                Either DirectError (SM.SortedMap FnId UOpNode,
                  Subset () (\_ => (BatchAfterNodeOk wm fg nd,
                                    maybe () (\exp => NotAllocatesSum exp.sid nd) mExp)))
    checkCall ts aOk with (directCall nd)
      _ | Nothing = Right (ts, Element () ((), aOk))
      _ | Just ct with (SM.lookup ct.callee wm)
        _ | Nothing  = Right (ts, Element () ((), aOk))
        _ | Just exp = case decEqCallKind ct.kind TailCall of
          No _ => Left (LostTail fg.fnName (show ct.callee))
          Yes eqK =>
            let ts1 = if fg.fnId == exp.callerId && nd.nodeId == exp.afterSite
                        then insertFirst ct.callee nd ts
                        else ts
            in Right (ts1, Element () (eqK, aOk))

checkAfterFnNodes : (wm : SM.SortedMap FnId WorkerExpect) -> (fg : FnGraph) ->
                    (mExp : Maybe WorkerExpect) ->
                    (tails : SM.SortedMap FnId UOpNode) -> (ns : List UOpNode) ->
                    Either DirectError (SM.SortedMap FnId UOpNode,
                      Subset () (\_ => (All (BatchAfterNodeOk wm fg) ns,
                                        maybe () (\exp => All (NotAllocatesSum exp.sid) ns) mExp)))
checkAfterFnNodes _ _ mExp tails [] =
  Right (tails, Element () ([], case mExp of Nothing => (); Just _ => []))
checkAfterFnNodes wm fg mExp tails (nd :: ns) = do
  (tails1, Element () (pCall, pAlloc)) <- checkAfterNode wm fg mExp tails nd
  (tails2, Element () (psCall, psAlloc)) <- checkAfterFnNodes wm fg mExp tails1 ns
  Right (tails2, Element () (pCall :: psCall, case mExp of Nothing => (); Just _ => pAlloc :: psAlloc))

scanAfterPass : (wm : SM.SortedMap FnId WorkerExpect) -> (interesting : SS.SortedSet FnId) ->
                (aFns : SM.SortedMap FnId FnGraph) -> (tails : SM.SortedMap FnId UOpNode) ->
                (fns : List FnGraph) ->
                Either DirectError (SM.SortedMap FnId FnGraph, SM.SortedMap FnId UOpNode,
                  Subset () (\_ => (All (\fg => All (BatchAfterNodeOk wm fg) fg.nodes) fns,
                                    All (\fg => BatchNoAllocOk wm fg) fns)))
scanAfterPass _ _ aFns tails [] = Right (aFns, tails, Element () ([], []))
scanAfterPass wm interesting aFns tails (fg :: fns) = do
  let aFns1 = if SS.contains fg.fnId interesting then insertFirst fg.fnId fg aFns else aFns
      mExp = SM.lookup fg.fnId wm
  (tails1, Element () (pCall, pAlloc)) <- checkAfterFnNodes wm fg mExp tails fg.nodes
  (aFns2, tails2, Element () (psCall, psAlloc)) <- scanAfterPass wm interesting aFns1 tails1 fns
  Right (aFns2, tails2, Element () (pCall :: psCall, pAlloc :: psAlloc))

lookupMapChecked : (k : FnId) -> (m : SM.SortedMap FnId a) -> DirectError ->
                   Either DirectError (v : a ** SM.lookup k m = Just v)
lookupMapChecked k m err with (SM.lookup k m) proof lk
  _ | Nothing = Left err
  _ | Just v  = Right (v ** lk)

checkCallNodeExact : (kind : CallKind) -> (siteId : UOpId) -> (workerId : FnId) -> (nd : UOpNode) ->
                     DirectError ->
                     Either DirectError (Subset () (\_ => (nd.nodeId = siteId,
                                                           directCall nd = Just (MkCallTarget kind workerId))))
checkCallNodeExact kind siteId workerId nd err with (directCall nd) proof dc
  _ | Just (MkCallTarget k target) =
    case (decEq nd.nodeId siteId, decEqCallKind k kind, decEq target workerId) of
      (Yes eqS, Yes eqK, Yes eqT) =>
        Right (Element () (eqS, rewrite dc in rewrite eqK in rewrite eqT in Refl))
      _ => Left err
  _ | Nothing = Left err

checkStepCert : (wm : SM.SortedMap FnId WorkerExpect) ->
                (bFns, aFns : SM.SortedMap FnId FnGraph) ->
                (obs, tails : SM.SortedMap FnId UOpNode) ->
                (st : DirectTransferStep) ->
                Either DirectError (Subset () (\_ => TransferStepCert wm bFns aFns obs tails st))
checkStepCert wm bFns aFns obs tails st = do
  (gotExp ** expLk) <- lookupMapChecked st.workerId wm (LostWorker st.workerName)
  Yes expEq <- pure (decEqWorkerExpect gotExp (expectOf st))
    | No _ => Left (LostIncoming st.workerName)
  No distinct <- pure (decEq st.callerId st.workerId)
    | Yes _ => Left (LostIncoming (st.callerName ++ " == " ++ st.workerName))
  (wb ** wbLk) <- lookupMapChecked st.workerId bFns (LostWorker st.workerName)
  (wa ** waLk) <- lookupMapChecked st.workerId aFns (LostWorker st.workerName)
  (cb ** cbLk) <- lookupMapChecked st.callerId bFns (LostIncoming st.callerName)
  (ca ** caLk) <- lookupMapChecked st.callerId aFns (LostIncoming st.callerName)
  (obsNd ** obsLk) <- lookupMapChecked st.workerId obs (LostIncoming st.callerName)
  (tailNd ** tailLk) <- lookupMapChecked st.workerId tails (LostTail st.callerName st.workerName)
  Element () (obsSiteEq, obsCallEq) <- checkCallNodeExact DirectCall st.beforeSite st.workerId obsNd (LostIncoming st.callerName)
  Element () (tailSiteEq, tailCallEq) <- checkCallNodeExact TailCall st.afterSite st.workerId tailNd (LostTail st.callerName st.workerName)
  Yes paramsEq <- pure (decEqParams ca.params cb.params)
    | No _ => Left (LostResult st.callerName cb.retTy ca.retTy)
  Yes rootRetEq <- pure (decEqTy ca.retTy cb.retTy)
    | No _ => Left (LostResult st.callerName cb.retTy ca.retTy)
  Yes wOldSum <- pure (decEqTy wb.retTy (TSum st.sid))
    | No _ => Left (LostResult st.workerName (TSum st.sid) wb.retTy)
  Yes wNewRet <- pure (decEqTy wa.retTy cb.retTy)
    | No _ => Left (LostResult st.workerName cb.retTy wa.retTy)
  let wNotSumOk : Either DirectError (Subset () (\_ => (wa.retTy == TSum st.sid) = False))
      wNotSumOk with (wa.retTy == TSum st.sid)
        _ | False = Right (Element () Refl)
        _ | True  = Left (RebuiltSum st.workerName st.sid)
  Element () wNotSum <- wNotSumOk
  Right (Element () (MkTransferStepCert
    (rewrite expLk in cong Just expEq) distinct
    wb wa cb ca obsNd tailNd
    wbLk waLk cbLk caLk obsLk tailLk
    obsSiteEq obsCallEq tailSiteEq tailCallEq
    st.sitePackedOk paramsEq rootRetEq wOldSum wNewRet wNotSum))

export
certifyDirectTransfers : (before, after : UIRModule) -> (steps : List DirectTransferStep) ->
                         Either DirectError (Subset () (\_ => DirectTransferBatch before after steps))
certifyDirectTransfers before after steps = do
  (wm, interesting) <- buildWorkerMap steps
  Element () bRootsOk <- checkNotInWorkerMap wm (forget before.roots)
  Element () aRootsOk <- checkNotInWorkerMap wm (forget after.roots)
  (bFns, obs, Element () bAll) <- scanBeforePass wm interesting SM.empty SM.empty before.fns
  (aFns, tails, Element () (aAll, noAllocAll)) <- scanAfterPass wm interesting SM.empty SM.empty after.fns
  Element () certs <- checkAllE (checkStepCert wm bFns aFns obs tails) steps
  Right (Element () (MkDirectTransferBatch wm bFns aFns obs tails bRootsOk aRootsOk bAll aAll noAllocAll certs))

routes calls = do
  Just (m, observed) <- pure (synthesizeFolds calls)
    | Nothing => map (map (\(out, laws, steps) => MkRoutePlan out laws Nothing steps)) (routeDirect (originalCalls calls))
  let next = observeCalls m
  routed <- routeDirect next
  let (out, transfers, steps) = fromMaybe (next, SM.empty, []) routed
      laws = foldl (\acc, (f, ty, form) => SM.insert f.fnId (f.fnName, ObserveAs ty form) acc) transfers observed
  pure (Just (MkRoutePlan out laws (Just m) steps))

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
        baseMod = fromMaybe (demandProgram (originalCalls calls)) plan.foldMid
    _ <- mapFst BrokenTransfer (checkLinked PhPostArrays imports outMod)
    Element () _batch <- certifyDirectTransfers baseMod outMod plan.transfers
    -- @A5 Sweep + @A1 Eval boundary: single-pass batch certificate `_batch` retained erased
    -- alongside single after-linkage check; awaiting A5 Sweep coupled SimSweep constructor
    -- and A1 operational ModuleSim bridge (NOT structural-only!) to issue commitModuleStep.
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
