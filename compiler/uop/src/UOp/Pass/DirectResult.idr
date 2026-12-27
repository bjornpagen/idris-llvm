-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Transfer the fields of a fresh result to its sole consumer. The
||| producer keeps its original parameters and their ownership obligations.
||| Additional live values travel unchanged along its tail edges.
module UOp.Pass.DirectResult

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass
import UOp.Pass.Borrow
import UOp.Pass.Demand
import UOp.Pass.FoldPlan
import UOp.Pass.FrameCycles
import UOp.Pass.InlineGraph
import UOp.Pass.Layout
import UOp.Pass.ExpandReuse
import UOp.Pass.STTables
import UOp.Pass.StaticPromote
import UOp.Pass.Tail
import UOp.Pass.TailLoop
import UOp.Typed
import UOp.Types

%default total

record Exit where
  constructor Returns
  ctor : Nat
  cell : UOpId
  term : UOpNode
  fields : List UOpId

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
        InstConst (CAtom s cid) => do
          guard (s == sid)
          pure (Returns cid v ret [])
        InstCon s cid FreshCell => do
          guard (s == sid && con.home == ret.home && not (null con.src))
          r <- SM.lookup ret.home rm
          guard (r.term == ret.nodeId && last' r.stmts == Just v)
          pure (Returns cid v ret con.src)
        _ => Nothing

-- The continuation of each constructor consists of a straight-line block.
-- Its projections bind fields by position, independently of projection order.
record ExitBody where
  constructor Resume
  result : Exit
  binders : SM.SortedMap UOpId UOpId
  code : List UOpNode
  stmts : List UOpId
  term : UOpId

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
  let (pre, suffix) = break (== call.nodeId) root.stmts
  (_ :: post) <- pure suffix | _ => Nothing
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

-- The only outputs of a successful plan are a tail transfer and the
-- worker's branch bodies. The intermediate result has no value slot.
lower : Transfer -> Either DirectError (FnGraph, FnGraph)
lower tr = let g = tr.worker.body in mapFst (BrokenTransfer . ErrInFunction g.fnName) $ do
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
      recur = \n => case n.instr of
        InstTailCall name => (mkTermNode n.nodeId n.home (n.src ++ extras) (InstTailCall name)).node
        _ => n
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
  let worker = { retTy := tr.start.retTy, nodes := map recur keep ++ constants ++ concat blocks,
                 regions := regions } g
  pure (({ nodes $= (++ [jump]) } tr.start), normalizeDenseIds worker)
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

-- A transfer commits to a tail edge without a cell. An observation
-- commits to the scalar interface chosen by its original consumer.
-- The second may have an ordinary continuation or a frame wrapper.
data ReturnLaw = TransferFields Nat | ObserveAs Ty FoldForm

export
data DirectReturns = CheckedReturns (SM.SortedMap FnId (String, ReturnLaw))

export
noDirectReturns : DirectReturns
noDirectReturns = CheckedReturns SM.empty

export
isDirectTransfer : DirectReturns -> FnId -> Bool
isDirectTransfer (CheckedReturns promised) fn = case SM.lookup fn promised of
  Just (_, TransferFields _) => True
  _ => False

export
checkDirectReturns : DirectReturns -> (m : UIRModule) -> FrameLoans table originalGraph credits m ->
                     Either DirectError ()
checkDirectReturns (CheckedReturns promised) m loans =
  if null promised then Right () else do
    let wrappers = foldl (\s, a => case a.continuation of
          Sentinel => if isJust (SM.lookup a.original promised) then SM.insert a.caller () s else s
          _ => s) SM.empty (activations loans)
        seen = foldl (collect wrappers) SM.empty m.fns
        entries = foldl (entry seen) SM.empty (activations loans)
    reached <- runST (\s => do
      incoming <- newSTRef {s} (Right SM.empty)
      forEachST m.fns (\f => forEachCallST f (\callee, tail =>
        modifySTRef incoming (\state => state >>= visit entries f callee tail)))
      readSTRef incoming)
    traverse_ (check seen reached) (SM.toList promised)
  where
    -- A framed recursive family has two real entry points. Recover
    -- the internal one from the verified sentinel and its actual call.
    -- The wrapper's own hop never witnesses an incoming observation.
    entry : SM.SortedMap FnId FnGraph -> SM.SortedMap FnId FnId -> Activation -> SM.SortedMap FnId FnId
    entry seen entries a = case a.continuation of
      Sentinel => fromMaybe entries $ do
        (_, ObserveAs _ ScalarWorker) <- SM.lookup a.original promised | _ => Nothing
        wrapper <- SM.lookup a.caller seen
        site <- lookupNode a.site wrapper.nodes
        InstCall target <- pure site.instr | _ => Nothing
        pure (SM.insert target a.original entries)
      _ => entries

    visit : SM.SortedMap FnId FnId -> FnGraph -> FnId -> Bool -> SM.SortedMap FnId () ->
            Either DirectError (SM.SortedMap FnId ())
    visit entries f callee tail acc = let owner = f.fnId in case SM.lookup callee promised of
      Nothing => Right $ case SM.lookup callee entries of
        Just outer => if tail && owner /= outer && owner /= callee then SM.insert outer () acc else acc
        Nothing => acc
      Just (name, law) =>
        let next = if owner == callee then acc else SM.insert callee () acc
        in case law of
          ObserveAs _ _ => Right next
          TransferFields _ =>
            if tail then Right next else Left (LostTail f.fnName name)

    collect : SM.SortedMap FnId () -> SM.SortedMap FnId FnGraph -> FnGraph -> SM.SortedMap FnId FnGraph
    collect wrappers fs g =
      if isJust (SM.lookup g.fnId promised) || isJust (SM.lookup g.fnId wrappers)
        then SM.insert g.fnId g fs else fs
    check : SM.SortedMap FnId FnGraph -> SM.SortedMap FnId () -> (FnId, String, ReturnLaw) -> Either DirectError ()
    check seen reached (fn, name, law) = do
      Just g <- pure (SM.lookup fn seen) | Nothing => Left (LostWorker name)
      Just () <- pure (SM.lookup fn reached) | Nothing => Left (LostIncoming name)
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
  obligations : SM.SortedMap FnId (String, ReturnLaw)

routeDirect : Demands -> Either DirectError (Maybe (Demands, DirectReturns))
routeDirect demands = do
  let m = demandProgram demands
      workers = SM.fromList (mapMaybe candidate m.fns)
  if null workers then pure Nothing else do
    -- Frame splitting renames workers and converts outgoing transfers into
    -- calls that resume a return dispatcher. Neither endpoint may be split.
    let groups = nonTailGroups m
        framed = SM.fromList groups
        eligible = \g => isNothing (SM.lookup g.fnId framed) && not (isGpuKernelFn g)
        direct = foldl (\ws, (fn, _) => SM.delete fn ws) workers groups
    changes <- foldlM (process direct) (Changed SM.empty SM.empty) (filter eligible m.fns)
    let body = \g => fromMaybe g (SM.lookup g.fnId changes.bodies)
    if null changes.obligations then pure Nothing
      else pure (Just (observeCalls ({ fns $= map body } m), CheckedReturns changes.obligations))
  where
    safe : Ty -> Bool
    safe = not . isStrictlyLinearTy

    candidate : FnGraph -> Maybe (FnId, Producer)
    candidate f = do
      guard (soleConsumer demands f.fnId)
      (f.fnId,) <$> producer f

    siteAt : Changes -> FnGraph -> (UOpNode, Producer) -> Maybe Transfer
    siteAt done original (n, p) = do
      guard (isNothing (SM.lookup p.body.fnId done.bodies))
      let g = fromMaybe original (SM.lookup original.fnId done.bodies)
      guard (n.ty == p.body.retTy && n.ty /= g.retTy && safe n.ty)
      t <- plan g n p
      guard (all (safe . snd) t.captures && all (safe . (.ty)) t.literals &&
             all (\k => not (any (allocates p.sid) k.code)) t.branches)
      pure t

    process : SM.SortedMap FnId Producer -> Changes -> FnGraph -> Either DirectError Changes
    process workers done g =
      if isJust (SM.lookup g.fnId done.bodies) then Right done else
        case fastRootRegion g of
          Nothing => Right done
          Just root => do
            let select : UOpNode -> Maybe (UOpId, UOpNode, Producer)
                select = \n => do
                  InstCall j <- pure n.instr | _ => Nothing
                  guard (n.home == g.root)
                  p <- SM.lookup j workers
                  pure (n.nodeId, n, p)
                calls = SM.fromList (mapMaybe select g.nodes)
            if null calls then Right done else do
              let visit = \acc, u => case SM.lookup u calls >>= siteAt acc g of
                    Nothing => Right acc
                    Just t => do
                      (start, worker) <- lower t
                      let fs = SM.insert g.fnId start (SM.insert worker.fnId worker acc.bodies)
                      Right (Changed fs (SM.insert worker.fnId (worker.fnName, TransferFields t.worker.sid) acc.obligations))
              out <- foldlM visit done (reverse root.stmts)
              pure (case SM.lookup g.fnId out.bodies of
                Nothing => out
                Just f => { bodies $= SM.insert g.fnId (normalizeDenseIds f) } out)

||| Even a fold-only change owes a transfer of the original promises.
export
routeResults : (0 src : SourceGraph hw imports) -> (calls : PromotedCalls imports) ->
               Either DirectError (Change src PhPostArrays PhPostArrays (demandProgram (originalCalls calls))
                 (\(r : (Demands, DirectReturns)) => demandProgram (fst r)))
routeResults src calls = do
  Just (m, observed) <- pure (synthesizeFolds calls) | Nothing => do
    Just routed <- routeDirect (originalCalls calls)
      | Nothing => Right (Revised (originalCalls calls, noDirectReturns) unchanged)
    Right (Revised routed)
  let next = observeCalls m
  routed <- routeDirect next
  let (out, CheckedReturns transfers) = fromMaybe (next, noDirectReturns) routed
      laws = foldl (\acc, (f, ty, form) => SM.insert f.fnId (f.fnName, ObserveAs ty form) acc) transfers observed
  pure (Revised (out, CheckedReturns laws))
