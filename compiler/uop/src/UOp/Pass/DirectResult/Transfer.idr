-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Move each closed suffix into its unique producer, packing each caller once.
module UOp.Pass.DirectResult.Transfer

import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Carrier
import UOp.Pass.FoldPlan
import UOp.Pass.FrameTransform
import UOp.Pass.InlineGraph
import UOp.Pass.TailLoop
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

export allocatesResultCell : Nat -> UOpNode -> Bool
allocatesResultCell sid n = n.ty == TSum sid && (n.op == OpCon || n.op == OpReuse) && not (isImmortalVal n)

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
      made = length (filter (allocatesResultCell sid) cells)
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
  0 callerOrig     : FnGraph
  0 callerOrigId   : callerOrig.fnId = callerId

||| Keep the checked sites at runtime and the capture and packing evidence erased.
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
  0 callerOrig     : FnGraph
  0 callerOrigId   : callerOrig.fnId = callerId
  0 callerPrePack  : FnGraph
  0 callerPacked   : FnGraph
  0 callerPackedId : callerPacked.fnId = callerId
  0 packedSite     : DensePackedSite callerPrePack callerPacked beforeSite afterSite

-- The only outputs of a successful plan are a tail transfer and the
-- worker's branch bodies. The intermediate result has no value slot.
lower : (orig : FnGraph) -> Transfer -> Either DirectError (FnGraph, FnGraph, Subset PendingTransfer
           (\p => (p.callerOrig = orig, p.callerId = orig.fnId)))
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
      removed : SM.SortedMap UOpId (Maybe ExitBody)
      removed = SM.fromList (concatMap (\k => [(k.result.cell, Nothing), (k.result.term.nodeId, Just k)]) tr.branches)
      keep = filter (\n => isNothing (SM.lookup n.nodeId removed)) g.nodes
      recur : UOpNode -> Either VerifyError UOpNode
      recur n = case n.instr of
        InstTailCall name =>
          if length n.src == length root.args
            then Right (mkTermNode n.nodeId n.home (n.src ++ extras) (InstTailCall name)).node
            else Left (ErrTypeMismatch n.nodeId (TCRCallSigMismatch (MkCallTarget TailCall name)))
        _ => Right n
      fixRegion : RegionNode -> Either VerifyError RegionNode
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
        Element (MkPendingTransfer
          origCaller.fnId g.fnId origCaller.fnName g.fnName tr.worker.sid tr.site.nodeId
          tr.worker.exits tr.branches tr.captures (SM.toList stable) args params tr.literals
          origCaller Refl) (Refl, Refl))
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
0 StepInBounds : (0 before, after : UIRModule) -> DirectTransferStep -> Type
StepInBounds before after st =
  (Elem st.callerOrig before.fns, Elem st.callerPacked after.fns)

public export
record RoutedDirect (0 before : UIRModule) where
  constructor MkRoutedDirect
  selected    : Demands
  obligations : Footprint
  steps       : List DirectTransferStep
  0 sameRoots : (demandProgram selected).roots = before.roots
  0 stepInOut : All (StepInBounds before (demandProgram selected)) steps

data OutSlot = RawFn FnGraph | PackedCaller FnGraph

realizeSlot : SM.SortedMap FnId FnGraph -> OutSlot -> FnGraph
realizeSlot workers (RawFn f)        = fromMaybe f (SM.lookup f.fnId workers)
realizeSlot _       (PackedCaller g) = g

0 elemRev : {0 xs : List a} -> {0 x : a} -> Elem x xs -> Elem x (reverse xs)
elemRev {xs} el = go [] xs el
  where
    0 liftAcc : {0 acc, ys : List a} -> {0 y : a} -> Elem y acc -> Elem y (reverseOnto acc ys)
    liftAcc {ys = []}      h = h
    liftAcc {ys = z :: zs} h = liftAcc {acc = z :: acc} (There h)

    0 go : (0 acc, ys : List a) -> Elem x ys -> Elem x (reverseOnto acc ys)
    go acc []        e          = absurd e
    go acc (_ :: ys) Here       = liftAcc Here
    go acc (_ :: ys) (There e)  = go (_ :: acc) ys e

0 revOntoAll : {0 p : a -> Type} -> {0 acc, xs : List a} ->
               All p acc -> All p xs -> All p (reverseOnto acc xs)
revOntoAll acc []        = acc
revOntoAll acc (x :: xs) = revOntoAll (x :: acc) xs

record Changes (0 beforeFns : List FnGraph) where
  constructor Changed
  bodies      : SM.SortedMap FnId FnGraph
  obligations : Footprint
  steps       : List DirectTransferStep
  slotsRev    : List OutSlot
  0 stepWits  : All (\st => ( Elem st.callerOrig beforeFns
                            , Elem (PackedCaller st.callerPacked) slotsRev )) steps

finishStep : (p : PendingTransfer) -> (afterId : UOpId) ->
             (0 pre, pk : FnGraph) -> (0 pkId : pk.fnId = p.callerId) ->
             (0 wit : DensePackedSite pre pk p.beforeSite afterId) ->
             DirectTransferStep
finishStep p afterId pre pk pkId wit =
  MkDirectTransferStep
    p.callerId p.workerId p.callerName p.workerName p.sid p.beforeSite afterId
    p.exits p.branches p.captures p.stableCaptures p.carriedArgs p.extraParams p.literals
    p.callerOrig p.callerOrigId pre pk pkId wit

bindPackedLocal : {0 preNorm, packed, orig : FnGraph} ->
                  {0 sites, afterSites : List UOpId} ->
                  (0 notDense : isDense preNorm = False) ->
                  (0 exactPack : packWithSites preNorm sites = Right (packed, afterSites)) ->
                  (0 pkId : packed.fnId = preNorm.fnId) ->
                  (sts : List PendingTransfer) -> (as : List UOpId) ->
                  (0 origOk : All (\p => (p.callerOrig = orig, p.callerId = preNorm.fnId)) sts) ->
                  (0 liftZip : {0 x : (UOpId, UOpId)} ->
                               Elem x (zip (map (.beforeSite) sts) as) ->
                               Elem x (zip sites afterSites)) ->
                  Either DirectError
                    (Subset (List DirectTransferStep) (All (\st => (st.callerOrig = orig, st.callerPacked = packed))))
bindPackedLocal _ _ _ [] [] _ _ = Right (Element [] [])
bindPackedLocal notDense exactPack pkId (p :: ps) (a :: as) ids liftZip = do
  Element rest restOk <- bindPackedLocal notDense exactPack pkId ps as (All.tail ids) (\el => liftZip (There el))
  Right (Element (finishStep p a preNorm packed (trans pkId (sym (snd (All.head ids)))) (DensePackRun notDense exactPack (liftZip Here)) :: rest) ((fst (All.head ids), Refl) :: restOk))
bindPackedLocal _ _ _ _ _ _ _ = Left (LostTail "direct-results" "packed site count mismatch")

-- Pack the caller once via shared `InlineGraph.packWithSites` and bind each
-- local step directly to `(preNorm, packed)` via `DensePackedSite` (zero
-- duplicate pack producer, zero rename map, zero import cycle).
packCallerWithLocalSteps : (preNorm : FnGraph) -> (localPending : List PendingTransfer) ->
                           (0 origOk : All (\p => (p.callerOrig = orig, p.callerId = preNorm.fnId)) localPending) ->
                           Either DirectError
                             (packed : FnGraph ** Subset (List DirectTransferStep) (All (\st => (st.callerOrig = orig, st.callerPacked = packed))))
packCallerWithLocalSteps preNorm localPending origOk with (isDense preNorm) proof denseEq
  _ | True =
    let build : (ps : List PendingTransfer) ->
                (0 ok : All (\p => (p.callerOrig = orig, p.callerId = preNorm.fnId)) ps) ->
                (Subset (List DirectTransferStep) (All (\st => (st.callerOrig = orig, st.callerPacked = preNorm))))
        build [] _ = (Element [] [])
        build (p :: ps) ids =
          let Element rs rsOk = build ps (All.tail ids)
          in Element (finishStep p p.beforeSite preNorm preNorm (sym (snd (All.head ids))) (DensePackId denseEq) :: rs) ((fst (All.head ids), Refl) :: rsOk)
    in Right (preNorm ** build (reverse localPending) (revOntoAll [] origOk))
  _ | False = packWith (reverse localPending) denseEq (revOntoAll [] origOk)
  where
    packWith : (localRev : List PendingTransfer) -> (0 notDense : isDense preNorm = False) ->
               (0 okRev : All (\p => (p.callerOrig = orig, p.callerId = preNorm.fnId)) localRev) ->
               Either DirectError
                 (packed : FnGraph ** Subset (List DirectTransferStep) (All (\st => (st.callerOrig = orig, st.callerPacked = packed))))
    packWith localRev notDense okRev with (packWithSites preNorm (map (.beforeSite) localRev)) proof packEq
      _ | Left (Left err) = Left (BrokenTransfer err)
      _ | Left (Right u)  = Left (LostIncoming (preNorm.fnName ++ " missing site " ++ show u))
      _ | Right (packed, afterSites) = case decEq packed.fnId preNorm.fnId of
        No _ => Left (LostTail preNorm.fnName "packed caller changed fnId")
        Yes pkId => do
          Element synced pkOk <- bindPackedLocal notDense packEq pkId localRev afterSites okRev id
          Right (packed ** Element synced pkOk)

installRoutes : (m : UIRModule) -> Changes m.fns -> UIRModule
installRoutes m edits = MkUIRModule m.roots m.nextFn m.sums m.closures
  (map (realizeSlot edits.bodies) (reverse edits.slotsRev))

export
routeDirect : (demands : Demands) -> Either DirectError (Maybe (RoutedDirect (demandProgram demands)))
routeDirect demands = do
  let m = demandProgram demands
      workers = SM.fromList (mapMaybe candidate m.fns)
  if null workers then pure Nothing else do
    -- A frame split would replace the promised transfer with a dispatcher call.
    let groups = nonTailGroups m
        framed = SM.fromList groups
        eligible = \g => isNothing (SM.lookup g.fnId framed) && not (isGpuKernelFn g)
        direct = foldl (\ws, (fn, _) => SM.delete fn ws) workers groups
    changes <- processAll direct eligible (Changed SM.empty SM.empty [] [] []) (demandProgram demands).fns id
    if null changes.obligations then pure Nothing
      else pure (Just (finish (demandProgram demands) changes))
  where
    finish : (before : UIRModule) -> Changes before.fns -> RoutedDirect before
    finish before edits =
      MkRoutedDirect (observeCalls (installRoutes before edits)) edits.obligations (reverse edits.steps)
           (cong (.roots) (callsGraph (installRoutes before edits)))
           (replace {p = \m => All (StepInBounds before m) (reverse edits.steps)} (sym (callsGraph (installRoutes before edits)))
             (All.mapProperty (\(o, p) => (o, elemMap (realizeSlot edits.bodies) (elemRev p))) (revOntoAll [] edits.stepWits)))

    candidate : FnGraph -> Maybe (FnId, Producer)
    candidate f = if soleConsumer demands f.fnId then (f.fnId,) <$> producer f else Nothing

    siteAt : Changes beforeFns -> FnGraph -> (UOpNode, Producer) -> Maybe Transfer
    siteAt done original (n, p) = do
      guard (isNothing (SM.lookup p.body.fnId done.bodies))
      let g = fromMaybe original (SM.lookup original.fnId done.bodies)
          safe = not . isStrictlyLinearTy
      guard (n.ty == p.body.retTy && n.ty /= g.retTy && safe n.ty)
      t <- plan g n p
      guard (all (safe . snd) t.captures && all (safe . (.ty)) t.literals &&
             all (\k => not (any (allocatesResultCell p.sid) k.code)) t.branches)
      pure t

    pushRaw : FnGraph -> Changes beforeFns -> Changes beforeFns
    pushRaw g c = Changed c.bodies c.obligations c.steps (RawFn g :: c.slotsRev)
                    (All.mapProperty (\(o, p) => (o, There p)) c.stepWits)

    process : SM.SortedMap FnId Producer -> (g : FnGraph) -> (0 gIn : Elem g beforeFns) ->
              Changes beforeFns -> Either DirectError (Changes beforeFns)
    process workers g gIn done =
      case SM.lookup g.fnId done.bodies of
        Just _  => Right (pushRaw g done)
        Nothing => case fastRootRegion g of
          Nothing => Right (pushRaw g done)
          Just root =>
            let select : UOpNode -> Maybe (UOpId, UOpNode, Producer)
                select = \n => do
                  InstCall j <- pure n.instr | _ => Nothing
                  guard (n.home == g.root)
                  (\worker => (n.nodeId, n, worker)) <$> SM.lookup j workers
                calls = SM.fromList (mapMaybe select g.nodes)
            in if null calls then Right (pushRaw g done) else do
              let visit : (Changes beforeFns, (Subset (List PendingTransfer) (All (\p => (p.callerOrig = g, p.callerId = g.fnId))))) ->
                          UOpId ->
                          Either DirectError (Changes beforeFns, (Subset (List PendingTransfer) (All (\p => (p.callerOrig = g, p.callerId = g.fnId)))))
                  visit = \(acc, Element localSteps localOk), u => case SM.lookup u calls >>= siteAt acc g of
                    Nothing => Right (acc, Element localSteps localOk)
                    Just t => do
                      (callerAfter, workerAfter, Element step bound) <- lower g t
                      let fs = SM.insert g.fnId callerAfter (SM.insert step.workerId workerAfter acc.bodies)
                          acc' = Changed fs (SM.insert step.workerId (step.workerName, TransferFields step.sid) acc.obligations)
                                            acc.steps acc.slotsRev acc.stepWits
                      Right (acc', Element (step :: localSteps) (bound :: localOk))
              (out, Element localSteps localOk) <- foldlM visit (done, (Element [] [])) (reverse root.stmts)
              case localSteps of
                [] => Right (pushRaw g out)
                _  => case SM.lookup g.fnId out.bodies of
                  Nothing => Right (pushRaw g out)
                  Just preNorm => case decEq preNorm.fnId g.fnId of
                    No _ => Left (LostTail g.fnName "lowered caller changed fnId")
                    Yes preIdEq => do
                      let 0 okPre = All.mapProperty (\(eqO, eqC) => (eqO, trans eqC (sym preIdEq))) localOk
                      (packedCaller ** Element synced pkOk) <- packCallerWithLocalSteps preNorm localSteps okPre
                      pure (Changed (SM.insert g.fnId packedCaller out.bodies) out.obligations
                              (reverseOnto out.steps synced) (PackedCaller packedCaller :: out.slotsRev)
                              (revOntoAll (All.mapProperty (\(o, p) => (o, There p)) out.stepWits)
                                          (All.mapProperty (\(eqO, eqP) => (rewrite eqO in gIn, rewrite eqP in Here)) pkOk)))

    processAll : SM.SortedMap FnId Producer -> (FnGraph -> Bool) ->
                 Changes beforeFns -> (fns : List FnGraph) ->
                 (0 liftFn : {0 x : FnGraph} -> Elem x fns -> Elem x beforeFns) ->
                 Either DirectError (Changes beforeFns)
    processAll _ _ acc [] _ = Right acc
    processAll workers eligible acc (g :: gs) liftFn = do
      next <- if eligible g
                then process workers g (liftFn Here) acc
                else Right (pushRaw g acc)
      processAll workers eligible next gs (\el => liftFn (There el))
