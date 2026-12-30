-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Move each closed suffix into its unique producer, packing each caller once.
module UOp.Pass.DirectResult.Transfer

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Props
import UOp.Pass.Carrier
import UOp.Pass.Fold.Plan
import UOp.Pass.Graph
import UOp.Pass.Tail.Loop
import UOp.Typed
import UOp.Types

%default total

record Exit (0 sid : Nat) where
  constructor Returns
  ctor : Nat
  con  : UOpNode
  term : UOpNode

record Producer where
  constructor Produces
  body  : FnGraph
  sid   : Nat
  exits : List (Exit sid)

export allocatesResultCell : Nat -> UOpNode -> Bool
allocatesResultCell sid n = n.ty == TSum sid && (n.op == OpCon || n.op == OpReuse) && not (isImmortalVal n)

-- A nullary exit selects a continuation without transferring a cell.
-- A payload exit must own the fields at the very end of its activation.
producer : FnGraph -> Maybe Producer
producer g = do
  TSum sid <- pure g.retTy | _ => Nothing
  -- A fixed borrow may keep an owner live until after the call. Only
  -- inferred borrows are recomputed against every new tail edge.
  _ <- g.rootArgs
  guard (all (\r => all (\a => a.argMode /= Borrow) r.args) g.regions &&
         all (\r => elem r.kind [RgnFnBody, RgnSwitchArm, RgnJoin]) g.regions)
  (made, nm, rets) <- foldlM (scanNode sid) (Z, SM.empty, []) g.nodes
  guard (made /= 0)
  let rm = SM.fromList (map (\r => (r.rgnId, r)) g.regions)
  es <- traverse (mkExit nm rm sid) (reverse rets)
  guard (made == foldl (\k, e => if null e.con.src then k else S k) Z es)
  let cs = SS.fromList (map (\e => e.con.nodeId) es)
  guard (all (\n => n.op == OpReturn || not (any (SS.contains' cs) n.src)) g.nodes)
  pure (Produces g sid es)
  where
    returnsHere : UOpNode -> Bool
    returnsHere n = case directCall n of
      Just ct => (ct.kind == TailCall) == (ct.callee == g.fnId)
      Nothing => True

    scanNode : Nat ->
               (Nat, SM.SortedMap UOpId UOpNode, List UOpNode) ->
               UOpNode ->
               Maybe (Nat, SM.SortedMap UOpId UOpNode, List UOpNode)
    scanNode resultSid (made, nm, rets) n = do
      guard (returnsHere n)
      let isCell = n.ty == g.retTy && (n.op == OpCon || n.op == OpReuse || n.op == OpConst)
          made' = if isCell && allocatesResultCell resultSid n then S made else made
          nm' = if isCell then SM.insert n.nodeId n nm else nm
          rets' = if n.op == OpReturn then n :: rets else rets
      pure (made', nm', rets')

    mkExit : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> (s : Nat) ->
             UOpNode -> Maybe (Exit s)
    mkExit nm rm s ret = do
      [v] <- pure ret.src | _ => Nothing
      con <- SM.lookup v nm
      guard (con.nodeId == v)
      case con.instr of
        InstConst (CAtom cs cid) => do
          guard (cs == s)
          r <- SM.lookup ret.home rm
          guard (r.term == ret.nodeId)
          pure (Returns cid con ret)
        InstCon cs cid FreshCell => do
          guard (cs == s && con.home == ret.home && not (null con.src))
          r <- SM.lookup ret.home rm
          guard (r.term == ret.nodeId && last' r.stmts == Just v)
          pure (Returns cid con ret)
        _ => Nothing

Bindings : Type
Bindings = SM.SortedMap UOpId UOpId

record ExitBody (0 sid : Nat) where
  constructor Resume
  result  : Exit sid
  binders : Bindings
  code    : List UOpNode
  stmts   : List UOpId
  term    : UOpId

record Transfer where
  constructor Connect
  site     : UOpNode
  start    : FnGraph
  worker   : Producer
  captures : List (UOpId, Ty)
  literals : List UOpNode
  branches : List (ExitBody worker.sid)

splitExit : (sid : Nat) -> (call : UOpId) -> Exit sid -> Slots UOpId ->
            List UOpId -> UOpId -> List UOpNode -> Bindings -> List UOpNode ->
            Maybe (ExitBody sid)
splitExit _ _ e _ ss t [] bs code = do
  guard (isNothing (SM.lookup t bs) && any (\n => n.nodeId == t) code)
  pure (Resume e bs code (filter (\u => isNothing (SM.lookup u bs)) ss) t)
splitExit sid call e slots ss t (n :: rest) bs code =
  if not (elem call n.src)
    then splitExit sid call e slots ss t rest bs (n :: code)
    else do
      InstField s c i <- pure n.instr | _ => Nothing
      guard (s == sid && c == e.ctor && n.src == [call])
      v <- slotAt i slots
      splitExit sid call e slots ss t rest (SM.insert n.nodeId v bs) code

continuation : (sid : Nat) -> (call : UOpId) -> Exit sid -> List UOpNode -> List UOpId -> UOpId ->
               Maybe (ExitBody sid)
continuation sid call e ns ss t = do
  end <- find (\n => n.nodeId == t) ns
  guard (elem end.op [OpReturn, OpTailCall, OpCrash] && all (null . childRegionsOfNode) ns)
  splitExit sid call e (slotsOf e.con.src) ss t ns SM.empty []

allDistinct : Ord a => List a -> Bool
allDistinct = go SS.empty
  where
    go : SS.SortedSet a -> List a -> Bool
    go _ [] = True
    go seen (x :: xs) = if SS.contains x seen then False else go (SS.insert x seen) xs

-- Every live branch must be matched by exactly one producer exit. Sharing
-- branch bodies would require cloning code or inventing missing fields.
caseArms : FnGraph -> RegionNode -> (p : Producer) -> UOpId -> UOpId -> Maybe (List (ExitBody p.sid))
caseArms g root p call tag = do
  let (mTag, mSw, tagOk, homesRev) = foldl scan (Nothing, Nothing, True, SM.empty) g.nodes
  tagNd <- mTag
  guard (tagNd.instr == InstTag && tagNd.src == [call])
  sw <- mSw
  InstSwitch as def <- pure sw.instr | _ => Nothing
  guard (sw.src == [tag] && tagOk)
  let labels = SM.fromList (reverse as)
      targets = map (\e => fromMaybe def (SM.lookup (cast e.ctor) labels)) p.exits
  guard (allDistinct targets && S (length targets) == length g.regions)
  let regions = SM.fromList (map (\r => (r.rgnId, r)) g.regions)
      arm = \(e, r) => do
        rn <- SM.lookup r regions
        guard (rn.kind == RgnSwitchArm && rn.parent == Just g.root && null rn.args)
        ns <- SM.lookup r homesRev
        continuation p.sid call e ns rn.stmts rn.term
  traverse arm (zip p.exits targets)
  where
    scan : (Maybe UOpNode, Maybe UOpNode, Bool, SM.SortedMap RegionId (List UOpNode)) -> UOpNode ->
           (Maybe UOpNode, Maybe UOpNode, Bool, SM.SortedMap RegionId (List UOpNode))
    scan (mTag, mSw, ok, homes) n =
      let mTag' = if isNothing mTag && n.nodeId == tag then Just n else mTag
          mSw' = if isNothing mSw && n.nodeId == root.term then Just n else mSw
          ok' = ok && (n.nodeId == root.term || not (elem tag n.src))
          homes' = SM.insertWith (++) n.home [n] homes
      in (mTag', mSw', ok', homes')

-- A static field crossing the cut must remain a literal in the worker.
-- Reject capturing Unique or Borrow caller parameters: workers only receive
-- fresh Owned captures (downgrading Unique/Borrow violates exclusivity/loans).
captureClosure : FnGraph -> RegionNode -> List UOpNode -> List UOpId -> List UOpId ->
                 Maybe (List (UOpId, Ty), List UOpNode)
captureClosure g root kept pre used = runST (\s => do
  needed <- newSTBitSet {s} (definitionCapacity g)
  _ <- forEachST used (setBitST needed)
  defs <- loadNodeTblST kept
  cells <- staticDependencies (lookupST defs) needed pre
  _ <- forEachST cells (clearBitST needed . (.nodeId))
  inputs <- filterListST (testBitST needed . argId) root.args
  if any (\a => a.argMode /= Owned) inputs
    then pure Nothing
    else do
      values <- filterListST (testBitST needed . (.nodeId)) kept
      let (lits, rest) = partition isImmortalVal values
      if any (\n => n.op == OpArrayView) rest
        then pure Nothing
        else do
          let badIds = map argId (filter (\a => a.argMode /= Owned) root.args)
          dependsOnBad <- case badIds of
            [] => pure False
            _  => do
              res <- visitOnceCheckedST (definitionCapacity g) (map (.nodeId) rest) (\u => do
                Just nd <- lookupST defs u | Nothing => pure []
                pure (loanParents nd))
              case res of
                Left _ => pure True
                Right vis => anyListST (memberVisited vis) badIds
          if dependsOnBad
            then pure Nothing
            else pure (Just (map (\a => (a.argId, a.argTy)) inputs ++ map (\n => (n.nodeId, n.ty)) rest, lits ++ cells)))

-- Reject unprojected fields that carry a surviving borrow, strict linearity,
-- or an unscheduled effectful/guarding computation, and reject duplicating a
-- Unique or strictly-linear field across multiple projections.
fieldsSafe : (p : Producer) -> List (ExitBody p.sid) -> Bool
fieldsSafe p ks =
  let workerArgs = SM.fromList (concatMap (\r => map (\a => (a.argId, a)) r.args) p.body.regions)
      workerNodes = SM.fromList (map (\n => (n.nodeId, n)) p.body.nodes)
      workerScheduled = SS.fromList (concatMap (.stmts) p.body.regions)
      checkBranch : ExitBody p.sid -> Bool
      checkBranch k =
        let uses = foldl (\acc, u => case SM.lookup u k.binders of
                                       Nothing => acc
                                       Just v  => SM.insertWith (+) v 1 acc)
                         SM.empty (concatMap (.src) k.code)
            dropped = filter (\u => isNothing (SM.lookup u uses)) k.result.con.src
            deps : UOpId -> Maybe (List UOpId)
            deps u = if SS.contains u workerScheduled then Just [] else
              case SM.lookup u workerNodes of
                Just n => discardInputs n
                Nothing => if isJust (SM.lookup u workerArgs) then Just [] else Nothing
            checkField : UOpId -> Bool
            checkField v =
              let cnt = fromMaybe 0 (SM.lookup v uses) in
              if cnt == 0
                then case SM.lookup v workerArgs of
                  Just a => a.argMode == Owned && not (isStrictlyLinearTy a.argTy)
                  Nothing => case SM.lookup v workerNodes of
                    Just n => not (isStrictlyLinearTy n.ty)
                    Nothing => False
                else if cnt > 1
                  then case SM.lookup v workerArgs of
                    Just a => a.argMode /= Unique && not (isStrictlyLinearTy a.argTy)
                    Nothing => case SM.lookup v workerNodes of
                      Just n => not (isStrictlyLinearTy n.ty)
                      Nothing => False
                  else True
        in all checkField k.result.con.src &&
           runST (\s => discardableST {s} (definitionCapacity p.body) dropped (pure . deps))
  in all checkBranch ks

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
    ([e], [_], _) => map (\k => [k]) (continuation p.sid call.nodeId e (reverse later) (filter (not . known) post) root.term)
    (_, _, [tag]) => do
      guard (all (\n => elem n.nodeId [tag, root.term]) later)
      caseArms g root p call.nodeId tag
    _ => Nothing
  guard (fieldsSafe p ks)
  let used = concatMap (\k => concatMap (.src) k.code) ks
  (env, lits) <- captureClosure g root kept pre used
  let start = { nodes := kept, regions := [{ stmts := pre, term := call.nodeId } root] } g
  pure (Connect call start p env lits ks)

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

public export
record DirectTransferStep where
  constructor MkDirectTransferStep
  callerId   : FnId
  workerId   : FnId
  callerName : String
  workerName : String
  sid        : Nat
  beforeSite : UOpId
  afterSite  : UOpId

public export
record VerifiedTransfer where
  constructor MkVerifiedTransfer
  step : DirectTransferStep

-- Direct graph lowering (no inductive proof tower)

buildStable : Nat -> Slots UOpId -> Slots BlockArg -> List (Slots UOpId) ->
              SS.SortedSet UOpId -> Nat -> Bindings -> Bindings
buildStable Z _ _ _ _ _ acc = acc
buildStable (S k) siteSlots rootSlots steps captured pos acc =
  case (slotAt pos siteSlots, slotAt pos rootSlots) of
    (Just v, Just param) =>
      let ok = SS.contains v captured &&
               param.argMode /= Unique && not (isStrictlyLinearTy param.argTy) &&
               all (\xs => slotAt pos xs == Just param.argId) steps &&
               isNothing (SM.lookup v acc)
          next = if ok then SM.insert v param.argId acc else acc
      in buildStable k siteSlots rootSlots steps captured (S pos) next
    _ => acc

buildCarry : Bindings -> List (UOpId, Ty) -> Bound Definitions -> Bindings ->
             Either VerifyError (List UOpId, List BlockArg, List UOpId, Bound Definitions, Bindings)
buildCarry _ [] cur acc = Right ([], [], [], cur, acc)
buildCarry stable ((u, t) :: cs) cur acc =
  if isJust (SM.lookup u stable) then buildCarry stable cs cur acc
  else if isJust (SM.lookup u acc) then Left (ErrDuplicateNodeId u)
  else do
    let (freshId, cur1) = allot cur
    (args, params, extras, nextCur, sub) <- buildCarry stable cs cur1 (SM.insert u freshId acc)
    Right (u :: args, MkBlockArg freshId t Owned :: params, freshId :: extras, nextCur, sub)

buildFreshNodes : List UOpId -> Bound Definitions -> Bindings -> Either VerifyError Bindings
buildFreshNodes [] _ acc = Right acc
buildFreshNodes (u :: us) cur acc =
  if isJust (SM.lookup u acc) then Left (ErrDuplicateNodeId u)
  else let (v, cur1) = allot cur in buildFreshNodes us cur1 (SM.insert u v acc)

remapSrcEither : (UOpId -> Maybe UOpId) -> List UOpId -> Either VerifyError (List UOpId)
remapSrcEither fn = traverse (\x => maybe (Left (ErrMissingNode x)) Right (fn x))

resolveBranch : Bindings -> Bindings -> UOpId -> Maybe UOpId
resolveBranch sub binders u = SM.lookup u binders <|> SM.lookup u sub

moveCode : Bindings -> Bindings -> (UOpId -> Maybe UOpId) -> RegionId ->
           List UOpNode -> Either VerifyError (List UOpNode)
moveCode defSub proj opLookup home = traverse $ \n => do
  when (isJust (SM.lookup n.nodeId proj)) (Left (ErrDuplicateNodeId n.nodeId))
  newId <- maybe (Left (ErrMissingNode n.nodeId)) Right (SM.lookup n.nodeId defSub)
  _ <- remapSrcEither opLookup n.src
  Right (relabelNode newId home n (remapSrc (\u => fromMaybe u (opLookup u)) n.src))

rewriteCalls : FnId -> Nat -> List UOpId -> List UOpNode -> Either VerifyError (List UOpNode)
rewriteCalls selfFn arity extras = traverse $ \n => case n.instr of
  InstTailCall name =>
    if name == selfFn && length n.src == arity
      then Right (mkTermNode n.nodeId n.home (n.src ++ extras) (InstTailCall name)).node
      else Left (ErrTypeMismatch n.nodeId (TCRCallSigMismatch (MkCallTarget TailCall name)))
  _ => if n.op /= OpTailCall then Right n
       else Left (ErrTypeMismatch n.nodeId (TCRMalformed n.op))

bindRootRegion : RegionId -> List BlockArg -> List UOpId -> RegionNode -> RegionNode
bindRootRegion rootId params cells fixed =
  if fixed.rgnId == rootId
    then { args $= (++ params) } (insertBindings fixed (cells ++ fixed.stmts))
    else fixed

survives : SM.SortedMap UOpId a -> UOpId -> Bool
survives removed u = isNothing (SM.lookup u removed)

rewriteRegions : {0 sid : Nat} -> RegionId -> List BlockArg -> List UOpId -> Bindings ->
                 SM.SortedMap UOpId (Maybe (ExitBody sid)) -> List RegionNode ->
                 Either VerifyError (List RegionNode)
rewriteRegions rootId params cells defSub removed = traverse $ \original => do
  let r = retainBindings original (filter (survives removed) original.stmts)
  fixed <- case SM.lookup r.term removed of
    Just (Just k) => do
      rest <- remapSrcEither (flip SM.lookup defSub) k.stmts
      end <- maybe (Left (ErrMissingNode k.term)) Right (SM.lookup k.term defSub)
      Right ({ stmts $= (++ rest), term := end } r)
    _ => Right r
  Right (bindRootRegion rootId params cells fixed)

packGraph : String -> FnGraph -> List UOpId -> Either DirectError (FnGraph, List UOpId)
packGraph fnName raw sites =
  if isDense raw then Right (raw, sites)
  else case packWithSites raw sites of
    Left (Left err) => Left (BrokenTransfer err)
    Left (Right u) => Left (LostIncoming (fnName ++ " missing site " ++ show u))
    Right res => Right res

lower : FnGraph -> Transfer -> Either DirectError (FnGraph, FnGraph, VerifiedTransfer)
lower origCaller tr = do
  let g = tr.worker.body
      inFn : VerifyError -> DirectError
      inFn = BrokenTransfer . ErrInFunction g.fnName
  root <- maybe (Left (inFn (ErrMissingRegion g.root))) Right (fastRootRegion g)
  let steps = mapMaybe (\n => if n.op == OpTailCall then Just (slotsOf n.src) else Nothing) g.nodes
      captured = SS.fromList (map Builtin.fst tr.captures)
      stable = buildStable (length root.args) (slotsOf tr.site.src) (slotsOf root.args) steps captured 0 SM.empty
  (args, params, extras, curAfterCarry, carrySub) <-
    mapFst inFn (buildCarry stable tr.captures (definitionCapacity g) stable)
  let movedIds = map (.nodeId) tr.literals ++ concatMap (\k => map (.nodeId) k.code) tr.branches
  defSub <- mapFst inFn (buildFreshNodes movedIds curAfterCarry carrySub)
  constants <- mapFst inFn (moveCode defSub SM.empty (flip SM.lookup defSub) g.root tr.literals)
  blocks <- mapFst inFn (traverse (\k => moveCode defSub k.binders (resolveBranch defSub k.binders) k.result.term.home k.code) tr.branches)
  let removed = SM.fromList (concatMap (\k => [(k.result.con.nodeId, Nothing), (k.result.term.nodeId, Just k)]) tr.branches)
      keep = filter (survives removed . (.nodeId)) g.nodes
  rebuilt <- mapFst inFn (rewriteCalls g.fnId (length root.args) extras keep)
  let cells = map (.nodeId) (filter (\n => n.op == OpCon) constants)
  regions <- mapFst inFn (rewriteRegions g.root params cells defSub removed g.regions)
  let workerRaw = { retTy := tr.start.retTy, nodes := rebuilt ++ constants ++ concat blocks, regions := regions } g
  (packedWorker, _) <- packGraph g.fnName workerRaw []
  let callerRaw = { nodes $= (++ [(mkTermNode tr.site.nodeId tr.start.root (tr.site.src ++ args) (InstTailCall g.fnId)).node]) } tr.start
  when (callerRaw.fnId /= origCaller.fnId) (Left (LostTail origCaller.fnName "lowered caller changed fnId"))
  (packedCaller, afterIds) <- packGraph origCaller.fnName callerRaw [tr.site.nodeId]
  [afterId] <- pure afterIds | _ => Left (LostTail "direct-results" "packed site count mismatch")
  when (packedCaller.fnId /= origCaller.fnId) (Left (LostTail origCaller.fnName "packed caller changed fnId"))
  Right (packedCaller, packedWorker,
         MkVerifiedTransfer (MkDirectTransferStep origCaller.fnId g.fnId origCaller.fnName g.fnName tr.worker.sid tr.site.nodeId afterId))

-- A framed observation keeps its scalar interface. A transfer must remain a tail edge.
public export
data ReturnLaw = TransferFields Nat | ObserveAs Ty FoldForm

public export
Footprint : Type
Footprint = SM.SortedMap FnId (String, ReturnLaw)

record Changes where
  constructor Changed
  bodies      : SM.SortedMap FnId FnGraph
  obligations : Footprint
  steps       : List VerifiedTransfer

buildRouteDelta : SM.SortedMap FnId FnGraph -> (fs : List FnGraph) ->
                  (outFns : List FnGraph ** DeltaRow fs outFns)
buildRouteDelta _ [] = ([] ** DeltaNil)
buildRouteDelta bodies (f :: fs) =
  let (ys ** tl) = buildRouteDelta bodies fs in
  case SM.lookup f.fnId bodies of
    Nothing => (f :: ys ** DeltaKeep tl)
    Just g  => (g :: ys ** DeltaReplace tl)

finishRoute : (base : UIRModule) -> (outMod : UIRModule) ->
              DeltaRow base.fns outMod.fns -> (0 sameRoots : outMod.roots = base.roots) ->
              Footprint -> List VerifiedTransfer ->
              ((output : Demands) -> Footprint -> List VerifiedTransfer ->
               DeltaRow base.fns (demandProgram output).fns ->
               (0 same : (demandProgram output).roots = base.roots) -> a) -> a
finishRoute base outMod delta sameRoots obs steps finish =
  finish (observeCalls outMod) obs steps
         (replace {p = \fs => DeltaRow base.fns fs} (sym (cong (.fns) (callsGraph outMod))) delta)
         (trans (cong (.roots) (callsGraph outMod)) sameRoots)

export
routeDirect : (demands : Demands) ->
              ((output : Demands) -> Footprint -> List VerifiedTransfer ->
               DeltaRow (demandProgram demands).fns (demandProgram output).fns ->
               (0 same : (demandProgram output).roots = (demandProgram demands).roots) -> a) ->
              Either DirectError (Maybe a)
routeDirect demands finish = do
  let m = demandProgram demands
      workers = SM.fromList (mapMaybe candidate m.fns)
  if null workers then pure Nothing else do
    let groups = nonTailGroups m
        framed = SS.fromList (map fst groups)
        eligible = \g => not (SS.contains g.fnId framed) && not (isGpuKernelFn g)
        direct = foldl (\ws, (fn, _) => SM.delete fn ws) workers groups
    changes <- foldlM (\acc, g => if eligible g then process direct g acc else Right acc)
                      (Changed SM.empty SM.empty []) m.fns
    if null changes.obligations then pure Nothing
      else case buildRouteDelta changes.bodies (demandProgram demands).fns of
        (outFns ** delta) =>
          pure (Just (finishRoute (demandProgram demands)
            (MkUIRModule (demandProgram demands).roots (demandProgram demands).nextFn
                         (demandProgram demands).sums (demandProgram demands).closures outFns)
            delta Refl changes.obligations (reverse changes.steps) finish))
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
             all (\k => not (any (allocatesResultCell p.sid) k.code)) t.branches)
      pure t

    process : SM.SortedMap FnId Producer -> FnGraph -> Changes -> Either DirectError Changes
    process workers g done =
      case SM.lookup g.fnId done.bodies of
        Just _  => Right done
        Nothing => case fastRootRegion g of
          Nothing => Right done
          Just root =>
            let calls = SM.fromList $ mapMaybe (\n => do
                  InstCall j <- pure n.instr | _ => Nothing
                  guard (n.home == g.root)
                  (\worker => (n.nodeId, n, worker)) <$> SM.lookup j workers) g.nodes
            in if null calls then Right done else do
              let findFirst : List UOpId -> Either DirectError (Maybe (FnGraph, FnGraph, VerifiedTransfer))
                  findFirst [] = Right Nothing
                  findFirst (u :: us) = case SM.lookup u calls >>= siteAt done g of
                    Nothing => findFirst us
                    Just t => Just <$> lower g t
              Just (packedCaller, workerAfter, verified) <- findFirst (reverse root.stmts) | Nothing => Right done
              let synced = verified.step
                  fs = SM.insert g.fnId packedCaller (SM.insert synced.workerId workerAfter done.bodies)
                  obs = SM.insert synced.workerId (synced.workerName, TransferFields synced.sid) done.obligations
              Right (Changed fs obs (verified :: done.steps))
