-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Move each closed suffix into its unique producer, packing each caller once.
module UOp.Pass.DirectResult.Transfer

import Data.DPair
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Carrier
import UOp.Pass.Fold.Plan
import UOp.Pass.Inline.Graph
import UOp.Pass.Tail.Loop
import UOp.Typed
import UOp.Types

%default total

record Exit where
  constructor Returns
  ctor : Nat
  con : UOpNode
  term : UOpNode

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
  let True = all (\a => a.argMode /= Borrow) args &&
             all (\r => elem r.kind [RgnFnBody, RgnSwitchArm, RgnJoin]) g.regions | False => Nothing
  (made, nm, rets) <- foldlM (scanNode sid) (Z, SM.empty, []) g.nodes
  guard (made /= 0)
  let rm = SM.fromList (map (\r => (r.rgnId, r)) g.regions)
  es <- traverse (exit nm rm sid) (reverse rets)
  guard (made == foldl (\k, e => if null e.con.src then k else S k) Z es)
  let cs = SS.fromList (map (\e => e.con.nodeId) es)
  guard (all (\n => n.op == OpReturn || not (any (SS.contains' cs) n.src)) g.nodes)
  pure (Produces g sid es)
  where
    returnsHere : UOpNode -> Bool
    returnsHere n = case directCall n of
      Just ct => (ct.kind == TailCall) == (ct.callee == g.fnId)
      Nothing => True
    scanNode : Nat -> (Nat, SM.SortedMap UOpId UOpNode, List UOpNode) -> UOpNode ->
               Maybe (Nat, SM.SortedMap UOpId UOpNode, List UOpNode)
    scanNode resultSid (made, nm, rets) n = do
      guard (returnsHere n)
      let isCell = n.ty == g.retTy && (n.op == OpCon || n.op == OpReuse || n.op == OpConst)
          made' = if isCell && allocatesResultCell resultSid n then S made else made
          nm' = if isCell then SM.insert n.nodeId n nm else nm
          rets' = if n.op == OpReturn then n :: rets else rets
      pure (made', nm', rets')
    exit : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> Nat -> UOpNode -> Maybe Exit
    exit nm rm sid ret = do
      [v] <- pure ret.src | _ => Nothing
      con <- SM.lookup v nm
      case con.instr of
        InstConst (CAtom s cid) => Returns cid con ret <$ guard (s == sid)
        InstCon s cid FreshCell => do
          guard (s == sid && con.home == ret.home && not (null con.src))
          r <- SM.lookup ret.home rm
          guard (r.term == ret.nodeId && last' r.stmts == Just v)
          pure (Returns cid con ret)
        _ => Nothing

Bindings : Type
Bindings = SM.SortedMap UOpId UOpId

-- Each step consumes one node from the reversed suffix. A projection
-- installs the exact field of this exit under its original definition.
data Split : (0 sid : Nat) -> (0 call : UOpId) -> (0 e : Exit) ->
             (0 input, todo : List UOpNode) -> (0 bs : Bindings) -> (0 code : List UOpNode) -> Type where
  Begin : Split sumIdX call e ns ns SM.empty []
  Keep : {0 n : UOpNode} -> (0 absent : elem call n.src = False) ->
         (0 prev : Split sumIdX call e ns (n :: us) bs movedNs) ->
         Split sumIdX call e ns us bs (n :: movedNs)
  Project : {0 n : UOpNode} -> {0 e : Exit} -> {0 s,c,i : Nat} -> {0 v : UOpId} ->
            (0 field : n.instr = InstField s c i) ->
            (0 source : (s == sumIdX && c == e.ctor && n.src == [call]) = True) ->
            (0 loaded : slotAt i (slotsOf e.con.src) = Just v) ->
            (0 prev : Split sumIdX call e ns (n :: us) bs movedNs) ->
            Split sumIdX call e ns us (SM.insert n.nodeId v bs) movedNs

record ExitBody (0 sid : Nat) (0 call : UOpId) where
  constructor Resume
  result : Exit
  0 input : List UOpNode
  binders : Bindings
  code : List UOpNode
  0 exact : Split sid call result input [] binders code
  stmts : List UOpId
  term : UOpId

record Transfer where
  constructor Connect
  site : UOpNode
  start : FnGraph
  worker : Producer
  captures : List (UOpId, Ty)
  literals : List UOpNode
  branches : List (ExitBody worker.sid site.nodeId)

%inline
inspect : (x : a) -> Subset a (\y => x = y)
inspect x = Element x Refl

splitExit : (sid : Nat) -> (call : UOpId) -> (e : Exit) ->
            (slots : Slots UOpId) -> (0 table : slots = slotsOf e.con.src) ->
            (ss : List UOpId) -> (t : UOpId) -> {0 input : List UOpNode} ->
            (ns : List UOpNode) -> (bs : Bindings) -> (code : List UOpNode) ->
            (0 exact : Split sid call e input ns bs code) -> Maybe (ExitBody sid call)
splitExit sid call e slots table ss t [] bs code exact =
  Just (Resume e _ bs code exact (filter (\u => isNothing (SM.lookup u bs)) ss) t)
splitExit sid call e slots table ss t (n :: rest) bs code exact =
  case inspect (elem call n.src) of
    Element False use => splitExit sid call e slots table ss t rest bs (n :: code) (Keep use exact)
    Element True _ =>
      let Element (InstField s c i) field = inspect n.instr | _ => Nothing
          Element True source = inspect (s == sid && c == e.ctor && n.src == [call]) | _ => Nothing
          Element (Just v) loaded = inspect (slotAt i slots) | _ => Nothing
      in splitExit sid call e slots table ss t rest (SM.insert n.nodeId v bs) code
           (Project field source (trans (cong (slotAt i) (sym table)) loaded) exact)

continuation : (sid : Nat) -> (call : UOpId) -> Exit -> List UOpNode -> List UOpId -> UOpId ->
               Maybe (ExitBody sid call)
continuation sid call e ns ss t = do
  end <- find (\n => n.nodeId == t) ns
  guard (elem end.op [OpReturn, OpTailCall, OpCrash] && all (null . childRegionsOfNode) ns)
  splitExit sid call e (slotsOf e.con.src) Refl ss t ns SM.empty [] Begin

allDistinct : Ord a => List a -> Bool
allDistinct = go SS.empty
  where
    go : SS.SortedSet a -> List a -> Bool
    go _ [] = True
    go seen (x :: xs) = if SS.contains x seen then False else go (SS.insert x seen) xs

-- Every live branch must be matched by exactly one producer exit. Sharing
-- branch bodies would require cloning code or inventing missing fields.
caseArms : FnGraph -> RegionNode -> (p : Producer) -> (call : UOpId) -> UOpId -> Maybe (List (ExitBody p.sid call))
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
    ([e], [_], _) => map (\k => [k]) (continuation p.sid call.nodeId e (reverse later) (filter (not . known) post) root.term)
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

||| Runtime witness of a lowered direct-result transfer checked by `DirectResult`.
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

-- The only outputs of a successful plan are a tail transfer and the
-- worker's branch bodies. The intermediate result has no value slot.
lower : (orig : FnGraph) -> Transfer -> Either DirectError (FnGraph, FnGraph, DirectTransferStep)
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
      (subσ, _) = foldl (\(m, end), u => let (v, next) = allot end in (SM.insert u v m, next))
                        (SM.insertFrom (zip args extras) stable, spanning argId (definitionCapacity g) params) moved
      rename = \u => known u (SM.lookup u subσ)
      removed : SM.SortedMap UOpId (Maybe (ExitBody tr.worker.sid tr.site.nodeId))
      removed = SM.fromList (concatMap (\k => [(k.result.con.nodeId, Nothing), (k.result.term.nodeId, Just k)]) tr.branches)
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
          Right ({ stmts $= (++ rest), term := end } (retainBindings r (filter (/= k.result.con.nodeId) r.stmts)))
        _ => Right r
      jump = (mkTermNode tr.site.nodeId tr.start.root (tr.site.src ++ args) (InstTailCall g.fnId)).node
  constants <- traverse (move rename g.root) tr.literals
  blocks <- traverse (\k => traverse (move (\u => known u (SM.lookup u subσ <|> SM.lookup u k.binders))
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
        MkDirectTransferStep origCaller.fnId g.fnId origCaller.fnName g.fnName tr.worker.sid tr.site.nodeId tr.site.nodeId)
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

record Changes where
  constructor Changed
  bodies      : SM.SortedMap FnId FnGraph
  obligations : Footprint
  steps       : List DirectTransferStep

packCallerSite : FnGraph -> DirectTransferStep -> Either DirectError (FnGraph, DirectTransferStep)
packCallerSite preNorm st =
  if isDense preNorm then Right (preNorm, st)
  else case packWithSites preNorm [st.beforeSite] of
    Left (Left err) => Left (BrokenTransfer err)
    Left (Right u)  => Left (LostIncoming (preNorm.fnName ++ " missing site " ++ show u))
    Right (packed, [afterId]) =>
      if packed.fnId /= preNorm.fnId
        then Left (LostTail preNorm.fnName "packed caller changed fnId")
        else Right (packed, { afterSite := afterId } st)
    Right _ => Left (LostTail "direct-results" "packed site count mismatch")

installRoutes : (m : UIRModule) -> SM.SortedMap FnId FnGraph -> UIRModule
installRoutes m bodies = MkUIRModule m.roots m.nextFn m.sums m.closures
  (map (\f => fromMaybe f (SM.lookup f.fnId bodies)) m.fns)

export
routeDirect : (demands : Demands) ->
              ((output : Demands) -> Footprint -> List DirectTransferStep ->
               (0 same : (demandProgram output).roots = (demandProgram demands).roots) -> a) ->
              Either DirectError (Maybe a)
routeDirect demands finish = do
  let m = demandProgram demands
      workers = SM.fromList (mapMaybe candidate m.fns)
  if null workers then pure Nothing else do
    -- A frame split would replace the promised transfer with a dispatcher call.
    let groups = nonTailGroups m
        framed = SS.fromList (map fst groups)
        eligible = \g => not (SS.contains g.fnId framed) && not (isGpuKernelFn g)
        direct = foldl (\ws, (fn, _) => SM.delete fn ws) workers groups
    changes <- foldlM (\acc, g => if eligible g then process direct g acc else Right acc)
                      (Changed SM.empty SM.empty []) m.fns
    if null changes.obligations then pure Nothing
      else pure (Just (finish (observeCalls (installRoutes (demandProgram demands) changes.bodies))
                              changes.obligations (reverse changes.steps)
                              (cong (.roots) (callsGraph (installRoutes (demandProgram demands) changes.bodies)))))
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
            let select : UOpNode -> Maybe (UOpId, UOpNode, Producer)
                select = \n => do
                  InstCall j <- pure n.instr | _ => Nothing
                  guard (n.home == g.root)
                  (\worker => (n.nodeId, n, worker)) <$> SM.lookup j workers
                calls = SM.fromList (mapMaybe select g.nodes)
            in if null calls then Right done else do
              let findFirst : List UOpId -> Either DirectError (Maybe (FnGraph, FnGraph, DirectTransferStep))
                  findFirst [] = Right Nothing
                  findFirst (u :: us) = case SM.lookup u calls >>= siteAt done g of
                    Nothing => findFirst us
                    Just t => Just <$> lower g t
              Just (callerAfter, workerAfter, step) <- findFirst (reverse root.stmts) | Nothing => Right done
              when (callerAfter.fnId /= g.fnId) (Left (LostTail g.fnName "lowered caller changed fnId"))
              (packedCaller, synced) <- packCallerSite callerAfter step
              let fs = SM.insert g.fnId packedCaller (SM.insert synced.workerId workerAfter done.bodies)
                  obs = SM.insert synced.workerId (synced.workerName, TransferFields synced.sid) done.obligations
              Right (Changed fs obs (synced :: done.steps))
