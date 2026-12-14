-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Transfer the fields of a fresh result to its sole consumer. The
||| producer keeps its original parameters and their ownership obligations.
||| Additional live values travel unchanged along its tail edges.
module UOp.Pass.DirectResult

import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Borrow
import UOp.Pass.Demand
import UOp.Pass.FoldPlan
import UOp.Pass.InlineGraph
import UOp.Pass.StaticPromote
import UOp.Pass.TailLoop
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

record Exit where
  constructor Returns
  ctor : Nat
  cell : UOpId
  term : UOpId
  fields : List UOpId

record Producer where
  constructor Produces
  body : FnGraph
  sid : Nat
  exits : List Exit

-- An exit transfers precisely the references the constructor would own.
-- A static value, an already shared result, or a reuse token cannot do so.
producer : FnGraph -> Maybe Producer
producer g = do
  TSum sid <- pure g.retTy | _ => Nothing
  -- A fixed borrow may keep an owner live until after the call. Only
  -- inferred borrows are recomputed against every new tail edge.
  guard (all (\(_, mode) => mode /= Borrow) g.params)
  guard (all (\r => elem r.kind [RgnFnBody, RgnSwitchArm, RgnJoin]) g.regions)
  let backs = filter (\n => n.op == OpTailCall) g.nodes
  guard (not (null backs) && all recur backs)
  let nm = SM.fromList (map (\n => (n.nodeId, n)) g.nodes)
  es <- traverse (exit nm sid) (filter (\n => n.op == OpReturn) g.nodes)
  guard (not (null es))
  let cs = map (.cell) es
  guard (all (\n => n.op == OpReturn || all (\v => not (elem v cs)) n.src) g.nodes)
  pure (Produces g sid es)
  where
    recur : UOpNode -> Bool
    recur n = case n.instr of
      InstTailCall _ name => name == g.fnName
      _ => False
    exit : SM.SortedMap UOpId UOpNode -> Nat -> UOpNode -> Maybe Exit
    exit nm sid ret = do
      [v] <- pure ret.src | _ => Nothing
      con <- SM.lookup v nm
      InstCon s cid 0 <- pure con.instr | _ => Nothing
      guard (s == sid && con.flags == 0 && con.home == ret.home && not (null con.src))
      r <- lookupRegion ret.home g.regions
      guard (r.term == ret.nodeId && take 1 (reverse r.stmts) == [v])
      pure (Returns cid v ret.nodeId con.src)

-- The continuation of each constructor consists of a straight-line block.
-- Its projections bind fields by position, independently of projection order.
record Continuation where
  constructor Resume
  result : Exit
  binders : List (UOpId, UOpId)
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
  branches : List Continuation

simpleEnd : UOpNode -> Bool
simpleEnd n = case n.instr of
  InstReturn => True
  InstTailCall _ _ => True
  InstCrash _ _ => True
  _ => False

continuation : Nat -> UOpId -> Exit -> List UOpNode -> List UOpId -> UOpId -> Maybe Continuation
continuation sid call e ns ss t = do
  end <- lookupNode t ns
  guard (simpleEnd end && all (null . childRegionsOfNode) ns)
  let (fields, code) = partition (\n => elem call n.src) ns
  bs <- traverse bindField fields
  let slots = mapMaybe (\n => case n.instr of
                    InstField _ _ i => Just i
                    _ => Nothing) fields
  guard (length slots == length e.fields && length (nub slots) == length slots)
  pure (Resume e bs code (filter (\u => not (elem u (map fst bs))) ss) t)
  where
    bindField : UOpNode -> Maybe (UOpId, UOpId)
    bindField n = do
      InstField s c i <- pure n.instr | _ => Nothing
      guard (s == sid && c == e.ctor && n.src == [call])
      v <- nthList i e.fields
      pure (n.nodeId, v)

-- Every live branch must be matched by exactly one producer exit. Sharing
-- branch bodies would require cloning code or inventing missing fields.
caseArms : FnGraph -> RegionNode -> Producer -> UOpId -> UOpId -> Maybe (List Continuation)
caseArms g root p call tag = do
  tagNd <- lookupNode tag g.nodes
  guard (tagNd.instr == InstTag && tagNd.src == [call])
  sw <- lookupNode root.term g.nodes
  InstSwitch as def <- pure sw.instr | _ => Nothing
  guard (sw.src == [tag] && all (\n => n.nodeId == root.term || not (elem tag n.src)) g.nodes)
  let targets = map (\e => lookupSwitchArm as def (cast e.ctor)) p.exits
  guard (length (nub targets) == length targets && S (length targets) == length g.regions)
  traverse arm (zip p.exits targets)
  where
    arm : (Exit, RegionId) -> Maybe Continuation
    arm (e, r) = do
      rn <- lookupRegion r g.regions
      guard (rn.kind == RgnSwitchArm && rn.parent == Just g.root && null rn.params)
      continuation p.sid call e (filter (\n => n.home == r) g.nodes) rn.stmts rn.term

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
  let kept = filter (\n => n.home == g.root && (elem n.nodeId pre || (n.op == OpConst && isImmortalVal n))) g.nodes
      ids = root.params ++ map (.nodeId) kept
  guard (all (\n => null (childRegionsOfNode n) && all (\u => elem u ids) n.src) kept
         && all (\u => elem u ids) call.src)
  let later = filter (\n => n.home == g.root && n.nodeId /= call.nodeId && not (elem n.nodeId ids)) g.nodes
  ks <- case (p.exits, g.regions, post) of
    ([e], [_], _) => map (\k => [k]) (continuation p.sid call.nodeId e later (filter (\u => not (elem u ids)) post) root.term)
    (_, _, [tag]) => do
      guard (all (\n => elem n.nodeId [tag, root.term]) later)
      caseArms g root p call.nodeId tag
    _ => Nothing
  let used = concatMap (\k => concatMap (.src) k.code) ks
      (env, lits) = captureClosure g root kept pre used
      start = { nodes := kept, regions := [{ stmts := pre, term := call.nodeId } root] } g
  pure (Connect call start p env lits ks)

-- The only outputs of a successful plan are a tail transfer and the
-- worker's branch bodies. The intermediate result has no value slot.
lower : Transfer -> Either String (FnGraph, FnGraph)
lower tr = do
  let g = tr.worker.body
  Just root <- pure (fastRootRegion g) | Nothing => Left g.fnName
  let stable = filter (\(v, _) => isJust (lookupAssoc v tr.captures))
                 (mapMaybe (invariant g) (zip [0 .. length root.args] (zip tr.site.src root.args)))
      carry = filter (\(u, _) => isNothing (lookupAssoc u stable)) tr.captures
      base = definitionCapacity g
      args = map fst carry
      params = map (\(i, (_, t)) => MkBlockArg (base + i) 0 t Owned) (zip [0 .. length args] carry)
      extras = map argId params
      offset = base + length params
      constants = map (\n => { nodeId $= (offset +), home := g.root, src $= map (offset +) } n) tr.literals
      cells = map (.nodeId) (filter (\n => n.op == OpCon) constants)
      moved = map (.nodeId) tr.literals ++ concatMap (\k => map (.nodeId) k.code) tr.branches
      ren = stable ++ zip args extras ++ map (\u => (u, offset + u)) moved
      removed = concatMap (\k => [k.result.cell, k.result.term]) tr.branches
      keep = filter (\n => not (elem n.nodeId removed)) g.nodes
      recur = \n => if n.op == OpTailCall then { src $= (++ extras) } n else n
      fixRegion = \r => case find (\k => k.result.term == r.term) tr.branches of
        Just k => let start = retainBindings r (filter (/= k.result.cell) r.stmts) in
                  { stmts $= (++ map (offset +) k.stmts), term := offset + k.term } start
        Nothing => r
      bind : RegionNode -> RegionNode
      bind = \r => if r.rgnId == g.root
                      then { args $= (++ params) } (insertBindings r (cells ++ r.stmts)) else r
      err = tr.start.fnName ++ " -> " ++ g.fnName
  InstCall idx nm <- pure tr.site.instr | _ => Left err
  let jump = (mkTermNode tr.site.nodeId 0 TUnit tr.start.root (tr.site.src ++ args) (InstTailCall idx nm)).node
  blocks <- traverse (move g err ren offset) tr.branches
  let worker = { retTy := tr.start.retTy, nodes := map recur keep ++ constants ++ concat blocks,
                 regions := map (bind . fixRegion) g.regions } g
  pure (({ nodes $= (++ [jump]) } tr.start), normalizeDenseIds worker)
  where
    invariant : FnGraph -> (Nat, (UOpId, BlockArg)) -> Maybe (UOpId, UOpId)
    invariant g (i, (v, param)) = do
      guard (param.argMode /= Unique && not (isStrictlyLinearTy param.argTy))
      guard (all (\n => n.op /= OpTailCall || nthList i n.src == Just param.argId) g.nodes)
      pure (v, param.argId)

    move : FnGraph -> String -> List (UOpId, UOpId) -> Nat -> Continuation -> Either String (List UOpNode)
    move g err ren off k = do
      Just ret <- pure (lookupNode k.result.term g.nodes) | Nothing => Left err
      let names = SM.fromList (k.binders ++ ren)
      traverse (\n => do
        Just ss <- pure (traverse (\u => SM.lookup u names) n.src) | Nothing => Left err
        Just x <- pure (rebuildNodeChecked (off + n.nodeId) n.flags n.ty ret.home ss n.instr)
          | Nothing => Left err
        pure x) k.code

-- A transfer commits to a tail edge without a cell. An observation
-- commits to the scalar interface chosen by its original consumer.
-- The second may have an ordinary continuation or a frame wrapper.
data ReturnLaw = TransferFields Nat | ObserveAs Ty FoldForm

export
data DirectReturns = CheckedReturns (SM.SortedMap String ReturnLaw)

export
noDirectReturns : DirectReturns
noDirectReturns = CheckedReturns SM.empty

allocates : Nat -> UOpNode -> Bool
allocates sid n = n.ty == TSum sid && (n.op == OpCon || n.op == OpReuse) && not (isImmortalVal n)

export
checkDirectReturns : DirectReturns -> UIRModule -> Either String ()
checkDirectReturns (CheckedReturns promised) m =
  if null promised then Right () else do
    reached <- foldlM (\acc, f => foldlM (edge f.fnName) acc f.nodes) SM.empty m.fns
    let seen = foldl collect SM.empty m.fns
    traverse_ (check seen reached) (SM.toList promised)
  where
    edge : String -> SM.SortedMap String () -> UOpNode -> Either String (SM.SortedMap String ())
    edge owner acc n = case n.instr of
      InstCall _ callee => visit callee False
      InstTailCall _ callee => visit callee ((n.flags .&. nfMustTailBit) /= 0)
      _ => Right acc
      where
        visit : String -> Bool -> Either String (SM.SortedMap String ())
        visit callee tail = case SM.lookup callee promised of
          Nothing => Right acc
          Just law =>
            let next = if owner == callee then acc else SM.insert callee () acc
            in case law of
              ObserveAs _ _ => Right next
              TransferFields _ =>
                if tail then Right next else Left (owner ++ " lost its tail transfer to " ++ callee)

    collect : SM.SortedMap String FnGraph -> FnGraph -> SM.SortedMap String FnGraph
    collect fs g = if isJust (SM.lookup g.fnName promised) then SM.insert g.fnName g fs else fs
    check : SM.SortedMap String FnGraph -> SM.SortedMap String () -> (String, ReturnLaw) -> Either String ()
    check seen reached (name, law) = do
      Just g <- pure (SM.lookup name seen) | Nothing => Left (name ++ " lost its worker")
      Just () <- pure (SM.lookup name reached) | Nothing => Left (name ++ " lost its incoming transfer")
      case law of
        ObserveAs ty form => do
          True <- pure (g.retTy == ty)
            | False => Left (name ++ " lost its observed result " ++ show ty ++ ", got " ++ show g.retTy)
          case form of
            ScalarWorker => Right ()
            ClosedLoop =>
              if any (\n => elem n.op [OpFrameOp, OpCall, OpTailCall, OpExtCall, OpCon, OpReuse]) g.nodes
                then Left (name ++ " lost its closed scalar loop after frame lowering")
                else Right ()
        TransferFields sid =>
          if g.retTy == TSum sid || any (allocates sid) g.nodes
            then Left (name ++ " rebuilt sum#" ++ show sid ++ " after direct return lowering")
            else Right ()

record Changes where
  constructor Changed
  bodies : SM.SortedMap String FnGraph
  obligations : SM.SortedMap String ReturnLaw

routeDirect : TypeEnv -> Demands -> Either String (Maybe (UIRModule, DirectReturns))
routeDirect tenv demands = do
  let m = demandProgram demands
      workers = SM.fromList (mapMaybe candidate m.fns)
  if null workers then pure Nothing else do
    -- Frame splitting renames workers and converts outgoing transfers into
    -- calls that resume a return dispatcher. Neither endpoint may be split.
    let names = nonTailSccNames (const True) m
        framed = SM.fromList (map (\nm => (nm, ())) names)
        eligible = \g => isNothing (SM.lookup g.fnName framed) && not (isGpuKernelFn g)
        direct = foldl (\ws, nm => SM.delete nm ws) workers names
    changes <- foldlM (process direct) (Changed SM.empty SM.empty) (filter eligible m.fns)
    let body = \g => fromMaybe g (SM.lookup g.fnName changes.bodies)
    if null changes.obligations then pure Nothing
      else pure (Just ({ fns $= map body } m, CheckedReturns changes.obligations))
  where
    safe : Ty -> Bool
    safe t = not (isStrictlyLinearTy t || hasEffectfulDrop tenv t)

    candidate : FnGraph -> Maybe (String, Producer)
    candidate f = do
      guard (soleConsumer demands f.fnName)
      p <- producer f
      guard (length (filter (allocates p.sid) f.nodes) == length p.exits)
      pure (f.fnName, p)

    siteAt : SM.SortedMap String Producer -> Changes -> FnGraph -> UOpNode -> Maybe Transfer
    siteAt workers done g n = do
      InstCall _ name <- pure n.instr | _ => Nothing
      guard (isNothing (SM.lookup name done.bodies))
      p <- SM.lookup name workers
      guard (n.ty == p.body.retTy && n.ty /= g.retTy && safe n.ty)
      t <- plan g n p
      guard (all (safe . snd) t.captures && all (safe . (.ty)) t.literals &&
             all (\k => not (any (allocates p.sid) k.code)) t.branches)
      pure t

    process : SM.SortedMap String Producer -> Changes -> FnGraph -> Either String Changes
    process workers done g =
      if isJust (SM.lookup g.fnName done.bodies) then Right done else
        case fastRootRegion g of
          Nothing => Right done
          Just root => do
            let calls = filter (\n => case n.instr of
                     InstCall _ j => n.home == g.root && isJust (SM.lookup j workers)
                     _ => False) g.nodes
            if null calls then Right done else do
              let visit = \acc, u => case lookupNode u calls of
                    Nothing => Right acc
                    Just n => case siteAt workers acc (fromMaybe g (SM.lookup g.fnName acc.bodies)) n of
                      Nothing => Right acc
                      Just t => do
                        (start, worker) <- lower t
                        let fs = SM.insert g.fnName start (SM.insert worker.fnName worker acc.bodies)
                        Right (Changed fs (SM.insert worker.fnName (TransferFields t.worker.sid) acc.obligations))
              out <- foldlM visit done (reverse root.stmts)
              pure (case SM.lookup g.fnName out.bodies of
                Nothing => out
                Just f => { bodies $= SM.insert g.fnName (normalizeDenseIds f) } out)

||| Recount only when a synthesized worker has changed the graph. Even a
||| fold-only change requires both the original and new ownership checks.
export
routeResults : TypeEnv -> Demands -> Either String (Maybe (UIRModule, DirectReturns))
routeResults tenv demands = do
  -- Eliminating a constructor can shorten the lifetime of a projected
  -- owner, including one captured in a memo with a scalar result.
  SilentDrops <- pure (dropOrder tenv (computeDropMap tenv) (demandProgram demands))
    | ObservableDrops => Right Nothing
  Just (m, observed) <- pure (synthesizeFolds tenv demands) | Nothing => routeDirect tenv demands
  routed <- routeDirect tenv (observeCalls m)
  let (out, CheckedReturns transfers) = fromMaybe (m, noDirectReturns) routed
      laws = foldl (\acc, (name, ty, form) => SM.insert name (ObserveAs ty form) acc) transfers observed
  pure (Just (out, CheckedReturns laws))
