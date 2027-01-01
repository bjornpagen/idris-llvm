-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Ownership classification helpers and flat O(1) `Linear.ST` greatest-fixpoint
||| interprocedural borrow inference over parameter dependency graphs.
|||
||| Preserves FBIP reuse candidates (`TSum` destructured and rebuilt at the same
||| cell byte size via `UOp.Pass.Layout`) and preserves tail calls (never borrowing
||| a callee parameter when any `OpTailCall` passes an owned value).
module UOp.Pass.Borrow

import Array.Core
import Data.Bits
import Data.DPair
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Pass.Carrier
import UOp.Pass.ExpandReuse
import UOp.Pass.Graph
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.Perceus.Live
import UOp.Pass.Tail.Loop
import UOp.Pass.Tail.Trmc

%hide Prelude.(>>)
%default total

-- A forwarded formal is needed only if its receiving slot is needed.
-- Start from observable uses so an unused cycle can disappear as a unit.
record Formals (0 ds : Demands) where
  constructor FormalSpan
  first, arity : Nat
  args : List BlockArg
  0 ownerGraph : FnGraph
  0 removable : canStripParams ds ownerGraph.fnId = True
  0 root : ownerGraph.rootArgs = Just args
  0 width : arity = length args

indexFormals : (ds : Demands) -> (List (FnId, Formals ds), Nat)
indexFormals ds = foldl add ([], 0) (demandProgram ds).fns
  where
    add : (List (FnId, Formals ds), Nat) -> FnGraph -> (List (FnId, Formals ds), Nat)
    add acc@(rows, next) f with (canStripParams ds f.fnId) proof ok
      _ | False = acc
      _ | True with (f.rootArgs) proof found
        _ | Just (x :: xs) =
          let row = FormalSpan next (length (x :: xs)) (x :: xs) f ok found Refl
          in ((f.fnId, row) :: rows, next + row.arity)
        _ | _ = acc

-- An unused capture beside an exclusive argument can otherwise keep
-- an alias alive across the transfer that needs the exclusive credit.
omissible : BlockArg -> Bool
omissible (MkBlockArg _ ty Owned) = not (isStrictlyLinearTy ty)
omissible _ = False

data Projection : Nat -> (0 formals : List BlockArg) -> Type where
  Rest : Projection n bs
  Save : Projection n bs -> Projection (S n) (b :: bs)
  Omit : (0 permit : omissible b = True) -> Projection n bs -> Projection (S n) (b :: bs)

project : (xs : List a) -> Projection (length xs) bs -> List a
project xs Rest = xs
project (x :: xs) (Save ps) = x :: project xs ps
project (_ :: xs) (Omit _ ps) = project xs ps

omitSlot : (b : BlockArg) -> Projection n bs -> Projection (S n) (b :: bs)
omitSlot b ps with (omissible b) proof permit
  _ | True = Omit permit ps
  _ | False = Save ps

projections : VisitedView Nat s -> Nat -> (xs : List BlockArg) -> ST s (Projection (length xs) xs)
projections _ _ [] = pure Rest
projections live i (x :: xs) = do
  more <- projections live (S i) xs
  if !(memberVisited live i) then pure (case more of Rest => Rest; _ => Save more)
    else pure (omitSlot x more)

record CallMask where
  constructor MaskFor
  arity : Nat
  0 formals : List BlockArg
  edits : Projection arity formals

MaskTable : Type
MaskTable = FnFacts (Maybe CallMask)

select : MaskTable -> FnId -> (xs : List a) -> Maybe (List a)
select masks fn xs = case factAt masks fn of
  Just (MaskFor n _ ps) => applyAt n ps
  Nothing => Nothing
  where
    applyAt : (n : Nat) -> Projection n bs -> Maybe (List a)
    applyAt n ps with (n == length xs) proof eq
      _ | True = Just (project xs (replace {p=(\k => Projection k bs)} (equalNatSound n (length xs) eq) ps))
      _ | False = Nothing

-- A call can be the last demand for a floating recipe. Propagate its
-- evaluation obligation to users, stopping at independently scheduled
-- statements. A fixed-ABI caller can still pin a private callee's slot.
requiredActuals : FnGraph -> ST s (UOpId -> ST s Bool)
requiredActuals f = case mapMaybe seed f.nodes of
  [] => pure (\_ => pure False)
  roots => do
    let cap = definitionCapacity f
    readers <- newSTTable cap
    forEachST f.nodes (\n => whenST (floatingRecipe n) (indexReaders readers n))
    Right required <- visitOnceCheckedST cap roots (\u => lookupNatMapOr readers u [])
      | Left _ => pure (\_ => pure True)
    pure (memberVisited required)
  where
    seed : UOpNode -> Maybe UOpId
    seed n = if floatingRecipe n && isNothing (discardInputs n) then Just n.nodeId else Nothing

target : UOpNode -> Maybe RegionId
target nd = case nd.instr of
  InstLambda _ r => Just r
  InstMemoDelay _ r => Just r
  _ => Nothing

-- Each captured parameter is a forwarding slot, just like a private formal.
-- The packed owner gives it a stable address even through nested delays.
usesOf : FnFacts (Maybe (Formals d)) -> STBitSet s -> STNatMap s (List Nat) ->
         Maybe Nat -> FnGraph -> ST s ()
usesOf formals uses callers offset f = do
  let mRoot = factAt formals f.fnId
      dstOf : UOpNode -> Maybe Nat
      dstOf n = do
        ct <- directCall n
        callee <- factAt formals ct.callee
        if length n.src == callee.arity then Just callee.first else Nothing
  whenST (isJust mRoot || isJust offset || anyList (isJust . dstOf) f.nodes) $ do
    ids <- newSTTable (definitionCapacity f)
    required <- requiredActuals f
    let edge : UOpId -> Maybe Nat -> ST s ()
        edge u dst = do
          whenJustST dst (\j => whenST !(required u) (setBitST uses j))
          whenJustST !(lookupST ids u) $ \k => case dst of
            Nothing => setBitST uses k
            Just j => consNatMap callers j k
    whenJustST mRoot $ \row => ignore $
      foldListST (\k, a => do
        insertST ids a.argId k
        unlessST (omissible a) (setBitST uses k)
        pure (S k)) row.first row.args
    captures <- case offset of
      Nothing => pure Nothing
      Just base => do
        regions <- loadRgnTblST f.regions
        forEachST f.regions $ \r => whenST (r.kind == RgnLambda || r.kind == RgnMemo) $
          forEachST r.args $ \a => do
            let k = base + a.argId.ordinal
            insertST ids a.argId k
            whenST (classifyCapture (argSpec a) == LinearCap) (setBitST uses k)
        pure (Just (base, regions))
    forEachST f.nodes $ \n => case (captures, target n) of
      (Just (base, regions), Just r) => whenJustST !(lookupST regions r) $ \br =>
        forEachST (zip (drop (minus (length br.args) (length n.src)) br.args) n.src)
          (\(a, u) => edge u (Just (base + a.argId.ordinal)))
      _ => ignore (foldListST (\pos, u => edge u pos $> map S pos) (dstOf n) n.src)

projectFormals : List FnGraph -> Demands -> ST s (Maybe (List FnGraph), FnId -> Maybe (UOpId -> ST s Bool))
projectFormals owners demands =
  let m = demandProgram demands
      (rows, end) = indexFormals demands
      (bases, count) = foldl (\(acc,i), f => ((f.fnId, Just i) :: acc, i + (definitionCapacity f).size)) ([], end) owners
      offsets = factsFrom Nothing m.nextFn bases
  in if count == 0 then pure (Nothing, const Nothing) else do
    uses <- newSTBitSet count
    callers <- newSTNatMap count
    let recordUses = usesOf (factsFrom Nothing m.nextFn (map (map Just) rows)) uses callers
    forEachST m.fns (\f => recordUses (factAt offsets f.fnId) f)
    roots <- newSTRef []
    forEachBitST uses (\k => modifySTRef roots (k ::))
    Right live <- visitOnceCheckedST count !(readSTRef roots) (\j => lookupNatMapOr callers j [])
      | Left _ => pure (Nothing, const Nothing)
    masks <- foldListST (collect live) [] rows
    let projected = if null masks then Nothing else Just (map (projectCalls (factsFrom Nothing m.nextFn masks)) m.fns)
    pure (projected, \fn => map (\i, u => memberVisited live (i + u.ordinal)) (factAt offsets fn))
  where
    collect : VisitedView Nat s -> List (FnId, Maybe CallMask) -> (FnId, Formals demands) ->
              ST s (List (FnId, Maybe CallMask))
    collect live masks (fn, slot) = do
      ps <- projections live slot.first slot.args
      pure $ case ps of
        Rest => masks
        _ => (fn, Just (MaskFor slot.arity slot.args (replace {p=(\k => Projection k slot.args)} (sym slot.width) ps))) :: masks

    projectCalls : MaskTable -> FnGraph -> FnGraph
    projectCalls masks f = { nodes $= map strip, regions $= map binders } f
      where
        binders : RegionNode -> RegionNode
        binders r = if r.rgnId /= f.root then r else
          maybe r (\xs => { args := xs } r) (select masks f.fnId r.args)
        strip : UOpNode -> UOpNode
        strip n = fromMaybe n $ do
          ct <- directCall n
          xs <- select masks ct.callee n.src
          pure (retargetCall n ct.callee xs)

export
prepareDefuncCallsST : VerifiedModule PhPreDefunc imports -> ST s (Either VerifyError (UIRModule, FnId -> Maybe (UOpId -> ST s Bool)))
prepareDefuncCallsST input = do
  let source = input.mod.fns
  Right packed <- ifST (allList packedSource source) (pure (Right source)) (mapCheckedST (\f =>
    ifST (packedSource f) (pure (Right f)) (packSourceST f)) source) | Left err => pure (Left err)
  let owners = filter (anyList (\n => not (null n.src) && isJust (target n)) . (.nodes)) packed
  (projected, captures) <- projectFormals owners (observeCalls ({ fns := packed } input.mod))
  pure (Right (({ fns := fromMaybe packed projected } input.mod), captures))

-- An empty join returning its sole owned parameter is the same exit.
-- Cache each answer, marking a pending chain false so cycles never qualify.
returnsValueST : STFnArena s -> STMap RegionId s Bool -> List RegionNode -> Instruction -> ST s Bool
returnsValueST arena seen rs InstReturn = pure True
returnsValueST arena seen (_ :: rs) (InstJump j) = do
  Nothing <- lookupST seen j | Just result => pure result
  insertST seen j False
  Just join <- lookupRegionST arena j | Nothing => pure False
  let (RgnJoin, [MkBlockArg p _ Owned], [], []) =
        (join.kind, join.args, join.decls, join.stmts) | _ => pure False
  Just exit <- lookupNodeST arena join.term | Nothing => pure False
  let True = exit.src == [p] | False => pure False
  result <- returnsValueST arena seen rs exit.instr
  insertST seen j result
  pure result
returnsValueST _ _ _ _ = pure False

hasCall : FnGraph -> Bool
hasCall f = any (\n => n.op == OpCall) f.nodes

markTailCallsInFnST : STMap FnId s FnGraph -> (f : FnGraph) -> ST s (Maybe FnGraph)
markTailCallsInFnST bodies f =
  ifST (not (hasCall f)) (pure Nothing) $ do
    arena <- loadFnArenaST f
    nCap <- readSTRef arena.nextNode
    rCap <- readSTRef arena.nextRgn
    uses <- countNodeUsesTableST nCap f.nodes
    returns <- computeFnRetRgnsST arena.rgnMap f.regions rCap
    seen <- newSTNatMap rCap
    removed <- newSTBitSet nCap
    edited <- newSTRef False
    forEachST f.regions $ \r => do
      True <- testBitST returns r.rgnId | False => pure ()
      Just rn <- lookupRegionST arena r.rgnId | Nothing => pure ()
      Just term <- lookupNodeST arena rn.term | Nothing => pure ()
      let [v] = term.src | _ => pure ()
      True <- returnsValueST arena seen f.regions term.instr | False => pure ()
      Just 1 <- readIdTable uses v | _ => pure ()
      let True = last' rn.stmts == Just v | False => pure ()
      Just call <- lookupNodeST arena v | Nothing => pure ()
      let InstCall fn place = call.instr | _ => pure ()
      Just callee <- lookupST bodies fn | Nothing => pure ()
      Just cRoot <- pure (fastRootRegion callee) | Nothing => pure ()
      whenST (callee.retTy == f.retTy && length cRoot.args == length call.src) $ do
        putNodeST arena (mkTermNode term.nodeId term.home call.src (InstTailCall fn place)).node
        setBitST removed v
        writeSTRef edited True
    True <- readSTRef edited | False => pure Nothing
    map Just (compactFnArenaST arena removed)

-- Expose tail calls in-place before borrow inference without running a
-- redundant full-module `checkLinked` whose proof would be discarded.
exposeTailCallsST : UIRModule -> ST s UIRModule
exposeTailCallsST m = do
  bodies <- indexFnsST m
  dirty <- newSTRef False
  fns <- mapListST (\f => do
    mEdited <- markTailCallsInFnST bodies f
    whenJustST mEdited (\_ => writeSTRef dirty True)
    pure (fromMaybe f mEdited)) m.fns
  pure (if !(readSTRef dirty) then { fns := fns } m else m)

-- Flat O(1) Linear.ST interprocedural borrow inference

record FnBorrowMeta (0 s : Type) where
  constructor MkFnBorrowMeta
  fg         : FnGraph
  pOff, pLen : Nat
  nodeCap    : Bound Definitions
  nodeTbl    : STMap UOpId s UOpNode
  rootSlots  : STMap UOpId s Nat
  rgnTbl     : STMap RegionId s RegionNode
  mRoot      : Maybe RegionNode
  destructed : STSet UOpId s

record BorrowEnv (0 s : Type) where
  constructor MkBorrowEnv
  borrowLayouts : LayoutTable
  fnSlots    : FnFacts (Nat, Nat, Nat)
  fnMetas    : STVec s (FnBorrowMeta s)
  origBorrow : STBitSet s
  candBorrow : STBitSet s
  clearDeps  : STTable s (List Nat)
  clearWork  : STVec s Nat
  optNotes   : OptNoteLog s
  declineWhy : STTable s OptDeclineReason

enqueueClearWhy : BorrowEnv s -> OptDeclineReason -> Nat -> ST s ()
enqueueClearWhy env why gs = do
  isCand <- testBitST env.candBorrow gs
  whenST isCand $ do
    -- Slots only lose eligibility. Removing the bit claims the work.
    clearBitST env.candBorrow gs
    whenST (optNotesEnabled env.optNotes.cfg) (insertST env.declineWhy gs why)
    ignore (pushSTVec env.clearWork gs)

enqueueClear : BorrowEnv s -> Nat -> ST s ()
enqueueClear env = enqueueClearWhy env DeclBorrowConsumed

addClearDep : BorrowEnv s -> Nat -> Nat -> ST s ()
addClearDep env depGs targetGs = do
  isOrig <- testBitST env.origBorrow depGs
  unlessST isOrig $ do
    isCand <- testBitST env.candBorrow depGs
    ifST isCand
      (modifyST env.clearDeps depGs (\cur => Just (targetGs :: fromMaybe [] cur)))
      (enqueueClearWhy env DeclBorrowConsumed targetGs)

-- Walk `loanParents` from `startId` up to `caller.rootSlots`, failing closed
-- on cycles or any owned/non-root source or slot for which `onRoot` returns `False`.
walkLoanRootsST : BorrowEnv s -> FnBorrowMeta s -> STSet UOpId s -> STVec s UOpId -> STVec s UOpId ->
                  (Nat -> ST s Bool) -> UOpId -> ST s Bool
walkLoanRootsST env caller vis dirty stk onRoot startId = do
  clearSTVec stk; badRef <- newSTRef False
  let add = \u => ifST (u.raw >= caller.nodeCap.limit)
                    (writeSTRef badRef True)
                    (discoverST vis dirty stk u)
  add startId
  _ <- whileFuelST (S caller.nodeCap.size) $ do
    Just cur <- popSTVec stk | Nothing => pure False
    Just nd <- lookupST caller.nodeTbl cur | Nothing => do
      Just slot <- lookupST caller.rootSlots cur | Nothing => writeSTRef badRef True >> pure False
      rOk <- onRoot slot
      unlessST rOk (writeSTRef badRef True)
      pure rOk
    let trk = isTrackedLayoutTy nd.ty env.borrowLayouts
    ifST (not trk || isImmortalVal nd) (pure True) $ case loanParents nd of
      [] => writeSTRef badRef True >> pure False
      roots => forEachST roots add >> pure True
  -- Fail closed if worklist remained non-empty.
  leftover <- popSTVec stk
  clearDirtyBitsST vis dirty
  bad <- readSTRef badRef
  pure (bad || isJust leftover)

-- Follow the same view roots used for local reads. Disqualify `calleeGs`
-- immediately if an owned/non-root source is reachable, else links reached caller params.
linkTailArg : BorrowEnv s -> FnBorrowMeta s -> Nat -> UOpId ->
              STSet UOpId s -> STVec s UOpId -> STVec s UOpId -> STVec s Nat -> ST s ()
linkTailArg env caller calleeGs startId vis dirty stk reached = do
  clearSTVec reached
  bad <- walkLoanRootsST env caller vis dirty stk (\slot => ignore (pushSTVec reached slot) >> pure True) startId
  ifST bad (enqueueClearWhy env DeclBorrowTailCycle calleeGs) $ do
    nR <- lenSTVec reached
    forRangeST 0 nR (\i => do mg <- readSTVec reached i; whenJustST mg (\cgs => addClearDep env cgs calleeGs))

-- Follow field projections back to the owning root slot (cycle-safe via reused dirty-cleared trail).
ownerSlot : FnBorrowMeta s -> STSet UOpId s -> STVec s UOpId -> UOpId -> ST s (Maybe Nat)
ownerSlot meta seen dirty start = do
  clearSTVec dirty
  curRef <- newSTRef start
  outRef <- newSTRef (the (Maybe Nat) Nothing)
  whileFuelST (S meta.nodeCap.size) $ do
    u <- readSTRef curRef
    ifST (u.raw >= meta.nodeCap.limit) (pure False) $ do
      hit <- testBitST seen u
      ifST hit (pure False) $ do
        setBitST seen u
        ignore (pushSTVec dirty u)
        Just nd <- lookupST meta.nodeTbl u | Nothing => do
          r <- lookupST meta.rootSlots u
          writeSTRef outRef r >> pure False
        case (nd.instr, nd.src) of
          (InstField _ _ _, [p]) => writeSTRef curRef p >> pure True
          _ => pure False
  clearDirtyBitsST seen dirty
  readSTRef outRef

-- Direct calls are handled while building the graph. Unresolved ones
-- consume every root just like an instruction without a loan contract.
fixedUses : BorrowEnv s -> FnBorrowMeta s -> STSet UOpId s -> STVec s UOpId -> UOpNode -> ST s ()
fixedUses env meta vis dirty nd = case nd.instr of
  InstExtCall target => fixed (Just (externalModes target (length nd.src)))
  InstJump target => fixed (map (ByArguments . (.args)) !(lookupST meta.rgnTbl target))
  InstReturn => forEachST nd.src (\u => unlessST !(testBitST meta.destructed u) (consume u))
  _ => unlessST (elem nd.op [OpField, OpTag, OpLoad, OpArrayIndex, OpArrayView, OpIsUnique, OpGuard])
                (forEachST nd.src consume)
  where
    consume : UOpId -> ST s ()
    consume u = whenJustST !(lookupST meta.rootSlots u) (enqueueClear env)

    require : OwnershipMode -> UOpId -> ST s ()
    require Borrow _ = pure ()
    require Owned u = consume u
    require Unique u = whenJustST !(ownerSlot meta vis dirty u) (enqueueClear env)

    -- Without a resolved contract no actual may acquire a new loan.
    fixed : Maybe OperandModes -> ST s ()
    fixed Nothing = forEachST nd.src consume
    fixed (Just modes) = foldOperandModes (\_, u, m => require m u) () modes nd.src

checkTailCallArgs : BorrowEnv s -> FnBorrowMeta s -> FnBorrowMeta s ->
                    STSet UOpId s -> STVec s UOpId -> STVec s UOpId -> STVec s Nat ->
                    Nat -> List UOpId -> ST s ()
checkTailCallArgs _ _ _ _ _ _ _ _ [] = pure ()
checkTailCallArgs env caller callee vis dirty stk reached idx (argId :: rest) = do
  whenST (idx < callee.pLen) $ do
    let calleeGs = callee.pOff + idx
    isCand <- testBitST env.candBorrow calleeGs
    whenST isCand (linkTailArg env caller calleeGs argId vis dirty stk reached)
  checkTailCallArgs env caller callee vis dirty stk reached (S idx) rest

-- Only executable callers inform borrowing. Keep detached bodies in the
-- actual module for promise verification. Count each argument occurrence
-- once per site, clearing only touched slots before the next call.
collectAlwaysAliasedST : FnFacts (Nat, Nat, Nat) -> Nat -> List FnGraph -> ST s (STBitSet s)
collectAlwaysAliasedST slots totalSlots fs = do
  shared <- newSTBitSet totalSlots
  alone <- newSTBitSet totalSlots
  counts <- newSTIdTable (foldl spanDefinitions emptyBound fs) (the Nat 0)
  forEachST fs $ \f => forEachST f.nodes $ \n => do
    Just site <- pure (directCall n) | Nothing => pure ()
    False <- pure (site.callee == f.fnId) | True => pure ()
    let (_, off, len) = factAt slots site.callee
    True <- pure (length n.src == len) | False => pure ()
    forEachST n.src (\u => modifyIdTable counts u S)
    _ <- foldListST (\k,u => do
      count <- map (fromMaybe 0) (readIdTable counts u)
      setBitST (if count > 1 then shared else alone) k
      pure (S k)) off n.src
    forEachST n.src (\u => writeIdTable counts u 0)
  forEachBitST alone (clearBitST shared)
  pure shared

-- Rewrapping every field of the same constructor, in order, does not
-- change a cell. An open destination omits a field even when the
-- remaining projections form an unchanged prefix.
changedCell : (UOpNode -> ST s (Maybe UOpNode)) -> STMap UOpId s UOpNode -> UOpId -> UOpNode -> ST s Bool
changedCell source nodes cell nd = case nd.instr of
  InstCon sid cid FreshCell => fields sid cid 0 nd.src
  _ => pure True
  where
    fields : Nat -> Nat -> Nat -> List UOpId -> ST s Bool
    fields _ _ _ [] = pure False
    fields sid cid i (u :: us) = do
      Just actual <- lookupST nodes u | Nothing => pure True
      Just field <- source actual | Nothing => pure True
      if projection (Result field) == Just (cell, sid, cid, i)
         then fields sid cid (S i) us else pure True

-- A call can perform effects yet return one of its inputs unchanged.
-- Only the returned field is identified. The call remains scheduled.
unchangedInput : STMap FnId s FnGraph -> FnGraph -> ST s (Maybe Nat)
unchangedInput bodies f = do
  Just root <- pure (fastRootRegion f) | Nothing => pure Nothing
  Just [v] <- pure (map (.src) (find (\n => n.op == OpReturn) f.nodes)) | _ => pure Nothing
  nodes <- newSTTable (definitionCapacity f)
  forEachST f.nodes (\n => insertST nodes n.nodeId n)
  u <- case !(lookupST nodes v) of
    Just n => do
      h :: _ <- pure n.src | _ => pure v
      Just p <- lookupST nodes h | Nothing => pure v
      pure (maybe v (\(x,_,_,_) => x) (projection (Result p)))
    Nothing => pure v
  Just (i,a) <- pure (parameterAt root u) | Nothing => pure Nothing
  True <- pure (a.argTy == f.retTy) | False => pure Nothing
  True <- allListST (\n => case n.instr of
    InstReturn => do
      [out] <- pure n.src | _ => pure False
      False <- pure (out == u) | True => pure True
      Just made <- lookupST nodes out | Nothing => pure False
      if null made.src then pure False else map not (changedCell (pure . Just) nodes u made)
    InstTailCall k _ => if k == f.fnId then pure (getAt i n.src == Just u) else do
      Just next <- lookupST bodies k | Nothing => pure False
      pure (not (any (\t => t.op == OpReturn || t.op == OpTailCall) next.nodes))
    _ => pure True) f.nodes | False => pure Nothing
  pure (Just i)

data Tour : (0 s : Type) -> Type where
  SingleRegion : Tour s
  MultiRegion  : STIdTable RegionId s Nat -> STIdTable RegionId s Nat -> Tour s

liveReachableFns : (isPrivate : FnId -> Bool) -> (m : UIRModule) -> List FnGraph
liveReachableFns isPrivate m = runST (\s => do
  let seeds = filter (within m.nextFn) (map (.fnId) (filter (not . isPrivate . (.fnId)) m.fns))
  table <- indexFnsST {s} m
  Right live <- visitOnceCheckedST m.nextFn seeds (\fn => case !(lookupST table fn) of
    Nothing => pure []
    Just f => do
      ns <- newSTVec 4
      targetsST f.nodes (\callee => whenST (within m.nextFn callee) (ignore (pushSTVec ns callee)))
      toListSTVec ns)
    | Left _ => pure m.fns
  filterListST (memberVisited live . (.fnId)) m.fns)

buildBorrowEnv : OptNotesConfig -> Demands -> UIRModule -> LayoutTable -> (Nat -> ST s ()) -> ST s (BorrowEnv s, Nat)
buildBorrowEnv noteCfg boundaries mod layouts reserve = do
  let (n, totP, rows) = foldl (\(i, at, acc), f =>
        let arity = f.paramCount in (S i, at + arity, (f.fnId, i, at, arity) :: acc)) (0, 0, []) mod.fns
      fnSlots = factsFrom (n, 0, 0) mod.nextFn rows
  fnMetas <- newSTVec n; origBorrow <- newSTBitSet totP; candBorrow <- newSTBitSet totP
  clearDeps <- newSTTable totP; clearWork <- newSTVec (min totP 64)
  noteLog <- newOptNoteLog noteCfg
  declineWhy <- newSTTable (if optNotesEnabled noteCfg then totP else 0)
  let live = liveReachableFns (privateBoundary boundaries) mod
  alwaysAliased <- collectAlwaysAliasedST fnSlots totP live
  dirty <- newSTVec 16
  conRgnsTbl <- newSTTable layouts.sumCount
  bodies <- indexFnsST mod
  stable <- newSTTable mod.nextFn
  forEachST mod.fns (\fg => do
    let (_, pOff, pLen) = factAt fnSlots fg.fnId
        nCap = definitionCapacity fg
        rCap = regionCapacity fg
    nodeTbl <- newSTTable nCap; rgnTbl <- newSTTable rCap; destr <- newSTBitSet nCap
    destrRgnsTbl <- newSTTable nCap
    -- Clear per-function reuse sum regions.
    nDirty <- lenSTVec dirty
    forRangeST 0 nDirty (\di => do mu <- readSTVec dirty di; whenJustST mu (deleteST conRgnsTbl))
    clearSTVec dirty
    forEachST fg.regions (\rn => insertST rgnTbl rn.rgnId rn)
    mRoot <- lookupST rgnTbl fg.root
    forEachST fg.nodes (\nd => do
      insertST nodeTbl nd.nodeId nd
      case (nd.instr, nd.src) of
        (InstField _ _ _, s :: _) => do
          setBitST destr s
          consNatMap destrRgnsTbl s nd.home
        (InstTag, s :: _) => do
          setBitST destr s
          consNatMap destrRgnsTbl s nd.home
        (InstCon sid cid FreshCell, _) => do
          let Just i = sumSlot sid layouts | Nothing => pure ()
          let Just si = findSum sid layouts | Nothing => pure ()
          True <- pure (si.maxCellBytes > 0) | False => pure ()
          Just c <- pure (findCtor cid si) | Nothing => pure ()
          whenST (not (ctorIsAtom c) && ctorTotalBytes c >= 8) $ do
            prev <- lookupST conRgnsTbl i
            whenST (isNothing prev) (ignore (pushSTVec dirty i))
            insertST conRgnsTbl i (nd :: fromMaybe [] prev)
        _ => pure ())
    slots <- newSTTable nCap
    tour <- buildEulerTourST rCap fg.root fg.regions
    -- A source-linear parameter is consumed once. Only a possible
    -- rebuild of it or one of its fields needs an exclusive input.
    -- Seed that obligation only from the promised roots. Forwarding
    -- through all other parameters is handled by the call graph.
    whenJustST mRoot $ \r => whenST (any ((== Unique) . argMode) r.args) $ do
      let priv = privateBoundary boundaries fg.fnId
          source : UOpNode -> ST s (Maybe UOpNode)
          source n = case n.instr of
            InstCall k _ => do
              slot <- case !(lookupST stable k) of
                Just pos => pure pos
                Nothing => do
                  Just cal <- lookupST bodies k | Nothing => pure Nothing
                  pos <- unchangedInput bodies cal
                  insertST stable k pos
                  pure pos
              maybe (pure Nothing) (lookupST nodeTbl) (slot >>= flip getAt n.src)
            _ => pure (Just n)
          changed : UOpId -> Nat -> ST s Bool
          changed u sid = do
            Just i <- pure (sumSlot sid layouts) | Nothing => pure True
            Just cs <- lookupST conRgnsTbl i | Nothing => pure False
            anyListST (changedCell source nodeTbl u) cs
      _ <- foldListST (\gs,a => do
        whenST (a.argMode == Unique) $ do
          insertST slots a.argId gs
          case a.argTy of
            TSum sid => whenST (not priv || !(changed a.argId sid)) (reserve gs)
            _ => reserve gs
        pure (S gs)) pOff r.args
      let meta = MkFnBorrowMeta fg pOff pLen nCap nodeTbl slots rgnTbl mRoot destr
      vis <- newSTBitSet nCap; trail <- newSTVec 8
      forEachST fg.nodes $ \n => do
        (InstField _ _ _, TSum sid) <- pure (n.instr, n.ty) | _ => pure ()
        Just i <- pure (sumSlot sid layouts) | Nothing => pure ()
        Just cs <- lookupST conRgnsTbl i | Nothing => pure ()
        ds <- lookupNatMapOr destrRgnsTbl n.nodeId []
        True <- hasDominatedConST tour ds (map (.home) cs) | False => pure ()
        True <- changed n.nodeId sid | False => pure ()
        whenJustST !(ownerSlot meta vis trail n.nodeId) reserve
    whenJustST (case fg.retTy of TSum sid => sumSlot sid layouts; _ => Nothing) (\i => do
      Just _ <- lookupST conRgnsTbl i | Nothing => pure ()
      whenST !(freshResultsST layouts fg pLen nodeTbl rgnTbl) (deleteST conRgnsTbl i))
    -- Every declaration contributes its existing loans. Only private
    -- binders can become new loans, since all their callers are visible.
    whenJustST mRoot (\r => initFnSlots noteLog fg.fnName tour origBorrow candBorrow alwaysAliased
                                      destrRgnsTbl conRgnsTbl slots
                                      (canInferBorrow boundaries fg.fnId) 0 pOff r.args)
    ignore (pushSTVec fnMetas (MkFnBorrowMeta fg pOff pLen nCap nodeTbl slots rgnTbl mRoot destr)))
  pure (MkBorrowEnv layouts fnSlots fnMetas origBorrow candBorrow clearDeps clearWork noteLog declineWhy, totP)
  where
    buildEulerTourST : Bound Regions -> RegionId -> List RegionNode -> ST s (Tour s)
    buildEulerTourST _ _ [_] = pure SingleRegion
    buildEulerTourST rCap root rgns = do
      children <- newSTTable rCap
      forEachST rgns (\r => whenJustST r.parent (\p => consNatMap children p r.rgnId))
      tin  <- newSTIdTable rCap (the Nat 0)
      tout <- newSTIdTable rCap (the Nat 0)
      stk  <- newSTVec (S rCap.size)
      clock <- newSTRef (the Nat 1)
      ignore (pushSTVec stk (root, False))
      whileFuelST (S (2 * rCap.size)) $ do
        mTop <- popSTVec stk
        case mTop of
          Nothing => pure False
          Just (rid, True) => do
            t <- readSTRef clock
            writeIdTable tout rid t
            pure True
          Just (rid, False) => do
            seen <- map (fromMaybe 0) (readIdTable tin rid)
            whenST (seen == 0) $ do
              t <- readSTRef clock
              writeIdTable tin rid t
              writeSTRef clock (S t)
              ignore (pushSTVec stk (rid, True))
              cs <- lookupNatMapOr children rid []
              forEachST cs (\c => ignore (pushSTVec stk (c, False)))
            pure True
      pure (MultiRegion tin tout)

    hasDominatedConST : Tour s -> List RegionId -> List RegionId -> ST s Bool
    hasDominatedConST _ [] _ = pure False
    hasDominatedConST _ _ [] = pure False
    hasDominatedConST SingleRegion _ _ = pure True
    hasDominatedConST (MultiRegion tin tout) drs crs =
      anyListST (\cr => do
        ci <- map (fromMaybe 0) (readIdTable tin cr)
        co <- map (fromMaybe 0) (readIdTable tout cr)
        if ci == 0 then pure False else
          anyListST (\dr => do
            di <- map (fromMaybe 0) (readIdTable tin dr)
            do_ <- map (fromMaybe 0) (readIdTable tout dr)
            pure (di > 0 && di <= ci && co <= do_)) drs) crs

    initFnSlots : OptNoteLog s -> String -> Tour s ->
                  STBitSet s -> STBitSet s -> STBitSet s ->
                  STMap UOpId s (List RegionId) -> STTable s (List UOpNode) ->
                  STMap UOpId s Nat -> Bool -> Nat -> Nat -> List BlockArg -> ST s ()
    initFnSlots _ _ _ _ _ _ _ _ _ _ _ _ [] = pure ()
    initFnSlots nlog fnNm tour origB candB aliased dRgns cRgns slots infer idx gs (a :: rest) = do
      insertST slots a.argId gs
      whenST (a.argMode == Borrow) (setBitST origB gs)
      whenST (a.argMode == Owned && not (isStrictlyLinearTy a.argTy) && isTrackedLayoutTy a.argTy layouts) $ do
        ifST (not infer)
          (emitOptNoteST nlog PassBorrow fnNm (SubjParam idx) (OptDeclined DeclBorrowNonPrivate))
          (do okFbip <- case a.argTy of
                TSum sid => do
                  let Just i = sumSlot sid layouts | Nothing => pure False
                  isAliased <- testBitST aliased gs
                  ifST isAliased (pure True) $ do
                    Just crs <- lookupST cRgns i | Nothing => pure True
                    drs <- lookupNatMapOr dRgns a.argId []
                    dom <- hasDominatedConST tour drs (map (.home) crs)
                    whenST dom (emitOptNoteST nlog PassBorrow fnNm (SubjParam idx) (OptDeclined (DeclBorrowFbipReserved sid)))
                    pure (not dom)
                _ => pure True
              whenST okFbip (setBitST candB gs))
      initFnSlots nlog fnNm tour origB candB aliased dRgns cRgns slots infer (S idx) (S gs) rest

-- A private forwarding parameter carries its consumer's obligation back
-- to every actual. Original loans and exported signatures cannot change.
promoteSlots : STBitSet s -> VisitedView Nat s -> Nat -> List BlockArg -> ST s (Maybe (List BlockArg, Nat))
promoteSlots _ _ _ [] = pure Nothing
promoteSlots bits claims i (a :: xs) = do
  rest <- promoteSlots bits claims (S i) xs
  case a of
    MkBlockArg u t@(TSum _) Unique =>
      ifST !(memberVisited claims i) (pure (map (\(ys,n) => (a :: ys,n)) rest))
        (pure (Just (MkBlockArg u t Owned :: maybe xs fst rest, maybe 0 snd rest)))
    MkBlockArg u t Owned => do
      unique <- case t of
        TSum _ => memberVisited claims i
        _ => pure False
      loan <- testBitST bits i
      True <- pure (unique || loan) | False => pure (map (\(ys, n) => (a :: ys, n)) rest)
      let updated = MkBlockArg u t (if unique then Unique else Borrow)
          count : Nat = if unique then 0 else 1
      pure $ Just $ case rest of
        Nothing => (updated :: xs, count)
        Just (ys, n) => (updated :: ys, count + n)
    _ => pure (map (\(ys, n) => (a :: ys, n)) rest)

applyBorrowToFn : STBitSet s -> VisitedView Nat s -> FnBorrowMeta s -> ST s (FnGraph, Nat)
applyBorrowToFn candBorrow claims meta = do
  let Just root = meta.mRoot | Nothing => pure (meta.fg, 0)
  Just (args, n) <- promoteSlots candBorrow claims meta.pOff root.args
    | Nothing => pure (meta.fg, 0)
  let replaceRoot : RegionNode -> RegionNode
      replaceRoot r = if r.rgnId == root.rgnId then { args := args } root else r
  pure ({ regions $= map replaceRoot } meta.fg, n)

||| The slot index and its rewritten callers leave inference together.
export
data CalleeModes = Resolved (List FnGraph) (ById FnId (Ty, List BlockArg, List (UOpId, Nat)))

export calleeBodies : CalleeModes -> List FnGraph
calleeBodies (Resolved fs _) = fs

export
calleeRetTy : FnId -> CalleeModes -> Maybe Ty
calleeRetTy fn (Resolved _ rows) = map (\(ty, _, _) => ty) (atId fn rows)

export
calleeArgs : FnId -> CalleeModes -> Maybe (List BlockArg)
calleeArgs fn (Resolved _ rows) = map (\(_, args, _) => args) (atId fn rows)

export
calleeParamCtors : FnId -> CalleeModes -> List (UOpId, Nat)
calleeParamCtors fn (Resolved _ rows) = maybe [] (\(_, _, tags) => tags) (atId fn rows)

-- Keep inherited modes only at unchanged interfaces. A replacement
-- never inherits a one-constructor fact from its predecessor.
export
patchModes : UIRModule -> CalleeModes -> List FnGraph -> CalleeModes
patchModes m (Resolved _ existing) input =
  let changed = (runST (\s => exposeTailCallsST {s} ({fns := input} m))).fns
      row : FnGraph -> (FnId, Ty, List BlockArg, List (UOpId,Nat))
      row = \f => (f.fnId, (f.retTy,fromMaybe [] f.rootArgs,[]))
      wanted = concatMap (mapMaybe (map (.callee) . directCall) . (.nodes)) changed
      inherited : FnId -> Maybe (FnId, Ty, List BlockArg, List (UOpId,Nat))
      inherited k = (k,) <$> atId k existing
  in Resolved changed (byIdFromPairs (mapMaybe inherited wanted ++ map row changed))

-- An acyclic tail call passing an owned local value to a read-only callee's
-- borrowed parameter is demoted to Call + Return so Perceus frees the value
-- once in the caller instead of blocking borrow inference across the callee.
demoteAcyclicTailCalls : BorrowEnv s -> STIdTable Nat s Nat -> STBitSet s -> STBitSet s -> (FnId -> Bool) ->
                         Nat -> FnBorrowMeta s -> FnGraph -> ST s FnGraph
demoteAcyclicTailCalls env sccOf cyclic finalBorrow protected fi meta fg =
  ifST (not (any (\n => n.op == OpTailCall) fg.nodes)) (pure fg) $ do
    callerScc <- readIdTableOr sccOf fi 0
    scratchRef <- newSTRef (the (Maybe (STSet UOpId s, STVec s UOpId, STVec s UOpId)) Nothing)
    arenaRef <- newSTRef (the (Maybe (STFnArena s)) Nothing)
    let getScratch : ST s (STSet UOpId s, STVec s UOpId, STVec s UOpId)
        getScratch = do
          Nothing <- readSTRef scratchRef | Just sc => pure sc
          vis <- newSTBitSet meta.nodeCap; dirty <- newSTVec 16; stk <- newSTVec 16
          let sc = (vis, dirty, stk)
          writeSTRef scratchRef (Just sc)
          pure sc
        checkArgs : STSet UOpId s -> STVec s UOpId -> STVec s UOpId -> Nat -> List UOpId -> Nat -> ST s Bool
        checkArgs _ _ _ _ [] _ = pure False
        checkArgs vis dirty stk cOff (u :: us) rem =
          if rem == 0 then pure False
          else do
            isBor <- testBitST finalBorrow cOff
            bad <- ifST isBor (walkLoanRootsST env meta vis dirty stk (testBitST finalBorrow) u) (pure False)
            ifST bad (pure True) (checkArgs vis dirty stk (S cOff) us (minus rem 1))
    forEachST fg.nodes (\nd => case nd.instr of
      InstTailCall callee place => do
        let (cfi, _, _) = factAt env.fnSlots callee
        calleeScc <- readIdTableOr sccOf cfi 0
        isRec <- testBitST cyclic cfi
        whenST (callerScc /= calleeScc && isRec && not (protected callee)) $
          whenJustST !(readSTVec env.fnMetas cfi) (\cMeta =>
            unlessST (hasUniqueSumParam cMeta.fg) $ do
              (vis, dirty, stk) <- getScratch
              whenST !(checkArgs vis dirty stk cMeta.pOff nd.src cMeta.pLen) $ do
                arena <- case !(readSTRef arenaRef) of
                  Just a => pure a
                  Nothing => do a <- loadFnArenaST fg; writeSTRef arenaRef (Just a); pure a
                ignore (demoteTailCallST arena nd.home nd.nodeId callee place cMeta.fg.retTy nd.src))
      _ => pure ())
    maybe (pure fg) freezeFnArenaST !(readSTRef arenaRef)

data ParamTag = TagUnseen | TagKnown Nat | TagMixed

-- Borrowing a fresh value across a returned call would require a drop on
-- the way back. Expose transfers on the very graph whose formals survived.
export
preparedCallsWithNotes : RustRegistry -> OptNotesConfig -> (FnId -> Bool) -> LayoutTable ->
                         Demands -> Either VerifyError (CalleeModes, Nat, List OptNote)
preparedCallsWithNotes _ noteCfg protected layouts boundaries = runST (\s => do
    (projected, _) <- projectFormals {s} [] boundaries
    let input = demandProgram boundaries
        preparedIn = case projected of Nothing => input; Just fs => { fns := fs } input
    mod <- exposeTailCallsST preparedIn
    exclSeeds <- newSTVec 16
    let reserve : Nat -> ST s ()
        reserve k = ignore (pushSTVec exclSeeds k)
    (env, totP) <- buildBorrowEnv {s} noteCfg boundaries mod layouts reserve
    nFns <- lenSTVec env.fnMetas
    cg <- computeCallGraphST mod
    hasNonTail <- newSTBitSet nFns
    selfRec <- newSTBitSet nFns
    paramTag <- newSTArray {s} totP TagUnseen
    forwarded <- newSTTable {a = List Nat} totP
    let linkArgs : Bool -> FnBorrowMeta s -> STSet UOpId s -> STVec s UOpId -> Nat -> List BlockArg -> List UOpId -> ST s ()
        linkArgs _ _ _ _ _ [] _ = pure ()
        linkArgs _ _ _ _ _ _ [] = pure ()
        linkArgs self caller vis dirty gs (a :: as) (u :: us) = do
          let isUniq = a.argMode == Unique
          mOwner <- ownerSlot caller vis dirty u
          ifST isUniq (whenJustST mOwner (enqueueClear env))
            (whenJustST mOwner (\k => whenST !(testBitST env.candBorrow k) (addClearDep env gs k)))
          let sumInfo = case a.argTy of
                TSum sid => if self && u == a.argId then Nothing else Just sid
                _ => Nothing
          whenST (isUniq || isJust sumInfo) $ do
            whenJustST sumInfo (\sid => do
              whenJustST mOwner (\k => modifyST forwarded gs (\xs => Just (k :: fromMaybe [] xs)))
              cur <- map (fromMaybe TagMixed) (readSTArrayNat paramTag gs)
              case cur of
                TagMixed => pure ()
                _ => do
                  mNd <- lookupST caller.nodeTbl u
                  writeSTArrayNat paramTag gs $ case mNd >>= matchConOrAtom of
                    Just (s, c) =>
                      if s /= sid then TagMixed
                      else case cur of
                        TagUnseen => TagKnown c
                        TagKnown prev => if prev == c then TagKnown c else TagMixed
                        TagMixed => TagMixed
                    Nothing => TagMixed)
          linkArgs self caller vis dirty (S gs) as us
    forRangeST 0 nFns (\fi => whenJustST !(readSTVec env.fnMetas fi) (\meta => do
      vis <- newSTBitSet meta.nodeCap
      dirty <- newSTVec 8
      unlessST (privateBoundary boundaries meta.fg.fnId) $
        forRangeST 0 meta.pLen (\pi => writeSTArrayNat paramTag (meta.pOff + pi) TagMixed)
      forEachST meta.fg.nodes (\nd => do
        Just ct <- pure (directCall nd) | Nothing => fixedUses env meta vis dirty nd
        let (cfi, _, _) = factAt env.fnSlots ct.callee
        whenST (fi == cfi) (setBitST selfRec fi)
        Just callee <- readSTVec env.fnMetas cfi | Nothing => fixedUses env meta vis dirty nd
        whenST (ct.kind == DirectCall) (setBitST hasNonTail cfi)
        True <- pure (length nd.src == callee.pLen) | False => do
          forRangeST 0 callee.pLen (\pi => writeSTArrayNat paramTag (callee.pOff + pi) TagMixed)
          fixedUses env meta vis dirty nd
        linkArgs (fi == cfi) meta vis dirty callee.pOff (maybe [] (.args) callee.mRoot) nd.src)))
    eSeeds <- toListSTVec exclSeeds
    claims <- case !(visitOnceCheckedST totP eSeeds (\gs => do
      enqueueClear env gs
      map (fromMaybe []) (lookupST forwarded gs))) of
      Left _  => forRangeST 0 totP (enqueueClear env) >> pure Nothing
      Right view => pure (Just view)
    sccOf <- newSTIdTable nFns (the Nat 0)
    cyclic <- newSTBitSet nFns
    sccIdRef <- newSTRef (the Nat 0)
    forEachST cg.sccs (\fnPart => do
      sid <- readSTRef sccIdRef; writeSTRef sccIdRef (S sid)
      let part = map (\fn => fst (factAt env.fnSlots fn)) fnPart
          multi = case part of (_ :: _ :: _) => True; _ => False
      forEachST part (\fi => do
        writeIdTable sccOf fi sid
        isSelf <- testBitST selfRec fi
        hasNT <- testBitST hasNonTail fi
        whenST (multi || isSelf || hasNT) (setBitST cyclic fi)))
    forRangeST 0 nFns (\fi => do
      mMeta <- readSTVec env.fnMetas fi
      whenJustST mMeta (\meta => do
        callerScc <- readIdTableOr sccOf fi 0
        vis <- newSTBitSet meta.nodeCap; dirty <- newSTVec 16; stk <- newSTVec 16; reached <- newSTVec 8
        forEachST meta.fg.nodes (\nd => case nd.instr of
          InstTailCall callee _ => do
            let (cfi, _, _) = factAt env.fnSlots callee
            calleeScc <- readIdTableOr sccOf cfi 0
            isRec <- testBitST cyclic cfi
            mCallee <- readSTVec env.fnMetas cfi
            whenJustST mCallee (\cMeta =>
              whenST (callerScc == calleeScc || not isRec || protected callee || hasUniqueSumParam cMeta.fg) $
                checkTailCallArgs env meta cMeta vis dirty stk reached 0 nd.src)
          _ => pure ())))
    whileFuelST (S totP) $ do
      mDep <- popSTVec env.clearWork
      case mDep of
        Nothing    => pure False
        Just depGs => do mTs <- lookupST env.clearDeps depGs; whenJustST mTs (\ts => forEachST ts (enqueueClear env)); pure True
    finalBorrow <- newSTBitSet totP
    unionInPlaceST finalBorrow env.origBorrow
    unionInPlaceST finalBorrow env.candBorrow
    outFns <- newSTVec nFns; totCnt <- newSTRef (the Nat 0)
    rowsVec <- newSTVec nFns
    let collectTags : Nat -> List BlockArg -> ST s (List (UOpId, Nat))
        collectTags _ [] = pure []
        collectTags gs (a :: as) = do
          rest <- collectTags (S gs) as
          t <- map (fromMaybe TagMixed) (readSTArrayNat paramTag gs)
          pure (case t of TagKnown c => (a.argId, c) :: rest; _ => rest)
    forRangeST 0 nFns (\fi => do
      mMeta <- readSTVec env.fnMetas fi
      whenJustST mMeta (\meta => do
        whenST (optNotesMatches noteCfg meta.fg.fnName) $
          forRangeST 0 meta.pLen (\pi => do
            let gs = meta.pOff + pi
            isB <- testBitST env.candBorrow gs
            ifST isB
              (emitOptNoteST env.optNotes PassBorrow meta.fg.fnName (SubjParam pi) (OptApplied AppBorrowInferred))
              (whenJustST !(lookupST env.declineWhy gs) (\why =>
                emitOptNoteST env.optNotes PassBorrow meta.fg.fnName (SubjParam pi) (OptDeclined why))))
        (fg1, c) <- case claims of
          Just view => if privateBoundary boundaries meta.fg.fnId
                         then applyBorrowToFn env.candBorrow view meta
                         else pure (meta.fg, 0)
          Nothing => pure (meta.fg, 0)
        fg2 <- demoteAcyclicTailCalls env sccOf cyclic finalBorrow protected fi meta fg1
        whenJustST fg2.rootArgs $ \args => do
          tags <- collectTags meta.pOff args
          ignore (pushSTVec rowsVec (fg2.fnId, (fg2.retTy, args, tags)))
        ignore (pushSTVec outFns fg2)
        modifySTRef totCnt (+ c)))
    fns' <- toListSTVec outFns; cnt <- readSTRef totCnt
    calls <- byIdFromPairs <$> toListSTVec rowsVec
    notes <- readOptNotesST env.optNotes
    pure (Right (Resolved fns' calls, cnt, notes)))
