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
import UOp.Pass
import UOp.Pass.Demand
import UOp.Pass.InlineEnv
import UOp.Pass.InlineGraph
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.TailLoop
import UOp.Pass.TailTrmc

%hide Prelude.(>>)
%default total

||| Constructor facts used both to select a reuse size and to unpack a unique cell.
public export
findKnownCtorIdST : SumLayoutInfo -> (UOpId -> ST s (Maybe UOpNode)) -> (RegionId -> ST s (Maybe RegionNode)) ->
                    Nat -> RegionId -> UOpId -> ST s (Maybe Nat)
findKnownCtorIdST si nodeAt regionAt maxSteps start val = do
  producer <- nodeAt val
  case map (.instr) producer of
   Just (InstCon _ cid _) => pure (Just cid)
   Just (InstReuse _ cid _) => pure (Just cid)
   _ => case si.ctors of
    [only] => pure (Just only.ctorId)
    _ => ascend maxSteps start
  where
    atParent : RegionId -> RegionId -> ST s (Maybe Nat)
    atParent pr cur = do
      Just parent <- regionAt pr | Nothing => pure Nothing
      Just candidate <- nodeAt parent.term | Nothing => pure Nothing
      let (_, [sc], InstSwitch arms defR) = viewNode candidate | _ => pure Nothing
      Just candidate <- nodeAt sc | Nothing => pure Nothing
      let (_, [x], InstTag) = viewNode candidate | _ => pure Nothing
      ifST (x == val) (pure (armCtor (length si.ctors) cur arms defR)) (pure Nothing)
    fieldCtor : List UOpId -> Maybe Nat -> ST s (Maybe Nat)
    fieldCtor [] found = pure found
    fieldCtor (u :: us) found = do
      Just n <- nodeAt u | Nothing => fieldCtor us found
      case (n.instr, n.src) of
        (InstField sid cid _, [x]) =>
          if sid == si.sumId && x == val then case found of
            Nothing => fieldCtor us (Just cid)
            Just prev => if prev == cid then fieldCtor us found else pure Nothing
          else fieldCtor us found
        _ => fieldCtor us found

    ascend : Nat -> RegionId -> ST s (Maybe Nat)
    ascend Z _ = pure Nothing
    ascend (S k) cur = do
      Just rn <- regionAt cur | Nothing => pure Nothing
      let Just pr = rn.parent | Nothing => fieldCtor rn.stmts Nothing
      Nothing <- atParent pr cur | Just cid => pure (Just cid)
      Nothing <- fieldCtor rn.stmts Nothing | Just cid => pure (Just cid)
      ascend k pr

public export isPerceusTrackedTy : Ty -> Bool
isPerceusTrackedTy (THolePtr _) = False
isPerceusTrackedTy TReuseTok    = False
isPerceusTrackedTy t            = isManagedTy t

public export dropKindForTy : Ty -> DropKind
dropKindForTy TReuseTok = DropMaybeToken
dropKindForTy _         = DropFull

public export data ValOwnKind = VOUnmanaged | VOOwned | VOBorrowed | VOBorrowedView

public export
Eq ValOwnKind where
  VOUnmanaged    == VOUnmanaged    = True
  VOOwned        == VOOwned        = True
  VOBorrowed     == VOBorrowed     = True
  VOBorrowedView == VOBorrowedView = True
  _              == _              = False

public export
Show ValOwnKind where
  show VOUnmanaged    = "Unmanaged"
  show VOOwned        = "Owned"
  show VOBorrowed     = "Borrowed"
  show VOBorrowedView = "BorrowedView"

||| Whether a value of type `t` requires Perceus RC tracking under `layouts`.
||| Pure-atom sum types and all-scalar inline sums (`needsRC == False`) need zero RC.
public export
isTrackedLayoutTy : Ty -> LayoutTable -> Bool
isTrackedLayoutTy t layouts =
  if not (isPerceusTrackedTy t) then False
  else case t of
    TSum sid    => case findSum sid layouts of Just si => si.needsRC; Nothing => True
    TProd elems => anyTracked elems
    _           => True
  where
    anyTracked : List Ty -> Bool
    anyTracked [] = False
    anyTracked (e :: es) = isTrackedLayoutTy e layouts || anyTracked es

||| Tokens and destinations have a lifetime even when no automatic
||| retain or release is emitted for them.
export
requiresCredit : LayoutTable -> Ty -> Bool
requiresCredit layouts ty = isStrictlyLinearTy ty || isTrackedLayoutTy ty layouts

public export
anyInBitSetST : STSet (Id space) s -> List (Id space) -> ST s Bool
anyInBitSetST bs = anyListST (testBitST bs)

public export
clearDirtyBitsST : STSet (Id space) s -> STVec s (Id space) -> ST s ()
clearDirtyBitsST bs dirty = do
  n <- lenSTVec dirty
  forRangeST 0 n (\i => do mu <- readSTVec dirty i; whenJustST mu (clearBitST bs))
  clearSTVec dirty

-- Only IDs set in this scope contribute to its clearing cost.
markDirtyST : STSet (Id space) s -> STVec s (Id space) -> Id space -> ST s ()
markDirtyST seen dirty u = do
  setBitST seen u
  _ <- pushSTVec dirty u
  pure ()

-- Claim the node before pushing. A shared operand may occur arbitrarily
-- often but a closure now contains at most one work item per node.
export
discoverST : STSet (Id space) s -> STVec s (Id space) -> STVec s (Id space) -> Id space -> ST s ()
discoverST seen dirty pending u = do
  False <- testBitST seen u | True => pure ()
  markDirtyST seen dirty u
  _ <- pushSTVec pending u
  pure ()

-- Each occurrence keeps its formal alive until its exact receiving slot
-- disappears. A forwarding cycle with no initial deletion stays intact.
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

0 protect : BlockArg -> List BlockArg -> List BlockArg
protect x rest = if omissible x then rest else x :: rest

0 obligations : List BlockArg -> List BlockArg
obligations [] = []
obligations (x :: xs) = protect x (obligations xs)

0 ignored : (x : BlockArg) -> (xs : List BlockArg) ->
            omissible x = True -> xs = protect x xs
ignored x xs permit with (omissible x)
  ignored x xs Refl | True = Refl
  ignored x xs Refl | False impossible

-- Every borrow, exclusive argument and linear token survives in order.
0 preservesObligations : (xs : List BlockArg) -> (ps : Projection (length xs) xs) ->
                         obligations (project xs ps) = obligations xs
preservesObligations xs Rest = Refl
preservesObligations (x :: xs) (Save ps) =
  cong (protect x) (preservesObligations xs ps)
preservesObligations (x :: xs) (Omit permit ps) =
  trans (preservesObligations xs ps) (ignored x (obligations xs) permit)

omitSlot : (b : BlockArg) -> Projection n bs -> Projection (S n) (b :: bs)
omitSlot b ps with (omissible b) proof permit
  _ | True = Omit permit ps
  _ | False = Save ps

projections : STWorklist Nat s VisitOnce -> Nat -> (xs : List BlockArg) -> ST s (Projection (length xs) xs)
projections _ _ [] = pure Rest
projections dead i (x :: xs) = do
  more <- projections dead (S i) xs
  if !(isVisited dead i) then pure (omitSlot x more)
    else pure (case more of Rest => Rest; _ => Save more)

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

-- Only operands of linked direct transfers may disappear. Other uses keep
-- their full count, including captures, ordered effects and explicit drops.
usesOf : FnFacts (Maybe (Formals d)) -> STIdTable Nat s Nat -> STNatMap s (List Nat) -> FnGraph -> ST s ()
usesOf formals uses callers f = do
  Just root <- pure (factAt formals f.fnId) | Nothing => pure ()
  ids <- newSTNatMap (definitionCapacity f)
  -- Protected positions keep an irreducible use. A forwarding caller
  -- cannot lose its actual while the receiving formal still exists.
  _ <- foldListST (\k, a => do
    insertNatMap ids a.argId k
    unlessST (omissible a) (modifyIdTable uses k S)
    pure (S k)) root.first root.args
  forEachST f.nodes $ \n => do
    let dst = do
          ct <- directCall n
          target <- factAt formals ct.callee
          if length n.src == target.arity then Just target.first else Nothing
    _ <- foldListST (\pos, u => do
      Just k <- lookupNatMap ids u | Nothing => pure (map S pos)
      modifyIdTable uses k S
      whenJustST pos (\j => consNatMap callers j k)
      pure (map S pos)) dst n.src
    pure ()

projectFormals : Demands -> ST s (Maybe (List FnGraph))
projectFormals demands =
  let m = demandProgram demands
      (rows, count) = indexFormals demands
  in if null rows then pure Nothing else do
    uses <- newSTIdTable count Z
    callers <- newSTNatMap count
    forEachST m.fns (usesOf (factsFrom Nothing m.nextFn (map (map Just) rows)) uses callers)
    dead <- newVisitWorklist count
    forRangeST 0 count (\k => do
      Just 0 <- readIdTable uses k | _ => pure ()
      _ <- pushWorklist dead k; pure ())
    drainVisitOnce dead $ \j => do
      edges <- lookupNatMapOr callers j []
      forEachST edges $ \k => do
        Just (S n) <- readIdTable uses k | _ => pure ()
        writeIdTable uses k n
        whenST (n == 0) (do _ <- pushWorklist dead k; pure ())
    masks <- foldListST (collect dead) [] rows
    pure (if null masks then Nothing else Just (map (projectCalls (factsFrom Nothing m.nextFn masks)) m.fns))
  where
    collect : STWorklist Nat s VisitOnce -> List (FnId, Maybe CallMask) -> (FnId, Formals demands) ->
              ST s (List (FnId, Maybe CallMask))
    collect dead masks (fn, slot) = do
      ps <- projections dead slot.first slot.args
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
prepareDefuncCallsST : VerifiedModule PhPreDefunc imports -> ST s (Either VerifyError UIRModule)
prepareDefuncCallsST input = do
  let source = input.mod.fns
  Right packed <- ifST (allList packedSource source) (pure (Right source)) (mapCheckedST (\f =>
    ifST (packedSource f) (pure (Right f)) (packSourceST f)) source) | Left err => pure (Left err)
  projected <- projectFormals (observeCalls ({ fns := packed } input.mod))
  pure (Right ({ fns := fromMaybe packed projected } input.mod))

-- An empty join returning its sole owned parameter is the same exit.
-- Cache each answer, marking a pending chain false so cycles never qualify.
returnsValueST : STFnArena s -> STMap RegionId s Bool -> List RegionNode -> Instruction -> ST s Bool
returnsValueST arena seen rs InstReturn = pure True
returnsValueST arena seen (_ :: rs) (InstJump j) = do
  Nothing <- lookupNatMap seen j | Just result => pure result
  insertNatMap seen j False
  Just join <- lookupRegionST arena j | Nothing => pure False
  let (RgnJoin, [MkBlockArg p _ Owned], [], []) =
        (join.kind, join.args, join.decls, join.stmts) | _ => pure False
  Just exit <- lookupNodeST arena join.term | Nothing => pure False
  let True = exit.src == [p] | False => pure False
  result <- returnsValueST arena seen rs exit.instr
  insertNatMap seen j result
  pure result
returnsValueST _ _ _ _ = pure False

hasCall : FnGraph -> Bool
hasCall f = any (\n => n.op == OpCall) f.nodes

data CallSite : (0 f : FnGraph) -> Type where
  HasSite : (0 seen : hasCall f = True) -> CallSite f

inspectCalls : (f : FnGraph) -> ST s (Verdict (hasCall f = False) (CallSite f))
inspectCalls f = pure (case decideBool (hasCall f) of
  IsFalse none => Reuse none
  IsTrue seen => Run (HasSite seen))

markTailCallsInFnST : STMap FnId s FnGraph -> (f : FnGraph) -> CallSite f ->
                      ST s (Edit (Just layouts) PhPostArrays plain f)
markTailCallsInFnST bodies f (HasSite _) = do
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
    let InstCall fn = call.instr | _ => pure ()
    Just callee <- lookupST bodies fn | Nothing => pure ()
    whenST (callee.retTy == f.retTy && callee.paramCount == length call.src) $ do
      putNodeST arena (mkTermNode term.nodeId term.home call.src (InstTailCall fn)).node
      setBitST removed v
      writeSTRef edited True
  True <- readSTRef edited | False => pure keep
  pure (offer !(compactFnArenaST arena removed))

exposeTailCalls : (0 src : SourceGraph hw imports) -> (0 layouts : LayoutTable) -> (m : UIRModule) ->
                  ST s (Completed src (Just layouts) PhPostArrays m)
exposeTailCalls src layouts m = do
  bodies <- indexFnsST m
  sweep {stable = \f => hasCall f = False} {task = CallSite}
        src (Just layouts) PhPostArrays m inspectCalls (markTailCallsInFnST bodies) (\_ => pure ())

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
    _ <- pushSTVec env.clearWork gs
    pure ()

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

-- Walk `loanParents` from `startId` up to `caller.rootSlots`, rejecting any
-- owned/non-root source or slot for which `onRoot` returns `False`.
walkLoanRootsST : BorrowEnv s -> FnBorrowMeta s -> STSet UOpId s -> STVec s UOpId -> STVec s UOpId ->
                  (Nat -> ST s Bool) -> UOpId -> ST s Bool
walkLoanRootsST env caller vis dirty stk onRoot startId = do
  clearSTVec stk; badRef <- newSTRef False
  let add = discoverST vis dirty stk
  add startId
  whileFuelST caller.nodeCap.size $ do
    Just cur <- popSTVec stk | Nothing => pure False
    Just nd <- lookupST caller.nodeTbl cur | Nothing => do
      Just slot <- lookupST caller.rootSlots cur | Nothing => writeSTRef badRef True >> pure False
      ok <- onRoot slot
      unlessST ok (writeSTRef badRef True)
      pure ok
    let trk = isTrackedLayoutTy nd.ty env.borrowLayouts
    ifST (not trk || isImmortalVal nd) (pure True) $ case loanParents nd of
      [] => writeSTRef badRef True >> pure False
      roots => forEachST roots add >> pure True
  clearDirtyBitsST vis dirty
  readSTRef badRef

-- Follow the same view roots used for local reads. Disqualify `calleeGs`
-- immediately if an owned/non-root source is reachable, else links reached caller params.
linkTailArg : BorrowEnv s -> FnBorrowMeta s -> Nat -> UOpId ->
              STSet UOpId s -> STVec s UOpId -> STVec s UOpId -> STVec s Nat -> ST s ()
linkTailArg env caller calleeGs startId vis dirty stk reached = do
  clearSTVec reached
  bad <- walkLoanRootsST env caller vis dirty stk (\slot => do _ <- pushSTVec reached slot; pure True) startId
  ifST bad (enqueueClearWhy env DeclBorrowTailCycle calleeGs) $ do
    nR <- lenSTVec reached
    forRangeST 0 nR (\i => do mg <- readSTVec reached i; whenJustST mg (\cgs => addClearDep env cgs calleeGs))

-- A forwarding call may hide the eventual exclusive consumer. Its credit
-- must survive all the way back through projections to the original owner.
ownerSlot : FnBorrowMeta s -> List UOpNode -> UOpId -> ST s (Maybe Nat)
ownerSlot meta [] u = lookupST meta.rootSlots u
ownerSlot meta (_ :: fuel) u = do
  Just nd <- lookupST meta.nodeTbl u | Nothing => lookupST meta.rootSlots u
  case (nd.instr, nd.src) of
    (InstField _ _ _, [p]) => ownerSlot meta fuel p
    _ => pure Nothing

-- Direct calls are handled while building the graph. Unresolved ones
-- consume every root just like an instruction without a loan contract.
fixedUses : BorrowEnv s -> FnBorrowMeta s -> UOpNode -> ST s ()
fixedUses env meta nd = case nd.instr of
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
    require Unique u = whenJustST !(ownerSlot meta meta.fg.nodes u) (enqueueClear env)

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
  counts <- newSTIdTable (foldl (foldDefinitions (\end,u,_ => widen end u)) emptyBound fs) (the Nat 0)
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

buildBorrowEnv : OptNotesConfig -> Demands -> UIRModule -> LayoutTable -> ST s (BorrowEnv s, Nat)
buildBorrowEnv noteCfg boundaries mod layouts = do
  let (n, totP, rows) = foldl (\(i, at, acc), f =>
        let arity = f.paramCount in (S i, at + arity, (f.fnId, i, at, arity) :: acc)) (0, 0, []) mod.fns
      fnSlots = factsFrom (n, 0, 0) mod.nextFn rows
  fnMetas <- newSTVec n; origBorrow <- newSTBitSet totP; candBorrow <- newSTBitSet totP
  clearDeps <- newSTTable totP; clearWork <- newSTVec (min totP 64)
  noteLog <- newOptNoteLog noteCfg
  declineWhy <- newSTTable (if optNotesEnabled noteCfg then totP else 0)
  let live = retireDetached (RetireForBorrow (boundaries, const True, mod))
  alwaysAliased <- collectAlwaysAliasedST fnSlots totP live.fns
  dirty <- newSTVec 16
  conRgnsTbl <- newSTTable layouts.sumCount
  forEachST mod.fns (\fg => do
    let (_, pOff, pLen) = factAt fnSlots fg.fnId
        nCap = definitionCapacity fg
        rLim = S (length fg.regions)
    nodeTbl <- newSTTable nCap; rgnTbl <- newSTTable (regionCapacity fg); destr <- newSTBitSet nCap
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
          modifyST destrRgnsTbl s (\cur => Just (nd.home :: fromMaybe [] cur))
        (InstTag, s :: _) => setBitST destr s
        (InstCon sid cid FreshCell, _) => do
          let Just (Element i inside) = sumPosition sid layouts | Nothing => pure ()
          let si = index1 layouts.bySlot (natToFinLT i {prf = inside})
          True <- pure (si.maxCellBytes > 0) | False => pure ()
          Just c <- pure (findCtor cid si) | Nothing => pure ()
          whenST (not (ctorIsAtom c) && ctorTotalBytes c >= 8) $ do
            prev <- lookupST conRgnsTbl i
            whenST (isNothing prev) (ignore (pushSTVec dirty i))
            insertST conRgnsTbl i (nd.home :: fromMaybe [] prev)
        _ => pure ())
    whenJustST (case fg.retTy of TSum sid => sumSlot sid layouts; _ => Nothing) (\i => do
      Just _ <- lookupST conRgnsTbl i | Nothing => pure ()
      whenST !(freshResultsST layouts fg pLen nodeTbl rgnTbl) (deleteST conRgnsTbl i))
    slots <- newSTTable nCap
    -- Every declaration contributes its existing loans. Only private
    -- binders can become new loans, since all their callers are visible.
    whenJustST mRoot (\r => initFnSlots noteLog fg.fnName rLim rgnTbl origBorrow candBorrow alwaysAliased
                                      destrRgnsTbl conRgnsTbl slots
                                      (canInferBorrow boundaries fg.fnId) 0 pOff r.args)
    _ <- pushSTVec fnMetas (MkFnBorrowMeta fg pOff pLen nCap nodeTbl slots rgnTbl mRoot destr); pure ())
  pure (MkBorrowEnv layouts fnSlots fnMetas origBorrow candBorrow clearDeps clearWork noteLog declineWhy, totP)
  where
    hasDominatedConST : Nat -> STMap RegionId s RegionNode -> List RegionId -> List RegionId -> ST s Bool
    hasDominatedConST _ _ [] _ = pure False
    hasDominatedConST _ _ _ [] = pure False
    hasDominatedConST rLim rm drs crs =
      anyListST (\cr => anyListST (\dr => isRgnDescendantST rLim rm cr dr) drs) crs

    initFnSlots : OptNoteLog s -> String -> Nat -> STMap RegionId s RegionNode ->
                  STBitSet s -> STBitSet s -> STBitSet s ->
                  STMap UOpId s (List RegionId) -> STTable s (List RegionId) ->
                  STMap UOpId s Nat -> Bool -> Nat -> Nat -> List BlockArg -> ST s ()
    initFnSlots _ _ _ _ _ _ _ _ _ _ _ _ _ [] = pure ()
    initFnSlots nlog fnNm rLim rgnTbl origB candB aliased dRgns cRgns slots infer idx gs (a :: rest) = do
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
                    dom <- hasDominatedConST rLim rgnTbl drs crs
                    whenST dom (emitOptNoteST nlog PassBorrow fnNm (SubjParam idx) (OptDeclined (DeclBorrowFbipReserved sid)))
                    pure (not dom)
                _ => pure True
              whenST okFbip (setBitST candB gs))
      initFnSlots nlog fnNm rLim rgnTbl origB candB aliased dRgns cRgns slots infer (S idx) (S gs) rest

-- The final edit can only turn Owned into Borrow. It preserves the
-- argument identities, types, original loans and uniqueness promises.
-- The index counts the exact number of new loans, not the number of
-- candidates before propagation.
data Promotions : List BlockArg -> List BlockArg -> Nat -> Type where
  Same : Promotions xs xs 0
  Keep : Promotions xs ys n -> Promotions (arg :: xs) (arg :: ys) n
  Lend : Promotions xs ys n ->
         Promotions (MkBlockArg u t Owned :: xs) (MkBlockArg u t Borrow :: ys) (S n)

-- An unchanged suffix shares the original spine, including when a
-- function has no candidates. Only build the prefix up to the last edit.
data Slots : (0 args : List BlockArg) -> Type where
  Unchanged : Slots xs
  Changed : (ys : List BlockArg) -> (prior : Nat) ->
            (0 how : Promotions xs ys (S prior)) -> Slots xs

keepSlot : (arg : BlockArg) -> Slots xs -> Slots (arg :: xs)
keepSlot _ Unchanged = Unchanged
keepSlot arg (Changed ys n how) = Changed (arg :: ys) n (Keep how)

promoteSlots : STBitSet s -> Nat -> (args : List BlockArg) -> ST s (Slots args)
promoteSlots _ _ [] = pure Unchanged
promoteSlots bits i (a :: xs) = do
  rest <- promoteSlots bits (S i) xs
  case a of
    MkBlockArg u t Owned => do
      True <- testBitST bits i | False => pure (keepSlot (MkBlockArg u t Owned) rest)
      pure $ case rest of
        Unchanged => Changed (MkBlockArg u t Borrow :: xs) 0 (Lend Same)
        Changed ys n how => Changed (MkBlockArg u t Borrow :: ys) (S n) (Lend how)
    _ => pure (keepSlot a rest)

applyBorrowToFn : STBitSet s -> FnBorrowMeta s -> ST s (FnGraph, Nat)
applyBorrowToFn candBorrow meta = do
  let Just root = meta.mRoot | Nothing => pure (meta.fg, 0)
  Changed args n _ <- promoteSlots candBorrow meta.pOff root.args
    | Unchanged => pure (meta.fg, 0)
  let replaceRoot : RegionNode -> RegionNode
      replaceRoot r = if r.rgnId == root.rgnId then { args := args } root else r
  pure ({ regions $= map replaceRoot } meta.fg, S n)

||| The slot index and its rewritten callers leave inference together.
export
data CalleeModes = Resolved UIRModule (DenseIndex FnId (List BlockArg, List (UOpId, Nat)))

export calleeGraph : CalleeModes -> UIRModule
calleeGraph (Resolved m _) = m

export
calleeArgs : FnId -> CalleeModes -> Maybe (List BlockArg)
calleeArgs fn (Resolved _ rows) = map fst (denseLookup fn rows)

export
calleeParamCtors : FnId -> CalleeModes -> List (UOpId, Nat)
calleeParamCtors fn (Resolved _ rows) = maybe [] snd (denseLookup fn rows)

-- An acyclic tail call passing an owned local value to a read-only callee's
-- borrowed parameter is demoted to Call + Return so Perceus frees the value
-- once in the caller instead of blocking borrow inference across the callee.
demoteAcyclicTailCalls : BorrowEnv s -> STIdTable Nat s Nat -> STBitSet s -> STBitSet s -> (FnId -> Bool) ->
                         Nat -> FnBorrowMeta s -> FnGraph -> ST s FnGraph
demoteAcyclicTailCalls env sccOf cyclic finalBorrow protected fi meta fg =
  ifST (not (any (\n => n.op == OpTailCall) fg.nodes)) (pure fg) $ do
    callerScc <- readIdTableOr sccOf fi 0
    vis <- newSTBitSet meta.nodeCap; dirty <- newSTVec 16; stk <- newSTVec 16
    demoteMap <- newSTTable meta.nodeCap
    addedRef <- newSTRef (the (List UOpNode) [])
    nextIdRef <- newSTRef meta.nodeCap
    let checkArgs : Nat -> List UOpId -> Nat -> ST s Bool
        checkArgs _ [] _ = pure False
        checkArgs cOff (u :: us) rem =
          if rem == 0 then pure False
          else do
            isBor <- testBitST finalBorrow cOff
            bad <- ifST isBor (walkLoanRootsST env meta vis dirty stk (testBitST finalBorrow) u) (pure False)
            ifST bad (pure True) (checkArgs (S cOff) us (minus rem 1))
    forEachST fg.nodes (\nd => case nd.instr of
      InstTailCall callee => do
        let (cfi, _, _) = factAt env.fnSlots callee
        calleeScc <- readIdTableOr sccOf cfi 0
        isRec <- testBitST cyclic cfi
        whenST (callerScc /= calleeScc && isRec && not (protected callee)) $
          whenJustST !(readSTVec env.fnMetas cfi) (\cMeta =>
            unlessST (hasUniqueSumParam cMeta.fg) $ do
              needs <- checkArgs cMeta.pOff nd.src cMeta.pLen
              whenST needs $ do
                cid <- allotST nextIdRef
                let callNd = (mkStmtNode cid fg.retTy nd.home nd.src (InstCall callee) {result = Refl}).node
                    retNd  = (mkTermNode nd.nodeId nd.home [cid] InstReturn).node
                insertST demoteMap nd.nodeId (cid, retNd)
                modifySTRef addedRef (callNd ::))
      _ => pure ())
    added <- readSTRef addedRef
    ifST (isNil added) (pure fg) $ do
      nds' <- mapListST (\nd => do
        mHit <- lookupST demoteMap nd.nodeId
        pure (maybe nd snd mHit)) fg.nodes
      rgns' <- mapListST (\rn => do
        mHit <- lookupST demoteMap rn.term
        pure (case mHit of
          Nothing => rn
          Just (cid, _) => { stmts $= (++ [cid]) } rn)) fg.regions
      pure ({ nodes := nds' ++ reverse added, regions := rgns' } fg)

-- Borrowing a fresh value across a returned call would require a drop on
-- the way back. Expose transfers on the very graph whose formals survived.
export
preparedCallsWithNotes : (0 src : SourceGraph hw imports) ->
                         (cfg : OptNotesConfig) -> (protect : FnId -> Bool) -> (table : LayoutTable) ->
                         {0 d : Demands} -> (1 job : Pipeline.Start MemoryAt (cfg, protect, table) d) ->
                         (0 linked : LinkedProof PhPostArrays imports (demandProgram d)) ->
                         Change src (Just table) PhPostArrays PhPostArrays (demandProgram d)
                           (\(r : (CalleeModes, Nat, List OptNote)) => calleeGraph (fst r))
preparedCallsWithNotes src noteCfg protected layouts job _ = takeInput job (\(Given boundaries) => runST (\s => do
    projected <- projectFormals {s} boundaries
    let input = demandProgram boundaries
        formals : Completed src (Just layouts) PhPostArrays input
        formals = case projected of
          Nothing => Closed input unchanged
          Just fs => Closed ({ fns := fs } input)
    tails <- exposeTailCalls src layouts (output formals)
    let prepared = followedBy formals tails
        mod = output prepared
    (env, totP) <- buildBorrowEnv {s} noteCfg boundaries mod layouts
    nFns <- lenSTVec env.fnMetas
    adj <- newSTIdTable nFns (the (List Nat) [])
    selfRec <- newSTBitSet nFns; hasNonTail <- newSTBitSet nFns
    paramTag <- newSTArray {s} totP (the Int (-2))
    exclusive <- newVisitWorklist totP
    forwarded <- newSTTable {a = List Nat} totP
    let reserve : Nat -> ST s ()
        reserve k = do _ <- pushWorklist exclusive k; pure ()
        linkArgs : Bool -> FnBorrowMeta s -> Nat -> List BlockArg -> List UOpId -> ST s ()
        linkArgs _ _ _ [] _ = pure ()
        linkArgs _ _ _ _ [] = pure ()
        linkArgs self caller gs (a :: as) (u :: us) = do
          ifST (a.argMode == Unique)
            (whenJustST !(ownerSlot caller caller.fg.nodes u) reserve)
            (whenJustST !(lookupST caller.rootSlots u) (\k => whenST !(testBitST env.candBorrow k) (addClearDep env gs k)))
          case a.argTy of
            TSum sid => unlessST (self && u == a.argId) $ do
              whenJustST !(ownerSlot caller caller.fg.nodes u) $ \k =>
                modifyST forwarded gs (\xs => Just (k :: fromMaybe [] xs))
              cur <- map (fromMaybe (-1)) (readSTArrayNat paramTag gs)
              whenST (cur /= (-1)) $ do
                mNd <- lookupST caller.nodeTbl u
                writeSTArrayNat paramTag gs $ case mNd >>= matchConOrAtom of
                  Just (s, c) => if s == sid && (cur == (-2) || cur == cast c) then cast c else (-1)
                  Nothing => (-1)
            _ => pure ()
          linkArgs self caller (S gs) as us
    forRangeST 0 nFns (\fi => whenJustST !(readSTVec env.fnMetas fi) (\meta => do
      unlessST (privateBoundary boundaries meta.fg.fnId) $
        forRangeST 0 meta.pLen (\pi => writeSTArrayNat paramTag (meta.pOff + pi) (-1))
      forEachST meta.fg.nodes (\nd => do
        Just ct <- pure (directCall nd) | Nothing => fixedUses env meta nd
        let (cfi, _, _) = factAt env.fnSlots ct.callee
        Just callee <- readSTVec env.fnMetas cfi | Nothing => fixedUses env meta nd
        whenST (fi == cfi) (setBitST selfRec fi)
        whenST (ct.kind == DirectCall) (setBitST hasNonTail cfi)
        modifyIdTable adj fi (cfi ::)
        True <- pure (length nd.src == callee.pLen) | False => do
          forRangeST 0 callee.pLen (\pi => writeSTArrayNat paramTag (callee.pOff + pi) (-1))
          fixedUses env meta nd
        linkArgs (fi == cfi) meta callee.pOff (maybe [] (.args) callee.mRoot) nd.src)))
    drainVisitOnce exclusive $ \gs => do
      enqueueClear env gs
      whenJustST !(lookupST forwarded gs) (\xs => forEachST xs reserve)
    sccs <- strongComponentsST adj
    sccOf <- newSTIdTable nFns (the Nat 0)
    cyclic <- newSTBitSet nFns
    sccIdRef <- newSTRef (the Nat 0)
    forEachST sccs (\part => do
      sid <- readSTRef sccIdRef; writeSTRef sccIdRef (S sid)
      let multi = case part of (_ :: _ :: _) => True; _ => False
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
          InstTailCall callee => do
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
    rows <- newSTArray {s} mod.nextFn.size (the (Maybe (List BlockArg, List (UOpId, Nat))) Nothing)
    let collectTags : Nat -> List BlockArg -> ST s (List (UOpId, Nat))
        collectTags _ [] = pure []
        collectTags gs (a :: as) = do
          rest <- collectTags (S gs) as
          t <- map (fromMaybe (-1)) (readSTArrayNat paramTag gs)
          pure (if t >= 0 then (a.argId, cast t) :: rest else rest)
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
        (fg1, c) <- applyBorrowToFn env.candBorrow meta
        fg2 <- demoteAcyclicTailCalls env sccOf cyclic finalBorrow protected fi meta fg1
        whenJustST fg2.rootArgs $ \args => do
          tags <- collectTags meta.pOff args
          writeSTArrayNat rows fg2.fnId.ordinal (Just (args, tags))
        _ <- pushSTVec outFns fg2
        modifySTRef totCnt (+ c)))
    fns' <- toListSTVec outFns; cnt <- readSTRef totCnt
    calls <- freezeSTArray rows
    notes <- readOptNotesST env.optNotes
    pure (Revised (Resolved ({ fns := fns' } mod) (MkDenseIndex calls), cnt, notes) (compose (evidence prepared)))))
