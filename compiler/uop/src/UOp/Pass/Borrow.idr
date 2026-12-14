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
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Pass.Demand
import UOp.Pass.Layout
import UOp.Pass.TailTrmc

%hide Prelude.(>>)
%default total

-- Several keys can reach one region. A default also receives every constructor
-- whose key is absent, including atoms that have no entry in a reuse-size table.
armCtorIdST : SumLayoutInfo -> RegionId -> List (Integer, RegionId) -> RegionId -> ST s (Maybe Nat)
armCtorIdST si cur arms defR = case lookup cur (switchEntries arms defR) of
  Just (SoleKey k) => pure (if k >= 0 then Just (cast k) else Nothing)
  -- On the default every constructor dispatched elsewhere is excluded.
  -- Shared explicit arms alone never establish an equality.
  _ => ifST (cur /= defR) (pure Nothing) $ do
    elsewhere <- newSTTable (length arms)
    -- A valid 32-bit switch key need not be a constructor number.
    -- Only the layout's own ids can index the dense exclusion table.
    forEachST arms (\(k, r) => whenST (r /= cur && k >= 0) $
      whenJustST (findCtor (cast k) si) (\cl => insertST elsewhere cl.ctorId ()))
    soleRemaining elsewhere Nothing si.ctors
  where
    soleRemaining : STTable s () -> Maybe Nat -> List CtorLayout -> ST s (Maybe Nat)
    soleRemaining _ found [] = pure found
    soleRemaining elsewhere found (cl :: rest) = do
      covered <- lookupST elsewhere cl.ctorId
      case (covered, found) of
        (Just _, _) => soleRemaining elsewhere found rest
        (Nothing, Nothing) => soleRemaining elsewhere (Just cl.ctorId) rest
        (Nothing, Just _) => pure Nothing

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
    _ => do
      curRef <- newSTRef start
      hitRef <- newSTRef (the (Maybe Nat) Nothing)
      whileFuelST maxSteps (do
        cur <- readSTRef curRef
        Just rn <- regionAt cur | Nothing => pure False
        let Just pr = rn.parent | Nothing => pure False
        hit <- atParent pr cur
        case hit of
          Just cid => writeSTRef hitRef (Just cid) >> pure False
          Nothing => writeSTRef curRef pr >> pure True)
      readSTRef hitRef
  where
    atParent : RegionId -> RegionId -> ST s (Maybe Nat)
    atParent pr cur = do
      Just parent <- regionAt pr | Nothing => pure Nothing
      Just candidate <- nodeAt parent.term | Nothing => pure Nothing
      let (_, [sc], InstSwitch arms defR) = viewNode candidate | _ => pure Nothing
      Just candidate <- nodeAt sc | Nothing => pure Nothing
      let (_, [x], InstTag) = viewNode candidate | _ => pure Nothing
      ifST (x == val) (armCtorIdST si cur arms defR) (pure Nothing)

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
||| Pure-atom sum types (`maxCellBytes == 0`) are unboxed immediates and need zero RC.
public export
isTrackedLayoutTy : Ty -> LayoutTable -> Bool
isTrackedLayoutTy t layouts =
  if not (isPerceusTrackedTy t) then False
  else case t of
    TSum sid    => case findSum sid layouts of Just si => si.maxCellBytes > 0; Nothing => True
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

-- Shared flat Linear.ST helpers (one source of truth across Borrow, StaticPromote, PerceusLive, Perceus)

public export maxSumLayoutCap : List SumLayoutInfo -> Nat -> Nat
maxSumLayoutCap [] acc = acc
maxSumLayoutCap (si :: rest) acc = maxSumLayoutCap rest (max acc (S si.sumId))

public export
buildSumLayoutTblST : LayoutTable -> ST s (STTable s SumLayoutInfo, Nat)
buildSumLayoutTblST layouts = do
  let sCap = maxSumLayoutCap layouts.sums 1
  tbl <- newSTTable sCap
  forEachST layouts.sums (\si => insertST tbl si.sumId si)
  pure (tbl, sCap)

public export
isTrackedTyST : STTable s SumLayoutInfo -> Ty -> ST s Bool
isTrackedTyST sumTbl t =
  ifST (not (isPerceusTrackedTy t)) (pure False) $ case t of
    TSum sid => do msi <- lookupST sumTbl sid; pure (maybe True (\si => si.maxCellBytes > 0) msi)
    TProd es => anyTrk es
    _        => pure True
  where
    anyTrk : List Ty -> ST s Bool
    anyTrk [] = pure False
    anyTrk (e :: es) = do ok <- isTrackedTyST sumTbl e; ifST ok (pure True) (anyTrk es)

public export
anyInBitSetST : STBitSet s -> List Nat -> ST s Bool
anyInBitSetST _ [] = pure False
anyInBitSetST bs (x :: xs) = do m <- testBitST bs x; ifST m (pure True) (anyInBitSetST bs xs)

public export
clearDirtyBitsST : STBitSet s -> STVec s Nat -> ST s ()
clearDirtyBitsST bs dirty = do
  n <- lenSTVec dirty
  forRangeST 0 n (\i => do mu <- readSTVec dirty i; whenJustST mu (clearBitST bs))
  clearSTVec dirty

-- Only IDs set in this scope contribute to its clearing cost.
markDirtyST : STBitSet s -> STVec s Nat -> Nat -> ST s ()
markDirtyST seen dirty u = do
  setBitST seen u
  _ <- pushSTVec dirty u
  pure ()

-- Claim the node before pushing. A shared operand may occur arbitrarily
-- often but a closure now contains at most one work item per node.
export
discoverST : STBitSet s -> STVec s Nat -> STVec s Nat -> Nat -> ST s ()
discoverST seen dirty pending u = do
  False <- testBitST seen u | True => pure ()
  markDirtyST seen dirty u
  _ <- pushSTVec pending u
  pure ()

-- Flat O(1) Linear.ST interprocedural borrow inference

record FnBorrowMeta (0 s : Type) where
  constructor MkFnBorrowMeta
  fg         : FnGraph
  pOff, pLen, nodeCap : Nat
  nodeTbl    : STTable s UOpNode
  rootSlots  : STTable s Nat
  rgnTbl     : STTable s RegionNode
  mRoot      : Maybe RegionNode
  destructed : STBitSet s

record BorrowEnv (0 s : Type) where
  constructor MkBorrowEnv
  sumTbl     : STTable s SumLayoutInfo
  fnIdByName : StrMap Nat
  fnMetas    : STVec s (FnBorrowMeta s)
  origBorrow : STBitSet s
  candBorrow : STBitSet s
  clearDeps  : STTable s (List Nat)
  clearWork  : STVec s Nat

enqueueClear : BorrowEnv s -> Nat -> ST s ()
enqueueClear env gs = do
  isCand <- testBitST env.candBorrow gs
  whenST isCand $ do
    -- Slots only lose eligibility. Removing the bit claims the work.
    clearBitST env.candBorrow gs
    _ <- pushSTVec env.clearWork gs
    pure ()

addClearDep : BorrowEnv s -> Nat -> Nat -> ST s ()
addClearDep env depGs targetGs = do
  isOrig <- testBitST env.origBorrow depGs
  unlessST isOrig $ do
    isCand <- testBitST env.candBorrow depGs
    ifST isCand
      (modifyST env.clearDeps depGs (\cur => Just (targetGs :: fromMaybe [] cur)))
      (enqueueClear env targetGs)

-- Follow the same view roots used for local reads. Disqualify `calleeGs`
-- immediately if an owned/non-root source is reachable, else links reached caller params.
linkTailArg : BorrowEnv s -> FnBorrowMeta s -> Nat -> UOpId ->
              STBitSet s -> STVec s UOpId -> STVec s UOpId -> STVec s Nat -> ST s ()
linkTailArg env caller calleeGs startId vis dirty stk reached = do
  clearSTVec stk; clearSTVec reached
  badRef <- newSTRef False
  let add = discoverST vis dirty stk
  add startId
  whileFuelST caller.nodeCap $ do
    Just cur <- popSTVec stk | Nothing => pure False
    -- Only the function boundary can supply a loan lasting past a tail
    -- transfer. A child argument has its own, shorter lifetime.
    Just nd <- lookupST caller.nodeTbl cur | Nothing => do
      Just slot <- lookupST caller.rootSlots cur | Nothing => writeSTRef badRef True >> pure False
      _ <- pushSTVec reached slot
      pure True
    trk <- isTrackedTyST env.sumTbl nd.ty
    ifST (not trk || isImmortalVal nd) (pure True) $ case loanParents nd of
      [] => writeSTRef badRef True >> pure False
      roots => forEachST roots add >> pure True
  clearDirtyBitsST vis dirty
  bad <- readSTRef badRef
  ifST bad (enqueueClear env calleeGs) $ do
    nR <- lenSTVec reached
    forRangeST 0 nR (\i => do mg <- readSTVec reached i; whenJustST mg (\cgs => addClearDep env cgs calleeGs))

-- Resolve the target once, then visit every occurrence of each actual.
-- A direct call depends on the evolving mode of its callee slot.
checkSrcUses : BorrowEnv s -> FnBorrowMeta s -> STBitSet s -> UOpNode -> ST s ()
checkSrcUses env meta seen nd = case nd.instr of
  InstCall nm => direct nm
  InstTailCall nm => direct nm
  InstExtCall target => fixed (Just (externalModes target (length nd.src)))
  InstJump target => jump target
  InstReturn => forEachST nd.src (\u => candidate u (\gs => do
    d <- testBitST meta.destructed u
    unlessST d (enqueueClear env gs)))
  _ => unlessST (elem nd.op [OpField, OpTag, OpLoad, OpArrayIndex, OpArrayView, OpIsUnique, OpGuard])
                (forEachST nd.src consume)
  where
    candidate : UOpId -> (Nat -> ST s ()) -> ST s ()
    candidate u use = do
      Just gs <- lookupST meta.rootSlots u | Nothing => pure ()
      still <- testBitST env.candBorrow gs
      whenST still (use gs)

    consume : UOpId -> ST s ()
    consume u = candidate u (enqueueClear env)

    -- An exclusive field transfer needs its owner retired first. Keep
    -- that credit available to Perceus, which must still prove the move.
    reserve : List UOpNode -> UOpId -> ST s ()
    reserve [] u = consume u
    reserve (_ :: fuel) u = do
      False <- testBitST seen u | True => pure ()
      setBitST seen u
      Just n <- lookupST meta.nodeTbl u | Nothing => consume u
      case (n.instr,n.src) of
        (InstField _ _ _, [p]) => reserve fuel p
        _ => pure ()

    require : OwnershipMode -> UOpId -> ST s ()
    require Borrow _ = pure ()
    require Owned u = consume u
    require Unique u = reserve meta.fg.nodes u

    -- Without a resolved contract no actual may acquire a new loan.
    fixed : Maybe OperandModes -> ST s ()
    fixed Nothing = forEachST nd.src consume
    fixed (Just modes) = foldOperandModes (\_, u, m => require m u) () modes nd.src

    link : Nat -> List BlockArg -> List UOpId -> ST s ()
    link _ _ [] = pure ()
    link _ [] us = forEachST us consume
    link off (a :: args) (u :: us) = do
      ifST (a.argMode == Unique) (reserve meta.fg.nodes u) (candidate u (addClearDep env off))
      link (S off) args us

    direct : String -> ST s ()
    direct nm = do
      Just i <- pure (smLookup nm env.fnIdByName) | Nothing => forEachST nd.src consume
      Just callee <- readSTVec env.fnMetas i | Nothing => forEachST nd.src consume
      link callee.pOff (maybe [] (.args) callee.mRoot) nd.src

    jump : RegionId -> ST s ()
    jump r = do
      target <- lookupST meta.rgnTbl r
      fixed (map (ByArguments . (.args)) target)

checkTailCallArgs : BorrowEnv s -> FnBorrowMeta s -> FnBorrowMeta s ->
                    STBitSet s -> STVec s UOpId -> STVec s UOpId -> STVec s Nat ->
                    Nat -> List UOpId -> ST s ()
checkTailCallArgs _ _ _ _ _ _ _ _ [] = pure ()
checkTailCallArgs env caller callee vis dirty stk reached idx (argId :: rest) = do
  whenST (idx < callee.pLen) $ do
    let calleeGs = callee.pOff + idx
    isCand <- testBitST env.candBorrow calleeGs
    whenST isCand (linkTailArg env caller calleeGs argId vis dirty stk reached)
  checkTailCallArgs env caller callee vis dirty stk reached (S idx) rest

buildBorrowEnv : Demands -> List FnGraph -> LayoutTable -> ST s (BorrowEnv s, Nat)
buildBorrowEnv boundaries fns layouts = do
  (sumTbl, sumCap) <- buildSumLayoutTblST layouts
  let (fnMap, totP) = indexNames fns 0 smEmpty 0
  fnMetas <- newSTVec (length fns); origBorrow <- newSTBitSet totP; candBorrow <- newSTBitSet totP
  clearDeps <- newSTTable totP; clearWork <- newSTVec (min totP 64)
  reuseSums <- newSTBitSet sumCap; dirty <- newSTVec 16
  offRef <- newSTRef (the Nat 0)
  forEachST fns (\fg => do
    pOff <- readSTRef offRef
    let nCap = definitionCapacity fg
    nodeTbl <- newSTTable nCap; rgnTbl <- newSTTable (regionCapacity fg); destr <- newSTBitSet nCap
    clearDirtyBitsST reuseSums dirty
    forEachST fg.regions (\rn => insertST rgnTbl rn.rgnId rn)
    mRoot <- lookupST rgnTbl fg.root
    let pLen = maybe 0 (length . (.args)) mRoot
    writeSTRef offRef (pOff + pLen)
    forEachST fg.nodes (\nd => do
      insertST nodeTbl nd.nodeId nd
      case (nd.instr, nd.src) of
        (InstField _ _ _, s :: _) => setBitST destr s
        (InstTag, s :: _) => setBitST destr s
        (InstCon sid cid FreshCell, _) => do
          Just si <- lookupST sumTbl sid | Nothing => pure ()
          True <- pure (si.maxCellBytes > 0) | False => pure ()
          False <- testBitST reuseSums sid | True => pure ()
          Just c <- pure (findCtor cid si) | Nothing => pure ()
          whenST (not (ctorIsAtom c) && ctorTotalBytes c >= 8) (markDirtyST reuseSums dirty sid)
        _ => pure ())
    whenJustST (case fg.retTy of TSum sid => Just sid; _ => Nothing) (\sid => do
      True <- testBitST reuseSums sid | False => pure ()
      whenST !(freshResultsST layouts fg pLen nodeTbl rgnTbl) (clearBitST reuseSums sid))
    slots <- newSTTable nCap
    -- Every declaration contributes its existing loans. Only private
    -- binders can become new loans, since all their callers are visible.
    whenJustST mRoot (\r => initFnSlots sumTbl origBorrow candBorrow destr reuseSums slots
                                      (canInferBorrow boundaries fg.fnName) pOff r.args)
    _ <- pushSTVec fnMetas (MkFnBorrowMeta fg pOff pLen nCap nodeTbl slots rgnTbl mRoot destr); pure ())
  pure (MkBorrowEnv sumTbl fnMap fnMetas origBorrow candBorrow clearDeps clearWork, totP)
  where
    indexNames : List FnGraph -> Nat -> StrMap Nat -> Nat -> (StrMap Nat, Nat)
    indexNames [] _ m tot = (m, tot)
    indexNames (fg :: rest) fi m tot =
      indexNames rest (S fi) (maybe (smInsert fg.fnName fi m) (const m) (smLookup fg.fnName m)) (tot + fg.paramCount)

    initFnSlots : STTable s SumLayoutInfo -> STBitSet s -> STBitSet s -> STBitSet s -> STBitSet s ->
                  STTable s Nat -> Bool -> Nat -> List BlockArg -> ST s ()
    initFnSlots _ _ _ _ _ _ _ _ [] = pure ()
    initFnSlots sumTbl origB candB destr rSums slots infer gs (a :: rest) = do
      insertST slots a.argId gs
      whenST (a.argMode == Borrow) (setBitST origB gs)
      whenST (infer && a.argMode == Owned && not (isStrictlyLinearTy a.argTy)) $ do
        trk <- isTrackedTyST sumTbl a.argTy
        whenST trk $ do
          okFbip <- case a.argTy of
            TSum sid => do d <- testBitST destr a.argId; ifST d (map not (testBitST rSums sid)) (pure True)
            _ => pure True
          whenST okFbip (setBitST candB gs)
      initFnSlots sumTbl origB candB destr rSums slots infer (S gs) rest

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

||| The name index and rewritten operands belong to this inference run.
||| Only the symbol crosses into a different run.
export
data CalleeModes = Resolved (StrMap Nat) (DenseIndex (List BlockArg))

export
calleeArgs : String -> CalleeModes -> Maybe (List BlockArg)
calleeArgs name (Resolved names slots) = smLookup name names >>= (\i => denseLookup i slots)

export
runBorrowInference : Demands -> UIRModule -> LayoutTable -> (CalleeModes, UIRModule, Nat)
runBorrowInference boundaries mod layouts = runST (\s => do
    (env, totP) <- buildBorrowEnv {s} boundaries mod.fns layouts
    nFns <- lenSTVec env.fnMetas
    forRangeST 0 nFns (\fi => do
      mMeta <- readSTVec env.fnMetas fi
      whenJustST mMeta (\meta => do
        vis <- newSTBitSet meta.nodeCap; dirty <- newSTVec 16; stk <- newSTVec 16; reached <- newSTVec 8
        forEachST meta.fg.nodes (\nd => case nd.instr of
          InstTailCall calleeNm => whenJustST (smLookup calleeNm env.fnIdByName) (\cfi => do
            mCallee <- readSTVec env.fnMetas cfi
            whenJustST mCallee (\cMeta => checkTailCallArgs env meta cMeta vis dirty stk reached 0 nd.src))
          _ => pure ())
        anyC <- foldRangeST 0 meta.pLen False (\found, i =>
          ifST found (pure True) (testBitST env.candBorrow (meta.pOff + i)))
        whenST anyC $ forEachST meta.fg.nodes (checkSrcUses env meta vis)))
    whileFuelST (S totP) $ do
      mDep <- popSTVec env.clearWork
      case mDep of
        Nothing    => pure False
        Just depGs => do mTs <- lookupST env.clearDeps depGs; whenJustST mTs (\ts => forEachST ts (enqueueClear env)); pure True
    outFns <- newSTVec nFns; totCnt <- newSTRef (the Nat 0)
    slots <- newSTArray {s} nFns (the (Maybe (List BlockArg)) Nothing)
    forRangeST 0 nFns (\fi => do
      mMeta <- readSTVec env.fnMetas fi
      whenJustST mMeta (\meta => do
        (fg', c) <- applyBorrowToFn env.candBorrow meta
        writeSTArrayNat slots fi fg'.rootArgs
        _ <- pushSTVec outFns fg'
        modifySTRef totCnt (+ c)))
    fns' <- toListSTVec outFns; cnt <- readSTRef totCnt
    calls <- freezeSTArray slots
    pure (Resolved env.fnIdByName (MkDenseIndex calls), { fns := fns' } mod, cnt))
