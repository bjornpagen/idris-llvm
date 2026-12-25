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
    _ => do
      curRef <- newSTRef start
      hitRef <- newSTRef (the (Maybe Nat) Nothing)
      whileFuelST maxSteps (do
        cur <- readSTRef curRef
        Just rn <- regionAt cur | Nothing => pure False
        hit <- case rn.parent of
          Just pr => do
            sw <- atParent pr cur
            case sw of Just cid => pure (Just cid); Nothing => fieldCtor rn.stmts Nothing
          Nothing => fieldCtor rn.stmts Nothing
        case hit of
          Just cid => writeSTRef hitRef (Just cid) >> pure False
          Nothing => case rn.parent of
            Just pr => writeSTRef curRef pr >> pure True
            Nothing => pure False)
      readSTRef hitRef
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
anyInBitSetST : STBitSet s -> List Nat -> ST s Bool
anyInBitSetST bs = anyListST (testBitST bs)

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
  borrowLayouts : LayoutTable
  fnIdByName : StrMap Nat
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
walkLoanRootsST : BorrowEnv s -> FnBorrowMeta s -> STBitSet s -> STVec s UOpId -> STVec s UOpId ->
                  (Nat -> ST s Bool) -> UOpId -> ST s Bool
walkLoanRootsST env caller vis dirty stk onRoot startId = do
  clearSTVec stk; badRef <- newSTRef False
  let add = discoverST vis dirty stk
  add startId
  whileFuelST caller.nodeCap $ do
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
              STBitSet s -> STVec s UOpId -> STVec s UOpId -> STVec s Nat -> ST s ()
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
                    STBitSet s -> STVec s UOpId -> STVec s UOpId -> STVec s Nat ->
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
collectAlwaysAliasedST : StrMap (Nat,Nat) -> Nat -> List FnGraph -> ST s (STBitSet s)
collectAlwaysAliasedST slots totalSlots fs = do
  shared <- newSTBitSet totalSlots
  alone <- newSTBitSet totalSlots
  counts <- newSTIdTable (foldl (\n,f => max n (definitionCapacity f)) 0 fs) (the Nat 0)
  forEachST fs $ \f => forEachST f.nodes $ \n => do
    Just site <- pure (directCall n) | Nothing => pure ()
    False <- pure (site.callee == f.fnName) | True => pure ()
    Just (off,len) <- pure (smLookup site.callee slots) | Nothing => pure ()
    True <- pure (length n.src == len) | False => pure ()
    forEachST n.src (\u => modifyIdTable counts u S)
    _ <- foldListST (\k,u => do
      count <- readIdTableOr counts u 0
      setBitST (if count > 1 then shared else alone) k
      pure (S k)) off n.src
    forEachST n.src (\u => writeIdTable counts u 0)
  forEachBitST alone (clearBitST shared)
  pure shared

buildBorrowEnv : OptNotesConfig -> Demands -> List FnGraph -> LayoutTable -> ST s (BorrowEnv s, Nat)
buildBorrowEnv noteCfg boundaries fns layouts = do
  let (fnMap, fnOffLen, totP) = indexNames fns 0 smEmpty smEmpty 0
  fnMetas <- newSTVec (length fns); origBorrow <- newSTBitSet totP; candBorrow <- newSTBitSet totP
  clearDeps <- newSTTable totP; clearWork <- newSTVec (min totP 64)
  noteLog <- newOptNoteLog noteCfg
  declineWhy <- newSTTable (if optNotesEnabled noteCfg then totP else 0)
  let live = retireDetached boundaries (const True) ({ fns := fns } (demandProgram boundaries))
  alwaysAliased <- collectAlwaysAliasedST fnOffLen totP live.fns
  reuseSums <- newSTBitSet layouts.sumCount; dirty <- newSTVec 16
  conRgnsTbl <- newSTTable layouts.sumCount
  offRef <- newSTRef (the Nat 0)
  forEachST fns (\fg => do
    pOff <- readSTRef offRef
    let nCap = definitionCapacity fg
        rLim = S (length fg.regions)
    nodeTbl <- newSTTable nCap; rgnTbl <- newSTTable (regionCapacity fg); destr <- newSTBitSet nCap
    destrRgnsTbl <- newSTTable nCap
    -- Clear per-function reuse sum regions.
    nDirty <- lenSTVec dirty
    forRangeST 0 nDirty (\di => do mu <- readSTVec dirty di; whenJustST mu (\k => deleteST conRgnsTbl k))
    clearDirtyBitsST reuseSums dirty
    forEachST fg.regions (\rn => insertST rgnTbl rn.rgnId rn)
    mRoot <- lookupST rgnTbl fg.root
    let pLen = maybe 0 (length . (.args)) mRoot
    writeSTRef offRef (pOff + pLen)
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
            unlessST !(testBitST reuseSums i) (markDirtyST reuseSums dirty i)
            modifyST conRgnsTbl i (\cur => Just (nd.home :: fromMaybe [] cur))
        _ => pure ())
    whenJustST (case fg.retTy of TSum sid => sumSlot sid layouts; _ => Nothing) (\i => do
      True <- testBitST reuseSums i | False => pure ()
      whenST !(freshResultsST layouts fg pLen nodeTbl rgnTbl) (do clearBitST reuseSums i; deleteST conRgnsTbl i))
    slots <- newSTTable nCap
    -- Every declaration contributes its existing loans. Only private
    -- binders can become new loans, since all their callers are visible.
    whenJustST mRoot (\r => initFnSlots noteLog fg.fnName rLim rgnTbl origBorrow candBorrow alwaysAliased
                                      destrRgnsTbl reuseSums conRgnsTbl slots
                                      (canInferBorrow boundaries fg.fnName) 0 pOff r.args)
    _ <- pushSTVec fnMetas (MkFnBorrowMeta fg pOff pLen nCap nodeTbl slots rgnTbl mRoot destr); pure ())
  pure (MkBorrowEnv layouts fnMap fnMetas origBorrow candBorrow clearDeps clearWork noteLog declineWhy, totP)
  where
    indexNames : List FnGraph -> Nat -> StrMap Nat -> StrMap (Nat, Nat) -> Nat -> (StrMap Nat, StrMap (Nat, Nat), Nat)
    indexNames [] _ m ol tot = (m, ol, tot)
    indexNames (fg :: rest) fi m ol tot =
      let pc = fg.paramCount
      in indexNames rest (S fi)
           (smInsertWith (flip const) fg.fnName fi m)
           (smInsertWith (flip const) fg.fnName (tot, pc) ol)
           (tot + pc)

    hasDominatedConST : Nat -> STTable s RegionNode -> List RegionId -> List RegionId -> ST s Bool
    hasDominatedConST _ _ [] _ = pure False
    hasDominatedConST _ _ _ [] = pure False
    hasDominatedConST rLim rm drs crs =
      anyListST (\cr => anyListST (\dr => isRgnDescendantST rLim rm cr dr) drs) crs

    initFnSlots : OptNoteLog s -> String -> Nat -> STTable s RegionNode ->
                  STBitSet s -> STBitSet s -> STBitSet s ->
                  STTable s (List RegionId) -> STBitSet s -> STTable s (List RegionId) ->
                  STTable s Nat -> Bool -> Nat -> Nat -> List BlockArg -> ST s ()
    initFnSlots _ _ _ _ _ _ _ _ _ _ _ _ _ _ [] = pure ()
    initFnSlots nlog fnNm rLim rgnTbl origB candB aliased dRgns rSums cRgns slots infer idx gs (a :: rest) = do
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
                    hasC <- testBitST rSums i
                    ifST (not hasC) (pure True) $ do
                      drs <- lookupOrST dRgns a.argId []
                      crs <- lookupOrST cRgns i []
                      dom <- hasDominatedConST rLim rgnTbl drs crs
                      whenST dom (emitOptNoteST nlog PassBorrow fnNm (SubjParam idx) (OptDeclined (DeclBorrowFbipReserved sid)))
                      pure (not dom)
                _ => pure True
              whenST okFbip (setBitST candB gs))
      initFnSlots nlog fnNm rLim rgnTbl origB candB aliased dRgns rSums cRgns slots infer (S idx) (S gs) rest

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
data CalleeModes = Resolved (StrMap Nat) (DenseIndex (List BlockArg)) (DenseIndex (List (UOpId, Nat)))

export
calleeArgs : String -> CalleeModes -> Maybe (List BlockArg)
calleeArgs name (Resolved names slots _) = smLookup name names >>= (\i => denseLookup i slots)

export
calleeParamCtors : String -> CalleeModes -> List (UOpId, Nat)
calleeParamCtors name (Resolved names _ ctors) = fromMaybe [] (smLookup name names >>= (\i => denseLookup i ctors))

-- An acyclic tail call passing an owned local value to a read-only callee's
-- borrowed parameter is demoted to Call + Return so Perceus frees the value
-- once in the caller instead of blocking borrow inference across the callee.
demoteAcyclicTailCalls : BorrowEnv s -> STIdTable s Nat -> STBitSet s -> STBitSet s -> (String -> Bool) ->
                         Nat -> FnBorrowMeta s -> FnGraph -> ST s FnGraph
demoteAcyclicTailCalls env sccOf cyclic finalBorrow protected fi meta fg =
  ifST (not (any (\n => n.op == OpTailCall) fg.nodes)) (pure fg) $ do
    callerScc <- readIdTableOr sccOf fi 0
    vis <- newSTBitSet meta.nodeCap; dirty <- newSTVec 16; stk <- newSTVec 16
    demoteMap <- newSTTable (definitionCapacity fg)
    addedRef <- newSTRef (the (List UOpNode) [])
    nextIdRef <- newSTRef (definitionCapacity fg)
    let checkArgs : Nat -> List UOpId -> Nat -> ST s Bool
        checkArgs _ [] _ = pure False
        checkArgs cOff (u :: us) rem =
          if rem == 0 then pure False
          else do
            isBor <- testBitST finalBorrow cOff
            bad <- ifST isBor (walkLoanRootsST env meta vis dirty stk (testBitST finalBorrow) u) (pure False)
            ifST bad (pure True) (checkArgs (S cOff) us (minus rem 1))
    forEachST fg.nodes (\nd => case nd.instr of
      InstTailCall calleeNm => whenJustST (smLookup calleeNm env.fnIdByName) (\cfi => do
        calleeScc <- readIdTableOr sccOf cfi 0
        isRec <- testBitST cyclic cfi
        whenST (callerScc /= calleeScc && isRec && not (protected calleeNm)) $
          whenJustST !(readSTVec env.fnMetas cfi) (\cMeta =>
            unlessST (hasUniqueSumParam cMeta.fg) $ do
              needs <- checkArgs cMeta.pOff nd.src cMeta.pLen
              whenST needs $ do
                cid <- readSTRef nextIdRef; writeSTRef nextIdRef (S cid)
                let callNd = (mkStmtNode cid fg.retTy nd.home nd.src (InstCall calleeNm) {result = Refl}).node
                    retNd  = (mkTermNode nd.nodeId nd.home [cid] InstReturn).node
                insertST demoteMap nd.nodeId (cid, retNd)
                modifySTRef addedRef (callNd ::)))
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

export
runBorrowInferenceWithNotes : OptNotesConfig -> (String -> Bool) -> Demands -> UIRModule -> LayoutTable ->
                              (CalleeModes, UIRModule, Nat, List OptNote)
runBorrowInferenceWithNotes noteCfg protected boundaries mod layouts = runST (\s => do
    (env, totP) <- buildBorrowEnv {s} noteCfg boundaries mod.fns layouts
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
      unlessST (privateBoundary boundaries meta.fg.fnName) $
        forRangeST 0 meta.pLen (\pi => writeSTArrayNat paramTag (meta.pOff + pi) (-1))
      forEachST meta.fg.nodes (\nd => do
        Just ct <- pure (directCall nd) | Nothing => fixedUses env meta nd
        Just cfi <- pure (smLookup ct.callee env.fnIdByName) | Nothing => fixedUses env meta nd
        whenST (fi == cfi) (setBitST selfRec fi)
        whenST (ct.kind == DirectCall) (setBitST hasNonTail cfi)
        modifyIdTable adj fi (cfi ::)
        Just callee <- readSTVec env.fnMetas cfi | Nothing => fixedUses env meta nd
        True <- pure (length nd.src == callee.pLen) | False => do
          forRangeST 0 callee.pLen (\pi => writeSTArrayNat paramTag (callee.pOff + pi) (-1))
          fixedUses env meta nd
        linkArgs (fi == cfi) meta callee.pOff (maybe [] (.args) callee.mRoot) nd.src)))
    drainVisitOnce exclusive $ \gs => do
      enqueueClear env gs
      forEachST !(lookupOrST forwarded gs []) reserve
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
          InstTailCall calleeNm => whenJustST (smLookup calleeNm env.fnIdByName) (\cfi => do
            calleeScc <- readIdTableOr sccOf cfi 0
            isRec <- testBitST cyclic cfi
            mCallee <- readSTVec env.fnMetas cfi
            whenJustST mCallee (\cMeta =>
              whenST (callerScc == calleeScc || not isRec || protected calleeNm || hasUniqueSumParam cMeta.fg) $
                checkTailCallArgs env meta cMeta vis dirty stk reached 0 nd.src))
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
    slots <- newSTArray {s} nFns (the (Maybe (List BlockArg)) Nothing)
    pCtors <- newSTArray {s} nFns (the (Maybe (List (UOpId, Nat))) Nothing)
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
        writeSTArrayNat slots fi fg2.rootArgs
        cTags <- collectTags meta.pOff (fromMaybe [] fg2.rootArgs)
        writeSTArrayNat pCtors fi (Just cTags)
        _ <- pushSTVec outFns fg2
        modifySTRef totCnt (+ c)))
    fns' <- toListSTVec outFns; cnt <- readSTRef totCnt
    calls <- freezeSTArray slots; ctors <- freezeSTArray pCtors
    notes <- readOptNotesST env.optNotes
    pure (Resolved env.fnIdByName (MkDenseIndex calls) (MkDenseIndex ctors), { fns := fns' } mod, cnt, notes))
