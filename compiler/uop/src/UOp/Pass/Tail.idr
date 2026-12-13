-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Tail-call marking (`NF_MUST_TAIL`), Tail Recursion Modulo Cons (TRMC via
||| `OpHole` + `OpLoop`), associative/commutative accumulator loop lowering
||| (`AccumLoop` over closed `AccumOp` + `BuiltinSym`, zero string comparisons),
||| and self-recursive `OpTailCall` -> `OpLoop` + `OpJump` promotion in flat
||| O(N + E) `Linear.ST` (`STTables`).
module UOp.Pass.Tail

import Data.Bits
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout
import UOp.Pass.Borrow
import UOp.Pass.Demand
import UOp.Pass.Ordered
import UOp.Pass.STTables
import public UOp.Pass.TailLoop
import public UOp.Pass.TailTrmc

%hide Prelude.(>>)
%default total

-- Tail pass statistics

public export
record TailStats where
  constructor MkTailStats
  tailCallsMarked   : Nat
  selfLoopsLowered  : Nat
  trmcLoopsLowered  : Nat
  accumLoopsLowered : Nat

public export
Eq TailStats where
  a == b = a.tailCallsMarked   == b.tailCallsMarked
        && a.selfLoopsLowered  == b.selfLoopsLowered
        && a.trmcLoopsLowered  == b.trmcLoopsLowered
        && a.accumLoopsLowered == b.accumLoopsLowered

public export
Show TailStats where
  show s = "TailStats{musttail=" ++ show s.tailCallsMarked
        ++ ", selfLoops=" ++ show s.selfLoopsLowered
        ++ ", trmc=" ++ show s.trmcLoopsLowered
        ++ ", accum=" ++ show s.accumLoopsLowered ++ "}"

-- 1. Trailing `Call + Return` -> `OpTailCall` promotion & `NF_MUST_TAIL` marking

buildFnSigMap : List FnGraph -> StrMap (FnGraph, Nat) -> StrMap (FnGraph, Nat)
buildFnSigMap [] acc = acc
buildFnSigMap (fg :: rest) acc =
  let acc1 = case smLookup fg.fnName acc of
               Just _  => acc
               Nothing => smInsert fg.fnName (fg, length fg.params) acc
  in buildFnSigMap rest acc1

calleeCompatibleMap : StrMap (FnGraph, Nat) -> Ty -> UOpNode -> Bool
calleeCompatibleMap sigMap callerRet callNd =
  case callNd.arg of
    ArgCall _ nm =>
      case smLookup nm sigMap of
        Just (callee, calleeArity) => callee.retTy == callerRet && length callNd.src == calleeArity
        Nothing                       => False
    _ => False

lastElem : List a -> Maybe a
lastElem [] = Nothing
lastElem [x] = Just x
lastElem (_ :: xs) = lastElem xs

initList : List a -> List a
initList [] = []
initList [_] = []
initList (x :: xs) = x :: initList xs

-- An empty join returning its sole owned parameter is the same exit.
-- Cache each answer, marking a pending chain false so cycles never qualify.
returnsValueST : STFnArena s -> STNatMap s Bool -> List RegionNode -> Instruction -> ST s Bool
returnsValueST arena seen rs InstReturn = pure True
returnsValueST arena seen (_ :: rs) (InstJump j) = do
  Nothing <- lookupNatMap seen j | Just result => pure result
  insertNatMap seen j False
  Just join <- lookupRegionST arena j | Nothing => pure False
  let (RgnJoin, [p], []) = (join.kind, join.params, join.stmts) | _ => pure False
  Just (MkUOpNode _ _ _ _ [] (InstParam 0 Owned)) <- lookupNodeST arena p | _ => pure False
  Just exit <- lookupNodeST arena join.term | Nothing => pure False
  let True = exit.src == [p] | False => pure False
  result <- returnsValueST arena seen rs exit.instr
  insertNatMap seen j result
  pure result
returnsValueST _ _ _ _ = pure False

markTailCallsInFnST : DropOrder -> StrMap (FnGraph, Nat) -> FnGraph -> ST s FnGraph
markTailCallsInFnST order sigMap fg0 =
  ifST (not (any (\n => n.op == OpCall || n.op == OpTailCall) fg0.nodes)) (pure fg0) $ do
    arena   <- loadFnArenaST fg0
    nCap0   <- readSTRef arena.nextNode
    rCap0   <- readSTRef arena.nextRgn
    let nCap = max 1 nCap0
    let rCap = max 1 rCap0
    uses      <- countNodeUsesTableST nCap fg0.nodes
    fnRetBS   <- computeFnRetRgnsST arena.rgnMap fg0.regions rCap
    seen      <- newSTNatMap 4
    removedBS <- newSTBitSet nCap
    hasRemRef <- newSTRef False
    forEachST fg0.regions (\rn0 => do
      isFr <- testBitST fnRetBS rn0.rgnId
      whenST isFr $ do
        mRn <- lookupRegionST arena rn0.rgnId
        whenJustST mRn (\rn => do
          mTerm <- lookupNodeST arena rn.term
          whenJustST mTerm (\termNd =>
            case (order, termNd.op, termNd.src) of
              (_, OpTailCall, _) =>
                whenST (not (hasFlag termNd.flags nfMustTail) && calleeCompatibleMap sigMap fg0.retTy termNd) $ do
                  putNodeST arena ({ flags := termNd.flags .|. nfMustTail } termNd)
              (SilentDrops, _, [retVal]) => do
                True <- returnsValueST arena seen fg0.regions termNd.instr | False => pure ()
                uCnt <- readIdTableOr uses retVal 0
                whenST (lastElem rn.stmts == Just retVal && uCnt == 1) $ do
                  mCall <- lookupNodeST arena retVal
                  whenJustST mCall (\callNd =>
                    whenST (calleeCompatibleMap sigMap fg0.retTy callNd) $ do
                      InstCall fid nm <- pure callNd.instr | _ => pure ()
                      putNodeST arena ({ ty := TUnit
                                       , src := callNd.src
                                       , instr := InstTailCall fid nm
                                       , flags := termNd.flags .|. nfMustTail } termNd)
                      putRegionST arena ({ stmts := initList rn.stmts } rn)
                      setBitST removedBS retVal
                      writeSTRef hasRemRef True)
              _ => pure ())))
    hasRem <- readSTRef hasRemRef
    ifST hasRem (compactFnArenaST arena removedBS) (freezeFnArenaST arena)

export
exposeTailCalls : DropOrder -> UIRModule -> UIRModule
exposeTailCalls order mod = runST (\s => do
  let sigMap = buildFnSigMap mod.fns smEmpty
  outVec <- newSTVec (max 4 (length mod.fns))
  forEachST mod.fns (\fg => do
    fg1 <- case retainAddressed mod sigMap fg of
      Just joined => pure joined
      Nothing => markTailCallsInFnST {s} order sigMap fg
    _ <- pushSTVec outVec fg1
    pure ())
  fns' <- toListSTVec outVec
  pure ({ fns := fns' } mod))

-- Machine accumulators consume the same license to merge and pad as
-- scheduled reductions. Big integers instead use the runtime's exact ops.
wordIdentity : Width -> Signedness -> AluOp -> Maybe Integer
wordIdentity w s alu = do
  ac <- case alu of
    AluAdd => Just AcAdd
    AluMul => Just AcMul
    AluAnd => Just AcAnd
    AluOr  => Just AcOr
    AluXor => Just AcXor
    _ => Nothing
  let step = MkScalarStep ac (TInt w s) ReduceInt
  case mergeIdentity (foldPermission step 0) of
    Just AddZero => Just 0
    Just NoBits  => Just 0
    Just MulOne  => Just 1
    Just AllBits => Just (maskBits w (-1))
    _ => Nothing

export
data AccumOp : Type where
  WordAccum : (w : Width) -> (s : Signedness) -> (alu : AluOp) -> (bits : Integer) ->
              (0 valid : wordIdentity w s alu = Just bits) -> AccumOp
  AccBigAdd : AccumOp
  AccBigMul : AccumOp

export
Eq AccumOp where
  WordAccum w s a _ _ == WordAccum v t b _ _ = w == v && s == t && a == b
  AccBigAdd == AccBigAdd = True
  AccBigMul == AccBigMul = True
  _ == _ = False

export
isBigAccum : AccumOp -> Bool
isBigAccum (WordAccum _ _ _ _ _) = False
isBigAccum _ = True

export
accumInstr : AccumOp -> Instruction
accumInstr (WordAccum _ _ alu _ _) = InstAlu alu
accumInstr AccBigAdd = InstExtCall (symId SymBigAdd) (symName SymBigAdd)
accumInstr AccBigMul = InstExtCall (symId SymBigMul) (symName SymBigMul)

export
accumTy : AccumOp -> Ty
accumTy (WordAccum w s _ _ _) = TInt w s
accumTy _ = TBig

accumIdentityConst : AccumOp -> ConstVal
accumIdentityConst (WordAccum w s _ bits _) = CBits w s bits
accumIdentityConst AccBigAdd = CBig 0
accumIdentityConst AccBigMul = CBig 1

export
accumBigUsesBuiltinSym : (op : AccumOp) -> isBigAccum op = True ->
                         Either (accumInstr op = InstExtCall (symId SymBigAdd) (symName SymBigAdd))
                                (accumInstr op = InstExtCall (symId SymBigMul) (symName SymBigMul))
accumBigUsesBuiltinSym AccBigAdd _ = Left Refl
accumBigUsesBuiltinSym AccBigMul _ = Right Refl
accumBigUsesBuiltinSym (WordAccum _ _ _ _ _) h = absurd h

export
accumIdentityTy : (op : AccumOp) -> constTy (accumIdentityConst op) = accumTy op
accumIdentityTy (WordAccum _ _ _ _ _) = Refl
accumIdentityTy AccBigAdd = Refl
accumIdentityTy AccBigMul = Refl

wordAccum : Width -> Signedness -> AluOp -> Maybe AccumOp
wordAccum w s alu with (wordIdentity w s alu) proof law
  _ | Just bits = Just (WordAccum w s alu bits law)
  _ | Nothing = Nothing

export
classifyAccumComb : UOpNode -> Ty -> Maybe AccumOp
classifyAccumComb nd retTy =
  if nd.ty /= retTy || length nd.src /= 2 || nd.flags /= 0 then Nothing
  else case (retTy, nd.instr) of
    (TInt w s, InstAlu alu) => wordAccum w s alu
    (TBig, InstExtCall sid nm) => case resolveBuiltinSym sid nm of
      Just SymBigAdd => Just AccBigAdd
      Just SymBigMul => Just AccBigMul
      _ => Nothing
    _ => Nothing

record AccumArm where
  constructor MkAccumArm
  rgnId      : RegionId
  callId     : UOpId
  combId     : UOpId
  stepId     : UOpId
  dropCallId : Maybe UOpId

findDropAfterST : STFnArena s -> UOpId -> List UOpId -> ST s (Maybe UOpId)
findDropAfterST arena target ss = do
  hitRef <- newSTRef (the (Maybe UOpId) Nothing)
  forEachST ss (\sId => do
    cur <- readSTRef hitRef
    whenST (isNothing cur) $ do
      mDn <- lookupNodeST arena sId
      whenJustST mDn (\dn =>
        case (dn.op, dn.src) of
          (OpDrop, [x]) => whenST (x == target) (writeSTRef hitRef (Just dn.nodeId))
          _             => pure ()))
  readSTRef hitRef

findAccumArmInRegionST : STFnArena s -> Nat -> FnGraph -> STIdTable s Nat ->
                         STBitSet s -> STNatMap s Nat -> RegionNode -> ST s (Maybe (AccumOp, AccumArm))
findAccumArmInRegionST arena nCap fg uses fnRetBS stmtPos rn = do
  isFr <- testBitST fnRetBS rn.rgnId
  ifST (not isFr || isNil rn.stmts) (pure Nothing) $ do
    mTerm <- lookupNodeST arena rn.term
    case mTerm of
      Just termNd =>
        case (termNd.op, termNd.src) of
          (OpReturn, [combId]) => do
            mComb <- lookupNodeST arena combId
            case mComb of
              Just combNd => do
                combUses <- readIdTableOr uses combId 0
                ifST (combNd.home /= rn.rgnId || combUses /= 1) (pure Nothing) $
                  case (classifyAccumComb combNd fg.retTy, combNd.src) of
                    (Just aop, [lhs, rhs]) =>
                      ifST (lhs == rhs) (pure Nothing) $ do
                        idxRef <- newSTRef (the Nat 0)
                        forEachST rn.stmts (\sId => do
                          i <- readSTRef idxRef
                          writeSTRef idxRef (S i)
                          insertNatMap stmtPos sId i)
                        let paramLen = length fg.params
                        let selfIdxST : UOpId -> ST s (Maybe Nat)
                            selfIdxST candId = do
                              mCn <- lookupNodeST arena candId
                              case mCn of
                                Just cn =>
                                  case (cn.op, cn.arg) of
                                    (OpCall, ArgCall _ nm) =>
                                      ifST (nm == fg.fnName && length cn.src == paramLen && cn.home == rn.rgnId)
                                        (lookupNatMap stmtPos candId)
                                        (pure Nothing)
                                    _ => pure Nothing
                                Nothing => pure Nothing
                        lIdx <- selfIdxST lhs
                        rIdx <- selfIdxST rhs
                        let picked : Maybe (UOpId, UOpId, Nat) =
                              case (lIdx, rIdx) of
                                (Just li, Just ri) => if li > ri then Just (lhs, rhs, li) else Just (rhs, lhs, ri)
                                (Just li, Nothing) => Just (lhs, rhs, li)
                                (Nothing, Just ri) => Just (rhs, lhs, ri)
                                (Nothing, Nothing) => Nothing
                        res <- case picked of
                          Nothing => pure Nothing
                          Just (callId, stepId, callStmtIdx) => do
                            let big = isBigAccum aop
                            uCnt <- readIdTableOr uses callId 0
                            okAndDrop <- ifST (not big)
                              (pure (if uCnt == 1 then Just Nothing else Nothing))
                              (do mCIdx <- lookupNatMap stmtPos combId
                                  case mCIdx of
                                    Nothing => pure Nothing
                                    Just cIdx =>
                                      ifST (cIdx <= callStmtIdx) (pure Nothing) $
                                        ifST (uCnt == 1) (pure (Just Nothing)) $
                                          ifST (uCnt == 2)
                                            (do mDrop <- findDropAfterST arena callId (dropPrefixN (S cIdx) rn.stmts)
                                                pure (map Just mDrop))
                                            (pure Nothing))
                            case okAndDrop of
                              Nothing => pure Nothing
                              Just mDrop => do
                                clean <- hasCleanTrailingGapST arena.nodeMap nCap fg.params rn callStmtIdx callId
                                           (\sId => sId == combId || Just sId == mDrop)
                                pure (if clean then Just (aop, MkAccumArm rn.rgnId callId combId stepId mDrop) else Nothing)
                        forEachST rn.stmts (deleteNatMap stmtPos)
                        pure res
                    _ => pure Nothing
              Nothing => pure Nothing
          _ => pure Nothing
      Nothing => pure Nothing

lowerAccumInFnST : FnGraph -> ST s (Maybe FnGraph)
lowerAccumInFnST fg0 =
  let retOk = case fg0.retTy of TInt _ _ => True; TBig => True; _ => False
  in ifST (not retOk || isNil fg0.nodes || isNil fg0.regions || hasLoopBlockingOps fg0) (pure Nothing) $ do
       arena   <- loadFnArenaST fg0
       nCap0   <- readSTRef arena.nextNode
       rCap0   <- readSTRef arena.nextRgn
       let nCap = max 1 nCap0
       let rCap = max 1 rCap0
       uses      <- countNodeUsesTableST nCap fg0.nodes
       fnRetBS   <- computeFnRetRgnsST arena.rgnMap fg0.regions rCap
       stmtPos   <- newSTNatMap (max 4 nCap)
       kindRef   <- newSTRef (the (Maybe AccumOp) Nothing)
       mixedRef  <- newSTRef False
       armsVec   <- newSTVec 4
       armRgnBS  <- newSTBitSet rCap
       forEachST fg0.regions (\rn => do
         mixed <- readSTRef mixedRef
         unlessST mixed $ do
           mRes <- findAccumArmInRegionST arena nCap fg0 uses fnRetBS stmtPos rn
           whenJustST mRes (\(k, arm) => do
             curK <- readSTRef kindRef
             case curK of
               Nothing => do
                 writeSTRef kindRef (Just k)
                 _ <- pushSTVec armsVec arm
                 setBitST armRgnBS arm.rgnId
               Just k0 =>
                 ifST (k0 == k)
                   (do _ <- pushSTVec armsVec arm; setBitST armRgnBS arm.rgnId)
                   (writeSTRef mixedRef True)))
       mixed  <- readSTRef mixedRef
       mKind  <- readSTRef kindRef
       armCnt <- lenSTVec armsVec
       case (mixed, mKind) of
         (False, Just aop) =>
           ifST (armCnt == 0) (pure Nothing) $ do
             let big = isBigAccum aop
             lp <- wrapFnBodyInStateLoopST arena (IdentityValue (accumIdentityConst aop)
                     (if big then Owned else Borrow))
             removedBS <- newSTBitSet nCap
             forRangeST 0 armCnt (\i => do
               mArm <- readSTVec armsVec i
               whenJustST mArm (\arm => do
                 mCall <- lookupNodeST arena arm.callId
                 let callArgs = case mCall of Just cn => cn.src; Nothing => []
                 mComb <- lookupNodeST arena arm.combId
                 whenJustST mComb (\cNd => putNodeST arena ({ src := [lp.loopStateId, arm.stepId] } cNd))
                 whenST big $
                   case arm.dropCallId of
                     Just dId => do
                       mDn <- lookupNodeST arena dId
                       whenJustST mDn (\dNd => putNodeST arena ({ src := [lp.loopStateId] } dNd))
                     Nothing => do
                       dropAcc <- appendFreshStmtST arena 0 TUnit arm.rgnId [lp.loopStateId] (InstDrop DropFull)
                       mArn <- lookupRegionST arena arm.rgnId
                       whenJustST mArn (\arn =>
                         let stmts1 = case findStmtIdx arm.combId arn.stmts of
                                        Just cPos => insertAfterIdx cPos dropAcc arn.stmts
                                        Nothing   => arn.stmts ++ [dropAcc]
                         in putRegionST arena ({ stmts := stmts1 } arn))
                 mArn2 <- lookupRegionST arena arm.rgnId
                 whenJustST mArn2 (\arn => do
                   let stmts1 = case findStmtIdx arm.callId arn.stmts of
                                  Just pos => removeAt pos arn.stmts
                                  Nothing  => arn.stmts
                   putRegionST arena ({ stmts := stmts1 } arn)
                   rewriteTermToJumpST arena arn.term arm.combId callArgs lp.loopR)
                 setBitST removedBS arm.callId))
             rewriteStateLoopExitsST arena fnRetBS lp (testBitST armRgnBS) (\rid, val, fromCall => do
               let args = [lp.loopStateId, val]
               finalId <- case aop of
                 WordAccum w sign op _ _ => appendFreshPureST arena 0 (TInt w sign) rid args (InstAlu op)
                 AccBigAdd => appendFreshStmtST arena 0 TBig rid args (accumInstr AccBigAdd)
                 AccBigMul => appendFreshStmtST arena 0 TBig rid args (accumInstr AccBigMul)
               ifST (not big) (pure finalId) $ do
                 dropAcc <- appendFreshStmtST arena 0 TUnit rid [lp.loopStateId] (InstDrop DropFull)
                 needDropVal <- ifST fromCall (pure True) $ do
                   mVn <- lookupNodeST arena val
                   pure (case mVn of Just vn => vn.op /= OpConst; Nothing => False)
                 extraDrops <- ifST needDropVal
                   (do dv <- appendFreshStmtST arena 0 TUnit rid [val] (InstDrop DropFull); pure [dv])
                   (pure (the (List UOpId) []))
                 mRn <- lookupRegionST arena rid
                 whenJustST mRn (\rn =>
                   putRegionST arena ({ stmts := rn.stmts ++ (finalId :: dropAcc :: extraDrops) } rn))
                 pure finalId)
             fgOut <- compactFnArenaST arena removedBS
             pure (Just fgOut)
         _ => pure Nothing

-- 3. Top-level Tail pass orchestration

public export
runTailPassWithStats : UIRModule -> LayoutTable -> (UIRModule, TailStats)
runTailPassWithStats mod1 layouts =
  let multiSccMap    = computeMultiFnSccSet mod1
      usedNames0     = foldl (\m, f => smInsert f.fnName () m) smEmpty mod1.fns
  in runST (\s => do
    (cTbl, lTbl) <- buildSumTablesST {s} mod1 layouts
    usedRef <- newSTRef usedNames0
    outVec  <- newSTVec (max 4 (length mod1.fns))
    markedRef <- newSTRef (the Nat 0)
    selfRef <- newSTRef (the Nat 0)
    trmcRef <- newSTRef (the Nat 0)
    accRef  <- newSTRef (the Nat 0)
    forEachST mod1.fns (\fg => do
      -- Count surviving transfers. A borrowed argument with a local owner
      -- may have required a continuation during reference counting.
      modifySTRef markedRef (\acc => foldl (\k, n =>
        if n.op == OpTailCall && hasFlag n.flags nfMustTail then S k else k) acc fg.nodes)
      let inMulti = isJust (smLookup fg.fnName multiSccMap)
      ifST inMulti
        (do mAcc <- lowerAccumInFnST fg
            case mAcc of
              Just fgA => do _ <- pushSTVec outVec fgA; modifySTRef accRef S
              Nothing  => do _ <- pushSTVec outVec fg; pure ())
        (do used <- readSTRef usedRef
            mPlan <- lowerTrmcPlanInFnST used cTbl lTbl fg
            case mPlan of
              Just (TrmcSingleLoop fgT) => do
                _ <- pushSTVec outVec fgT
                modifySTRef trmcRef S
              Just (TrmcSplitWorker fgE fgW) => do
                writeSTRef usedRef (smInsert fgW.fnName () used)
                _ <- pushSTVec outVec fgE
                _ <- pushSTVec outVec fgW
                modifySTRef trmcRef S
              Nothing  => do
                mAcc <- lowerAccumInFnST fg
                case mAcc of
                  Just fgA => do _ <- pushSTVec outVec fgA; modifySTRef accRef S
                  Nothing  =>
                    case lowerSelfTailLoopInFn fg of
                      Just fgS => do _ <- pushSTVec outVec fgS; modifySTRef selfRef S
                      Nothing  => do _ <- pushSTVec outVec fg; pure ()))
    fns'    <- toListSTVec outVec
    marked <- readSTRef markedRef
    selfCnt <- readSTRef selfRef
    trmcCnt <- readSTRef trmcRef
    accCnt  <- readSTRef accRef
    pure ({ fns := fns' } mod1, MkTailStats marked selfCnt trmcCnt accCnt))
