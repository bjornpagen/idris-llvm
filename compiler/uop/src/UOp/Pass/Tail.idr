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

public export
zeroTailStats : TailStats
zeroTailStats = MkTailStats 0 0 0 0

-- 1. Trailing `Call + Return` -> `OpTailCall` promotion & `NF_MUST_TAIL` marking

buildFnSigMap : List FnGraph -> StrMap (Ty, Nat) -> StrMap (Ty, Nat)
buildFnSigMap [] acc = acc
buildFnSigMap (fg :: rest) acc =
  let acc1 = case smLookup fg.fnName acc of
               Just _  => acc
               Nothing => smInsert fg.fnName (fg.retTy, length fg.params) acc
  in buildFnSigMap rest acc1

calleeCompatibleMap : StrMap (Ty, Nat) -> Ty -> UOpNode -> Bool
calleeCompatibleMap sigMap callerRet callNd =
  case callNd.arg of
    ArgCall _ nm =>
      case smLookup nm sigMap of
        Just (calleeRet, calleeArity) => calleeRet == callerRet && length callNd.src == calleeArity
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

markTailCallsInFnST : StrMap (Ty, Nat) -> FnGraph -> ST s (FnGraph, Nat)
markTailCallsInFnST sigMap fg0 =
  ifST (isNil fg0.nodes) (pure (fg0, 0)) $ do
    arena   <- loadFnArenaST fg0
    nCap0   <- readSTRef arena.nextNode
    rCap0   <- readSTRef arena.nextRgn
    let nCap = max 1 nCap0
    let rCap = max 1 rCap0
    uses      <- countNodeUsesTableST nCap fg0.nodes
    fnRetBS   <- computeFnRetRgnsST arena.rgnMap fg0.regions rCap
    removedBS <- newSTBitSet nCap
    hasRemRef <- newSTRef False
    markedRef <- newSTRef (the Nat 0)
    forEachST fg0.regions (\rn0 => do
      isFr <- testBitST fnRetBS rn0.rgnId
      whenST isFr $ do
        mRn <- lookupRegionST arena rn0.rgnId
        whenJustST mRn (\rn => do
          mTerm <- lookupNodeST arena rn.term
          whenJustST mTerm (\termNd =>
            case (termNd.op, termNd.src) of
              (OpReturn, [retVal]) => do
                uCnt <- readIdTableOr uses retVal 0
                whenST (lastElem rn.stmts == Just retVal && uCnt == 1) $ do
                  mCall <- lookupNodeST arena retVal
                  whenJustST mCall (\callNd =>
                    whenST (callNd.op == OpCall && calleeCompatibleMap sigMap fg0.retTy callNd) $ do
                      putNodeST arena ({ op := OpTailCall
                                       , ty := TUnit
                                       , src := callNd.src
                                       , arg := callNd.arg
                                       , flags := termNd.flags .|. nfMustTail } termNd)
                      putRegionST arena ({ stmts := initList rn.stmts } rn)
                      setBitST removedBS retVal
                      writeSTRef hasRemRef True
                      modifySTRef markedRef S)
              (OpTailCall, _) =>
                whenST (not (hasFlag termNd.flags nfMustTail) && calleeCompatibleMap sigMap fg0.retTy termNd) $ do
                  putNodeST arena ({ flags := termNd.flags .|. nfMustTail } termNd)
                  modifySTRef markedRef S
              _ => pure ())))
    hasRem <- readSTRef hasRemRef
    fgOut  <- ifST hasRem (compactFnArenaST arena removedBS) (freezeFnArenaST arena)
    marked <- readSTRef markedRef
    pure (fgOut, marked)

public export
runTailCallMarking : UIRModule -> (UIRModule, Nat)
runTailCallMarking mod = runST (\s => do
  let sigMap = buildFnSigMap mod.fns smEmpty
  outVec <- newSTVec (max 4 (length mod.fns))
  cntRef <- newSTRef (the Nat 0)
  forEachST mod.fns (\fg => do
    (fg1, c) <- markTailCallsInFnST {s} sigMap fg
    _ <- pushSTVec outVec fg1
    modifySTRef cntRef (+ c))
  fns' <- toListSTVec outVec
  cnt  <- readSTRef cntRef
  pure ({ fns := fns' } mod, cnt))

-- 2. Associative + commutative accumulator loop lowering (`AccumLoop`, ZERO strings!)

public export
data AccumOp = AccAdd | AccMul | AccAnd | AccOr | AccXor | AccBigAdd | AccBigMul

public export
Eq AccumOp where
  AccAdd    == AccAdd    = True
  AccMul    == AccMul    = True
  AccAnd    == AccAnd    = True
  AccOr     == AccOr     = True
  AccXor    == AccXor    = True
  AccBigAdd == AccBigAdd = True
  AccBigMul == AccBigMul = True
  _         == _         = False

public export
isBigAccum : AccumOp -> Bool
isBigAccum AccBigAdd = True
isBigAccum AccBigMul = True
isBigAccum _         = False

public export
accumBuiltinSym : AccumOp -> Maybe BuiltinSym
accumBuiltinSym AccBigAdd = Just SymBigAdd
accumBuiltinSym AccBigMul = Just SymBigMul
accumBuiltinSym _         = Nothing

public export
accumAluOp : AccumOp -> Maybe AluOp
accumAluOp AccAdd = Just AluAdd
accumAluOp AccMul = Just AluMul
accumAluOp AccAnd = Just AluAnd
accumAluOp AccOr  = Just AluOr
accumAluOp AccXor = Just AluXor
accumAluOp _      = Nothing

public export
accumIdentityConst : AccumOp -> Ty -> ConstVal
accumIdentityConst AccBigAdd _ = CBig 0
accumIdentityConst AccBigMul _ = CBig 1
accumIdentityConst op (TInt w s) =
  let raw : Integer = case op of
                        AccMul => 1
                        AccAnd => maskBits w (-1)
                        _      => 0
  in CBits w s raw
accumIdentityConst _ _ = CUnit

||| Machine-checked invariant: every big-integer accumulator op dispatches strictly
||| through closed `BuiltinSym` (`SymBigAdd` / `SymBigMul`), never string names.
public export
accumBigUsesBuiltinSym : (op : AccumOp) -> isBigAccum op = True ->
                         Either (accumBuiltinSym op = Just SymBigAdd)
                                (accumBuiltinSym op = Just SymBigMul)
accumBigUsesBuiltinSym AccBigAdd _ = Left Refl
accumBigUsesBuiltinSym AccBigMul _ = Right Refl
accumBigUsesBuiltinSym AccAdd    h = absurd h
accumBigUsesBuiltinSym AccMul    h = absurd h
accumBigUsesBuiltinSym AccAnd    h = absurd h
accumBigUsesBuiltinSym AccOr     h = absurd h
accumBigUsesBuiltinSym AccXor    h = absurd h

||| Machine-checked invariant: integer accumulator identity constants always match `TInt w s`.
public export
accumIntIdentityTy : (op : AccumOp) -> (w : Width) -> (s : Signedness) ->
                     isBigAccum op = False ->
                     constTy (accumIdentityConst op (TInt w s)) = TInt w s
accumIntIdentityTy AccAdd    _ _ _ = Refl
accumIntIdentityTy AccMul    _ _ _ = Refl
accumIntIdentityTy AccAnd    _ _ _ = Refl
accumIntIdentityTy AccOr     _ _ _ = Refl
accumIntIdentityTy AccXor    _ _ _ = Refl
accumIntIdentityTy AccBigAdd _ _ h = absurd h
accumIntIdentityTy AccBigMul _ _ h = absurd h

||| Machine-checked invariant: big-integer accumulator identity constants always have type `TBig`.
public export
accumBigIdentityTy : (op : AccumOp) -> isBigAccum op = True ->
                     constTy (accumIdentityConst op TBig) = TBig
accumBigIdentityTy AccBigAdd _ = Refl
accumBigIdentityTy AccBigMul _ = Refl
accumBigIdentityTy AccAdd    h = absurd h
accumBigIdentityTy AccMul    h = absurd h
accumBigIdentityTy AccAnd    h = absurd h
accumBigIdentityTy AccOr     h = absurd h
accumBigIdentityTy AccXor    h = absurd h

classifyAccumComb : UOpNode -> Ty -> Maybe AccumOp
classifyAccumComb nd retTy =
  if nd.ty /= retTy || length nd.src /= 2 then Nothing
  else case (retTy, nd.op, nd.arg) of
    (TInt _ _, OpAlu, ArgAlu AluAdd) => Just AccAdd
    (TInt _ _, OpAlu, ArgAlu AluMul) => Just AccMul
    (TInt _ _, OpAlu, ArgAlu AluAnd) => Just AccAnd
    (TInt _ _, OpAlu, ArgAlu AluOr)  => Just AccOr
    (TInt _ _, OpAlu, ArgAlu AluXor) => Just AccXor
    (TBig, OpExtCall, ArgExtSym sid nm) =>
      case resolveBuiltinSym sid nm of
        Just SymBigAdd => Just AccBigAdd
        Just SymBigMul => Just AccBigMul
        _              => Nothing
    _ => Nothing

emitAccumCombineST : STFnArena s -> AccumOp -> Ty -> RegionId -> UOpId -> UOpId -> ST s UOpId
emitAccumCombineST arena op retTy rid lhs rhs =
  case accumBuiltinSym op of
    Just bs => appendFreshNodeST arena OpExtCall 0 retTy rid [lhs, rhs] (ArgExtSym (symId bs) (symName bs))
    Nothing =>
      let aop = fromMaybe AluAdd (accumAluOp op)
      in appendFreshNodeST arena OpAlu 0 retTy rid [lhs, rhs] (ArgAlu aop)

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
             let idConst = accumIdentityConst aop fg0.retTy
             lp <- wrapFnBodyInStateLoopST arena fg0.retTy (if big then Owned else Borrow)
                     OpConst (ArgConst idConst) False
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
                       dropAcc <- appendFreshNodeST arena OpDrop 0 TUnit arm.rgnId [lp.loopStateId] (ArgDrop DropFull)
                       mArn <- lookupRegionST arena arm.rgnId
                       whenJustST mArn (\arn =>
                         let stmts1 = case findStmtIdx arn arm.combId of
                                        Just cPos => insertAfterIdx cPos dropAcc arn.stmts
                                        Nothing   => arn.stmts ++ [dropAcc]
                         in putRegionST arena ({ stmts := stmts1 } arn))
                 mArn2 <- lookupRegionST arena arm.rgnId
                 whenJustST mArn2 (\arn => do
                   let stmts1 = case findStmtIdx arn arm.callId of
                                  Just pos => removeAtIdx pos arn.stmts
                                  Nothing  => arn.stmts
                   putRegionST arena ({ stmts := stmts1 } arn)
                   rewriteTermToJumpST arena arn.term arm.combId callArgs lp.loopR)
                 setBitST removedBS arm.callId))
             rewriteStateLoopExitsST arena fnRetBS lp (testBitST armRgnBS) (\rid, val, fromCall => do
               finalId <- emitAccumCombineST arena aop fg0.retTy rid lp.loopStateId val
               ifST (not big) (pure finalId) $ do
                 dropAcc <- appendFreshNodeST arena OpDrop 0 TUnit rid [lp.loopStateId] (ArgDrop DropFull)
                 needDropVal <- ifST fromCall (pure True) $ do
                   mVn <- lookupNodeST arena val
                   pure (case mVn of Just vn => vn.op /= OpConst; Nothing => False)
                 extraDrops <- ifST needDropVal
                   (do dv <- appendFreshNodeST arena OpDrop 0 TUnit rid [val] (ArgDrop DropFull); pure [dv])
                   (pure (the (List UOpId) []))
                 mRn <- lookupRegionST arena rid
                 whenJustST mRn (\rn =>
                   putRegionST arena ({ stmts := rn.stmts ++ (finalId :: dropAcc :: extraDrops) } rn))
                 pure finalId)
             fgOut <- compactFnArenaST arena removedBS
             pure (Just fgOut)
         _ => pure Nothing

||| Lower self-recursive associative/commutative integer or `TBig` functions
||| (e.g., `sumList`, `lenList`, `prodList`) into constant-stack accumulator loops.
public export
lowerAccumInFn : FnGraph -> Maybe FnGraph
lowerAccumInFn fg0 = runST (\s => lowerAccumInFnST {s} fg0)

-- 3. Top-level Tail pass orchestration

public export
runTailPassWithStats : UIRModule -> LayoutTable -> (UIRModule, TailStats)
runTailPassWithStats mod0 layouts =
  let (mod1, marked) = runTailCallMarking mod0
      multiSccMap    = computeMultiFnSccSet mod1
      usedNames0     = foldl (\m, f => smInsert f.fnName () m) smEmpty mod1.fns
  in runST (\s => do
    (cTbl, lTbl) <- buildSumTablesST {s} mod1 layouts
    usedRef <- newSTRef usedNames0
    outVec  <- newSTVec (max 4 (length mod1.fns))
    selfRef <- newSTRef (the Nat 0)
    trmcRef <- newSTRef (the Nat 0)
    accRef  <- newSTRef (the Nat 0)
    forEachST mod1.fns (\fg => do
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
    selfCnt <- readSTRef selfRef
    trmcCnt <- readSTRef trmcRef
    accCnt  <- readSTRef accRef
    pure ({ fns := fns' } mod1, MkTailStats marked selfCnt trmcCnt accCnt))

public export
runTailPass : UIRModule -> LayoutTable -> UIRModule
runTailPass mod layouts = Builtin.fst (runTailPassWithStats mod layouts)
