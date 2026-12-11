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

-- 2. TRMC destination-passing hole transformation (`OpHole` + `OpLoop`)

listAtT : Nat -> List a -> Maybe a
listAtT _ [] = Nothing
listAtT Z (x :: _) = Just x
listAtT (S k) (_ :: xs) = listAtT k xs

buildSumTablesST : UIRModule -> LayoutTable -> ST s (STNatMap s (List (List Ty)), STNatMap s SumLayoutInfo)
buildSumTablesST mod layouts = do
  let sCap = max 4 (foldl (\m, (sid, _) => max m (S sid)) 0 mod.sums)
  let lCap = max 4 (foldl (\m, si => max m (S si.sumId)) 0 layouts.sums)
  cTbl <- newSTNatMap sCap
  lTbl <- newSTNatMap lCap
  forEachST mod.sums     (\(sid, cs) => insertNatMap cTbl sid cs)
  forEachST layouts.sums (\si        => insertNatMap lTbl si.sumId si)
  pure (cTbl, lTbl)

isTrmcCtorNodeST : STNatMap s (List (List Ty)) -> STNatMap s SumLayoutInfo -> UOpNode -> ST s Bool
isTrmcCtorNodeST sumCtorsTbl sumLayoutTbl nd =
  case (nd.op, nd.arg) of
    (OpCon, ArgCon sid cid hmask) =>
      ifST (hmask == 0 && not (isStaticCellFlag nd.flags)) (ctorValidST sid cid) (pure False)
    (OpReuse, ArgReuse sid cid _) =>
      ifST (not (isNil nd.src)) (ctorValidST sid cid) (pure False)
    _ => pure False
  where
    ctorValidST : Nat -> Nat -> ST s Bool
    ctorValidST sid cid = do
      mCs <- lookupNatMap sumCtorsTbl sid
      case mCs of
        Nothing => pure False
        Just cs =>
          ifST (cid >= length cs) (pure False) $ do
            mSl <- lookupNatMap sumLayoutTbl sid
            pure $ case mSl of
              Nothing => True
              Just sl =>
                sumKind sl /= ZeroWord &&
                case findCtor cid sl of
                  Just cl => not (ctorIsAtom cl)
                  Nothing => True

record TrmcArm where
  constructor MkTrmcArm
  rgnId        : RegionId
  callId       : UOpId
  topId        : UOpId
  botId        : UOpId
  holeFieldIdx : Nat
  botIsReuse   : Bool

ctorSidCid : UOpNode -> Maybe (Nat, Nat, Bool, List UOpId)
ctorSidCid nd =
  case (nd.op, nd.arg, nd.src) of
    (OpCon,   ArgCon sid cid _,   fs)      => Just (sid, cid, False, fs)
    (OpReuse, ArgReuse sid cid _, _ :: fs) => Just (sid, cid, True, fs)
    _ => Nothing

findTrmcArmInRegionST : STNatMap s (List (List Ty)) -> STNatMap s SumLayoutInfo ->
                        STFnArena s -> Nat -> FnGraph -> STIdTable s Nat ->
                        STBitSet s -> STNatMap s Nat -> RegionNode -> ST s (Maybe TrmcArm)
findTrmcArmInRegionST sumCtorsTbl sumLayoutTbl arena nCap fg uses fnRetBS stmtPos rn = do
  isFr <- testBitST fnRetBS rn.rgnId
  ifST (not isFr || length rn.stmts < 2) (pure Nothing) $ do
    mTerm <- lookupNodeST arena rn.term
    case mTerm of
      Just termNd =>
        case (termNd.op, termNd.src) of
          (OpReturn, [topId]) => do
            mTop <- lookupNodeST arena topId
            case mTop of
              Just topNd => do
                topUses <- readIdTableOr uses topId 0
                isCtor  <- isTrmcCtorNodeST sumCtorsTbl sumLayoutTbl topNd
                ifST (topNd.home /= rn.rgnId || topNd.ty /= fg.retTy || topUses /= 1 || not isCtor)
                  (pure Nothing) $ do
                    idxRef <- newSTRef (the Nat 0)
                    forEachST rn.stmts (\sId => do
                      i <- readSTRef idxRef
                      writeSTRef idxRef (S i)
                      insertNatMap stmtPos sId i)
                    hasTop <- containsNatMap stmtPos topId
                    foundRef <- newSTRef (the (Maybe TrmcArm) Nothing)
                    whenST hasTop $ do
                      curIdRef <- newSTRef topId
                      chainRef <- newSTRef [topId]
                      let paramLen = length fg.params
                      whileFuelST 8 $ do
                        curId <- readSTRef curIdRef
                        mCur  <- lookupNodeST arena curId
                        case mCur >>= ctorSidCid of
                          Nothing => pure False
                          Just (sid, cid, isReuse, fieldIds) => do
                            mCs <- lookupNatMap sumCtorsTbl sid
                            case mCs >>= listAtT cid of
                              Nothing => pure False
                              Just ctorFieldTys => do
                                -- Pick self-call field with latest statement index in `rn.stmts`
                                bestSelfRef <- newSTRef (the (Maybe (Nat, Nat, UOpId)) Nothing)
                                fiRef       <- newSTRef (the Nat 0)
                                forEachST (zip fieldIds ctorFieldTys) (\(fid, fty) => do
                                  fi <- readSTRef fiRef
                                  writeSTRef fiRef (S fi)
                                  whenST (fi < 64 && fty == fg.retTy) $ do
                                    mFnd <- lookupNodeST arena fid
                                    whenJustST mFnd (\fNd =>
                                      case (fNd.op, fNd.arg) of
                                        (OpCall, ArgCall _ nm) => do
                                          fUses <- readIdTableOr uses fid 0
                                          whenST (nm == fg.fnName && length fNd.src == paramLen
                                                  && fNd.home == rn.rgnId && fUses == 1) $ do
                                            mCIdx <- lookupNatMap stmtPos fid
                                            whenJustST mCIdx (\cIdx => do
                                              curBest <- readSTRef bestSelfRef
                                              let better = case curBest of
                                                             Just (bIdx, _, _) => cIdx > bIdx
                                                             Nothing           => True
                                              whenST better (writeSTRef bestSelfRef (Just (cIdx, fi, fid))))
                                        _ => pure ()))
                                mBestSelf <- readSTRef bestSelfRef
                                case mBestSelf of
                                  Just (callIdx, holeIdx, callId) => do
                                    chain <- readSTRef chainRef
                                    clean <- hasCleanTrailingGapST arena.nodeMap nCap fg.params rn callIdx callId (\u => elem u chain)
                                    whenST clean $
                                      writeSTRef foundRef (Just (MkTrmcArm rn.rgnId callId topId curId holeIdx isReuse))
                                    pure False
                                  Nothing => do
                                    mCurIdx <- lookupNatMap stmtPos curId
                                    case mCurIdx of
                                      Nothing => pure False
                                      Just curIdx => do
                                        chain <- readSTRef chainRef
                                        bestNextRef <- newSTRef (the (Maybe (Nat, UOpId)) Nothing)
                                        forEachST fieldIds (\fid =>
                                          unlessST (elem fid chain) $ do
                                            mFnd <- lookupNodeST arena fid
                                            whenJustST mFnd (\fNd => do
                                              fUses <- readIdTableOr uses fid 0
                                              whenST (fNd.home == rn.rgnId && fUses == 1) $ do
                                                okC <- isTrmcCtorNodeST sumCtorsTbl sumLayoutTbl fNd
                                                whenST okC $ do
                                                  mNIdx <- lookupNatMap stmtPos fid
                                                  whenJustST mNIdx (\nIdx =>
                                                    whenST (nIdx < curIdx) $ do
                                                      curBest <- readSTRef bestNextRef
                                                      let better = case curBest of
                                                                     Just (bIdx, _) => nIdx > bIdx
                                                                     Nothing        => True
                                                      whenST better (writeSTRef bestNextRef (Just (nIdx, fid))))))
                                        mBestNext <- readSTRef bestNextRef
                                        case mBestNext of
                                          Nothing => pure False
                                          Just (_, nextId) => do
                                            writeSTRef chainRef (nextId :: chain)
                                            writeSTRef curIdRef nextId
                                            pure True
                    forEachST rn.stmts (deleteNatMap stmtPos)
                    readSTRef foundRef
              Nothing => pure Nothing
          _ => pure Nothing
      Nothing => pure Nothing

lowerTrmcInFnST : STNatMap s (List (List Ty)) -> STNatMap s SumLayoutInfo -> FnGraph -> ST s (Maybe FnGraph)
lowerTrmcInFnST sumCtorsTbl sumLayoutTbl fg0 =
  case fg0.retTy of
    TSum retSid =>
      ifST (isNil fg0.nodes || isNil fg0.regions || hasLoopBlockingOps fg0) (pure Nothing) $ do
        arena   <- loadFnArenaST fg0
        nCap0   <- readSTRef arena.nextNode
        rCap0   <- readSTRef arena.nextRgn
        let nCap = max 1 nCap0
        let rCap = max 1 rCap0
        uses      <- countNodeUsesTableST nCap fg0.nodes
        fnRetBS   <- computeFnRetRgnsST arena.rgnMap fg0.regions rCap
        stmtPos   <- newSTNatMap (max 4 nCap)
        armsVec   <- newSTVec 4
        armRgnBS  <- newSTBitSet rCap
        armCallBS <- newSTBitSet nCap
        forEachST fg0.regions (\rn => do
          mArm <- findTrmcArmInRegionST sumCtorsTbl sumLayoutTbl arena nCap fg0 uses fnRetBS stmtPos rn
          whenJustST mArm (\arm => do
            _ <- pushSTVec armsVec arm
            setBitST armRgnBS  arm.rgnId
            setBitST armCallBS arm.callId))
        armCnt <- lenSTVec armsVec
        ifST (armCnt == 0) (pure Nothing) $ do
          otherRef <- newSTRef False
          forEachST fg0.nodes (\nd => do
            bad <- readSTRef otherRef
            unlessST bad $
              case (nd.op, nd.arg) of
                (OpCall, ArgCall _ nm) =>
                  whenST (nm == fg0.fnName) $ do
                    isFr <- testBitST fnRetBS nd.home
                    isAr <- testBitST armCallBS nd.nodeId
                    whenST (isFr && not isAr) (writeSTRef otherRef True)
                _ => pure ())
          hasOther <- readSTRef otherRef
          ifST hasOther (pure Nothing) $ do
            let holeTy = THolePtr fg0.retTy
            lp <- wrapFnBodyInStateLoopST arena holeTy Owned OpHole (ArgHole HoleRoot) True
            removedBS <- newSTBitSet nCap
            forRangeST 0 armCnt (\i => do
              mArm <- readSTVec armsVec i
              whenJustST mArm (\arm => do
                mCall <- lookupNodeST arena arm.callId
                let callArgs = case mCall of Just cn => cn.src; Nothing => []
                let bitMask : Bits64 = shiftL 1 (restrict 63 (cast arm.holeFieldIdx))
                ifST arm.botIsReuse
                  (do phId <- appendFreshNodeST arena OpConst 0 fg0.retTy arm.rgnId [] (ArgConst (CAtom retSid 0))
                      mBot <- lookupNodeST arena arm.botId
                      whenJustST mBot (\bNd =>
                        case bNd.arg of
                          ArgReuse sid cid mask =>
                            putNodeST arena ({ src := replaceAtIdx (S arm.holeFieldIdx) phId bNd.src
                                             , arg := ArgReuse sid cid (mask .&. complement bitMask) } bNd)
                          _ => pure ()))
                  (do mBot <- lookupNodeST arena arm.botId
                      whenJustST mBot (\bNd =>
                        case bNd.arg of
                          ArgCon sid cid _ =>
                            putNodeST arena ({ src := removeAtIdx arm.holeFieldIdx bNd.src
                                             , arg := ArgCon sid cid bitMask } bNd)
                          _ => pure ()))
                fillId     <- appendFreshNodeST arena OpHole 0 TUnit  arm.rgnId [lp.loopStateId, arm.topId] (ArgHole HoleFill)
                nextHoleId <- appendFreshNodeST arena OpHole 0 holeTy arm.rgnId [arm.botId] (ArgHole (HoleField arm.holeFieldIdx))
                mArn <- lookupRegionST arena arm.rgnId
                whenJustST mArn (\arn => do
                  let stmts1 = case findStmtIdx arn arm.callId of
                                 Just cPos => removeAtIdx cPos arn.stmts
                                 Nothing   => arn.stmts
                  putRegionST arena ({ stmts := stmts1 ++ [fillId, nextHoleId] } arn)
                  rewriteTermToJumpST arena arn.term nextHoleId callArgs lp.loopR)
                setBitST removedBS arm.callId))
            rewriteStateLoopExitsST arena fnRetBS lp (testBitST armRgnBS) (\rid, val, _ => do
              fillId <- appendFreshNodeST arena OpHole 0 TUnit     rid [lp.loopStateId, val] (ArgHole HoleFill)
              takeId <- appendFreshNodeST arena OpHole 0 fg0.retTy rid [lp.initStateId]      (ArgHole HoleTake)
              mRn <- lookupRegionST arena rid
              whenJustST mRn (\rn => putRegionST arena ({ stmts := rn.stmts ++ [fillId, takeId] } rn))
              pure takeId)
            fgOut <- compactFnArenaST arena removedBS
            pure (Just fgOut)
    _ => pure Nothing

||| Lower self-recursive constructor-chain functions into destination-passing
||| `OpHole` (`HoleRoot`/`HoleField`/`HoleFill`/`HoleTake`) + `OpLoop` loops.
public export
lowerTrmcInFn : UIRModule -> LayoutTable -> FnGraph -> Maybe FnGraph
lowerTrmcInFn mod layouts fg0 = runST (\s => do
  (cTbl, lTbl) <- buildSumTablesST {s} mod layouts
  lowerTrmcInFnST cTbl lTbl fg0)

-- 3. Associative + commutative accumulator loop lowering (`AccumLoop`, ZERO strings!)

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

-- 4. Top-level Tail pass orchestration

public export
runTailPassWithStats : UIRModule -> LayoutTable -> (UIRModule, TailStats)
runTailPassWithStats mod0 layouts =
  let (mod1, marked) = runTailCallMarking mod0
      multiSccMap    = computeMultiFnSccSet mod1
  in runST (\s => do
    (cTbl, lTbl) <- buildSumTablesST {s} mod1 layouts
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
        (do mTrmc <- lowerTrmcInFnST cTbl lTbl fg
            case mTrmc of
              Just fgT => do _ <- pushSTVec outVec fgT; modifySTRef trmcRef S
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
