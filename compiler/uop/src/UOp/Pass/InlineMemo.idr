-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Non-escaping single-use `OpMemoDelay` inlining (`inlineNonEscapingMemos`)
||| backed by flat O(1) `Linear.ST` tables and bitsets (100% total).
module UOp.Pass.InlineMemo

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Pass.InlineGraph
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

isNonCafMemoDelay : UOpNode -> Bool
isNonCafMemoDelay nd =
  case (nd.op, nd.arg) of
    (OpMemoDelay, ArgMemoDelay False _) => True
    _ => False

canAscendToST : Nat -> STTable s RegionNode -> RegionId -> RegionId -> ST s Bool
canAscendToST limit rm start tgt = do
  curRef <- newSTRef (Just start)
  resRef <- newSTRef False
  whileFuelST limit (do
    mc <- readSTRef curRef
    case mc of
      Nothing  => pure False
      Just cur =>
        ifST (cur == tgt) (do writeSTRef resRef True; writeSTRef curRef Nothing; pure False) (do
          mrn <- lookupST rm cur
          case mrn of
            Nothing => do writeSTRef curRef Nothing; pure False
            Just rn =>
              ifST (rn.kind == RgnSwitchArm || rn.kind == RgnJoin)
                (do writeSTRef curRef rn.parent; pure (isJust rn.parent))
                (do writeSTRef curRef Nothing; pure False)))
  readSTRef resRef

hasSharedCapBetweenST : STTable s UOpNode -> List UOpId -> List UOpId -> Nat -> Nat -> ST s Bool
hasSharedCapBetweenST nm caps stmts si fi = do
  let between = take (minus fi (S si)) (drop (S si) stmts)
  anyListST (\cap => do
    mcnd <- lookupST nm cap
    ifST (maybe False (\cnd => isManagedValueTy cnd.ty) mcnd)
      (anyListST (\sv => do ms <- lookupST nm sv; pure (maybe False (\sn => elem cap sn.src) ms)) between)
      (pure False)) caps

tryOneMemoST : FnGraph -> Nat -> Nat -> STTable s UOpNode -> STTable s RegionNode ->
               STTable s (Nat, UOpId) -> RegionId -> Nat -> UOpId -> ST s (Maybe FnGraph)
tryOneMemoST g rLim rCap nm rm useTbl mR si mId = do
  mmNd <- lookupST nm mId
  case mmNd of
    Nothing  => pure Nothing
    Just mNd =>
      case (mNd.op, mNd.arg) of
        (OpMemoDelay, ArgMemoDelay False memoR) => do
          mUse <- lookupST useTbl mId
          case mUse of
            Just (1, fId) => do
              mfNd <- lookupST nm fId
              case mfNd of
                Just fNd =>
                  case (fNd.op, fNd.src) of
                    (OpMemoForce, [fArg]) =>
                      ifST (fArg /= mId || memoR == fNd.home || memoR == mR) (pure Nothing) (do
                        mMemoRn <- lookupST rm memoR; mFRn <- lookupST rm fNd.home
                        case (mMemoRn, mFRn) of
                          (Just memoRn, Just fRn) =>
                            ifST (length memoRn.params /= length mNd.src) (pure Nothing) (
                              case findStmtIdx fNd.nodeId fRn.stmts of
                                Nothing => pure Nothing
                                Just fi =>
                                  ifST (fNd.home == mR && fi <= si) (pure Nothing) (do
                                    shared <- ifST (fNd.home == mR && fi > S si)
                                                (hasSharedCapBetweenST nm mNd.src fRn.stmts si fi)
                                                (pure False)
                                    ifST shared (pure Nothing) (do
                                      asc <- canAscendToST rLim rm fNd.home mR
                                      ifST (not asc) (pure Nothing) (do
                                        cMapAll <- buildChildRgnTblST False g.regions
                                        subRgns <- collectSubtreeRegionsST rLim rCap cMapAll memoR
                                        subBits <- newSTBitSet rCap
                                        forEachST subRgns (setBitST subBits)
                                        hasTC <- anyListST (\nd =>
                                          ifST (nd.op == OpTailCall) (testBitST subBits nd.home) (pure False)) g.nodes
                                        ifST hasTC (pure Nothing) (do
                                          mfUse   <- lookupST useTbl fNd.nodeId
                                          fTermNd <- lookupST nm fRn.term
                                          mTermNd <- lookupST nm memoRn.term
                                          let fUses      = maybe 0 Builtin.fst mfUse
                                              termTakesF = (S fi == length fRn.stmts) && fUses == 1
                                                           && maybe False (\t => t.src == [fNd.nodeId]) fTermNd
                                              isTailF    = termTakesF && maybe False (\t => t.op == OpReturn) fTermNd
                                              isJumpF    = termTakesF && maybe False (\t => t.op == OpJump) fTermNd
                                              isSingleR  = length subRgns == 1
                                                           && maybe False (\t => t.op == OpReturn && length t.src == 1) mTermNd
                                          ifST (not isTailF && not isJumpF && not isSingleR) (pure Nothing) (do
                                            inRetBits <- newSTBitSet rCap
                                            whenST (isJumpF && not isSingleR) (do
                                              cMapNest <- buildChildRgnTblST True g.regions
                                              retRgns  <- collectSubtreeRegionsST rLim rCap cMapNest memoR
                                              forEachST retRgns (setBitST inRetBits))
                                            let nCap = maxNodeCapI g.nodes
                                            pSubTbl <- newSTTable nCap
                                            forEachST (zip memoRn.params mNd.src) (\(p, a) => insertST pSubTbl p a)
                                            let jumpTgt = case fTermNd of Just ft => (case ft.arg of ArgJump j => j; _ => 0); Nothing => 0
                                                replacesTerm = isTailF || (isJumpF && not isSingleR)
                                            retVal <- ifST replacesTerm (pure 0) (
                                              case mTermNd of
                                                Just mt => case mt.src of
                                                             (v :: _) => lookupOrST pSubTbl v v
                                                             []       => pure memoRn.term
                                                Nothing => pure memoRn.term)
                                            killBits <- newSTBitSet nCap
                                            setBitST killBits fNd.nodeId; setBitST killBits mId
                                            forEachST memoRn.params (setBitST killBits)
                                            setBitST killBits (if replacesTerm then fRn.term else memoRn.term)
                                            nds1 <- mapListST (\nd => do
                                              k <- testBitST killBits nd.nodeId
                                              ifST k (pure (MkUOpNode nd.nodeId OpConst 0 TUnit nd.home [] (ArgConst CUnit))) (do
                                                inSub <- testBitST subBits nd.home
                                                nd1 <- ifST (not inSub) (pure nd) (do
                                                  s1 <- mapListST (\sv => lookupOrST pSubTbl sv sv) nd.src
                                                  let n1 = { src := s1 } nd
                                                  inRet <- ifST (isJumpF && not isSingleR && n1.op == OpReturn && length n1.src == 1)
                                                             (testBitST inRetBits nd.home) (pure False)
                                                  let n2 = if inRet then MkUOpNode n1.nodeId OpJump 0 TUnit n1.home n1.src (ArgJump jumpTgt) else n1
                                                  isP <- containsST pSubTbl n2.nodeId
                                                  pure (if n2.home == memoR && not isP then { home := fNd.home } n2 else n2))
                                                pure (if not replacesTerm
                                                        then { src := map (\sv => if sv == fNd.nodeId then retVal else sv) nd1.src } nd1
                                                        else nd1))) g.nodes
                                            let rgs1 = map (\rn =>
                                                  if rn.rgnId == memoR then MkRegionNode memoR Nothing memoRn.kind [] [] 0
                                                  else
                                                    let rn0 = if rn.parent == Just memoR then { parent := Just fNd.home } rn else rn
                                                        rn1 = if rn0.rgnId == fNd.home
                                                                then { stmts := spliceReplace fi memoRn.stmts rn0.stmts
                                                                     , term  := if replacesTerm then memoRn.term else rn0.term } rn0
                                                                else rn0
                                                    in if rn1.rgnId == mR then { stmts := filter (/= mId) rn1.stmts } rn1 else rn1) g.regions
                                            pure (Just ({ nodes := nds1, regions := rgs1 } g))))))))
                          _ => pure Nothing)
                    _ => pure Nothing
                Nothing => pure Nothing
            _ => pure Nothing
        _ => pure Nothing

||| Inline single-use non-CAF `OpMemoDelay` directly into its single
||| `OpMemoForce` when no intervening use of a managed capture exists and the
||| memo body has no `OpTailCall`.
public export
inlineNonEscapingMemosST : FnGraph -> ST s (FnGraph, Nat)
inlineNonEscapingMemosST fg0 =
  ifST (null fg0.regions || not (any isNonCafMemoDelay fg0.nodes)) (pure (fg0, 0)) (do
    let fg1 = normalizeDenseIds fg0
    gRef   <- newSTRef fg1
    cntRef <- newSTRef (the Nat 0)
    whileFuelST (S (length fg1.nodes)) (do
      g <- readSTRef gRef
      ifST (not (any isNonCafMemoDelay g.nodes)) (pure False) (do
        let rLim = S (length g.regions)
            rCap = maxRgnCapI g.regions
            nCap = maxNodeCapI g.nodes
        nm        <- loadNodeTblST g.nodes
        rm        <- loadRgnTblST g.regions
        reach     <- collectReachableRegionsST rLim rCap nm rm g.root
        reachBits <- newSTBitSet rCap
        forEachST reach (setBitST reachBits)
        useTbl    <- newSTTable nCap
        forEachST g.nodes (\nd => do
          inR <- testBitST reachBits nd.home
          whenST inR (forEachST nd.src (\sv =>
            modifyST useTbl sv (\cur => Just (case cur of Nothing => (1, nd.nodeId); Just (c, _) => (S c, nd.nodeId))))))
        stepRef <- newSTRef (the (Maybe FnGraph) Nothing)
        forEachST reach (\r => do
          done <- readSTRef stepRef
          whenST (isNothing done) (do
            mrn <- lookupST rm r
            whenJustST mrn (\rn => do
              siRef <- newSTRef (the Nat 0)
              forEachST rn.stmts (\sv => do
                doneS <- readSTRef stepRef
                si    <- readSTRef siRef; writeSTRef siRef (S si)
                whenST (isNothing doneS) (do
                  mRes <- tryOneMemoST g rLim rCap nm rm useTbl r si sv
                  whenJustST mRes (\g' => writeSTRef stepRef (Just g')))))))
        mStep <- readSTRef stepRef
        case mStep of
          Just g' => do writeSTRef gRef g'; modifySTRef cntRef S; pure True
          Nothing => pure False))
    gOut <- readSTRef gRef; cnt <- readSTRef cntRef
    pure (gOut, cnt))

public export
inlineNonEscapingMemos : FnGraph -> (FnGraph, Nat)
inlineNonEscapingMemos fg = runST (\s => inlineNonEscapingMemosST {s} fg)
