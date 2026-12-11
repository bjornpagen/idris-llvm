-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Function inline cost/legality classifier (`FnInlineInfo`, `classifyFn`)
||| backed by flat O(1) `Linear.ST` node tables (100% total).
module UOp.Pass.InlineScore

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.InlineGraph
import UOp.Types

%hide Prelude.(>>)
%default total

public export
record FnInlineInfo where
  constructor MkFnInlineInfo
  hasSingleUseBlock : Bool
  isLeafTiny1Rgn    : Bool
  isLeafTinySwitch  : Bool
  isSingleUse1Rgn   : Bool
  isSingleUseSwitch : Bool
  isTinyLam1Rgn     : Bool
  isTinyDelay       : Bool
  isConDispatch     : Bool
  hasMemoForce      : Bool
  hasExitVal        : Bool
  switchParamIdx    : Maybe Nat

public export
emptyInlineInfo : FnInlineInfo
emptyInlineInfo = MkFnInlineInfo False False False False False False False False False False Nothing

uniqueParamAlwaysLiveAtExitST : STTable s UOpNode -> List RegionNode -> UOpId -> Nat -> ST s Bool
uniqueParamAlwaysLiveAtExitST nm rgns pId pSumId = do
  okRef  <- newSTRef True
  retRef <- newSTRef False
  forEachST rgns (\rn => do
    ok <- readSTRef okRef
    whenST ok (do
      mt <- lookupST nm rn.term
      whenJustST mt (\tn =>
        case tn.op of
          OpCrash       => pure ()
          OpUnreachable => pure ()
          OpSwitch      => pure ()
          OpJump        => pure ()
          OpReturn      =>
            case tn.src of
              [rv] =>
                ifST (rv == pId) (writeSTRef retRef True) (do
                  mrv <- lookupST nm rv
                  case mrv of
                    Just rnd =>
                      case (rnd.op, rnd.arg) of
                        (OpCon, ArgCon s _ _) =>
                          ifST (s /= pSumId && elem pId rnd.src) (writeSTRef retRef True) (writeSTRef okRef False)
                        _ => writeSTRef okRef False
                    Nothing => writeSTRef okRef False)
              _ => writeSTRef okRef False
          _ => writeSTRef okRef False)))
  ok <- readSTRef okRef
  anyRet <- readSTRef retRef
  pure (ok && anyRet)

findIdxOf : UOpId -> Nat -> List UOpId -> Maybe Nat
findIdxOf _ _ [] = Nothing
findIdxOf u i (x :: xs) = if x == u then Just i else findIdxOf u (S i) xs

findSwitchParamST : STTable s UOpNode -> RegionNode -> Maybe UOpNode -> ST s (Maybe Nat)
findSwitchParamST _ _ Nothing = pure Nothing
findSwitchParamST nm root (Just tn) =
  case (tn.op, tn.arg, tn.src) of
    (OpSwitch, ArgSwitch _ _, [sc]) => do
      pureSt <- allListST (\s => do mn <- lookupST nm s; pure (maybe False (\n => opRole n.op == RolePure) mn)) root.stmts
      ifST (not pureSt) (pure Nothing) (do
        msn <- lookupST nm sc
        pure (case msn of
                Just sn => case (sn.op, sn.src) of
                             (OpTag, [p]) => findIdxOf p 0 root.params
                             _            => Nothing
                Nothing => Nothing))
    _ => pure Nothing

checkConDispatchST : STTable s UOpNode -> RegionId -> List RegionNode -> ST s Bool
checkConDispatchST nm rootId rgns = do
  okRef  <- newSTRef True
  conRef <- newSTRef False
  forEachST rgns (\rn => do
    ok <- readSTRef okRef
    whenST (ok && rn.rgnId /= rootId) (
      ifST (not (null rn.params)) (writeSTRef okRef False) (do
        mt <- lookupST nm rn.term
        case mt of
          Nothing => writeSTRef okRef False
          Just tn =>
            unlessST (tn.op == OpUnreachable || tn.op == OpCrash) (
              case (tn.op, tn.src) of
                (OpReturn, [retV]) => do
                  mrv <- lookupST nm retV
                  case mrv of
                    Nothing => writeSTRef okRef False
                    Just rv =>
                      ifST (rv.home /= rn.rgnId || isNothing (matchConOrAtom rv))
                        (writeSTRef okRef False)
                        (do stOk <- allListST (\s =>
                                      ifST (s == retV) (pure True)
                                        (do mn <- lookupST nm s; pure (maybe False (\n => n.op == OpField || n.op == OpConst) mn))) rn.stmts
                            srcOk <- allListST (\s => do
                                       mn <- lookupST nm s
                                       pure (maybe False (\n => n.home == rootId || n.home == rn.rgnId) mn)) rv.src
                            ifST (stOk && srcOk) (writeSTRef conRef True) (writeSTRef okRef False))
                _ => writeSTRef okRef False))))
  ok <- readSTRef okRef
  anyCon <- readSTRef conRef
  pure (ok && anyCon)

public export
classifyFnST : FnGraph -> ST s FnInlineInfo
classifyFnST fg =
  case fastRootRegion fg of
    Nothing => pure emptyInlineInfo
    Just root => do
      nm          <- newSTTable (maxNodeCapI fg.nodes)
      suBlockRef  <- newSTRef False
      mfRef       <- newSTRef False
      exitRef     <- newSTRef False
      joinRef     <- newSTRef False
      anyBlockRef <- newSTRef False
      leafOkRef   <- newSTRef True
      ncdCntRef   <- newSTRef (the Nat 0)
      delOthRef   <- newSTRef False
      nNodesRef   <- newSTRef (the Nat 0)
      forEachST fg.nodes (\nd => do
        insertST nm nd.nodeId nd
        modifySTRef nNodesRef S
        let op = nd.op
            blk = isBlockOp op
            nonLeaf = blk || op == OpCall || op == OpTailCall ||
                      (op == OpCrash &&
                        case nd.arg of
                          ArgCrash CrashPremiseFalse _ => False
                          _ => True)
            isNCD = case (op, nd.arg) of
                      (OpMemoDelay, ArgMemoDelay False _) => True
                      _ => False
        whenST (op == OpDup || op == OpDrop || op == OpReset || op == OpReuse || isNoClauseCrash nd)
          (writeSTRef suBlockRef True)
        whenST (op == OpMemoForce) (writeSTRef mfRef True)
        whenST (op == OpReturn || op == OpTailCall) (writeSTRef exitRef True)
        whenST (op == OpJoin || op == OpJump) (writeSTRef joinRef True)
        whenST blk (writeSTRef anyBlockRef True)
        whenST nonLeaf (writeSTRef leafOkRef False)
        whenST isNCD (modifySTRef ncdCntRef S)
        whenST (not isNCD && nonLeaf) (writeSTRef delOthRef True))
      leafOk   <- readSTRef leafOkRef
      nNodes   <- readSTRef nNodesRef
      let helper = isHelperName fg.fnName
          nRgns  = length fg.regions
      rebuildsRef <- newSTRef False
      piRef       <- newSTRef (the Nat 0)
      forEachST fg.params (\(ty, mode) => do
        pi <- readSTRef piRef; writeSTRef piRef (S pi)
        case (mode, ty) of
          (Unique, TSum sid) => do
            liveLeaf <- ifST (not leafOk) (pure False) (
              case nthList pi root.params of
                Just pid => uniqueParamAlwaysLiveAtExitST nm fg.regions pid sid
                Nothing  => pure False)
            unlessST liveLeaf (do
              writeSTRef rebuildsRef True
              unlessST (helper && nRgns <= 12 && nNodes <= 120) (writeSTRef suBlockRef True))
          _ => pure ())
      hasSuBlock <- readSTRef suBlockRef
      rebuildsU  <- readSTRef rebuildsRef
      anyBlock   <- readSTRef anyBlockRef
      hasMF      <- readSTRef mfRef
      hasExit    <- readSTRef exitRef
      hasJoin    <- readSTRef joinRef
      ncdCnt     <- readSTRef ncdCntRef
      delOth     <- readSTRef delOthRef
      rt         <- lookupST nm root.term
      let ret1  = case rt of Just tn => tn.op == OpReturn && length tn.src == 1; Nothing => False
          tail1 = case rt of Just tn => tn.op == OpTailCall && isCallNode tn; Nothing => False
      rv0 : Maybe UOpNode <- case rt of
               Just tn => case tn.src of
                            [v] => ifST ret1 (lookupST nm v) (pure Nothing)
                            _   => pure Nothing
               Nothing => pure Nothing
      let ok1Rgn    = not hasSuBlock && not anyBlock && nRgns == 1
          stmtLimit : Nat
          stmtLimit = case rv0 of Just r => if r.op == OpCon then 48 else 24; Nothing => 24
          leafTiny1 = leafOk && not rebuildsU && nRgns == 1
                      && length root.stmts <= stmtLimit && nNodes <= 80 && ret1
          singleUse1 = ok1Rgn && (ret1 || tail1) && (leafOk || helper)
          tinyLam1   = ok1Rgn && ret1 && isLamHelperName fg.fnName && length root.stmts <= 4
          tinyDel    = not hasSuBlock && not delOth && ncdCnt == 1 && nRgns == 2 && nNodes <= 12
                       && (case rv0 of Just r => r.op == OpMemoDelay; Nothing => False)
          noNonRootPs = not hasJoin && all (\rn => rn.rgnId == fg.root || null rn.params) fg.regions
          leafTinySw  = leafOk && not rebuildsU && noNonRootPs && nRgns >= 2 && nRgns <= 8 && nNodes <= 40
          singleUseSw = not hasSuBlock && not anyBlock && noNonRootPs && hasExit
                        && nRgns >= 2 && nRgns <= 16 && nNodes <= 80 && (leafOk || helper)
      swParamIdx <- findSwitchParamST nm root rt
      conDisp    <- ifST (swParamIdx == Just 0 && not hasSuBlock && nRgns >= 2 && nRgns <= 32)
                      (checkConDispatchST nm fg.root fg.regions) (pure False)
      pure (MkFnInlineInfo hasSuBlock leafTiny1 leafTinySw singleUse1 singleUseSw
                           tinyLam1 tinyDel conDisp hasMF hasExit swParamIdx)

public export
classifyFn : FnGraph -> FnInlineInfo
classifyFn fg = runST (\s => classifyFnST {s} fg)
