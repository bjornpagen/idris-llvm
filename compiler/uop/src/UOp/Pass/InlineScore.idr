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
data SwitchInput = OtherSwitch | TagOf Nat UOpId | ForwardTo Nat String

public export
record FnInlineInfo where
  constructor MkFnInlineInfo
  hasSingleUseBlock : Bool
  hasBlockOp        : Bool
  hasJoinRgn        : Bool
  rgnCount          : Nat
  nodeCount         : Nat
  isLeafTiny1Rgn    : Bool
  isLeafTinySwitch  : Bool
  isSingleUse1Rgn   : Bool
  isSingleUseSwitch : Bool
  isTinyLam1Rgn     : Bool
  isTrivialTail     : Bool
  isTinyCaseSwitch  : Bool
  isTinyDelay       : Bool
  hasMemoForce      : Bool
  hasExitVal        : Bool
  product : Maybe (Nat, Nat)
  switchInput       : SwitchInput

public export
emptyInlineInfo : FnInlineInfo
emptyInlineInfo = MkFnInlineInfo False False False 0 0 False False False False False False False False False False Nothing OtherSwitch

-- A fresh product can carry the same owner through every successful
-- return. Its other fields have no lifetime of their own. Since a fixed
-- constructor has one signature, its sole owner occupies a fixed slot.
data Preservation = Rebuild | Live | Carries Nat Nat

uniqueExits : STTable s UOpNode -> RegionNode -> UOpId -> Nat -> List RegionNode -> ST s Preservation
uniqueExits nm root p sid = go Nothing
  where
    plain : UOpId -> ST s Bool
    plain u = do
      Just n <- lookupST nm u | Nothing => pure (maybe False (independentValue . argTy . snd) (parameterAt root u))
      pure (independentValue n.ty)

    go : Maybe Preservation -> List RegionNode -> ST s Preservation
    go prior [] = pure (fromMaybe Rebuild prior)
    go prior (r :: rs) = do
      Just t <- lookupST nm r.term | Nothing => pure Rebuild
      case t.instr of
        InstReturn => do
          [v] <- pure t.src | _ => pure Rebuild
          False <- pure (v == p) | True => go (Just Live) rs
          Just c <- lookupST nm v | Nothing => pure Rebuild
          InstCon s k form <- pure c.instr | _ => pure Rebuild
          let (pre, _ :: post) = break (== p) c.src | _ => pure Rebuild
          True <- pure (s /= sid) | False => pure Rebuild
          let same = case prior of
                Nothing => True
                Just (Carries a b) => s == a && k == b
                _ => False
          FreshCell <- pure form | _ => go (Just Live) rs
          True <- pure (same && c.home == r.rgnId && take 1 (reverse r.stmts) == [v])
            | False => go (Just Live) rs
          scalar <- allListST plain (pre ++ post)
          go (Just (if scalar then Carries s k else Live)) rs
        _ => if elem t.op [OpCrash, OpSwitch, OpJump] then go prior rs else pure Rebuild

-- A forwarding switch chooses how to wrap one common call. Record its
-- argument order before considering any substitution at a call site.
classifySwitch : STTable s UOpNode -> RegionNode -> FnGraph -> Maybe UOpNode -> ST s SwitchInput
classifySwitch nm root fg (Just term) = do
  let ([sc], InstSwitch _ _) = (term.src, term.instr) | _ => pure OtherSwitch
  True <- pure (null root.decls) | False => pure OtherSwitch
  case root.stmts of
    [u] => do
      True <- pure (u == sc) | False => pure OtherSwitch
      Just candidate <- lookupST nm sc | Nothing => pure OtherSwitch
      let (_, [p], InstTag) = viewNode candidate | _ => pure OtherSwitch
      pure (maybe OtherSwitch (\(k, _) => TagOf k p) (parameterAt root p))
    [] => do
      Just (k, _) <- pure (parameterAt root sc) | Nothing => pure OtherSwitch
      True <- pure (all (\a => a.argMode == Owned && not (isStrictlyLinearTy a.argTy)) root.args)
        | False => pure OtherSwitch
      Just (call :: more) <- mapStrictST arm (filter (\r => r.rgnId /= root.rgnId) fg.regions)
        | _ => pure OtherSwitch
      False <- pure (any (\n => n.nodeId /= root.term && elem sc n.src) fg.nodes) | True => pure OtherSwitch
      pure (if all (== call) more then ForwardTo k (fst call) else OtherSwitch)
    _ => pure OtherSwitch
  where
    arm : RegionNode -> ST s (Maybe (String, List UOpId))
    arm r = do
      True <- pure (r.parent == Just root.rgnId && null r.args && null r.decls) | False => pure Nothing
      Just t <- lookupST nm r.term | Nothing => pure Nothing
      case (r.stmts, t.instr) of
        ([], InstTailCall name) => pure (Just (name, t.src))
        (u :: us, InstReturn) => do
          Just candidate <- lookupST nm u | Nothing => pure Nothing
          let (_, xs, InstCall name) = viewNode candidate | _ => pure Nothing
          True <- allListST (\v => map (maybe False (\n => n.op == OpCon)) (lookupST nm v)) us
            | False => pure Nothing
          pure (Just (name, xs))
        _ => pure Nothing
classifySwitch _ _ _ Nothing = pure OtherSwitch

public export
classifyFnST : FnGraph -> ST s FnInlineInfo
classifyFnST fg =
  case fastRootRegion fg of
    Nothing => pure emptyInlineInfo
    Just root => do
      let loop = any (\r => r.kind == RgnLoop) fg.regions
      nm          <- newSTTable (definitionCapacity fg)
      suBlockRef  <- newSTRef False
      mfRef       <- newSTRef False
      exitRef     <- newSTRef False
      joinRef     <- newSTRef (any (\r => r.kind == RgnJoin) fg.regions)
      anyBlockRef <- newSTRef loop
      leafOkRef   <- newSTRef (not loop)
      ncdCntRef   <- newSTRef (the Nat 0)
      delOthRef   <- newSTRef loop
      nNodesRef   <- newSTRef (foldl (\n, r => n + length r.args + length r.decls) 0 fg.regions)
      forEachST fg.nodes (\nd => do
        insertST nm nd.nodeId nd
        modifySTRef nNodesRef S
        let op = nd.op
            blk = isBlockOp op
            nonLeaf = blk || op == OpCall || op == OpTailCall ||
                      (op == OpCrash &&
                        case nd.instr of
                          InstCrash CrashPremiseFalse _ => False
                          _ => True)
            isNCD = case nd.instr of
                      InstMemoDelay False _ => True
                      _ => False
        whenST (op == OpDup || op == OpDrop || op == OpReset || op == OpReuse || isNoClauseCrash nd)
          (writeSTRef suBlockRef True)
        whenST (op == OpMemoForce) (writeSTRef mfRef True)
        whenST (op == OpReturn || op == OpTailCall) (writeSTRef exitRef True)
        whenST (op == OpJump) (writeSTRef joinRef True)
        whenST blk (writeSTRef anyBlockRef True)
        whenST nonLeaf (writeSTRef leafOkRef False)
        whenST isNCD (modifySTRef ncdCntRef S)
        whenST (not isNCD && nonLeaf) (writeSTRef delOthRef True))
      leafOk   <- readSTRef leafOkRef
      nNodes   <- readSTRef nNodesRef
      let helper = isHelperName fg.fnName
          nRgns  = length fg.regions
      preservation <- newSTRef Live
      forEachST root.args (\a =>
        case (a.argMode, a.argTy) of
          (Unique, TSum sid) => do
            case !(readSTRef preservation) of
              Rebuild => pure ()
              _ => do
                mode <- ifST leafOk (uniqueExits nm root a.argId sid fg.regions) (pure Rebuild)
                writeSTRef preservation mode
          _ => pure ())
      mode <- readSTRef preservation
      blocked <- readSTRef suBlockRef
      let rebuildsU = case mode of Rebuild => True; _ => False
          hasSuBlock = blocked || (rebuildsU && not (helper && nRgns <= 12 && nNodes <= 120))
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
          nonSelfTail = case rt of
            Just tn => case tn.instr of
              InstTailCall nm => nm /= fg.fnName
              _ => False
            Nothing => False
          trivialTail = ok1Rgn && nonSelfTail && null root.stmts && nNodes <= 8
                        && all (\a => a.argMode == Owned && not (isStrictlyLinearTy a.argTy)) root.args
          tinyDel    = not hasSuBlock && not delOth && ncdCnt == 1 && nRgns == 2 && nNodes <= 12
                       && (case rv0 of Just r => r.op == OpMemoDelay; Nothing => False)
          noNonRootPs = not hasJoin && all (\rn => rn.rgnId == fg.root || null rn.args) fg.regions
          leafTinySw  = leafOk && not rebuildsU && noNonRootPs && nRgns >= 2 && nRgns <= 8 && nNodes <= 40
          tinyCaseSw  = not hasSuBlock && not anyBlock && hasExit
                        && nRgns >= 2 && nRgns <= 16 && nNodes <= 96 && isCaseOrWithHelper fg.fnName
          singleUseSw = not hasSuBlock && not anyBlock && noNonRootPs && hasExit
                        && nRgns >= 2 && nRgns <= 16 && nNodes <= 80 && (leafOk || helper)
      swParamIdx <- classifySwitch nm root fg rt
      let result = case mode of
            Carries s k => if hasJoin then Just (s,k) else Nothing
            _ => Nothing
      pure (MkFnInlineInfo hasSuBlock anyBlock hasJoin nRgns nNodes leafTiny1 leafTinySw singleUse1 singleUseSw
                           tinyLam1 trivialTail tinyCaseSw tinyDel hasMF hasExit result swParamIdx)

public export
classifyFn : FnGraph -> FnInlineInfo
classifyFn fg = runST (\s => classifyFnST {s} fg)
