-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Mutable rank-2 `Linear.ST` interprocedural inlining environment
||| (`STInlineEnv`), call counts and post-inline cleanup. All workers
||| already exist when inlining begins, so the name index is immutable.
module UOp.Pass.InlineEnv

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Effects
import UOp.Op
import UOp.Pass.Dce
import UOp.Pass.InlineFold
import UOp.Pass.InlineGraph
import UOp.Pass.InlineJoin
import UOp.Pass.InlineMemo
import UOp.Pass.InlineScore
import UOp.Pass.InlineSwitch
import UOp.Pass.Layout
import UOp.Typed
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

public export
record InlineStats where
  constructor MkInlineStats
  callsInlined     : Nat
  tailCallsInlined : Nat
  armsPeeled       : Nat
  dispatchesFused  : Nat
  specsCreated     : Nat
  memosInlined     : Nat
  cafsMemoized     : Nat
  joinsSimplified  : Nat

public export
emptyInlineStats : InlineStats
emptyInlineStats = MkInlineStats 0 0 0 0 0 0 0 0

public export
Eq InlineStats where
  a == b = a.callsInlined == b.callsInlined
        && a.tailCallsInlined == b.tailCallsInlined
        && a.armsPeeled == b.armsPeeled
        && a.dispatchesFused == b.dispatchesFused
        && a.specsCreated == b.specsCreated
        && a.memosInlined == b.memosInlined
        && a.cafsMemoized == b.cafsMemoized
        && a.joinsSimplified == b.joinsSimplified

public export
Show InlineStats where
  show s = "inline(calls=" ++ show s.callsInlined
        ++ ",tails=" ++ show s.tailCallsInlined
        ++ ",peels=" ++ show s.armsPeeled
        ++ ",fused=" ++ show s.dispatchesFused
        ++ ",specs=" ++ show s.specsCreated
        ++ ",memos=" ++ show s.memosInlined
        ++ ",cafs=" ++ show s.cafsMemoized
        ++ ",joins=" ++ show s.joinsSimplified ++ ")"

||| Mutable interprocedural environment scoped to region `s`.
public export
record STInlineEnv (0 s : Type) where
  constructor MkSTInlineEnv
  entryName     : String
  sums          : List (Nat, List (List Ty))
  sumTbl        : STTable s (List (List Ty))
  fnsTbl        : STTable s FnGraph
  fnCount       : Nat
  fnByName      : StrMap Nat
  fixed         : STBitSet s
  deadTbl       : STTable s ()
  callCountTbl  : STTable s Nat
  infoTbl       : STTable s FnInlineInfo
  statsRef      : STRef s InlineStats
  anyModFnsRef  : STRef s Bool

public export
conservativeDce : TypeEnv -> FnGraph -> FnGraph
conservativeDce tenv fg =
  Builtin.fst (dceAndCompactFn tenv (\_ => MkEffects True True True True True) (\_ => True) fg)

public export
addCallCountsST : STInlineEnv s -> List UOpNode -> ST s ()
addCallCountsST env nds = do
  forEachST nds (\nd =>
    whenST (isCallNode nd) (
      case nd.arg of
        ArgCall _ nm =>
          whenJustST (smLookup nm env.fnByName) (\ci =>
            modifyST env.callCountTbl ci (\cur => Just (S (fromMaybe 0 cur))))
        _ => pure ()))

public export
subCallCountsST : STInlineEnv s -> List UOpNode -> ST s ()
subCallCountsST env nds = do
  forEachST nds (\nd =>
    whenST (isCallNode nd) (
      case nd.arg of
        ArgCall _ nm =>
          whenJustST (smLookup nm env.fnByName) (\ci =>
            modifyST env.callCountTbl ci (\cur => Just (minus (fromMaybe 0 cur) 1)))
        _ => pure ()))

public export
decCallCountST : STInlineEnv s -> Nat -> ST s ()
decCallCountST env ci = modifyST env.callCountTbl ci (\cur => Just (minus (fromMaybe 0 cur) 1))

public export
buildInitialEnvST : UIRModule -> STTable s (List (List Ty)) -> InlineStats -> List Nat -> ST s (STInlineEnv s)
buildInitialEnvST mod sumTbl initial roots = do
  let nFns = length mod.fns
  fnsTbl   <- newSTTable nFns
  infoTbl  <- newSTTable nFns
  deadTbl  <- newSTTable 16
  ccTbl    <- newSTTable nFns
  fixed    <- newSTBitSet nFns
  forEachST roots (setBitST fixed)
  nmRef    <- newSTRef (the (StrMap Nat) smEmpty)
  idxRef   <- newSTRef (the Nat 0)
  forEachST mod.fns (\fg => do
    i <- readSTRef idxRef; writeSTRef idxRef (S i)
    insertST fnsTbl i fg
    modifySTRef nmRef (smInsert fg.fnName i)
    inf <- classifyFnST fg
    insertST infoTbl i inf)
  fnCnt    <- readSTRef idxRef
  fnByName <- readSTRef nmRef
  statsRef <- newSTRef initial
  modRef   <- newSTRef False
  let env = MkSTInlineEnv mod.entryName mod.sums sumTbl fnsTbl fnCnt fnByName fixed deadTbl
                          ccTbl infoTbl statsRef modRef
  forEachST mod.fns (\fg => addCallCountsST env fg.nodes)
  pure env

public export
findCalleeTargetST : STInlineEnv s -> Nat -> UOpNode -> Op -> Ty -> ST s (Maybe (Nat, FnGraph))
findCalleeTargetST env callerIdx nd expectOp expRet =
  ifST (nd.op /= expectOp) (pure Nothing) (
    case nd.arg of
      ArgCall _ nm => do
        case smLookup nm env.fnByName of
          Nothing => pure Nothing
          Just ci =>
            ifST (ci == callerIdx) (pure Nothing) (do
              dead <- containsST env.deadTbl ci
              fixed <- testBitST env.fixed ci
              ifST (dead || fixed) (pure Nothing) (do
                mf <- lookupST env.fnsTbl ci
                pure (case mf of
                        Nothing => Nothing
                        Just f  =>
                          case fastRootRegion f of
                            Just rr => if f.retTy == expRet && length rr.params == length nd.src then Just (ci, f) else Nothing
                            Nothing => Nothing)))
      _ => pure Nothing)

public export
retireOrDecST : STInlineEnv s -> Nat -> Bool -> List UOpNode -> ST s ()
retireOrDecST env ci dropFn addedNodes =
  ifST dropFn (do
    mcf <- lookupST env.fnsTbl ci
    whenJustST mcf (\cf => insertST env.fnsTbl ci ({ nodes := [], regions := [] } cf))
    insertST env.deadTbl ci ()
    insertST env.callCountTbl ci 0
    insertST env.infoTbl ci emptyInlineInfo
    writeSTRef env.anyModFnsRef True)
    (do decCallCountST env ci
        addCallCountsST env addedNodes)

public export
cleanupAfterInlineST : TypeEnv -> STTable s (List (List Ty)) -> FnGraph -> ST s (FnGraph, Nat, Nat)
cleanupAfterInlineST tenv sumTbl fg = do
  (g1, mCnt) <- inlineNonEscapingMemosST fg
  (g1b, _)   <- ifConvertPureSwitchesST g1
  (g2, j1)   <- simplifyJoinsST g1b
  (g3, _)    <- foldLocalConFieldsST sumTbl g2
  (g4, _)    <- foldConstSwitchesST g3
  (g4b, _)   <- ifConvertPureSwitchesST g4
  (g5, j2)   <- simplifyJoinsST g4b
  (g6, _)    <- collapseBoolSwitchesST g5
  pure (conservativeDce tenv g6, mCnt, j1 + j2)

public export
compactLiveFunctionsST : STInlineEnv s -> ST s UIRModule
compactLiveFunctionsST env = do
  let fnCnt = env.fnCount
  liveVec <- newSTVec fnCnt
  forRangeST 0 fnCnt (\i => do
    dead <- containsST env.deadTbl i
    unlessST dead (do
      mfg <- lookupST env.fnsTbl i
      whenJustST mfg (\fg => do _ <- pushSTVec liveVec fg; pure ())))
  liveFns <- toListSTVec liveVec
  anyMod  <- readSTRef env.anyModFnsRef
  ifST (not anyMod) (pure (MkUIRModule env.entryName env.sums liveFns)) (do
    let nameMap = buildNameMap 0 liveFns smEmpty
        reidx   = map (\fg =>
                    { nodes := map (\nd =>
                        case nd.arg of
                          ArgCall _ nm =>
                            case smLookup nm nameMap of
                              Just ni => retargetCall nd ni nm nd.src
                              Nothing => nd
                          _ => nd) fg.nodes } fg) liveFns
    pure (MkUIRModule env.entryName env.sums reidx))
  where
    buildNameMap : Nat -> List FnGraph -> StrMap Nat -> StrMap Nat
    buildNameMap _ [] acc = acc
    buildNameMap i (f :: fs) acc = buildNameMap (S i) fs (smInsert f.fnName i acc)
