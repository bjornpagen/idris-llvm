-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Mutable rank-2 `Linear.ST` interprocedural inlining environment
||| (`STInlineEnv`), `InlineStats`, call-count/peel/fusion/specialization
||| tables, and post-inline cleanup/compaction helpers.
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

public export
record SpecEntry where
  constructor MkSpecEntry
  paramIdx : Nat
  sumId    : Nat
  ctorId   : Nat
  spIdx    : Nat
  spName   : String

||| Mutable interprocedural environment scoped to region `s`.
||| All `Nat`-keyed maps use growable O(1) `STTable`s so synthesized fused and
||| specialized functions never require capacity resizing boilerplate.
public export
record STInlineEnv (0 s : Type) where
  constructor MkSTInlineEnv
  entryName     : String
  sums          : List (Nat, List (List Ty))
  sumTbl        : STTable s (List (List Ty))
  fnsTbl        : STTable s FnGraph
  fnCountRef    : STRef s Nat
  fnByNameRef   : STRef s (StrMap Nat)
  deadTbl       : STTable s ()
  callCountTbl  : STTable s Nat
  infoTbl       : STTable s FnInlineInfo
  peelTbl       : STTable s (STTable s Nat)
  fusedTbl      : STTable s (STTable s (Nat, String))
  specTbl       : STTable s (List SpecEntry)
  totalSpecsRef : STRef s Nat
  statsRef      : STRef s InlineStats
  anyModFnsRef  : STRef s Bool

public export
conservativeDce : TypeEnv -> FnGraph -> FnGraph
conservativeDce tenv fg =
  Builtin.fst (dceAndCompactFn tenv (\_ => MkEffects True True True True True) (\_ => True) fg)

public export
addCallCountsST : STInlineEnv s -> List UOpNode -> ST s ()
addCallCountsST env nds = do
  fnByName <- readSTRef env.fnByNameRef
  forEachST nds (\nd =>
    whenST (isCallNode nd) (
      case nd.arg of
        ArgCall _ nm =>
          whenJustST (smLookup nm fnByName) (\ci =>
            modifyST env.callCountTbl ci (\cur => Just (S (fromMaybe 0 cur))))
        _ => pure ()))

public export
subCallCountsST : STInlineEnv s -> List UOpNode -> ST s ()
subCallCountsST env nds = do
  fnByName <- readSTRef env.fnByNameRef
  forEachST nds (\nd =>
    whenST (isCallNode nd) (
      case nd.arg of
        ArgCall _ nm =>
          whenJustST (smLookup nm fnByName) (\ci =>
            modifyST env.callCountTbl ci (\cur => Just (minus (fromMaybe 0 cur) 1)))
        _ => pure ()))

public export
incCallCountST : STInlineEnv s -> Nat -> ST s ()
incCallCountST env ci = modifyST env.callCountTbl ci (\cur => Just (S (fromMaybe 0 cur)))

public export
decCallCountST : STInlineEnv s -> Nat -> ST s ()
decCallCountST env ci = modifyST env.callCountTbl ci (\cur => Just (minus (fromMaybe 0 cur) 1))

public export
getPeelCountST : STInlineEnv s -> Nat -> Nat -> ST s Nat
getPeelCountST env callerIdx ci = do
  mSub <- lookupST env.peelTbl callerIdx
  case mSub of
    Nothing  => pure 0
    Just sub => lookupOrST sub ci 0

public export
incPeelCountST : STInlineEnv s -> Nat -> Nat -> ST s ()
incPeelCountST env callerIdx ci = do
  mSub <- lookupST env.peelTbl callerIdx
  sub  <- case mSub of
            Just s  => pure s
            Nothing => do s <- newSTTable 8; insertST env.peelTbl callerIdx s; pure s
  modifyST sub ci (\cur => Just (S (fromMaybe 0 cur)))

public export
lookupFusedST : STInlineEnv s -> Nat -> Nat -> ST s (Maybe (Nat, String))
lookupFusedST env a b = do
  mSub <- lookupST env.fusedTbl a
  case mSub of
    Nothing  => pure Nothing
    Just sub => lookupST sub b

public export
insertFusedST : STInlineEnv s -> Nat -> Nat -> (Nat, String) -> ST s ()
insertFusedST env a b v = do
  mSub <- lookupST env.fusedTbl a
  sub  <- case mSub of
            Just s  => pure s
            Nothing => do s <- newSTTable 4; insertST env.fusedTbl a s; pure s
  insertST sub b v

public export
lookupSpecST : STInlineEnv s -> Nat -> Nat -> Nat -> Nat -> ST s (Maybe (Nat, String))
lookupSpecST env fnIdx k sid cid = do
  es <- lookupOrST env.specTbl fnIdx []
  go es
  where
    go : List SpecEntry -> ST s (Maybe (Nat, String))
    go [] = pure Nothing
    go (e :: rest) =
      if e.paramIdx == k && e.sumId == sid && e.ctorId == cid
        then do dead <- containsST env.deadTbl e.spIdx
                ifST dead (go rest) (pure (Just (e.spIdx, e.spName)))
        else go rest

public export
insertSpecST : STInlineEnv s -> Nat -> Nat -> Nat -> Nat -> (Nat, String) -> ST s ()
insertSpecST env fnIdx k sid cid (spIdx, spNm) =
  modifyST env.specTbl fnIdx (\cur => Just (MkSpecEntry k sid cid spIdx spNm :: fromMaybe [] cur))

public export
buildInitialEnvST : UIRModule -> STTable s (List (List Ty)) -> Nat -> ST s (STInlineEnv s)
buildInitialEnvST mod sumTbl j0 = do
  let nFns = length mod.fns
  fnsTbl   <- newSTTable nFns
  infoTbl  <- newSTTable nFns
  deadTbl  <- newSTTable 16
  ccTbl    <- newSTTable nFns
  peelTbl  <- newSTTable 16
  fusedTbl <- newSTTable 16
  specTbl  <- newSTTable 16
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
  whenJustST (smLookup mod.entryName fnByName) (\ei => insertST ccTbl ei (the Nat 2))
  cntRef   <- newSTRef fnCnt
  totSpRef <- newSTRef (the Nat 0)
  statsRef <- newSTRef ({ joinsSimplified := j0 } emptyInlineStats)
  modRef   <- newSTRef False
  let env = MkSTInlineEnv mod.entryName mod.sums sumTbl fnsTbl cntRef nmRef deadTbl
                          ccTbl infoTbl peelTbl fusedTbl specTbl totSpRef statsRef modRef
  forEachST mod.fns (\fg => addCallCountsST env fg.nodes)
  pure env

public export
findCalleeTargetST : STInlineEnv s -> Nat -> UOpNode -> Op -> Ty -> ST s (Maybe (Nat, FnGraph))
findCalleeTargetST env callerIdx nd expectOp expRet =
  ifST (nd.op /= expectOp) (pure Nothing) (
    case nd.arg of
      ArgCall _ nm => do
        fnByName <- readSTRef env.fnByNameRef
        case smLookup nm fnByName of
          Nothing => pure Nothing
          Just ci =>
            ifST (ci == callerIdx) (pure Nothing) (do
              dead <- containsST env.deadTbl ci
              ifST dead (pure Nothing) (do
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
registerNewFnST : STInlineEnv s -> FnGraph -> ST s Nat
registerNewFnST env fg = do
  idx <- readSTRef env.fnCountRef
  writeSTRef env.fnCountRef (S idx)
  insertST env.fnsTbl idx fg
  modifySTRef env.fnByNameRef (smInsert fg.fnName idx)
  inf <- classifyFnST fg
  insertST env.infoTbl idx inf
  addCallCountsST env fg.nodes
  writeSTRef env.anyModFnsRef True
  pure idx

public export
compactLiveFunctionsST : STInlineEnv s -> ST s UIRModule
compactLiveFunctionsST env = do
  fnCnt   <- readSTRef env.fnCountRef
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
                        if isCallNode nd then
                          case nd.arg of
                            ArgCall _ nm =>
                              case smLookup nm nameMap of
                                Just ni => { arg := ArgCall ni nm } nd
                                Nothing => nd
                            _ => nd
                        else nd) fg.nodes } fg) liveFns
    pure (MkUIRModule env.entryName env.sums reidx))
  where
    buildNameMap : Nat -> List FnGraph -> StrMap Nat -> StrMap Nat
    buildNameMap _ [] acc = acc
    buildNameMap i (f :: fs) acc = buildNameMap (S i) fs (smInsert f.fnName i acc)
