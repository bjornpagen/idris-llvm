-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Structural function inline classifier (`FnInlineInfo`, `classifyFnST`)
||| backed by flat O(1) `Linear.ST` node tables (100% total, spelling-free).
module UOp.Pass.InlineScore

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Demand
import UOp.Pass.InlineGraph
import UOp.Types

%hide Prelude.(>>)
%default total

public export
data SwitchInput = OtherSwitch | TagOf Nat UOpId | ForwardTo Nat FnId

public export
data OpClass = HardBlocked | SoftBlocked | SingleDelay | NonLeafClean | LeafClean

public export
data ScopeShape = SingleRegion | TreeRegions | HasJoins | HasScopedArgs

public export
data UniqueUse = NoUnique | Preserved | Carries Nat Nat | WrapsSelf | Forwarded | ConsumesUnique

public export
data RootShape = RootOther | RootReturn | RootTrivialTail

public export
record FnInlineInfo where
  constructor MkFnInlineInfo
  opClass        : OpClass
  scopeShape     : ScopeShape
  uniqueUse      : UniqueUse
  rootShape      : RootShape
  hasExitVal     : Bool
  hasMemoForce   : Bool
  rgnCount       : Nat
  nodeCount      : Nat
  rootStmts      : Nat
  isLeafTiny1Rgn : Bool
  switchInput    : SwitchInput

public export
emptyInlineInfo : FnInlineInfo
emptyInlineInfo =
  MkFnInlineInfo HardBlocked HasScopedArgs ConsumesUnique RootOther False False 0 0 0 False OtherSwitch

public export
carriedProduct : FnInlineInfo -> Maybe (Nat, Nat)
carriedProduct info = case (info.uniqueUse, info.scopeShape) of
  (Carries s k, HasJoins) => Just (s, k)
  _                       => Nothing

public export
isLeafPreserved : UniqueUse -> Bool
isLeafPreserved NoUnique      = True
isLeafPreserved Preserved     = True
isLeafPreserved (Carries _ _) = True
isLeafPreserved _             = False

combineUnique : UniqueUse -> UniqueUse -> UniqueUse
combineUnique NoUnique       x              = x
combineUnique x              NoUnique       = x
combineUnique ConsumesUnique _              = ConsumesUnique
combineUnique _              ConsumesUnique = ConsumesUnique
combineUnique Forwarded      _              = Forwarded
combineUnique _              Forwarded      = Forwarded
combineUnique WrapsSelf      _              = Forwarded
combineUnique _              WrapsSelf      = Forwarded
combineUnique (Carries a b)  (Carries c d)  = if a == c && b == d then Carries a b else Preserved
combineUnique _              _              = Preserved

-- Mark each occurrence before visiting paths. Once a parent is known,
-- a child never needs to follow that parent's ancestry again.
data Usage = HereOnly | ThroughParent Bool

-- Non-consuming Unique use: forwarded intact once along every exit path,
-- never destructured/mutated/escaped, with no parent/child or jump aliasing.
classifyUniqueParam : STMap UOpId s UOpNode -> STMap RegionId s RegionNode ->
                      STMap UOpId s (List UOpId) -> FnGraph -> RegionNode -> Nat -> Bool -> UOpId -> Nat -> ST s UniqueUse
classifyUniqueParam nm rm readers fg root regions leafOk p sid = do
  usedRgns <- newSTTable (regionCapacity fg)
  uses <- lookupOrST readers p []
  True <- allListST (forward usedRgns) uses | False => pure ConsumesUnique
  walkRegions (onPath usedRgns regions) NoUnique fg.regions
  where
    forward : STMap RegionId s Usage -> UOpId -> ST s Bool
    forward used u = do
      Just nd <- lookupST nm u | Nothing => pure False
      False <- containsST used nd.home | True => pure False
      insertST used nd.home HereOnly
      case nd.instr of
        InstReturn => pure True
        InstCall _ => pure True
        InstTailCall _ => pure True
        InstCon _ _ FreshCell => do
          [only] <- lookupOrST readers u [] | _ => pure False
          Just r <- lookupST rm nd.home | Nothing => pure False
          Just t <- lookupST nm only | Nothing => pure False
          pure (only == r.term && (t.op == OpReturn || t.op == OpTailCall))
        _ => pure False

    onPath : STMap RegionId s Usage -> Nat -> RegionId -> ST s (Maybe Bool)
    onPath _ Z _ = pure Nothing
    onPath uses (S k) r = do
      mark <- lookupST uses r
      case mark of
        Just (ThroughParent seen) => pure (Just seen)
        _ => do
          Just rn <- lookupST rm r | Nothing => pure Nothing
          Just prior <- maybe (pure (Just False)) (onPath uses k) rn.parent | Nothing => pure Nothing
          False <- pure (prior && isJust mark) | True => pure Nothing
          let seen = prior || isJust mark
          insertST uses r (ThroughParent seen)
          pure (Just seen)

    plain : UOpId -> ST s Bool
    plain u = map (maybe (maybe False (independentValue . argTy . snd) (parameterAt root u))
                         (independentValue . (.ty))) (lookupST nm u)

    returnUse : RegionNode -> UOpNode -> ST s UniqueUse
    returnUse r t = do
      [v] <- pure t.src | _ => pure ConsumesUnique
      False <- pure (v == p) | True => pure Preserved
      Just c <- lookupST nm v | Nothing => pure ConsumesUnique
      InstCon s k FreshCell <- pure c.instr | _ => pure ConsumesUnique
      let (pre, _ :: post) = break (== p) c.src | _ => pure ConsumesUnique
      -- A one-statement leaf puts this exact input back in its own
      -- family. Exposing it can make the caller's reset mandatory.
      False <- pure (s == sid)
        | True => ifST (regions == 1 && r.stmts == [v] && c.home == r.rgnId)
                    (map (\ok => if ok then WrapsSelf else Forwarded) (allListST plain (pre ++ post)))
                    (pure Forwarded)
      True <- pure (c.home == r.rgnId && take 1 (reverse r.stmts) == [v]) | False => pure Preserved
      map (\sc => if sc then Carries s k else Preserved) (allListST plain (pre ++ post))

    walkRegions : (RegionId -> ST s (Maybe Bool)) -> UniqueUse -> List RegionNode -> ST s UniqueUse
    walkRegions _ prior [] = pure (if not leafOk then Forwarded else case prior of
      NoUnique => ConsumesUnique
      _ => prior)
    walkRegions path prior (r :: rs) = do
      Just t <- lookupST nm r.term | Nothing => pure ConsumesUnique
      Just seen <- path r.rgnId | Nothing => pure ConsumesUnique
      ifST ((t.op == OpJump && seen) || ((t.op == OpReturn || t.op == OpTailCall) && not seen))
        (pure ConsumesUnique) $
        ifST (not leafOk) (walkRegions path prior rs) $ case t.instr of
          InstReturn => returnUse r t >>= \u => walkRegions path (combineUnique prior u) rs
          _ => walkRegions path (if elem t.op [OpCrash, OpSwitch, OpJump] then prior else Forwarded) rs

-- A forwarding switch chooses how to wrap one common call. Record its
-- argument order before considering any substitution at a call site.
classifySwitch : STMap UOpId s UOpNode -> RegionNode -> FnGraph -> Maybe UOpNode -> ST s SwitchInput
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
    arm : RegionNode -> ST s (Maybe (FnId, List UOpId))
    arm r = do
      True <- pure (r.parent == Just root.rgnId && null r.args && null r.decls) | False => pure Nothing
      Just t <- lookupST nm r.term | Nothing => pure Nothing
      case (r.stmts, t.instr) of
        ([], InstTailCall fn) => pure (Just (fn, t.src))
        (u :: us, InstReturn) => do
          Just candidate <- lookupST nm u | Nothing => pure Nothing
          let (_, xs, InstCall fn) = viewNode candidate | _ => pure Nothing
          True <- allListST (\v => map (maybe False (\n => n.op == OpCon)) (lookupST nm v)) us
            | False => pure Nothing
          pure (Just (fn, xs))
        _ => pure Nothing
classifySwitch _ _ _ Nothing = pure OtherSwitch

data ScanSt = MkScan OpClass Bool Bool Bool Nat

stepScan : ScanSt -> UOpNode -> ScanSt
stepScan (MkScan cur mf ex jn cnt) nd =
  let op = nd.op
      next = case (cur, nd.instr) of
        (HardBlocked, _) => HardBlocked
        (LeafClean, InstMemoDelay False _) => SingleDelay
        (_, InstMemoDelay False _) => SoftBlocked
        (_, InstCrash CrashPremiseFalse _) => cur
        _ => if op == OpSync || isNoClauseCrash nd then HardBlocked
             else if isBlockOp op then SoftBlocked
             else if op == OpCall || op == OpTailCall || op == OpCrash then case cur of
               LeafClean    => NonLeafClean
               NonLeafClean => NonLeafClean
               _            => SoftBlocked
             else cur
  in MkScan next (mf || op == OpMemoForce) (ex || op == OpReturn || op == OpTailCall)
            (jn || op == OpJump) (S cnt)

public export
classifyFnST : FnGraph -> ST s FnInlineInfo
classifyFnST fg = case fastRootRegion fg of
  Nothing => pure emptyInlineInfo
  Just root => do
    let init = MkScan (if any (\r => r.kind == RgnLoop) fg.regions then SoftBlocked else LeafClean)
                      False False (any (\r => r.kind == RgnJoin) fg.regions)
                      (foldl (\n, r => n + length r.args + length r.decls) 0 fg.regions)
        MkScan sop hasMF hasExit hasJoin nNodes = foldl stepScan init fg.nodes
        nRgns = length fg.regions
        rStmts = length root.stmts
    nm <- loadNodeTblST fg.nodes
    rt <- lookupST nm root.term
    rv0 <- maybe (pure Nothing) (\tn => case (tn.instr, tn.src) of
      (InstReturn, [v]) => lookupST nm v
      _ => pure Nothing) rt
    let (ret1, nonSelfTail) = case rt of
          Just tn => (tn.op == OpReturn && length tn.src == 1, case tn.instr of
            InstTailCall c => c /= fg.fnId
            _ => False)
          Nothing => (False, False)
        opCls = case sop of
          SingleDelay => if nRgns == 2 && maybe False (\r => r.op == OpMemoDelay) rv0 then SingleDelay else SoftBlocked
          other => other
        leafOk = case opCls of
          LeafClean => True
          _ => False
        noNonRootArgs = all (\rn => rn.rgnId == fg.root || null rn.args) fg.regions
        scShape = if hasJoin then HasJoins else if not noNonRootArgs then HasScopedArgs
                  else if nRgns == 1 then SingleRegion else TreeRegions
        rootUniques = filter uniqueSumArg root.args
    uUse <- ifST (any (\rn => rn.rgnId /= fg.root && any uniqueSumArg rn.args) fg.regions)
              (pure ConsumesUnique) $ ifST (null rootUniques) (pure NoUnique) $ do
                rm <- loadRgnTblST fg.regions
                readers <- newSTTable emptyBound
                forEachST fg.nodes (indexReaders readers)
                foldListST (\cur, a => case (cur, a.argTy) of
                  (ConsumesUnique, _) => pure ConsumesUnique
                  (_, TSum sid) => map (combineUnique cur) (classifyUniqueParam nm rm readers fg root nRgns leafOk a.argId sid)
                  _ => pure cur) NoUnique rootUniques
    swParamIdx <- classifySwitch nm root fg rt
    let ownedNL = all (\a => a.argMode == Owned && not (isStrictlyLinearTy a.argTy)) root.args
        singleClean = nRgns == 1 && not hasJoin && noNonRootArgs
        rShape = if ret1 then RootReturn
                 else if singleClean && nonSelfTail && rStmts == 0 && ownedNL then RootTrivialTail else RootOther
        leafTiny1 = leafOk && isLeafPreserved uUse && singleClean && ret1 && nNodes <= 80
                    && rStmts <= (if maybe False (\r => r.op == OpCon) rv0 then 48 else 24)
    pure (MkFnInlineInfo opCls scShape uUse rShape hasExit hasMF nRgns nNodes rStmts leafTiny1 swParamIdx)

