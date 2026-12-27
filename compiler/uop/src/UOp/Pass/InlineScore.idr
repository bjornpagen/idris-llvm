-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Structural obligations for whole-body inlining and switch peeling.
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
data ScopeShape = PlainScope | HasJoins | HasScopedArgs

public export
data UniqueUse = NoUnique | Preserved | Carries Nat Nat | WrapsSelf | Forwarded | ConsumesUnique

public export
record FnInlineInfo where
  constructor MkFnInlineInfo
  opClass     : OpClass
  scopeShape  : ScopeShape
  uniqueUse   : UniqueUse
  hasExitVal  : Bool
  rgnCount    : Nat
  switchInput : SwitchInput

public export
carriedProduct : FnInlineInfo -> Maybe (Nat, Nat)
carriedProduct info = case (info.uniqueUse, info.scopeShape) of
  (Carries s k, HasJoins) => Just (s, k)
  _                       => Nothing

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

-- A join constrains splicing even when a child also has local arguments.
data RegionScan = Scopes (Maybe RegionNode) Nat OpClass ScopeShape Bool

regionStep : RegionId -> RegionScan -> RegionNode -> RegionScan
regionStep root (Scopes found n op scope unique) r =
  let child = r.rgnId /= root
      shape = case (scope, r.kind) of
        (HasJoins, _) => HasJoins
        (_, RgnJoin) => HasJoins
        _ => if child && not (null r.args) then HasScopedArgs else scope
  in Scopes (if child then found else found <|> Just r) (S n)
            (if r.kind == RgnLoop then SoftBlocked else op) shape
            (unique || (child && any uniqueSumArg r.args))

data ScanSt = MkScan OpClass ScopeShape Bool (Bound Definitions)

stepScan : ScanSt -> UOpNode -> ScanSt
stepScan (MkScan cur scope ex end) nd =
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
  in MkScan next (if op == OpJump then HasJoins else scope)
            (ex || op == OpReturn || op == OpTailCall) (widen end nd.nodeId)

public export
classifyFnST : FnGraph -> ST s FnInlineInfo
classifyFnST fg = case foldl (regionStep fg.root) (Scopes Nothing 0 LeafClean PlainScope False) fg.regions of
  Scopes Nothing _ _ _ _ => pure (MkFnInlineInfo HardBlocked HasScopedArgs ConsumesUnique False 0 OtherSwitch)
  Scopes (Just root) nRgns seed scope nested => do
    let MkScan sop shape hasExit end = foldl stepScan (MkScan seed scope False emptyBound) fg.nodes
        rootUniques = if nested then [] else filter uniqueSumArg root.args
    nm <- newSTTable end
    let add : UOpNode -> ST s ()
        add n = insertST nm n.nodeId n
    -- Only a unique sum at the root needs a path-sensitive reader index.
    indexed <- ifST (null rootUniques) (forEachST fg.nodes add >> pure Nothing) $ do
      readers <- newSTTable end
      forEachST fg.nodes (\nd => add nd >> indexReaders readers nd)
      pure (Just readers)
    rt <- lookupST nm root.term
    -- A single delay can only move with the return that exposes it.
    opCls <- case sop of
      SingleDelay => case (nRgns, map viewNode rt) of
        (2, Just (_, [v], InstReturn)) => do
          Just nd <- lookupST nm v | Nothing => pure SoftBlocked
          pure (if nd.op == OpMemoDelay then SingleDelay else SoftBlocked)
        _ => pure SoftBlocked
      other => pure other
    uUse <- case indexed of
      Nothing => pure (if nested then ConsumesUnique else NoUnique)
      Just readers => do
        rm <- loadRgnTblST fg.regions
        let leafOk = case opCls of LeafClean => True; _ => False
        foldListST (\cur, a => case (cur, a.argTy) of
          (ConsumesUnique, _) => pure ConsumesUnique
          (_, TSum sid) => map (combineUnique cur) (classifyUniqueParam nm rm readers fg root nRgns leafOk a.argId sid)
          _ => pure cur) NoUnique rootUniques
    swParamIdx <- classifySwitch nm root fg rt
    pure (MkFnInlineInfo opCls shape uUse hasExit nRgns swParamIdx)

