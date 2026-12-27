-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Proof-checked, compiler-native local rewrites over real elaborated
||| declarations and region-local dominating UOp SSA values.
|||
||| The elaborated declaration supplies the equation. Its two computations
||| must also agree independently of the proof body.
module Front.Lower.CheckedRewrite

import Algebra
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.Env
import Core.Evaluation
import Core.FC
import Core.Name
import Core.Name.Ident
import Core.Name.Namespace
import Core.Name.Scoped
import Core.Normalise
import Core.Primitives.Names
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Data.SortedMap
import Data.List
import Data.List1
import Data.Maybe
import Data.String
import Front.Builder
import Front.Diag
import Front.Lower.Audit
import Front.Lower.Env
import Front.Lower.FnSig
import Front.Lower.Hooks.Util
import Front.Lower.RelParam
import Front.Lower.State
import Front.Lower.Unify
import Front.Prims.Hooks
import Front.Prims.Types
import Libraries.Data.IntMap
import Libraries.Data.NameMap
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Props
import UOp.Typed
import UOp.Types

%default total

------------------------------------------------------------------------
-- 1. Public Callback Interface, Sealed Rules, Boundaries & Counters
------------------------------------------------------------------------

||| Unified expression and tail lowering position so callers share one
||| application kernel without duplicating call-path matchers.
public export
data CallPos = ExprPos | TailPos

public export
RewriteOut : CallPos -> Type
RewriteOut ExprPos = (UOpId, FnBuilder)
RewriteOut TailPos = RegionEnd

||| Semantic boundaries across which nested UOp pattern matching is refused.
||| Effect boundaries carry the authoritative `UOp.Effects.Effects` row.
public export
data BoundaryKind
  = BRegion | BGuard | BReset | BSuspension | BBorrow | BEffect Effects

public export
Eq BoundaryKind where
  BRegion     == BRegion     = True
  BGuard      == BGuard      = True
  BReset      == BReset      = True
  BSuspension == BSuspension = True
  BBorrow     == BBorrow     = True
  BEffect a   == BEffect b   = a == b
  _ == _ = False

||| Classify whether a UOp instruction crosses a rewrite boundary by reusing
||| UOp's authoritative intrinsic effect and ownership-operation model.
public export
boundaryOfInstr : Instruction -> Maybe BoundaryKind
boundaryOfInstr (InstGuard {})     = Just BGuard
boundaryOfInstr (InstReset {})     = Just BReset
boundaryOfInstr (InstReuse {})     = Just BReset
boundaryOfInstr (InstMemoDelay {}) = Just BSuspension
boundaryOfInstr (InstMemoForce {}) = Just BSuspension
boundaryOfInstr InstDup            = Just BBorrow
boundaryOfInstr (InstDrop _)       = Just BBorrow
boundaryOfInstr InstIsUnique       = Just BBorrow
boundaryOfInstr (InstFrameOp _ _)  = Just BRegion
boundaryOfInstr ins =
  let e = localEffects ins
  in if not (canEliminate e) then Just (BEffect e)
     else if opWritesMemory (instructionOp ins) then Just (BEffect effIO)
     else Nothing

public export
data RejectKind
  = RjUnknownDecl
  | RjUntrustedProof
  | RjInvalidCarrier
  | RjConditionalPremise Nat
  | RjAbsentPremise Nat
  | RjTypeSpecialized Nat
  | RjNonLinearLHS Nat
  | RjHigherOrderVar Nat
  | RjLinearViolation Nat Nat
  | RjNonAffineRHS Nat Nat
  | RjErasedInRuntime Nat
  | RjUnsupportedShape
  | RjImpureHead Name
  | RjReachabilityIncomplete Name
  | RjPrecedenceCycle Name
  | RjNonDecreasing
  | RjWorkExpansion Nat Nat
  | RjReentryCycle Name
  | RjUnjoinableOverlap Name
  | RjOverlapUnknown Name
  | RjImportedAuthority Name

public export
Eq RejectKind where
  RjUnknownDecl              == RjUnknownDecl              = True
  RjUntrustedProof           == RjUntrustedProof           = True
  RjInvalidCarrier           == RjInvalidCarrier           = True
  RjConditionalPremise a     == RjConditionalPremise b     = a == b
  RjAbsentPremise a          == RjAbsentPremise b          = a == b
  RjTypeSpecialized a        == RjTypeSpecialized b        = a == b
  RjNonLinearLHS a           == RjNonLinearLHS b           = a == b
  RjHigherOrderVar a         == RjHigherOrderVar b         = a == b
  RjLinearViolation a c      == RjLinearViolation b d      = a == b && c == d
  RjNonAffineRHS a c         == RjNonAffineRHS b d         = a == b && c == d
  RjErasedInRuntime a        == RjErasedInRuntime b        = a == b
  RjUnsupportedShape         == RjUnsupportedShape         = True
  RjImpureHead a             == RjImpureHead b             = a == b
  RjReachabilityIncomplete a == RjReachabilityIncomplete b = a == b
  RjPrecedenceCycle a        == RjPrecedenceCycle b        = a == b
  RjNonDecreasing            == RjNonDecreasing            = True
  RjWorkExpansion a c        == RjWorkExpansion b d        = a == b && c == d
  RjReentryCycle a           == RjReentryCycle b           = a == b
  RjUnjoinableOverlap a      == RjUnjoinableOverlap b      = a == b
  RjOverlapUnknown a         == RjOverlapUnknown b         = a == b
  RjImportedAuthority a      == RjImportedAuthority b      = a == b
  _ == _ = False

public export
record RewriteReject where
  constructor MkRewriteReject
  rejectRule   : Name
  rejectKind   : RejectKind
  rejectDetail : String

public export
Eq RewriteReject where
  a == b = a.rejectRule == b.rejectRule && a.rejectKind == b.rejectKind

public export
Show RewriteReject where
  show r = show r.rejectRule ++ ": " ++ r.rejectDetail

reject : Name -> RejectKind -> String -> Either RewriteReject a
reject n k msg = Left (MkRewriteReject n k msg)

||| First-order parsed pattern preserving erased vs runtime arguments distinctly.
public export
data AppKind = KCon | KFun

public export
Eq AppKind where
  KCon == KCon = True
  KFun == KFun = True
  _    == _    = False

public export
data FOPat : Type where
  PVar   : Nat -> FOPat
  PApp   : AppKind -> Name -> List FOPat -> List FOPat -> FOPat
  PConst : Constant -> FOPat

public export
pCon : Name -> List FOPat -> List FOPat -> FOPat
pCon = PApp KCon

public export
pFun : Name -> List FOPat -> List FOPat -> FOPat
pFun = PApp KFun

mutual
  public export
  eqFOPat : FOPat -> FOPat -> Bool
  eqFOPat (PVar a) (PVar b) = a == b
  eqFOPat (PApp k1 n1 e1 r1) (PApp k2 n2 e2 r2) =
    k1 == k2 && n1 == n2 && eqFOPatList e1 e2 && eqFOPatList r1 r2
  eqFOPat (PConst a) (PConst b) = a == b
  eqFOPat _ _ = False

  eqFOPatList : List FOPat -> List FOPat -> Bool
  eqFOPatList [] [] = True
  eqFOPatList (x :: xs) (y :: ys) = eqFOPat x y && eqFOPatList xs ys
  eqFOPatList _ _ = False

public export
Eq FOPat where
  (==) = eqFOPat

||| One paired erased specialization argument (source term + static arg),
||| making parallel erased/static list length mismatches unrepresentable.
public export
record ErasedArg where
  constructor MkErasedArg
  erTerm : ClosedTerm
  erStat : StaticArg

||| Sealed admitted rule: constructible only inside this module after all gates pass.
export
record AdmittedRule where
  constructor MkAdmittedRule
  ruleName    : Name
  lhsHead     : Name
  lhsErased   : List FOPat
  lhsRt       : List FOPat
  rhs         : FOPat
  binderCount : Nat
  droppedVars : List Nat
  lhsWeight   : Nat

||| Only oriented, non-overlapping or joinable equations reach a call site.
export
record CheckedRuleSet where
  constructor MkCheckedRuleSet
  allRules      : List AdmittedRule
  byHead        : NameMap (List AdmittedRule)
  rewriteBudget : Nat

public export
emptyRuleSet : CheckedRuleSet
emptyRuleSet = MkCheckedRuleSet [] NameMap.empty 0

export
admittedRuleNames : CheckedRuleSet -> List Name
admittedRuleNames rs = map (.ruleName) rs.allRules

public export
record RewriteStats where
  constructor MkRewriteStats
  rwAttempts       : Nat
  rwMatches        : Nat
  rwExprRewrites   : Nat
  rwTailRewrites   : Nat
  rwStepsNormalized : Nat
  rwBoundaryResets : Nat

public export
emptyRewriteStats : RewriteStats
emptyRewriteStats = MkRewriteStats 0 0 0 0 0 0

||| Region-local active pure UOp producers coupled to their dominating
||| `(fnName, regionId, stepsRev)` frontier so any boundary or intervening
||| untracked step clears active producers before matching.
data ActiveProducer
  = APConst Constant Ty
  | APApp AppKind Name (List ErasedArg) (List UOpId) Ty

export
record ActiveValues where
  constructor MkActiveValues
  actScope  : Maybe (FnId, RegionId, List UOpId)
  producers : SortedMap UOpId ActiveProducer

export
emptyActive : ActiveValues
emptyActive = MkActiveValues Nothing SortedMap.empty

export
crossBoundary : BoundaryKind -> ActiveValues -> ActiveValues
crossBoundary _ _ = emptyActive

export
applyStepBoundary : Instruction -> ActiveValues -> ActiveValues
applyStepBoundary ins act = maybe act (\bk => crossBoundary bk act) (boundaryOfInstr ins)

stampScope : FnBuilder -> ActiveValues -> ActiveValues
stampScope b = { actScope := Just (builderFn b, builderRegionId b, builderStepsRev b) }

||| Synchronize dominating scope and step frontier against `FnBuilder`.
||| Returns `(cleared, syncedActive)` where `cleared = True` iff an untracked
||| step or region/function switch forced a boundary reset.
export
syncActive : Bool -> FnBuilder -> ActiveValues -> (Bool, ActiveValues)
syncActive afterStmt b act = case act.actScope of
  Nothing => (False, act)
  Just (fn, rgn, steps) =>
    let cur = if afterStmt then drop 1 (builderStepsRev b) else builderStepsRev b
    in if fn == builderFn b && rgn == builderRegionId b && cur == steps
         then (False, act)
         else let bk = if fn == builderFn b && rgn == builderRegionId b
                         then BEffect allEffects else BRegion
              in (True, crossBoundary bk act)

recordProducer : Bool -> FnBuilder -> UOpId -> ActiveProducer -> ActiveValues -> ActiveValues
recordProducer afterStmt b u prod act =
  let (_, base) = syncActive afterStmt b act
  in stampScope b ({ producers $= SortedMap.insert u prod } base)

export
recordConstVal : FnBuilder -> UOpId -> Constant -> Ty -> ActiveValues -> ActiveValues
recordConstVal b u c ty = recordProducer False b u (APConst c ty)

export
recordPureCon : FnBuilder -> UOpId -> Name -> List ErasedArg -> List UOpId -> Ty -> ActiveValues -> ActiveValues
recordPureCon b u nm erArgs rUids ty =
  recordProducer (not (isNil rUids)) b u (APApp KCon nm erArgs rUids ty)

export
recordPureCall : FnBuilder -> UOpId -> Name -> List ErasedArg -> List UOpId -> Ty -> ActiveValues -> ActiveValues
recordPureCall b u nm erArgs rUids ty = recordProducer True b u (APApp KFun nm erArgs rUids ty)

public export
record RewriteSite where
  constructor MkRewriteSite
  siteFc     : FC
  callee     : Name
  erasedArgs : List ErasedArg
  rtUids     : List UOpId
  expectedTy : Ty

public export
record RewriteHooks where
  constructor MkRewriteHooks
  resolveFn   : FC -> Name -> List StaticArg -> LowerM (Maybe FnInfo)
  resolveCtor : FC -> Name -> Ty -> LowerM (Maybe CtorInfo)

------------------------------------------------------------------------
-- 2. Complete Enqueue-Marked Fail-Closed Graph Reachability
------------------------------------------------------------------------

enqueueFresh : List Name -> List Name -> NameMap () -> (List Name, NameMap ())
enqueueFresh [] q seen = (q, seen)
enqueueFresh (n :: ns) q seen = case NameMap.lookup n seen of
  Just () => enqueueFresh ns q seen
  Nothing => enqueueFresh ns (n :: q) (NameMap.insert n () seen)

||| Enqueue-marked BFS over a finite graph: each reachable vertex enters the
||| worklist at most once even on complete graphs (`K_V`). Fails closed on budget
||| exhaustion rather than returning a partial visited set.
public export
reachComplete : (Name -> List Name) -> Nat -> List Name -> Either Name (NameMap ())
reachComplete neighbors budget starts =
  let (q0, seen0) = enqueueFresh starts [] NameMap.empty
  in go budget q0 seen0
  where
    go : Nat -> List Name -> NameMap () -> Either Name (NameMap ())
    go _ [] seen = Right seen
    go Z (x :: _) _ = Left x
    go (S k) (x :: xs) seen =
      let (q1, seen1) = enqueueFresh (neighbors x) xs seen
      in go k q1 seen1

-- Locality, purity and re-entry traverse different edges. All three must
-- resolve every vertex, including the last callee with no outgoing edges.
covering
checkClosure : {auto c : Ref Ctxt Defs} -> Name -> List Name ->
               (Name -> GlobalDef -> Core (Either RewriteReject (List Name))) -> Core (Either RewriteReject ())
checkClosure rName starts step = do
  defs <- get Ctxt
  fullStarts <- traverse toFullNames starts
  let (q0, seen0) = enqueueFresh fullStarts [] NameMap.empty
  go defs (S (cast (max 0 !getNextEntry))) q0 seen0
  where
    go : Defs -> Nat -> List Name -> NameMap () -> Core (Either RewriteReject ())
    go _ _ [] _ = pure (Right ())
    go _ Z (x :: _) _ = pure (reject rName (RjReachabilityIncomplete x) ("incomplete reachability at " ++ show x))
    go defs (S k) (x :: xs) seen = do
      Just gd <- lookupCtxtExact x defs.gamma
        | Nothing => pure (reject rName (RjImpureHead x) ("unknown rewrite dependency " ++ show x))
      Right nbrs <- step x gd | Left err => pure (Left err)
      fullNbrs <- traverse toFullNames nbrs
      let (q1, seen1) = enqueueFresh fullNbrs xs seen
      go defs k q1 seen1

||| Build transitive reachability of a directed graph while rejecting any cycle
||| or incomplete traversal in one enqueue-marked pass.
buildAcyclicReach : List (Name, List Name) -> Either RewriteReject (NameMap (NameMap ()))
buildAcyclicReach edges =
  let adj = foldl (\m, (u, vs) => NameMap.insert u (vs ++ fromMaybe [] (NameMap.lookup u m)) m) NameMap.empty edges
      step : Name -> List Name
      step n = fromMaybe [] (NameMap.lookup n adj)
      budget = S (length (NameMap.keys adj) + foldl (\a, (_, vs) => a + length vs) 0 edges)
  in go step budget (NameMap.keys adj) NameMap.empty
  where
    go : (Name -> List Name) -> Nat -> List Name -> NameMap (NameMap ()) -> Either RewriteReject (NameMap (NameMap ()))
    go _ _ [] acc = Right acc
    go step budget (u :: us) acc = case reachComplete step budget (step u) of
      Left stopped => reject u (RjReachabilityIncomplete stopped) ("incomplete reachability at " ++ show stopped)
      Right reached =>
        if isJust (NameMap.lookup u reached)
          then reject u (RjPrecedenceCycle u) ("precedence cycle involving " ++ show u)
          else go step budget us (NameMap.insert u reached acc)

------------------------------------------------------------------------
-- 3. Exhaustive Primitive Purity & First-Order Type Classification
------------------------------------------------------------------------

||| Recursive post-specialization first-order value check on lowered `UOp.Types.Ty`.
||| Rejects closures, memos, mutable cells, buffers, builders, capability tokens,
||| and any sum/product transitively containing them.
public export
isFirstOrderUOpTy : {default Nothing nextId : Maybe Nat} -> IntMap SumInfo -> Ty -> Bool
isFirstOrderUOpTy {nextId} sums ty = isJust (inspectTy (FirstOrder RewriteData) (visit depth) ty SortedMap.empty)
  where
    -- Each descent opens a distinct declaration. The builder already has
    -- this bound, while an independent table supplies its own cardinality.
    depth : Nat
    depth = case nextId of
      Just n => n
      Nothing => length (IntMap.keys sums)
    visit : Nat -> Nat -> SortedMap Nat () -> Maybe (SortedMap Nat ())
    visit n sid seen = case SortedMap.lookup sid seen of
      Just () => Just seen
      Nothing => case n of
        Z => Nothing
        S k => do
          info <- IntMap.lookup (cast sid) sums
          guard (info.sumId == sid && not (isNil info.ctors))
          case info.origin of
            Functions _ => Nothing
            _ => inspectCtors (FirstOrder RewriteData) (visit k) (map (.fieldTys) info.ctors) (SortedMap.insert sid () seen)

isFirstOrderTyHead : Name -> Bool
isFirstOrderTyHead tn =
  not (isAnyEqTyCon tn) && case classifyTyConName tn of
    Just STIO => False; Just STIORes => False; Just STArrayData => False
    Just STMut => False; Just STBuffer => False; Just STOSClock => False
    Just STHandle => False; Just STRefuseFinalizer => False; Just STRefuseThread => False
    _ => True

firstOrder : (applied : Bool) -> Term vs -> Bool
firstOrder False (PrimVal _ (PrT WorldType)) = False
firstOrder False (PrimVal _ (PrT _)) = True
firstOrder False (Local {}) = True
firstOrder app (As _ _ _ p) = firstOrder app p
firstOrder _ (Ref _ (TyCon _) tn) = isFirstOrderTyHead tn
firstOrder _ (App _ f a) = firstOrder True f && firstOrder False a
firstOrder _ _ = False

------------------------------------------------------------------------
-- 4. Pattern Catamorphisms, LPO Termination & Overlap Joinability
------------------------------------------------------------------------

mutual
  foldPat : (Nat -> a) -> (Constant -> a) ->
            (AppKind -> Name -> List a -> List a -> a) -> FOPat -> a
  foldPat fVar _ _ (PVar i) = fVar i
  foldPat _ fConst _ (PConst c) = fConst c
  foldPat fVar fConst fApp (PApp k n es rs) =
    fApp k n (foldPatList fVar fConst fApp es) (foldPatList fVar fConst fApp rs)

  foldPatList : (Nat -> a) -> (Constant -> a) ->
                (AppKind -> Name -> List a -> List a -> a) -> List FOPat -> List a
  foldPatList _ _ _ [] = []
  foldPatList fVar fConst fApp (p :: ps) =
    foldPat fVar fConst fApp p :: foldPatList fVar fConst fApp ps

public export
patWeight : FOPat -> Nat
patWeight = foldPat (\_ => 1) (\_ => 1) (\_, _, _, rs => S (sum rs))

public export
patTotalNodes : FOPat -> Nat
patTotalNodes = foldPat (\_ => 1) (\_ => 1) (\_, _, es, rs => S (sum es + sum rs))

patVarsIn : FOPat -> List Nat
patVarsIn = foldPat (\i => [i]) (\_ => []) (\_, _, es, rs => concat es ++ concat rs)

usesIn : FOPat -> IntMap Nat
usesIn = foldl (\m, i => IntMap.insertWith (+) (cast i) 1 m) IntMap.empty . patVarsIn

patFnHeads : FOPat -> List Name
patFnHeads = foldPat (\_ => []) (\_ => []) (\k, n, _, rs => case k of KCon => concat rs; KFun => n :: concat rs)

patAllHeads : FOPat -> List Name
patAllHeads = foldPat (\_ => []) (\_ => []) (\_, n, _, rs => n :: concat rs)

substPatWith : (Nat -> FOPat) -> FOPat -> FOPat
substPatWith f = foldPat f PConst PApp

substPat : List (Nat, FOPat) -> FOPat -> FOPat
substPat sub = substPatWith (\i => fromMaybe (PVar i) (lookup i sub))

shiftPat : Nat -> FOPat -> FOPat
shiftPat off = substPatWith (\i => PVar (off + i))

precFromReach : NameMap (NameMap ()) -> Name -> Name -> Bool
precFromReach reach f g = f /= g && maybe False (isJust . NameMap.lookup g) (NameMap.lookup f reach)

-- Strict Dershowitz Lexicographic Path Order (LPO) over runtime pattern terms.
mutual
  public export
  lpoGT : (Name -> Name -> Bool) -> FOPat -> FOPat -> Bool
  lpoGT prec s@(PApp k f _ ss) t =
    anySubGE prec ss t || case t of
      PVar _ => False
      PConst _ => True
      PApp kt g _ ts =>
        if k == kt && f == g then lpoLex prec ss ts && allGT prec s ts
        else case (k, kt) of
          (KFun, KFun) => prec f g && allGT prec s ts
          (KFun, KCon) => allGT prec s ts
          _            => False
  lpoGT _ _ _ = False

  lpoGE : (Name -> Name -> Bool) -> FOPat -> FOPat -> Bool
  lpoGE prec s t = s == t || lpoGT prec s t

  anySubGE : (Name -> Name -> Bool) -> List FOPat -> FOPat -> Bool
  anySubGE _ [] _ = False
  anySubGE prec (si :: rest) t = lpoGE prec si t || anySubGE prec rest t

  allGT : (Name -> Name -> Bool) -> FOPat -> List FOPat -> Bool
  allGT _ _ [] = True
  allGT prec s (ti :: rest) = lpoGT prec s ti && allGT prec s rest

  lpoLex : (Name -> Name -> Bool) -> List FOPat -> List FOPat -> Bool
  lpoLex _ [] _ = False
  lpoLex _ (_ :: _) [] = True
  lpoLex prec (s :: ss) (t :: ts) =
    if s == t then lpoLex prec ss ts else lpoGT prec s t

||| Three-state first-order unification outcome: proved disjoint, proved
||| unifiable with an MGU, or unknown (budget exhausted — fail closed).
public export
data FOUnifyResult
  = FOUnifyDisjoint
  | FOUnifyUnified (List (Nat, FOPat))
  | FOUnifyUnknown

public export
Eq FOUnifyResult where
  FOUnifyDisjoint  == FOUnifyDisjoint  = True
  FOUnifyUnified a == FOUnifyUnified b = a == b
  FOUnifyUnknown   == FOUnifyUnknown   = True
  _ == _ = False

public export
unifyBudgetFor : FOPat -> FOPat -> Nat
unifyBudgetFor a b = S (patTotalNodes a + patTotalNodes b)

public export
normBudgetFor : FOPat -> FOPat -> Nat
normBudgetFor a b = S (64 + patTotalNodes a + patTotalNodes b)

public export
unifyFO : Nat -> List (FOPat, FOPat) -> FOUnifyResult
unifyFO budget eqs = go budget eqs []
  where
    bindVar : Nat -> FOPat -> List (FOPat, FOPat) -> List (Nat, FOPat) ->
              Maybe (List (FOPat, FOPat), List (Nat, FOPat))
    bindVar v t rest sub =
      if elem v (patVarsIn t) then Nothing
      else let s = substPat [(v, t)]
           in Just (map (\(a, b) => (s a, s b)) rest, (v, t) :: map (\(k, p) => (k, s p)) sub)

    zipExact : List FOPat -> List FOPat -> Maybe (List (FOPat, FOPat))
    zipExact [] [] = Just []
    zipExact (a :: as) (b :: bs) = ((a, b) ::) <$> zipExact as bs
    zipExact _ _ = Nothing

    go : Nat -> List (FOPat, FOPat) -> List (Nat, FOPat) -> FOUnifyResult
    go _ [] sub = FOUnifyUnified sub
    go Z _ _ = FOUnifyUnknown
    go (S fuel) ((l, r) :: rest) sub =
      if l == r then go fuel rest sub
      else case (l, r) of
        (PVar v, t) => stepVar fuel v t rest sub
        (t, PVar v) => stepVar fuel v t rest sub
        (PApp k1 n1 e1 r1, PApp k2 n2 e2 r2) =>
          if k1 /= k2 || n1 /= n2 then FOUnifyDisjoint
          else case (zipExact e1 e2, zipExact r1 r2) of
            (Just pe, Just pr) => go fuel (pe ++ pr ++ rest) sub
            _                  => FOUnifyDisjoint
        _ => FOUnifyDisjoint
      where
        stepVar : Nat -> Nat -> FOPat -> List (FOPat, FOPat) -> List (Nat, FOPat) -> FOUnifyResult
        stepVar f v t rs s = maybe FOUnifyDisjoint (\(r1, s1) => go f r1 s1) (bindVar v t rs s)

public export
record PatternRule where
  constructor MkPatternRule
  prName        : Name
  prLhs         : FOPat
  prRhs         : FOPat
  prBinderCount : Nat

ruleLhsPat : AdmittedRule -> FOPat
ruleLhsPat r = PApp KFun r.lhsHead r.lhsErased r.lhsRt

toPatternRule : AdmittedRule -> PatternRule
toPatternRule r = MkPatternRule r.ruleName (ruleLhsPat r) r.rhs r.binderCount

mutual
  stepFO : List PatternRule -> FOPat -> Maybe FOPat
  stepFO rs t = case tryRules rs t of
    Just t' => Just t'
    Nothing => case t of
      PApp k n es rsArgs => map (PApp k n es) (stepList rs rsArgs)
      _ => Nothing

  tryRules : List PatternRule -> FOPat -> Maybe FOPat
  tryRules [] _ = Nothing
  tryRules (r :: rest) t = case matchFO r.prLhs t [] of
    Just sub => Just (substPat sub r.prRhs)
    Nothing  => tryRules rest t

  matchFO : FOPat -> FOPat -> List (Nat, FOPat) -> Maybe (List (Nat, FOPat))
  matchFO (PVar v) t sub = case lookup v sub of
    Just prev => if prev == t then Just sub else Nothing
    Nothing   => Just ((v, t) :: sub)
  matchFO (PConst a) (PConst b) sub = if a == b then Just sub else Nothing
  matchFO (PApp k1 n1 e1 r1) (PApp k2 n2 e2 r2) sub =
    if k1 == k2 && n1 == n2 then matchFOList e1 e2 sub >>= matchFOList r1 r2 else Nothing
  matchFO _ _ _ = Nothing

  matchFOList : List FOPat -> List FOPat -> List (Nat, FOPat) -> Maybe (List (Nat, FOPat))
  matchFOList [] [] sub = Just sub
  matchFOList (p :: ps) (t :: ts) sub = matchFO p t sub >>= matchFOList ps ts
  matchFOList _ _ _ = Nothing

  stepList : List PatternRule -> List FOPat -> Maybe (List FOPat)
  stepList _ [] = Nothing
  stepList rs (x :: xs) = case stepFO rs x of
    Just x' => Just (x' :: xs)
    Nothing => (x ::) <$> stepList rs xs

normalizeFO : Nat -> List PatternRule -> FOPat -> Maybe FOPat
normalizeFO Z _ _ = Nothing
normalizeFO (S fuel) rs t = case stepFO rs t of
  Nothing => Just t
  Just t' => normalizeFO fuel rs t'

mutual
  nonVarContexts : Bool -> FOPat -> List (FOPat, FOPat -> FOPat)
  nonVarContexts inc t@(PApp k n es rs) =
    (if inc then [(t, id)] else []) ++ map (\(s, ctx) => (s, \x => PApp k n es (ctx x))) (listContexts rs)
  nonVarContexts _ _ = []

  listContexts : List FOPat -> List (FOPat, FOPat -> List FOPat)
  listContexts [] = []
  listContexts (x :: xs) =
    map (\(s, ctx) => (s, \v => ctx v :: xs)) (nonVarContexts True x)
    ++ map (\(s, ctx) => (s, \v => x :: ctx v)) (listContexts xs)

public export
checkPatternOverlaps : (FOPat -> FOPat -> Nat) -> (FOPat -> FOPat -> Nat) ->
                       List PatternRule -> Either RewriteReject ()
checkPatternOverlaps uBudget nBudget rules = checkOuter rules
  where
    checkPair : PatternRule -> PatternRule -> Either RewriteReject ()
    checkPair r1 r2 =
      let off = S r1.prBinderCount
          l2 = shiftPat off r2.prLhs
          rhs2 = shiftPat off r2.prRhs
          ctxs = nonVarContexts (r1.prName /= r2.prName) r1.prLhs
      in go ctxs l2 rhs2
      where
        go : List (FOPat, FOPat -> FOPat) -> FOPat -> FOPat -> Either RewriteReject ()
        go [] _ _ = Right ()
        go ((sub, ctx) :: rest) l2 rhs2 = case unifyFO (uBudget sub l2) [(sub, l2)] of
          FOUnifyDisjoint => go rest l2 rhs2
          FOUnifyUnknown =>
            reject r1.prName (RjOverlapUnknown r2.prName)
              ("unification budget exhausted checking overlap with " ++ show r2.prName)
          FOUnifyUnified mgu =>
            let cp1 = substPat mgu r1.prRhs
                cp2 = substPat mgu (ctx rhs2)
                nb  = nBudget cp1 cp2
            in case (normalizeFO nb rules cp1, normalizeFO nb rules cp2) of
              (Just nf1, Just nf2) =>
                if nf1 == nf2 then go rest l2 rhs2
                else reject r1.prName (RjUnjoinableOverlap r2.prName)
                       ("non-joinable critical pair with " ++ show r2.prName)
              _ => reject r1.prName (RjOverlapUnknown r2.prName)
                     ("normalization budget exhausted checking critical pair with " ++ show r2.prName)

    checkInner : PatternRule -> List PatternRule -> Either RewriteReject ()
    checkInner _ [] = Right ()
    checkInner r1 (r2 :: rest) = checkPair r1 r2 >> checkInner r1 rest

    checkOuter : List PatternRule -> Either RewriteReject ()
    checkOuter [] = Right ()
    checkOuter (r1 :: rest) = checkInner r1 rules >> checkOuter rest

------------------------------------------------------------------------
-- 5. Single FnSig-Backed Slot Classifier & Real `Core.Context.Defs` Admission
------------------------------------------------------------------------

-- An erased value may be partial even when the law itself is total.
-- Only a universe binder is unconditional under arbitrary instantiation.
data RuleBinder : RigCount -> Term vs -> Type where
  Universal : RuleBinder Rig0 (TType originFC univ)
  OnceArg : RuleBinder Rig1 dom
  ManyArg : RuleBinder RigW dom

universalArg : (dom : Term vs) -> Maybe (RuleBinder Rig0 dom)
universalArg (TType {}) = Just Universal
universalArg _ = Nothing

||| Reject value premises before inspecting their erased arguments.
covering
walkHeadPi : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
             {auto ls : Ref LSt LowerState} ->
             Maybe (List StaticArg) -> Name -> Maybe Nat -> Core (Maybe Params)
walkHeadPi mSas rawN supplied = do
  Just gd <- lookupCtxtExact rawN (!(get Ctxt)).gamma | Nothing => pure Nothing
  let start : Nat -> Core (Maybe Params)
      start n = if maybe True (== n) supplied then go n (begin !(toFullNames gd.type)) mSas else pure Nothing
  case gd.definition of
    PMDef _ args _ => start (length args)
    DCon _ n _ => start n
    Builtin {arity} _ => start arity
    _ => pure Nothing
  where
    go : Nat -> Past -> Maybe (List StaticArg) -> Core (Maybe Params)
    go Z _ (Just (_ :: _)) = pure Nothing
    go Z past _ = pure (Just (MkParams [] (restOf past)))
    go (S k) past sas = do
      Right (Just ((x ** (rig, dom, _, pass)), slot)) <- openSlot past | _ => pure Nothing
      let hole : ClosedTerm = Erased EmptyFC Placeholder
          next : ParamStep -> ClosedTerm -> Maybe (List StaticArg) -> Core (Maybe Params)
          next step v rest = pass v >>= \later => map (before (x, step)) <$> go k later rest
      case slot of
        SlotRuntime => next (Pass False rig (force dom)) hole sas
        SlotErased => do
          Just _ <- pure (universalArg (force dom)) | Nothing => pure Nothing
          case sas of
            Nothing => let v = Ref EmptyFC Bound (MN (known Kx) (cast k)) in next (Const v) v Nothing
            Just (SAStatic v :: rest) => next (Const v) v (Just rest)
            Just (SAErased :: rest) => next Erase hole (Just rest)
            _ => pure Nothing
        _ => pure Nothing

||| A reconstructed call takes its arity from the definition.
export covering
expandErasedStaticArgs : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                         {auto ls : Ref LSt LowerState} -> Name -> List StaticArg -> Core (Maybe Params)
expandErasedStaticArgs rawN sas = walkHeadPi (Just sas) rawN Nothing

||| The opened step has already consumed its own key, if it has one.
covering
extractErasedArgs : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                    {auto ls : Ref LSt LowerState} ->
                    Maybe (List StaticArg) -> Name -> List (Term vs) -> LocalEnv vs ->
                    Core (Maybe (List ErasedArg))
extractErasedArgs mSas fullN args lenv = do
  Just params <- walkHeadPi mSas fullN (Just (length args)) | Nothing => pure Nothing
  go params.steps args
  where
    go : List (Name, ParamStep) -> List (Term vs) -> Core (Maybe (List ErasedArg))
    go [] [] = pure (Just [])
    go ((_, step) :: fs) (a :: as) = case stepKey step of
      Nothing => go fs as
      Just sa => do
        ct <- normaliseHead (substStaticEnv lenv a)
        map (MkErasedArg ct (maybe (SAStatic ct) (const sa) mSas) ::) <$> go fs as
    go _ _ = pure Nothing

||| Structurally authenticate direct homogeneous `Builtin.Equal` or a sole-constructor
||| wrapper whose sole constructor binds an erased `Builtin.Equal` with the exact
||| same `(ty, lhs, rhs)` endpoints as the carrier's return indices.
covering
authenticateCarrier : {auto c : Ref Ctxt Defs} -> Name -> Term vs ->
                      Core (Either RewriteReject (Term vs, Term vs, Term vs))
authenticateCarrier rName rawRet = case unwindApp rawRet of
  (Ref _ _ tn, args) => toFullNames tn >>= \fullT => dispatchCarrier fullT args
  _ => pure (reject rName RjInvalidCarrier "return type is not an equality carrier")
  where
    checkWrapperCtor : Name -> ClosedTerm -> Core Bool
    checkWrapperCtor carrierTy ctorTy = do
      Bind _ _ (Pi _ r0 _ _) (Bind _ _ (Pi _ r1 _ _) (Bind _ _ (Pi _ r2 _ _) (Bind _ _ (Pi _ rEq _ eqDom) ret))) <- normaliseHead ctorTy
        | _ => pure False
      if not (isErased r0 && isErased r1 && isErased r2 && isErased rEq) then pure False else
        case (unwindApp eqDom, unwindApp ret) of
          ((Ref _ _ eh, eqArgs), (Ref _ _ rh, retArgs)) => do
            fullE <- toFullNames eh
            fullR <- toFullNames rh
            let sameRet = fullR == carrierTy && case retArgs of
                  [Local _ _ 3 _, Local _ _ 2 _, Local _ _ 1 _] => True; _ => False
                sameEq = case (fullE == NS builtinNS (knownUN KEqual), fullE == NS builtinNS (knownUN KHomoEq), eqArgs) of
                  (True, _, [Local _ _ 2 _, Local _ _ 2 _, Local _ _ 1 _, Local _ _ 0 _]) => True
                  (_, True, [Local _ _ 2 _, Local _ _ 1 _, Local _ _ 0 _]) => True
                  _ => False
            pure (sameRet && sameEq)
          _ => pure False

    dispatchCarrier : Name -> List (Term vs) -> Core (Either RewriteReject (Term vs, Term vs, Term vs))
    dispatchCarrier fullT args =
      if fullT == NS builtinNS (knownUN KEqual) then
        case args of
          [tyA, tyB, lhs, rhs] =>
            pure (if sameIndex Transporting tyA tyB then Right (tyA, lhs, rhs)
                  else reject rName RjInvalidCarrier "heterogeneous Equal endpoints")
          _ => pure (reject rName RjInvalidCarrier "malformed Equal arity")
      else if fullT == NS builtinNS (knownUN KHomoEq) then
        case args of
          [tyA, lhs, rhs] => pure (Right (tyA, lhs, rhs))
          _ => pure (reject rName RjInvalidCarrier "malformed (===) arity")
      else if fullT == NS builtinNS (knownUN KHeteroEq) then
        pure (reject rName RjInvalidCarrier "heterogeneous (~=~) is forbidden")
      else case args of
        [tyA, lhs, rhs] => do
          defs <- get Ctxt
          Just gd <- lookupCtxtExact fullT defs.gamma
            | Nothing => pure (reject rName RjInvalidCarrier "unknown carrier type")
          let TCon _ _ _ flags _ (Just [onlyCtor]) _ = gd.definition
            | _ => pure (reject rName RjInvalidCarrier "carrier must be a single-constructor type")
          False <- pure flags.external | True => pure (reject rName RjInvalidCarrier "external carrier")
          Just cdef <- lookupCtxtExact onlyCtor defs.gamma
            | Nothing => pure (reject rName RjInvalidCarrier "missing carrier constructor")
          DCon _ 4 _ <- pure cdef.definition | _ => pure (reject rName RjInvalidCarrier "malformed carrier constructor")
          okCtor <- checkWrapperCtor fullT cdef.type
          pure (if okCtor then Right (tyA, lhs, rhs)
                else reject rName RjInvalidCarrier "carrier constructor does not bind exact homogeneous Equal endpoints")
        _ => pure (reject rName RjInvalidCarrier "unsupported carrier shape")

data BinderDesc : Scoped where
  BoundArg : Nat -> RuleBinder q dom -> BinderDesc vs

ruleBinder : Name -> Nat -> (q : RigCount) -> (dom : Term vs) -> Either RewriteReject (RuleBinder q dom)
ruleBinder n i q t = case q of
  Rig0 => maybe (reject n (RjConditionalPremise i) "erased rule argument must range over Type") Right (universalArg t)
  Rig1 => runtime OnceArg
  RigW => runtime ManyArg
  where
    runtime : RuleBinder r t -> Either RewriteReject (RuleBinder r t)
    runtime arg = if firstOrder False t then Right arg else reject n (RjHigherOrderVar i) "non-first-order binder"

covering
parseTermFO : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
              {auto ls : Ref LSt LowerState} ->
              Name -> Subst BinderDesc vs [] -> Bool -> Term vs -> Core (Either RewriteReject FOPat)
parseTermFO rn env erased (Local _ _ i p) =
  let BoundArg k slot = Core.TT.Subst.Var.index env (MkVar p) in
  pure $ case (erased, slot) of
    (True, Universal) => Right (PVar k)
    (True, _) => reject rn (RjTypeSpecialized k) "runtime variable in erased slot"
    (False, Universal) => reject rn (RjErasedInRuntime k) "erased binder in runtime position"
    _ => Right (PVar k)
parseTermFO _ _ False (PrimVal _ c) = pure (Right (PConst c))
parseTermFO rName env inErased (As _ _ _ p) = parseTermFO rName env inErased p
parseTermFO rName _ True _ = pure (reject rName (RjTypeSpecialized 0) "specialized erased argument")
parseTermFO rName env False tm = case unwindApp tm of
  (Ref _ (DataCon _ _) cn, args) => toFullNames cn >>= \fullC => splitHead KCon fullC args
  (Ref _ Func fn, args)          => toFullNames fn >>= \fullF => splitHead KFun fullF args
  _ => pure (reject rName RjUnsupportedShape "non-first-order term in rule")
  where
    splitArgs : List Bool -> List (Term vs) -> Core (Either RewriteReject (List FOPat, List FOPat))
    splitArgs [] [] = pure (Right ([], []))
    splitArgs (isEr :: es) (a :: as) = do
      Right p <- parseTermFO rName env isEr a | Left err => pure (Left err)
      Right (erPs, rtPs) <- splitArgs es as | Left err => pure (Left err)
      pure (Right (if isEr then (p :: erPs, rtPs) else (erPs, p :: rtPs)))
    splitArgs _ _ = pure (reject rName RjUnsupportedShape "head application arity mismatch")

    splitHead : AppKind -> Name -> List (Term vs) -> Core (Either RewriteReject FOPat)
    splitHead kind fullN args = do
      Just params <- walkHeadPi Nothing fullN (Just (length args))
        | Nothing => pure (reject rName RjUnsupportedShape ("unable to classify first-order slots of " ++ show fullN))
      Right (erPs, rtPs) <- splitArgs (map (isJust . stepKey . snd) params.steps) args | Left err => pure (Left err)
      pure (Right (PApp kind fullN erPs rtPs))

covering
checkPureHeadClosure : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                       Name -> List Name -> Core (Either RewriteReject ())
checkPureHeadClosure rName starts = checkClosure rName starts $ \n, gd => do
  -- The totality audit cannot authorize deletion of a checked transfer.
  safe <- case gd.definition of
    Builtin pfn => pure (primIsPureTotal pfn && isTrustedTotal gd)
    PMDef {} => not <$> checksPayload n gd
    DCon {} => pure True
    TCon {} => pure True
    _ => pure False
  pure $ if safe && isNothing (classifyKnownFn n) then Right (map fst (refersTo gd))
         else reject rName (RjImpureHead n) ("impure or partial head " ++ show n)

-- A namespace can only rule a definition out, never grant authority.
-- Local rules require exact `PhysicalIdrSrc` module identity in `st.userMods`;
-- only compiler primitives and Builtin.Equal/Refl are allowed outside `owner`.
covering
checkLocalRewriteAuthority : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                             Name -> GlobalDef -> Name -> List Name -> Core (Either RewriteReject ())
checkLocalRewriteAuthority rName ruleDef lhsHead allHeads = do
  defs <- get Ctxt
  st <- get LSt
  Just owner <- pure (fcModuleIdent ruleDef.location)
    | Nothing => pure (reject rName (RjImportedAuthority rName) "missing rewrite rule source")
  let external = mapMaybe (\l => if isNothing l.localSource then Just l.ident else Nothing) defs.allImported
      local : Name -> GlobalDef -> Bool
      local n gd = fcModuleIdent gd.location == Just owner &&
                   not (any (\mi => isSuffixOf (unsafeUnfoldNamespace (miAsNamespace mi)) (nameNS n)) external)
      allowed : Name -> GlobalDef -> Bool
      allowed n gd = local n gd || case gd.definition of
        Builtin _ => True
        _ => fcModuleIdent gd.location == Just (nsAsModuleIdent builtinNS) && case gd.definition of
          TCon {} => n == NS builtinNS (knownUN KEqual)
          DCon {} => n == NS builtinNS (knownUN KRefl)
          PMDef {} => isAnyEqTyCon n
          _ => False
      step : Name -> GlobalDef -> Either RewriteReject (List Name)
      step n gd =
        if not (allowed n gd) then reject rName (RjImportedAuthority n) ("imported definition " ++ show n ++ " in rewrite closure")
        else case gd.definition of
          Builtin _ => Right []
          def => case signatureRefs gd of
            Nothing => reject rName RjUntrustedProof ("incomplete signature " ++ show n)
            Just ts => Right (map fst (refersTo gd) ++ ts ++ case def of TCon _ _ _ _ _ (Just cs) _ => cs; _ => [])
  if not (elem owner st.userMods && local rName ruleDef)
    then pure (reject rName (RjImportedAuthority rName) ("imported or non-local rewrite rule " ++ show rName))
    else do
      Just lhsDef <- lookupCtxtExact lhsHead defs.gamma
        | Nothing => pure (reject rName (RjImpureHead lhsHead) ("unknown LHS head " ++ show lhsHead))
      if nameNS rName /= nameNS lhsHead || not (local lhsHead lhsDef)
        then pure (reject rName (RjImportedAuthority lhsHead)
                     ("cross-module rewrite rule " ++ show rName ++ " over " ++ show lhsHead))
        else checkClosure rName (rName :: allHeads) (\n, gd => pure (step n gd))

-- A law's tree chooses where to split, never which inhabitants exist.
-- Give each binder a distinct neutral. Its position in the case tree is
-- indexed by that tree's scope, including the fields of earlier splits.
data LawSlot : Scoped where
  RigidAt : Int -> Maybe Name -> LawSlot vs

openSlots : (ns : Scope) -> Nat -> Term vs -> Subst LawSlot outer [] ->
            Maybe (Subst LawSlot (ns ++ outer) [], List ClosedTerm)
openSlots [] _ _ env = Just (env, [])
openSlots (_ :: ns) k (Bind fc _ (Pi _ q _ dom) sc) env = do
  (slots, args) <- openSlots ns (S k) sc env
  let owner = case getFn dom of
                Ref _ (TyCon _) n => toMaybe (not (isErased q)) n
                _ => Nothing
  pure (RigidAt (cast k) owner :: slots, Ref fc Bound (MN (known Kx) (cast k)) :: args)
openSlots _ _ _ _ = Nothing

-- Compare the programs, never the value of a proof. A claimed impossible
-- branch cannot close an equation. Even a default must cover every member
-- of the declared family that reaches it.
covering
agreeOn : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
          {0 t : Scoped} -> Subst LawSlot vs [] -> Nat -> ClosedTerm -> ClosedTerm ->
          CaseTree' t vs -> Core Bool
agreeOn env k lhs rhs tree = do
  defs <- get Ctxt
  let read : ClosedTerm -> Core ClosedTerm
      read tm = normaliseOpts ({ running := RunsSharedPrimitives } indexOpts) defs Env.empty tm >>= toFullNames
  False <- pure (sameIndex Transporting !(read lhs) !(read rhs)) | True => pure True
  Case i p _ alts <- pure tree | _ => pure False
  let RigidAt slot (Just family) = Core.TT.Subst.Var.index env (MkVar p) | _ => pure False
  Just (TCon _ _ _ flags _ (Just cs) _) <- lookupDefExact family defs.gamma | _ => pure False
  False <- pure (flags.external || isNil cs) | True => pure False
  names <- traverse toFullNames cs
  cover slot family (NameMap.fromList (map (\n => (n, ())) names)) alts
 where
  branch : Int -> ConstructorDecl -> List ClosedTerm -> Subst LawSlot ws [] -> CaseTree' t ws -> Core Bool
  branch slot decl fields inner sc =
    let con = foldl (App EmptyFC) (Ref EmptyFC (DataCon decl.ctorTag decl.ctorArity) decl.fullCtor) fields
        atSlot = mapBoundRefs (\fc, nm, j => if slot == j then con else Ref fc Bound (MN nm j))
    in agreeOn inner (k + decl.ctorArity) (atSlot lhs) (atSlot rhs) sc

  cover : Int -> Name -> NameMap () -> List (CaseAlt' t vs) -> Core Bool
  cover _ _ left [] = pure (NameMap.null left)
  cover slot family left (ConCase n tag args sc :: rest) = do
    Just decl <- constructorDecl n | Nothing => pure False
    Just () <- pure (NameMap.lookup decl.fullCtor left) | Nothing => pure False
    True <- pure (decl.resultFamily == Just family && tag == decl.ctorTag && length args == decl.ctorArity)
      | False => pure False
    Just (inner, fields) <- pure (openSlots args k decl.telescope env) | Nothing => pure False
    True <- branch slot decl fields inner sc | False => pure False
    cover slot family (NameMap.delete decl.fullCtor left) rest
  cover slot family left [DefaultCase sc] = allM one (NameMap.keys left)
    where
      one : Name -> Core Bool
      one n = do
        Just d <- constructorDecl n | Nothing => pure False
        True <- pure (d.resultFamily == Just family) | False => pure False
        Just (_, fields) <- pure (openSlots (replicate d.ctorArity n) k d.telescope env) | Nothing => pure False
        branch slot d fields env sc
  cover _ _ _ _ = pure False

covering
parseCandidateRule : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                     {auto ls : Ref LSt LowerState} ->
                     Name -> Core (Either RewriteReject AdmittedRule)
parseCandidateRule rawN = do
  fullN <- toFullNames rawN
  defs <- get Ctxt
  Just gd <- lookupCtxtExact fullN defs.gamma
    | Nothing => pure (reject fullN RjUnknownDecl "unknown rewrite declaration")
  let PMDef _ names body = gd.definition
    | _ => pure (reject fullN RjUntrustedProof "rewrite rule must be a total function definition")
  True <- isProofTermTrusted (Ref gd.location Func fullN)
    | False => pure (reject fullN RjUntrustedProof "untrusted proof closure")
  ty0 <- toFullNames gd.type
  ty <- case (ty0, fst (unwindApp ty0)) of
    (Bind _ _ (Pi {}) _, _) => pure ty0
    (_, Ref _ (TyCon _) _)  => pure ty0
    _                       => unfoldPiSpine Env.empty gd.type >>= toFullNames
  Just (slots, _) <- pure (openSlots names 0 ty []) | _ => pure (reject fullN RjUnsupportedShape "rule telescope mismatch")
  let row = replace {p = \xs => Subst LawSlot xs []} (appendNilRightNeutral names) slots
  peel fullN gd body row 0 [] [] ty
  where
    checkBinders : Name -> IntMap Nat -> IntMap Nat -> Subst BinderDesc vs [] -> Either RewriteReject (List Nat)
    checkBinders _ _ _ [] = Right []
    checkBinders rn lhs rhs (BoundArg i arg :: ds) = do
      dropped <- checkBinders rn lhs rhs ds
      let count : IntMap Nat -> Nat
          count m = fromMaybe 0 (IntMap.lookup (cast i) m)
      case (arg, count lhs, count rhs) of
        (Universal, 0, _) => reject rn (RjAbsentPremise i) "absent erased premise"
        (Universal, _, _) => Right dropped
        (_, 0, _) => reject rn (RjAbsentPremise i) "absent runtime binder"
        (_, 1, 1) => Right dropped
        (OnceArg, 1, n) => reject rn (RjLinearViolation i n) "quantity-1 binder not used exactly once in RHS"
        (_, 1, 0) => Right (i :: dropped)
        (_, 1, n) => reject rn (RjNonAffineRHS i n) "runtime binder duplicated in RHS"
        _ => reject rn (RjNonLinearLHS i) "non-linear LHS binder"

    peel : {0 vs, ns : Scope} -> Name -> GlobalDef -> Body ns -> Subst LawSlot ns [] ->
           Nat -> SubstEnv vs [] -> Subst BinderDesc vs [] -> Term vs -> Core (Either RewriteReject AdmittedRule)
    peel rn rDef body row k sub acc (Bind fc _ (Pi _ rig _ dom) sc) = do
      Right arg <- pure (ruleBinder rn k rig dom) | Left err => pure (Left err)
      peel rn rDef body row (S k) (Ref fc Bound (MN (known Kx) (cast k)) :: sub) (BoundArg k arg :: acc) sc
    peel rn rDef body row k sub acc retTy = do
      Right (_, lhsTm, rhsTm) <- authenticateCarrier rn retTy | Left err => pure (Left err)
      Right lhsPat <- parseTermFO rn acc False lhsTm | Left err => pure (Left err)
      Right rhsPat <- parseTermFO rn acc False rhsTm | Left err => pure (Left err)
      let PApp KFun lhsHead lhsEr lhsRt = lhsPat
        | _ => pure (reject rn RjUnsupportedShape "LHS root must be a function application")
      Right dropped <- pure (checkBinders rn (usesIn lhsPat) (usesIn rhsPat) acc)
        | Left err => pure (Left err)
      let lw = patWeight lhsPat
          rw = patWeight rhsPat
      if rw > lw
        then pure (reject rn (RjWorkExpansion lw rw) "RHS expands structural weight")
        else do
          let heads = patAllHeads lhsPat ++ patAllHeads rhsPat
          Right () <- checkLocalRewriteAuthority rn rDef lhsHead heads
            | Left err => pure (Left err)
          Right () <- checkPureHeadClosure rn heads
            | Left err => pure (Left err)
          True <- walkTree body (\_, tree => agreeOn row k (instantiateAll sub lhsTm) (instantiateAll sub rhsTm) tree)
            | False => pure (reject rn RjUntrustedProof "rewrite endpoints do not agree under exhaustive constructor reduction")
          pure (Right (MkAdmittedRule rn lhsHead lhsEr lhsRt rhsPat k dropped lw))

canonicalSortRules : List AdmittedRule -> List AdmittedRule
canonicalSortRules = sortBy (comparing (\r => (r.lhsHead, length r.lhsRt, r.ruleName)))

indexRulesByHead : List AdmittedRule -> NameMap (List AdmittedRule)
indexRulesByHead = foldr (\r, m => NameMap.insert r.lhsHead (r :: fromMaybe [] (NameMap.lookup r.lhsHead m)) m) NameMap.empty

collectRules : (a -> Core (Either RewriteReject b)) -> List a -> Core (Either RewriteReject (List b))
collectRules f = go []
  where
    go : List b -> List a -> Core (Either RewriteReject (List b))
    go acc [] = pure (Right (reverse acc))
    go acc (x :: xs) = do
      Right y <- f x | Left err => pure (Left err)
      go (y :: acc) xs

||| Full admission of a rule set directly from live `Core.Context.Defs`.
export covering
admitRuleSet : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
               {auto ls : Ref LSt LowerState} ->
               List Name -> Core (Either RewriteReject CheckedRuleSet)
admitRuleSet rawNames = do
  Right parsed <- collectRules parseCandidateRule rawNames | Left err => pure (Left err)
  let sorted = canonicalSortRules parsed
      precEdges = map (\r => (r.lhsHead, filter (/= r.lhsHead) (patFnHeads r.rhs))) sorted
  Right precReach <- pure (buildAcyclicReach precEdges) | Left err => pure (Left err)
  let Nothing = find (\r => not (lpoGT (precFromReach precReach) (ruleLhsPat r) r.rhs)) sorted
    | Just r => pure (reject r.ruleName RjNonDecreasing "rule does not strictly decrease under LPO")
  let byHead = indexRulesByHead sorted
  Right () <- checkDefsReentry byHead sorted | Left err => pure (Left err)
  Right () <- pure (checkPatternOverlaps unifyBudgetFor normBudgetFor (map toPatternRule sorted))
    | Left err => pure (Left err)
  let maxW = foldl (\a, r => max a r.lhsWeight) 0 sorted
  pure (Right (MkCheckedRuleSet sorted byHead (S (length sorted + maxW))))
  where
    checkDefsReentry : NameMap (List AdmittedRule) -> List AdmittedRule -> Core (Either RewriteReject ())
    checkDefsReentry _ [] = pure (Right ())
    checkDefsReentry heads (r :: rest) = do
      let step = \n, gd => case NameMap.lookup n heads of
                   Just _ => reject r.ruleName (RjReentryCycle n) ("re-entry cycle to " ++ show n)
                   Nothing => Right (map fst (refersTo gd))
      Right () <- checkClosure r.ruleName (filter (/= r.lhsHead) (patFnHeads r.rhs)) (\n, gd => pure (step n gd))
        | Left err => pure (Left err)
      checkDefsReentry heads rest

------------------------------------------------------------------------
-- 6. Single Application Kernel (Match, Orient, Instantiate, Normalize, Validate)
------------------------------------------------------------------------

record MatchEnv where
  constructor MkMatchEnv
  erasedSub : List (Nat, ErasedArg)
  rtSub     : List (Nat, (UOpId, Ty))

matchErasedArg : FOPat -> ErasedArg -> MatchEnv -> Maybe MatchEnv
matchErasedArg (PVar v) ea env = case lookup v env.erasedSub of
  Just prev =>
    if sameIndex Transporting prev.erTerm ea.erTerm && sameOperand prev.erStat ea.erStat
      then Just env else Nothing
  Nothing => Just ({ erasedSub $= ((v, ea) ::) } env)
  where
    sameOperand : StaticArg -> StaticArg -> Bool
    sameOperand SAErased SAErased = True
    sameOperand (SAStatic x) (SAStatic y) = sameIndex Transporting x y
    sameOperand _ _ = False
matchErasedArg _ _ _ = Nothing

matchErasedList : List FOPat -> List ErasedArg -> MatchEnv -> Maybe MatchEnv
matchErasedList [] [] env = Just env
matchErasedList (p :: ps) (ea :: eas) env = matchErasedArg p ea env >>= matchErasedList ps eas
matchErasedList _ _ _ = Nothing

mutual
  matchActivePat : (Ty -> Bool) -> FnBuilder -> ActiveValues -> FOPat -> UOpId -> MatchEnv -> Maybe MatchEnv
  matchActivePat admit b _ (PVar v) uid env = do
    ty <- tyOfNode b uid
    guard (admit ty)
    case lookup v env.rtSub of
      Just (prevU, prevTy) => if prevU == uid && prevTy == ty then Just env else Nothing
      Nothing              => Just ({ rtSub $= ((v, (uid, ty)) ::) } env)
  matchActivePat admit _ act (PConst c) uid env = do
    APConst c2 ty <- SortedMap.lookup uid act.producers | _ => Nothing
    guard (c == c2 && admit ty)
    Just env
  matchActivePat admit b act (PApp k nm es rs) uid env = do
    APApp k2 nm2 erArgs rUids ty <- SortedMap.lookup uid act.producers | _ => Nothing
    guard (k == k2 && nm == nm2 && admit ty)
    matchErasedList es erArgs env >>= matchActiveList admit b act rs rUids

  matchActiveList : (Ty -> Bool) -> FnBuilder -> ActiveValues -> List FOPat -> List UOpId -> MatchEnv -> Maybe MatchEnv
  matchActiveList _ _ _ [] [] env = Just env
  matchActiveList admit b act (p :: ps) (u :: us) env =
    matchActivePat admit b act p u env >>= matchActiveList admit b act ps us
  matchActiveList _ _ _ _ _ _ = Nothing

wrapOut : (pos : CallPos) -> (UOpId, FnBuilder) -> RewriteOut pos
wrapOut ExprPos r      = r
wrapOut TailPos (u, b) = (YieldValue u, b)

validateOut : (pos : CallPos) -> Ty -> RewriteOut pos -> Bool
validateOut ExprPos expTy (u, b) = tyOfNode b u == Just expTy
validateOut TailPos expTy (YieldValue u, b) = tyOfNode b u == Just expTy
validateOut TailPos expTy (TailTo fnInfo uids, b) =
  fnInfo.retTy == expTy
    && all (\(_, m) => m == Owned) fnInfo.paramTys
    && traverse (tyOfNode b) uids == Just (map fst fnInfo.paramTys)
validateOut TailPos _ _ = False

bumpStats : (pos : CallPos) -> Bool -> Nat -> RewriteStats -> RewriteStats
bumpStats pos reset steps st =
  { rwAttempts $= S
  , rwBoundaryResets $= (if reset then S else id)
  , rwMatches $= (if steps > 0 then S else id)
  , rwExprRewrites $= (case pos of ExprPos => if steps > 0 then S else id; TailPos => id)
  , rwTailRewrites $= (case pos of TailPos => if steps > 0 then S else id; ExprPos => id)
  , rwStepsNormalized $= (+ steps)
  } st

||| Single application kernel for both `ExprPos` and `TailPos`.
||| The sealed set already establishes orientation. Dominance, first-order
||| matching, RHS instantiation and credit checks depend on this call site.
export covering
applyRewriteKernel : (pos : CallPos) -> CheckedRuleSet -> RewriteHooks ->
                     ActiveValues -> RewriteSite -> FnBuilder -> RewriteStats ->
                     LowerM (RewriteStats, Maybe (RewriteOut pos, ActiveValues))
applyRewriteKernel pos rs hooks rawAct site b0 stats0 = do
  let (reset, act0) = syncActive False b0 rawAct
  if isNil rs.allRules || requiresPassage site.callee || not (all (isJust . tyOfNode b0) site.rtUids)
    then ok (bumpStats pos reset 0 stats0, Nothing)
    else do
      st <- get LSt
      let admit = isFirstOrderUOpTy {nextId = Just st.nextSum} st.sumInfos
      if not (admit site.expectedTy)
        then ok (bumpStats pos reset 0 stats0, Nothing)
        else bindL (stepSite pos rs.rewriteBudget admit site act0 b0) $ \case
            Nothing => ok (bumpStats pos reset 0 stats0, Nothing)
            Just (out, act1, steps) =>
              if validateOut pos site.expectedTy out
                then ok (bumpStats pos reset steps stats0, Just (out, act1))
                else ok (bumpStats pos reset 0 stats0, Nothing)
  where
    lookupErased : List (Nat, ErasedArg) -> FOPat -> Maybe ErasedArg
    lookupErased sub (PVar v) = lookup v sub
    lookupErased _ _ = Nothing

    mutual
      stepSite : (p : CallPos) -> Nat -> (Ty -> Bool) -> RewriteSite -> ActiveValues -> FnBuilder ->
                 Core (Either FrontErr (Maybe (RewriteOut p, ActiveValues, Nat)))
      stepSite _ Z _ _ _ _ = ok Nothing
      stepSite p (S rem) admit curSite act b =
        tryRules p rem admit curSite act b (fromMaybe [] (NameMap.lookup curSite.callee rs.byHead))

      tryRules : (p : CallPos) -> Nat -> (Ty -> Bool) -> RewriteSite -> ActiveValues -> FnBuilder ->
                 List AdmittedRule -> Core (Either FrontErr (Maybe (RewriteOut p, ActiveValues, Nat)))
      tryRules _ _ _ _ _ _ [] = ok Nothing
      tryRules p rem admit curSite act b (r :: rest) =
        case matchErasedList r.lhsErased curSite.erasedArgs (MkMatchEnv [] []) >>= \e1 =>
                  matchActiveList admit b act r.lhsRt curSite.rtUids e1 of
          Nothing => tryRules p rem admit curSite act b rest
          Just env =>
            bindL (emitRHS p rem admit curSite.siteFc env.erasedSub env.rtSub curSite.expectedTy r.rhs b act) $ \case
              Just (out, act1, subSteps) => ok (Just (out, act1, S subSteps))
              Nothing => tryRules p rem admit curSite act b rest

      emitArgs : Nat -> (Ty -> Bool) -> FC -> List (Nat, ErasedArg) -> List (Nat, (UOpId, Ty)) ->
                 List FOPat -> List Ty -> FnBuilder -> ActiveValues ->
                 Core (Either FrontErr (Maybe (List UOpId, FnBuilder, ActiveValues, Nat)))
      emitArgs _ _ _ _ _ [] [] b act = ok (Just ([], b, act, 0))
      emitArgs rem admit fc erSub rtSub (p :: ps) (t :: ts) b act =
        bindL (emitRHS ExprPos rem admit fc erSub rtSub t p b act) $ \case
          Nothing => ok Nothing
          Just ((u, b1), act1, s1) =>
            bindL (emitArgs rem admit fc erSub rtSub ps ts b1 act1) $ \case
              Nothing => ok Nothing
              Just (us, b2, act2, s2) => ok (Just (u :: us, b2, act2, s1 + s2))
      emitArgs _ _ _ _ _ _ _ _ _ = ok Nothing

      emitRHS : (p : CallPos) -> Nat -> (Ty -> Bool) -> FC -> List (Nat, ErasedArg) -> List (Nat, (UOpId, Ty)) ->
                Ty -> FOPat -> FnBuilder -> ActiveValues ->
                Core (Either FrontErr (Maybe (RewriteOut p, ActiveValues, Nat)))
      emitRHS p _ _ _ _ rtSub wantTy (PVar v) b act = case lookup v rtSub of
        Just (u, ty) =>
          if ty == wantTy && tyOfNode b u == Just wantTy
            then ok (Just (wrapOut p (u, b), act, 0))
            else ok Nothing
        Nothing => ok Nothing
      emitRHS p _ _ _ _ _ wantTy (PConst c) b act = case constToUOp c of
        Just cv =>
          if constTy cv == wantTy then
            let (u, b1) = emitConst cv b
            in ok (Just (wrapOut p (u, b1), recordConstVal b1 u c wantTy act, 0))
          else ok Nothing
        Nothing => ok Nothing
      emitRHS p rem admit fc erSub rtSub wantTy (PApp KCon cn es rsArgs) b act =
        case traverse (lookupErased erSub) es of
          Nothing => ok Nothing
          Just pairs =>
            bindL (hooks.resolveCtor fc cn wantTy) $ \case
              Nothing => ok Nothing
              Just ci =>
                bindL (emitArgs rem admit fc erSub rtSub rsArgs ci.fieldTys b act) $ \case
                  Nothing => ok Nothing
                  Just (fUids, b1, act1, sArg) =>
                    bindL (pure (emitCon (fcToLoc fc) ci fUids b1)) $ \(u, b2) =>
                      ok (Just (wrapOut p (u, b2), recordPureCon b2 u cn pairs fUids wantTy act1, sArg))
      emitRHS p rem admit fc erSub rtSub wantTy (PApp KFun fn es rsArgs) b act =
        case traverse (lookupErased erSub) es of
          Nothing => ok Nothing
          Just pairs =>
            bindL (hooks.resolveFn fc fn (map (.erStat) pairs)) $ \case
              Nothing => ok Nothing
              Just fnInfo =>
                if fnInfo.retTy /= wantTy || not (all (\(_, m) => m == Owned) fnInfo.paramTys)
                  then ok Nothing
                  else bindL (emitArgs rem admit fc erSub rtSub rsArgs (map fst fnInfo.paramTys) b act) $ \case
                    Nothing => ok Nothing
                    Just (aUids, b1, act1, sArg) =>
                      let nextSite = MkRewriteSite fc fn pairs aUids wantTy in
                      bindL (stepSite p rem admit nextSite act1 b1) $ \case
                        Just (out, act2, sNorm) => ok (Just (out, act2, sArg + sNorm))
                        Nothing => case p of
                          TailPos => ok (Just ((TailTo fnInfo aUids, b1), act1, sArg))
                          ExprPos => bindL (pure (emitCall (fcToLoc fc) fnInfo aUids b1)) $ \(u, b2) =>
                            ok (Just ((u, b2), recordPureCall b2 u fn pairs aUids wantTy act1, sArg))

||| Single callback entrypoint delegating directly to `applyRewriteKernel`.
export covering
tryCheckedRewrite : (pos : CallPos) -> CheckedRuleSet -> RewriteHooks ->
                    ActiveValues -> RewriteSite -> FnBuilder ->
                    LowerM (Maybe (RewriteOut pos, ActiveValues))
tryCheckedRewrite pos rs hooks act site b0 =
  map snd <$> applyRewriteKernel pos rs hooks act site b0 emptyRewriteStats

------------------------------------------------------------------------
-- 7. Live Compiler Session Bridge (Rule CLI & Thin Session Adapter)
------------------------------------------------------------------------

public export
data RW : Type where

export
record RewriteSession where
  constructor MkRewriteSession
  rwRules     : CheckedRuleSet
  rwPureHeads : NameMap ()
  rwActive    : ActiveValues
  rwStats     : RewriteStats

export
initRewriteSession : CheckedRuleSet -> RewriteSession
initRewriteSession rs =
  let heads = foldl (\m, r => foldl (\acc, h => NameMap.insert h () acc) m (patAllHeads (ruleLhsPat r)))
                    NameMap.empty rs.allRules
  in MkRewriteSession rs heads emptyActive emptyRewriteStats

export covering
resolveAndAdmitRules : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                       {auto ls : Ref LSt LowerState} ->
                       List String -> Core (Either RewriteReject CheckedRuleSet)
resolveAndAdmitRules rawSpecs = do
  Right nms <- collectRules resolveOne rawSpecs | Left err => pure (Left err)
  admitRuleSet nms
  where
    resolveOne : String -> Core (Either RewriteReject Name)
    resolveOne raw0 = do
      let raw = trim raw0
          (nsParts, leaf) = unsnoc (Data.String.split (== '.') raw)
      defs <- get Ctxt
      leafId <- intern leaf
      cand <- if isNil nsParts
                then pure (UN (Basic leafId))
                else (\ns => NS ns (UN (Basic leafId))) <$> mkNS nsParts
      hits <- lookupCtxtName cand defs.gamma
      case hits of
        [(nm, _, _)] => Right <$> toFullNames nm
        [] => pure (reject cand RjUnknownDecl ("unknown --rewrite-rule declaration: " ++ raw))
        _ => pure (reject cand RjUnknownDecl ("ambiguous --rewrite-rule declaration: " ++ raw))

export covering
runSessionRewrite : (pos : CallPos) -> {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                    {auto ls : Ref LSt LowerState} -> Ref RW RewriteSession -> RewriteHooks ->
                    FC -> Name -> List (Term vs) -> List StaticArg -> LocalEnv vs ->
                    List UOpId -> Ty -> FnBuilder -> Core (Either FrontErr (Maybe (RewriteOut pos)))
runSessionRewrite pos rw hooks fc fullN callArgs sArgs lenv rtUids expTy b0 = do
  sess <- get RW @{rw}
  if isNil sess.rwRules.allRules then ok Nothing else do
    Just erArgs <- case NameMap.lookup fullN sess.rwRules.byHead of
                     Nothing => pure Nothing
                     Just _ => extractErasedArgs (Just sArgs) fullN callArgs lenv
      | Nothing => let (reset, act0) = syncActive False b0 sess.rwActive
                       st1 = if reset then { rwBoundaryResets $= S } sess.rwStats else sess.rwStats
                   in put RW @{rw} ({ rwActive := stampScope b0 act0, rwStats := st1 } sess) >> ok Nothing
    let site = MkRewriteSite fc fullN erArgs rtUids expTy
    bindL (applyRewriteKernel pos sess.rwRules hooks sess.rwActive site b0 sess.rwStats) $ \(st1, res) => case res of
      Nothing => let (_, act0) = syncActive False b0 sess.rwActive
                 in put RW @{rw} ({ rwActive := stampScope b0 act0, rwStats := st1 } sess) >> ok Nothing
      Just (out, act1) => do
        let nextAct = case pos of ExprPos => act1; TailPos => emptyActive
        put RW @{rw} ({ rwActive := nextAct, rwStats := st1 } sess)
        ok (Just out)

export covering
recordSessionCall : Ref RW RewriteSession -> UOpId -> Name ->
                    List (Term vs) -> List StaticArg -> LocalEnv vs -> List UOpId -> Ty ->
                    FnBuilder -> LowerM ()
recordSessionCall rw uid fullN callArgs sArgs lenv rtUids retTy b = do
  sess <- get RW @{rw}
  when (isJust (NameMap.lookup fullN sess.rwPureHeads)) $ do
    Just erArgs <- extractErasedArgs (Just sArgs) fullN callArgs lenv
      | Nothing => put RW @{rw} ({ rwActive := emptyActive } sess)
    put RW @{rw} ({ rwActive := recordPureCall b uid fullN erArgs rtUids retTy sess.rwActive } sess)
  ok ()

export covering
recordSessionCon : Ref RW RewriteSession -> UOpId -> Name ->
                   List (Term vs) -> LocalEnv vs -> List UOpId -> Ty -> FnBuilder -> LowerM ()
recordSessionCon rw uid fullN args lenv rtUids retTy b = do
  sess <- get RW @{rw}
  when (isJust (NameMap.lookup fullN sess.rwPureHeads)) $ do
    Just erArgs <- extractErasedArgs Nothing fullN args lenv
      | Nothing => put RW @{rw} ({ rwActive := emptyActive } sess)
    put RW @{rw} ({ rwActive := recordPureCon b uid fullN erArgs rtUids retTy sess.rwActive } sess)
  ok ()

export
recordSessionConst : Ref RW RewriteSession -> UOpId -> Constant -> Ty -> FnBuilder -> LowerM ()
recordSessionConst rw uid c ty b = do
  sess <- get RW @{rw}
  unless (isNil sess.rwRules.allRules) $
    put RW @{rw} ({ rwActive := recordConstVal b uid c ty sess.rwActive } sess)
  ok ()
