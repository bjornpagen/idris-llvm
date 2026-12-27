-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Proof-checked, compiler-native local rewrites over real elaborated
||| declarations and region-local dominating UOp SSA values.
|||
||| The elaborated declaration supplies the equation. Its two computations
||| must also agree independently of the proof body.
module Front.Lower.CheckedRewrite

import Algebra
import Control.WellFounded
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
import Data.List.Elem
import Data.List.Quantifiers
import Data.List1
import Data.Maybe
import Data.String
import Decidable.Equality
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
  = BRegion | BGuard | BReset | BSuspension | BBorrow | BMemOrder | BEffect Effects

public export
Eq BoundaryKind where
  BRegion     == BRegion     = True
  BGuard      == BGuard      = True
  BReset      == BReset      = True
  BSuspension == BSuspension = True
  BBorrow     == BBorrow     = True
  BMemOrder   == BMemOrder   = True
  BEffect a   == BEffect b   = a == b
  _ == _ = False

||| Classify whether a UOp instruction crosses a rewrite boundary by reusing
||| UOp's authoritative intrinsic effect and ownership-operation model.
||| Pure memory-ordering invalidation is `BMemOrder`, distinct from `BEffect effIO`.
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
     else if opInvalidatesHeapReads (instructionOp ins) then Just BMemOrder
     else Nothing

||| Canonical law: every instruction whose op writes memory crosses a rewrite
||| boundary, derived directly from `UOp.Op.opWritesImpliesInvalidates`.
export
0 writeCrossesBoundary : (ins : Instruction) -> opWritesMemory (instructionOp ins) = True ->
                         isJust (boundaryOfInstr ins) = True
writeCrossesBoundary (InstGuard {})     _ = Refl
writeCrossesBoundary (InstReset {})     _ = Refl
writeCrossesBoundary (InstReuse {})     _ = Refl
writeCrossesBoundary (InstMemoDelay {}) _ = Refl
writeCrossesBoundary (InstMemoForce {}) _ = Refl
writeCrossesBoundary InstDup            _ = Refl
writeCrossesBoundary (InstDrop _)       _ = Refl
writeCrossesBoundary InstIsUnique       _ = Refl
writeCrossesBoundary (InstFrameOp _ _)  _ = Refl
writeCrossesBoundary (InstConst {})      p = absurd p
writeCrossesBoundary (InstAlu {})        p = absurd p
writeCrossesBoundary (InstCast {})       p = absurd p
writeCrossesBoundary (InstWhere)         p = absurd p
writeCrossesBoundary (InstTag)           p = absurd p
writeCrossesBoundary (InstField {})      p = absurd p
writeCrossesBoundary (InstCon {})        p = absurd p
writeCrossesBoundary (InstLoad)          p = absurd p
writeCrossesBoundary (InstStore)         _ = Refl
writeCrossesBoundary (InstExchange {})   _ = Refl
writeCrossesBoundary (InstAlloc {})      p = absurd p
writeCrossesBoundary (InstLambda {})     p = absurd p
writeCrossesBoundary (InstApply)         _ = Refl
writeCrossesBoundary (InstCall {})       _ = Refl
writeCrossesBoundary (InstTailCall {})   _ = Refl
writeCrossesBoundary (InstExtCall e) prf with (canEliminate (localEffects (InstExtCall e)))
  _ | False = Refl
  _ | True  = rewrite opWritesImpliesInvalidates (instructionOp (InstExtCall e)) prf in Refl
writeCrossesBoundary (InstReturn)        p = absurd p
writeCrossesBoundary (InstSwitch {})     p = absurd p
writeCrossesBoundary (InstCrash {})      p = absurd p
writeCrossesBoundary (InstArrayBuild {})  p = absurd p
writeCrossesBoundary (InstArrayUpdate {}) _ = Refl
writeCrossesBoundary (InstHole {})        _ = Refl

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

rejectKindKey : RejectKind -> (Nat, Nat, Nat, Maybe Name)
rejectKindKey RjUnknownDecl                = (0, 0, 0, Nothing)
rejectKindKey RjUntrustedProof             = (1, 0, 0, Nothing)
rejectKindKey RjInvalidCarrier             = (2, 0, 0, Nothing)
rejectKindKey (RjConditionalPremise a)     = (3, a, 0, Nothing)
rejectKindKey (RjAbsentPremise a)          = (4, a, 0, Nothing)
rejectKindKey (RjTypeSpecialized a)        = (5, a, 0, Nothing)
rejectKindKey (RjNonLinearLHS a)           = (6, a, 0, Nothing)
rejectKindKey (RjHigherOrderVar a)         = (7, a, 0, Nothing)
rejectKindKey (RjLinearViolation a c)      = (8, a, c, Nothing)
rejectKindKey (RjNonAffineRHS a c)         = (9, a, c, Nothing)
rejectKindKey (RjErasedInRuntime a)        = (10, a, 0, Nothing)
rejectKindKey RjUnsupportedShape           = (11, 0, 0, Nothing)
rejectKindKey (RjImpureHead a)             = (12, 0, 0, Just a)
rejectKindKey (RjReachabilityIncomplete a) = (13, 0, 0, Just a)
rejectKindKey (RjPrecedenceCycle a)        = (14, 0, 0, Just a)
rejectKindKey RjNonDecreasing              = (15, 0, 0, Nothing)
rejectKindKey (RjWorkExpansion a c)        = (16, a, c, Nothing)
rejectKindKey (RjReentryCycle a)           = (17, 0, 0, Just a)
rejectKindKey (RjUnjoinableOverlap a)      = (18, 0, 0, Just a)
rejectKindKey (RjOverlapUnknown a)         = (19, 0, 0, Just a)
rejectKindKey (RjImportedAuthority a)      = (20, 0, 0, Just a)

public export
Eq RejectKind where
  a == b = rejectKindKey a == rejectKindKey b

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

foldZip : (a -> b -> s -> Maybe s) -> List a -> List b -> s -> Maybe s
foldZip _ [] [] s = Just s
foldZip f (x :: xs) (y :: ys) s = f x y s >>= foldZip f xs ys
foldZip _ _ _ _ = Nothing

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

||| One verified strict precedence edge holding its erased rank inequality
||| constructed once when closing the acyclic precedence graph.
public export
record PrecEdge where
  constructor MkPrecEdge
  edgeFromRk : Nat
  edgeToRk   : Nat
  0 edgeLT   : LT edgeToRk edgeFromRk

||| Single authoritative precedence order producer for LPO comparisons and
||| normalization. Ranks are computed once in O(|V|) from successor counts
||| and every strict edge stores its precomputed erased `LT` witness.
export
record PrecOrder where
  constructor MkPrecOrder
  ordReach : NameMap (NameMap ())
  ordRanks : NameMap Nat
  ordEdges : NameMap (NameMap PrecEdge)

public export
emptyPrecOrder : PrecOrder
emptyPrecOrder = MkPrecOrder NameMap.empty NameMap.empty NameMap.empty

public export
ordRank : PrecOrder -> Name -> Nat
ordRank ord n = fromMaybe 0 (NameMap.lookup n ord.ordRanks)

||| O(|V|) topological ranks from an already transitively closed acyclic
||| reachability map: `rank(n) = |succ(n)|`.
computeHeadRanks : NameMap (NameMap ()) -> NameMap Nat
computeHeadRanks reach =
  NameMap.fromList (map (\(n, rs) => (n, length (NameMap.keys rs))) (NameMap.toList reach))

||| Build the single `PrecOrder` once when closing an acyclic reachability map.
||| Rejects any self-edge or edge whose precomputed ranks fail strict descent.
export
buildPrecOrder : NameMap (NameMap ()) -> Maybe PrecOrder
buildPrecOrder reach =
  let ranks = computeHeadRanks reach
      rk : Name -> Nat
      rk n = fromMaybe 0 (NameMap.lookup n ranks)
      mkSuccs : Name -> List Name -> Maybe (NameMap PrecEdge)
      mkSuccs _ [] = Just NameMap.empty
      mkSuccs f (g :: gs) =
        if f == g then Nothing
        else case isLT (rk g) (rk f) of
          Yes lt => NameMap.insert g (MkPrecEdge (rk f) (rk g) lt) <$> mkSuccs f gs
          No _   => Nothing
      go : List (Name, NameMap ()) -> Maybe (NameMap (NameMap PrecEdge))
      go [] = Just NameMap.empty
      go ((f, succs) :: rest) = do
        es <- mkSuccs f (NameMap.keys succs)
        m  <- go rest
        Just (NameMap.insert f es m)
  in MkPrecOrder reach ranks <$> go (NameMap.toList reach)

||| Only oriented, non-overlapping or joinable equations reach a call site.
export
record CheckedRuleSet where
  constructor MkCheckedRuleSet
  allRules  : List AdmittedRule
  byHead    : NameMap (List AdmittedRule)
  precOrder : PrecOrder

public export
emptyRuleSet : CheckedRuleSet
emptyRuleSet = MkCheckedRuleSet [] NameMap.empty emptyPrecOrder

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
  actScope  : Maybe (FnId, RegionId, Nat, Maybe UOpId)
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
stampScope b =
  let sr = builderStepsRev b
  in { actScope := Just (builderFn b, builderRegionId b, length sr, head' sr) }

||| Synchronize dominating scope and step frontier against `FnBuilder` in O(1).
export
syncActive : Bool -> FnBuilder -> ActiveValues -> (Bool, ActiveValues)
syncActive afterStmt b act = case act.actScope of
  Nothing => (False, act)
  Just (fn, rgn, len, top) =>
    let cur = if afterStmt then drop 1 (builderStepsRev b) else builderStepsRev b
    in if fn == builderFn b && rgn == builderRegionId b && length cur == len && head' cur == top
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

headRk : (Name -> Nat) -> AppKind -> Name -> Nat
headRk _ KCon _ = 0
headRk r KFun f = S (r f)

||| Rank-projected term strictly for the erased LPO accessibility proof.
||| Never used to decide pattern equality, precedence, or applicability.
public export
data NatPat : Type where
  NPVar   : Nat -> NatPat
  NPConst : NatPat
  NPApp   : AppKind -> (rk : Nat) -> (args : List NatPat) -> NatPat

mutual
  public export
  toNatPat : (Name -> Nat) -> FOPat -> NatPat
  toNatPat _ (PVar i)          = NPVar i
  toNatPat _ (PConst _)        = NPConst
  toNatPat r (PApp k f _ args) = NPApp k (headRk r k f) (toNatPatList r args)

  public export
  toNatPatList : (Name -> Nat) -> List FOPat -> List NatPat
  toNatPatList _ [] = []
  toNatPatList r (p :: ps) = toNatPat r p :: toNatPatList r ps

0 toNatPatListLen : (r : Name -> Nat) -> (xs : List FOPat) -> length (toNatPatList r xs) = length xs
toNatPatListLen _ [] = Refl
toNatPatListLen r (_ :: xs) = cong S (toNatPatListLen r xs)

decEqAppKind : (a, b : AppKind) -> Dec (a = b)
decEqAppKind KCon KCon = Yes Refl
decEqAppKind KFun KFun = Yes Refl
decEqAppKind KCon KFun = No (\Refl impossible)
decEqAppKind KFun KCon = No (\Refl impossible)

mutual
  ||| Propositional Lexicographic Path Order mirroring fixed-arity `decideLpoDAG`.
  public export
  data LpoLT : NatPat -> NatPat -> Type where
    LpoSubEq  : Elem t ss -> LpoLT t (NPApp k rk ss)
    LpoSubLT  : Elem si ss -> LpoLT t si -> LpoLT t (NPApp k rk ss)
    LpoConst  : LpoLT NPConst (NPApp k rk ss)
    LpoSame   : length ss = length ts ->
                LexLpoLT ts ss ->
                AllLpoLT ts (NPApp k rk ss) ->
                LpoLT (NPApp k rk ts) (NPApp k rk ss)
    LpoRank   : LT r2 r1 ->
                AllLpoLT ts (NPApp k1 r1 ss) ->
                LpoLT (NPApp k2 r2 ts) (NPApp k1 r1 ss)

  public export
  data LexLpoLT : List NatPat -> List NatPat -> Type where
    LexHead : LpoLT t s -> LexLpoLT (t :: ts) (s :: ss)
    LexTail : LexLpoLT ts ss -> LexLpoLT (s :: ts) (s :: ss)

  public export
  data AllLpoLT : List NatPat -> NatPat -> Type where
    AllNil  : AllLpoLT [] s
    AllCons : LpoLT t s -> AllLpoLT ts s -> AllLpoLT (t :: ts) s

||| Result of the memoized shared-DAG LPO authority: carries the erased
||| `LpoLT` termination witness on success, zero runtime proof trees.
public export
data DecLpo : (0 t, s : NatPat) -> Type where
  IsLpo  : (0 lt : LpoLT t s) -> DecLpo t s
  NotLpo : DecLpo t s

data LpoOpt : (0 p : Type) -> Type where
  YesLpo : (0 _ : p) -> LpoOpt p
  NoLpo  : LpoOpt p

0 SubWitness : NatPat -> List NatPat -> Type
SubWitness t xs = Either (Elem t xs) (si : NatPat ** (Elem si xs, LpoLT t si))

0 subToLpo : {0 k : AppKind} -> {0 rk : Nat} -> SubWitness t xs -> LpoLT t (NPApp k rk xs)
subToLpo (Left el) = LpoSubEq el
subToLpo (Right (_ ** (el, sub))) = LpoSubLT el sub

0 subCons : {0 x : NatPat} -> SubWitness t xs -> SubWitness t (x :: xs)
subCons (Left el) = Left (There el)
subCons (Right (si ** (el, sub))) = Right (si ** (There el, sub))

lookupPrecEdge : (ord : PrecOrder) -> (f, g : Name) ->
                 LpoOpt (LT (ordRank ord g) (ordRank ord f))
lookupPrecEdge ord f g =
  if f == g then NoLpo
  else case NameMap.lookup f ord.ordEdges >>= NameMap.lookup g of
    Nothing => NoLpo
    Just (MkPrecEdge rf rg lt) =>
      case (decEq rf (ordRank ord f), decEq rg (ordRank ord g)) of
        (Yes eqF, Yes eqG) => YesLpo (rewrite sym eqF in rewrite sym eqG in lt)
        _ => NoLpo

------------------------------------------------------------------------
-- 4a. Transparent O(log n) BitTrie & Shared-DAG Memoized LPO Decision
------------------------------------------------------------------------

data Bit = O | I

bitVal : List Bit -> Nat
bitVal []        = 0
bitVal (O :: bs) = bitVal bs + bitVal bs
bitVal (I :: bs) = S (bitVal bs + bitVal bs)

incBits : List Bit -> List Bit
incBits []        = [I]
incBits (O :: bs) = I :: bs
incBits (I :: bs) = O :: incBits bs

0 bitValInc : (bs : List Bit) -> bitVal (incBits bs) = S (bitVal bs)
bitValInc []        = Refl
bitValInc (O :: bs) = Refl
bitValInc (I :: bs) =
  rewrite bitValInc bs in
  rewrite plusSuccRightSucc (bitVal bs) (bitVal bs) in Refl

natBits : Nat -> List Bit
natBits Z     = []
natBits (S k) = incBits (natBits k)

0 bitValNat : (n : Nat) -> bitVal (natBits n) = n
bitValNat Z     = Refl
bitValNat (S k) = rewrite bitValInc (natBits k) in cong S (bitValNat k)

0 natBitsInj : (a, b : Nat) -> natBits a = natBits b -> a = b
natBitsInj a b eq =
  rewrite sym (bitValNat a) in
  rewrite sym (bitValNat b) in
  cong bitVal eq

data BitTrie : Type -> Type where
  BTLeaf : BitTrie a
  BTNode : Maybe a -> BitTrie a -> BitTrie a -> BitTrie a

btLookup : List Bit -> BitTrie a -> Maybe a
btLookup _         BTLeaf           = Nothing
btLookup []        (BTNode v _ _)   = v
btLookup (O :: bs) (BTNode _ l _)   = btLookup bs l
btLookup (I :: bs) (BTNode _ _ r)   = btLookup bs r

btInsert : List Bit -> a -> BitTrie a -> BitTrie a
btInsert []        v BTLeaf           = BTNode (Just v) BTLeaf BTLeaf
btInsert []        v (BTNode _ l r)   = BTNode (Just v) l r
btInsert (O :: bs) v BTLeaf           = BTNode Nothing (btInsert bs v BTLeaf) BTLeaf
btInsert (O :: bs) v (BTNode x l r)   = BTNode x (btInsert bs v l) r
btInsert (I :: bs) v BTLeaf           = BTNode Nothing BTLeaf (btInsert bs v BTLeaf)
btInsert (I :: bs) v (BTNode x l r)   = BTNode x l (btInsert bs v r)

0 btLookupSame : (bs : List Bit) -> (v : a) -> (t : BitTrie a) ->
                 btLookup bs (btInsert bs v t) = Just v
btLookupSame []        _ BTLeaf         = Refl
btLookupSame []        _ (BTNode _ _ _) = Refl
btLookupSame (O :: bs) v BTLeaf         = btLookupSame bs v BTLeaf
btLookupSame (O :: bs) v (BTNode _ l _) = btLookupSame bs v l
btLookupSame (I :: bs) v BTLeaf         = btLookupSame bs v BTLeaf
btLookupSame (I :: bs) v (BTNode _ _ r) = btLookupSame bs v r

0 btLookupDiff : (k1, k2 : List Bit) -> Not (k1 = k2) -> (v : a) -> (t : BitTrie a) ->
                 btLookup k2 (btInsert k1 v t) = btLookup k2 t
btLookupDiff []        []        neq _ _              = absurd (neq Refl)
btLookupDiff (O :: a)  (O :: b)  neq v BTLeaf         = btLookupDiff a b (\e => neq (cong (O ::) e)) v BTLeaf
btLookupDiff (O :: a)  (O :: b)  neq v (BTNode _ l _) = btLookupDiff a b (\e => neq (cong (O ::) e)) v l
btLookupDiff (I :: a)  (I :: b)  neq v BTLeaf         = btLookupDiff a b (\e => neq (cong (I ::) e)) v BTLeaf
btLookupDiff (I :: a)  (I :: b)  neq v (BTNode _ _ r) = btLookupDiff a b (\e => neq (cong (I ::) e)) v r
btLookupDiff []        (_ :: _)  _   _ BTLeaf         = Refl
btLookupDiff []        (O :: _)  _   _ (BTNode _ _ _) = Refl
btLookupDiff []        (I :: _)  _   _ (BTNode _ _ _) = Refl
btLookupDiff (O :: _)  []        _   _ BTLeaf         = Refl
btLookupDiff (I :: _)  []        _   _ BTLeaf         = Refl
btLookupDiff (O :: _)  []        _   _ (BTNode _ _ _) = Refl
btLookupDiff (I :: _)  []        _   _ (BTNode _ _ _) = Refl
btLookupDiff (O :: _)  (I :: _)  _   _ BTLeaf         = Refl
btLookupDiff (I :: _)  (O :: _)  _   _ BTLeaf         = Refl
btLookupDiff (O :: _)  (I :: _)  _   _ (BTNode _ _ _) = Refl
btLookupDiff (I :: _)  (O :: _)  _   _ (BTNode _ _ _) = Refl

-- O(log N) cached bit-path reference so comparisons never call `natBits i`.
public export
record NodeRef where
  constructor MkNodeRef
  nrId   : Nat
  nrBits : List Bit
  0 nrEq : nrBits = natBits nrId

public export
record DAGChild (nid : Nat) where
  constructor MkDAGChild
  chRef  : NodeRef
  0 chLT : LT chRef.nrId nid

public export
data DAGNode : (nid : Nat) -> Type where
  DNVar   : (v : Nat) -> DAGNode nid
  DNConst : (c : Constant) -> DAGNode nid
  DNApp   : (k : AppKind) -> (nm : Name) -> (es : List Nat) ->
            (rs : List (DAGChild nid)) -> DAGNode nid

public export
data NodeKey
  = NKVar Nat
  | NKConst Constant
  | NKApp AppKind Name (List Nat) (List Nat)

appKindTag : AppKind -> Nat
appKindTag KFun = 0
appKindTag KCon = 1

public export
Eq NodeKey where
  NKVar a == NKVar b = a == b
  NKConst a == NKConst b = a == b
  NKApp k1 n1 e1 r1 == NKApp k2 n2 e2 r2 = k1 == k2 && n1 == n2 && e1 == e2 && r1 == r2
  _ == _ = False

public export
Ord NodeKey where
  compare (NKVar a) (NKVar b) = compare a b
  compare (NKVar _) _         = LT
  compare _         (NKVar _) = GT
  compare (NKConst a) (NKConst b) = compare a b
  compare (NKConst _) _           = LT
  compare _           (NKConst _) = GT
  compare (NKApp k1 n1 e1 r1) (NKApp k2 n2 e2 r2) =
    case compare (appKindTag k1) (appKindTag k2) of
      EQ => case compare n1 n2 of
        EQ => case compare e1 e2 of
          EQ => compare r1 r2
          o  => o
        o => o
      o => o

reflexiveConst : Constant -> Bool
reflexiveConst c = c == c

dagNodeKey : DAGNode nid -> Maybe NodeKey
dagNodeKey (DNVar v)         = Just (NKVar v)
dagNodeKey (DNConst c)       = if reflexiveConst c then Just (NKConst c) else Nothing
dagNodeKey (DNApp k nm es rs) = Just (NKApp k nm es (map (\ch => ch.chRef.nrId) rs))

public export
0 DAGTable : Type
DAGTable = BitTrie (n : Nat ** DAGNode n)

0 lteReflNat : {0 n : Nat} -> LTE n n
lteReflNat {n = Z}   = LTEZero
lteReflNat {n = S _} = LTESucc lteReflNat

0 lteTransNat : {0 a, b, c : Nat} -> LTE a b -> LTE b c -> LTE a c
lteTransNat LTEZero     _           = LTEZero
lteTransNat (LTESucc x) (LTESucc y) = LTESucc (lteTransNat x y)

0 ltNotSelf : {0 x : Nat} -> LT x x -> Void
ltNotSelf (LTESucc k) = ltNotSelf k

0 ltTrans : {0 a, b, c : Nat} -> LT a b -> LT b c -> LT a c
ltTrans ab bc = lteTransNat ab (lteSuccLeft bc)

0 ltPlusLeft : {0 si, i, j : Nat} -> LT si i -> LT (si + j) (i + j)
ltPlusLeft lt = plusLteMonotone lt lteReflNat

0 ltPlusRight : {0 i, tj, j : Nat} -> LT tj j -> LT (i + tj) (i + j)
ltPlusRight {i} {tj} tjLt = rewrite plusSuccRightSucc i tj in plusLteMonotone lteReflNat tjLt

0 ltPlusBoth : {0 si, i, tj, j : Nat} -> LT si i -> LT tj j -> LT (si + tj) (i + j)
ltPlusBoth siLt tjLt = lteTransNat (ltPlusLeft siLt) (lteSuccLeft (ltPlusRight tjLt))

mutual
  0 evalDAGNode : PrecOrder -> DAGTable -> (c : Nat) -> ((y : Nat) -> LT y c -> Accessible LT y) ->
                  DAGNode c -> NatPat
  evalDAGNode _ _   _ _   (DNVar v)         = NPVar v
  evalDAGNode _ _   _ _   (DNConst _)       = NPConst
  evalDAGNode o tbl c rec (DNApp k nm _ rs) = NPApp k (headRk (ordRank o) k nm) (dagPatKids o tbl c rec rs)

  0 evalDAGDec : PrecOrder -> DAGTable -> (c : Nat) -> ((y : Nat) -> LT y c -> Accessible LT y) ->
                 (n : Nat) -> DAGNode n -> Dec (n = c) -> NatPat
  evalDAGDec _ _   _ _   _ _  (No _)   = NPVar 0
  evalDAGDec o tbl c rec _ nd (Yes eq) = evalDAGNode o tbl c rec (replace {p = DAGNode} eq nd)

  0 evalDAGLookup : PrecOrder -> DAGTable -> (c : Nat) -> ((y : Nat) -> LT y c -> Accessible LT y) ->
                    Maybe (n : Nat ** DAGNode n) -> NatPat
  evalDAGLookup _ _   _ _   Nothing           = NPVar 0
  evalDAGLookup o tbl c rec (Just (n ** nd))  = evalDAGDec o tbl c rec n nd (decEq n c)

  0 dagPatAcc : PrecOrder -> DAGTable -> (i : Nat) -> Accessible LT i -> NatPat
  dagPatAcc ord tbl i (Access rec) = evalDAGLookup ord tbl i rec (btLookup (natBits i) tbl)

  0 dagPatKids : PrecOrder -> DAGTable -> (i : Nat) ->
                 ((y : Nat) -> LT y i -> Accessible LT y) ->
                 List (DAGChild i) -> List NatPat
  dagPatKids _   _   _ _   [] = []
  dagPatKids ord tbl i rec (MkDAGChild ch lt :: rest) =
    dagPatAcc ord tbl ch.nrId (rec ch.nrId lt) :: dagPatKids ord tbl i rec rest

mutual
  0 dagPatAccIrrel : (ord : PrecOrder) -> (tbl : DAGTable) -> (i : Nat) ->
                     (a1, a2 : Accessible LT i) ->
                     dagPatAcc ord tbl i a1 = dagPatAcc ord tbl i a2
  dagPatAccIrrel ord tbl i (Access r1) (Access r2) with (btLookup (natBits i) tbl)
    _ | Nothing = Refl
    _ | Just (n ** nd) with (decEq n i)
      _ | No _ = Refl
      _ | Yes eq with (replace {p = DAGNode} eq nd)
        _ | DNVar _         = Refl
        _ | DNConst _       = Refl
        _ | DNApp k nm _ rs = cong (NPApp k (headRk (ordRank ord) k nm)) (dagPatKidsIrrel ord tbl i r1 r2 rs)

  0 dagPatKidsIrrel : (ord : PrecOrder) -> (tbl : DAGTable) -> (i : Nat) ->
                      (r1, r2 : (y : Nat) -> LT y i -> Accessible LT y) ->
                      (rs : List (DAGChild i)) ->
                      dagPatKids ord tbl i r1 rs = dagPatKids ord tbl i r2 rs
  dagPatKidsIrrel _   _   _ _  _  [] = Refl
  dagPatKidsIrrel ord tbl i r1 r2 (MkDAGChild ch lt :: rest) =
    cong2 (::) (dagPatAccIrrel ord tbl ch.nrId (r1 ch.nrId lt) (r2 ch.nrId lt))
               (dagPatKidsIrrel ord tbl i r1 r2 rest)

0 dagPat : PrecOrder -> DAGTable -> Nat -> NatPat
dagPat ord tbl i = dagPatAcc ord tbl i (sizeAccessible i)

0 dagNodeDenote : PrecOrder -> DAGTable -> (n : Nat) -> DAGNode n -> NatPat
dagNodeDenote _   _   _ (DNVar v)         = NPVar v
dagNodeDenote _   _   _ (DNConst _)       = NPConst
dagNodeDenote ord tbl _ (DNApp k nm _ rs) = NPApp k (headRk (ordRank ord) k nm) (map (\ch => dagPat ord tbl ch.chRef.nrId) rs)

0 dagPatKidsMap : (ord : PrecOrder) -> (tbl : DAGTable) -> (i : Nat) ->
                  (rec : (y : Nat) -> LT y i -> Accessible LT y) ->
                  (rs : List (DAGChild i)) ->
                  dagPatKids ord tbl i rec rs = map (\ch => dagPat ord tbl ch.chRef.nrId) rs
dagPatKidsMap _   _   _ _   [] = Refl
dagPatKidsMap ord tbl i rec (MkDAGChild ch lt :: rest) =
  cong2 (::) (dagPatAccIrrel ord tbl ch.nrId (rec ch.nrId lt) (sizeAccessible ch.nrId))
             (dagPatKidsMap ord tbl i rec rest)

0 dagPatAt : (ord : PrecOrder) -> (tbl : DAGTable) -> (i : Nat) ->
             (nd : DAGNode i) -> btLookup (natBits i) tbl = Just (i ** nd) ->
             dagPat ord tbl i = dagNodeDenote ord tbl i nd
dagPatAt ord tbl i nd eq with (sizeAccessible i)
  _ | Access rec =
    rewrite eq in
    rewrite decEqSelfIsYes {x = i} in
    case nd of
      DNVar _         => Refl
      DNConst _       => Refl
      DNApp k nm _ rs => cong (NPApp k (headRk (ordRank ord) k nm)) (dagPatKidsMap ord tbl i rec rs)

0 dagPatInsertBelowAcc : (o : PrecOrder) -> (t : DAGTable) -> (nid : Nat) -> (nd : DAGNode nid) ->
                         (c : Nat) -> (acc : Accessible LT c) -> LT c nid ->
                         dagPatAcc o (btInsert (natBits nid) (nid ** nd) t) c acc = dagPatAcc o t c acc
dagPatInsertBelowAcc o t nid nd c (Access rec) cLT =
  let neqBits : Not (natBits nid = natBits c)
      neqBits eq = ltNotSelf (replace {p = \x => LT x nid} (sym (natBitsInj nid c eq)) cLT)
  in rewrite btLookupDiff (natBits nid) (natBits c) neqBits (nid ** nd) t in
     goTbl (btLookup (natBits c) t)
  where
    goKids : (xs : List (DAGChild c)) ->
             dagPatKids o (btInsert (natBits nid) (nid ** nd) t) c rec xs =
             dagPatKids o t c rec xs
    goKids [] = Refl
    goKids (MkDAGChild ch chLT :: rest) =
      cong2 (::) (dagPatInsertBelowAcc o t nid nd ch.nrId (rec ch.nrId chLT) (ltTrans chLT cLT))
                 (goKids rest)

    goNode : (nd0 : DAGNode c) ->
             evalDAGNode o (btInsert (natBits nid) (nid ** nd) t) c rec nd0 = evalDAGNode o t c rec nd0
    goNode (DNVar _)         = Refl
    goNode (DNConst _)       = Refl
    goNode (DNApp k nm _ rs) = cong (NPApp k (headRk (ordRank o) k nm)) (goKids rs)

    goDec : (n : Nat) -> (cNd : DAGNode n) -> (d : Dec (n = c)) ->
            evalDAGDec o (btInsert (natBits nid) (nid ** nd) t) c rec n cNd d = evalDAGDec o t c rec n cNd d
    goDec _ _   (No _)   = Refl
    goDec _ cNd (Yes eq) = goNode (replace {p = DAGNode} eq cNd)

    goTbl : (res : Maybe (n : Nat ** DAGNode n)) ->
            evalDAGLookup o (btInsert (natBits nid) (nid ** nd) t) c rec res = evalDAGLookup o t c rec res
    goTbl Nothing           = Refl
    goTbl (Just (n ** cNd)) = goDec n cNd (decEq n c)

0 dagPatInsertBelow : (ord : PrecOrder) -> (tbl : DAGTable) -> (nid : Nat) -> (nd : DAGNode nid) ->
                      (c : Nat) -> LT c nid ->
                      dagPat ord (btInsert (natBits nid) (nid ** nd) tbl) c = dagPat ord tbl c
dagPatInsertBelow ord tbl nid nd c lt = dagPatInsertBelowAcc ord tbl nid nd c (sizeAccessible c) lt

-- Single O(log N) DAG node lookup returning both the node at `r.nrId` and the
-- erased denotation equation via `with ... proof` (zero `natBits`, zero unifier spin).
record LookupHit (ord : PrecOrder) (tbl : DAGTable) (r : NodeRef) where
  constructor MkLookupHit
  hitNode  : DAGNode r.nrId
  0 hitEq  : dagPat ord tbl r.nrId = dagNodeDenote ord tbl r.nrId hitNode

lookupDAG : (ord : PrecOrder) -> (tbl : DAGTable) -> (r : NodeRef) -> Maybe (LookupHit ord tbl r)
lookupDAG ord tbl r with (btLookup r.nrBits tbl) proof hit
  _ | Nothing = Nothing
  _ | Just (n ** nd) with (decEq n r.nrId)
    _ | No _ = Nothing
    _ | Yes eq =
      let nd' : DAGNode r.nrId
          nd' = replace {p = DAGNode} eq nd
          0 atEq : (btLookup (natBits r.nrId) tbl = Just (r.nrId ** nd'))
          atEq = rewrite sym r.nrEq in trans hit (case eq of Refl => Refl)
      in Just (MkLookupHit nd' (dagPatAt ord tbl r.nrId nd' atEq))

public export
record LpoDAG where
  constructor MkLpoDAG
  nextId   : Nat
  nextBits : List Bit
  0 nbEq   : nextBits = natBits nextId
  tbl      : DAGTable
  dedup    : SortedMap NodeKey (List NodeRef)

public export
emptyLpoDAG : LpoDAG
emptyLpoDAG = MkLpoDAG 0 [] Refl BTLeaf SortedMap.empty

data DupCheck : (0 o : PrecOrder) -> (0 t : DAGTable) -> (0 lim : Nat) -> (0 deId : Nat) -> (0 want : NatPat) -> Type where
  DupHit  : (0 lt : LT deId lim) -> (0 eq : dagPat o t deId = want) -> DupCheck o t lim deId want
  DupMiss : DupCheck o t lim deId want

decEqDAGChildren : (ord : PrecOrder) -> (tbl : DAGTable) ->
                   {0 a, b : Nat} -> (xs : List (DAGChild a)) -> (ys : List (DAGChild b)) ->
                   LpoOpt (map (\ch => dagPat ord tbl ch.chRef.nrId) xs = map (\ch => dagPat ord tbl ch.chRef.nrId) ys)
decEqDAGChildren _   _   [] [] = YesLpo Refl
decEqDAGChildren ord tbl (x :: xs) (y :: ys) =
  case (decEq x.chRef.nrId y.chRef.nrId, decEqDAGChildren ord tbl xs ys) of
    (Yes eqH, YesLpo eqT) => YesLpo (cong2 (::) (cong (dagPat ord tbl) eqH) eqT)
    _ => NoLpo
decEqDAGChildren _   _   _ _ = NoLpo

checkDupNode : (ord : PrecOrder) -> (dag : LpoDAG) -> (de : NodeRef) ->
               (nd : DAGNode dag.nextId) ->
               DupCheck ord dag.tbl dag.nextId de.nrId (dagNodeDenote ord dag.tbl dag.nextId nd)
checkDupNode ord dag de nd = case isLT de.nrId dag.nextId of
  No _ => DupMiss
  Yes lt => case lookupDAG ord dag.tbl de of
    Nothing => DupMiss
    Just (MkLookupHit prev prevDen) => case prev of
      DNVar v1 => case nd of
        DNVar v2 => case decEq v1 v2 of
          Yes Refl => DupHit lt prevDen
          No _     => DupMiss
        _ => DupMiss
      DNConst c1 => case nd of
        DNConst c2 => if c1 == c2 then DupHit lt prevDen else DupMiss
        _ => DupMiss
      DNApp k1 n1 e1 r1 => case nd of
        DNApp k2 n2 e2 r2 => case decEqAppKind k1 k2 of
          No _ => DupMiss
          Yes Refl => case decEq (headRk (ordRank ord) k1 n1) (headRk (ordRank ord) k1 n2) of
            No _ => DupMiss
            Yes rkEq =>
              if n1 == n2 && e1 == e2 then
                case decEqDAGChildren ord dag.tbl r1 r2 of
                  YesLpo eqR => DupHit lt (rewrite prevDen in rewrite rkEq in rewrite eqR in Refl)
                  NoLpo      => DupMiss
              else DupMiss
        _ => DupMiss

0 kidsInsertBelow : (ord : PrecOrder) -> (tbl : DAGTable) -> (nid : Nat) -> (nd : DAGNode nid) ->
                    (rs : List (DAGChild nid)) ->
                    map (\ch => dagPat ord (btInsert (natBits nid) (nid ** nd) tbl) ch.chRef.nrId) rs =
                    map (\ch => dagPat ord tbl ch.chRef.nrId) rs
kidsInsertBelow _   _   _   _  [] = Refl
kidsInsertBelow ord tbl nid nd (MkDAGChild ch lt :: rest) =
  cong2 (::) (dagPatInsertBelow ord tbl nid nd ch.nrId lt) (kidsInsertBelow ord tbl nid nd rest)

0 denoteInsertBelow : (ord : PrecOrder) -> (tbl : DAGTable) -> (nid : Nat) -> (nd : DAGNode nid) ->
                      dagNodeDenote ord (btInsert (natBits nid) (nid ** nd) tbl) nid nd =
                      dagNodeDenote ord tbl nid nd
denoteInsertBelow _   _   _   (DNVar _)         = Refl
denoteInsertBelow _   _   _   (DNConst _)       = Refl
denoteInsertBelow ord tbl nid (DNApp k nm _ rs) =
  cong (NPApp k (headRk (ordRank ord) k nm)) (kidsInsertBelow ord tbl nid (DNApp k nm _ rs) rs)

public export
record InternRes (ord : PrecOrder) (dag0 : LpoDAG) (0 want : NatPat) where
  constructor MkInternRes
  nodeRef  : NodeRef
  dagAfter : LpoDAG
  0 idLT   : LT nodeRef.nrId dagAfter.nextId
  0 idEq   : dagPat ord dagAfter.tbl nodeRef.nrId = want
  0 extLE  : LTE dag0.nextId dagAfter.nextId
  0 extFn  : (c : Nat) -> LT c dag0.nextId -> dagPat ord dagAfter.tbl c = dagPat ord dag0.tbl c

public export
record InternListRes (ord : PrecOrder) (dag0 : LpoDAG) (0 want : List NatPat) where
  constructor MkInternListRes
  dagAfter : LpoDAG
  nodeRefs : List (DAGChild dagAfter.nextId)
  0 idsEq  : map (\ch => dagPat ord dagAfter.tbl ch.chRef.nrId) nodeRefs = want
  0 extLE  : LTE dag0.nextId dagAfter.nextId
  0 extFn  : (c : Nat) -> LT c dag0.nextId -> dagPat ord dagAfter.tbl c = dagPat ord dag0.tbl c

internFresh : (ord : PrecOrder) -> (dag0 : LpoDAG) -> (mKey : Maybe NodeKey) ->
              (nd : DAGNode dag0.nextId) ->
              InternRes ord dag0 (dagNodeDenote ord dag0.tbl dag0.nextId nd)
internFresh ord (MkLpoDAG nid bits nbEq tbl dedup) mKey nd =
  let dedup' = case mKey of
        Nothing  => dedup
        Just key => SortedMap.insert key (MkNodeRef nid bits nbEq :: fromMaybe [] (SortedMap.lookup key dedup)) dedup
      0 atEq : (btLookup (natBits nid) (btInsert bits (nid ** nd) tbl) = Just (nid ** nd))
      atEq = rewrite sym nbEq in btLookupSame bits (nid ** nd) tbl
      0 eq1 : (dagPat ord (btInsert bits (nid ** nd) tbl) nid = dagNodeDenote ord tbl nid nd)
      eq1 = trans (dagPatAt ord (btInsert bits (nid ** nd) tbl) nid nd atEq)
                  (rewrite nbEq in denoteInsertBelow ord tbl nid nd)
  in MkInternRes (MkNodeRef nid bits nbEq)
       (MkLpoDAG (S nid) (incBits bits) (rewrite nbEq in Refl) (btInsert bits (nid ** nd) tbl) dedup')
       (LTESucc lteReflNat) eq1 (lteSuccRight lteReflNat)
       (\c, lt => replace {p = \b => dagPat ord (btInsert b (nid ** nd) tbl) c = dagPat ord tbl c}
                          (sym nbEq) (dagPatInsertBelow ord tbl nid nd c lt))

findDupBucket : (ord : PrecOrder) -> (dag0 : LpoDAG) -> List NodeRef ->
                (nd : DAGNode dag0.nextId) -> Maybe (InternRes ord dag0 (dagNodeDenote ord dag0.tbl dag0.nextId nd))
findDupBucket _ _ [] _ = Nothing
findDupBucket ord dag0 (ref :: rest) nd = case checkDupNode ord dag0 ref nd of
  DupHit lt eq => Just (MkInternRes ref dag0 lt eq lteReflNat (\_, _ => Refl))
  DupMiss      => findDupBucket ord dag0 rest nd

internNode : (ord : PrecOrder) -> (dag0 : LpoDAG) -> (nd : DAGNode dag0.nextId) ->
             InternRes ord dag0 (dagNodeDenote ord dag0.tbl dag0.nextId nd)
internNode ord dag0 nd = case dagNodeKey nd of
  Nothing => internFresh ord dag0 Nothing nd
  Just key => case findDupBucket ord dag0 (fromMaybe [] (SortedMap.lookup key dag0.dedup)) nd of
    Just hit => hit
    Nothing  => internFresh ord dag0 (Just key) nd

-- Pre-interned substitution table preserving DAG sharing at every variable occurrence.
data SubDAG : (0 o : PrecOrder) -> (0 d : LpoDAG) -> (0 s : List (Nat, FOPat)) -> Type where
  SubNil  : SubDAG o d []
  SubCons : {0 o : PrecOrder} -> {0 d : LpoDAG} -> {0 rest : List (Nat, FOPat)} ->
            (v : Nat) -> {0 rhs : FOPat} -> (ref : NodeRef) ->
            (0 lt : LT ref.nrId d.nextId) ->
            (0 eq : dagPat o d.tbl ref.nrId = toNatPat (ordRank o) rhs) ->
            SubDAG o d rest -> SubDAG o d ((v, rhs) :: rest)

weakenSubDAG : {0 o : PrecOrder} -> {0 d0, d1 : LpoDAG} -> {0 sub : List (Nat, FOPat)} ->
               (0 extLE : LTE d0.nextId d1.nextId) ->
               (0 extFn : (c : Nat) -> LT c d0.nextId -> dagPat o d1.tbl c = dagPat o d0.tbl c) ->
               SubDAG o d0 sub -> SubDAG o d1 sub
weakenSubDAG _ _ SubNil = SubNil
weakenSubDAG extLE extFn (SubCons v ref lt eq rest) =
  SubCons v ref (lteTransNat lt extLE) (trans (extFn ref.nrId lt) eq) (weakenSubDAG extLE extFn rest)

data SubLookup : (0 o : PrecOrder) -> (0 d : LpoDAG) -> (v : Nat) -> (sub : List (Nat, FOPat)) -> Type where
  SubFound : {0 o : PrecOrder} -> {0 d : LpoDAG} -> {0 v : Nat} -> {0 sub : List (Nat, FOPat)} ->
             {0 rhs : FOPat} -> (ref : NodeRef) ->
             (0 lt : LT ref.nrId d.nextId) ->
             (0 eq : dagPat o d.tbl ref.nrId = toNatPat (ordRank o) rhs) ->
             (0 hit : lookup v sub = Just rhs) ->
             SubLookup o d v sub
  SubMiss  : {0 o : PrecOrder} -> {0 d : LpoDAG} -> {0 v : Nat} -> {0 sub : List (Nat, FOPat)} ->
             (0 miss : lookup v sub = Nothing) -> SubLookup o d v sub

lookupSubDAG : {0 o : PrecOrder} -> {0 d : LpoDAG} -> (v : Nat) -> (sub : List (Nat, FOPat)) ->
               SubDAG o d sub -> SubLookup o d v sub
lookupSubDAG _ [] SubNil = SubMiss Refl
lookupSubDAG v ((k, rhs) :: rest) (SubCons _ ref lt eq tl) with (v == k) proof eqB
  _ | True  = SubFound ref lt eq (rewrite eqB in Refl)
  _ | False = case lookupSubDAG v rest tl of
    SubFound r l e h => SubFound r l e (rewrite eqB in h)
    SubMiss m        => SubMiss (rewrite eqB in m)

record SubInternRes (o : PrecOrder) (dag0 : LpoDAG) (sub : List (Nat, FOPat)) where
  constructor MkSubInternRes
  dagAfter : LpoDAG
  subDAG   : SubDAG o dagAfter sub
  0 extLE  : LTE dag0.nextId dagAfter.nextId
  0 extFn  : (c : Nat) -> LT c dag0.nextId -> dagPat o dagAfter.tbl c = dagPat o dag0.tbl c

0 foldPatListSubst : (sub : List (Nat, FOPat)) -> (ps : List FOPat) ->
                     foldPatList (\i => fromMaybe (PVar i) (lookup i sub)) PConst PApp ps = map (substPat sub) ps
foldPatListSubst _   []        = Refl
foldPatListSubst sub (p :: ps) = cong (substPat sub p ::) (foldPatListSubst sub ps)

0 substPatApp : (sub : List (Nat, FOPat)) -> (k : AppKind) -> (nm : Name) -> (es, rs : List FOPat) ->
                substPat sub (PApp k nm es rs) = PApp k nm (map (substPat sub) es) (map (substPat sub) rs)
substPatApp sub k nm es rs = cong2 (PApp k nm) (foldPatListSubst sub es) (foldPatListSubst sub rs)

0 substEmptyId : (p : FOPat) -> substPat [] p = p
0 substEmptyList : (ps : List FOPat) -> map (substPat []) ps = ps
substEmptyId (PVar _)          = Refl
substEmptyId (PConst _)        = Refl
substEmptyId (PApp k nm es rs) =
  trans (substPatApp [] k nm es rs) (cong2 (PApp k nm) (substEmptyList es) (substEmptyList rs))
substEmptyList []        = Refl
substEmptyList (p :: ps) = cong2 (::) (substEmptyId p) (substEmptyList ps)

mutual
  internPatWithSub : (o : PrecOrder) -> (sub : List (Nat, FOPat)) -> (p : FOPat) -> (dag0 : LpoDAG) ->
                     (sd : SubDAG o dag0 sub) ->
                     InternRes o dag0 (toNatPat (ordRank o) (substPat sub p))
  internPatWithSub o sub (PVar v) dag0 sd = case lookupSubDAG v sub sd of
    SubMiss miss =>
      let res = internNode o dag0 (DNVar v)
          0 eq : (dagPat o res.dagAfter.tbl res.nodeRef.nrId = toNatPat (ordRank o) (fromMaybe (PVar v) (lookup v sub)))
          eq = rewrite miss in res.idEq
      in MkInternRes res.nodeRef res.dagAfter res.idLT eq res.extLE res.extFn
    SubFound ref lt eq hit =>
      let 0 eq' : (dagPat o dag0.tbl ref.nrId = toNatPat (ordRank o) (fromMaybe (PVar v) (lookup v sub)))
          eq' = rewrite hit in eq
      in MkInternRes ref dag0 lt eq' lteReflNat (\_, _ => Refl)
  internPatWithSub o _ (PConst c) dag0 _ =
    internNode o dag0 (DNConst c)
  internPatWithSub o sub (PApp k nm es rs) dag0 sd =
    let eRes = internListWithSub o sub es dag0 sd
        sdE  = weakenSubDAG eRes.extLE eRes.extFn sd
        rRes = internListWithSub o sub rs eRes.dagAfter sdE
        eIds = map (\ch => ch.chRef.nrId) eRes.nodeRefs
        res  = internNode o rRes.dagAfter (DNApp k nm eIds rRes.nodeRefs)
        0 eq : (dagPat o res.dagAfter.tbl res.nodeRef.nrId = toNatPat (ordRank o) (substPat sub (PApp k nm es rs)))
        eq = trans res.idEq
                   (trans (cong (NPApp k (headRk (ordRank o) k nm)) rRes.idsEq)
                          (sym (cong (toNatPat (ordRank o)) (substPatApp sub k nm es rs))))
    in MkInternRes res.nodeRef res.dagAfter res.idLT eq
         (lteTransNat eRes.extLE (lteTransNat rRes.extLE res.extLE))
         (\c, lt => trans (res.extFn c (lteTransNat lt (lteTransNat eRes.extLE rRes.extLE)))
                          (trans (rRes.extFn c (lteTransNat lt eRes.extLE)) (eRes.extFn c lt)))

  internListWithSub : (o : PrecOrder) -> (sub : List (Nat, FOPat)) -> (ps : List FOPat) -> (dag0 : LpoDAG) ->
                      (sd : SubDAG o dag0 sub) ->
                      InternListRes o dag0 (toNatPatList (ordRank o) (map (substPat sub) ps))
  internListWithSub o _ [] dag0 _ = MkInternListRes dag0 [] Refl lteReflNat (\_, _ => Refl)
  internListWithSub o sub (p :: ps) dag0 sd =
    let hRes = internPatWithSub o sub p dag0 sd
        sdH  = weakenSubDAG hRes.extLE hRes.extFn sd
        tRes = internListWithSub o sub ps hRes.dagAfter sdH
        0 hEq' : (dagPat o tRes.dagAfter.tbl hRes.nodeRef.nrId = toNatPat (ordRank o) (substPat sub p))
        hEq' = trans (tRes.extFn hRes.nodeRef.nrId hRes.idLT) hRes.idEq
        hCh  = MkDAGChild hRes.nodeRef (lteTransNat hRes.idLT tRes.extLE)
    in MkInternListRes tRes.dagAfter (hCh :: tRes.nodeRefs)
                       (cong2 (::) hEq' tRes.idsEq)
                       (lteTransNat hRes.extLE tRes.extLE)
                       (\c, lt => trans (tRes.extFn c (lteTransNat lt hRes.extLE)) (hRes.extFn c lt))

preInternSub : (o : PrecOrder) -> (sub : List (Nat, FOPat)) -> (dag0 : LpoDAG) ->
               SubInternRes o dag0 sub
preInternSub o [] dag0 = MkSubInternRes dag0 SubNil lteReflNat (\_, _ => Refl)
preInternSub o ((v, rhs) :: rest) dag0 =
  let hRes : InternRes o dag0 (toNatPat (ordRank o) (substPat [] rhs))
      hRes = internPatWithSub o [] rhs dag0 SubNil
      0 hEq0 : (dagPat o hRes.dagAfter.tbl hRes.nodeRef.nrId = toNatPat (ordRank o) rhs)
      hEq0 = trans hRes.idEq (cong (toNatPat (ordRank o)) (substEmptyId rhs))
      tRes : SubInternRes o hRes.dagAfter rest
      tRes = preInternSub o rest hRes.dagAfter
      0 hEq1 : (dagPat o tRes.dagAfter.tbl hRes.nodeRef.nrId = toNatPat (ordRank o) rhs)
      hEq1 = trans (tRes.extFn hRes.nodeRef.nrId hRes.idLT) hEq0
      0 hLT1 : LT hRes.nodeRef.nrId tRes.dagAfter.nextId
      hLT1 = lteTransNat hRes.idLT tRes.extLE
  in MkSubInternRes tRes.dagAfter (SubCons v hRes.nodeRef hLT1 hEq1 tRes.subDAG)
       (lteTransNat hRes.extLE tRes.extLE)
       (\c, lt => trans (tRes.extFn c (lteTransNat lt hRes.extLE)) (hRes.extFn c lt))

||| Intern a single pattern into a shared `LpoDAG`.
export
internFOPat : (ord : PrecOrder) -> (p : FOPat) -> (dag0 : LpoDAG) ->
              InternRes ord dag0 (toNatPat (ordRank ord) p)
internFOPat ord p dag0 =
  rewrite sym (substEmptyId p) in internPatWithSub ord [] p dag0 SubNil

||| Intern a substitution application `substPat sub p` into a shared `LpoDAG`,
||| pre-interning `sub` ONCE so repeated variables share DAG nodes in O(|sub|).
export
internSubstFOPat : (ord : PrecOrder) -> (sub : List (Nat, FOPat)) -> (p : FOPat) -> (dag0 : LpoDAG) ->
                   InternRes ord dag0 (toNatPat (ordRank ord) (substPat sub p))
internSubstFOPat ord sub p dag0 =
  let sRes = preInternSub ord sub dag0
      pRes = internPatWithSub ord sub p sRes.dagAfter sRes.subDAG
  in MkInternRes pRes.nodeRef pRes.dagAfter pRes.idLT pRes.idEq
       (lteTransNat sRes.extLE pRes.extLE)
       (\c, lt => trans (pRes.extFn c (lteTransNat lt sRes.extLE)) (sRes.extFn c lt))

||| Runtime statistics from a single `decideLpoDAG` invocation.
public export
record LpoStats where
  constructor MkLpoStats
  demandedGt  : Nat
  cacheHitsGt : Nat
  succeededGt : Nat
  failedGt    : Nat
  demandedEq  : Nat
  cacheHitsEq : Nat
  dagNodes    : Nat

public export
zeroLpoStats : LpoStats
zeroLpoStats = MkLpoStats 0 0 0 0 0 0 0

data EqEntry : (0 o : PrecOrder) -> (0 t : DAGTable) -> Type where
  EqYes : {0 o : PrecOrder} -> {0 t : DAGTable} -> (i, j : Nat) -> (0 eq : dagPat o t i = dagPat o t j) -> EqEntry o t
  EqNo  : {0 o : PrecOrder} -> {0 t : DAGTable} -> (i, j : Nat) -> EqEntry o t

data GtEntry : (0 o : PrecOrder) -> (0 t : DAGTable) -> Type where
  GtYes : {0 o : PrecOrder} -> {0 t : DAGTable} -> (i, j : Nat) -> (0 lt : LpoLT (dagPat o t j) (dagPat o t i)) -> GtEntry o t
  GtNo  : {0 o : PrecOrder} -> {0 t : DAGTable} -> (i, j : Nat) -> GtEntry o t

record MemoState (o : PrecOrder) (t : DAGTable) where
  constructor MkMemoState
  eqCache : SortedMap (Nat, Nat) (EqEntry o t)
  gtCache : SortedMap (Nat, Nat) (GtEntry o t)
  stats   : LpoStats

emptyMemo : {0 o : PrecOrder} -> {0 t : DAGTable} -> Nat -> MemoState o t
emptyMemo n = MkMemoState SortedMap.empty SortedMap.empty ({ dagNodes := n } zeroLpoStats)

lookupEqMemo : {0 ord : PrecOrder} -> {0 tbl : DAGTable} -> (i, j : Nat) ->
               MemoState ord tbl -> Maybe (LpoOpt (dagPat ord tbl i = dagPat ord tbl j))
lookupEqMemo i j st = case SortedMap.lookup (i, j) st.eqCache of
  Just (EqYes i' j' eq) => case (decEq i' i, decEq j' j) of
    (Yes Refl, Yes Refl) => Just (YesLpo eq)
    _ => Nothing
  Just (EqNo i' j') => case (decEq i' i, decEq j' j) of
    (Yes Refl, Yes Refl) => Just NoLpo
    _ => Nothing
  Nothing => Nothing

lookupGtMemo : {0 ord : PrecOrder} -> {0 tbl : DAGTable} -> (i, j : Nat) ->
               MemoState ord tbl -> Maybe (DecLpo (dagPat ord tbl j) (dagPat ord tbl i))
lookupGtMemo i j st = case SortedMap.lookup (i, j) st.gtCache of
  Just (GtYes i' j' lt) => case (decEq i' i, decEq j' j) of
    (Yes Refl, Yes Refl) => Just (IsLpo lt)
    _ => Nothing
  Just (GtNo i' j') => case (decEq i' i, decEq j' j) of
    (Yes Refl, Yes Refl) => Just NotLpo
    _ => Nothing
  Nothing => Nothing

0 lengthMap : (fn : a -> b) -> (xs : List a) -> length (map fn xs) = length xs
lengthMap _  [] = Refl
lengthMap fn (_ :: xs) = cong S (lengthMap fn xs)

0 mkSameLpo : {0 k1, k2 : AppKind} -> {0 r1, r2 : Nat} -> {0 a, b : List NatPat} ->
              k1 = k2 -> r1 = r2 -> length a = length b -> LexLpoLT b a ->
              AllLpoLT b (NPApp k1 r1 a) -> LpoLT (NPApp k2 r2 b) (NPApp k1 r1 a)
mkSameLpo Refl Refl = LpoSame

saveEq : {0 ord : PrecOrder} -> {0 tbl : DAGTable} -> (i, j : Nat) ->
         LpoOpt (dagPat ord tbl i = dagPat ord tbl j) -> MemoState ord tbl ->
         (LpoOpt (dagPat ord tbl i = dagPat ord tbl j), MemoState ord tbl)
saveEq i j r@(YesLpo eq) st = (r, { eqCache $= SortedMap.insert (i, j) (EqYes i j eq) } st)
saveEq i j NoLpo         st = (NoLpo, { eqCache $= SortedMap.insert (i, j) (EqNo i j) } st)

saveGt : {0 ord : PrecOrder} -> {0 tbl : DAGTable} -> (i, j : Nat) ->
         DecLpo (dagPat ord tbl j) (dagPat ord tbl i) -> MemoState ord tbl ->
         (DecLpo (dagPat ord tbl j) (dagPat ord tbl i), MemoState ord tbl)
saveGt i j r@(IsLpo lt) st =
  (r, { gtCache $= SortedMap.insert (i, j) (GtYes i j lt), stats $= { succeededGt $= S } } st)
saveGt i j NotLpo st =
  (NotLpo, { gtCache $= SortedMap.insert (i, j) (GtNo i j), stats $= { failedGt $= S } } st)

0 mkEqApp : {0 a, b : NatPat} -> {0 k1, k2 : AppKind} -> {0 r1, r2 : Nat} -> {0 xs, ys : List NatPat} ->
            a = NPApp k1 r1 xs -> b = NPApp k2 r2 ys -> k1 = k2 -> r1 = r2 -> xs = ys -> a = b
mkEqApp eqI eqJ Refl Refl Refl = trans eqI (sym eqJ)

mutual
  cmpEqAcc : {o : PrecOrder} -> {t : DAGTable} ->
             (ri, rj : NodeRef) -> (0 acc : Accessible LT (ri.nrId + rj.nrId)) ->
             MemoState o t ->
             (LpoOpt (dagPat o t ri.nrId = dagPat o t rj.nrId), MemoState o t)
  cmpEqAcc ri rj (Access rec) st0 =
    case decEq ri.nrId rj.nrId of
      Yes eq => (YesLpo (cong (dagPat o t) eq), { stats $= { cacheHitsEq $= S } } st0)
      No _ => case lookupEqMemo ri.nrId rj.nrId st0 of
        Just hit => (hit, { stats $= { cacheHitsEq $= S } } st0)
        Nothing =>
          let st1 = { stats $= { demandedEq $= S } } st0
          in case (lookupDAG o t ri, lookupDAG o t rj) of
               (Just (MkLookupHit ndI eqI), Just (MkLookupHit ndJ eqJ)) =>
                 case ndI of
                   DNVar v1 => case ndJ of
                     DNVar v2 => case decEq v1 v2 of
                       Yes Refl => saveEq ri.nrId rj.nrId (YesLpo (rewrite eqI in rewrite eqJ in Refl)) st1
                       No _     => saveEq ri.nrId rj.nrId NoLpo st1
                     _ => saveEq ri.nrId rj.nrId NoLpo st1
                   DNConst c1 => case ndJ of
                     DNConst c2 =>
                       if c1 == c2 then saveEq ri.nrId rj.nrId (YesLpo (rewrite eqI in rewrite eqJ in Refl)) st1
                       else saveEq ri.nrId rj.nrId NoLpo st1
                     _ => saveEq ri.nrId rj.nrId NoLpo st1
                   DNApp k1 f1 e1 r1 => case ndJ of
                     DNApp k2 f2 e2 r2 => case decEqAppKind k1 k2 of
                       Yes kEq => case decEq (headRk (ordRank o) k1 f1) (headRk (ordRank o) k2 f2) of
                         Yes rkEq =>
                           if f1 == f2 && e1 == e2 then
                             let (lr, st2) = cmpEqKids rec r1 r2 st1
                             in case lr of
                                  YesLpo argsEq =>
                                    saveEq ri.nrId rj.nrId (YesLpo (mkEqApp eqI eqJ kEq rkEq argsEq)) st2
                                  NoLpo => saveEq ri.nrId rj.nrId NoLpo st2
                           else saveEq ri.nrId rj.nrId NoLpo st1
                         No _ => saveEq ri.nrId rj.nrId NoLpo st1
                       No _ => saveEq ri.nrId rj.nrId NoLpo st1
                     _ => saveEq ri.nrId rj.nrId NoLpo st1
               _ => saveEq ri.nrId rj.nrId NoLpo st1
    where
      cmpEqKids : {0 a, b : Nat} ->
                  (0 _ : (y : Nat) -> LT y (a + b) -> Accessible LT y) ->
                  (xs : List (DAGChild a)) -> (ys : List (DAGChild b)) ->
                  MemoState o t ->
                  (LpoOpt (map (\ch => dagPat o t ch.chRef.nrId) xs = map (\ch => dagPat o t ch.chRef.nrId) ys),
                   MemoState o t)
      cmpEqKids _ [] [] st = (YesLpo Refl, st)
      cmpEqKids recF (MkDAGChild rx xLT :: xs) (MkDAGChild ry yLT :: ys) st =
        let (hr, st1) = cmpEqAcc rx ry (recF (rx.nrId + ry.nrId) (ltPlusBoth xLT yLT)) st
        in case hr of
          NoLpo => (NoLpo, st1)
          YesLpo hEq =>
            let (tr, st2) = cmpEqKids recF xs ys st1
            in case tr of
              YesLpo tEq => (YesLpo (cong2 (::) hEq tEq), st2)
              NoLpo      => (NoLpo, st2)
      cmpEqKids _ _ _ st = (NoLpo, st)

  cmpGtAcc : {o : PrecOrder} -> {t : DAGTable} ->
             (ri, rj : NodeRef) -> (0 acc : Accessible LT (ri.nrId + rj.nrId)) ->
             MemoState o t ->
             (DecLpo (dagPat o t rj.nrId) (dagPat o t ri.nrId), MemoState o t)
  cmpGtAcc ri rj (Access rec) st0 =
    case lookupGtMemo ri.nrId rj.nrId st0 of
      Just hit => (hit, { stats $= { cacheHitsGt $= S } } st0)
      Nothing =>
        let st1 = { stats $= { demandedGt $= S } } st0
        in case (lookupDAG o t ri, lookupDAG o t rj) of
             (Just (MkLookupHit (DNApp k f e ss) eqI), Just (MkLookupHit ndJ eqJ)) =>
               let (subRes, st2) = findSub rec ss st1
               in case subRes of
                 YesLpo prf => saveGt ri.nrId rj.nrId (IsLpo (rewrite eqI in subToLpo prf)) st2
                 NoLpo => case ndJ of
                   DNVar _   => saveGt ri.nrId rj.nrId NotLpo st2
                   DNConst _ => saveGt ri.nrId rj.nrId (IsLpo (rewrite eqI in rewrite eqJ in LpoConst)) st2
                   DNApp kt g eg ts =>
                     case (decEqAppKind k kt, decEq (headRk (ordRank o) k f) (headRk (ordRank o) kt g)) of
                       (Yes kEq, Yes rkEq) =>
                         if f == g && e == eg then
                           case decEq (length ss) (length ts) of
                             No _ => saveGt ri.nrId rj.nrId NotLpo st2
                             Yes lenEq =>
                               -- Short-circuit: run checkLex FIRST; never call checkAll when lex fails.
                               let (lexRes, st3) = checkLex rec ss ts st2
                               in case lexRes of
                                    NoLpo => saveGt ri.nrId rj.nrId NotLpo st3
                                    YesLpo lex =>
                                      let (allRes, st4) = checkAll rec ts st3
                                      in case allRes of
                                           NoLpo => saveGt ri.nrId rj.nrId NotLpo st4
                                           YesLpo allP =>
                                             let 0 pLen = trans (lengthMap _ ss) (trans lenEq (sym (lengthMap _ ts)))
                                             in saveGt ri.nrId rj.nrId
                                                  (IsLpo (rewrite eqI in rewrite eqJ in mkSameLpo kEq rkEq pLen lex (rewrite sym eqI in allP))) st4
                         else tryRank k f ss eqI kt g ts eqJ st2
                       _ => tryRank k f ss eqI kt g ts eqJ st2
             _ => saveGt ri.nrId rj.nrId NotLpo st1
    where
      findSub : (0 _ : (y : Nat) -> LT y (ri.nrId + rj.nrId) -> Accessible LT y) ->
                (xs : List (DAGChild ri.nrId)) -> MemoState o t ->
                (LpoOpt (SubWitness (dagPat o t rj.nrId) (map (\ch => dagPat o t ch.chRef.nrId) xs)),
                 MemoState o t)
      findSub _ [] st = (NoLpo, st)
      findSub recF (MkDAGChild rx xLT :: xs) st =
        let (eqR, st1) = cmpEqAcc rj rx (recF (rj.nrId + rx.nrId) (rewrite plusCommutative rj.nrId rx.nrId in ltPlusLeft xLT)) st
        in case eqR of
          YesLpo eq => (YesLpo (Left (rewrite eq in Here)), st1)
          NoLpo =>
            let (gtR, st2) = cmpGtAcc rx rj (recF (rx.nrId + rj.nrId) (ltPlusLeft xLT)) st1
            in case gtR of
              IsLpo sub => (YesLpo (Right (dagPat o t rx.nrId ** (Here, sub))), st2)
              NotLpo =>
                let (restR, st3) = findSub recF xs st2
                in case restR of
                  YesLpo sw => (YesLpo (subCons sw), st3)
                  NoLpo     => (NoLpo, st3)

      checkAll : (0 _ : (y : Nat) -> LT y (ri.nrId + rj.nrId) -> Accessible LT y) ->
                 (xs : List (DAGChild rj.nrId)) -> MemoState o t ->
                 (LpoOpt (AllLpoLT (map (\ch => dagPat o t ch.chRef.nrId) xs) (dagPat o t ri.nrId)),
                  MemoState o t)
      checkAll _ [] st = (YesLpo AllNil, st)
      checkAll recF (MkDAGChild rx xLT :: xs) st =
        let (hr, st1) = cmpGtAcc ri rx (recF (ri.nrId + rx.nrId) (ltPlusRight xLT)) st
        in case hr of
          NotLpo => (NoLpo, st1)
          IsLpo h =>
            let (tr, st2) = checkAll recF xs st1
            in case tr of
              YesLpo rest => (YesLpo (AllCons h rest), st2)
              NoLpo       => (NoLpo, st2)

      checkLex : (0 _ : (y : Nat) -> LT y (ri.nrId + rj.nrId) -> Accessible LT y) ->
                 (xs : List (DAGChild ri.nrId)) -> (ys : List (DAGChild rj.nrId)) -> MemoState o t ->
                 (LpoOpt (LexLpoLT (map (\ch => dagPat o t ch.chRef.nrId) ys) (map (\ch => dagPat o t ch.chRef.nrId) xs)),
                  MemoState o t)
      checkLex recF (MkDAGChild rx xLT :: xs) (MkDAGChild ry yLT :: ys) st =
        let (eqR, st1) = cmpEqAcc ry rx (recF (ry.nrId + rx.nrId) (rewrite plusCommutative ry.nrId rx.nrId in ltPlusBoth xLT yLT)) st
        in case eqR of
          YesLpo eq =>
            let (restR, st2) = checkLex recF xs ys st1
            in case restR of
              YesLpo rest => (YesLpo (rewrite eq in LexTail rest), st2)
              NoLpo       => (NoLpo, st2)
          NoLpo =>
            let (gtR, st2) = cmpGtAcc rx ry (recF (rx.nrId + ry.nrId) (ltPlusBoth xLT yLT)) st1
            in case gtR of
              IsLpo h => (YesLpo (LexHead h), st2)
              NotLpo  => (NoLpo, st2)
      checkLex _ _ _ st = (NoLpo, st)

      tryRank : (k : AppKind) -> (f : Name) -> (ss : List (DAGChild ri.nrId)) ->
                (0 eqI : dagPat o t ri.nrId = NPApp k (headRk (ordRank o) k f) (map (\ch => dagPat o t ch.chRef.nrId) ss)) ->
                (kt : AppKind) -> (g : Name) -> (ts : List (DAGChild rj.nrId)) ->
                (0 eqJ : dagPat o t rj.nrId = NPApp kt (headRk (ordRank o) kt g) (map (\ch => dagPat o t ch.chRef.nrId) ts)) ->
                MemoState o t ->
                (DecLpo (dagPat o t rj.nrId) (dagPat o t ri.nrId), MemoState o t)
      tryRank k f ss eqI kt g ts eqJ st =
        let rkPrf : LpoOpt (LT (headRk (ordRank o) kt g) (headRk (ordRank o) k f))
            rkPrf = case k of
              KFun => case kt of
                KCon => YesLpo (LTESucc LTEZero)
                KFun => case lookupPrecEdge o f g of
                  YesLpo lt => YesLpo (LTESucc lt)
                  NoLpo     => NoLpo
              KCon => NoLpo
        in case rkPrf of
          NoLpo => saveGt ri.nrId rj.nrId NotLpo st
          YesLpo lt =>
            let (allR, st2) = checkAll rec ts st
            in case allR of
              YesLpo allP =>
                saveGt ri.nrId rj.nrId (IsLpo (rewrite eqI in rewrite eqJ in LpoRank lt (rewrite sym eqI in allP))) st2
              NoLpo =>
                saveGt ri.nrId rj.nrId NotLpo st2

transportDecLpo : {0 a, b, s', t' : NatPat} -> (0 _ : a = s') -> (0 _ : b = t') -> DecLpo b a -> DecLpo t' s'
transportDecLpo Refl Refl r = r

runDecideLpo : (ord : PrecOrder) -> (tbl : DAGTable) -> (nextId : Nat) ->
               (rs, rt : NodeRef) -> {0 s', t' : NatPat} ->
               (0 eqS : dagPat ord tbl rs.nrId = s') -> (0 eqT : dagPat ord tbl rt.nrId = t') ->
               (DecLpo t' s', LpoStats)
runDecideLpo ord tbl nextId rs rt eqS eqT =
  let (res, stFin) = cmpGtAcc rs rt (sizeAccessible (rs.nrId + rt.nrId)) (emptyMemo nextId)
  in (transportDecLpo eqS eqT res, stFin.stats)

||| Authoritative memoized shared-DAG LPO decision over exact `FOPat` terms.
||| Interns both terms into one `LpoDAG`, solves each demanded ordered pair at
||| most once (eliminating Delannoy exponential blowup), short-circuits
||| `checkLex` before `checkAll`, and consumes `ord`'s precomputed `edgeLT`.
export
decideLpoDAG : (ord : PrecOrder) -> (s, t : FOPat) ->
               (DecLpo (toNatPat (ordRank ord) t) (toNatPat (ordRank ord) s), LpoStats)
decideLpoDAG ord s t =
  let rS = internFOPat ord s emptyLpoDAG
      rT = internFOPat ord t rS.dagAfter
      0 eqS : (dagPat ord rT.dagAfter.tbl rS.nodeRef.nrId = toNatPat (ordRank ord) s)
      eqS = trans (rT.extFn rS.nodeRef.nrId rS.idLT) rS.idEq
  in runDecideLpo ord rT.dagAfter.tbl rT.dagAfter.nextId rS.nodeRef rT.nodeRef eqS rT.idEq

||| Convenience predicate projecting `decideLpoDAG` for callers needing a `Bool`.
public export
isLpoGT : PrecOrder -> (s, t : FOPat) -> Bool
isLpoGT ord s t = case fst (decideLpoDAG ord s t) of
  IsLpo _ => True
  NotLpo  => False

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
applySubstFOPat : List (Nat, FOPat) -> FOPat -> FOPat
applySubstFOPat = substPat

------------------------------------------------------------------------
-- 4b. Diamond-Safe Total DAG Unification & Well-Founded LPO Accessibility
------------------------------------------------------------------------

data UDAGNode = DVar Nat | DConst Constant | DApp AppKind Name (List Nat) (List Nat)

eqUDAGNode : UDAGNode -> UDAGNode -> Bool
eqUDAGNode (DVar a) (DVar b) = a == b
eqUDAGNode (DConst a) (DConst b) = a == b
eqUDAGNode (DApp k1 n1 e1 r1) (DApp k2 n2 e2 r2) = k1 == k2 && n1 == n2 && e1 == e2 && r1 == r2
eqUDAGNode _ _ = False

unifyNodeKey : UDAGNode -> Maybe NodeKey
unifyNodeKey (DVar v)          = Just (NKVar v)
unifyNodeKey (DConst c)        = if reflexiveConst c then Just (NKConst c) else Nothing
unifyNodeKey (DApp k nm es rs) = Just (NKApp k nm es rs)

record UnifyDAG where
  constructor MkUnifyDAG
  nextId : Nat
  nodes  : SortedMap Nat UDAGNode
  dedup  : SortedMap NodeKey (List Nat)
  parent : SortedMap Nat Nat

emptyDAG : UnifyDAG
emptyDAG = MkUnifyDAG 0 SortedMap.empty SortedMap.empty SortedMap.empty

findUDupBucket : UnifyDAG -> List Nat -> UDAGNode -> Maybe Nat
findUDupBucket _ [] _ = Nothing
findUDupBucket dag (nid :: rest) nd = case SortedMap.lookup nid dag.nodes of
  Just existing => if eqUDAGNode existing nd then Just nid else findUDupBucket dag rest nd
  Nothing       => findUDupBucket dag rest nd

internUnifyNode : UDAGNode -> UnifyDAG -> (Nat, UnifyDAG)
internUnifyNode nd dag = case unifyNodeKey nd of
  Nothing =>
    let nid = dag.nextId
    in (nid, { nextId := S nid, nodes $= SortedMap.insert nid nd } dag)
  Just key =>
    let bucket = fromMaybe [] (SortedMap.lookup key dag.dedup)
    in case findUDupBucket dag bucket nd of
      Just nid => (nid, dag)
      Nothing =>
        let nid = dag.nextId
        in (nid, { nextId := S nid, nodes $= SortedMap.insert nid nd, dedup $= SortedMap.insert key (nid :: bucket) } dag)

mutual
  internPat : FOPat -> UnifyDAG -> (Nat, UnifyDAG)
  internPat (PVar v) dag = internUnifyNode (DVar v) dag
  internPat (PConst c) dag = internUnifyNode (DConst c) dag
  internPat (PApp k n es rs) dag0 =
    let (eIds, dag1) = internUnifyList es dag0
        (rIds, dag2) = internUnifyList rs dag1
    in internUnifyNode (DApp k n eIds rIds) dag2

  internUnifyList : List FOPat -> UnifyDAG -> (List Nat, UnifyDAG)
  internUnifyList [] dag = ([], dag)
  internUnifyList (p :: ps) dag0 =
    let (h, dag1) = internPat p dag0
        (t, dag2) = internUnifyList ps dag1
    in (h :: t, dag2)

data UnifyFail = UnifyDisjoint | UnifyIncomplete

findRoot : Nat -> SortedMap Nat Nat -> Nat -> Either UnifyFail Nat
findRoot Z _ _ = Left UnifyIncomplete
findRoot (S k) par x = case SortedMap.lookup x par of
  Nothing => Right x
  Just p  => if p == x then Right x else findRoot k par p

zipExactNat : List Nat -> List Nat -> Maybe (List (Nat, Nat))
zipExactNat [] [] = Just []
zipExactNat (a :: as) (b :: bs) = ((a, b) ::) <$> zipExactNat as bs
zipExactNat _ _ = Nothing

data VisitState = Visiting | Done

||| Single diamond-safe DAG unifier (Corbin-Bidoit / Martelli-Montanari).
||| One loop descends lexicographically on `(cls, pairs)`; optional `obs` token
||| is consumed only on a nonempty step (empty queue succeeds even at `Just Z`).
||| Incompleteness NEVER maps to `FOUnifyDisjoint` or a forged term.
export
unifyDAG : Maybe Nat -> List (FOPat, FOPat) -> FOUnifyResult
unifyDAG mLimit eqs0 =
  let (pairs, dag0) = internPairs eqs0 emptyDAG
      unifyRes = unifyLoop dag0.nextId pairs mLimit dag0
  in case unifyRes of
       Left UnifyIncomplete => FOUnifyUnknown
       Left UnifyDisjoint   => FOUnifyDisjoint
       Right dag1 =>
         case hasCycle dag1 of
           Left UnifyIncomplete => FOUnifyUnknown
           Left UnifyDisjoint   => FOUnifyDisjoint
           Right () => case materializeDAG dag1 of
             Left UnifyIncomplete => FOUnifyUnknown
             Left UnifyDisjoint   => FOUnifyDisjoint
             Right sub            => FOUnifyUnified sub
  where
    internPairs : List (FOPat, FOPat) -> UnifyDAG -> (List (Nat, Nat), UnifyDAG)
    internPairs [] dag = ([], dag)
    internPairs ((l, r) :: rest) dag0 =
      let (li, dag1) = internPat l dag0
          (ri, dag2) = internPat r dag1
          (more, dag3) = internPairs rest dag2
      in ((li, ri) :: more, dag3)

    mergeRoots : Nat -> Nat -> UnifyDAG -> Either UnifyFail (List (Nat, Nat), UnifyDAG)
    mergeRoots ra rb dag = case (SortedMap.lookup ra dag.nodes, SortedMap.lookup rb dag.nodes) of
      (Just (DVar _), _) => Right ([], { parent $= SortedMap.insert ra rb } dag)
      (_, Just (DVar _)) => Right ([], { parent $= SortedMap.insert rb ra } dag)
      (Just (DConst c1), Just (DConst c2)) =>
        if c1 == c2 then Right ([], { parent $= SortedMap.insert ra rb } dag) else Left UnifyDisjoint
      (Just (DApp k1 n1 e1 r1), Just (DApp k2 n2 e2 r2)) =>
        if k1 /= k2 || n1 /= n2 then Left UnifyDisjoint
        else case (zipExactNat e1 e2, zipExactNat r1 r2) of
          (Just pe, Just pr) => Right (pe ++ pr, { parent $= SortedMap.insert ra rb } dag)
          _ => Left UnifyDisjoint
      _ => Left UnifyDisjoint

    unifyLoop : (cls : Nat) -> (pairs : List (Nat, Nat)) -> (obs : Maybe Nat) -> UnifyDAG -> Either UnifyFail UnifyDAG
    unifyLoop _   []               _        dag = Right dag
    unifyLoop _   (_ :: _)         (Just Z) _   = Left UnifyIncomplete
    unifyLoop cls ((a, b) :: rest) obs      dag = do
      let obs' = map pred obs
      ra <- findRoot (S dag.nextId) dag.parent a
      rb <- findRoot (S dag.nextId) dag.parent b
      if ra == rb
        then unifyLoop cls rest obs' dag
        else case cls of
          Z    => Left UnifyIncomplete
          S c' => do
            (more, dag1) <- mergeRoots ra rb dag
            unifyLoop c' (more ++ rest) obs' dag1

    hasCycle : UnifyDAG -> Either UnifyFail ()
    hasCycle dag = goRoots SortedMap.empty (map fst (SortedMap.toList dag.nodes))
      where
        dfs : Nat -> Nat -> SortedMap Nat VisitState -> Either UnifyFail (SortedMap Nat VisitState)
        dfs Z _ _ = Left UnifyIncomplete
        dfs (S k) rawId st = do
          r <- findRoot (S dag.nextId) dag.parent rawId
          case SortedMap.lookup r st of
            Just Done     => Right st
            Just Visiting => Left UnifyDisjoint
            Nothing =>
              let st1 = SortedMap.insert r Visiting st in
              case SortedMap.lookup r dag.nodes of
                Just (DApp _ _ es rs) => do
                  st2 <- dfsChildren k (es ++ rs) st1
                  Right (SortedMap.insert r Done st2)
                _ => Right (SortedMap.insert r Done st1)
          where
            dfsChildren : Nat -> List Nat -> SortedMap Nat VisitState -> Either UnifyFail (SortedMap Nat VisitState)
            dfsChildren _ [] s = Right s
            dfsChildren fuel (ch :: chs) s0 = do
              s1 <- dfs fuel ch s0
              dfsChildren fuel chs s1

        goRoots : SortedMap Nat VisitState -> List Nat -> Either UnifyFail ()
        goRoots _ [] = Right ()
        goRoots st (nid :: rest) = do
          st1 <- dfs (S dag.nextId) nid st
          goRoots st1 rest

    materializeDAG : UnifyDAG -> Either UnifyFail (List (Nat, FOPat))
    materializeDAG dag =
      let vars = mapMaybe (\case (nid, DVar v) => Just (v, nid); _ => Nothing) (SortedMap.toList dag.nodes)
      in goVars SortedMap.empty [] vars
      where
        expand : Nat -> Nat -> SortedMap Nat FOPat -> Either UnifyFail (FOPat, SortedMap Nat FOPat)
        expand Z _ _ = Left UnifyIncomplete
        expand (S k) nid memo = do
          r <- findRoot (S dag.nextId) dag.parent nid
          case SortedMap.lookup r memo of
            Just p => Right (p, memo)
            Nothing => do
              (p, m1) <- case SortedMap.lookup r dag.nodes of
                Just (DVar v)   => Right (PVar v, memo)
                Just (DConst c) => Right (PConst c, memo)
                Just (DApp kd nm es rs) => do
                  (ep, mA) <- expandList k es memo
                  (rp, mB) <- expandList k rs mA
                  Right (PApp kd nm ep rp, mB)
                Nothing => Left UnifyIncomplete
              Right (p, SortedMap.insert r p m1)
          where
            expandList : Nat -> List Nat -> SortedMap Nat FOPat -> Either UnifyFail (List FOPat, SortedMap Nat FOPat)
            expandList _ [] m = Right ([], m)
            expandList fuel (x :: xs) m0 = do
              (px, m1) <- expand fuel x m0
              (pxs, m2) <- expandList fuel xs m1
              Right (px :: pxs, m2)

        goVars : SortedMap Nat FOPat -> List (Nat, FOPat) -> List (Nat, Nat) -> Either UnifyFail (List (Nat, FOPat))
        goVars _ acc [] = Right (reverse acc)
        goVars memo acc ((v, nid) :: rest) = do
          (p, m1) <- expand (S dag.nextId) nid memo
          goVars m1 ((v, p) :: acc) rest

||| Budget-free total DAG unification (zero arbitrary cap, zero `assert_total`).
export
unifyFOTotal : List (FOPat, FOPat) -> FOUnifyResult
unifyFOTotal = unifyDAG Nothing

||| Standard Dershowitz (1982) accessibility proof for fixed-arity LPO:
||| every `NatPat` is well-founded under `LpoLT` with zero `assert_total`.
0 AccList : List NatPat -> Type
AccList = All (Accessible LpoLT)

0 accFromElem : AccList xs -> Elem y xs -> Accessible LpoLT y
accFromElem (ax :: _) Here = ax
accFromElem (_ :: axs) (There el) = accFromElem axs el

0 accVar : (v : Nat) -> Accessible LpoLT (NPVar v)
accVar _ = Access (\_, lt => case lt of _ impossible)

0 accConst : Accessible LpoLT NPConst
accConst = Access (\_, lt => case lt of _ impossible)

predEq : {0 a, b : Nat} -> S a = S b -> a = b
predEq Refl = Refl

0 lexInd : (n : Nat) ->
           (P : List NatPat -> Type) ->
           ((xs : List NatPat) -> (0 lenEq : length xs = n) -> (axs : AccList xs) ->
            ((ys : List NatPat) -> (0 yLen : length ys = n) -> (ays : AccList ys) ->
             LexLpoLT ys xs -> P ys) ->
            P xs) ->
           (xs : List NatPat) -> (0 lenEq : length xs = n) -> (axs : AccList xs) ->
           P xs
lexInd Z pFn step [] Refl [] =
  step [] Refl [] (\_, _, _, lex => case lex of _ impossible)
lexInd (S m) pFn step (x :: xs) lenEq (ax :: axs) =
  goHead x ax xs (predEq lenEq) axs
  where
    goHead : (h : NatPat) -> (ax' : Accessible LpoLT h) ->
             (tl : List NatPat) -> (0 tLen : length tl = m) -> (at : AccList tl) ->
             pFn (h :: tl)
    goHead h (Access recH) tl tLen at =
      lexInd m (\ys => pFn (h :: ys))
        (\ys, yLen, ays, ihTail =>
          step (h :: ys) (cong S yLen) (Access recH :: ays)
            (\zs, zLen, azs, lex => case lex of
              LexHead hLt => case azs of
                (_ :: azt) => goHead _ (recH _ hLt) _ (predEq zLen) azt
              LexTail tLt => case azs of
                (_ :: azt) => ihTail _ (predEq zLen) azt tLt))
        tl tLen at

mutual
  0 lpoFromSub : (rk : Nat) -> (k : AppKind) -> (xs : List NatPat) ->
                 (axs : AccList xs) ->
                 ((k2 : AppKind) -> (r2 : Nat) -> LT r2 rk -> (ts : List NatPat) -> AccList ts -> Accessible LpoLT (NPApp k2 r2 ts)) ->
                 ((ys : List NatPat) -> AccList ys -> length ys = length xs -> LexLpoLT ys xs -> Accessible LpoLT (NPApp k rk ys)) ->
                 (y : NatPat) -> (lt : LpoLT y (NPApp k rk xs)) -> Accessible LpoLT y
  lpoFromSub _ _ _ axs _ _ _ (LpoSubEq el) = accFromElem axs el
  lpoFromSub _ _ _ axs _ _ y (LpoSubLT el sub) = case accFromElem axs el of Access rec => rec y sub
  lpoFromSub _ _ _ _ _ _ NPConst LpoConst = accConst
  lpoFromSub rk k xs axs below ihLex (NPApp k2 r2 ts) (LpoRank lt allTs) =
    below k2 r2 lt ts (lpoMapAll rk k xs axs below ihLex allTs)
  lpoFromSub rk k xs axs below ihLex (NPApp _ _ ts) (LpoSame eqLen lex allTs) =
    ihLex ts (lpoMapAll rk k xs axs below ihLex allTs) (sym eqLen) lex

  0 lpoMapAll : (rk : Nat) -> (k : AppKind) -> (xs : List NatPat) ->
                (axs : AccList xs) ->
                ((k2 : AppKind) -> (r2 : Nat) -> LT r2 rk -> (ts : List NatPat) -> AccList ts -> Accessible LpoLT (NPApp k2 r2 ts)) ->
                ((ys : List NatPat) -> AccList ys -> length ys = length xs -> LexLpoLT ys xs -> Accessible LpoLT (NPApp k rk ys)) ->
                AllLpoLT zs (NPApp k rk xs) -> AccList zs
  lpoMapAll _ _ _ _ _ _ AllNil = []
  lpoMapAll rk k xs axs below ihLex (AllCons h rest) =
    lpoFromSub rk k xs axs below ihLex _ h :: lpoMapAll rk k xs axs below ihLex rest

0 buildLpoAcc : (rk : Nat) -> Accessible LT rk -> (k : AppKind) ->
                (ss : List NatPat) -> AccList ss -> Accessible LpoLT (NPApp k rk ss)
buildLpoAcc rk (Access recRk) k ss0 accSs0 =
  lexInd (length ss0) (\xs => Accessible LpoLT (NPApp k rk xs))
    (\xs, lenEq, axs, ihLex => Access (lpoFromSub rk k xs axs
      (\k2, r2, lt, ts, ats => buildLpoAcc r2 (recRk r2 lt) k2 ts ats)
      (\ys, ays, yLen, lex => ihLex ys (trans yLen lenEq) ays lex)))
    ss0 Refl accSs0

||| Every `NatPat` is well-founded under `LpoLT` with zero `assert_total`.
export
0 lpoAcc : (t : NatPat) -> Accessible LpoLT t
lpoAcc (NPVar v) = accVar v
lpoAcc NPConst = accConst
lpoAcc (NPApp k rk ss) = buildLpoAcc rk (wellFounded rk) k ss (accAll ss)
  where
    0 accAll : (xs : List NatPat) -> AccList xs
    accAll [] = []
    accAll (x :: xs) = lpoAcc x :: accAll xs

public export
unifyFO : Nat -> List (FOPat, FOPat) -> FOUnifyResult
unifyFO budget = unifyDAG (Just budget)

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

||| Erased reflexive-transitive sequence of actual `stepFO` reductions.
public export
data RewritePath : List PatternRule -> FOPat -> FOPat -> Type where
  PathRefl : RewritePath rules t t
  PathStep : (0 step : stepFO rules t = Just mid) ->
             RewritePath rules mid dest ->
             RewritePath rules t dest

||| Certificate returned by normalization, indexed by the ACTUAL starting
||| term `orig` so an unrelated normal form can never be forged.
public export
data NormCert : List PatternRule -> FOPat -> Type where
  IsNormalForm    : (nf : FOPat) ->
                    (0 path : RewritePath rules orig nf) ->
                    (0 stopped : stepFO rules nf = Nothing) ->
                    NormCert rules orig
  NormUnordered   : (at : FOPat) -> (next : FOPat) ->
                    (0 path : RewritePath rules orig at) ->
                    (0 step : stepFO rules at = Just next) ->
                    NormCert rules orig
  NormInterrupted : (at : FOPat) -> (next : FOPat) ->
                    (0 path : RewritePath rules orig at) ->
                    (0 step : stepFO rules at = Just next) ->
                    NormCert rules orig

||| Termination driver for the single unified `normalizeFOWith` engine:
||| either a well-founded `PrecOrder` proof (total, budget-free) or an explicit
||| step observation bound returning `NormInterrupted` on a pending step.
public export
data NormDriver : (0 o : PrecOrder) -> (0 t : FOPat) -> Type where
  TotalOrder   : (o : PrecOrder) -> (0 acc : Accessible LpoLT (toNatPat (ordRank o) t)) -> NormDriver o t
  ObserveSteps : {0 o : PrecOrder} -> {0 t : FOPat} -> (remaining : Nat) -> NormDriver o t

||| Unified single normalization engine for both total proof-admitted
||| normalization and bounded observation. Zero duplicate `normalizeFO` loop.
normalizeFOWithStats : {0 ord : PrecOrder} -> (rules : List PatternRule) -> (cur : FOPat) ->
                       NormDriver ord cur -> (NormCert rules cur, Nat, LpoStats)
normalizeFOWithStats rules cur (ObserveSteps k) = goObs k cur
  where
    chainCert : {0 a, b : FOPat} -> (0 st : stepFO rules a = Just b) ->
                (NormCert rules b, Nat, LpoStats) -> (NormCert rules a, Nat, LpoStats)
    chainCert st (IsNormalForm nf p nfStop, steps, lpo)     = (IsNormalForm nf (PathStep st p) nfStop, S steps, lpo)
    chainCert st (NormUnordered x y p stStep, steps, lpo)   = (NormUnordered x y (PathStep st p) stStep, S steps, lpo)
    chainCert st (NormInterrupted x y p stStep, steps, lpo) = (NormInterrupted x y (PathStep st p) stStep, S steps, lpo)

    goObs : Nat -> (tm : FOPat) -> (NormCert rules tm, Nat, LpoStats)
    goObs rem tm = goStep rem tm (stepFO rules tm) Refl
      where
        goStep : Nat -> (t0 : FOPat) -> (r : Maybe FOPat) -> (0 _ : stepFO rules t0 = r) -> (NormCert rules t0, Nat, LpoStats)
        goStep _     t0 Nothing     stopped = (IsNormalForm t0 PathRefl stopped, 0, zeroLpoStats)
        goStep Z     t0 (Just next) stopped = (NormInterrupted t0 next PathRefl stopped, 0, zeroLpoStats)
        goStep (S n) t0 (Just next) stopped = chainCert stopped (goObs n next)
normalizeFOWithStats rules cur (TotalOrder o0 acc0) = goOrd o0 cur acc0
  where
    addLpo : LpoStats -> LpoStats -> LpoStats
    addLpo a b = MkLpoStats
      (a.demandedGt + b.demandedGt) (a.cacheHitsGt + b.cacheHitsGt)
      (a.succeededGt + b.succeededGt) (a.failedGt + b.failedGt)
      (a.demandedEq + b.demandedEq) (a.cacheHitsEq + b.cacheHitsEq)
      (a.dagNodes + b.dagNodes)

    chainCert : {0 a, b : FOPat} -> (0 st : stepFO rules a = Just b) -> LpoStats ->
                (NormCert rules b, Nat, LpoStats) -> (NormCert rules a, Nat, LpoStats)
    chainCert st l0 (IsNormalForm nf p nfStop, steps, lpo)     = (IsNormalForm nf (PathStep st p) nfStop, S steps, addLpo l0 lpo)
    chainCert st l0 (NormUnordered x y p stStep, steps, lpo)   = (NormUnordered x y (PathStep st p) stStep, S steps, addLpo l0 lpo)
    chainCert st l0 (NormInterrupted x y p stStep, steps, lpo) = (NormInterrupted x y (PathStep st p) stStep, S steps, addLpo l0 lpo)

    goOrd : (o : PrecOrder) -> (tm : FOPat) -> (0 acc : Accessible LpoLT (toNatPat (ordRank o) tm)) ->
            (NormCert rules tm, Nat, LpoStats)
    goOrd o tm (Access rec) = goStep (stepFO rules tm) Refl
      where
        goStep : (r : Maybe FOPat) -> (0 _ : stepFO rules tm = r) -> (NormCert rules tm, Nat, LpoStats)
        goStep Nothing     stopped = (IsNormalForm tm PathRefl stopped, 0, zeroLpoStats)
        goStep (Just next) stopped = case decideLpoDAG o tm next of
          (NotLpo,      lSt) => (NormUnordered tm next PathRefl stopped, 0, lSt)
          (IsLpo ltPrf, lSt) => chainCert stopped lSt (goOrd o next (rec (toNatPat (ordRank o) next) ltPrf))

export
normalizeFOWith : {0 ord : PrecOrder} -> (rules : List PatternRule) -> (cur : FOPat) ->
                  NormDriver ord cur -> NormCert rules cur
normalizeFOWith rules cur drv = fst (normalizeFOWithStats rules cur drv)

||| Total budget-free normalization driven by erased `Accessible LpoLT` and the
||| memoized shared-DAG `decideLpoDAG` authority.
export
normalizeFOTotal : (ord : PrecOrder) -> (rules : List PatternRule) ->
                   (start : FOPat) -> NormCert rules start
normalizeFOTotal ord rules start =
  normalizeFOWith {ord} rules start (TotalOrder ord (lpoAcc (toNatPat (ordRank ord) start)))

||| Cost counters for full critical-pair unification, normalization and comparison.
public export
record OverlapStats where
  constructor MkOverlapStats
  rulePairsChecked : Nat
  unifyAttempts    : Nat
  unifyDisjoint    : Nat
  unifyUnified     : Nat
  unifyUnknown     : Nat
  normPairsRun     : Nat
  normStepsLhs     : Nat
  normStepsRhs     : Nat
  normComparisons  : Nat
  lpoDemandedGt    : Nat
  lpoDemandedEq    : Nat

public export
zeroOverlapStats : OverlapStats
zeroOverlapStats = MkOverlapStats 0 0 0 0 0 0 0 0 0 0 0

||| Unified total critical-pair overlap checker parameterized by unifier and normalizer.
checkOverlapsWithStats : (FOPat -> FOPat -> FOUnifyResult) ->
                         (FOPat -> FOPat -> (Either (FOPat, FOPat) (FOPat, FOPat), Nat, Nat, LpoStats, LpoStats)) ->
                         List PatternRule -> (OverlapStats, Either RewriteReject ())
checkOverlapsWithStats unifyFn normPair rules = checkOuter zeroOverlapStats rules
  where
    addLpoObs : Nat -> Nat -> LpoStats -> LpoStats -> OverlapStats -> OverlapStats
    addLpoObs s1 s2 l1 l2 =
      { normPairsRun $= S
      , normStepsLhs $= (+ s1)
      , normStepsRhs $= (+ s2)
      , lpoDemandedGt $= (+ (l1.demandedGt + l2.demandedGt))
      , lpoDemandedEq $= (+ (l1.demandedEq + l2.demandedEq))
      }

    checkPair : OverlapStats -> PatternRule -> PatternRule -> (OverlapStats, Either RewriteReject ())
    checkPair st0 r1 r2 =
      let off = S r1.prBinderCount
          l2 = shiftPat off r2.prLhs
          rhs2 = shiftPat off r2.prRhs
      in go ({ rulePairsChecked $= S } st0) (nonVarContexts (r1.prName /= r2.prName) r1.prLhs) l2 rhs2
      where
        go : OverlapStats -> List (FOPat, FOPat -> FOPat) -> FOPat -> FOPat -> (OverlapStats, Either RewriteReject ())
        go st [] _ _ = (st, Right ())
        go st ((sub, ctx) :: rest) l2 rhs2 =
          let st1 = { unifyAttempts $= S } st
          in case unifyFn sub l2 of
            FOUnifyDisjoint => go ({ unifyDisjoint $= S } st1) rest l2 rhs2
            FOUnifyUnknown =>
              ({ unifyUnknown $= S } st1,
               reject r1.prName (RjOverlapUnknown r2.prName)
                 ("unification inconclusive checking overlap with " ++ show r2.prName))
            FOUnifyUnified mgu =>
              let st2 = { unifyUnified $= S } st1
                  (nRes, s1, s2, l1, l2s) = normPair (substPat mgu r1.prRhs) (substPat mgu (ctx rhs2))
                  st3 = addLpoObs s1 s2 l1 l2s st2
              in case nRes of
                Right (nf1, nf2) =>
                  let st4 = { normComparisons $= S } st3
                  in if nf1 == nf2 then go st4 rest l2 rhs2
                     else (st4, reject r1.prName (RjUnjoinableOverlap r2.prName)
                            ("non-joinable critical pair with " ++ show r2.prName))
                Left _ => (st3, reject r1.prName (RjOverlapUnknown r2.prName)
                            ("critical pair normalization inconclusive with " ++ show r2.prName))

    checkInner : OverlapStats -> PatternRule -> List PatternRule -> (OverlapStats, Either RewriteReject ())
    checkInner st _ [] = (st, Right ())
    checkInner st r1 (r2 :: rest) = case checkPair st r1 r2 of
      (st1, Right ()) => checkInner st1 r1 rest
      failRes         => failRes

    checkOuter : OverlapStats -> List PatternRule -> (OverlapStats, Either RewriteReject ())
    checkOuter st [] = (st, Right ())
    checkOuter st (r1 :: rest) = case checkInner st r1 rules of
      (st1, Right ()) => checkOuter st1 rest
      failRes         => failRes

||| Total budget-free critical-pair overlap check returning full normalization
||| and comparison counters.
export
checkAdmittedOverlapsWithStats : PrecOrder -> List PatternRule -> (OverlapStats, Either RewriteReject ())
checkAdmittedOverlapsWithStats ord rules =
  checkOverlapsWithStats (\a, b => unifyFOTotal [(a, b)])
    (\cp1, cp2 =>
      let (c1, s1, l1) = normalizeFOWithStats {ord} rules cp1 (TotalOrder ord (lpoAcc (toNatPat (ordRank ord) cp1)))
          (c2, s2, l2) = normalizeFOWithStats {ord} rules cp2 (TotalOrder ord (lpoAcc (toNatPat (ordRank ord) cp2)))
          r = case (c1, c2) of
                (IsNormalForm nf1 _ _, IsNormalForm nf2 _ _) => Right (nf1, nf2)
                _ => Left (cp1, cp2)
      in (r, s1, s2, l1, l2))
    rules

checkAdmittedOverlaps : PrecOrder -> List PatternRule -> Either RewriteReject ()
checkAdmittedOverlaps ord rules = snd (checkAdmittedOverlapsWithStats ord rules)

||| Controlled-budget overlap check routed through the ONE `checkOverlapsWithStats`,
||| `unifyDAG`, and `normalizeFOWithStats` implementation (for `tests/checked-rewrite/witness/Main.idr:215-218`).
public export
checkPatternOverlaps : (FOPat -> FOPat -> Nat) -> (FOPat -> FOPat -> Nat) ->
                       List PatternRule -> Either RewriteReject ()
checkPatternOverlaps uBudget nBudget rules =
  snd $ checkOverlapsWithStats (\a, b => unifyDAG (Just (uBudget a b)) [(a, b)])
    (\cp1, cp2 =>
      let b = nBudget cp1 cp2
          (c1, s1, l1) = normalizeFOWithStats {ord = emptyPrecOrder} rules cp1 (ObserveSteps b)
          (c2, s2, l2) = normalizeFOWithStats {ord = emptyPrecOrder} rules cp2 (ObserveSteps b)
          r = case (c1, c2) of
                (IsNormalForm nf1 _ _, IsNormalForm nf2 _ _) => Right (nf1, nf2)
                _ => Left (cp1, cp2)
      in (r, s1, s2, l1, l2))
    rules

export covering
admitRuleSet : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
               {auto ls : Ref LSt LowerState} ->
               List Name -> Core (Either RewriteReject CheckedRuleSet)
admitRuleSet rawNames = do
  Right parsed <- collectRules parseCandidateRule rawNames | Left err => pure (Left err)
  let sorted = canonicalSortRules parsed
      precEdges = map (\r => (r.lhsHead, filter (/= r.lhsHead) (patFnHeads r.rhs))) sorted
  Right precReach <- pure (buildAcyclicReach precEdges) | Left err => pure (Left err)
  case (sorted, buildPrecOrder precReach) of
    (r :: _, Nothing) => pure (reject r.ruleName (RjPrecedenceCycle r.lhsHead)
                                 "computed precedence ranks fail strict descent")
    (_, mOrd) => do
      let ord = fromMaybe emptyPrecOrder mOrd
      let Nothing = find (\r => not (isLpoGT ord (ruleLhsPat r) r.rhs)) sorted
        | Just r => pure (reject r.ruleName RjNonDecreasing "rule does not strictly decrease under LPO")
      let byHead = indexRulesByHead sorted
      Right () <- checkDefsReentry byHead sorted | Left err => pure (Left err)
      Right () <- pure (checkAdmittedOverlaps ord (map toPatternRule sorted))
        | Left err => pure (Left err)
      pure (Right (MkCheckedRuleSet sorted byHead ord))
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
matchErasedList = foldZip matchErasedArg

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

||| Sealed output certificate constructed ONLY when a rewrite result satisfies
||| the expected result type and (for tail calls) the exact owned parameter ABI.
export
data CheckedOut : (pos : CallPos) -> (expTy : Ty) -> Type where
  CheckedExpr      : (u : UOpId) -> (b : FnBuilder) ->
                     (0 tyOk : (tyOfNode b u == Just expTy) = True) ->
                     CheckedOut ExprPos expTy
  CheckedTailYield : (u : UOpId) -> (b : FnBuilder) ->
                     (0 tyOk : (tyOfNode b u == Just expTy) = True) ->
                     CheckedOut TailPos expTy
  CheckedTailCall  : (fnInfo : FnInfo) -> (uids : List UOpId) -> (b : FnBuilder) ->
                     (0 retOk : (fnInfo.retTy == expTy) = True) ->
                     (0 ownOk : Prelude.all (\(_, m) => m == Owned) fnInfo.paramTys = True) ->
                     (0 argOk : (traverse (tyOfNode b) uids == Just (map Builtin.fst fnInfo.paramTys)) = True) ->
                     CheckedOut TailPos expTy

export
checkedOutValue : CheckedOut pos expTy -> RewriteOut pos
checkedOutValue (CheckedExpr u b _)             = (u, b)
checkedOutValue (CheckedTailYield u b _)        = (YieldValue u, b)
checkedOutValue (CheckedTailCall fi us b _ _ _) = (TailTo fi us, b)

invalidRewriteErr : FC -> String -> FrontErr
invalidRewriteErr fc msg =
  refuse RefUnsupported fc msg "fix rewrite rule emission or disable the offending --rewrite-rule"

mkCheckedVal : FC -> (pos : CallPos) -> (expTy : Ty) -> (u : UOpId) -> (b : FnBuilder) ->
               Either FrontErr (CheckedOut pos expTy)
mkCheckedVal fc pos expTy u b with (tyOfNode b u == Just expTy) proof eq
  _ | True  = Right (case pos of ExprPos => CheckedExpr u b eq; TailPos => CheckedTailYield u b eq)
  _ | False = Left (invalidRewriteErr fc ("rewrite emitted node of unexpected type; expected " ++ show expTy))

mkCheckedTailCall : FC -> (expTy : Ty) -> (fi : FnInfo) -> (uids : List UOpId) -> (b : FnBuilder) ->
                    Either FrontErr (CheckedOut TailPos expTy)
mkCheckedTailCall fc expTy fi uids b with (fi.retTy == expTy) proof rEq
  _ | False = Left (invalidRewriteErr fc ("rewrite tail call return type mismatch; expected " ++ show expTy))
  _ | True with (Prelude.all (\(_, m) => m == Owned) fi.paramTys) proof oEq
    _ | False = Left (invalidRewriteErr fc "rewrite tail call requires owned parameters")
    _ | True with (traverse (tyOfNode b) uids == Just (map Builtin.fst fi.paramTys)) proof aEq
      _ | False = Left (invalidRewriteErr fc "rewrite tail call argument types do not match callee ABI")
      _ | True  = Right (CheckedTailCall fi uids b rEq oEq aEq)

bumpStats : (pos : CallPos) -> Bool -> Nat -> RewriteStats -> RewriteStats
bumpStats pos reset steps st =
  { rwAttempts $= S
  , rwBoundaryResets $= (if reset then S else id)
  , rwMatches $= (if steps > 0 then S else id)
  , rwExprRewrites $= (case pos of ExprPos => if steps > 0 then S else id; TailPos => id)
  , rwTailRewrites $= (case pos of TailPos => if steps > 0 then S else id; ExprPos => id)
  , rwStepsNormalized $= (+ steps)
  } st

||| Outcome of budget-free single-site rewriting: distinguishes clean non-match,
||| valid checked rewrite, unordered step, and explicit invalid emission.
public export
data SiteNormResult : (pos : CallPos) -> (expTy : Ty) -> Type where
  SiteRewritten : CheckedOut pos expTy -> ActiveValues -> Nat -> SiteNormResult pos expTy
  SiteNoMatch   : SiteNormResult pos expTy
  SiteUnordered : SiteNormResult pos expTy
  SiteInvalid   : FrontErr -> SiteNormResult pos expTy

-- Substitute runtime pattern variables strictly within the matched `rtSub`.
-- Returns `Nothing` on any unbound pattern variable so an unbound `PVar v`
-- can never collide with a live `UOpId` ordinal `v`.
mutual
  export
  instRtPat : List (Nat, (UOpId, Ty)) -> FOPat -> Maybe FOPat
  instRtPat rtSub (PVar v) = (\(u, _) => PVar (cast u.ordinal)) <$> lookup v rtSub
  instRtPat _ (PConst c) = Just (PConst c)
  instRtPat rtSub (PApp k n es rs) = PApp k n es <$> instRtList rtSub rs

  instRtList : List (Nat, (UOpId, Ty)) -> List FOPat -> Maybe (List FOPat)
  instRtList _ [] = Just []
  instRtList rtSub (p :: ps) = [| instRtPat rtSub p :: instRtList rtSub ps |]

||| Single application kernel for both `ExprPos` and `TailPos`.
||| Budget-free: instantiates `decideLpoGT` under the actual matched substitution
||| and propagates invalid matched-rule emissions explicitly via `SiteInvalid`.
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
        else bindL (stepSite pos admit site act0 b0) $ \case
            SiteNoMatch   => ok (bumpStats pos reset 0 stats0, Nothing)
            SiteUnordered => failE (invalidRewriteErr site.siteFc
                               ("instantiated rewrite step at " ++ show site.callee ++ " failed strict LPO descent"))
            SiteInvalid err => failE err
            SiteRewritten out act1 steps =>
              ok (bumpStats pos reset steps stats0, Just (checkedOutValue out, act1))
  where
    lookupErased : List (Nat, ErasedArg) -> FOPat -> Maybe ErasedArg
    lookupErased sub (PVar v) = lookup v sub
    lookupErased _ _ = Nothing

    mutual
      stepSite : (p : CallPos) -> (Ty -> Bool) -> (curSite : RewriteSite) -> ActiveValues -> FnBuilder ->
                 Core (Either FrontErr (SiteNormResult p curSite.expectedTy))
      stepSite p admit curSite act b =
        tryRules p admit curSite act b (fromMaybe [] (NameMap.lookup curSite.callee rs.byHead))

      tryRules : (p : CallPos) -> (Ty -> Bool) -> (curSite : RewriteSite) -> ActiveValues -> FnBuilder ->
                 List AdmittedRule -> Core (Either FrontErr (SiteNormResult p curSite.expectedTy))
      tryRules _ _ _ _ _ [] = ok SiteNoMatch
      tryRules p admit curSite act b (r :: rest) =
        case matchErasedList r.lhsErased curSite.erasedArgs (MkMatchEnv [] []) >>= \e1 =>
                  matchActiveList admit b act r.lhsRt curSite.rtUids e1 of
          Nothing => tryRules p admit curSite act b rest
          Just env =>
            case (instRtPat env.rtSub (ruleLhsPat r), instRtPat env.rtSub r.rhs) of
              (Just instLhs, Just instRhs) =>
                if not (isLpoGT rs.precOrder instLhs instRhs && patWeight instRhs <= patWeight instLhs)
                  then ok SiteUnordered
                  else bindL (emitRHS p admit curSite.siteFc env.erasedSub env.rtSub curSite.expectedTy r.rhs b act) $
                    \(out, act1, subSteps) => ok (SiteRewritten out act1 (S subSteps))
              _ => ok SiteUnordered

      emitArgs : (Ty -> Bool) -> FC -> List (Nat, ErasedArg) -> List (Nat, (UOpId, Ty)) ->
                 List FOPat -> List Ty -> FnBuilder -> ActiveValues ->
                 Core (Either FrontErr (List UOpId, FnBuilder, ActiveValues, Nat))
      emitArgs _ _ _ _ [] [] b act = ok ([], b, act, 0)
      emitArgs admit fc erSub rtSub (p :: ps) (t :: ts) b act =
        bindL (emitRHS ExprPos admit fc erSub rtSub t p b act) $ \(CheckedExpr u b1 _, act1, s1) =>
        bindL (emitArgs admit fc erSub rtSub ps ts b1 act1) $ \(us, b2, act2, s2) =>
          ok (u :: us, b2, act2, s1 + s2)
      emitArgs _ fc _ _ _ _ _ _ = failE (invalidRewriteErr fc "rewrite emission argument count mismatch")

      emitRHS : (p : CallPos) -> (Ty -> Bool) -> FC -> List (Nat, ErasedArg) -> List (Nat, (UOpId, Ty)) ->
                (wantTy : Ty) -> FOPat -> FnBuilder -> ActiveValues ->
                Core (Either FrontErr (CheckedOut p wantTy, ActiveValues, Nat))
      emitRHS p _ fc _ rtSub wantTy (PVar v) b act = case lookup v rtSub of
        Just (u, ty) =>
          if ty == wantTy
            then pure (map (\chk => (chk, act, 0)) (mkCheckedVal fc p wantTy u b))
            else failE (invalidRewriteErr fc "rewrite variable binding type mismatch")
        Nothing => failE (invalidRewriteErr fc "rewrite RHS references unbound runtime variable")
      emitRHS p _ fc _ _ wantTy (PConst c) b act = case constToUOp c of
        Just cv =>
          if constTy cv == wantTy then
            let (u, b1) = emitConst cv b
            in pure (map (\chk => (chk, recordConstVal b1 u c wantTy act, 0)) (mkCheckedVal fc p wantTy u b1))
          else failE (invalidRewriteErr fc "rewrite constant type mismatch")
        Nothing => failE (invalidRewriteErr fc "rewrite constant cannot be lowered to UOp")
      emitRHS p admit fc erSub rtSub wantTy (PApp KCon cn es rsArgs) b act =
        case traverse (lookupErased erSub) es of
          Nothing => failE (invalidRewriteErr fc ("rewrite constructor " ++ show cn ++ " has unbound erased arg"))
          Just pairs =>
            bindL (hooks.resolveCtor fc cn wantTy) $ \case
              Nothing => failE (invalidRewriteErr fc ("rewrite constructor " ++ show cn ++ " could not be resolved"))
              Just ci =>
                bindL (emitArgs admit fc erSub rtSub rsArgs ci.fieldTys b act) $ \(fUids, b1, act1, sArg) =>
                bindL (pure (emitCon (fcToLoc fc) ci fUids b1)) $ \(u, b2) =>
                  pure (map (\chk => (chk, recordPureCon b2 u cn pairs fUids wantTy act1, sArg)) (mkCheckedVal fc p wantTy u b2))
      emitRHS p admit fc erSub rtSub wantTy (PApp KFun fn es rsArgs) b act =
        case traverse (lookupErased erSub) es of
          Nothing => failE (invalidRewriteErr fc ("rewrite call " ++ show fn ++ " has unbound erased arg"))
          Just pairs =>
            bindL (hooks.resolveFn fc fn (map (.erStat) pairs)) $ \case
              Nothing => failE (invalidRewriteErr fc ("rewrite callee " ++ show fn ++ " could not be resolved"))
              Just fnInfo =>
                if fnInfo.retTy /= wantTy || not (Prelude.all (\(_, m) => m == Owned) fnInfo.paramTys)
                  then failE (invalidRewriteErr fc ("rewrite callee " ++ show fn ++ " ABI mismatch"))
                  else bindL (emitArgs admit fc erSub rtSub rsArgs (map Builtin.fst fnInfo.paramTys) b act) $ \(aUids, b1, act1, sArg) =>
                    bindL (stepSite p admit (MkRewriteSite fc fn pairs aUids wantTy) act1 b1) $ \case
                      SiteRewritten out act2 sNorm => ok (out, act2, sArg + sNorm)
                      SiteInvalid err => failE err
                      SiteUnordered => failE (invalidRewriteErr fc
                                         ("nested rewrite step at " ++ show fn ++ " failed strict LPO descent"))
                      SiteNoMatch => case p of
                        TailPos => pure (map (\chk => (chk, act1, sArg)) (mkCheckedTailCall fc wantTy fnInfo aUids b1))
                        ExprPos => bindL (pure (emitCall (fcToLoc fc) fnInfo aUids b1)) $ \(u, b2) =>
                          pure (map (\chk => (chk, recordPureCall b2 u fn pairs aUids wantTy act1, sArg)) (mkCheckedVal fc ExprPos wantTy u b2))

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

covering
recordSessionApp : Ref RW RewriteSession -> Maybe (List StaticArg) ->
                   (List ErasedArg -> ActiveValues -> ActiveValues) ->
                   Name -> List (Term vs) -> LocalEnv vs -> LowerM ()
recordSessionApp rw mSArgs rec fullN args lenv = do
  sess <- get RW @{rw}
  when (isJust (NameMap.lookup fullN sess.rwPureHeads)) $ do
    Just erArgs <- extractErasedArgs mSArgs fullN args lenv
      | Nothing => put RW @{rw} ({ rwActive := emptyActive } sess)
    put RW @{rw} ({ rwActive := rec erArgs sess.rwActive } sess)
  ok ()

export covering
recordSessionCall : Ref RW RewriteSession -> UOpId -> Name ->
                    List (Term vs) -> List StaticArg -> LocalEnv vs -> List UOpId -> Ty ->
                    FnBuilder -> LowerM ()
recordSessionCall rw uid fullN callArgs sArgs lenv rtUids retTy b =
  recordSessionApp rw (Just sArgs) (\es => recordPureCall b uid fullN es rtUids retTy) fullN callArgs lenv

export covering
recordSessionCon : Ref RW RewriteSession -> UOpId -> Name ->
                   List (Term vs) -> LocalEnv vs -> List UOpId -> Ty -> FnBuilder -> LowerM ()
recordSessionCon rw uid fullN args lenv rtUids retTy b =
  recordSessionApp rw Nothing (\es => recordPureCon b uid fullN es rtUids retTy) fullN args lenv

export
recordSessionConst : Ref RW RewriteSession -> UOpId -> Constant -> Ty -> FnBuilder -> LowerM ()
recordSessionConst rw uid c ty b = do
  sess <- get RW @{rw}
  unless (isNil sess.rwRules.allRules) $
    put RW @{rw} ({ rwActive := recordConstVal b uid c ty sess.rwActive } sess)
  ok ()
