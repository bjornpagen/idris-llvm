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
import Data.DPair
import Data.SortedMap
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.List1
import Data.Maybe
import Data.Nat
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
import Front.Lower.SumType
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
-- 1. Public Callback Interface, Sealed Rules, Boundaries
------------------------------------------------------------------------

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

public export
boundaryOfProps : InstrProps -> Maybe BoundaryKind
boundaryOfProps p =
  case p.ownership of
    IOwnReuse      => Just BReset
    IOwnSuspension => Just BSuspension
    IOwnBorrowRC   => Just BBorrow
    IOwnFrame      => Just BRegion
    IOwnHole       => Just BMemOrder
    _ => if not (canEliminate p.effects) then Just (BEffect p.effects)
         else if p.invalidatesHeapReads then Just BMemOrder
         else Nothing

public export
isGuardInstr : Instruction -> Bool
isGuardInstr (InstGuard {}) = True
isGuardInstr _              = False

public export
boundaryOfNodeAt : Instruction -> Ty -> Maybe BoundaryKind
boundaryOfNodeAt ins ty =
  if isGuardInstr ins then Just BGuard else boundaryOfProps (nodePropsAt ins ty)

||| Classify whether a UOp node crosses a rewrite boundary by deriving
||| directly from A4's authoritative `UOp.Props.nodeProps` (refining
||| `instrProps` with `CastBitcast : TFin _` domain guards).
||| Pure memory-ordering invalidation is `BMemOrder`, distinct from `BEffect effIO`.
public export
boundaryOfNode : UOpNode -> Maybe BoundaryKind
boundaryOfNode nd = boundaryOfNodeAt nd.instr nd.ty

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

||| Single authoritative precedence order producer for LPO comparisons and
||| normalization. Ranks are computed once in O(|V|) from successor counts.
export
record PrecOrder where
  constructor MkPrecOrder
  ordReach : NameMap (NameMap ())
  ordRanks : NameMap Nat

public export
emptyPrecOrder : PrecOrder
emptyPrecOrder = MkPrecOrder NameMap.empty NameMap.empty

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
      ok = Prelude.all (\(f, succs) => Prelude.all (\g => f /= g && rk g < rk f) (NameMap.keys succs))
               (NameMap.toList reach)
  in toMaybe ok (MkPrecOrder reach ranks)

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

||| Region-local active pure UOp producers coupled to their dominating
||| O(1) `ScopeFrontier` so any boundary or intervening untracked step
||| clears active producers before matching.
data ActiveProducer
  = APConst Constant Ty
  | APApp AppKind Name (List ErasedArg) (List UOpId) Ty

export
record ActiveValues where
  constructor MkActiveValues
  actScope  : Maybe ScopeFrontier
  producers : SortedMap UOpId ActiveProducer

export
emptyActive : ActiveValues
emptyActive = MkActiveValues Nothing SortedMap.empty

export
crossBoundary : BoundaryKind -> ActiveValues -> ActiveValues
crossBoundary _ _ = emptyActive

export
applyNodeBoundaryAt : Instruction -> Ty -> ActiveValues -> ActiveValues
applyNodeBoundaryAt ins ty act = maybe act (\bk => crossBoundary bk act) (boundaryOfNodeAt ins ty)

stampScope : FnBuilder -> ActiveValues -> ActiveValues
stampScope b = { actScope := Just (builderFrontier b) }

||| Synchronize dominating scope and step frontier against `FnBuilder` in O(1).
export
syncActive : Bool -> FnBuilder -> ActiveValues -> (Bool, ActiveValues)
syncActive afterStmt b act = case act.actScope of
  Nothing => (False, act)
  Just saved =>
    let mCur = if afterStmt then builderPrevFrontier b else Just (builderFrontier b)
    in case mCur of
         Just cur =>
           if cur == saved then (False, act)
           else let bk = if cur.sfFnName == saved.sfFnName && cur.sfRegionId == saved.sfRegionId
                           then BEffect allEffects else BRegion
                in (True, crossBoundary bk act)
         Nothing => (True, crossBoundary BRegion act)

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
record RewriteHooks (0 world : CheckedWorld) where
  constructor MkRewriteHooks
  resolveFn   : FC -> Name -> List StaticArg -> LowerM {world} (Maybe FnInfo)
  resolveCtor : FC -> Name -> Ty -> LowerM {world} (Maybe CtorInfo)

------------------------------------------------------------------------
-- 2. Complete Enqueue-Marked Fail-Closed Graph Reachability
------------------------------------------------------------------------

enqueueFresh : List Name -> List Name -> NameMap () -> (List Name, NameMap ())
enqueueFresh [] q seen = (q, seen)
enqueueFresh (n :: ns) q seen = case NameMap.lookup n seen of
  Just () => enqueueFresh ns q seen
  Nothing => enqueueFresh ns (n :: q) (NameMap.insert n () seen)

-- A vertex is marked on enqueue, so the number of distinct vertices
-- bounds all removals even for a dense graph. No implicit leaves.
reachIn : NameMap (List Name) -> Nat -> List Name -> Either Name (NameMap ())
reachIn adjacency size starts =
  let (q, seen) = enqueueFresh starts [] NameMap.empty in go size q seen
  where
    go : Nat -> List Name -> NameMap () -> Either Name (NameMap ())
    go _ [] seen = Right seen
    go Z (x :: _) _ = Left x
    go (S k) (x :: xs) seen = do
      Just ns <- pure (NameMap.lookup x adjacency) | Nothing => Left x
      let (q, seen') = enqueueFresh ns xs seen
      go k q seen'

export
reachGraph : (Name -> List Name) -> List Name -> List Name -> Either Name (NameMap ())
reachGraph neighbors universe = reachIn (NameMap.fromList (map (\n => (n, neighbors n)) universe)) (length universe)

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
  let adjacency = foldl addEdges NameMap.empty edges
      rows = NameMap.toList adjacency
  in go (reachIn adjacency (length rows)) rows NameMap.empty
  where
    -- Both endpoints belong to the precedence graph. A head that only
    -- occurs on a right-hand side is a declared sink with rank zero.
    addEdges : NameMap (List Name) -> (Name, List Name) -> NameMap (List Name)
    addEdges rows (u, vs) =
      foldl (\acc, v => NameMap.insertWith (++) v [] acc) (NameMap.insertWith (++) u vs rows) vs

    go : (List Name -> Either Name (NameMap ())) -> List (Name, List Name) -> NameMap (NameMap ()) -> Either RewriteReject (NameMap (NameMap ()))
    go _ [] acc = Right acc
    go close ((u, vs) :: us) acc = case close vs of
      Left stopped => reject u (RjReachabilityIncomplete stopped) ("incomplete reachability at " ++ show stopped)
      Right reached =>
        if isJust (NameMap.lookup u reached)
          then reject u (RjPrecedenceCycle u) ("precedence cycle involving " ++ show u)
          else go close us (NameMap.insert u reached acc)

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
substPat σ@_ = substPatWith (\i => fromMaybe (PVar i) (lookup i σ))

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
  else case NameMap.lookup f ord.ordReach >>= NameMap.lookup g of
    Nothing => NoLpo
    Just () => case isLT (ordRank ord g) (ordRank ord f) of
      Yes lt => YesLpo lt
      No _   => NoLpo

------------------------------------------------------------------------
-- 4a. IntMap-Backed Hash-Consed TermDAG & Shared-DAG Memoized LPO Decision
------------------------------------------------------------------------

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

public export
DAGTable : Type
DAGTable = IntMap NodeKey

public export
record TermDAG where
  constructor MkTermDAG
  nextId : Nat
  tbl    : DAGTable
  dedup  : SortedMap NodeKey Nat

public export
emptyTermDAG : TermDAG
emptyTermDAG = MkTermDAG 0 IntMap.empty SortedMap.empty

internKey : Bool -> NodeKey -> TermDAG -> (Nat, TermDAG)
internKey canDedup nk dag =
  let alloc : (Nat, TermDAG)
      alloc =
        let nid = dag.nextId
            tbl' = IntMap.insert (cast nid) nk dag.tbl
            dedup' = if canDedup then SortedMap.insert nk nid dag.dedup else dag.dedup
        in (nid, MkTermDAG (S nid) tbl' dedup')
  in if not canDedup then alloc
     else case SortedMap.lookup nk dag.dedup of
       Just prev => if IntMap.lookup (cast prev) dag.tbl == Just nk then (prev, dag) else alloc
       Nothing   => alloc

mutual
  internFOPat : FOPat -> TermDAG -> (Nat, TermDAG)
  internFOPat (PVar v) dag = internKey True (NKVar v) dag
  internFOPat (PConst c) dag = internKey (reflexiveConst c) (NKConst c) dag
  internFOPat (PApp k nm es rs) dag =
    let (eIds, dag1) = internArgs es dag
        (rIds, dag2) = internArgs rs dag1
    in internKey True (NKApp k nm eIds rIds) dag2

  internArgs : List FOPat -> TermDAG -> (List Nat, TermDAG)
  internArgs [] dag = ([], dag)
  internArgs (p :: ps) dag =
    let (h, dag1) = internFOPat p dag
        (t, dag2) = internArgs ps dag1
    in (h :: t, dag2)

0 ltPlusLeft : {0 si, i, j : Nat} -> LT si i -> LT (si + j) (i + j)
ltPlusLeft lt = plusLteMonotone lt reflexive

0 ltPlusRight : {0 i, tj, j : Nat} -> LT tj j -> LT (i + tj) (i + j)
ltPlusRight {i} {tj} tjLt = rewrite plusSuccRightSucc i tj in plusLteMonotone reflexive tjLt

0 ltPlusBoth : {0 si, i, tj, j : Nat} -> LT si i -> LT tj j -> LT (si + tj) (i + j)
ltPlusBoth siLt tjLt = transitive (ltPlusLeft siLt) (lteSuccLeft (ltPlusRight tjLt))

mutual
  0 evalDAGKey : PrecOrder -> DAGTable -> (i : Nat) ->
                 ((y : Nat) -> LT y i -> Accessible LT y) -> Maybe NodeKey -> NatPat
  evalDAGKey _   _   _ _   Nothing                  = NPVar 0
  evalDAGKey _   _   _ _   (Just (NKVar v))         = NPVar v
  evalDAGKey _   _   _ _   (Just (NKConst _))       = NPConst
  evalDAGKey ord tbl i rec (Just (NKApp k nm _ rs)) =
    NPApp k (headRk (ordRank ord) k nm) (dagPatKids ord tbl i rec rs)

  0 evalDAGKid : PrecOrder -> DAGTable -> (i : Nat) ->
                 ((y : Nat) -> LT y i -> Accessible LT y) ->
                 (c : Nat) -> Dec (LT c i) -> NatPat
  evalDAGKid ord tbl _ rec c (Yes lt) = dagPatAcc ord tbl c (rec c lt)
  evalDAGKid _   _   _ _   _ (No _)   = NPVar 0

  0 dagPatAcc : PrecOrder -> DAGTable -> (i : Nat) -> Accessible LT i -> NatPat
  dagPatAcc ord tbl i (Access rec) = evalDAGKey ord tbl i rec (IntMap.lookup (cast i) tbl)

  0 dagPatKids : PrecOrder -> DAGTable -> (i : Nat) ->
                 ((y : Nat) -> LT y i -> Accessible LT y) -> List Nat -> List NatPat
  dagPatKids _ _ _ _ [] = []
  dagPatKids ord tbl i rec (c :: cs) =
    evalDAGKid ord tbl i rec c (isLT c i) :: dagPatKids ord tbl i rec cs

mutual
  0 dagPatAccIrrel : (ord : PrecOrder) -> (tbl : DAGTable) -> (i : Nat) ->
                     (a1, a2 : Accessible LT i) ->
                     dagPatAcc ord tbl i a1 = dagPatAcc ord tbl i a2
  dagPatAccIrrel ord tbl i (Access r1) (Access r2) with (IntMap.lookup (cast i) tbl)
    _ | Nothing              = Refl
    _ | Just (NKVar _)       = Refl
    _ | Just (NKConst _)     = Refl
    _ | Just (NKApp k nm _ rs) = cong (NPApp k (headRk (ordRank ord) k nm)) (dagPatKidsIrrel ord tbl i r1 r2 rs)

  0 dagPatKidsIrrel : (ord : PrecOrder) -> (tbl : DAGTable) -> (i : Nat) ->
                      (r1, r2 : (y : Nat) -> LT y i -> Accessible LT y) ->
                      (rs : List Nat) ->
                      dagPatKids ord tbl i r1 rs = dagPatKids ord tbl i r2 rs
  dagPatKidsIrrel _ _ _ _ _ [] = Refl
  dagPatKidsIrrel ord tbl i r1 r2 (c :: cs) with (isLT c i)
    _ | Yes lt = cong2 (::) (dagPatAccIrrel ord tbl c (r1 c lt) (r2 c lt))
                            (dagPatKidsIrrel ord tbl i r1 r2 cs)
    _ | No _   = cong (NPVar 0 ::) (dagPatKidsIrrel ord tbl i r1 r2 cs)

0 dagPat : PrecOrder -> DAGTable -> Nat -> NatPat
dagPat ord tbl i = dagPatAcc ord tbl i (sizeAccessible i)

data BoundedKids : Nat -> List Nat -> Type where
  BKNil  : BoundedKids i []
  BKCons : (c : Nat) -> (0 lt : LT c i) -> BoundedKids i cs -> BoundedKids i (c :: cs)

checkBounded : (i : Nat) -> (cs : List Nat) -> Maybe (BoundedKids i cs)
checkBounded _ [] = Just BKNil
checkBounded i (c :: cs) = case isLT c i of
  Yes lt => BKCons c lt <$> checkBounded i cs
  No _   => Nothing

0 dagPatKidsMap : (ord : PrecOrder) -> (tbl : DAGTable) -> (i : Nat) ->
                  (rec : (y : Nat) -> LT y i -> Accessible LT y) ->
                  {0 cs : List Nat} -> (0 bk : BoundedKids i cs) ->
                  dagPatKids ord tbl i rec cs = map (dagPat ord tbl) cs
dagPatKidsMap _ _ _ _ BKNil = Refl
dagPatKidsMap ord tbl i rec (BKCons c lt rest) with (isLT c i)
  _ | Yes lt'   = cong2 (::) (dagPatAccIrrel ord tbl c (rec c lt') (sizeAccessible c))
                             (dagPatKidsMap ord tbl i rec rest)
  _ | No contra = absurd (contra lt)

0 dagPatAtVar : (ord : PrecOrder) -> (tbl : DAGTable) -> (i, v : Nat) ->
                IntMap.lookup (cast i) tbl = Just (NKVar v) -> dagPat ord tbl i = NPVar v
dagPatAtVar ord tbl i v eq with (sizeAccessible i)
  _ | Access _ = rewrite eq in Refl

0 dagPatAtConst : (ord : PrecOrder) -> (tbl : DAGTable) -> (i : Nat) -> (c : Constant) ->
                  IntMap.lookup (cast i) tbl = Just (NKConst c) -> dagPat ord tbl i = NPConst
dagPatAtConst ord tbl i c eq with (sizeAccessible i)
  _ | Access _ = rewrite eq in Refl

0 dagPatAtApp : (ord : PrecOrder) -> (tbl : DAGTable) -> (i : Nat) ->
                (k : AppKind) -> (nm : Name) -> (es, rs : List Nat) ->
                IntMap.lookup (cast i) tbl = Just (NKApp k nm es rs) ->
                (0 bk : BoundedKids i rs) ->
                dagPat ord tbl i = NPApp k (headRk (ordRank ord) k nm) (map (dagPat ord tbl) rs)
dagPatAtApp ord tbl i k nm es rs eq bk with (sizeAccessible i)
  _ | Access rec = rewrite eq in cong (NPApp k (headRk (ordRank ord) k nm)) (dagPatKidsMap ord tbl i rec bk)

mutual
  checkDenote : (ord : PrecOrder) -> (tbl : DAGTable) -> (i : Nat) -> (p : FOPat) ->
                LpoOpt (dagPat ord tbl i = toNatPat (ordRank ord) p)
  checkDenote ord tbl i p with (IntMap.lookup (cast i) tbl) proof hit
    _ | Nothing = NoLpo
    _ | Just (NKVar v') = case p of
      PVar v => case decEq v' v of
        Yes Refl => YesLpo (dagPatAtVar ord tbl i v hit)
        No _     => NoLpo
      _ => NoLpo
    _ | Just (NKConst c) = case p of
      PConst _ => YesLpo (dagPatAtConst ord tbl i c hit)
      _ => NoLpo
    _ | Just (NKApp k' nm' es rIds) = case p of
      PApp k nm _ rs => case (decEqAppKind k' k, decEq (headRk (ordRank ord) k' nm') (headRk (ordRank ord) k nm), checkBounded i rIds) of
        (Yes Refl, Yes rkEq, Just bk) => case checkDenoteList ord tbl rIds rs of
          YesLpo kidsEq => YesLpo (trans (dagPatAtApp ord tbl i k nm' es rIds hit bk)
                                         (cong2 (NPApp k) rkEq kidsEq))
          NoLpo => NoLpo
        _ => NoLpo
      _ => NoLpo

  checkDenoteList : (ord : PrecOrder) -> (tbl : DAGTable) -> (is : List Nat) -> (ps : List FOPat) ->
                    LpoOpt (map (dagPat ord tbl) is = toNatPatList (ordRank ord) ps)
  checkDenoteList _ _ [] [] = YesLpo Refl
  checkDenoteList ord tbl (i :: is) (p :: ps) =
    case (checkDenote ord tbl i p, checkDenoteList ord tbl is ps) of
      (YesLpo h, YesLpo t) => YesLpo (cong2 (::) h t)
      _ => NoLpo
  checkDenoteList _ _ _ _ = NoLpo

data GtEntry : (0 o : PrecOrder) -> (0 t : DAGTable) -> Type where
  GtYes : {0 o : PrecOrder} -> {0 t : DAGTable} -> (i, j : Nat) -> (0 lt : LpoLT (dagPat o t j) (dagPat o t i)) -> GtEntry o t
  GtNo  : {0 o : PrecOrder} -> {0 t : DAGTable} -> (i, j : Nat) -> GtEntry o t

GtMemo : PrecOrder -> DAGTable -> Type
GtMemo o t = SortedMap (Nat, Nat) (GtEntry o t)

lookupGtMemo : {0 ord : PrecOrder} -> {0 tbl : DAGTable} -> (i, j : Nat) ->
               GtMemo ord tbl -> Maybe (DecLpo (dagPat ord tbl j) (dagPat ord tbl i))
lookupGtMemo i j memo = case SortedMap.lookup (i, j) memo of
  Just (GtYes i' j' lt) => case (decEq i' i, decEq j' j) of
    (Yes Refl, Yes Refl) => Just (IsLpo lt)
    _ => Nothing
  Just (GtNo i' j') => case (decEq i' i, decEq j' j) of
    (Yes Refl, Yes Refl) => Just NotLpo
    _ => Nothing
  Nothing => Nothing

0 mkSameLpo : {0 k1, k2 : AppKind} -> {0 r1, r2 : Nat} -> {0 a, b : List NatPat} ->
              k1 = k2 -> r1 = r2 -> length a = length b -> LexLpoLT b a ->
              AllLpoLT b (NPApp k1 r1 a) -> LpoLT (NPApp k2 r2 b) (NPApp k1 r1 a)
mkSameLpo Refl Refl = LpoSame

saveGt : {0 ord : PrecOrder} -> {0 tbl : DAGTable} -> (i, j : Nat) ->
         DecLpo (dagPat ord tbl j) (dagPat ord tbl i) -> GtMemo ord tbl ->
         (DecLpo (dagPat ord tbl j) (dagPat ord tbl i), GtMemo ord tbl)
saveGt i j r@(IsLpo lt) memo = (r, SortedMap.insert (i, j) (GtYes i j lt) memo)
saveGt i j NotLpo       memo = (NotLpo, SortedMap.insert (i, j) (GtNo i j) memo)

cmpGtAcc : {o : PrecOrder} -> {t : DAGTable} ->
           (i, j : Nat) -> (0 acc : Accessible LT (i + j)) ->
           GtMemo o t -> (DecLpo (dagPat o t j) (dagPat o t i), GtMemo o t)
cmpGtAcc i j (Access rec) state = decide state
  where
    findSub : (0 _ : (y : Nat) -> LT y (i + j) -> Accessible LT y) ->
              {0 xs : List Nat} -> BoundedKids i xs -> GtMemo o t ->
              (LpoOpt (SubWitness (dagPat o t j) (map (dagPat o t) xs)), GtMemo o t)
    findSub _ BKNil st = (NoLpo, st)
    findSub recF (BKCons cx xLT xs) st = case decEq j cx of
      Yes eq => (YesLpo (Left (rewrite eq in Here)), st)
      No _ =>
        let (gtR, st1) = cmpGtAcc cx j (recF (cx + j) (ltPlusLeft {j} xLT)) st
        in case gtR of
          IsLpo sub => (YesLpo (Right (dagPat o t cx ** (Here, sub))), st1)
          NotLpo =>
            let (restR, st2) = findSub recF xs st1
            in case restR of
              YesLpo sw => (YesLpo (subCons sw), st2)
              NoLpo     => (NoLpo, st2)

    checkAll : (0 _ : (y : Nat) -> LT y (i + j) -> Accessible LT y) ->
               {0 xs : List Nat} -> BoundedKids j xs -> GtMemo o t ->
               (LpoOpt (AllLpoLT (map (dagPat o t) xs) (dagPat o t i)), GtMemo o t)
    checkAll _ BKNil st = (YesLpo AllNil, st)
    checkAll recF (BKCons cx xLT xs) st =
      let (hr, st1) = cmpGtAcc i cx (recF (i + cx) (ltPlusRight {i} xLT)) st
      in case hr of
        NotLpo => (NoLpo, st1)
        IsLpo h =>
          let (tr, st2) = checkAll recF xs st1
          in case tr of
            YesLpo rest => (YesLpo (AllCons h rest), st2)
            NoLpo       => (NoLpo, st2)

    checkLex : (0 _ : (y : Nat) -> LT y (i + j) -> Accessible LT y) ->
               {0 xs, ys : List Nat} -> BoundedKids i xs -> BoundedKids j ys -> GtMemo o t ->
               (LpoOpt (LexLpoLT (map (dagPat o t) ys) (map (dagPat o t) xs)), GtMemo o t)
    checkLex recF (BKCons cx xLT xs) (BKCons cy yLT ys) st = case decEq cy cx of
      Yes eq =>
        let (restR, st1) = checkLex recF xs ys st
        in case restR of
          YesLpo rest => (YesLpo (rewrite eq in LexTail rest), st1)
          NoLpo       => (NoLpo, st1)
      No _ =>
        let (gtR, st1) = cmpGtAcc cx cy (recF (cx + cy) (ltPlusBoth xLT yLT)) st
        in case gtR of
          IsLpo h => (YesLpo (LexHead h), st1)
          NotLpo  => (NoLpo, st1)
    checkLex _ _ _ st = (NoLpo, st)

    tryRank : {0 ss : List Nat} -> (k : AppKind) -> (f : Name) ->
              (0 eqI : dagPat o t i = NPApp k (headRk (ordRank o) k f) (map (dagPat o t) ss)) ->
              (kt : AppKind) -> (g : Name) -> {0 ts : List Nat} -> BoundedKids j ts ->
              (0 eqJ : dagPat o t j = NPApp kt (headRk (ordRank o) kt g) (map (dagPat o t) ts)) ->
              GtMemo o t ->
              (DecLpo (dagPat o t j) (dagPat o t i), GtMemo o t)
    tryRank k f eqI kt g bkT eqJ st =
      let rkPrf : LpoOpt (LT (headRk (ordRank o) kt g) (headRk (ordRank o) k f))
          rkPrf = case k of
            KFun => case kt of
              KCon => YesLpo (LTESucc LTEZero)
              KFun => case lookupPrecEdge o f g of
                YesLpo lt => YesLpo (LTESucc lt)
                NoLpo     => NoLpo
            KCon => NoLpo
      in case rkPrf of
        NoLpo => saveGt i j NotLpo st
        YesLpo lt =>
          let (allR, st1) = checkAll rec bkT st
          in case allR of
            YesLpo allP =>
              saveGt i j (IsLpo (rewrite eqI in rewrite eqJ in LpoRank lt (rewrite sym eqI in allP))) st1
            NoLpo =>
              saveGt i j NotLpo st1
    decide : GtMemo o t -> (DecLpo (dagPat o t j) (dagPat o t i), GtMemo o t)
    decide st0 with (lookupGtMemo i j st0)
      _ | Just hit = (hit, st0)
      _ | Nothing with (IntMap.lookup (cast i) t) proof hitI
        _ | Just (NKApp k f e ss) with (checkBounded i ss)
          _ | Just bkS with (findSub rec bkS st0)
            _ | (YesLpo prf, st1) =
              let 0 eqI = dagPatAtApp o t i k f e ss hitI bkS
              in saveGt i j (IsLpo (rewrite eqI in subToLpo prf)) st1
            _ | (NoLpo, st1) with (IntMap.lookup (cast j) t) proof hitJ
              _ | Just (NKVar _) = saveGt i j NotLpo st1
              _ | Just (NKConst c) =
                let 0 eqI = dagPatAtApp o t i k f e ss hitI bkS
                    0 eqJ = dagPatAtConst o t j c hitJ
                in saveGt i j (IsLpo (rewrite eqI in rewrite eqJ in LpoConst)) st1
              _ | Just (NKApp kt g eg ts) =
                let 0 eqI = dagPatAtApp o t i k f e ss hitI bkS in
                case checkBounded j ts of
                  Nothing => saveGt i j NotLpo st1
                  Just bkT =>
                    let 0 eqJ = dagPatAtApp o t j kt g eg ts hitJ bkT in
                    case (decEqAppKind k kt, decEq (headRk (ordRank o) k f) (headRk (ordRank o) kt g)) of
                      (Yes kEq, Yes rkEq) =>
                        if f == g && e == eg then
                          case decEq (length ss) (length ts) of
                            No _ => saveGt i j NotLpo st1
                            Yes lenEq =>
                              let (lexRes, st2) = checkLex rec bkS bkT st1
                              in case lexRes of
                                   NoLpo => saveGt i j NotLpo st2
                                   YesLpo lex =>
                                     let (allRes, st3) = checkAll rec bkT st2
                                     in case allRes of
                                          NoLpo => saveGt i j NotLpo st3
                                          YesLpo allP =>
                                            let 0 pLen = trans (lengthMap ss) (trans lenEq (sym (lengthMap ts)))
                                            in saveGt i j
                                                 (IsLpo (rewrite eqI in rewrite eqJ in mkSameLpo kEq rkEq pLen lex (rewrite sym eqI in allP))) st3
                        else tryRank k f eqI kt g bkT eqJ st1
                      _ => tryRank k f eqI kt g bkT eqJ st1
              _ | Nothing = saveGt i j NotLpo st1
          _ | Nothing = saveGt i j NotLpo st0
        _ | _ = saveGt i j NotLpo st0

transportDecLpo : {0 a, b, s', t' : NatPat} -> (0 _ : a = s') -> (0 _ : b = t') -> DecLpo b a -> DecLpo t' s'
transportDecLpo Refl Refl r = r

||| Authoritative memoized shared-DAG LPO decision over exact `FOPat` terms.
||| Interns both terms into one `IntMap`-backed `TermDAG`, checks frozen
||| denotations post-hoc via `checkDenote`, solves each demanded ordered pair
||| at most once, and uses `decEq` on canonical node IDs for equality.
export
decideLpoDAG : (ord : PrecOrder) -> (s, t : FOPat) ->
               DecLpo (toNatPat (ordRank ord) t) (toNatPat (ordRank ord) s)
decideLpoDAG ord s t =
  let (idS, dag1) = internFOPat s emptyTermDAG
      (idT, dag2) = internFOPat t dag1
      tbl = dag2.tbl
  in case (checkDenote ord tbl idS s, checkDenote ord tbl idT t) of
       (YesLpo eqS, YesLpo eqT) =>
         let (res, _) = cmpGtAcc idS idT (sizeAccessible (idS + idT)) SortedMap.empty
         in transportDecLpo eqS eqT res
       _ => NotLpo

||| Convenience predicate projecting `decideLpoDAG` for callers needing a `Bool`.
public export
isLpoGT : PrecOrder -> (s, t : FOPat) -> Bool
isLpoGT ord s t = case decideLpoDAG ord s t of
  IsLpo _ => True
  NotLpo  => False

||| Two-state first-order unification outcome over the single shared `TermDAG`.
public export
data FOUnifyResult
  = FOUnifyDisjoint
  | FOUnifyUnified (List (Nat, FOPat))

public export
Eq FOUnifyResult where
  FOUnifyDisjoint  == FOUnifyDisjoint  = True
  FOUnifyUnified a == FOUnifyUnified b = a == b
  _ == _ = False

------------------------------------------------------------------------
-- 4b. Unified TermDAG Unification (Small-to-Large UnionFind) & LPO Accessibility
------------------------------------------------------------------------

record ClassRoot where
  constructor MkClassRoot
  crRep     : Nat
  crMembers : List Nat
  crSize    : Nat

record UnionFind where
  constructor MkUnionFind
  ufRoot  : SortedMap Nat Nat
  ufClass : SortedMap Nat ClassRoot

emptyUF : UnionFind
emptyUF = MkUnionFind SortedMap.empty SortedMap.empty

ufFind : UnionFind -> Nat -> Nat
ufFind uf x = fromMaybe x (SortedMap.lookup x uf.ufRoot)

ufClassOf : UnionFind -> Nat -> ClassRoot
ufClassOf uf r = fromMaybe (MkClassRoot r [r] 1) (SortedMap.lookup r uf.ufClass)

ufRep : UnionFind -> Nat -> Nat
ufRep uf x = (ufClassOf uf (ufFind uf x)).crRep

ufUnion : (keepRep : Nat) -> (a : Nat) -> (b : Nat) -> UnionFind -> UnionFind
ufUnion keepRep a b uf =
  let ra = ufFind uf a
      rb = ufFind uf b
  in if ra == rb then uf
     else let ca = ufClassOf uf ra
              cb = ufClassOf uf rb
              (bigId, smallId, big, small) =
                if ca.crSize >= cb.crSize then (ra, rb, ca, cb) else (rb, ra, cb, ca)
              roots' = foldl (\m, mem => SortedMap.insert mem bigId m) uf.ufRoot small.crMembers
              merged = MkClassRoot keepRep (small.crMembers ++ big.crMembers) (big.crSize + small.crSize)
              classes' = SortedMap.insert bigId merged (SortedMap.delete smallId uf.ufClass)
          in MkUnionFind roots' classes'

zipExactNat : List Nat -> List Nat -> Maybe (List (Nat, Nat))
zipExactNat [] [] = Just []
zipExactNat (a :: as) (b :: bs) = ((a, b) ::) <$> zipExactNat as bs
zipExactNat _ _ = Nothing

data UnifyFail = UnifyDisjoint | UnifyIncomplete
data VisitState = Visiting | Done

lookupTermNode : TermDAG -> Nat -> Maybe NodeKey
lookupTermNode dag nid = IntMap.lookup (cast nid) dag.tbl

allNodeIds : Nat -> List Nat
allNodeIds Z = []
allNodeIds (S k) = k :: allNodeIds k

||| Total unification over the single shared `TermDAG` using eager small-to-large
||| `UnionFind`, cycle+topo DFS dispatching on `crRep`, and single-pass bottom-up
||| `foldl` materialization. Returns `Nothing` only if an internal invariant fails.
export
unifyFOTotal : List (FOPat, FOPat) -> Maybe FOUnifyResult
unifyFOTotal eqs0 =
  let (pairs, dag0) = internPairs eqs0 emptyTermDAG
  in case unifyLoop dag0.nextId dag0 pairs emptyUF of
       Left UnifyIncomplete => Nothing
       Left UnifyDisjoint   => Just FOUnifyDisjoint
       Right uf1 =>
         let ids = allNodeIds dag0.nextId
         in case hasCycleAndTopo dag0 uf1 ids of
              Left UnifyIncomplete => Nothing
              Left UnifyDisjoint   => Just FOUnifyDisjoint
              Right topo =>
                case materializeTopo dag0 uf1 ids (reverse topo) of
                  Nothing  => Nothing
                  Just σ@_ => Just (FOUnifyUnified σ)
  where
    internPairs : List (FOPat, FOPat) -> TermDAG -> (List (Nat, Nat), TermDAG)
    internPairs [] dag = ([], dag)
    internPairs ((l, r) :: rest) dag0 =
      let (idL, dag1) = internFOPat l dag0
          (idR, dag2) = internFOPat r dag1
          (more, dag3) = internPairs rest dag2
      in ((idL, idR) :: more, dag3)

    mergeRoots : TermDAG -> Nat -> Nat -> UnionFind -> Either UnifyFail (List (Nat, Nat), UnionFind)
    mergeRoots dag ra rb uf =
      let repA = ufRep uf ra
          repB = ufRep uf rb
      in case (lookupTermNode dag repA, lookupTermNode dag repB) of
           (Just (NKVar _), _) => Right ([], ufUnion repB ra rb uf)
           (_, Just (NKVar _)) => Right ([], ufUnion repA ra rb uf)
           (Just (NKConst c1), Just (NKConst c2)) =>
             if c1 == c2 then Right ([], ufUnion repA ra rb uf) else Left UnifyDisjoint
           (Just (NKApp k1 n1 e1 r1), Just (NKApp k2 n2 e2 r2)) =>
             if k1 /= k2 || n1 /= n2 then Left UnifyDisjoint
             else case (zipExactNat e1 e2, zipExactNat r1 r2) of
               (Just pe, Just pr) => Right (pe ++ pr, ufUnion repA ra rb uf)
               _ => Left UnifyDisjoint
           _ => Left UnifyDisjoint

    unifyLoop : (cls : Nat) -> TermDAG -> List (Nat, Nat) -> UnionFind -> Either UnifyFail UnionFind
    unifyLoop _   _   []               uf = Right uf
    unifyLoop cls dag ((a, b) :: rest) uf =
      let ra = ufFind uf a
          rb = ufFind uf b
      in if ra == rb
           then unifyLoop cls dag rest uf
           else case cls of
             Z    => Left UnifyIncomplete
             S c' => do
               (more, uf1) <- mergeRoots dag ra rb uf
               unifyLoop c' dag (more ++ rest) uf1

    hasCycleAndTopo : TermDAG -> UnionFind -> List Nat -> Either UnifyFail (List Nat)
    hasCycleAndTopo dag uf ids = goRoots (S (2 * dag.nextId)) SortedMap.empty [] ids
      where
        mutual
          dfs : Nat -> Nat -> SortedMap Nat VisitState -> List Nat -> Either UnifyFail (SortedMap Nat VisitState, List Nat)
          dfs Z _ _ _ = Left UnifyIncomplete
          dfs (S k) rawId st topo =
            let r = ufFind uf rawId
                rep = ufRep uf r
            in case SortedMap.lookup r st of
                 Just Done     => Right (st, topo)
                 Just Visiting => Left UnifyDisjoint
                 Nothing =>
                   let st1 = SortedMap.insert r Visiting st in
                   case lookupTermNode dag rep of
                     Just (NKApp _ _ es rs) => do
                       (st2, topo2) <- dfsKids k (es ++ rs) st1 topo
                       Right (SortedMap.insert r Done st2, r :: topo2)
                     Just _ => Right (SortedMap.insert r Done st1, r :: topo)
                     Nothing => Left UnifyIncomplete

          dfsKids : Nat -> List Nat -> SortedMap Nat VisitState -> List Nat -> Either UnifyFail (SortedMap Nat VisitState, List Nat)
          dfsKids _ [] st topo = Right (st, topo)
          dfsKids fuel (ch :: chs) st topo = do
            (st1, topo1) <- dfs fuel ch st topo
            dfsKids fuel chs st1 topo1

        goRoots : Nat -> SortedMap Nat VisitState -> List Nat -> List Nat -> Either UnifyFail (List Nat)
        goRoots _ _ topo [] = Right topo
        goRoots fuel st topo (nid :: rest) = do
          (st1, topo1) <- dfs fuel nid st topo
          goRoots fuel st1 topo1 rest

    materializeTopo : TermDAG -> UnionFind -> List Nat -> List Nat -> Maybe (List (Nat, FOPat))
    materializeTopo dag uf ids childrenFirst = do
      memo <- foldlM step SortedMap.empty childrenFirst
      let vars = mapMaybe (\nid => case lookupTermNode dag nid of
                                     Just (NKVar v) => Just (v, nid)
                                     _ => Nothing) ids
      traverse (\(v, nid) => (v,) <$> SortedMap.lookup (ufFind uf nid) memo) vars
      where
        step : SortedMap Nat FOPat -> Nat -> Maybe (SortedMap Nat FOPat)
        step memo r =
          let rep = ufRep uf r in
          case lookupTermNode dag rep of
            Just (NKVar v)   => Just (SortedMap.insert r (PVar v) memo)
            Just (NKConst c) => Just (SortedMap.insert r (PConst c) memo)
            Just (NKApp kd nm es rs) => do
              ep <- traverse (\ch => SortedMap.lookup (ufFind uf ch) memo) es
              rp <- traverse (\ch => SortedMap.lookup (ufFind uf ch) memo) rs
              Just (SortedMap.insert r (PApp kd nm ep rp) memo)
            Nothing => Nothing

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
             {auto ls : Ref LSt (LowerState world)} ->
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
                         {auto ls : Ref LSt (LowerState world)} -> Name -> List StaticArg -> Core (Maybe Params)
expandErasedStaticArgs rawN sas = walkHeadPi (Just sas) rawN Nothing

||| The opened step has already consumed its own key, if it has one.
covering
extractErasedArgs : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                    {auto ls : Ref LSt (LowerState world)} ->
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
              {auto ls : Ref LSt (LowerState world)} ->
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
checkPureHeadClosure : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                       Name -> List Name -> Core (Either RewriteReject ())
checkPureHeadClosure rName starts = checkClosure rName starts $ \n, gd => do
  -- The totality audit cannot authorize deletion of a checked transfer or crossing.
  safe <- case gd.definition of
    Builtin pfn => pure (primIsPureTotal pfn && isTrustedTotal gd)
    PMDef {} => if !(checksPayload n gd) then pure False else not <$> isCertifiedCrossingHead n
    DCon {} => pure True
    TCon {} => pure True
    _ => pure False
  pure $ if safe && isNothing (classifyKnownFn n) then Right (map fst (refersTo gd))
         else reject rName (RjImpureHead n) ("impure or partial head " ++ show n)

-- A namespace can only rule a definition out, never grant authority.
-- Local rules require exact `PhysicalIdrSrc` module identity in `st.userMods`;
-- only compiler primitives and Builtin.Equal/Refl are allowed outside `owner`.
covering
checkLocalRewriteAuthority : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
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
agreeOn : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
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
                     {auto ls : Ref LSt (LowerState world)} ->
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

||| Total proof-admitted normalization engine driven by well-founded `LpoLT`.
normalizeFO : (ord : PrecOrder) -> (rules : List PatternRule) -> (cur : FOPat) ->
              (0 acc : Accessible LpoLT (toNatPat (ordRank ord) cur)) -> Maybe FOPat
normalizeFO ord rules cur (Access rec) = case stepFO rules cur of
  Nothing   => Just cur
  Just next => case decideLpoDAG ord cur next of
    NotLpo      => Nothing
    IsLpo ltPrf => normalizeFO ord rules next (rec (toNatPat (ordRank ord) next) ltPrf)

||| Total critical-pair overlap checker backed by `unifyFOTotal` and `normalizeFO`.
export
checkAdmittedOverlaps : PrecOrder -> List PatternRule -> Either RewriteReject ()
checkAdmittedOverlaps ord rules = checkOuter rules
  where
    checkPair : PatternRule -> PatternRule -> Either RewriteReject ()
    checkPair r1 r2 =
      let off = S r1.prBinderCount
          l2 = shiftPat off r2.prLhs
          rhs2 = shiftPat off r2.prRhs
      in go (nonVarContexts (r1.prName /= r2.prName) r1.prLhs) l2 rhs2
      where
        go : List (FOPat, FOPat -> FOPat) -> FOPat -> FOPat -> Either RewriteReject ()
        go [] _ _ = Right ()
        go ((sub, ctx) :: rest) l2 rhs2 = case unifyFOTotal [(sub, l2)] of
          Just FOUnifyDisjoint => go rest l2 rhs2
          Nothing =>
            reject r1.prName (RjOverlapUnknown r2.prName)
              ("unification inconclusive checking overlap with " ++ show r2.prName)
          Just (FOUnifyUnified mgu) =>
            let cp1 = substPat mgu r1.prRhs
                cp2 = substPat mgu (ctx rhs2)
            in case (normalizeFO ord rules cp1 (lpoAcc (toNatPat (ordRank ord) cp1)),
                     normalizeFO ord rules cp2 (lpoAcc (toNatPat (ordRank ord) cp2))) of
              (Just nf1, Just nf2) =>
                if nf1 == nf2 then go rest l2 rhs2
                else reject r1.prName (RjUnjoinableOverlap r2.prName)
                       ("non-joinable critical pair with " ++ show r2.prName)
              _ => reject r1.prName (RjOverlapUnknown r2.prName)
                     ("critical pair normalization inconclusive with " ++ show r2.prName)

    checkInner : PatternRule -> List PatternRule -> Either RewriteReject ()
    checkInner _ [] = Right ()
    checkInner r1 (r2 :: rest) = case checkPair r1 r2 of
      Right () => checkInner r1 rest
      failRes  => failRes

    checkOuter : List PatternRule -> Either RewriteReject ()
    checkOuter [] = Right ()
    checkOuter (r1 :: rest) = case checkInner r1 rules of
      Right () => checkOuter rest
      failRes  => failRes

export covering
admitRuleSet : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
               {auto ls : Ref LSt (LowerState world)} ->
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

||| Parameter ownership modes a rewritten tail call may forward without
||| introducing borrow-lifetime evidence. Admits `Owned` and linear `Unique`
||| (matching `RuleBinder.OnceArg`), strictly rejects `Borrow`.
public export
passableParamMode : OwnershipMode -> Bool
passableParamMode Owned  = True
passableParamMode Unique = True
passableParamMode Borrow = False

||| Sealed output certificate constructed ONLY when a rewrite result satisfies
||| the expected result type and (for tail calls) function-return placement and
||| a non-borrowed parameter ABI (`Owned`/`Unique`).
export
data CheckedOut : (pos : CallDest) -> (expTy : Ty) -> Type where
  CheckedExpr      : (u : UOpId) -> (b : FnBuilder) ->
                     (0 tyOk : (tyOfNode b u == Just expTy) = True) ->
                     CheckedOut DestExpr expTy
  CheckedTailYield : (u : UOpId) -> (b : FnBuilder) ->
                     (0 tyOk : (tyOfNode b u == Just expTy) = True) ->
                     CheckedOut DestTail expTy
  CheckedTailCall  : (fnInfo : FnInfo) -> (uids : List UOpId) -> (b : FnBuilder) ->
                     (0 inFn : returnsFromFn b = True) ->
                     (0 retOk : (fnInfo.retTy == expTy) = True) ->
                     (0 ownOk : Prelude.all (\(_, m) => passableParamMode m) fnInfo.paramTys = True) ->
                     (0 argOk : (traverse (tyOfNode b) uids == Just (map Builtin.fst fnInfo.paramTys)) = True) ->
                     CheckedOut DestTail expTy

export
checkedOutValue : CheckedOut pos expTy -> CallOut pos
checkedOutValue (CheckedExpr u b _)               = (u, b)
checkedOutValue (CheckedTailYield u b _)          = (YieldValue u, b)
checkedOutValue (CheckedTailCall fi us b _ _ _ _) = (TailTo fi us, b)

invalidRewriteErr : FC -> String -> FrontErr
invalidRewriteErr fc msg =
  refuse RefUnsupported fc msg "fix rewrite rule emission or disable the offending --rewrite-rule"

mkCheckedVal : FC -> (pos : CallDest) -> (expTy : Ty) -> (u : UOpId) -> (b : FnBuilder) ->
               Either FrontErr (CheckedOut pos expTy)
mkCheckedVal fc pos expTy u b with (tyOfNode b u == Just expTy) proof eq
  _ | True  = Right (case pos of DestExpr => CheckedExpr u b eq; DestTail => CheckedTailYield u b eq)
  _ | False = Left (invalidRewriteErr fc ("rewrite emitted node of unexpected type; expected " ++ show expTy))

mkCheckedTailCall : FC -> (expTy : Ty) -> (fi : FnInfo) -> (uids : List UOpId) -> (b : FnBuilder) ->
                    Either FrontErr (CheckedOut DestTail expTy)
mkCheckedTailCall fc expTy fi uids b with (returnsFromFn b) proof inFn
  _ | False = Left (invalidRewriteErr fc "rewrite tail call requires a function return region")
  _ | True with (fi.retTy == expTy) proof rEq
    _ | False = Left (invalidRewriteErr fc ("rewrite tail call return type mismatch; expected " ++ show expTy))
    _ | True with (Prelude.all (\(_, m) => passableParamMode m) fi.paramTys) proof oEq
      _ | False = Left (invalidRewriteErr fc "rewrite tail call rejects borrowed parameters")
      _ | True with (traverse (tyOfNode b) uids == Just (map Builtin.fst fi.paramTys)) proof aEq
        _ | False = Left (invalidRewriteErr fc "rewrite tail call argument types do not match callee ABI")
        _ | True  = Right (CheckedTailCall fi uids b inFn rEq oEq aEq)

||| Outcome of single-site rewriting: distinguishes clean non-match,
||| valid checked rewrite, and explicit invalid emission.
public export
data SiteNormResult : (pos : CallDest) -> (expTy : Ty) -> Type where
  SiteRewritten : CheckedOut pos expTy -> ActiveValues -> Nat -> SiteNormResult pos expTy
  SiteNoMatch   : SiteNormResult pos expTy
  SiteInvalid   : FrontErr -> SiteNormResult pos expTy

||| Single application kernel for both `DestExpr` and `DestTail`.
||| Returns `(boundaryReset, stepsApplied, result)`. Rules are already proved
||| strictly LPO-decreasing and non-weight-expanding at admission time.
covering
applyRewriteKernelChk : {0 world : CheckedWorld} -> (pos : CallDest) -> CheckedRuleSet -> RewriteHooks world ->
                        ActiveValues -> (site : RewriteSite) -> FnBuilder ->
                        LowerM {world} (Bool, Nat, Maybe (CheckedOut pos site.expectedTy, ActiveValues))
applyRewriteKernelChk pos rs hooks rawAct site b0 = do
  let (reset, act0) = syncActive False b0 rawAct
  if isNil rs.allRules || requiresPassage site.callee || not (all (isJust . tyOfNode b0) site.rtUids)
    then ok (reset, 0, Nothing)
    else do
      st <- get LSt
      let admit = isFirstOrderUOpTy {nextId = Just (registryNextSum st.sumReg)} (sumInfosMap st.sumReg)
      if not (admit site.expectedTy)
        then ok (reset, 0, Nothing)
        else bindL (stepSite pos admit site act0 b0) $ \case
            SiteNoMatch   => ok (reset, 0, Nothing)
            SiteInvalid err => failE err
            SiteRewritten out act1 steps => ok (reset, steps, Just (out, act1))
  where
    lookupErased : List (Nat, ErasedArg) -> FOPat -> Maybe ErasedArg
    lookupErased sub (PVar v) = lookup v sub
    lookupErased _ _ = Nothing

    mutual
      stepSite : (p : CallDest) -> (Ty -> Bool) -> (curSite : RewriteSite) -> ActiveValues -> FnBuilder ->
                 Core (Either FrontErr (SiteNormResult p curSite.expectedTy))
      stepSite p admit curSite act b =
        tryRules p admit curSite act b (fromMaybe [] (NameMap.lookup curSite.callee rs.byHead))

      tryRules : (p : CallDest) -> (Ty -> Bool) -> (curSite : RewriteSite) -> ActiveValues -> FnBuilder ->
                 List AdmittedRule -> Core (Either FrontErr (SiteNormResult p curSite.expectedTy))
      tryRules _ _ _ _ _ [] = ok SiteNoMatch
      tryRules p admit curSite act b (r :: rest) =
        case matchErasedList r.lhsErased curSite.erasedArgs (MkMatchEnv [] []) >>= \e1 =>
                  matchActiveList admit b act r.lhsRt curSite.rtUids e1 of
          Nothing => tryRules p admit curSite act b rest
          Just env =>
            bindL (emitRHS p admit curSite.siteFc env.erasedSub env.rtSub curSite.expectedTy r.rhs b act) $
              \(out, act1, subSteps) => ok (SiteRewritten out act1 (S subSteps))

      emitArgs : (Ty -> Bool) -> FC -> List (Nat, ErasedArg) -> List (Nat, (UOpId, Ty)) ->
                 List FOPat -> List Ty -> FnBuilder -> ActiveValues ->
                 Core (Either FrontErr (List UOpId, FnBuilder, ActiveValues, Nat))
      emitArgs _ _ _ _ [] [] b act = ok ([], b, act, 0)
      emitArgs admit fc erSub rtSub (p :: ps) (t :: ts) b act =
        bindL (emitRHS DestExpr admit fc erSub rtSub t p b act) $ \(CheckedExpr u b1 _, act1, s1) =>
        bindL (emitArgs admit fc erSub rtSub ps ts b1 act1) $ \(us, b2, act2, s2) =>
          ok (u :: us, b2, act2, s1 + s2)
      emitArgs _ fc _ _ _ _ _ _ = failE (invalidRewriteErr fc "rewrite emission argument count mismatch")

      emitRHS : (p : CallDest) -> (Ty -> Bool) -> FC -> List (Nat, ErasedArg) -> List (Nat, (UOpId, Ty)) ->
                (wantTy : Ty) -> FOPat -> FnBuilder -> ActiveValues ->
                Core (Either FrontErr (CheckedOut p wantTy, ActiveValues, Nat))
      emitRHS p _ fc _ rtSub wantTy (PVar v) b act = case lookup v rtSub of
        Just (u, ty) =>
          if ty == wantTy
            then pure (map (\chk => (chk, act, 0)) (mkCheckedVal fc p wantTy u b))
            else failE (invalidRewriteErr fc "rewrite variable binding type mismatch")
        Nothing => failE (invalidRewriteErr fc "rewrite RHS references unbound runtime variable")
      emitRHS p _ fc _ _ wantTy (PConst c) b act =
        bindL (lowerConstant fc c b) $ \lc =>
          if constTy lc.constVal == wantTy then
            pure (map (\chk => (chk, recordConstVal lc.constBuilder lc.constUid c wantTy act, 0))
                      (mkCheckedVal fc p wantTy lc.constUid lc.constBuilder))
          else failE (invalidRewriteErr fc "rewrite constant type mismatch")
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
                if fnInfo.retTy /= wantTy || not (Prelude.all (\(_, m) => passableParamMode m) fnInfo.paramTys)
                  then failE (invalidRewriteErr fc ("rewrite callee " ++ show fn ++ " ABI mismatch"))
                  else bindL (emitArgs admit fc erSub rtSub rsArgs (map Builtin.fst fnInfo.paramTys) b act) $ \(aUids, b1, act1, sArg) =>
                    bindL (stepSite p admit (MkRewriteSite fc fn pairs aUids wantTy) act1 b1) $ \case
                      SiteRewritten out act2 sNorm => ok (out, act2, sArg + sNorm)
                      SiteInvalid err => failE err
                      SiteNoMatch => case p of
                        DestTail => pure (map (\chk => (chk, act1, sArg)) (mkCheckedTailCall fc wantTy fnInfo aUids b1))
                        DestExpr => bindL (pure (emitCall (fcToLoc fc) fnInfo aUids b1)) $ \(u, b2) =>
                          pure (map (\chk => (chk, recordPureCall b2 u fn pairs aUids wantTy act1, sArg)) (mkCheckedVal fc DestExpr wantTy u b2))

||| Single application kernel for both `DestExpr` and `DestTail`.
||| Returns `(boundaryReset, stepsApplied, result)`. Rules are already proved
||| strictly LPO-decreasing and non-weight-expanding at admission time.
export covering
applyRewriteKernel : {0 world : CheckedWorld} -> (pos : CallDest) -> CheckedRuleSet -> RewriteHooks world ->
                     ActiveValues -> (site : RewriteSite) -> FnBuilder ->
                     LowerM {world} (Bool, Nat, Maybe (CallOut pos, ActiveValues))
applyRewriteKernel pos rs hooks rawAct site b0 =
  map (map (\(r, s, m) => (r, s, map (\(out, a) => (checkedOutValue out, a)) m)))
      (applyRewriteKernelChk pos rs hooks rawAct site b0)

||| Single callback entrypoint delegating directly to `applyRewriteKernel`.
export covering
tryCheckedRewrite : {0 world : CheckedWorld} -> (pos : CallDest) -> CheckedRuleSet -> RewriteHooks world ->
                    ActiveValues -> RewriteSite -> FnBuilder ->
                    LowerM {world} (Maybe (CallOut pos, ActiveValues))
tryCheckedRewrite pos rs hooks act site b0 =
  map (map (\(_, _, r) => r)) (applyRewriteKernel pos rs hooks act site b0)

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

export
initRewriteSession : CheckedRuleSet -> RewriteSession
initRewriteSession rs =
  let heads = foldl (\m, r => foldl (\acc, h => NameMap.insert h () acc) m (patAllHeads (ruleLhsPat r)))
                    NameMap.empty rs.allRules
  in MkRewriteSession rs heads emptyActive

export covering
resolveAndAdmitRules : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                       {auto ls : Ref LSt (LowerState world)} ->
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
runSessionRewrite : (pos : CallDest) -> {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                    {auto ls : Ref LSt (LowerState world)} -> Ref RW RewriteSession -> RewriteHooks world ->
                    FC -> Name -> List (Term vs) -> List StaticArg -> LocalEnv vs ->
                    List UOpId -> Ty -> FnBuilder -> Core (Either FrontErr (Maybe (CallOut pos)))
runSessionRewrite pos rw hooks fc fullN callArgs sArgs lenv rtUids expTy b0 = do
  sess <- get RW @{rw}
  if isNil sess.rwRules.allRules then ok Nothing else do
    Just erArgs <- case NameMap.lookup fullN sess.rwRules.byHead of
                     Nothing => pure Nothing
                     Just _ => extractErasedArgs (Just sArgs) fullN callArgs lenv
      | Nothing => let (_, act0) = syncActive False b0 sess.rwActive
                   in put RW @{rw} ({ rwActive := stampScope b0 act0 } sess) >> ok Nothing
    bindL (applyRewriteKernelChk pos sess.rwRules hooks sess.rwActive (MkRewriteSite fc fullN erArgs rtUids expTy) b0) $ \(_, _, res) => case res of
      Nothing => let (_, act0) = syncActive False b0 sess.rwActive
                 in put RW @{rw} ({ rwActive := stampScope b0 act0 } sess) >> ok Nothing
      Just (out, act1) => do
        let nextAct = case pos of DestExpr => act1; DestTail => emptyActive
        put RW @{rw} ({ rwActive := nextAct } sess)
        ok (Just (checkedOutValue out))

covering
recordSessionApp : {0 world : CheckedWorld} -> Ref RW RewriteSession -> Maybe (List StaticArg) ->
                   (List ErasedArg -> ActiveValues -> ActiveValues) ->
                   Name -> List (Term vs) -> LocalEnv vs -> LowerM {world} ()
recordSessionApp rw mSArgs rec fullN args lenv = do
  sess <- get RW @{rw}
  when (isJust (NameMap.lookup fullN sess.rwPureHeads)) $ do
    Just erArgs <- extractErasedArgs mSArgs fullN args lenv
      | Nothing => put RW @{rw} ({ rwActive := emptyActive } sess)
    put RW @{rw} ({ rwActive := rec erArgs sess.rwActive } sess)
  ok ()

export covering
recordSessionCall : {0 world : CheckedWorld} -> Ref RW RewriteSession -> UOpId -> Name ->
                    List (Term vs) -> List StaticArg -> LocalEnv vs -> List UOpId -> Ty ->
                    FnBuilder -> LowerM {world} ()
recordSessionCall rw uid fullN callArgs sArgs lenv rtUids retTy b =
  recordSessionApp rw (Just sArgs) (\es => recordPureCall b uid fullN es rtUids retTy) fullN callArgs lenv

export covering
recordSessionCon : {0 world : CheckedWorld} -> Ref RW RewriteSession -> UOpId -> Name ->
                   List (Term vs) -> LocalEnv vs -> List UOpId -> Ty -> FnBuilder -> LowerM {world} ()
recordSessionCon rw uid fullN args lenv rtUids retTy b =
  recordSessionApp rw Nothing (\es => recordPureCon b uid fullN es rtUids retTy) fullN args lenv

export
recordSessionConst : {0 world : CheckedWorld} -> Ref RW RewriteSession -> UOpId -> Constant -> Ty -> FnBuilder -> LowerM {world} ()
recordSessionConst rw uid c ty b = do
  sess <- get RW @{rw}
  unless (isNil sess.rwRules.allRules) $
    put RW @{rw} ({ rwActive := recordConstVal b uid c ty sess.rwActive } sess)
  ok ()
