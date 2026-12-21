-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Proof-checked, compiler-native local rewrites over real elaborated
||| declarations and region-local dominating UOp SSA values.
|||
||| Authority comes solely from `Core.Context.Defs` and
||| `Front.Lower.Audit.isProofTermTrusted`: no `defs.typeHints` scanning,
||| no carrier-name spelling authority, no caller-supplied trust Booleans,
||| and no partial graph reachability on fuel exhaustion.
module Front.Lower.CheckedRewrite

import Algebra
import Core.Context
import Core.Core
import Core.Env
import Core.FC
import Core.Name
import Core.Name.Ident
import Core.Name.Namespace
import Core.Name.Scoped
import Core.Primitives.Names
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Data.List
import Data.List1
import Data.Maybe
import Data.String
import Front.Builder
import Front.Diag
import Front.Lower.Audit
import Front.Lower.Env
import Front.Lower.FnSig
import Front.Lower.State
import Front.Lower.Unify
import Front.Prims.Hooks
import Front.Prims.Types
import Libraries.Data.IntMap
import Libraries.Data.NameMap
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

------------------------------------------------------------------------
-- 1. Public Callback Interface, Sealed Rules & Diagnostics
------------------------------------------------------------------------

||| Unified expression and tail lowering position so callers share one
||| rewrite entrypoint without duplicating call-path matchers.
public export
data CallPos = ExprPos | TailPos

public export
RewriteOut : CallPos -> Type
RewriteOut ExprPos = (UOpId, FnBuilder)
RewriteOut TailPos = RegionEnd

||| Semantic boundaries across which nested UOp pattern matching is refused.
public export
data BoundaryKind = BRegion | BGuard | BReset | BSuspension | BBorrow | BEffect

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
  eqFOPat (PConst a) (PConst b) = identicalConstants a b
  eqFOPat _ _ = False

  eqFOPatList : List FOPat -> List FOPat -> Bool
  eqFOPatList [] [] = True
  eqFOPatList (x :: xs) (y :: ys) = eqFOPat x y && eqFOPatList xs ys
  eqFOPatList _ _ = False

public export
Eq FOPat where
  (==) = eqFOPat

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
  rhsWeight   : Nat

||| Sealed validated rule environment. Cannot be forged with caller Booleans.
export
data CheckedRuleSet : Type where
  MkCheckedRuleSet : List AdmittedRule -> CheckedRuleSet

public export
emptyRuleSet : CheckedRuleSet
emptyRuleSet = MkCheckedRuleSet []

export
admittedRuleNames : CheckedRuleSet -> List Name
admittedRuleNames (MkCheckedRuleSet rs) = map (.ruleName) rs

||| Region-local active pure UOp producers. Cleared across every semantic boundary
||| (`BRegion`, `BGuard`, `BReset`, `BSuspension`, `BBorrow`, `BEffect`).
data ActiveProducer
  = APConst Constant Ty
  | APApp AppKind Name (List ClosedTerm) (List StaticArg) (List UOpId) Ty

export
record ActiveValues where
  constructor MkActiveValues
  producers : IntMap ActiveProducer

export
emptyActive : ActiveValues
emptyActive = MkActiveValues IntMap.empty

export
crossBoundary : BoundaryKind -> ActiveValues -> ActiveValues
crossBoundary _ _ = emptyActive

export
recordConstVal : UOpId -> Constant -> Ty -> ActiveValues -> ActiveValues
recordConstVal u c ty = { producers $= IntMap.insert (cast u) (APConst c ty) }

export
recordPureCon : UOpId -> Name -> List ClosedTerm -> List StaticArg -> List UOpId -> Ty -> ActiveValues -> ActiveValues
recordPureCon u nm eArgs sArgs rUids ty = { producers $= IntMap.insert (cast u) (APApp KCon nm eArgs sArgs rUids ty) }

export
recordPureCall : UOpId -> Name -> List ClosedTerm -> List StaticArg -> List UOpId -> Ty -> ActiveValues -> ActiveValues
recordPureCall u nm eArgs sArgs rUids ty = { producers $= IntMap.insert (cast u) (APApp KFun nm eArgs sArgs rUids ty) }

public export
record RewriteSite where
  constructor MkRewriteSite
  siteFc     : FC
  callee     : Name
  erasedArgs : List ClosedTerm
  staticArgs : List StaticArg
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

||| Enqueue-marked BFS over a finite graph. Every vertex is marked in `seen`
||| before entering the worklist, so each reachable vertex is popped at most
||| once even on complete graphs (`K_V`). If `budget` is exhausted while work
||| remains, returns `Left` (fail-closed) rather than a partial visited set.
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

||| Monadic enqueue-marked fail-closed BFS shared by purity and re-entry checks.
covering
bfsCoreComplete : {auto c : Ref Ctxt Defs} ->
                  (Name -> Core (Either RewriteReject (List Name))) ->
                  Nat -> Name -> List Name -> Core (Either RewriteReject (NameMap ()))
bfsCoreComplete step budget rName starts = do
  fullStarts <- traverse toFullNames starts
  let (q0, seen0) = enqueueFresh fullStarts [] NameMap.empty
  go budget q0 seen0
  where
    go : Nat -> List Name -> NameMap () -> Core (Either RewriteReject (NameMap ()))
    go _ [] seen = pure (Right seen)
    go Z (x :: _) _ = pure (reject rName (RjReachabilityIncomplete x) ("incomplete reachability at " ++ show x))
    go (S k) (x :: xs) seen = do
      Right nbrs <- step x | Left err => pure (Left err)
      fullNbrs <- traverse toFullNames nbrs
      let (q1, seen1) = enqueueFresh fullNbrs xs seen
      go k q1 seen1

||| Build the transitive reachability map of a directed graph while rejecting
||| any cycle or incomplete traversal in one enqueue-marked pass.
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

public export
checkGraphAcyclic : List (Name, List Name) -> Either RewriteReject ()
checkGraphAcyclic = map (const ()) . buildAcyclicReach

||| Pure re-entry cycle check over an explicit callee graph (exposed for dense-DAG witnesses).
public export
checkReentryGraph : (Name -> List Name) -> Nat -> List Name -> List (Name, List Name) -> Either RewriteReject ()
checkReentryGraph callees budget lhsHeads ruleRhs = go ruleRhs
  where
    lhsMap : NameMap ()
    lhsMap = foldl (\m, h => NameMap.insert h () m) NameMap.empty lhsHeads

    hitLhs : NameMap () -> List Name -> Maybe Name
    hitLhs _ [] = Nothing
    hitLhs reached (h :: hs) = if isJust (NameMap.lookup h reached) then Just h else hitLhs reached hs

    go : List (Name, List Name) -> Either RewriteReject ()
    go [] = Right ()
    go ((rName, starts) :: rest) = case reachComplete callees budget starts of
      Left stopped => reject rName (RjReachabilityIncomplete stopped) ("incomplete re-entry traversal at " ++ show stopped)
      Right reached => case hitLhs reached (NameMap.keys lhsMap) of
        Just cyc => reject rName (RjReentryCycle cyc) ("re-entry cycle back to rule head " ++ show cyc)
        Nothing  => go rest

------------------------------------------------------------------------
-- 3. Exhaustive Primitive Purity & First-Order Type Classification
------------------------------------------------------------------------

isSafeCastPrim : PrimType -> PrimType -> Bool
isSafeCastPrim WorldType  _          = False
isSafeCastPrim _          WorldType  = False
isSafeCastPrim StringType StringType = True
isSafeCastPrim StringType _          = False
isSafeCastPrim DoubleType DoubleType = True
isSafeCastPrim DoubleType StringType = True
isSafeCastPrim DoubleType _          = False
isSafeCastPrim _          _          = True

||| Exhaustive purity and totality classification over every `PrimFn`.
||| Zero wildcard-true fallbacks: every crashing or partial primitive is `False`.
public export
primIsPureTotal : PrimFn ar -> Bool
primIsPureTotal (Add _)       = True
primIsPureTotal (Sub _)       = True
primIsPureTotal (Mul _)       = True
primIsPureTotal (Div _)       = False
primIsPureTotal (Mod _)       = False
primIsPureTotal (Neg _)       = True
primIsPureTotal (ShiftL _)    = True
primIsPureTotal (ShiftR _)    = True
primIsPureTotal (BAnd _)      = True
primIsPureTotal (BOr _)       = True
primIsPureTotal (BXOr _)      = True
primIsPureTotal (LT _)        = True
primIsPureTotal (LTE _)       = True
primIsPureTotal (EQ _)        = True
primIsPureTotal (GTE _)       = True
primIsPureTotal (GT _)        = True
primIsPureTotal StrLength     = True
primIsPureTotal StrHead       = False
primIsPureTotal StrTail       = False
primIsPureTotal StrIndex      = False
primIsPureTotal StrCons       = True
primIsPureTotal StrAppend     = True
primIsPureTotal StrReverse    = True
primIsPureTotal StrSubstr     = True
primIsPureTotal DoubleExp     = True
primIsPureTotal DoubleLog     = True
primIsPureTotal DoublePow     = True
primIsPureTotal DoubleSin     = True
primIsPureTotal DoubleCos     = True
primIsPureTotal DoubleTan     = True
primIsPureTotal DoubleASin    = True
primIsPureTotal DoubleACos    = True
primIsPureTotal DoubleATan    = True
primIsPureTotal DoubleSqrt    = True
primIsPureTotal DoubleFloor   = True
primIsPureTotal DoubleCeiling = True
primIsPureTotal (Cast a b)    = isSafeCastPrim a b
primIsPureTotal BelieveMe     = False
primIsPureTotal Crash         = False

||| Recursive post-specialization first-order value check on lowered `UOp.Types.Ty`.
||| Rejects closures, memos, mutable cells, buffers, builders, capability tokens,
||| and any sum/product transitively containing them.
public export
isFirstOrderUOpTy : IntMap SumInfo -> Ty -> Bool
isFirstOrderUOpTy sums ty = isJust (check (S (length (IntMap.keys sums))) [] ty)
  where
    mutual
      check : Nat -> List Nat -> Ty -> Maybe (List Nat)
      check fuel seen (TVec _ e)    = check fuel seen e
      check fuel seen (TArray _ e)  = check fuel seen e
      check fuel seen (TLArray _ e) = check fuel seen e
      check fuel seen (TProd fs)    = checkList fuel seen fs
      check Z _ (TSum _)            = Nothing
      check (S fuel) seen (TSum sid) =
        if elem sid seen then Just seen
        else case IntMap.lookup (cast sid) sums of
          Nothing => Nothing
          Just si => checkCtors fuel (sid :: seen) si.ctors
      check _ seen TBig = Just seen
      check _ seen TStr = Just seen
      check _ seen t =
        if isUnboxedScalar t && not (isStrictlyLinearTy t) then Just seen else Nothing

      checkList : Nat -> List Nat -> List Ty -> Maybe (List Nat)
      checkList _ seen [] = Just seen
      checkList fuel seen (t :: ts) = check fuel seen t >>= \seen1 => checkList fuel seen1 ts

      checkCtors : Nat -> List Nat -> List CtorInfo -> Maybe (List Nat)
      checkCtors _ seen [] = Just seen
      checkCtors fuel seen (c :: cs) = checkList fuel seen c.fieldTys >>= \seen1 => checkCtors fuel seen1 cs

isEqualityTyCon : Name -> Bool
isEqualityTyCon n = n == NS builtinNS (knownUN KEqual) || n == NS builtinNS (knownUN KHomoEq)

isAnyEqTyCon : Name -> Bool
isAnyEqTyCon n = isEqualityTyCon n || n == NS builtinNS (knownUN KHeteroEq)

-- Conservative first-order source type check for runtime rule binders (structurally total).
isFirstOrderTyHead : Name -> Bool
isFirstOrderTyHead tn =
  if isAnyEqTyCon tn then False
  else case classifyTyConName tn of
    Just STIO              => False
    Just STIORes           => False
    Just STArrayData       => False
    Just STMut             => False
    Just STBuffer          => False
    Just STOSClock         => False
    Just STHandle          => False
    Just STRefuseFinalizer => False
    Just STRefuseThread    => False
    _                      => True

mutual
  isFirstOrderTermTy : Term vs -> Bool
  isFirstOrderTermTy (Bind _ _ (Pi {}) _)        = False
  isFirstOrderTermTy (TDelayed {})               = False
  isFirstOrderTermTy (TDelay {})                 = False
  isFirstOrderTermTy (TForce {})                 = False
  isFirstOrderTermTy (Meta {})                   = False
  isFirstOrderTermTy (PrimVal _ (PrT WorldType)) = False
  isFirstOrderTermTy (PrimVal _ (PrT _))         = True
  isFirstOrderTermTy (Local {})                  = True
  isFirstOrderTermTy (As _ _ _ p)                = isFirstOrderTermTy p
  isFirstOrderTermTy (Erased _ (Dotted t))       = isFirstOrderTermTy t
  isFirstOrderTermTy (Ref _ (TyCon _) tn)        = isFirstOrderTyHead tn
  isFirstOrderTermTy (App _ f a)                 = isFirstOrderAppHead f && isFirstOrderTermTy a
  isFirstOrderTermTy _                           = False

  isFirstOrderAppHead : Term vs -> Bool
  isFirstOrderAppHead (Ref _ (TyCon _) tn)       = isFirstOrderTyHead tn
  isFirstOrderAppHead (App _ f a)                = isFirstOrderAppHead f && isFirstOrderTermTy a
  isFirstOrderAppHead (As _ _ _ p)               = isFirstOrderAppHead p
  isFirstOrderAppHead (Erased _ (Dotted t))      = isFirstOrderAppHead t
  isFirstOrderAppHead _                          = False

------------------------------------------------------------------------
-- 4. Pattern Catamorphisms, LPO Termination & Overlap Joinability
------------------------------------------------------------------------

-- Single structural fold & variable substitution over `FOPat`.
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

||| Total structural nodes across both erased and runtime arguments.
public export
patTotalNodes : FOPat -> Nat
patTotalNodes = foldPat (\_ => 1) (\_ => 1) (\_, _, es, rs => S (sum es + sum rs))

patCountVar : Nat -> FOPat -> Nat
patCountVar v = foldPat (\i => if i == v then 1 else 0) (\_ => 0) (\_, _, _, rs => sum rs)

patVarsIn : FOPat -> List Nat
patVarsIn = foldPat (\i => [i]) (\_ => []) (\_, _, es, rs => concat es ++ concat rs)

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
||| unifiable with an MGU, or unknown (budget exhausted — callers must
||| fail closed and never treat `FOUnifyUnknown` as disjoint).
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

||| Size-derived unification step budget. For left-linear admitted rules with
||| bare-variable erased slots and disjoint shifted variables, every step
||| strictly removes at least two nodes from the equation multiset, so
||| `S (patTotalNodes a + patTotalNodes b)` strictly exceeds the worst-case
||| step count at arbitrary pattern depth.
public export
unifyBudgetFor : FOPat -> FOPat -> Nat
unifyBudgetFor a b = S (patTotalNodes a + patTotalNodes b)

||| Size-derived critical-pair normalization budget (fails closed on exhaustion).
public export
normBudgetFor : FOPat -> FOPat -> Nat
normBudgetFor a b = S (64 + patTotalNodes a + patTotalNodes b)

||| First-order unification with occurs check and explicit three-state outcome.
||| Never collapses budget exhaustion (`FOUnifyUnknown`) into `FOUnifyDisjoint`.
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

||| Pure pattern-rule projection used by overlap and critical-pair checking.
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

-- Deterministic outermost reduction & critical-pair joinability.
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
  matchFO (PConst a) (PConst b) sub = if identicalConstants a b then Just sub else Nothing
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

||| Check critical-pair overlap joinability under explicit unification and
||| normalization budget functions. `FOUnifyUnknown` and normalization fuel
||| exhaustion always fail closed with `RjOverlapUnknown` (never treated as disjoint).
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

checkOverlapsJoinable : List AdmittedRule -> Either RewriteReject ()
checkOverlapsJoinable rules =
  checkPatternOverlaps unifyBudgetFor normBudgetFor (map toPatternRule rules)

------------------------------------------------------------------------
-- 5. Real `Core.Context.Defs` Admission Pipeline
------------------------------------------------------------------------

covering
headSlotErasure : {auto c : Ref Ctxt Defs} -> Name -> Nat -> Core (Maybe (List Bool))
headSlotErasure nm ar = do
  defs <- get Ctxt
  Just gd <- lookupCtxtExact nm defs.gamma | Nothing => pure Nothing
  peel ar gd.type
  where
    peel : Nat -> ClosedTerm -> Core (Maybe (List Bool))
    peel Z _ = pure (Just [])
    peel (S k) raw = do
      ty <- normaliseHead raw
      case ty of
        Bind _ _ (Pi _ rig _ _) cod => do
          Just rest <- peel k (subst (Erased EmptyFC Placeholder) cod) | Nothing => pure Nothing
          pure (Just (isErased rig :: rest))
        _ => pure Nothing

||| Structurally authenticate direct homogeneous `Builtin.Equal` or a sole-constructor
||| wrapper whose sole constructor binds an erased `Builtin.Equal` with the exact
||| same `(ty, lhs, rhs)` endpoints as the carrier's return indices.
covering
authenticateCarrier : {auto c : Ref Ctxt Defs} -> Name -> Term vs ->
                      Core (Either RewriteReject (Term vs, Term vs, Term vs))
authenticateCarrier rName rawRet = case unwindApp rawRet of
  (Ref _ _ tn, args) => do
    fullT <- toFullNames tn
    dispatchCarrier fullT args
  _ => pure (reject rName RjInvalidCarrier "return type is not an equality carrier")
  where
    checkWrapperCtor : Name -> ClosedTerm -> Core Bool
    checkWrapperCtor carrierTy ctorTy = do
      ty0 <- normaliseTypeTerm ctorTy
      case ty0 of
        Bind _ _ (Pi _ r0 _ _) (Bind _ _ (Pi _ r1 _ _) (Bind _ _ (Pi _ r2 _ _) (Bind _ _ (Pi _ rEq _ eqDom) ret))) =>
          if isErased r0 && isErased r1 && isErased r2 && isErased rEq then do
            let (eqHead, eqArgs) = unwindApp eqDom
                (retHead, retArgs) = unwindApp ret
            case (eqHead, retHead) of
              (Ref _ _ eh, Ref _ _ rh) => do
                fullE <- toFullNames eh
                fullR <- toFullNames rh
                let sameRet = fullR == carrierTy && case retArgs of
                      [Local _ _ 3 _, Local _ _ 2 _, Local _ _ 1 _] => True
                      _ => False
                    sameEq =
                      (fullE == NS builtinNS (knownUN KEqual) && case eqArgs of
                        [Local _ _ 2 _, Local _ _ 2 _, Local _ _ 1 _, Local _ _ 0 _] => True
                        _ => False)
                      || (fullE == NS builtinNS (knownUN KHomoEq) && case eqArgs of
                        [Local _ _ 2 _, Local _ _ 1 _, Local _ _ 0 _] => True
                        _ => False)
                pure (sameRet && sameEq)
              _ => pure False
          else pure False
        _ => pure False

    dispatchCarrier : Name -> List (Term vs) -> Core (Either RewriteReject (Term vs, Term vs, Term vs))
    dispatchCarrier fullT args =
      if fullT == NS builtinNS (knownUN KEqual) then
        case args of
          [tyA, tyB, lhs, rhs] =>
            pure (if tyA == tyB then Right (tyA, lhs, rhs)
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
          let TCon _ _ _ _ _ (Just [onlyCtor]) _ = gd.definition
            | _ => pure (reject rName RjInvalidCarrier "carrier must be a single-constructor type")
          Just cdef <- lookupCtxtExact onlyCtor defs.gamma
            | Nothing => pure (reject rName RjInvalidCarrier "missing carrier constructor")
          okCtor <- checkWrapperCtor fullT cdef.type
          pure (if okCtor then Right (tyA, lhs, rhs)
                else reject rName RjInvalidCarrier "carrier constructor does not bind exact homogeneous Equal endpoints")
        _ => pure (reject rName RjInvalidCarrier "unsupported carrier shape")

record BinderDesc where
  constructor MkBinderDesc
  bPos     : Nat
  bRig     : RigCount
  bIsEqDom : Bool
  bFirstO  : Bool

covering
parseTermFO : {auto c : Ref Ctxt Defs} -> Name -> Nat -> Bool -> Term vs -> Core (Either RewriteReject FOPat)
parseTermFO rName depth _ (Local _ _ idx _) =
  pure $ case binderPos depth idx of
    Just p  => Right (PVar p)
    Nothing => reject rName RjUnsupportedShape "out-of-scope local variable"
parseTermFO _ _ False (PrimVal _ c) = pure (Right (PConst c))
parseTermFO rName depth inErased (As _ _ _ p) = parseTermFO rName depth inErased p
parseTermFO rName depth inErased (Erased _ (Dotted t)) = parseTermFO rName depth inErased t
parseTermFO rName _ True _ = pure (reject rName (RjTypeSpecialized 0) "specialized erased argument")
parseTermFO rName depth False tm = case unwindApp tm of
  (Ref _ (DataCon _ _) cn, args) => toFullNames cn >>= \fullC => splitHead KCon fullC args
  (Ref _ Func fn, args)          => toFullNames fn >>= \fullF => splitHead KFun fullF args
  _ => pure (reject rName RjUnsupportedShape "non-first-order term in rule")
  where
    splitArgs : List Bool -> List (Term vs) -> Core (Either RewriteReject (List FOPat, List FOPat))
    splitArgs [] [] = pure (Right ([], []))
    splitArgs (isEr :: es) (a :: as) = do
      Right p <- parseTermFO rName depth isEr a | Left err => pure (Left err)
      Right (erPs, rtPs) <- splitArgs es as | Left err => pure (Left err)
      pure (Right (if isEr then (p :: erPs, rtPs) else (erPs, p :: rtPs)))
    splitArgs _ _ = pure (reject rName RjUnsupportedShape "head application arity mismatch")

    splitHead : AppKind -> Name -> List (Term vs) -> Core (Either RewriteReject FOPat)
    splitHead kind fullN args = do
      Just erFlags <- headSlotErasure fullN (length args)
        | Nothing => pure (reject rName RjUnsupportedShape ("unable to inspect telescope of " ++ show fullN))
      Right (erPs, rtPs) <- splitArgs erFlags args | Left err => pure (Left err)
      pure (Right (PApp kind fullN erPs rtPs))

||| Transitive pure-total head closure using the shared enqueue-marked fail-closed BFS
||| directly over `Core.Context.Defs`. Budget equals the exact context entry count.
covering
checkPureHeadClosure : {auto c : Ref Ctxt Defs} -> Name -> List Name -> Core (Either RewriteReject ())
checkPureHeadClosure rName starts = do
  defs <- get Ctxt
  let budget = S (cast {to = Nat} (max 0 defs.gamma.nextEntry))
  map (const ()) <$> bfsCoreComplete step budget rName starts
  where
    checkOne : Name -> GlobalDef -> Bool
    checkOne fullN gd =
      if gd.isEscapeHatch || isJust (classifyKnownFn fullN) || isJust (rewriteKind fullN) then False
      else case gd.definition of
        DCon {}     => isTrustedTotal gd
        TCon {}     => isTrustedTotal gd
        Builtin pfn => primIsPureTotal pfn && isTrustedTotal gd
        PMDef {}    => isTrustedTotal gd && isJust gd.refersToM && not (any id (values (refersTo gd)))
        _           => False

    step : Name -> Core (Either RewriteReject (List Name))
    step fullN = do
      defs <- get Ctxt
      Just gd <- lookupCtxtExact fullN defs.gamma
        | Nothing => pure (reject rName (RjImpureHead fullN) ("unknown head " ++ show fullN))
      pure (if checkOne fullN gd then Right (keys (refersTo gd))
            else reject rName (RjImpureHead fullN) ("impure or partial head " ++ show fullN))

fcSourceMod : FC -> Maybe ModuleIdent
fcSourceMod (MkFC (PhysicalIdrSrc mi) _ _)        = Just mi
fcSourceMod (MkVirtualFC (PhysicalIdrSrc mi) _ _) = Just mi
fcSourceMod _                                     = Nothing

-- Collect direct global references in a declaration's type and data constructors
-- so type-only binders and wrapper datatypes cannot smuggle external authority.
mutual
  piRefs : PiInfo (Term vs) -> List Name
  piRefs (DefImplicit d) = termRefs d
  piRefs _               = []

  termRefs : Term vs -> List Name
  termRefs (Ref _ _ n)                  = [n]
  termRefs (App _ f a)                  = termRefs f ++ termRefs a
  termRefs (Bind _ _ (Lam _ _ p t) sc)  = piRefs p ++ termRefs t ++ termRefs sc
  termRefs (Bind _ _ (Pi _ _ p t) sc)   = piRefs p ++ termRefs t ++ termRefs sc
  termRefs (Bind _ _ (PVar _ _ p t) sc) = piRefs p ++ termRefs t ++ termRefs sc
  termRefs (Bind _ _ (Let _ _ v t) sc)  = termRefs v ++ termRefs t ++ termRefs sc
  termRefs (Bind _ _ (PLet _ _ v t) sc) = termRefs v ++ termRefs t ++ termRefs sc
  termRefs (Bind _ _ (PVTy _ _ t) sc)   = termRefs t ++ termRefs sc
  termRefs (As _ _ a p)                 = termRefs a ++ termRefs p
  termRefs (TDelayed _ _ t)             = termRefs t
  termRefs (TDelay _ _ t a)             = termRefs t ++ termRefs a
  termRefs (TForce _ _ t)               = termRefs t
  termRefs (Erased _ (Dotted t))        = termRefs t
  termRefs _                            = []

defDeps : GlobalDef -> List Name
defDeps gd = case gd.definition of
  Builtin _ => []
  TCon _ _ _ _ _ (Just cs) _ => keys (refersTo gd) ++ termRefs gd.type ++ cs
  _ => keys (refersTo gd) ++ termRefs gd.type

-- A namespace can rule a definition out, but never proves its source.
-- Only compiler primitives and the equality carrier in Builtin are
-- independent of the rule's own checked source module.
covering
checkLocalRewriteAuthority : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                             Name -> GlobalDef -> Name -> List Name -> Core (Either RewriteReject ())
checkLocalRewriteAuthority rName ruleDef lhsHead allHeads = do
  defs <- get Ctxt
  st <- get LSt
  Just owner <- pure (fcSourceMod ruleDef.location)
    | Nothing => pure (reject rName (RjImportedAuthority rName) "missing rewrite rule source")
  let external = mapMaybe (\l => if isNothing l.localSource then Just l.ident else Nothing) defs.allImported
      local : Name -> GlobalDef -> Bool
      local n gd = fcSourceMod gd.location == Just owner &&
                   not (any (\mi => isPrefixOf (reverse (unsafeUnfoldNamespace (miAsNamespace mi)))
                                               (reverse (nameNS n))) external)
      allowed : Name -> GlobalDef -> Bool
      allowed n gd = local n gd || case gd.definition of
        Builtin _ => True
        _ => fcSourceMod gd.location == Just (nsAsModuleIdent builtinNS) && case gd.definition of
          TCon {} => n == NS builtinNS (knownUN KEqual)
          DCon {} => n == NS builtinNS (knownUN KRefl)
          PMDef {} => isAnyEqTyCon n
          _ => False
      step : Name -> Core (Either RewriteReject (List Name))
      step n = do
        Just gd <- lookupCtxtExact n defs.gamma
          | Nothing => pure (reject rName (RjImpureHead n) ("unknown rewrite dependency " ++ show n))
        pure $ if allowed n gd then Right (defDeps gd)
               else reject rName (RjImportedAuthority n) ("imported definition " ++ show n ++ " in rewrite closure")
  if not (elem owner st.userMods && local rName ruleDef)
    then pure (reject rName (RjImportedAuthority rName) ("imported or non-local rewrite rule " ++ show rName))
    else do
      Just lhsDef <- lookupCtxtExact lhsHead defs.gamma
        | Nothing => pure (reject rName (RjImpureHead lhsHead) ("unknown LHS head " ++ show lhsHead))
      if nameNS rName /= nameNS lhsHead || not (local lhsHead lhsDef)
        then pure (reject rName (RjImportedAuthority lhsHead)
                     ("cross-module rewrite rule " ++ show rName ++ " over " ++ show lhsHead))
        else map (const ()) <$> bfsCoreComplete step (S (cast (max 0 defs.gamma.nextEntry))) rName (rName :: allHeads)

covering
parseCandidateRule : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                     Name -> Core (Either RewriteReject AdmittedRule)
parseCandidateRule rawN = do
  fullN <- toFullNames rawN
  defs <- get Ctxt
  Just gd <- lookupCtxtExact fullN defs.gamma
    | Nothing => pure (reject fullN RjUnknownDecl "unknown rewrite declaration")
  let PMDef {} = gd.definition
    | _ => pure (reject fullN RjUntrustedProof "rewrite rule must be a total function definition")
  True <- isProofTermTrusted (Ref gd.location Func fullN)
    | False => pure (reject fullN RjUntrustedProof "untrusted proof closure")
  ty0 <- toFullNames gd.type
  ty <- case (ty0, fst (unwindApp ty0)) of
    (Bind _ _ (Pi {}) _, _) => pure ty0
    (_, Ref _ (TyCon _) _)  => pure ty0
    _                       => unfoldPiSpine Env.empty gd.type >>= toFullNames
  peel fullN gd 0 [] ty
  where
    domIsEq : Term vs -> Core Bool
    domIsEq dom = case fst (unwindApp dom) of
      Ref _ _ tn => isAnyEqTyCon <$> toFullNames tn
      _ => pure False

    collectErasedPats : FOPat -> List FOPat
    collectErasedPats (PApp _ _ es rs) = es ++ concatMap collectErasedPats rs
    collectErasedPats _ = []

    checkErasedArgShape : Name -> List FOPat -> List BinderDesc -> Either RewriteReject (List Nat)
    checkErasedArgShape _ [] _ = Right []
    checkErasedArgShape rn (PVar i :: rest) descs = case find (\d => d.bPos == i) descs of
      Just d => if isErased d.bRig then (i ::) <$> checkErasedArgShape rn rest descs
                else reject rn (RjTypeSpecialized i) "runtime variable in erased slot"
      Nothing => reject rn (RjAbsentPremise i) "unbound erased variable"
    checkErasedArgShape rn (_ :: _) _ = reject rn (RjTypeSpecialized 0) "type-specialized erased argument"

    checkBinders : Name -> List BinderDesc -> List Nat -> FOPat -> FOPat -> Either RewriteReject (List Nat)
    checkBinders _ [] _ _ _ = Right []
    checkBinders rn (d :: ds) lhsErVars lhsPat rhsPat =
      let lRt = patCountVar d.bPos lhsPat
          rRt = patCountVar d.bPos rhsPat
      in if isErased d.bRig then
           if d.bIsEqDom then reject rn (RjConditionalPremise d.bPos) "conditional equality premise"
           else if not (elem d.bPos lhsErVars) then reject rn (RjAbsentPremise d.bPos) "absent erased premise"
           else if rRt > 0 then reject rn (RjErasedInRuntime d.bPos) "erased binder in runtime RHS"
           else checkBinders rn ds lhsErVars lhsPat rhsPat
         else if not d.bFirstO then reject rn (RjHigherOrderVar d.bPos) "non-first-order binder"
         else if lRt == 0 then reject rn (RjAbsentPremise d.bPos) "absent runtime binder"
         else if lRt > 1 then reject rn (RjNonLinearLHS d.bPos) "non-linear LHS binder"
         else if isLinear d.bRig then
           if rRt == 1 then checkBinders rn ds lhsErVars lhsPat rhsPat
           else reject rn (RjLinearViolation d.bPos rRt) "quantity-1 binder not used exactly once in RHS"
         else if rRt > 1 then reject rn (RjNonAffineRHS d.bPos rRt) "runtime binder duplicated in RHS"
         else do
           more <- checkBinders rn ds lhsErVars lhsPat rhsPat
           Right (if rRt == 0 then d.bPos :: more else more)

    peel : {0 vs : Scope} -> Name -> GlobalDef -> Nat -> List BinderDesc -> Term vs -> Core (Either RewriteReject AdmittedRule)
    peel rn rDef k acc (Bind _ _ (Pi _ rig _ dom) sc) = do
      eqDom <- domIsEq dom
      peel rn rDef (S k) (MkBinderDesc k rig eqDom (isFirstOrderTermTy dom) :: acc) sc
    peel rn rDef k acc retTy = do
      let descs = reverse acc
      Right (_, lhsTm, rhsTm) <- authenticateCarrier rn retTy | Left err => pure (Left err)
      Right lhsPat <- parseTermFO rn k False lhsTm | Left err => pure (Left err)
      Right rhsPat <- parseTermFO rn k False rhsTm | Left err => pure (Left err)
      let PApp KFun lhsHead lhsEr lhsRt = lhsPat
        | _ => pure (reject rn RjUnsupportedShape "LHS root must be a function application")
      Right lhsErVars <- pure (checkErasedArgShape rn (collectErasedPats lhsPat) descs)
        | Left err => pure (Left err)
      Right dropped <- pure (checkBinders rn descs lhsErVars lhsPat rhsPat)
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
          pure (Right (MkAdmittedRule rn lhsHead lhsEr lhsRt rhsPat k dropped lw rw))

canonicalSortRules : List AdmittedRule -> List AdmittedRule
canonicalSortRules = sortBy cmp
  where
    cmp : AdmittedRule -> AdmittedRule -> Ordering
    cmp a b = case compare a.lhsHead b.lhsHead of
      EQ => case compare (length a.lhsRt) (length b.lhsRt) of
        EQ => compare a.ruleName b.ruleName
        o  => o
      o  => o

||| Full admission of a rule set directly from live `Core.Context.Defs`.
export covering
admitRuleSet : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
               List Name -> Core (Either RewriteReject CheckedRuleSet)
admitRuleSet rawNames = do
  Right parsed <- parseAll rawNames | Left err => pure (Left err)
  let sorted = canonicalSortRules parsed
      precEdges = map (\r => (r.lhsHead, filter (/= r.lhsHead) (patFnHeads r.rhs))) sorted
  Right precReach <- pure (buildAcyclicReach precEdges) | Left err => pure (Left err)
  let precGT : Name -> Name -> Bool
      precGT f g = f /= g && maybe False (\m => isJust (NameMap.lookup g m)) (NameMap.lookup f precReach)
  Right () <- pure (checkAllLPO precGT sorted) | Left err => pure (Left err)
  Right () <- checkDefsReentry sorted | Left err => pure (Left err)
  Right () <- pure (checkOverlapsJoinable sorted) | Left err => pure (Left err)
  pure (Right (MkCheckedRuleSet sorted))
  where
    parseAll : List Name -> Core (Either RewriteReject (List AdmittedRule))
    parseAll [] = pure (Right [])
    parseAll (n :: ns) = do
      Right r <- parseCandidateRule n | Left err => pure (Left err)
      Right rs <- parseAll ns | Left err => pure (Left err)
      pure (Right (r :: rs))

    checkAllLPO : (Name -> Name -> Bool) -> List AdmittedRule -> Either RewriteReject ()
    checkAllLPO _ [] = Right ()
    checkAllLPO precGT (r :: rs) =
      if lpoGT precGT (ruleLhsPat r) r.rhs then checkAllLPO precGT rs
      else reject r.ruleName RjNonDecreasing "rule does not strictly decrease under LPO"

    checkDefsReentry : List AdmittedRule -> Core (Either RewriteReject ())
    checkDefsReentry rs = do
      defs <- get Ctxt
      let lhsHs = map (.lhsHead) rs
          budget = S (cast {to = Nat} (max 0 defs.gamma.nextEntry))
      go defs budget lhsHs rs
      where
        stepRule : Defs -> Name -> List Name -> Name -> Core (Either RewriteReject (List Name))
        stepRule defs rName lhsHs fullN =
          if elem fullN lhsHs
            then pure (reject rName (RjReentryCycle fullN) ("re-entry cycle to " ++ show fullN))
            else case !(lookupCtxtExact fullN defs.gamma) of
              Just gd => pure (Right (keys (refersTo gd)))
              Nothing => pure (Right [])

        go : Defs -> Nat -> List Name -> List AdmittedRule -> Core (Either RewriteReject ())
        go _ _ _ [] = pure (Right ())
        go defs budget lhsHs (r :: rest) = do
          let starts = filter (/= r.lhsHead) (patFnHeads r.rhs)
          Right _ <- bfsCoreComplete (stepRule defs r.ruleName lhsHs) budget r.ruleName starts
            | Left err => pure (Left err)
          go defs budget lhsHs rest

------------------------------------------------------------------------
-- 6. Single CallPos-Indexed UOp Site Matcher & Emitter for R
------------------------------------------------------------------------

record MatchEnv where
  constructor MkMatchEnv
  erasedSub : List (Nat, (ClosedTerm, StaticArg))
  rtSub     : List (Nat, (UOpId, Ty))

matchErasedArg : FOPat -> (ClosedTerm, StaticArg) -> MatchEnv -> Maybe MatchEnv
matchErasedArg (PVar v) pair@(ct, sa) env = case lookup v env.erasedSub of
  Just (prevCt, prevSa) =>
    if termKey prevCt == termKey ct && operand prevSa == operand sa then Just env else Nothing
  Nothing => Just ({ erasedSub $= ((v, pair) ::) } env)
matchErasedArg _ _ _ = Nothing

matchErasedList : List FOPat -> List ClosedTerm -> List StaticArg -> MatchEnv -> Maybe MatchEnv
matchErasedList [] [] [] env = Just env
matchErasedList (p :: ps) (c :: cs) (s :: ss) env =
  matchErasedArg p (c, s) env >>= matchErasedList ps cs ss
matchErasedList _ _ _ _ = Nothing

mutual
  matchActivePat : IntMap SumInfo -> FnBuilder -> ActiveValues -> FOPat -> UOpId -> MatchEnv -> Maybe MatchEnv
  matchActivePat sums b _ (PVar v) uid env = do
    ty <- tyOfNode b uid
    guard (isFirstOrderUOpTy sums ty)
    case lookup v env.rtSub of
      Just (prevU, prevTy) => if prevU == uid && prevTy == ty then Just env else Nothing
      Nothing              => Just ({ rtSub $= ((v, (uid, ty)) ::) } env)
  matchActivePat sums _ act (PConst c) uid env = do
    APConst c2 ty <- IntMap.lookup (cast uid) act.producers | _ => Nothing
    guard (identicalConstants c c2 && isFirstOrderUOpTy sums ty)
    Just env
  matchActivePat sums b act (PApp k nm es rs) uid env = do
    APApp k2 nm2 eArgs sArgs rUids ty <- IntMap.lookup (cast uid) act.producers | _ => Nothing
    guard (k == k2 && nm == nm2 && isFirstOrderUOpTy sums ty)
    matchErasedList es eArgs sArgs env >>= matchActiveList sums b act rs rUids

  matchActiveList : IntMap SumInfo -> FnBuilder -> ActiveValues -> List FOPat -> List UOpId -> MatchEnv -> Maybe MatchEnv
  matchActiveList _ _ _ [] [] env = Just env
  matchActiveList sums b act (p :: ps) (u :: us) env =
    matchActivePat sums b act p u env >>= matchActiveList sums b act ps us
  matchActiveList _ _ _ _ _ _ = Nothing

constToUOp : Constant -> Maybe ConstVal
constToUOp (I n)   = Just (CBits W64 Signed (cast n))
constToUOp (I8 n)  = Just (CBits W8 Signed (cast n))
constToUOp (I16 n) = Just (CBits W16 Signed (cast n))
constToUOp (I32 n) = Just (CBits W32 Signed (cast n))
constToUOp (I64 n) = Just (CBits W64 Signed (cast n))
constToUOp (B8 n)  = Just (CBits W8 Unsigned (cast n))
constToUOp (B16 n) = Just (CBits W16 Unsigned (cast n))
constToUOp (B32 n) = Just (CBits W32 Unsigned (cast n))
constToUOp (B64 n) = Just (CBits W64 Unsigned (cast n))
constToUOp (BI n)  = Just (CBig n)
constToUOp (Ch ch) = Just (CChar ch)
constToUOp (Str s) = Just (CStr s)
constToUOp _       = Nothing

covering
emitMatchedRHS : (pos : CallPos) -> RewriteHooks -> FC -> List (Nat, (ClosedTerm, StaticArg)) ->
                 List (Nat, (UOpId, Ty)) -> Ty -> FOPat -> FnBuilder -> ActiveValues ->
                 LowerM (Maybe (RewriteOut pos, ActiveValues))
emitMatchedRHS pos hooks fc erasedSub rtSub expTy rhs b0 act0 = case pos of
  ExprPos => emitVal rhs expTy b0 act0
  TailPos => case rhs of
    PApp KFun fn es rs => case traverse (lookupErased erasedSub) es of
      Nothing => ok Nothing
      Just pairs =>
        bindL (hooks.resolveFn fc fn (map snd pairs)) $ \case
          Nothing => ok Nothing
          Just fnInfo =>
            if fnInfo.retTy /= expTy then ok Nothing
            else bindL (emitArgList rs (map fst fnInfo.paramTys) b0 act0) $ \case
              Nothing => ok Nothing
              Just (uids, b1, act1) => ok (Just ((TailTo fnInfo uids, b1), act1))
    _ =>
      bindL (emitVal rhs expTy b0 act0) $ \case
        Nothing => ok Nothing
        Just ((u, b1), act1) => ok (Just ((YieldValue u, b1), act1))
  where
    lookupErased : List (Nat, (ClosedTerm, StaticArg)) -> FOPat -> Maybe (ClosedTerm, StaticArg)
    lookupErased sub (PVar v) = lookup v sub
    lookupErased _ _ = Nothing

    mutual
      emitArgList : List FOPat -> List Ty -> FnBuilder -> ActiveValues ->
                    Core (Either FrontErr (Maybe (List UOpId, FnBuilder, ActiveValues)))
      emitArgList [] [] b act = ok (Just ([], b, act))
      emitArgList (p :: ps) (t :: ts) b act =
        bindL (emitVal p t b act) $ \case
          Nothing => ok Nothing
          Just ((u, b1), act1) =>
            bindL (emitArgList ps ts b1 act1) $ \case
              Nothing => ok Nothing
              Just (us, b2, act2) => ok (Just (u :: us, b2, act2))
      emitArgList _ _ _ _ = ok Nothing

      emitVal : FOPat -> Ty -> FnBuilder -> ActiveValues ->
                Core (Either FrontErr (Maybe ((UOpId, FnBuilder), ActiveValues)))
      emitVal (PVar v) wantTy b act = case lookup v rtSub of
        Just (u, ty) => if ty == wantTy then ok (Just ((u, b), act)) else ok Nothing
        Nothing => ok Nothing
      emitVal (PConst c) wantTy b act = case constToUOp c of
        Just cv =>
          if constTy cv == wantTy then
            let (u, b1) = emitConst cv b
            in ok (Just ((u, b1), recordConstVal u c wantTy act))
          else ok Nothing
        Nothing => ok Nothing
      emitVal (PApp KCon cn es rs) wantTy b act = case traverse (lookupErased erasedSub) es of
        Nothing => ok Nothing
        Just pairs =>
          bindL (hooks.resolveCtor fc cn wantTy) $ \case
            Nothing => ok Nothing
            Just ci =>
              bindL (emitArgList rs ci.fieldTys b act) $ \case
                Nothing => ok Nothing
                Just (fUids, b1, act1) => case emitCon (fcToLoc fc) ci fUids b1 of
                  Left _ => ok Nothing
                  Right (u, b2) => ok (Just ((u, b2), recordPureCon u cn (map fst pairs) (map snd pairs) fUids wantTy act1))
      emitVal (PApp KFun fn es rs) wantTy b act = case traverse (lookupErased erasedSub) es of
        Nothing => ok Nothing
        Just pairs =>
          bindL (hooks.resolveFn fc fn (map snd pairs)) $ \case
            Nothing => ok Nothing
            Just fnInfo =>
              if fnInfo.retTy /= wantTy then ok Nothing
              else bindL (emitArgList rs (map fst fnInfo.paramTys) b act) $ \case
                Nothing => ok Nothing
                Just (aUids, b1, act1) => case emitCall (fcToLoc fc) fnInfo aUids b1 of
                  Left _ => ok Nothing
                  Right (u, b2) => ok (Just ((u, b2), recordPureCall u fn (map fst pairs) (map snd pairs) aUids wantTy act1))

||| Single callback interface for `R`: invoked AFTER `lowerRtArgList` has
||| strictly evaluated every runtime operand once in original source order,
||| for both `ExprPos` and `TailPos`.
export covering
tryCheckedRewrite : (pos : CallPos) -> CheckedRuleSet -> RewriteHooks ->
                    ActiveValues -> RewriteSite -> FnBuilder ->
                    LowerM (Maybe (RewriteOut pos, ActiveValues))
tryCheckedRewrite _ (MkCheckedRuleSet []) _ _ _ _ = ok Nothing
tryCheckedRewrite pos (MkCheckedRuleSet rules) hooks act site b0 =
  if isJust (rewriteKind site.callee) then ok Nothing
  else do
    st <- get LSt
    if not (isFirstOrderUOpTy st.sumInfos site.expectedTy)
      then ok Nothing
      else tryFirst st.sumInfos rules
  where
    tryFirst : IntMap SumInfo -> List AdmittedRule -> Core (Either FrontErr (Maybe (RewriteOut pos, ActiveValues)))
    tryFirst _ [] = ok Nothing
    tryFirst sums (r :: rs) =
      if r.lhsHead /= site.callee then tryFirst sums rs
      else case matchErasedList r.lhsErased site.erasedArgs site.staticArgs (MkMatchEnv [] []) >>= \e1 =>
                matchActiveList sums b0 act r.lhsRt site.rtUids e1 of
        Nothing => tryFirst sums rs
        Just env =>
          bindL (emitMatchedRHS pos hooks site.siteFc env.erasedSub env.rtSub site.expectedTy r.rhs b0 act) $ \case
            Just res => ok (Just res)
            Nothing  => tryFirst sums rs

------------------------------------------------------------------------
-- 7. Live Compiler Session Bridge (Region/Step Boundary Sync & Rule CLI)
------------------------------------------------------------------------

public export
data RW : Type where

export
record RewriteSession where
  constructor MkRewriteSession
  rwRules     : CheckedRuleSet
  rwPureHeads : NameMap ()
  rwScope     : Maybe (String, RegionId, List UOpId, ActiveValues)

export
initRewriteSession : CheckedRuleSet -> RewriteSession
initRewriteSession rs@(MkCheckedRuleSet rules) =
  let heads = foldl (\m, r => foldl (\acc, h => NameMap.insert h () acc) m (patAllHeads (ruleLhsPat r)))
                    NameMap.empty rules
  in MkRewriteSession rs heads Nothing

export covering
resolveAndAdmitRules : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                       List String -> Core (Either RewriteReject CheckedRuleSet)
resolveAndAdmitRules rawSpecs = do
  Right nms <- resolveAll rawSpecs | Left err => pure (Left err)
  admitRuleSet nms
  where
    splitLast : List String -> Maybe (List String, String)
    splitLast [] = Nothing
    splitLast [x] = Just ([], x)
    splitLast (x :: xs) = map (\(ps, lst) => (x :: ps, lst)) (splitLast xs)

    resolveOne : String -> Core (Either RewriteReject Name)
    resolveOne raw0 = do
      let raw = trim raw0
      defs <- get Ctxt
      Just (nsParts, leaf) <- pure (splitLast (forget (Data.String.split (== '.') raw)))
        | Nothing => do
            idn <- intern raw
            pure (reject (UN (Basic idn)) RjUnknownDecl ("empty --rewrite-rule name: " ++ raw0))
      leafId <- intern leaf
      cand <- if isNil nsParts
                then pure (UN (Basic leafId))
                else (\ns => NS ns (UN (Basic leafId))) <$> mkNS nsParts
      hits <- lookupCtxtName cand defs.gamma
      case hits of
        [(nm, _, _)] => Right <$> toFullNames nm
        [] => pure (reject cand RjUnknownDecl ("unknown --rewrite-rule declaration: " ++ raw))
        _ => pure (reject cand RjUnknownDecl ("ambiguous --rewrite-rule declaration: " ++ raw))

    resolveAll : List String -> Core (Either RewriteReject (List Name))
    resolveAll [] = pure (Right [])
    resolveAll (s :: ss) = do
      Right n <- resolveOne s | Left err => pure (Left err)
      Right ns <- resolveAll ss | Left err => pure (Left err)
      pure (Right (n :: ns))

-- Only quantity-zero slots can be reconstructed from a first-order rule.
-- A template or dependent specialization needs its own evidence.
export covering
expandErasedStaticArgs : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                         {auto ls : Ref LSt LowerState} -> Name -> List StaticArg -> Core (Maybe (List StaticArg))
expandErasedStaticArgs rawN sas = do
  fullN <- toFullNames rawN
  defs <- get Ctxt
  Just gd <- lookupCtxtExact fullN defs.gamma | Nothing => pure Nothing
  let PMDef _ pmArgs _ = gd.definition | _ => pure Nothing
  validate (length pmArgs) gd.type sas
  where
    validate : Nat -> ClosedTerm -> List StaticArg -> Core (Maybe (List StaticArg))
    validate Z _ [] = pure (Just sas)
    validate Z _ _ = pure Nothing
    validate (S k) ty args = do
      Bind fc _ (Pi _ rig _ dom) cod <- normaliseHead ty | _ => pure Nothing
      Right slot <- classifyPiSlot rig dom cod | Left _ => pure Nothing
      case (slot, args) of
        (SlotRuntime, _) => validate k (subst (Erased fc Placeholder) cod) args
        (SlotErased, sa :: rest) => validate k (subst (staticArgCodSubst fc sa) cod) rest
        _ => pure Nothing

covering
erasedTerms : {auto c : Ref Ctxt Defs} -> Name -> List (Term vs) -> LocalEnv vs -> Core (Maybe (List ClosedTerm))
erasedTerms fullN args lenv = do
  Just flags <- headSlotErasure fullN (length args) | Nothing => pure Nothing
  go flags args
  where
    go : List Bool -> List (Term vs) -> Core (Maybe (List ClosedTerm))
    go [] [] = pure (Just [])
    go (True :: fs) (a :: rest) = do
      ct <- normaliseTypeTerm (substStaticEnv lenv a)
      map (ct ::) <$> go fs rest
    go (False :: fs) (_ :: rest) = go fs rest
    go _ _ = pure Nothing

-- partitionCallArgs omits ordinary runtime operands. Extra specialization
-- inputs (including captures) cannot be paired with erased binders.
covering
extractErasedCallArgs : {auto c : Ref Ctxt Defs} -> Name -> List (Term vs) -> LocalEnv vs ->
                        List StaticArg -> Core (Maybe (List ClosedTerm, List StaticArg))
extractErasedCallArgs fullN args lenv sas = do
  Just ts <- erasedTerms fullN args lenv | Nothing => pure Nothing
  pure $ do
    guard (length ts == length sas && all (\case SAStatic _ => True; SAErased => True; _ => False) sas)
    Just (ts, sas)

-- Scheduled statements prepend to `stepsRev`; pure constants and 0-field atoms do not.
syncSession : Bool -> FnBuilder -> RewriteSession -> ActiveValues
syncSession afterStmt b sess = case sess.rwScope of
  Just (fn, rgn, steps, act) =>
    let cur = if afterStmt then drop 1 (builderStepsRev b) else builderStepsRev b
    in if fn == builderFnName b && rgn == builderRegionId b && cur == steps
         then act
         else crossBoundary BEffect act
  Nothing => emptyActive

setScope : Ref RW RewriteSession -> RewriteSession -> FnBuilder -> ActiveValues -> Core ()
setScope rw sess b act =
  put RW @{rw} ({ rwScope := Just (builderFnName b, builderRegionId b, builderStepsRev b, act) } sess)

export covering
runSessionRewrite : (pos : CallPos) -> {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                    {auto ls : Ref LSt LowerState} -> Ref RW RewriteSession -> RewriteHooks ->
                    FC -> Name -> List (Term vs) -> List StaticArg -> LocalEnv vs ->
                    List UOpId -> Ty -> FnBuilder -> Core (Either FrontErr (Maybe (RewriteOut pos)))
runSessionRewrite pos rw hooks fc fullN callArgs sArgs lenv rtUids expTy b0 = do
  sess <- get RW @{rw}
  let MkCheckedRuleSet (_ :: _) = sess.rwRules | MkCheckedRuleSet [] => ok Nothing
  let act0 = syncSession False b0 sess
  Just (erTerms, erSArgs) <- extractErasedCallArgs fullN callArgs lenv sArgs
    | Nothing => setScope rw sess b0 act0 >> ok Nothing
  let site = MkRewriteSite fc fullN erTerms erSArgs rtUids expTy
  bindL (tryCheckedRewrite pos sess.rwRules hooks act0 site b0) $ \case
    Nothing => setScope rw sess b0 act0 >> ok Nothing
    Just (out, act1) => do
      case pos of
        ExprPos => let (_, b1) = out in setScope rw sess b1 act1
        TailPos => put RW @{rw} ({ rwScope := Nothing } sess)
      ok (Just out)

export covering
recordSessionCall : Ref RW RewriteSession -> UOpId -> Name ->
                    List (Term vs) -> List StaticArg -> LocalEnv vs -> List UOpId -> Ty ->
                    FnBuilder -> LowerM ()
recordSessionCall rw uid fullN callArgs sArgs lenv rtUids retTy b = do
  sess <- get RW @{rw}
  when (isJust (NameMap.lookup fullN sess.rwPureHeads)) $ do
    let act0 = syncSession True b sess
    Just (erTerms, erSArgs) <- extractErasedCallArgs fullN callArgs lenv sArgs
      | Nothing => setScope rw sess b (crossBoundary BEffect act0)
    setScope rw sess b (recordPureCall uid fullN erTerms erSArgs rtUids retTy act0)
  ok ()

export covering
recordSessionCon : Ref RW RewriteSession -> UOpId -> Name ->
                   List (Term vs) -> LocalEnv vs -> List UOpId -> Ty -> FnBuilder -> LowerM ()
recordSessionCon rw uid fullN args lenv rtUids retTy b = do
  sess <- get RW @{rw}
  when (isJust (NameMap.lookup fullN sess.rwPureHeads)) $ do
    let act0 = syncSession (not (isNil rtUids)) b sess
    Just erTerms <- erasedTerms fullN args lenv
      | Nothing => setScope rw sess b (crossBoundary BEffect act0)
    setScope rw sess b (recordPureCon uid fullN erTerms (map SAStatic erTerms) rtUids retTy act0)
  ok ()

export
recordSessionConst : Ref RW RewriteSession -> UOpId -> Constant -> Ty -> FnBuilder -> LowerM ()
recordSessionConst rw uid c ty b = do
  sess <- get RW @{rw}
  case sess.rwRules of
    MkCheckedRuleSet [] => ok ()
    MkCheckedRuleSet (_ :: _) =>
      setScope rw sess b (recordConstVal uid c ty (syncSession False b sess)) >> ok ()
