-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure `%default total` independent reference oracles for `Core.FastKernel`
||| (NbE reduction, beta-eta conversion, exact `Integer`-backed `Bits64`
||| primitives, ground VM value extraction) and `Core.ParallelCheck`
||| (independent topological wave & LPT verifier).
module FuzzChecker.RefEval

import Core.FastKernel.BytecodeEval
import Core.FastKernel.LevelNbE
import Core.FastKernel.TermArena
import Core.ParallelCheck
import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.Vect
import FuzzChecker.AST

%default total

------------------------------------------------------------------------------
-- Independent Exact `Bits64` Arithmetic Oracle (via Pure `Integer`)
------------------------------------------------------------------------------

pow2_64 : Integer
pow2_64 = 18446744073709551616

toU64Int : Bits64 -> Integer
toU64Int x =
  let raw : Integer = cast x
  in if raw < 0 then raw + pow2_64 else raw

fromU64Int : Integer -> Bits64
fromU64Int n = cast (mod n pow2_64)

||| Independent exact unsigned `Bits64` operation computed in pure `Integer`
||| arithmetic — cross-checks `TermArena.divModBits64` and `BytecodeEval.execBinOp`.
public export
refEvalPrimOp : PrimOp -> Bits64 -> Bits64 -> Bits64
refEvalPrimOp OpAdd a b = fromU64Int (toU64Int a + toU64Int b)
refEvalPrimOp OpSub a b = fromU64Int (toU64Int a - toU64Int b)
refEvalPrimOp OpMul a b = fromU64Int (toU64Int a * toU64Int b)
refEvalPrimOp OpDiv a b = if b == 0 then 0 else fromU64Int (div (toU64Int a) (toU64Int b))
refEvalPrimOp OpMod a b = if b == 0 then 0 else fromU64Int (mod (toU64Int a) (toU64Int b))
refEvalPrimOp OpXor a b = prim__xor_Bits64 a b
refEvalPrimOp OpAnd a b = prim__and_Bits64 a b
refEvalPrimOp OpOr  a b = prim__or_Bits64 a b
refEvalPrimOp OpShl a b = prim__shl_Bits64 a (prim__and_Bits64 b 63)
refEvalPrimOp OpShr a b = prim__shr_Bits64 a (prim__and_Bits64 b 63)
refEvalPrimOp OpEq  a b = if a == b then 1 else 0
refEvalPrimOp OpLt  a b = if toU64Int a < toU64Int b then 1 else 0

------------------------------------------------------------------------------
-- Independent Pure Functional NbE Evaluator & Beta-Eta Conversion Oracle
------------------------------------------------------------------------------

public export
data RVal
  = RVType
  | RVLit Bits64
  | RVVar Bits32
  | RVRef Bits32
  | RVApp RVal RVal
  | RVPrim PrimOp RVal RVal
  | RVProj Bits32 RVal
  | RVIf RVal (List RVal) UExpr UExpr
  | RVMatch Bits32 RVal (List RVal) UExpr UExpr
  | RVLam (List RVal) UExpr
  | RVPi Bits8 RVal (List RVal) UExpr
  | RVCon Bits32 Bits32 (List RVal)

lookupList : Bits32 -> List a -> Maybe a
lookupList _ [] = Nothing
lookupList 0 (x :: _) = Just x
lookupList n (_ :: xs) = lookupList (n - 1) xs

lookupDefBody : Bits32 -> List UExpr -> Maybe UExpr
lookupDefBody = lookupList

||| Build initial open-context level environment `[RVVar (base + ctx - 1), ..., RVVar base]`
||| so index `0` maps to the innermost open variable `RVVar (base + ctx - 1)`.
public export
openRefEnv : (base : Nat) -> (ctx : Nat) -> List RVal
openRefEnv base ctx = go 0 ctx []
  where
    go : Nat -> Nat -> List RVal -> List RVal
    go _ Z     acc = acc
    go i (S k) acc = go (S i) k (RVVar (cast (base + i)) :: acc)

mutual
  public export
  refApp : List UExpr -> RVal -> RVal -> Nat -> Maybe RVal
  refApp _ _ _ Z = Nothing
  refApp defs (RVLam env body) arg (S k) = refEval defs (arg :: env) body k
  refApp _    (RVCon tag ar args) arg (S _) =
    if cast (length args) < ar
      then Just (RVCon tag ar (args ++ [arg]))
      else Just (RVApp (RVCon tag ar args) arg)
  refApp _ f a (S _) = Just (RVApp f a)

  public export
  refProj : Bits32 -> RVal -> RVal
  refProj idx v@(RVCon _ _ args) = fromMaybe (RVProj idx v) (lookupList idx args)
  refProj idx v = RVProj idx v

  public export
  refEval : List UExpr -> List RVal -> UExpr -> Nat -> Maybe RVal
  refEval _ _ _ Z = Nothing
  refEval defs env u (S k) = case u of
    UType => Just RVType
    ULit n => Just (RVLit n)
    UVar ix => Just (fromMaybe (RVVar ix) (lookupList ix env))
    UGlobal d => case lookupDefBody d defs of
      Just body => refEval defs [] body k
      Nothing   => Just (RVRef d)
    UCon tg ar => Just (RVCon tg ar [])
    ULam body => Just (RVLam env body)
    UPi r dom cod => do
      dv <- refEval defs env dom k
      Just (RVPi r dv env cod)
    ULet val _ body => do
      vv <- refEval defs env val k
      refEval defs (vv :: env) body k
    UApp f a => do
      fv <- refEval defs env f k
      av <- refEval defs env a k
      refApp defs fv av k
    UPrim op a b => do
      av <- refEval defs env a k
      bv <- refEval defs env b k
      case (av, bv) of
        (RVLit x, RVLit y) => Just (RVLit (refEvalPrimOp op x y))
        _                  => Just (RVPrim op av bv)
    UProj i a => do
      av <- refEval defs env a k
      Just (refProj i av)
    UIf c t e => do
      cv <- refEval defs env c k
      case cv of
        RVLit x => if x /= 0 then refEval defs env t k else refEval defs env e k
        _       => Just (RVIf cv env t e)
    UMatchTag g s h m => do
      sv <- refEval defs env s k
      case sv of
        RVCon cg _ _ => if cg == g then refEval defs env h k else refEval defs env m k
        _            => Just (RVMatch g sv env h m)

public export
refQuote : List UExpr -> Bits32 -> RVal -> Nat -> Maybe UExpr
refQuote _ _ _ Z = Nothing
refQuote defs lvl v (S k) = case v of
  RVType       => Just UType
  RVLit n      => Just (ULit n)
  RVVar l      => Just (UVar (if lvl > l then lvl - 1 - l else 0))
  RVRef d      => Just (UGlobal d)
  RVApp f a    => [| UApp (refQuote defs lvl f k) (refQuote defs lvl a k) |]
  RVPrim o a b => [| UPrim (pure o) (refQuote defs lvl a k) (refQuote defs lvl b k) |]
  RVProj i a   => map (UProj i) (refQuote defs lvl a k)
  RVLam env b  => do
    bv <- refEval defs (RVVar lvl :: env) b k
    map ULam (refQuote defs (lvl + 1) bv k)
  RVPi r d env c => do
    dt <- refQuote defs lvl d k
    cv <- refEval defs (RVVar lvl :: env) c k
    ct <- refQuote defs (lvl + 1) cv k
    Just (UPi r dt ct)
  RVCon tg ar args => do
    qArgs <- traverse (\x => refQuote defs lvl x k) args
    Just (uApps (UCon tg ar) qArgs)
  RVIf c env t e => do
    ct <- refQuote defs lvl c k
    tv <- refEval defs env t k; tt <- refQuote defs lvl tv k
    ev <- refEval defs env e k; et <- refQuote defs lvl ev k
    Just (UIf ct tt et)
  RVMatch g s env h m => do
    st <- refQuote defs lvl s k
    hv <- refEval defs env h k; ht <- refQuote defs lvl hv k
    mv <- refEval defs env m k; mt <- refQuote defs lvl mv k
    Just (UMatchTag g st ht mt)

||| Pure beta-eta conversion checker matching `LevelNbE.convVal`.
public export
refConvVal : List Bits32 -> List UExpr -> Bits32 -> RVal -> RVal -> Nat -> Maybe Bool
refConvVal _ _ _ _ _ Z = Nothing
refConvVal etaTags defs lvl v1 v2 (S k) = case (v1, v2) of
  (RVType, RVType) => Just True
  (RVLit a, RVLit b) => Just (a == b)
  (RVVar a, RVVar b) => Just (a == b)
  (RVRef a, RVRef b) => Just (a == b)
  (RVApp f1 a1, RVApp f2 a2) => do
    ok1 <- refConvVal etaTags defs lvl f1 f2 k
    if ok1 then refConvVal etaTags defs lvl a1 a2 k else Just False
  (RVPrim o1 a1 b1, RVPrim o2 a2 b2) =>
    if o1 /= o2 then Just False
    else do ok1 <- refConvVal etaTags defs lvl a1 a2 k
            if ok1 then refConvVal etaTags defs lvl b1 b2 k else Just False
  (RVProj i1 a1, RVProj i2 a2) =>
    if i1 /= i2 then Just False else refConvVal etaTags defs lvl a1 a2 k
  (RVLam e1 b1, RVLam e2 b2) => do
    r1 <- refEval defs (RVVar lvl :: e1) b1 k
    r2 <- refEval defs (RVVar lvl :: e2) b2 k
    refConvVal etaTags defs (lvl + 1) r1 r2 k
  (RVLam e1 b1, other) => do
    r1 <- refEval defs (RVVar lvl :: e1) b1 k
    r2 <- refApp defs other (RVVar lvl) k
    refConvVal etaTags defs (lvl + 1) r1 r2 k
  (other, RVLam e2 b2) => do
    r1 <- refEval defs (RVVar lvl :: e2) b2 k
    r2 <- refApp defs other (RVVar lvl) k
    refConvVal etaTags defs (lvl + 1) r1 r2 k
  (RVPi r1 d1 e1 c1, RVPi r2 d2 e2 c2) =>
    if r1 /= r2
      then Just False
      else do
        okD <- refConvVal etaTags defs lvl d1 d2 k
        if not okD
          then Just False
          else do
            cv1 <- refEval defs (RVVar lvl :: e1) c1 k
            cv2 <- refEval defs (RVVar lvl :: e2) c2 k
            refConvVal etaTags defs (lvl + 1) cv1 cv2 k
  (RVCon t1 a1 xs1, RVCon t2 a2 xs2) =>
    if t1 /= t2 || a1 /= a2 || length xs1 /= length xs2
      then Just False
      else convList xs1 xs2
  (RVCon t1 a1 xs1, other) =>
    if cast (length xs1) == a1 && elem t1 etaTags then convRecEta 0 xs1 other else Just False
  (other, RVCon t2 a2 xs2) =>
    if cast (length xs2) == a2 && elem t2 etaTags then convRecEta 0 xs2 other else Just False
  (RVIf c1 e1 t1 f1, RVIf c2 e2 t2 f2) => do
    okC <- refConvVal etaTags defs lvl c1 c2 k
    if not okC
      then Just False
      else do
        tv1 <- refEval defs e1 t1 k
        tv2 <- refEval defs e2 t2 k
        okT <- refConvVal etaTags defs lvl tv1 tv2 k
        if not okT
          then Just False
          else do
            fv1 <- refEval defs e1 f1 k
            fv2 <- refEval defs e2 f2 k
            refConvVal etaTags defs lvl fv1 fv2 k
  (RVMatch g1 s1 e1 h1 m1, RVMatch g2 s2 e2 h2 m2) =>
    if g1 /= g2
      then Just False
      else do
        okS <- refConvVal etaTags defs lvl s1 s2 k
        if not okS
          then Just False
          else do
            hv1 <- refEval defs e1 h1 k
            hv2 <- refEval defs e2 h2 k
            okH <- refConvVal etaTags defs lvl hv1 hv2 k
            if not okH
              then Just False
              else do
                mv1 <- refEval defs e1 m1 k
                mv2 <- refEval defs e2 m2 k
                refConvVal etaTags defs lvl mv1 mv2 k
  _ => Just False
  where
    convList : List RVal -> List RVal -> Maybe Bool
    convList [] [] = Just True
    convList (x :: xs) (y :: ys) = do
      ok <- refConvVal etaTags defs lvl x y k
      if ok then convList xs ys else Just False
    convList _ _ = Just False

    convRecEta : Bits32 -> List RVal -> RVal -> Maybe Bool
    convRecEta _ [] _ = Just True
    convRecEta idx (x :: xs) other = do
      ok <- refConvVal etaTags defs lvl x (refProj idx other) k
      if ok then convRecEta (idx + 1) xs other else Just False

mutual
  ||| Convert a closed ground `RVal` to `VMVal` for 3-way agreement with `BytecodeEval`.
  public export
  rvalToVMVal : RVal -> Maybe VMVal
  rvalToVMVal (RVLit n) = Just (VMNum n)
  rvalToVMVal (RVCon tg ar args) =
    if cast (length args) == ar
      then map (VMCon tg) (rvalsToVMVals args)
      else Nothing
  rvalToVMVal _ = Nothing

  rvalsToVMVals : List RVal -> Maybe (List VMVal)
  rvalsToVMVals [] = Just []
  rvalsToVMVals (x :: xs) = [| rvalToVMVal x :: rvalsToVMVals xs |]

||| Mutated reference evaluator (swaps `OpSub` -> `OpAdd`) for Kill verification.
public export
mutantPrimOp : PrimOp -> Bits64 -> Bits64 -> Bits64
mutantPrimOp OpSub a b = refEvalPrimOp OpAdd a b
mutantPrimOp op    a b = refEvalPrimOp op a b

------------------------------------------------------------------------------
-- Independent Pure Verifier for `Core.ParallelCheck` Wave Plans
------------------------------------------------------------------------------

||| Canonical comparable summary of a `ParallelPlan` (independent of representation).
public export
record PlanSnapshot where
  constructor MkPlanSnapshot
  unitNames     : List String
  waveUnitIdxs  : List (List Nat)
  waveBuckets   : List (List (Nat, Nat, List Nat))
  totalWork     : Nat
  criticalPath  : Nat
  scheduledSpan : Nat

public export
Eq PlanSnapshot where
  a == b = a.unitNames == b.unitNames
        && a.waveUnitIdxs == b.waveUnitIdxs
        && a.waveBuckets == b.waveBuckets
        && a.totalWork == b.totalWork
        && a.criticalPath == b.criticalPath
        && a.scheduledSpan == b.scheduledSpan

public export
Show PlanSnapshot where
  show s = "PlanSnapshot(units=" ++ show (length s.unitNames)
        ++ ", waves=" ++ show s.waveUnitIdxs
        ++ ", work=" ++ show s.totalWork
        ++ ", crit=" ++ show s.criticalPath
        ++ ", span=" ++ show s.scheduledSpan ++ ")"

public export
snapshotPlan : {n, p : Nat} -> UnitGraph n -> ParallelPlan n p -> PlanSnapshot
snapshotPlan g plan =
  MkPlanSnapshot
    (map (.name) (toList g.units))
    (map (\w => map finToNat w.units) plan.phase2Waves)
    (map (\w => map (\b => (b.workerIdx, b.load, map finToNat b.tasks)) (toList w.buckets)) plan.phase2Waves)
    plan.totalWork
    plan.criticalPath
    plan.scheduledSpan

isStrictlySortedNat : List Nat -> Bool
isStrictlySortedNat [] = True
isStrictlySortedNat [_] = True
isStrictlySortedNat (a :: b :: rest) = a < b && isStrictlySortedNat (b :: rest)

||| Completely independent pure oracle verifying every mathematical invariant of
||| `planParallelWaves`: exact `0..n-1` partition, 0 cycles, 0 intra-wave
||| conflicts, 0 backward edges, exact minimum topological wave depth, exact
||| worker bucket partition & loads, and exact work/criticalPath/makespan sums.
public export
verifyPlanIndependent : {n, p : Nat} -> UnitGraph n -> ParallelPlan n p -> Either String ()
verifyPlanIndependent {n} g plan = do
  -- 1. Build wave assignment map & detect duplicates / wrong wave indices
  waveOf <- collectWaves 0 plan.phase2Waves SM.empty
  -- 2. Exact partition coverage of 0..n-1
  let allIdxs = map finToNat (toList (range {len = n}))
  let missing = filter (\i => isNothing (SM.lookup i waveOf)) allIdxs
  unless (null missing) $ Left ("missing unit slots in waves: " ++ show missing)
  unless (length (SM.keys waveOf) == n) $ Left "wave map size /= n"
  -- 3. Strict causal order AND exact minimum topological wave depth
  traverse_ (checkUnit waveOf) (toList g.units)
  -- 4. Per-wave metrics, sorted unit order, and exact LPT bucket partition
  traverse_ checkWave plan.phase2Waves
  -- 5. Plan-level sums
  let sumWork = foldl (\a, w => a + w.waveWork) 0 plan.phase2Waves
      sumCrit = foldl (\a, w => a + w.criticalCost) 0 plan.phase2Waves
      sumSpan = foldl (\a, w => a + w.makespan) 0 plan.phase2Waves
  unless (plan.totalWork == sumWork) $ Left "totalWork mismatch"
  unless (plan.criticalPath == sumCrit) $ Left "criticalPath mismatch"
  unless (plan.scheduledSpan == sumSpan) $ Left "scheduledSpan mismatch"
  -- 6. Phase 1 order covers 0..n-1 canonically
  unless (map finToNat plan.phase1Order == allIdxs) $ Left "phase1Order mismatch"
  Right ()
  where
    collectWaves : Nat -> List (Wave n p) -> SM.SortedMap Nat Nat -> Either String (SM.SortedMap Nat Nat)
    collectWaves _ [] m = Right m
    collectWaves expectedIdx (w :: ws) m = do
      unless (w.waveIdx == expectedIdx) $
        Left ("wave index mismatch: expected " ++ show expectedIdx ++ ", got " ++ show w.waveIdx)
      unless (not (null w.units)) $ Left ("empty wave at index " ++ show expectedIdx)
      unless (isStrictlySortedNat (map finToNat w.units)) $
        Left ("wave " ++ show expectedIdx ++ " units not strictly sorted")
      m1 <- addUnits w.waveIdx w.units m
      collectWaves (S expectedIdx) ws m1
      where
        addUnits : Nat -> List (Fin n) -> SM.SortedMap Nat Nat -> Either String (SM.SortedMap Nat Nat)
        addUnits _ [] acc = Right acc
        addUnits wi (u :: us) acc =
          let k = finToNat u
          in case SM.lookup k acc of
               Just prev => Left ("duplicate unit " ++ show k ++ " in waves " ++ show prev ++ " and " ++ show wi)
               Nothing   => addUnits wi us (SM.insert k wi acc)

    checkUnit : SM.SortedMap Nat Nat -> CheckUnit n -> Either String ()
    checkUnit wMap cu = do
      let Just wu = SM.lookup (finToNat cu.slot) wMap
            | Nothing => Left ("unit missing wave: " ++ cu.name)
      depWaves <- traverse (\d => case SM.lookup (finToNat d) wMap of
                                    Nothing => Left ("dep missing wave: " ++ show (finToNat d))
                                    Just wd => Right (d, wd)) cu.deps
      traverse_ (\(d, wd) =>
        if wd == wu then Left ("intra-wave dependency conflict: " ++ cu.name ++ " and " ++ (index d g.units).name ++ " both in wave " ++ show wu)
        else if wd > wu then Left ("backward edge: " ++ cu.name ++ "(w" ++ show wu ++ ") -> " ++ (index d g.units).name ++ "(w" ++ show wd ++ ")")
        else Right ()) depWaves
      -- Exact topological wave minimality: wave(u) == 0 if no deps, else 1 + max(wave(deps))
      let expectedW = case depWaves of
            [] => 0
            ds => S (foldl (\mx, (_, wd) => max mx wd) 0 ds)
      unless (wu == expectedW) $
        Left ("non-minimal wave for " ++ cu.name ++ ": got " ++ show wu ++ ", expected " ++ show expectedW)

    checkWave : Wave n p -> Either String ()
    checkWave w = do
      let costs = map (\u => (index u g.units).cost) w.units
          expWork = foldl (+) 0 costs
          expCrit = foldl max 0 costs
      unless (w.waveWork == expWork) $ Left ("waveWork mismatch in wave " ++ show w.waveIdx)
      unless (w.criticalCost == expCrit) $ Left ("criticalCost mismatch in wave " ++ show w.waveIdx)
      -- Verify each bucket's load and exact partition of wave units
      traverse_ (\bk =>
        let bLoad = foldl (\a, u => a + (index u g.units).cost) 0 bk.tasks
        in unless (bk.load == bLoad) $ Left ("bucket load mismatch in wave " ++ show w.waveIdx)) (toList w.buckets)
      let expSpan = foldl (\m, bk => max m bk.load) 0 (toList w.buckets)
      unless (w.makespan == expSpan) $ Left ("makespan mismatch in wave " ++ show w.waveIdx)
      let flatTasks = sort (concatMap (\bk => map finToNat bk.tasks) (toList w.buckets))
      let waveIdxs  = map finToNat w.units
      unless (flatTasks == waveIdxs) $
        Left ("bucket task partition mismatch in wave " ++ show w.waveIdx)
