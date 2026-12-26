-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact arithmetic for online sums of gaps. This identity over naturals
||| gives no permission to reorder a floating-point reduction.
module UOp.Schedule.Apply

import Data.Bits
import Data.List
import Data.Nat
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

public export
i64T : Ty
i64T = TInt W64 Signed

public export
natMax : Nat -> Nat -> Nat
natMax Z     b     = b
natMax (S a) Z     = S a
natMax (S a) (S b) = S (natMax a b)

public export
maxList : Nat -> List Nat -> Nat
maxList acc []        = acc
maxList acc (x :: xs) = maxList (natMax acc x) xs

public export
sumGaps : Nat -> List Nat -> Nat
sumGaps _ []        = 0
sumGaps m (x :: xs) = minus m x + sumGaps m xs

||| Single-pass online step maintaining `(count, runningMax, runningGapSum)`.
public export
onlineStep : (Nat, Nat, Nat) -> Nat -> (Nat, Nat, Nat)
onlineStep (cnt, m, d) x =
  let m' = natMax m x
  in (S cnt, m', d + cnt * minus m' m + minus m' x)

public export
onlineRun : (Nat, Nat, Nat) -> List Nat -> (Nat, Nat, Nat)
onlineRun st []        = st
onlineRun st (x :: xs) = onlineRun (onlineStep st x) xs

0 lteMaxLeft : (a, b : Nat) -> LTE a (natMax a b)
lteMaxLeft Z     _     = LTEZero
lteMaxLeft (S a) Z     = reflexive {rel = LTE}
lteMaxLeft (S a) (S b) = LTESucc (lteMaxLeft a b)

0 lteMaxRight : (a, b : Nat) -> LTE b (natMax a b)
lteMaxRight Z     b     = reflexive {rel = LTE}
lteMaxRight (S _) Z     = LTEZero
lteMaxRight (S a) (S b) = LTESucc (lteMaxRight a b)

0 minusZeroSplit : (m, m' : Nat) -> LTE m m' -> m' = m + minus m' m
minusZeroSplit Z     m'     _           = sym (minusZeroRight m')
minusZeroSplit (S _) Z      p           = absurd p
minusZeroSplit (S m) (S m') (LTESucc p) = cong S (minusZeroSplit m m' p)

0 minusSplit : (x, m, m' : Nat) -> LTE x m -> LTE m m' ->
               minus m' x = minus m x + minus m' m
minusSplit Z     Z     Z      _          _          = Refl
minusSplit Z     Z     (S m') _          _          = Refl
minusSplit Z     (S m) Z      _          q          = absurd q
minusSplit Z     (S m) (S m') _          (LTESucc p) = cong S (minusZeroSplit m m' p)
minusSplit (S _) Z     _      p          _          = absurd p
minusSplit (S _) (S _) Z      _          q          = absurd q
minusSplit (S x) (S m) (S m') (LTESucc p) (LTESucc q) = minusSplit x m m' p q

public export
data AllLte : Nat -> List Nat -> Type where
  ALNil  : AllLte m []
  ALCons : LTE x m -> AllLte m xs -> AllLte m (x :: xs)

0 allLteWeaken : LTE m m' -> AllLte m xs -> AllLte m' xs
allLteWeaken _  ALNil        = ALNil
allLteWeaken le (ALCons h t) = ALCons (transitive h le) (allLteWeaken le t)

0 sumGapsRescale : (m, m' : Nat) -> (xs : List Nat) ->
                   AllLte m xs -> LTE m m' ->
                   sumGaps m' xs = sumGaps m xs + length xs * minus m' m
sumGapsRescale _ _  []        _            _  = Refl
sumGapsRescale m m' (x :: xs) (ALCons h t) le =
  rewrite minusSplit x m m' h le in
  rewrite sumGapsRescale m m' xs t le in
  rewrite sym (plusAssociative (minus m x) (minus m' m) (sumGaps m xs + length xs * minus m' m)) in
  rewrite plusAssociative (minus m' m) (sumGaps m xs) (length xs * minus m' m) in
  rewrite plusCommutative (minus m' m) (sumGaps m xs) in
  rewrite sym (plusAssociative (sumGaps m xs) (minus m' m) (length xs * minus m' m)) in
  plusAssociative (minus m x) (sumGaps m xs) (minus m' m + length xs * minus m' m)

0 onlineRunInv : (seen, rest : List Nat) -> (m : Nat) -> AllLte m seen ->
                 onlineRun (length seen, m, sumGaps m seen) rest =
                 (length seen + length rest, maxList m rest, sumGaps (maxList m rest) (seen ++ rest))
onlineRunInv seen [] m _ =
  rewrite plusZeroRightNeutral (length seen) in
  rewrite appendNilRightNeutral seen in Refl
onlineRunInv seen (x :: xs) m allLe =
  let leM : LTE m (natMax m x)
      leM = lteMaxLeft m x
      leX : LTE x (natMax m x)
      leX = lteMaxRight m x
      allSeen' : AllLte (natMax m x) seen
      allSeen' = allLteWeaken leM allLe
      allNext : AllLte (natMax m x) (seen ++ [x])
      allNext = appendAll allSeen' (ALCons leX ALNil)
      lenEq : (length (seen ++ [x]) = S (length seen))
      lenEq = lenSnoc seen x
      sumApp : (sumGaps (natMax m x) (seen ++ [x]) = sumGaps (natMax m x) seen + minus (natMax m x) x)
      sumApp = sumGapsAppend (natMax m x) seen x
      sumEq : (sumGaps m seen + length seen * minus (natMax m x) m + minus (natMax m x) x = sumGaps (natMax m x) (seen ++ [x]))
      sumEq = rewrite sumApp in rewrite sumGapsRescale m (natMax m x) seen allLe leM in Refl
      lhsEq : (onlineRun (S (length seen), natMax m x, sumGaps m seen + length seen * minus (natMax m x) m + minus (natMax m x) x) xs
               = onlineRun (length (seen ++ [x]), natMax m x, sumGaps (natMax m x) (seen ++ [x])) xs)
      lhsEq = rewrite lenEq in rewrite sumEq in Refl
      rhsLen : (length (seen ++ [x]) + length xs = length seen + S (length xs))
      rhsLen = rewrite lenEq in plusSuccRightSucc (length seen) (length xs)
      rhsApp : ((seen ++ [x]) ++ xs = seen ++ (x :: xs))
      rhsApp = sym (appendAssociative seen [x] xs)
  in trans lhsEq (rewrite sym rhsLen in rewrite sym rhsApp in onlineRunInv (seen ++ [x]) xs (natMax m x) allNext)
  where
    0 lenSnoc : (as : List a) -> (y : a) -> length (as ++ [y]) = S (length as)
    lenSnoc []        _ = Refl
    lenSnoc (_ :: as) y = cong S (lenSnoc as y)

    0 appendAll : AllLte k as -> AllLte k bs -> AllLte k (as ++ bs)
    appendAll ALNil        bs = bs
    appendAll (ALCons h t) bs = ALCons h (appendAll t bs)

    0 sumGapsAppend : (k : Nat) -> (as : List Nat) -> (y : Nat) ->
                      sumGaps k (as ++ [y]) = sumGaps k as + minus k y
    sumGapsAppend k []        y = plusZeroRightNeutral (minus k y)
    sumGapsAppend k (a :: as) y =
      rewrite sumGapsAppend k as y in plusAssociative (minus k a) (sumGaps k as) (minus k y)

||| A single scan gives the same maximum and gap sum as two passes over naturals.
public export
0 onlineRescaleSound : (xs : List Nat) ->
                       onlineRun (0, 0, 0) xs = (length xs, maxList 0 xs, sumGaps (maxList 0 xs) xs)
onlineRescaleSound xs = onlineRunInv [] xs 0 ALNil

-- Array kernels and scheduled kernels use one state thread. Only the
-- instruction emitters can mint references. The type and the reduction
-- index's region are erased once the corresponding instructions exist.
public export
i32T : Ty
i32T = TInt W32 Signed

export
data Operand : Ty -> Type where
  Result : UOpId -> Operand t

export
data IndexParam : RegionId -> Type where
  Counter : BlockArg -> IndexParam r

export
(.ref) : Operand t -> UOpId
(.ref) (Result u) = u

export
(.counter) : IndexParam r -> UOpId
(.counter) (Counter a) = a.argId

export
(.indexArg) : IndexParam r -> BlockArg
(.indexArg) (Counter a) = a

record GraphAcc where
  constructor MkGraphAcc
  nextId   : Bound Definitions
  nextRgn  : Bound Regions
  nodesRev : List UOpNode

export
data BuildM : Type -> Type where
  MkBuildM : (GraphAcc -> (a, GraphAcc)) -> BuildM a

export
Functor BuildM where
  map g (MkBuildM f) = MkBuildM (\s => let (a, s1) = f s in (g a, s1))

export
Applicative BuildM where
  pure x = MkBuildM (\s => (x, s))
  (MkBuildM ff) <*> (MkBuildM fa) = MkBuildM $ \s =>
    let (g, s1) = ff s
        (a, s2) = fa s1
    in (g a, s2)

export
Monad BuildM where
  (MkBuildM fa) >>= k = MkBuildM $ \s =>
    let (a, s1) = fa s
        MkBuildM fb = k a
    in fb s1

fresh : (UOpId -> UOpNode) -> BuildM UOpId
fresh node = MkBuildM $ \st =>
  let (nid, end) = allot st.nextId
  in (nid, { nextId := end, nodesRev $= (node nid ::) } st)

||| Child regions are numbered from 1. `buildFnGraph` owns the root region 0.
export
freshRgn : BuildM RegionId
freshRgn = MkBuildM $ \st => let (r, end) = allot st.nextRgn in (r, { nextRgn := end } st)

emitRecipe : RegionId -> PureKey -> BuildM UOpId
emitRecipe r key = fresh $ \u => recipeNode u r key

emitBits : Width -> Signedness -> Integer -> RegionId -> BuildM UOpId
emitBits w sign n r = emitRecipe r (PKConst (CBits w sign (maskBits w n)))

export
blockParam : Ty -> OwnershipMode -> BuildM BlockArg
blockParam ty mode = MkBuildM $ \st =>
  let (u, end) = allot st.nextId in (MkBlockArg u ty mode, { nextId := end } st)

||| Keep the argument that binds this typed operand beside its use.
export
typedParam : (t : Ty) -> OwnershipMode -> BuildM (BlockArg, Operand t)
typedParam t mode = do
  arg <- blockParam t mode
  pure (arg, Result arg.argId)

export
emitI64 : Integer -> RegionId -> BuildM UOpId
emitI64 = emitBits W64 Signed

export
emitU64 : Integer -> RegionId -> BuildM UOpId
emitU64 = emitBits W64 Unsigned

export
emitU32 : Integer -> RegionId -> BuildM UOpId
emitU32 = emitBits W32 Unsigned

export
extent : Nat -> RegionId -> BuildM (Operand (TInt W64 Signed))
extent n r = Result <$> emitI64 (cast n) r

export
int32 : Integer -> RegionId -> BuildM (Operand (TInt W32 Signed))
int32 v r = Result <$> emitBits W32 Signed v r

export
reductionIndex : (body : RegionId) -> BuildM (IndexParam body)
reductionIndex body = Counter <$> blockParam i64T Borrow

export
emitBool : Bool -> RegionId -> BuildM UOpId
emitBool b r = emitRecipe r (PKConst (CBool b))

export
emitFloatBits : (ty : Ty) -> {auto 0 flt : IsArithFloat ty} -> Bits64 -> RegionId -> BuildM UOpId
emitFloatBits TF64 bits r = emitRecipe r (PKConst (CF64 bits))
emitFloatBits ty {flt} bits r = do
  c64 <- emitRecipe r (PKConst (CF64 bits))
  emitRecipe r (PKCast CastNumNarrow ty c64 {scalar = floatCast CastNumNarrow flt})

export
floatValue : (t : Ty) -> {auto 0 flt : IsArithFloat t} -> Bits64 -> RegionId -> BuildM (Operand t)
floatValue t {flt} bits r = Result <$> emitFloatBits t {flt} bits r

export
emitAlu : (op : AluOp) -> Ty -> RegionId -> (xs : List UOpId) ->
          {auto 0 size : aluArity op = length xs} -> BuildM UOpId
emitAlu op ty r srcs {size} = emitRecipe r (PKAlu op ty srcs {size})

export
emitCast : (cop : CastOp) -> (ty : Ty) -> RegionId -> UOpId ->
           {auto 0 scalar : scalarCast cop ty = True} -> BuildM UOpId
emitCast cop ty r src {scalar} = emitRecipe r (PKCast cop ty src {scalar})

export
emitWhere : (ty : Ty) -> {auto 0 scalar : isManagedTy ty = False} ->
            RegionId -> UOpId -> UOpId -> UOpId -> BuildM UOpId
emitWhere ty {scalar} r c a b = emitRecipe r (PKWhere ty c a b {scalar})

export
whereValue : (ty : Ty) -> {auto 0 scalar : isManagedTy ty = False} ->
             RegionId -> UOpId -> UOpId -> UOpId -> BuildM (Operand ty)
whereValue t {scalar} r c a b = Result <$> emitWhere t {scalar} r c a b

export
emitBoolAnd : RegionId -> UOpId -> UOpId -> BuildM UOpId
emitBoolAnd r a b = emitBool False r >>= emitWhere TBool r a b

export
rowIndex : RegionId -> UOpId -> UOpId -> UOpId -> BuildM UOpId
rowIndex r i stride j = do
  base <- emitAlu AluMul i64T r [i, stride]
  emitAlu AluAdd i64T r [base, j]

-- Empty domains have no addresses. Keep the physical pitch positive
-- without substituting it for a zero trip count.
export
pitch : Nat -> UOpId -> BuildM UOpId
pitch Z _ = emitI64 1 rootId
pitch (S _) bound = pure bound

||| Scratch for plain elements only. A managed element is refused here.
export
emitAllocLocal : (elem : Ty) -> {auto 0 plain : zeroSlotTy elem = True} ->
                 RegionId -> UOpId -> BuildM UOpId
emitAllocLocal elem r count =
  fresh $ \u => (mkStmtNode u (TLArray 1 elem) r [count] (InstAlloc AllocLocal)).node

export
emitLoad : Ty -> RegionId -> UOpId -> UOpId -> BuildM UOpId
emitLoad ty r buf ix = fresh $ \u => (mkStmtNode u ty r [buf, ix] InstLoad).node

export
emitStore : RegionId -> UOpId -> UOpId -> UOpId -> BuildM UOpId
emitStore r buf ix val = fresh $ \u => (mkStmtNode u TUnit r [buf, ix, val] InstStore).node

export
emitRange : AxisKind -> RegionId -> UOpId -> RegionId -> BuildM UOpId
emitRange ax r ext bodyR = fresh $ \u => (mkStmtNode u TUnit r [ext] (InstRange ax bodyR)).node

emitReturn : RegionId -> UOpId -> BuildM UOpId
emitReturn r val = fresh $ \u => (mkTermNode u r [val] InstReturn).node

export
emitUnitRet : RegionId -> BuildM UOpId
emitUnitRet r = do
  u <- emitRecipe r (PKConst CUnit)
  emitReturn r u

export
buildFnGraph : String -> Ty -> BuildM (List RegionNode) -> FnGraph
buildFnGraph nm retT (MkBuildM build) =
  let (rgns, st) = build (MkGraphAcc emptyBound (snd (allot emptyBound)) [])
  in MkFnGraph nm retT rootId (reverse st.nodesRev) rgns

export
aluValue : (op : AluOp) -> (t : Ty) -> RegionId -> (xs : List UOpId) ->
           {auto 0 size : aluArity op = length xs} -> BuildM (Operand t)
aluValue op t r src {size} = Result <$> emitAlu op t r src {size}

export
loadValue : (t : Ty) -> RegionId -> UOpId -> UOpId -> BuildM (Operand t)
loadValue t r buf ix = Result <$> emitLoad t r buf ix

||| Close the body and emit its parent together. The index belongs to this
||| body. Its return and the seed have one type, which determines the result.
export
emitReduce : FpContract -> (ac : AcOp) -> {t : Ty} -> {auto 0 ok : ReduceTyping ac t} ->
             RegionId -> Operand (TInt W64 Signed) -> Operand t -> (body : RegionId) ->
             IndexParam body -> List UOpId -> Operand t -> BuildM (Operand t, RegionNode)
emitReduce contract ac {t} {ok} parent count seed body ix stmts element = do
  ret <- emitReturn body element.ref
  result <- fresh $ \u => mkReduction u contract ac t {ok} parent count.ref seed.ref body
  pure (Result result, MkRegionNode body (Just parent) RgnReduceBody [ix.indexArg] [] stmts ret)
