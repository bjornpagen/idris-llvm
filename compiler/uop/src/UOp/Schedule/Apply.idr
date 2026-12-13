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
import UOp.Schedule.Spec

%default total

i64Ty : Ty
i64Ty = TInt W64 Signed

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
  Counter : UOpId -> IndexParam r

export
(.ref) : Operand t -> UOpId
(.ref) (Result u) = u

export
(.counter) : IndexParam r -> UOpId
(.counter) (Counter u) = u

record GraphAcc where
  constructor MkGraphAcc
  nextId   : UOpId
  nodesRev : List UOpNode

export
data BuildM : Type -> Type where
  MkBuildM : (GraphAcc -> (a, GraphAcc)) -> BuildM a

runBuildM : BuildM a -> (a, List UOpNode)
runBuildM (MkBuildM f) =
  let (x, st) = f (MkGraphAcc 0 [])
  in (x, reverse st.nodesRev)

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
  let nid = st.nextId
  in (nid, MkGraphAcc (S nid) (node nid :: st.nodesRev))

emitNode : Bits16 -> Ty -> RegionId -> List UOpId -> Instruction -> BuildM UOpId
emitNode fl ty r src ins = fresh $ \u => MkUOpNode u fl ty r src ins

export
emitParam : Nat -> OwnershipMode -> Ty -> RegionId -> BuildM UOpId
emitParam slot mode ty r = emitNode 0 ty r [] (InstParam slot mode)

export
emitI64 : Integer -> RegionId -> BuildM UOpId
emitI64 v r = emitNode 0 i64Ty r [] (InstConst (CBits W64 Signed (maskBits W64 v)))

export
emitU64 : Integer -> RegionId -> BuildM UOpId
emitU64 v r = emitNode 0 (TInt W64 Unsigned) r [] (InstConst (CBits W64 Unsigned (maskBits W64 v)))

export
emitU32 : Integer -> RegionId -> BuildM UOpId
emitU32 v r = emitNode 0 (TInt W32 Unsigned) r [] (InstConst (CBits W32 Unsigned (maskBits W32 v)))

export
extent : Nat -> RegionId -> BuildM (Operand (TInt W64 Signed))
extent n r = Result <$> emitI64 (cast n) r

export
extentParam : Nat -> RegionId -> BuildM (Operand (TInt W64 Signed))
extentParam slot r = Result <$> emitParam slot Borrow i64Ty r

export
int32 : Integer -> RegionId -> BuildM (Operand (TInt W32 Signed))
int32 v r = Result <$> emitNode 0 i32T r [] (InstConst (CBits W32 Signed (maskBits W32 v)))

export
reductionIndex : (body : RegionId) -> BuildM (IndexParam body)
reductionIndex body = Counter <$> emitParam 0 Borrow i64Ty body

export
emitBool : Bool -> RegionId -> BuildM UOpId
emitBool b r = emitNode 0 TBool r [] (InstConst (CBool b))

export
emitFloatBits : Ty -> Bits64 -> RegionId -> BuildM UOpId
emitFloatBits TF64 bits r = emitNode 0 TF64 r [] (InstConst (CF64 bits))
emitFloatBits ty   bits r = do
  c64 <- emitNode 0 TF64 r [] (InstConst (CF64 bits))
  emitNode 0 ty r [c64] (InstCast CastNumNarrow)

export
floatValue : (t : Ty) -> {auto 0 flt : IsArithFloat t} -> Bits64 -> RegionId -> BuildM (Operand t)
floatValue t bits r = Result <$> emitFloatBits t bits r

export
emitZero : (t : Ty) -> {auto 0 ok : ReduceTyping AcAdd t} -> RegionId -> BuildM (Operand t)
emitZero (TInt w s) r = Result <$> emitNode 0 (TInt w s) r [] (InstConst (CBits w s 0))
emitZero t r = Result <$> emitFloatBits t f64PosZeroBits r

export
emitAlu : AluOp -> Ty -> RegionId -> List UOpId -> BuildM UOpId
emitAlu op ty r srcs = emitNode 0 ty r srcs (InstAlu op)

export
emitCast : CastOp -> Ty -> RegionId -> UOpId -> BuildM UOpId
emitCast cop ty r src = emitNode 0 ty r [src] (InstCast cop)

export
emitWhere : Ty -> RegionId -> UOpId -> UOpId -> UOpId -> BuildM UOpId
emitWhere ty r cond tVal fVal = emitNode 0 ty r [cond, tVal, fVal] InstWhere

export
emitBoolAnd : RegionId -> UOpId -> UOpId -> BuildM UOpId
emitBoolAnd r a b = do
  cFalse <- emitBool False r
  emitWhere TBool r a b cFalse

export
emitLoad : Ty -> RegionId -> UOpId -> UOpId -> BuildM UOpId
emitLoad ty r buf ix = emitNode 0 ty r [buf, ix] (InstLoad LoadBorrow)

export
emitStore : RegionId -> UOpId -> UOpId -> UOpId -> BuildM UOpId
emitStore r buf ix val = emitNode 0 TUnit r [buf, ix, val] (InstStore StoreRaw)

export
emitRange : Bits16 -> AxisKind -> RegionId -> UOpId -> RegionId -> BuildM UOpId
emitRange fl ax r ext bodyR = emitNode fl TUnit r [ext] (InstRange ax bodyR)

emitReturn : RegionId -> UOpId -> BuildM UOpId
emitReturn r val = emitNode 0 TUnit r [val] InstReturn

export
emitUnitRet : RegionId -> BuildM UOpId
emitUnitRet r = do
  u <- emitNode 0 TUnit r [] (InstConst CUnit)
  emitReturn r u

export
buildFnGraph : String -> List (Ty, OwnershipMode) -> Ty -> BuildM (List RegionNode) -> FnGraph
buildFnGraph nm ps retT body =
  let (rgns, ns) = runBuildM body
  in MkFnGraph nm ps retT 0 ns rgns

export
aluValue : AluOp -> (t : Ty) -> RegionId -> List UOpId -> BuildM (Operand t)
aluValue op t r src = Result <$> emitAlu op t r src

export
whereValue : (t : Ty) -> RegionId -> UOpId -> UOpId -> UOpId -> BuildM (Operand t)
whereValue t r cond yes no = Result <$> emitWhere t r cond yes no

export
loadValue : (t : Ty) -> RegionId -> UOpId -> UOpId -> BuildM (Operand t)
loadValue t r buf ix = Result <$> emitLoad t r buf ix

||| Close the body and emit its parent together. The index belongs to this
||| body. Its return and the seed have one type, which determines the result.
export
emitReduce : Bits16 -> (ac : AcOp) -> {t : Ty} -> {auto 0 ok : ReduceTyping ac t} ->
             RegionId -> Operand (TInt W64 Signed) -> Operand t -> (body : RegionId) ->
             IndexParam body -> List UOpId -> Operand t -> BuildM (Operand t, RegionNode)
emitReduce fl ac {t} {ok} parent count seed body ix stmts element = do
  ret <- emitReturn body element.ref
  result <- fresh $ \u => mkReduction u fl ac t {ok} parent count.ref seed.ref body
  pure (Result result, MkRegionNode body (Just parent) RgnReduceBody [ix.counter] stmts ret)

-- Both matrix builders have exactly this loop nest and arithmetic.
-- The optional second pass owns a separate parameter and range.
gemmLoop : (t : Ty) -> {auto 0 ok : ReduceTyping AcAdd t} ->
           UOpId -> UOpId -> UOpId -> UOpId -> UOpId -> Operand (TInt W64 Signed) ->
           BuildM (UOpId, List RegionNode)
gemmLoop t a b c rows cols inner = do
  i <- emitParam 0 Borrow i64Ty 1
  j <- emitParam 0 Borrow i64Ty 2
  seed <- emitZero t 2
  k <- reductionIndex 3
  iK <- emitAlu AluMul i64Ty 3 [i, inner.ref]
  ai <- emitAlu AluAdd i64Ty 3 [iK, k.counter]
  av <- emitLoad t 3 a ai
  kN <- emitAlu AluMul i64Ty 3 [k.counter, cols]
  bi <- emitAlu AluAdd i64Ty 3 [kN, j]
  bv <- emitLoad t 3 b bi
  product <- aluValue (if isFloatTy t then AluFMul else AluMul) t 3 [av, bv]
  (dot, body) <- emitReduce 0 AcAdd 2 inner seed 3 k [av, bv] product
  iN <- emitAlu AluMul i64Ty 2 [i, cols]
  ci <- emitAlu AluAdd i64Ty 2 [iN, j]
  store <- emitStore 2 c ci dot.ref
  endJ <- emitUnitRet 2
  js <- emitRange 0 AxisLoop 1 cols 2
  endI <- emitUnitRet 1
  is <- emitRange 0 AxisLoop 0 rows 1
  pure (is, [ MkRegionNode 1 (Just 0) RgnRangeBody [i] [js] endI
            , MkRegionNode 2 (Just 1) RgnRangeBody [j] [dot.ref, store] endJ
            , body ])

||| Row-major multiplication with a zero seed and ordered scalar arithmetic.
export
mkGemmGraph : String -> (t : Ty) -> {auto 0 ok : ReduceTyping AcAdd t} ->
              (m, n, k : Nat) -> FnGraph
mkGemmGraph nm t m n k =
  let arr = (TLArray 1 t, Borrow)
  in buildFnGraph nm [arr, arr, arr] TUnit $ do
       a <- emitParam 0 Borrow (fst arr) 0
       b <- emitParam 1 Borrow (fst arr) 0
       c <- emitParam 2 Borrow (fst arr) 0
       rows <- emitI64 (cast m) 0
       cols <- emitI64 (cast n) 0
       inner <- extent k 0
       (outer, nest) <- gemmLoop t a b c rows cols inner
       done <- emitUnitRet 0
       pure (MkRegionNode 0 Nothing RgnFnBody [a,b,c] [outer] done :: nest)

||| Matrix multiplication followed by a separate bias and ReLU pass.
export
mkGemmBiasReluGraph : String -> (t : Ty) -> {auto 0 ok : ReduceTyping AcAdd t} ->
                      (m, n, k : Nat) -> FnGraph
mkGemmBiasReluGraph nm t m n k =
  let arr = (TLArray 1 t, Borrow)
  in buildFnGraph nm [arr, arr, arr, arr] TUnit $ do
       a <- emitParam 0 Borrow (fst arr) 0
       b <- emitParam 1 Borrow (fst arr) 0
       c <- emitParam 2 Borrow (fst arr) 0
       bias <- emitParam 3 Borrow (fst arr) 0
       rows <- emitI64 (cast m) 0
       cols <- emitI64 (cast n) 0
       inner <- extent k 0
       (outer, nest) <- gemmLoop t a b c rows cols inner
       i <- emitParam 0 Borrow i64Ty 4
       j <- emitParam 0 Borrow i64Ty 5
       row <- emitAlu AluMul i64Ty 5 [i, cols]
       ci <- emitAlu AluAdd i64Ty 5 [row, j]
       cv <- emitLoad t 5 c ci
       bv <- emitLoad t 5 bias j
       sum <- emitAlu (if isFloatTy t then AluFAdd else AluAdd) t 5 [cv, bv]
       z <- emitZero t 5
       relu <- emitAlu AluMax t 5 [sum, z.ref]
       store <- emitStore 5 c ci relu
       endJ <- emitUnitRet 5
       js <- emitRange 0 AxisLoop 4 cols 5
       endI <- emitUnitRet 4
       is <- emitRange 0 AxisLoop 0 rows 4
       done <- emitUnitRet 0
       pure (MkRegionNode 0 Nothing RgnFnBody [a,b,c,bias] [outer,is] done :: nest ++
             [ MkRegionNode 4 (Just 0) RgnRangeBody [i] [js] endI
             , MkRegionNode 5 (Just 4) RgnRangeBody [j] [cv,bv,store] endJ ])

||| Row maximum seeded with zero, followed by a sum of exp(x - max)
||| for floats or a sum of max - x for integers.
export
mkTwoPassReduceGraph : String -> (t : Ty) -> {auto 0 add : ReduceTyping AcAdd t} ->
                       {auto 0 top : ReduceTyping AcMax t} -> (rows, cols : Nat) -> FnGraph
mkTwoPassReduceGraph nm t rows cols =
  let arr = (TLArray 1 t, Borrow)
  in buildFnGraph nm [arr,arr] TUnit $ do
       x <- emitParam 0 Borrow (fst arr) 0
       dst <- emitParam 1 Borrow (fst arr) 0
       m <- emitI64 (cast rows) 0
       n <- extent cols 0
       i <- emitParam 0 Borrow i64Ty 1
       row <- emitAlu AluMul i64Ty 1 [i,n.ref]
       z <- emitZero t 1
       j <- reductionIndex 2
       ix <- emitAlu AluAdd i64Ty 2 [row,j.counter]
       v <- loadValue t 2 x ix
       (largest, first) <- emitReduce 0 AcMax 1 n z 2 j [v.ref] v
       k <- reductionIndex 3
       iy <- emitAlu AluAdd i64Ty 3 [row,k.counter]
       w <- emitLoad t 3 x iy
       term <- if isFloatTy t
                 then do d <- emitAlu AluFSub t 3 [w,largest.ref]
                         aluValue AluExp t 3 [d]
                 else aluValue AluSub t 3 [largest.ref,w]
       (totalSum, second) <- emitReduce 0 AcAdd 1 n z 3 k [w] term
       store <- emitStore 1 dst i totalSum.ref
       endI <- emitUnitRet 1
       outer <- emitRange 0 AxisLoop 0 m 1
       done <- emitUnitRet 0
       pure [ MkRegionNode 0 Nothing RgnFnBody [x,dst] [outer] done
            , MkRegionNode 1 (Just 0) RgnRangeBody [i] [largest.ref,totalSum.ref,store] endI
            , first, second ]

||| Build a small bit-exact executable `i64` `FnGraph` for `UOp.Eval.runFn` differential parity!
public export
buildEvalKernelGraph : KernelKind -> FnGraph
buildEvalKernelGraph KGemm               = mkGemmGraph "eval_gemm" i64Ty 4 4 4
buildEvalKernelGraph KGemvBatch1         = mkGemmGraph "eval_gemv_b1" i64Ty 1 8 8
buildEvalKernelGraph KGemmBiasRelu       = mkGemmBiasReluGraph "eval_gemm_bias_relu" i64Ty 4 4 4
buildEvalKernelGraph KOnlineSoftmax      = mkTwoPassReduceGraph "eval_online_softmax" i64Ty 2 8
buildEvalKernelGraph KLayerNorm          = mkTwoPassReduceGraph "eval_layernorm" i64Ty 2 8
buildEvalKernelGraph KFlashAttentionTile = mkGemmBiasReluGraph "eval_flash_attn" i64Ty 4 4 4
