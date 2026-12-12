-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact arithmetic for online sums of gaps. This identity over naturals
||| gives no permission to reorder a floating-point reduction.
module UOp.Schedule.Apply

import Data.List
import Data.Nat
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Pass.TailLoop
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

emitUnitReturn : RegionId -> FnGraph -> (UOpId, FnGraph)
emitUnitReturn r fg =
  let (uc, fg1) = appendFreshNode 0 TUnit r [] (InstConst CUnit) fg
  in appendFreshNode 0 TUnit r [uc] InstReturn fg1

emitZeroConstFor : Ty -> RegionId -> FnGraph -> (UOpId, FnGraph)
emitZeroConstFor TF64 r fg = appendFreshNode 0 TF64 r [] (InstConst (CF64 f64PosZeroBits)) fg
emitZeroConstFor (TInt w s) r fg = appendFreshNode 0 (TInt w s) r [] (InstConst (CBits w s 0)) fg
emitZeroConstFor t r fg =
  -- For TF32/TF16/TBF16, narrow from TF64 0.0 so `verifyFn` passes strictly!
  let (z64, fg1) = appendFreshNode 0 TF64 r [] (InstConst (CF64 f64PosZeroBits)) fg
  in appendFreshNode 0 t r [z64] (InstCast CastNumNarrow) fg1

mulAluFor : Ty -> AluOp
mulAluFor t = if isFloatTy t then AluFMul else AluMul

addAluFor : Ty -> AluOp
addAluFor t = if isFloatTy t then AluFAdd else AluAdd

||| Build a verified baseline GEMM `FnGraph`: `C[i*N + j] = sum_{k<K} A[i*K + k] * B[k*N + j]`.
public export
mkGemmGraph : String -> Ty -> (m, n, k : Nat) -> FnGraph
mkGemmGraph nm elemTy m n k =
  let arrT = TLArray 1 elemTy
      fg0  = MkFnGraph nm [(arrT, Borrow), (arrT, Borrow), (arrT, Borrow)] TUnit 0 [] []
      (pA,  f1) = appendFreshNode 0 arrT  0 [] (InstParam 0 Borrow) fg0
      (pB,  f2) = appendFreshNode 0 arrT  0 [] (InstParam 1 Borrow) f1
      (pC,  f3) = appendFreshNode 0 arrT  0 [] (InstParam 2 Borrow) f2
      (cM,  f4) = appendFreshNode 0 i64Ty 0 [] (InstConst (CBits W64 Signed (cast m))) f3
      (cN,  f5) = appendFreshNode 0 i64Ty 0 [] (InstConst (CBits W64 Signed (cast n))) f4
      (cK,  f6) = appendFreshNode 0 i64Ty 0 [] (InstConst (CBits W64 Signed (cast k))) f5
      -- Region 1: outer M range (`pI`)
      (pI,  f7) = appendFreshNode 0 i64Ty 1 [] (InstParam 0 Borrow) f6
      -- Region 2: inner N range (`pJ`)
      (pJ,  f8) = appendFreshNode 0 i64Ty 2 [] (InstParam 0 Borrow) f7
      (z0,  f9) = emitZeroConstFor elemTy 2 f8
      -- Region 3: K reduction (`pK`)
      (pK, f10) = appendFreshNode 0 i64Ty 3 [] (InstParam 0 Borrow) f9
      (iK, f11) = appendFreshNode 0 i64Ty 3 [pI, cK] (InstAlu AluMul) f10
      (aIx,f12) = appendFreshNode 0 i64Ty 3 [iK, pK] (InstAlu AluAdd) f11
      (aV, f13) = appendFreshNode 0 elemTy 3 [pA, aIx] (InstLoad LoadBorrow) f12
      (kN, f14) = appendFreshNode 0 i64Ty 3 [pK, cN] (InstAlu AluMul) f13
      (bIx,f15) = appendFreshNode 0 i64Ty 3 [kN, pJ] (InstAlu AluAdd) f14
      (bV, f16) = appendFreshNode 0 elemTy 3 [pB, bIx] (InstLoad LoadBorrow) f15
      (pr, f17) = appendFreshNode 0 elemTy 3 [aV, bV] (InstAlu (mulAluFor elemTy)) f16
      (r3t,f18) = appendFreshNode 0 TUnit 3 [pr] InstReturn f17
      -- Finish Region 2: reduce K, store C[i*N + j]
      (red,f19) = appendFreshNode 0 elemTy 2 [cK, z0] (InstReduce AcAdd 3) f18
      (iN, f20) = appendFreshNode 0 i64Ty 2 [pI, cN] (InstAlu AluMul) f19
      (cIx,f21) = appendFreshNode 0 i64Ty 2 [iN, pJ] (InstAlu AluAdd) f20
      (stC,f22) = appendFreshNode 0 TUnit 2 [pC, cIx, red] (InstStore StoreRaw) f21
      (r2t,f23) = emitUnitReturn 2 f22
      -- Finish Region 1: N range
      (rnN,f24) = appendFreshNode 0 TUnit 1 [cN] (InstRange AxisLoop 2) f23
      (r1t,f25) = emitUnitReturn 1 f24
      -- Finish Region 0: M range
      (rnM,f26) = appendFreshNode 0 TUnit 0 [cM] (InstRange AxisLoop 1) f25
      (r0t,f27) = emitUnitReturn 0 f26
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pA, pB, pC] [rnM]      r0t
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pI]         [rnN]      r1t
             , MkRegionNode 2 (Just 1) RgnRangeBody  [pJ]         [red, stC] r2t
             , MkRegionNode 3 (Just 2) RgnReduceBody [pK]         [aV, bV]   r3t ]
  in { regions := rgns } f27

||| Build a verified baseline unfused GEMM + Bias + ReLU `FnGraph` with two loops.
public export
mkGemmBiasReluGraph : String -> Ty -> (m, n, k : Nat) -> FnGraph
mkGemmBiasReluGraph nm elemTy m n k =
  let arrT = TLArray 1 elemTy
      fg0  = MkFnGraph nm [(arrT, Borrow), (arrT, Borrow), (arrT, Borrow), (arrT, Borrow)] TUnit 0 [] []
      (pA,   f1) = appendFreshNode 0 arrT  0 [] (InstParam 0 Borrow) fg0
      (pB,   f2) = appendFreshNode 0 arrT  0 [] (InstParam 1 Borrow) f1
      (pC,   f3) = appendFreshNode 0 arrT  0 [] (InstParam 2 Borrow) f2
      (pBi,  f4) = appendFreshNode 0 arrT  0 [] (InstParam 3 Borrow) f3
      (cM,   f5) = appendFreshNode 0 i64Ty 0 [] (InstConst (CBits W64 Signed (cast m))) f4
      (cN,   f6) = appendFreshNode 0 i64Ty 0 [] (InstConst (CBits W64 Signed (cast n))) f5
      (cK,   f7) = appendFreshNode 0 i64Ty 0 [] (InstConst (CBits W64 Signed (cast k))) f6
      -- Loop 1 (Regions 1, 2, 3): GEMM -> C
      (pI,   f8) = appendFreshNode 0 i64Ty 1 [] (InstParam 0 Borrow) f7
      (pJ,   f9) = appendFreshNode 0 i64Ty 2 [] (InstParam 0 Borrow) f8
      (z0,  f10) = emitZeroConstFor elemTy 2 f9
      (pK,  f11) = appendFreshNode 0 i64Ty 3 [] (InstParam 0 Borrow) f10
      (iK,  f12) = appendFreshNode 0 i64Ty 3 [pI, cK] (InstAlu AluMul) f11
      (aIx, f13) = appendFreshNode 0 i64Ty 3 [iK, pK] (InstAlu AluAdd) f12
      (aV,  f14) = appendFreshNode 0 elemTy 3 [pA, aIx] (InstLoad LoadBorrow) f13
      (kN,  f15) = appendFreshNode 0 i64Ty 3 [pK, cN] (InstAlu AluMul) f14
      (bIx, f16) = appendFreshNode 0 i64Ty 3 [kN, pJ] (InstAlu AluAdd) f15
      (bV,  f17) = appendFreshNode 0 elemTy 3 [pB, bIx] (InstLoad LoadBorrow) f16
      (pr,  f18) = appendFreshNode 0 elemTy 3 [aV, bV] (InstAlu (mulAluFor elemTy)) f17
      (r3t, f19) = appendFreshNode 0 TUnit 3 [pr] InstReturn f18
      (red, f20) = appendFreshNode 0 elemTy 2 [cK, z0] (InstReduce AcAdd 3) f19
      (iN,  f21) = appendFreshNode 0 i64Ty 2 [pI, cN] (InstAlu AluMul) f20
      (cIx, f22) = appendFreshNode 0 i64Ty 2 [iN, pJ] (InstAlu AluAdd) f21
      (stC, f23) = appendFreshNode 0 TUnit 2 [pC, cIx, red] (InstStore StoreRaw) f22
      (r2t, f24) = emitUnitReturn 2 f23
      (rnN, f25) = appendFreshNode 0 TUnit 1 [cN] (InstRange AxisLoop 2) f24
      (r1t, f26) = emitUnitReturn 1 f25
      (rnM, f27) = appendFreshNode 0 TUnit 0 [cM] (InstRange AxisLoop 1) f26
      -- Loop 2 (Regions 4, 5): Unfused Bias + ReLU epilogue over C
      (eI,  f28) = appendFreshNode 0 i64Ty 4 [] (InstParam 0 Borrow) f27
      (eJ,  f29) = appendFreshNode 0 i64Ty 5 [] (InstParam 0 Borrow) f28
      (eiN, f30) = appendFreshNode 0 i64Ty 5 [eI, cN] (InstAlu AluMul) f29
      (ecIx,f31) = appendFreshNode 0 i64Ty 5 [eiN, eJ] (InstAlu AluAdd) f30
      (ldC, f32) = appendFreshNode 0 elemTy 5 [pC, ecIx] (InstLoad LoadBorrow) f31
      (ldB, f33) = appendFreshNode 0 elemTy 5 [pBi, eJ]  (InstLoad LoadBorrow) f32
      (addB,f34) = appendFreshNode 0 elemTy 5 [ldC, ldB] (InstAlu (addAluFor elemTy)) f33
      (zR,  f35) = emitZeroConstFor elemTy 5 f34
      (relu,f36) = appendFreshNode 0 elemTy 5 [addB, zR] (InstAlu AluMax) f35
      (stE, f37) = appendFreshNode 0 TUnit 5 [pC, ecIx, relu] (InstStore StoreRaw) f36
      (r5t, f38) = emitUnitReturn 5 f37
      (enN, f39) = appendFreshNode 0 TUnit 4 [cN] (InstRange AxisLoop 5) f38
      (r4t, f40) = emitUnitReturn 4 f39
      (enM, f41) = appendFreshNode 0 TUnit 0 [cM] (InstRange AxisLoop 4) f40
      (r0t, f42) = emitUnitReturn 0 f41
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pA, pB, pC, pBi] [rnM, enM]      r0t
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pI]              [rnN]           r1t
             , MkRegionNode 2 (Just 1) RgnRangeBody  [pJ]              [red, stC]      r2t
             , MkRegionNode 3 (Just 2) RgnReduceBody [pK]              [aV, bV]        r3t
             , MkRegionNode 4 (Just 0) RgnRangeBody  [eI]              [enN]           r4t
             , MkRegionNode 5 (Just 4) RgnRangeBody  [eJ]              [ldC, ldB, stE] r5t ]
  in { regions := rgns } f42

||| Build a verified baseline 2-pass Row-Reduction `FnGraph` (Softmax / LayerNorm):
|||   Pass 1: `m = Reduce AcMax(cols, 0, \c => X[row*cols + c])`
|||   Pass 2: `d = Reduce AcAdd(cols, 0, \c => if float then exp(X[...] - m) else m - X[...])`
|||   Store `out[row] = d`.
public export
mkTwoPassReduceGraph : String -> Ty -> (rows, cols : Nat) -> FnGraph
mkTwoPassReduceGraph nm elemTy rows cols =
  let arrT = TLArray 1 elemTy
      fg0  = MkFnGraph nm [(arrT, Borrow), (arrT, Borrow)] TUnit 0 [] []
      (pX,   f1) = appendFreshNode 0 arrT  0 [] (InstParam 0 Borrow) fg0
      (pOut, f2) = appendFreshNode 0 arrT  0 [] (InstParam 1 Borrow) f1
      (cR,   f3) = appendFreshNode 0 i64Ty 0 [] (InstConst (CBits W64 Signed (cast rows))) f2
      (cC,   f4) = appendFreshNode 0 i64Ty 0 [] (InstConst (CBits W64 Signed (cast cols))) f3
      -- Region 1: row range (`pRow`)
      (pRow, f5) = appendFreshNode 0 i64Ty 1 [] (InstParam 0 Borrow) f4
      (rOff, f6) = appendFreshNode 0 i64Ty 1 [pRow, cC] (InstAlu AluMul) f5
      (zM,   f7) = emitZeroConstFor elemTy 1 f6
      (zS,   f8) = emitZeroConstFor elemTy 1 f7
      -- Region 2: Pass 1 max reduction (`pC1`)
      (pC1,  f9) = appendFreshNode 0 i64Ty 2 [] (InstParam 0 Borrow) f8
      (ix1, f10) = appendFreshNode 0 i64Ty 2 [rOff, pC1] (InstAlu AluAdd) f9
      (ld1, f11) = appendFreshNode 0 elemTy 2 [pX, ix1] (InstLoad LoadBorrow) f10
      (r2t, f12) = appendFreshNode 0 TUnit 2 [ld1] InstReturn f11
      (rMax,f13) = appendFreshNode 0 elemTy 1 [cC, zM] (InstReduce AcMax 2) f12
      -- Region 3: Pass 2 shifted-sum / exp-sum reduction (`pC2`)
      (pC2, f14) = appendFreshNode 0 i64Ty 3 [] (InstParam 0 Borrow) f13
      (ix2, f15) = appendFreshNode 0 i64Ty 3 [rOff, pC2] (InstAlu AluAdd) f14
      (ld2, f16) = appendFreshNode 0 elemTy 3 [pX, ix2] (InstLoad LoadBorrow) f15
      (val2,f17) = if isFloatTy elemTy
                     then let (df, fa) = appendFreshNode 0 elemTy 3 [ld2, rMax] (InstAlu AluFSub) f16
                          in appendFreshNode 0 elemTy 3 [df] (InstAlu AluExp) fa
                     else appendFreshNode 0 elemTy 3 [rMax, ld2] (InstAlu AluSub) f16
      (r3t, f18) = appendFreshNode 0 TUnit 3 [val2] InstReturn f17
      (rSum,f19) = appendFreshNode 0 elemTy 1 [cC, zS] (InstReduce AcAdd 3) f18
      (stO, f20) = appendFreshNode 0 TUnit 1 [pOut, pRow, rSum] (InstStore StoreRaw) f19
      (r1t, f21) = emitUnitReturn 1 f20
      (rngR,f22) = appendFreshNode 0 TUnit 0 [cR] (InstRange AxisLoop 1) f21
      (r0t, f23) = emitUnitReturn 0 f22
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pOut] [rngR]          r0t
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow]     [rMax, rSum, stO] r1t
             , MkRegionNode 2 (Just 1) RgnReduceBody [pC1]      [ld1]           r2t
             , MkRegionNode 3 (Just 1) RgnReduceBody [pC2]      [ld2]           r3t ]
  in { regions := rgns } f23

||| Build a small bit-exact executable `i64` `FnGraph` for `UOp.Eval.runFn` differential parity!
public export
buildEvalKernelGraph : KernelKind -> FnGraph
buildEvalKernelGraph KGemm               = mkGemmGraph "eval_gemm" i64Ty 4 4 4
buildEvalKernelGraph KGemvBatch1         = mkGemmGraph "eval_gemv_b1" i64Ty 1 8 8
buildEvalKernelGraph KGemmBiasRelu       = mkGemmBiasReluGraph "eval_gemm_bias_relu" i64Ty 4 4 4
buildEvalKernelGraph KOnlineSoftmax      = mkTwoPassReduceGraph "eval_online_softmax" i64Ty 2 8
buildEvalKernelGraph KLayerNorm          = mkTwoPassReduceGraph "eval_layernorm" i64Ty 2 8
buildEvalKernelGraph KFlashAttentionTile = mkGemmBiasReluGraph "eval_flash_attn" i64Ty 4 4 4
