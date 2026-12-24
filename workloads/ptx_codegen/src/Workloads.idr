-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Construct the examples with the same typed graph builders as the library.
module Workloads

import Array.Device.Graph
import Data.Vect
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.ExtSym
import UOp.Op
import UOp.Schedule.Contraction
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

public export
data Expectation
  = DenseMma String Bool
  | StrictReduction String
  | Scalar
  | WarpReduction
  | Unordered

public export
record WorkloadCase where
  constructor Example
  graph : FnGraph
  buffers : List LaunchArg
  expectation : Expectation

export
request : Expectation -> PlanRequest p
request (DenseMma _ _) = ReqMatrixAuto
request WarpReduction = ReqWarpReduce
request _ = ReqElement

export
relaxed : FpContract
relaxed = MkFpContract True True False False False

input : Nat -> Ty -> Nat -> LaunchArg
input slot t n = BufferArg slot ParamReadOnly (TLArray 1 t) (n * deviceStride t)

output : Ty -> Nat -> LaunchArg
output t n = BufferArg 3 ParamReadWrite (TLArray 1 t) (n * deviceStride t)

dense : String -> (m, n, k : Nat) -> DensePrec -> RhsLayout -> Expectation -> WorkloadCase
dense nm m n k prec layout want =
  let ty = floatTy (densePrecSpec prec).inDt
      fp = case want of DenseMma _ _ => relaxed; _ => fpContractStrict
  in Example (denseGraph nm (FixedRows m) n k prec layout fp 0)
             [input 1 ty (m*k), input 2 ty (n*k), output TF32 (m*n)] want

-- Same-width products additionally cover reversed parameter order and
-- integer accumulation, which are outside the library's F32 result surface.
plain : String -> (t : Ty) -> (mul : AluOp) -> {auto 0 ar : aluArity mul = 2} ->
        {auto 0 ok : ReduceTyping AcAdd t} -> BuildM (Operand t) ->
        (m, n, k : Nat) -> Bool -> WorkloadCase
plain nm t mul {ar} {ok} zero m n k swap =
  let fg = arrayKernel nm (FixedRows m) [(TLArray 1 t, Borrow), (TLArray 1 t, Borrow), (TLArray 1 t, Unique)] $ \[x,y,c], mN => do
        i <- blockParam i64T Borrow
        j <- blockParam i64T Borrow
        q <- reductionIndex 3
        nN <- emitI64 (cast n) 0
        kN <- extent k 0
        z <- zero
        posA <- rowIndex 3 i.argId kN.ref q.counter
        posB <- rowIndex 3 q.counter nN j.argId
        a <- emitLoad t 3 (if swap then y else x) posA
        b <- emitLoad t 3 (if swap then x else y) posB
        product <- aluValue mul t 3 [a,b] {size = ar}
        (result, body) <- emitReduce fpContractStrict AcAdd {ok} 2 kN z 3 q [a,b] product
        posC <- rowIndex 2 i.argId nN j.argId
        st <- emitStore 2 c posC result.ref
        inner <- emitRange AxisGlobal 1 nN 2
        outer <- emitRange AxisGlobal 0 mN 1
        pure (outer,[ MkRegionNode 1 (Just 0) RgnRangeBody [i] [] [inner] !(emitUnitRet 1)
                    , MkRegionNode 2 (Just 1) RgnRangeBody [j] [] [result.ref, st] !(emitUnitRet 2)
                    , body ])
  in Example fg [input 1 t (if swap then n*k else m*k), input 2 t (if swap then m*k else n*k), output t (m*n)] Scalar

foldRows : String -> (t : Ty) -> {auto 0 flt : IsArithFloat t} -> (op : AcOp) ->
           {auto 0 ok : ReduceTyping op t} -> Bits64 -> Expectation -> WorkloadCase
foldRows nm t {flt} op {ok} bits want =
  let fp = case want of WarpReduction => relaxed; _ => fpContractStrict
      fg = arrayKernel nm (FixedRows 16) [(TLArray 1 t, Borrow), (TLArray 1 t, Unique)] $ \[x,y], n => do
        i <- blockParam i64T Borrow
        q <- reductionIndex 2
        width <- extent 64 0
        z <- floatValue t {flt} bits 1
        pos <- rowIndex 2 i.argId width.ref q.counter
        v <- loadValue t 2 x pos
        (result, body) <- emitReduce fp op {ok} 1 width z 2 q [v.ref] v
        st <- emitStore 1 y i.argId result.ref
        loop <- emitRange AxisGlobal 0 n 1
        pure (loop,[MkRegionNode 1 (Just 0) RgnRangeBody [i] [] [result.ref,st] !(emitUnitRet 1), body])
  in Example fg [input 1 t 1024, output t 16] want

pairMap : String -> (a,b,c : Ty) -> (UOpId -> UOpId -> BuildM UOpId) -> Expectation -> WorkloadCase
pairMap nm a b c f want =
  let fg = arrayKernel nm (FixedRows 64) [(TLArray 1 a, Borrow), (TLArray 1 b, Borrow), (TLArray 1 c, Unique)] $ \[x,y,z], n => do
        i <- blockParam i64T Borrow
        ax <- emitLoad a 1 x i.argId
        by <- emitLoad b 1 y i.argId
        v <- f ax by
        st <- emitStore 1 z i.argId v
        loop <- emitRange AxisGlobal 0 n 1
        pure (loop,[MkRegionNode 1 (Just 0) RgnRangeBody [i] [] [ax,by,st] !(emitUnitRet 1)])
  in Example fg [input 1 a 64, input 2 b 64, output c 64] want

bits64 : UOpId -> UOpId -> BuildM UOpId
bits64 x y = do
  pop <- emitAlu AluPopcnt u64T 1 [x]
  clz <- emitAlu AluClz u64T 1 [x]
  ctz <- emitAlu AluCtz u64T 1 [x]
  k <- emitU64 3 1
  left <- emitAlu AluShlU u64T 1 [pop,k]
  right <- emitAlu AluShrU u64T 1 [clz,k]
  rot <- emitAlu AluShrS i64T 1 [y,!(emitI64 2 1)]
  sum <- emitAlu AluAdd u64T 1 [left,right]
  r <- emitAlu AluAdd u64T 1 [sum,ctz]
  emitAlu AluAdd i64T 1 [!(emitCast CastBitcast i64T 1 r), rot]

casts : Bool -> UOpId -> UOpId -> BuildM UOpId
casts proved x y = do
  z <- emitCast CastZExt (TInt W64 Unsigned) 1 x
  s <- emitCast CastSExt i64T 1 y
  u <- emitCast CastUIToFP TF32 1 x
  v <- emitCast CastUIToFP TF32 1 z
  i <- emitCast CastSIToFP TF32 1 y
  j <- emitCast CastSIToFP TF32 1 s
  a <- emitAlu AluFAdd TF32 1 [u,v]
  b <- emitAlu AluFAdd TF32 1 [i,j]
  c <- emitAlu AluFAdd TF32 1 [a,b]
  d <- emitCast CastNumWiden TF64 1 c
  f <- emitCast CastNumNarrow TF32 1 d
  source <- if proved then emitFloatBits TF64 0x3ff0000000000000 1 else pure d
  int <- emitCast CastTrunc i32T 1 !(emitCast CastFPToSI i64T 1 source)
  emitAlu AluXor i32T 1 [int, !(emitCast CastBitcast i32T 1 f)]

export
badCast : FnGraph
badCast = (pairMap "no_finite" (TInt W32 Unsigned) i32T i32T (casts False) Scalar).graph

export
badWarps : List FnGraph
badWarps = [ (foldRows "warp_bmax" TBF16 AcMax f64NegInfBits WarpReduction).graph
           , (foldRows "warp_bmin" TBF16 AcMin f64PosInfBits WarpReduction).graph ]

export
cases : PtxTier -> List WorkloadCase
cases tier =
  [ dense "f16" 64 64 32 PrecF16F32 RhsNormal (DenseMma "f16" False)
  , dense "bf16" 64 64 32 PrecBF16F32 RhsNormal (DenseMma "bf16" False)
  , dense "transpose_f16" 129 72 32 PrecF16F32 RhsTransposed (DenseMma "f16" True)
  , dense "transpose_bf16" 65 72 32 PrecBF16F32 RhsTransposed (DenseMma "bf16" True)
  , dense "tail" 65 72 (if tier == PtxSm100a then 48 else 40) PrecF16F32 RhsNormal (DenseMma "f16" False)
  , dense "strict_f32" 64 64 32 PrecF32 RhsNormal Scalar
  , dense "strict_f16" 65 70 36 PrecF16F32 RhsNormal Scalar
  , dense "strict_tail" 65 72 40 PrecF32 RhsNormal Scalar
  , plain "bf16_result" TBF16 AluFMul (floatValue TBF16 0 2) 64 64 32 False
  , plain "bf16_tail" TBF16 AluFMul (floatValue TBF16 0 2) 65 72 40 False
  , plain "swap_f32" TF32 AluFMul (floatValue TF32 0 2) 64 64 32 True
  , plain "exact_i32" i32T AluMul (int32 0 2) 64 64 32 False
  , foldRows "strict_neg" TF32 AcAdd f64NegZeroBits (StrictReduction "add.rn.f32")
  , foldRows "strict_pos" TF32 AcAdd 0 (StrictReduction "add.rn.f32")
  , foldRows "strict_double" TF64 AcAdd f64NegZeroBits (StrictReduction "add.rn.f64")
  , foldRows "warp_sum" TF32 AcAdd 0 WarpReduction
  , foldRows "warp_max" TF32 AcMax f64NegInfBits WarpReduction
  , foldRows "serial_bmax" TBF16 AcMax f64NegInfBits (StrictReduction "max.f32")
  , foldRows "serial_bmin" TBF16 AcMin f64PosInfBits (StrictReduction "min.f32")
  , pairMap "fne" TF32 TF32 TF32 (\x,y => emitWhere TF32 1 !(emitAlu AluFNe TBool 1 [x,y]) x y) Unordered
  , pairMap "casts" (TInt W32 Unsigned) i32T i32T (casts True) Scalar
  , pairMap "bitops" u64T i64T i64T bits64 Scalar
  ]
