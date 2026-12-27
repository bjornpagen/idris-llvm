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
import UOp.Schedule.Legality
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
  kernel : KernelSource
  buffers : List LaunchArg
  expectation : Expectation

-- Fix the physical request before translation. Padding and control storage
-- come from the product descriptor and the selected engine.
export
matrix : (tier : PtxTier) -> KernelSource -> Either String (PlanRequest (ProfPtx tier))
matrix tier k = do
  Just (Right (d,_,_,_)) <- pure (productClaim k) | _ => Left "missing matrix descriptor"
  let tile = case tier of
        PtxSm86 => MkContractionSchedule 64 64 32 2 2 128 1 True True 0 2 True False 0 1 1 TileAmpereMma 0
        PtxBlackwell _ => MkContractionSchedule 128 64 16 2 2 128 1 True True 0 1 False False 64 1 1 TileBlackwellTcgen05 0
  pure (ReqMatrixFixed (withExactSharedBytes (ProfPtx tier) d tile))

export
relaxed : FpContract
relaxed = MkFpContract True True False False False

export
request : (tier : PtxTier) -> WorkloadCase -> Either String (PlanRequest (ProfPtx tier), FpContract)
request tier wc = case wc.expectation of
  DenseMma _ _ => (,relaxed) <$> matrix tier wc.kernel
  WarpReduction => Right (ReqWarpReduce,relaxed)
  _ => Right (ReqElement,fpContractStrict)

input : Nat -> Ty -> Nat -> LaunchArg
input slot t n = BufferArg slot ParamReadOnly (TLArray 1 t) (n * deviceStride t)

output : Ty -> Nat -> LaunchArg
output t n = BufferArg 3 ParamReadWrite (TLArray 1 t) (n * deviceStride t)

dense : FpContract -> String -> (m, n, k : Nat) -> DensePrec -> RhsLayout -> Expectation -> WorkloadCase
dense fp nm m n k prec layout want =
  let ps = densePrecSpec prec
      ty = floatTy ps.inDt
      matrix = \slot, n => let bytes = n * deviceStride ty in SliceArg slot 0 bytes bytes 16 ParamReadOnly (TLArray 1 ty)
  in Example (denseProduct nm (FixedRows m) n k prec layout fp 0)
             [matrix 1 (m*k), matrix 2 (n*k), output (floatTy ps.outDt) (m*n)] want

-- Same-width products additionally cover reversed parameter order and
-- integer accumulation, which are outside the library's F32 result surface.
plain : String -> (t : Ty) -> (mul : AluOp) -> {auto 0 ar : aluArity mul = 2} ->
        {auto 0 ok : ReduceTyping AcAdd t} -> (RegionId -> BuildM (Operand t)) ->
        (m, n, k : Nat) -> Bool -> WorkloadCase
plain nm t mul {ar} {ok} zero m n k swap =
  let fg = arrayKernel nm (FixedRows m) [(TLArray 1 t, Borrow), (TLArray 1 t, Borrow), (TLArray 1 t, Unique)] $ \[x,y,c], mN => do
        (row ** i) <- gridAxis
        (col ** j) <- gridAxis
        (dot ** q) <- gridAxis
        nN <- rootNat n
        kN <- extent k rootId
        z <- zero col
        posA <- rowIndex dot i.counter kN.ref q.counter
        posB <- rowIndex dot q.counter nN j.counter
        a <- emitLoad t dot (if swap then y else x) posA
        b <- emitLoad t dot (if swap then x else y) posB
        product <- aluValue mul t dot [a,b] {size = ar}
        (result, body) <- emitReduce fpContractStrict AcAdd {ok} col kN z dot q [a,b] product
        posC <- rowIndex col i.counter nN j.counter
        st <- emitStore col c posC result.ref
        (inner, children) <- globalRange row col nN j [result.ref, st] [body]
        globalRange rootId row mN i [inner] children
  in Example (generalKernel fg) [input 1 t (if swap then n*k else m*k), input 2 t (if swap then m*k else n*k), output t (m*n)] Scalar

foldRows : FpContract -> String -> (t : Ty) -> {auto 0 flt : IsArithFloat t} -> (op : AcOp) ->
           {auto 0 ok : ReduceTyping op t} -> Bits64 -> Expectation -> WorkloadCase
foldRows fp nm t {flt} op {ok} bits want =
  let fg = arrayKernel nm (FixedRows 16) [(TLArray 1 t, Borrow), (TLArray 1 t, Unique)] $ \[x,y], n => do
        (row ** i) <- gridAxis
        (col ** q) <- gridAxis
        width <- extent 64 rootId
        z <- floatValue t {flt} bits row
        pos <- rowIndex col i.counter width.ref q.counter
        v <- loadValue t col x pos
        (result, body) <- emitReduce fp op {ok} row width z col q [v.ref] v
        st <- emitStore row y i.counter result.ref
        globalRange rootId row n i [result.ref,st] [body]
  in Example (generalKernel fg) [input 1 t 1024, output t 16] want

pairMap : String -> (a,b,c : Ty) -> (RegionId -> UOpId -> UOpId -> BuildM UOpId) -> Expectation -> WorkloadCase
pairMap nm a b c f want =
  let fg = arrayKernel nm (FixedRows 64) [(TLArray 1 a, Borrow), (TLArray 1 b, Borrow), (TLArray 1 c, Unique)] $ \[x,y,z], n => do
        (r ** i) <- gridAxis
        ax <- emitLoad a r x i.counter
        by <- emitLoad b r y i.counter
        v <- f r ax by
        st <- emitStore r z i.counter v
        globalRange rootId r n i [ax,by,st] []
  in Example (generalKernel fg) [input 1 a 64, input 2 b 64, output c 64] want

bits64 : RegionId -> UOpId -> UOpId -> BuildM UOpId
bits64 body x y = do
  pop <- emitAlu AluPopcnt u64T body [x]
  clz <- emitAlu AluClz u64T body [x]
  ctz <- emitAlu AluCtz u64T body [x]
  k <- emitU64 3 body
  left <- emitAlu AluShlU u64T body [pop,k]
  right <- emitAlu AluShrU u64T body [clz,k]
  rot <- emitAlu AluShrS i64T body [y,!(emitI64 2 body)]
  sum <- emitAlu AluAdd u64T body [left,right]
  r <- emitAlu AluAdd u64T body [sum,ctz]
  emitAlu AluAdd i64T body [!(emitCast CastBitcast i64T body r), rot]

casts : Bool -> RegionId -> UOpId -> UOpId -> BuildM UOpId
casts proved r x y = do
  z <- emitCast CastZExt (TInt W64 Unsigned) r x
  s <- emitCast CastSExt i64T r y
  u <- emitCast CastUIToFP TF32 r x
  v <- emitCast CastUIToFP TF32 r z
  i <- emitCast CastSIToFP TF32 r y
  j <- emitCast CastSIToFP TF32 r s
  a <- emitAlu AluFAdd TF32 r [u,v]
  b <- emitAlu AluFAdd TF32 r [i,j]
  c <- emitAlu AluFAdd TF32 r [a,b]
  d <- emitCast CastNumWiden TF64 r c
  f <- emitCast CastNumNarrow TF32 r d
  source <- if proved then emitFloatBits TF64 0x3ff0000000000000 r else pure d
  int <- emitCast CastTrunc i32T r !(emitCast CastFPToSI i64T r source)
  emitAlu AluXor i32T r [int, !(emitCast CastBitcast i32T r f)]

export
badCast : KernelSource
badCast = (pairMap "no_finite" (TInt W32 Unsigned) i32T i32T (casts False) Scalar).kernel

export
badWarps : List KernelSource
badWarps = [ (foldRows relaxed "warp_bmax" TBF16 AcMax f64NegInfBits WarpReduction).kernel
           , (foldRows relaxed "warp_bmin" TBF16 AcMin f64PosInfBits WarpReduction).kernel ]

export
tail40 : WorkloadCase
tail40 = dense relaxed "tail40" 65 72 40 PrecF16F32 RhsNormal (DenseMma "f16" False)

export
cases : List WorkloadCase
cases =
  [ dense relaxed "f16" 64 64 32 PrecF16F32 RhsNormal (DenseMma "f16" False)
  , dense relaxed "bf16" 64 64 32 PrecBF16F32 RhsNormal (DenseMma "bf16" False)
  , dense relaxed "transpose_f16" 129 72 32 PrecF16F32 RhsTransposed (DenseMma "f16" True)
  , dense relaxed "transpose_bf16" 65 72 32 PrecBF16F32 RhsTransposed (DenseMma "bf16" True)
  , dense relaxed "tail48" 65 72 48 PrecF16F32 RhsNormal (DenseMma "f16" False)
  , dense fpContractStrict "strict_f32" 64 64 32 PrecF32 RhsNormal Scalar
  , dense fpContractStrict "strict_f16" 65 70 36 PrecF16F32 RhsNormal Scalar
  , dense fpContractStrict "strict_tail" 65 72 40 PrecF32 RhsNormal Scalar
  , plain "bf16_result" TBF16 AluFMul (floatValue TBF16 0) 64 64 32 False
  , plain "bf16_tail" TBF16 AluFMul (floatValue TBF16 0) 65 72 40 False
  , plain "swap_f32" TF32 AluFMul (floatValue TF32 0) 64 64 32 True
  , plain "exact_i32" i32T AluMul (int32 0) 64 64 32 False
  , foldRows fpContractStrict "strict_neg" TF32 AcAdd f64NegZeroBits (StrictReduction "add.rn.f32")
  , foldRows fpContractStrict "strict_pos" TF32 AcAdd 0 (StrictReduction "add.rn.f32")
  , foldRows fpContractStrict "strict_double" TF64 AcAdd f64NegZeroBits (StrictReduction "add.rn.f64")
  , foldRows relaxed "warp_sum" TF32 AcAdd 0 WarpReduction
  , foldRows relaxed "warp_max" TF32 AcMax f64NegInfBits WarpReduction
  , foldRows fpContractStrict "serial_bmax" TBF16 AcMax f64NegInfBits (StrictReduction "max.f32")
  , foldRows fpContractStrict "serial_bmin" TBF16 AcMin f64PosInfBits (StrictReduction "min.f32")
  , pairMap "fne" TF32 TF32 TF32 (\r,x,y => emitWhere TF32 r !(emitAlu AluFNe TBool r [x,y]) x y) Unordered
  , pairMap "casts" (TInt W32 Unsigned) i32T i32T (casts True) Scalar
  , pairMap "bitops" u64T i64T i64T bits64 Scalar
  ]
