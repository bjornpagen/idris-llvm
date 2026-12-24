-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Verified UOp `FnGraph` builders for `PropTensorMetal` (elementwise op chains
||| with broadcast & pad/slice, row reductions, online softmax, Welford
||| layernorm, GEMV, and GEMM + Bias + ReLU). Kept free of `Data.Vect` so list
||| literals elaborate in O(n) with zero `List`/`Vect` ambiguity.
module TensorGraphs

import Array.Device.Graph
import Data.Bits
import Data.List
import Data.Vect
import UOp.Schedule.Apply
import Data.Maybe
import Data.String
import Test.Search.Oracle
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

public export
data ElemDType = EF32 | EF16

public export
Eq ElemDType where
  EF32 == EF32 = True; EF16 == EF16 = True; _ == _ = False

public export
Show ElemDType where
  show EF32 = "F32"; show EF16 = "F16"

public export
elemTyOf : ElemDType -> Ty
elemTyOf EF32 = TF32
elemTyOf EF16 = TF16

public export
data ElemOp
  = OpAffine
  | OpBcast
  | OpRelu
  | OpSilu
  | OpGelu
  | OpExp2
  | OpLog2
  | OpRsqrt

public export
Show ElemOp where
  show OpAffine = "AFFINE"
  show OpBcast  = "BCAST"
  show OpRelu   = "RELU"
  show OpSilu   = "SILU"
  show OpGelu   = "GELU"
  show OpExp2   = "EXP2"
  show OpLog2   = "LOG2"
  show OpRsqrt  = "RSQRT"

public export
data RowRedOp = RedAdd | RedMax | RedMin

public export
Show RowRedOp where
  show RedAdd = "ADD"; show RedMax = "MAX"; show RedMin = "MIN"

public export
data GemmMode = GmF32 | GmF16 | GmF16F32 | GmBiasReluF32

public export
Eq GemmMode where
  GmF32 == GmF32 = True
  GmF16 == GmF16 = True
  GmF16F32 == GmF16F32 = True
  GmBiasReluF32 == GmBiasReluF32 = True
  _ == _ = False

public export
Show GemmMode where
  show GmF32         = "F32"
  show GmF16         = "F16"
  show GmF16F32      = "F16_F32"
  show GmBiasReluF32 = "BiasReluF32"


f32 : Double -> RegionId -> BuildM UOpId
f32 val = emitFloatBits TF32 (doubleToIEEEBits val)

readF : ElemDType -> RegionId -> UOpId -> UOpId -> BuildM (UOpId,UOpId)
readF dt r buf ix = do
  x <- emitLoad (elemTyOf dt) r buf ix
  v <- case dt of
    EF32 => pure x
    EF16 => emitCast CastNumWiden TF32 r x
  pure (x,v)

writeF : ElemDType -> RegionId -> UOpId -> UOpId -> UOpId -> BuildM UOpId
writeF EF32 r buf i x = emitStore r buf i x
writeF EF16 r buf i x = emitStore r buf i !(emitCast CastNumNarrow TF16 r x)

chain : ElemDType -> UOpId -> UOpId -> UOpId -> Double -> Double ->
        UOpId -> List ElemOp -> BuildM (List UOpId,UOpId)
chain _ _ _ _ _ _ v [] = pure (the (List UOpId) [],v)
chain dt bias i m a b v (op::rest) = do
  (loads,y) <- case op of
    OpAffine => pure (the (List UOpId) [], !(emitAlu AluFma TF32 1 [!(f32 a 1),v,!(f32 b 1)]))
    OpBcast => do
      (x,t) <- readF dt 1 bias !(emitAlu AluEuclidMod i64T 1 [i,m])
      pure (the (List UOpId) [x],!(emitAlu AluFAdd TF32 1 [v,t]))
    OpRelu => pure (the (List UOpId) [],!(emitAlu AluMax TF32 1 [v,!(f32 0.0 1)]))
    OpSilu => pure (the (List UOpId) [],!(sigmoid !(emitAlu AluFNeg TF32 1 [v])))
    OpGelu => do
      cube <- emitAlu AluFMul TF32 1 [!(emitAlu AluFMul TF32 1 [v,v]),v]
      t <- emitAlu AluFma TF32 1 [!(f32 0.044715 1),cube,v]
      pure (the (List UOpId) [],!(sigmoid !(emitAlu AluFMul TF32 1 [!(f32 (-1.5957691216057308) 1),t])))
    OpExp2 => pure (the (List UOpId) [],!(emitAlu AluExp2 TF32 1 [!(emitAlu AluFMul TF32 1 [!(f32 0.25 1),v])]))
    OpLog2 => do
      x <- emitAlu AluMax TF32 1 [v,!(emitAlu AluFNeg TF32 1 [v])]
      pure (the (List UOpId) [],!(emitAlu AluLog2 TF32 1 [!(emitAlu AluFAdd TF32 1 [x,!(f32 1.0 1)])]))
    OpRsqrt => do
      x <- emitAlu AluFMul TF32 1 [v,v]
      pure (the (List UOpId) [],!(emitAlu AluRsqrt TF32 1 [!(emitAlu AluFAdd TF32 1 [x,!(f32 0.25 1)])]))
  (more,x) <- chain dt bias i m a b y rest
  pure (loads ++ more,x)
  where
    sigmoid : UOpId -> BuildM UOpId
    sigmoid x = do
      d <- emitAlu AluFAdd TF32 1 [!(f32 1.0 1),!(emitAlu AluExp TF32 1 [x])]
      emitAlu AluFDiv TF32 1 [v,d]

buf : ElemDType -> Ty
buf = TLArray 1 . elemTyOf

rows : UOpId -> BlockArg -> List UOpId -> List RegionNode -> BuildM (UOpId,List RegionNode)
rows bound i stmts bodies = do
  rt <- emitUnitRet 1
  loop <- emitRange AxisGlobal 0 bound 1
  pure (loop, MkRegionNode 1 (Just 0) RgnRangeBody [i] [] stmts rt :: bodies)

export
mkElem1DFn : String -> ElemDType -> Nat -> Nat -> Nat -> Bool -> List ElemOp -> Double -> Double -> FnGraph
mkElem1DFn name dt len bc pad usePad ops sc sh = arrayKernel name (FixedRows len)
  [(buf dt,Borrow),(buf dt,Borrow),(buf dt,Unique)] $ \[x,b,out],n => do
    i <- blockParam i64T Borrow
    (read,start) <- if usePad then do
        p <- emitI64 (cast pad) 1
        lo <- emitAlu AluSLe TBool 1 [p,i.argId]
        hi <- emitAlu AluSLt TBool 1 [!(emitAlu AluAdd i64T 1 [i.argId,p]),n]
        inside <- emitBoolAnd 1 lo hi
        addr <- emitAlu AluMax i64T 1 [!(emitAlu AluSub i64T 1 [i.argId,p]),!(emitI64 0 1)]
        (load,v) <- readF dt 1 x addr
        pure (load,!(emitWhere TF32 1 inside v !(f32 0.0 1)))
      else readF dt 1 x i.argId
    (loads,y) <- chain dt b i.argId !(emitI64 (cast bc) 1) sc sh start ops
    st <- writeF dt 1 out i.argId y
    rows n i (read :: loads ++ [st]) []

-- Parallel reduction order is requested here, never inferred from shape.
reassoc : FpContract
reassoc = MkFpContract True True False False False

foldRow : RowRedOp -> (r : RegionId) -> Operand (TInt W64 Signed) ->
          (UOpId -> BuildM (List UOpId,UOpId)) -> BuildM (UOpId,RegionNode)
foldRow op r n body = do
  q <- reductionIndex r
  (reads,y) <- body q.counter
  x <- aluValue AluFAdd TF32 r [y,!(emitFloatBits TF32 0x8000000000000000 r)]
  (v,region) <- case op of
    RedAdd => emitReduce reassoc AcAdd 1 n !(floatValue TF32 0 1) r q reads x
    RedMax => emitReduce reassoc AcMax 1 n !(floatValue TF32 0xfff0000000000000 1) r q reads x
    RedMin => emitReduce reassoc AcMin 1 n !(floatValue TF32 0x7ff0000000000000 1) r q reads x
  pure (v.ref,region)

export
mkRowReduce : String -> ElemDType -> Nat -> Nat -> RowRedOp -> Bool -> FnGraph
mkRowReduce name dt m n op vector =
  if vector then arrayKernel name (FixedRows m) [(buf dt,Borrow),(buf dt,Borrow),(buf dt,Unique)]
                    (\[a,b,out] => accum a (Just b) out)
  else arrayKernel name (FixedRows m) [(buf dt,Borrow),(buf dt,Unique)] (\[a,out] => accum a Nothing out)
 where
  accum : UOpId -> Maybe UOpId -> UOpId -> UOpId -> BuildM (UOpId,List RegionNode)
  accum a rhs out h = do
    i <- blockParam i64T Borrow
    w <- extent n 0
    (v,body) <- foldRow op 2 w $ \j => do
      (l,x) <- readF dt 2 a !(rowIndex 2 i.argId w.ref j)
      case rhs of
        Nothing => pure ([l],x)
        Just b => do
          (r,y) <- readF dt 2 b j
          pure ([l,r],!(emitAlu AluFMul TF32 2 [x,y]))
    st <- writeF dt 1 out i.argId v
    rows h i [v,st] [body]

export
mkNorm : String -> ElemDType -> Nat -> Nat -> Bool -> Bool -> FnGraph
mkNorm name dt m n soft affine =
  if affine then arrayKernel name (FixedRows m) [(buf dt,Borrow),(buf EF32,Borrow),(buf EF32,Borrow),(buf dt,Unique)]
                    (\[x,g,b,out] => normalise x (Just (g,b)) out)
  else arrayKernel name (FixedRows m) [(buf dt,Borrow),(buf dt,Unique)] (\[x,out] => normalise x Nothing out)
 where
  normalise : UOpId -> Maybe (UOpId,UOpId) -> UOpId -> UOpId -> BuildM (UOpId,List RegionNode)
  normalise x coeffs out h = do
    i <- blockParam i64T Borrow
    w <- extent n 0
    let load = \r,j => readF dt r x !(rowIndex r i.argId w.ref j)
    (first,r1) <- foldRow (if soft then RedMax else RedAdd) 2 w $ \j => do
      (l,v) <- load 2 j
      pure ([l],v)
    count <- f32 (cast n) 1
    center <- if soft then pure first else emitAlu AluFDiv TF32 1 [first,count]
    (second,r2) <- foldRow RedAdd 3 w $ \j => do
      (l,v) <- load 3 j
      d <- emitAlu AluFSub TF32 3 [v,center]
      t <- if soft then emitAlu AluExp TF32 3 [d] else emitAlu AluFMul TF32 3 [d,d]
      pure ([l],t)
    j <- blockParam i64T Borrow
    ix <- rowIndex 4 i.argId w.ref j.argId
    (l,v) <- readF dt 4 x ix
    d <- emitAlu AluFSub TF32 4 [v,center]
    norm <- if soft then emitAlu AluFDiv TF32 4 [!(emitAlu AluExp TF32 4 [d]),second] else do
      var <- emitAlu AluFDiv TF32 4 [second,count]
      inv <- emitAlu AluRsqrt TF32 4 [!(emitAlu AluFAdd TF32 4 [var,!(f32 1.0e-5 4)])]
      emitAlu AluFMul TF32 4 [d,inv]
    (more,y) <- case coeffs of
      Nothing => pure (the (List UOpId) [],norm)
      Just (g,b) => do
        gamma <- emitLoad TF32 4 g j.argId
        beta <- emitLoad TF32 4 b j.argId
        pure (the (List UOpId) [gamma,beta],!(emitAlu AluFma TF32 4 [norm,gamma,beta]))
    st <- writeF dt 4 out ix y
    rt <- emitUnitRet 4
    loop <- emitRange AxisLoop 1 w.ref 4
    rows h i [first,second,loop] [r1,r2,MkRegionNode 4 (Just 1) RgnRangeBody [j] [] (l :: more ++ [st]) rt]

export
mkBiased : String -> Nat -> Nat -> Nat -> FnGraph
mkBiased name m n k = arrayKernel name (FixedRows m)
  [(buf EF32,Borrow),(buf EF32,Borrow),(buf EF32,Unique),(buf EF32,Borrow)] $ \[a,b,out,bias],h => do
    w <- emitI64 (cast n) 0
    inner <- extent k 0
    i <- blockParam i64T Borrow
    j <- blockParam i64T Borrow
    q <- reductionIndex 3
    x <- emitLoad TF32 3 a !(rowIndex 3 i.argId inner.ref q.counter)
    y <- emitLoad TF32 3 b !(rowIndex 3 q.counter w j.argId)
    t <- aluValue AluFMul TF32 3 [x,y]
    (sum,body) <- emitReduce fpContractStrict AcAdd 2 inner !(floatValue TF32 0 2) 3 q [x,y] t
    z <- emitLoad TF32 2 bias j.argId
    plus <- emitAlu AluFAdd TF32 2 [sum.ref,z]
    answer <- emitAlu AluMax TF32 2 [plus,!(f32 0.0 2)]
    st <- emitStore 2 out !(rowIndex 2 i.argId w j.argId) answer
    loop <- emitRange AxisGlobal 1 w 2
    rt <- emitUnitRet 2
    rows h i [loop] [MkRegionNode 2 (Just 1) RgnRangeBody [j] [] [sum.ref,z,st] rt,body]
