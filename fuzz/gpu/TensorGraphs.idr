-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Checked tensor kernels and shared GPU fuzzer vocabulary helpers.
module TensorGraphs

import Array.Device.Graph
import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.String
import Data.Vect
import Test.Search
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
record Tag (0 tag : Type) (n : Nat) where
  constructor MkTag
  idx : Fin n

public export
{0 tag : Type} -> {0 n : Nat} -> Eq (Tag tag n) where
  a == b = a.idx == b.idx

public export
{0 tag : Type} -> {n : Nat} -> Finite (Tag tag n) where
  count = n
  toFin = (.idx)
  fromFin = MkTag
  toFrom (MkTag _) = Refl
  fromTo _ = Refl

public export
pickV : {k : Nat} -> Vect (S k) a -> Gen a
pickV xs = map (\i => index i xs) (genFin (S k))

public export
replaceFirstSub : String -> String -> String -> String
replaceFirstSub needle repl hay = pack (go (unpack needle) (unpack hay))
  where
    starts : List Char -> List Char -> Maybe (List Char)
    starts [] ys = Just ys
    starts _  [] = Nothing
    starts (a :: as) (b :: bs) = if a == b then starts as bs else Nothing

    go : List Char -> List Char -> List Char
    go _ [] = []
    go n (c :: cs) = maybe (c :: go n cs) (unpack repl ++) (starts n (c :: cs))

public export data ElemDType = EF32 | EF16
public export Eq ElemDType where EF32 == EF32 = True; EF16 == EF16 = True; _ == _ = False
public export Show ElemDType where show EF32 = "F32"; show EF16 = "F16"
public export elemTyOf : ElemDType -> Ty; elemTyOf EF32 = TF32; elemTyOf EF16 = TF16

public export data ElemOp = OpAffine | OpBcast | OpRelu | OpSilu | OpGelu | OpExp2 | OpLog2 | OpRsqrt
public export Show ElemOp where
  show OpAffine = "AFFINE"; show OpBcast = "BCAST"; show OpRelu = "RELU"; show OpSilu = "SILU"
  show OpGelu = "GELU"; show OpExp2 = "EXP2"; show OpLog2 = "LOG2"; show OpRsqrt = "RSQRT"

public export data RowRedOp = RedAdd | RedMax | RedMin
public export Show RowRedOp where show RedAdd = "ADD"; show RedMax = "MAX"; show RedMin = "MIN"

public export data GemmMode = GmF32 | GmF16 | GmF16F32 | GmBiasReluF32
public export Eq GemmMode where
  GmF32 == GmF32 = True; GmF16 == GmF16 = True; GmF16F32 == GmF16F32 = True; GmBiasReluF32 == GmBiasReluF32 = True; _ == _ = False
public export Show GemmMode where show GmF32 = "F32"; show GmF16 = "F16"; show GmF16F32 = "F16_F32"; show GmBiasReluF32 = "BiasReluF32"

f32 : Double -> RegionId -> BuildM UOpId
f32 val = emitFloatBits TF32 (doubleToIEEEBits val)

readF : ElemDType -> RegionId -> UOpId -> UOpId -> BuildM (UOpId, UOpId)
readF dt r buf ix = do
  x <- emitLoad (elemTyOf dt) r buf ix
  v <- case dt of EF32 => pure x; EF16 => emitCast CastNumWiden TF32 r x
  pure (x, v)

writeF : ElemDType -> RegionId -> UOpId -> UOpId -> UOpId -> BuildM UOpId
writeF EF32 r buf i x = emitStore r buf i x
writeF EF16 r buf i x = emitStore r buf i !(emitCast CastNumNarrow TF16 r x)

chain : (r : RegionId) -> ElemDType -> UOpId -> IndexParam r -> UOpId -> Double -> Double ->
        UOpId -> List ElemOp -> BuildM (List UOpId, UOpId)
chain _ _ _ _ _ _ _ v [] = pure ([], v)
chain r dt bias i m a b v (op :: rest) = do
  (loads, y) <- case op of
    OpAffine => pure ([], !(emitAlu AluFma TF32 r [!(f32 a r), v, !(f32 b r)]))
    OpBcast => do
      (x, t) <- readF dt r bias !(emitAlu AluEuclidMod i64T r [i.counter, m])
      pure ([x], !(emitAlu AluFAdd TF32 r [v, t]))
    OpRelu => pure ([], !(emitAlu AluMax TF32 r [v, !(f32 0.0 r)]))
    OpSilu => pure ([], !(sigmoid !(emitAlu AluFNeg TF32 r [v])))
    OpGelu => do
      cube <- emitAlu AluFMul TF32 r [!(emitAlu AluFMul TF32 r [v, v]), v]
      t <- emitAlu AluFma TF32 r [!(f32 0.044715 r), cube, v]
      pure ([], !(sigmoid !(emitAlu AluFMul TF32 r [!(f32 (-1.5957691216057308) r), t])))
    OpExp2 => pure ([], !(emitAlu AluExp2 TF32 r [!(emitAlu AluFMul TF32 r [!(f32 0.25 r), v])]))
    OpLog2 => do
      x <- emitAlu AluMax TF32 r [v, !(emitAlu AluFNeg TF32 r [v])]
      pure ([], !(emitAlu AluLog2 TF32 r [!(emitAlu AluFAdd TF32 r [x, !(f32 1.0 r)])]))
    OpRsqrt => do
      x <- emitAlu AluFMul TF32 r [v, v]
      pure ([], !(emitAlu AluRsqrt TF32 r [!(emitAlu AluFAdd TF32 r [x, !(f32 0.25 r)])]))
  (more, x) <- chain r dt bias i m a b y rest
  pure (loads ++ more, x)
  where
    sigmoid : UOpId -> BuildM UOpId
    sigmoid x = emitAlu AluFDiv TF32 r [v, !(emitAlu AluFAdd TF32 r [!(f32 1.0 r), !(emitAlu AluExp TF32 r [x])])]

buf : ElemDType -> Ty
buf = TLArray 1 . elemTyOf

export
mkElem1DFn : String -> ElemDType -> Nat -> Nat -> Nat -> Bool -> List ElemOp -> Double -> Double -> FnGraph
mkElem1DFn name dt len bc pad usePad ops sc sh = arrayKernel name (FixedRows len)
  [(buf dt, Borrow), (buf dt, Borrow), (buf dt, Unique)] $ \[x, b, out], n => do
    (row ** i) <- gridAxis
    (read, start) <- if usePad then do
        p <- emitI64 (cast pad) row
        lo <- emitAlu AluSLe TBool row [p, i.counter]
        hi <- emitAlu AluSLt TBool row [!(emitAlu AluAdd i64T row [i.counter, p]), n]
        inside <- emitBoolAnd row lo hi
        addr <- emitAlu AluMax i64T row [!(emitAlu AluSub i64T row [i.counter, p]), !(emitI64 0 row)]
        (load, v) <- readF dt row x addr
        pure (load, !(emitWhere TF32 row inside v !(f32 0.0 row)))
      else readF dt row x i.counter
    (loads, y) <- chain row dt b i !(emitI64 (cast bc) row) sc sh start ops
    st <- writeF dt row out i.counter y
    globalRange rootId row n i (read :: loads ++ [st]) []

reassoc : FpContract
reassoc = MkFpContract True True False False False

foldRow : RowRedOp -> RegionId -> Operand (TInt W64 Signed) ->
          ((r : RegionId) -> IndexParam r -> BuildM (List UOpId, UOpId)) -> BuildM (UOpId, RegionNode)
foldRow op row n body = do
  (r ** q) <- gridAxis
  (reads, y) <- body r q
  x <- aluValue AluFAdd TF32 r [y, !(emitFloatBits TF32 0x8000000000000000 r)]
  (v, region) <- case op of
    RedAdd => emitReduce reassoc AcAdd row n !(floatValue TF32 0 row) r q reads x
    RedMax => emitReduce reassoc AcMax row n !(floatValue TF32 0xfff0000000000000 row) r q reads x
    RedMin => emitReduce reassoc AcMin row n !(floatValue TF32 0x7ff0000000000000 row) r q reads x
  pure (v.ref, region)

export
mkRowReduce : String -> ElemDType -> Nat -> Nat -> RowRedOp -> Bool -> FnGraph
mkRowReduce name dt m n op vector =
  if vector then arrayKernel name (FixedRows m) [(buf dt, Borrow), (buf dt, Borrow), (buf dt, Unique)]
                    (\[a, b, out] => accum a (Just b) out)
  else arrayKernel name (FixedRows m) [(buf dt, Borrow), (buf dt, Unique)] (\[a, out] => accum a Nothing out)
 where
  accum : UOpId -> Maybe UOpId -> UOpId -> UOpId -> BuildM (UOpId, List RegionNode)
  accum a rhs out h = do
    (row ** i) <- gridAxis
    w <- extent n rootId
    (v, body) <- foldRow op row w $ \col, j => do
      (l, x) <- readF dt col a !(rowIndex col i.counter w.ref j.counter)
      case rhs of
        Nothing => pure ([l], x)
        Just b => do
          (r, y) <- readF dt col b j.counter
          pure ([l, r], !(emitAlu AluFMul TF32 col [x, y]))
    st <- writeF dt row out i.counter v
    globalRange rootId row h i [v, st] [body]

export
mkNorm : String -> ElemDType -> Nat -> Nat -> Bool -> Bool -> FnGraph
mkNorm name dt m n soft affine =
  if affine then arrayKernel name (FixedRows m) [(buf dt, Borrow), (buf EF32, Borrow), (buf EF32, Borrow), (buf dt, Unique)]
                    (\[x, g, b, out] => normalise x (Just (g, b)) out)
  else arrayKernel name (FixedRows m) [(buf dt, Borrow), (buf dt, Unique)] (\[x, out] => normalise x Nothing out)
 where
  normalise : UOpId -> Maybe (UOpId, UOpId) -> UOpId -> UOpId -> BuildM (UOpId, List RegionNode)
  normalise x coeffs out h = do
    (row ** i) <- gridAxis
    w <- extent n rootId
    let load = \r, j => readF dt r x !(rowIndex r i.counter w.ref j)
    (first, r1) <- foldRow (if soft then RedMax else RedAdd) row w $ \r, j => do
      (l, v) <- load r j.counter
      pure ([l], v)
    count <- f32 (cast n) row
    center <- if soft then pure first else emitAlu AluFDiv TF32 row [first, count]
    (second, r2) <- foldRow RedAdd row w $ \r, j => do
      (l, v) <- load r j.counter
      d <- emitAlu AluFSub TF32 r [v, center]
      t <- if soft then emitAlu AluExp TF32 r [d] else emitAlu AluFMul TF32 r [d, d]
      pure ([l], t)
    (col ** j) <- gridAxis
    ix <- rowIndex col i.counter w.ref j.counter
    (l, v) <- readF dt col x ix
    d <- emitAlu AluFSub TF32 col [v, center]
    norm <- if soft then emitAlu AluFDiv TF32 col [!(emitAlu AluExp TF32 col [d]), second] else do
      var <- emitAlu AluFDiv TF32 col [second, count]
      inv <- emitAlu AluRsqrt TF32 col [!(emitAlu AluFAdd TF32 col [var, !(f32 1.0e-5 col)])]
      emitAlu AluFMul TF32 col [d, inv]
    (more, y) <- case coeffs of
      Nothing => pure ([], norm)
      Just (g, b) => do
        gamma <- emitLoad TF32 col g j.counter
        beta <- emitLoad TF32 col b j.counter
        pure ([gamma, beta], !(emitAlu AluFma TF32 col [norm, gamma, beta]))
    st <- writeF dt col out ix y
    rt <- emitUnitRet col
    loop <- emitRange AxisLoop row w.ref col
    globalRange rootId row h i [first, second, loop]
      [r1, r2, MkRegionNode col (Just row) RgnRangeBody [j.indexArg] [] (l :: more ++ [st]) rt]

export
mkBiased : String -> Nat -> Nat -> Nat -> FnGraph
mkBiased name m n k = arrayKernel name (FixedRows m)
  [(buf EF32, Borrow), (buf EF32, Borrow), (buf EF32, Unique), (buf EF32, Borrow)] $ \[a, b, out, bias], h => do
    w <- rootNat n
    inner <- extent k rootId
    (row ** i) <- gridAxis
    (col ** j) <- gridAxis
    (term ** q) <- gridAxis
    x <- emitLoad TF32 term a !(rowIndex term i.counter inner.ref q.counter)
    y <- emitLoad TF32 term b !(rowIndex term q.counter w j.counter)
    t <- aluValue AluFMul TF32 term [x, y]
    (sum, body) <- emitReduce fpContractStrict AcAdd col inner !(floatValue TF32 0 col) term q [x, y] t
    z <- emitLoad TF32 col bias j.counter
    plus <- emitAlu AluFAdd TF32 col [sum.ref, z]
    answer <- emitAlu AluMax TF32 col [plus, !(f32 0.0 col)]
    st <- emitStore col out !(rowIndex col i.counter w j.counter) answer
    loop <- emitRange AxisGlobal row w col
    rt <- emitUnitRet col
    globalRange rootId row h i [loop] [MkRegionNode col (Just row) RgnRangeBody [j.indexArg] [] [sum.ref, z, st] rt, body]
