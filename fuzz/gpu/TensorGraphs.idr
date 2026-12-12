-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Verified UOp `FnGraph` builders for `PropTensorMetal` (elementwise op chains
||| with broadcast & pad/slice, row reductions, online softmax, Welford
||| layernorm, GEMV, and GEMM + Bias + ReLU). Kept free of `Data.Vect` so list
||| literals elaborate in O(n) with zero `List`/`Vect` ambiguity.
module TensorGraphs

import Data.Bits
import Data.List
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
data ElemDType = DtF32 | DtF16

public export
Eq ElemDType where
  DtF32 == DtF32 = True; DtF16 == DtF16 = True; _ == _ = False

public export
Show ElemDType where
  show DtF32 = "F32"; show DtF16 = "F16"

public export
elemTyOf : ElemDType -> Ty
elemTyOf DtF32 = TF32
elemTyOf DtF16 = TF16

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

acOpOf : RowRedOp -> AcOp
acOpOf RedAdd = AcAdd
acOpOf RedMax = AcMax
acOpOf RedMin = AcMin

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

i64T : Ty
i64T = TInt W64 Signed

addNd : Op -> Bits16 -> Ty -> RegionId -> List UOpId -> ArgPayload -> FnGraph -> (UOpId, FnGraph)
addNd op fl ty home src arg fg =
  let nid = foldl (\m, n => max m (S n.nodeId)) 0 fg.nodes
  in (nid, { nodes := fg.nodes ++ [MkUOpNode nid op fl ty home src arg] } fg)

mkConstF : Double -> Ty -> RegionId -> FnGraph -> (UOpId, FnGraph)
mkConstF val TF64 r fg = addNd OpConst 0 TF64 r [] (ArgConst (CF64 (doubleToIEEEBits val))) fg
mkConstF val t r fg =
  let (c64, f1) = addNd OpConst 0 TF64 r [] (ArgConst (CF64 (doubleToIEEEBits val))) fg
  in addNd OpCast 0 t r [c64] (ArgCast CastNumNarrow) f1

mkConstI64 : Integer -> RegionId -> FnGraph -> (UOpId, FnGraph)
mkConstI64 v r fg = addNd OpConst 0 i64T r [] (ArgConst (CBits W64 Signed (cast v))) fg

mkUnitRet : RegionId -> FnGraph -> (UOpId, FnGraph)
mkUnitRet r fg =
  let (u, f1) = addNd OpConst 0 TUnit r [] (ArgConst CUnit) fg
  in addNd OpReturn 0 TUnit r [u] ArgNone f1

buildElemChain :
  Ty -> UOpId -> UOpId -> UOpId -> UOpId -> UOpId ->
  List ElemOp -> UOpId -> List UOpId -> FnGraph -> (UOpId, List UOpId, FnGraph)
buildElemChain _ _ _ _ _ _ [] v loads fg = (v, loads, fg)
buildElemChain elTy pBias pI pM pA pB (op :: rest) v loads fg =
  case op of
    OpAffine =>
      let (fm, f1) = addNd OpAlu 0 elTy 1 [pA, v, pB] (ArgAlu AluFma) fg
      in buildElemChain elTy pBias pI pM pA pB rest fm loads f1
    OpBcast =>
      let (idxM, f1) = addNd OpAlu  0 i64T 1 [pI, pM] (ArgAlu AluEuclidMod) fg
          (ldB,  f2) = addNd OpLoad 0 elTy 1 [pBias, idxM] (ArgLoad LoadBorrow) f1
          (ad,   f3) = addNd OpAlu  0 elTy 1 [v, ldB] (ArgAlu AluFAdd) f2
      in buildElemChain elTy pBias pI pM pA pB rest ad (loads ++ [ldB]) f3
    OpRelu =>
      let (z,  f1) = mkConstF 0.0 elTy 1 fg
          (mx, f2) = addNd OpAlu 0 elTy 1 [v, z] (ArgAlu AluMax) f1
      in buildElemChain elTy pBias pI pM pA pB rest mx loads f2
    OpSilu =>
      let (nv,  f1) = addNd OpAlu 0 elTy 1 [v] (ArgAlu AluFNeg) fg
          (ex,  f2) = addNd OpAlu 0 elTy 1 [nv] (ArgAlu AluExp) f1
          (one, f3) = mkConstF 1.0 elTy 1 f2
          (den, f4) = addNd OpAlu 0 elTy 1 [one, ex] (ArgAlu AluFAdd) f3
          (dv,  f5) = addNd OpAlu 0 elTy 1 [v, den] (ArgAlu AluFDiv) f4
      in buildElemChain elTy pBias pI pM pA pB rest dv loads f5
    OpGelu =>
      let (v2,   f1) = addNd OpAlu 0 elTy 1 [v, v] (ArgAlu AluFMul) fg
          (v3,   f2) = addNd OpAlu 0 elTy 1 [v2, v] (ArgAlu AluFMul) f1
          (cK,   f3) = mkConstF 0.044715 elTy 1 f2
          (inn,  f4) = addNd OpAlu 0 elTy 1 [cK, v3, v] (ArgAlu AluFma) f3
          (cS,   f5) = mkConstF 0.7978845608028654 elTy 1 f4
          (z,    f6) = addNd OpAlu 0 elTy 1 [cS, inn] (ArgAlu AluFMul) f5
          (cM2,  f7) = mkConstF (-2.0) elTy 1 f6
          (m2z,  f8) = addNd OpAlu 0 elTy 1 [cM2, z] (ArgAlu AluFMul) f7
          (ex,   f9) = addNd OpAlu 0 elTy 1 [m2z] (ArgAlu AluExp) f8
          (one, f10) = mkConstF 1.0 elTy 1 f9
          (den, f11) = addNd OpAlu 0 elTy 1 [one, ex] (ArgAlu AluFAdd) f10
          (dv,  f12) = addNd OpAlu 0 elTy 1 [v, den] (ArgAlu AluFDiv) f11
      in buildElemChain elTy pBias pI pM pA pB rest dv loads f12
    OpExp2 =>
      let (cQ, f1) = mkConstF 0.25 elTy 1 fg
          (sc, f2) = addNd OpAlu 0 elTy 1 [v, cQ] (ArgAlu AluFMul) f1
          (e2, f3) = addNd OpAlu 0 elTy 1 [sc] (ArgAlu AluExp2) f2
      in buildElemChain elTy pBias pI pM pA pB rest e2 loads f3
    OpLog2 =>
      let (nv,  f1) = addNd OpAlu 0 elTy 1 [v] (ArgAlu AluFNeg) fg
          (av,  f2) = addNd OpAlu 0 elTy 1 [v, nv] (ArgAlu AluMax) f1
          (one, f3) = mkConstF 1.0 elTy 1 f2
          (p1,  f4) = addNd OpAlu 0 elTy 1 [av, one] (ArgAlu AluFAdd) f3
          (lg,  f5) = addNd OpAlu 0 elTy 1 [p1] (ArgAlu AluLog2) f4
      in buildElemChain elTy pBias pI pM pA pB rest lg loads f5
    OpRsqrt =>
      let (v2,  f1) = addNd OpAlu 0 elTy 1 [v, v] (ArgAlu AluFMul) fg
          (cQ,  f2) = mkConstF 0.25 elTy 1 f1
          (p25, f3) = addNd OpAlu 0 elTy 1 [v2, cQ] (ArgAlu AluFAdd) f2
          (rs,  f4) = addNd OpAlu 0 elTy 1 [p25] (ArgAlu AluRsqrt) f3
      in buildElemChain elTy pBias pI pM pA pB rest rs loads f4

public export
mkElem1DFn : String -> ElemDType -> Nat -> Bool -> List ElemOp -> FnGraph
mkElem1DFn nm dt padW usePad ops =
  let elTy = elemTyOf dt
      arrT = TLArray 1 elTy
      fg0  = MkFnGraph nm
               [(arrT, Borrow), (arrT, Borrow), (arrT, Borrow),
                (i64T, Borrow), (i64T, Borrow), (elTy, Borrow), (elTy, Borrow)]
               TUnit 0 [] []
      (pX,    f1) = addNd OpParam 0 arrT 0 [] (ArgParamSlot 0 Borrow) fg0
      (pBias, f2) = addNd OpParam 0 arrT 0 [] (ArgParamSlot 1 Borrow) f1
      (pO,    f3) = addNd OpParam 0 arrT 0 [] (ArgParamSlot 2 Borrow) f2
      (pN,    f4) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 3 Borrow) f3
      (pM,    f5) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 4 Borrow) f4
      (pA,    f6) = addNd OpParam 0 elTy 0 [] (ArgParamSlot 5 Borrow) f5
      (pB,    f7) = addNd OpParam 0 elTy 0 [] (ArgParamSlot 6 Borrow) f6
      (pI,    f8) = addNd OpParam 0 i64T 1 [] (ArgParamSlot 0 Borrow) f7
      (v0, lds0, f9) =
        if usePad then
          let (cPad,   fa) = mkConstI64 (cast padW) 1 f8
              (cZeroI, fb) = mkConstI64 0 1 fa
              (cZeroF, fc) = mkConstF 0.0 elTy 1 fb
              (cFalse, fd) = addNd OpConst 0 TBool 1 [] (ArgConst (CBool False)) fc
              (loOk,   fe) = addNd OpAlu 0 TBool 1 [cPad, pI] (ArgAlu AluSLe) fd
              (iPlusP, ff) = addNd OpAlu 0 i64T  1 [pI, cPad] (ArgAlu AluAdd) fe
              (hiOk,   fg) = addNd OpAlu 0 TBool 1 [iPlusP, pN] (ArgAlu AluSLt) ff
              (inWin,  fh) = addNd OpWhere 0 TBool 1 [loOk, hiOk, cFalse] ArgNone fg
              (rawIdx, fi) = addNd OpAlu 0 i64T 1 [pI, cPad] (ArgAlu AluSub) fh
              (safeIx, fj) = addNd OpWhere 0 i64T 1 [inWin, rawIdx, cZeroI] ArgNone fi
              (ldX,    fk) = addNd OpLoad 0 elTy 1 [pX, safeIx] (ArgLoad LoadBorrow) fj
              (masked, fl) = addNd OpWhere 0 elTy 1 [inWin, ldX, cZeroF] ArgNone fk
          in (masked, [ldX], fl)
        else
          let (ldX, fa) = addNd OpLoad 0 elTy 1 [pX, pI] (ArgLoad LoadBorrow) f8
          in (ldX, [ldX], fa)
      (vFin, ldsFin, f10) = buildElemChain elTy pBias pI pM pA pB ops v0 lds0 f9
      (stO, f11) = addNd OpStore 0 TUnit 1 [pO, pI, vFin] (ArgStore StoreRaw) f10
      (r1,  f12) = mkUnitRet 1 f11
      (rn,  f13) = addNd OpRange 0 TUnit 0 [pN] (ArgRange AxisLoop 1) f12
      (r0,  f14) = mkUnitRet 0 f13
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody    [pX, pBias, pO, pN, pM, pA, pB] [rn] r0
             , MkRegionNode 1 (Just 0) RgnRangeBody [pI] (ldsFin ++ [stO]) r1 ]
  in { regions := rgns } f14

public export
mkReduceRowFn : String -> RowRedOp -> FnGraph
mkReduceRowFn nm rop =
  let fArr = TLArray 1 TF32
      ac   = acOpOf rop
      fg0  = MkFnGraph nm [(fArr, Borrow), (fArr, Borrow), (i64T, Borrow), (i64T, Borrow)] TUnit 0 [] []
      (pX,  f1) = addNd OpParam 0 fArr 0 [] (ArgParamSlot 0 Borrow) fg0
      (pO,  f2) = addNd OpParam 0 fArr 0 [] (ArgParamSlot 1 Borrow) f1
      (pR,  f3) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 2 Borrow) f2
      (pC,  f4) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 3 Borrow) f3
      (pRow,f5) = addNd OpParam 0 i64T 1 [] (ArgParamSlot 0 Borrow) f4
      (rOff,f6) = addNd OpAlu   0 i64T 1 [pRow, pC] (ArgAlu AluMul) f5
      initBits  = case rop of
                    RedAdd => f64PosZeroBits
                    RedMax => f64NegInfBits
                    RedMin => f64PosInfBits
      (z64, f7) = addNd OpConst 0 TF64 1 [] (ArgConst (CF64 initBits)) f6
      (z32, f8) = addNd OpCast  0 TF32 1 [z64] (ArgCast CastNumNarrow) f7
      (pCol,f9) = addNd OpParam 0 i64T 2 [] (ArgParamSlot 0 Borrow) f8
      (ix, f10) = addNd OpAlu   0 i64T 2 [rOff, pCol] (ArgAlu AluAdd) f9
      (ld, f11) = addNd OpLoad  0 TF32 2 [pX, ix] (ArgLoad LoadBorrow) f10
      (r2, f12) = addNd OpReturn 0 TUnit 2 [ld] ArgNone f11
      (red,f13) = addNd OpReduce nfGpuKernelFlag TF32 1 [pC, z32] (ArgReduce ac 2) f12
      (st, f14) = addNd OpStore 0 TUnit 1 [pO, pRow, red] (ArgStore StoreRaw) f13
      (r1, f15) = mkUnitRet 1 f14
      (rn, f16) = addNd OpRange nfGpuKernelFlag TUnit 0 [pR] (ArgRange AxisGlobal 1) f15
      (r0, f17) = mkUnitRet 0 f16
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pO, pR, pC] [rn]      r0
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow]           [red, st] r1
             , MkRegionNode 2 (Just 1) RgnReduceBody [pCol]           [ld]      r2 ]
  in { regions := rgns } f17

public export
mkSoftmaxFn : String -> ElemDType -> FnGraph
mkSoftmaxFn nm dt =
  let elTy = elemTyOf dt
      arrT = TLArray 1 elTy
      fg0  = MkFnGraph nm [(arrT, Borrow), (arrT, Borrow), (i64T, Borrow), (i64T, Borrow)] TUnit 0 [] []
      (pX,  f1) = addNd OpParam 0 arrT 0 [] (ArgParamSlot 0 Borrow) fg0
      (pO,  f2) = addNd OpParam 0 arrT 0 [] (ArgParamSlot 1 Borrow) f1
      (pR,  f3) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 2 Borrow) f2
      (pC,  f4) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 3 Borrow) f3
      (pRow,f5) = addNd OpParam 0 i64T 1 [] (ArgParamSlot 0 Borrow) f4
      (rOff,f6) = addNd OpAlu   0 i64T 1 [pRow, pC] (ArgAlu AluMul) f5
      (z0,  f7) = mkConstF 0.0 elTy 1 f6
      (z1,  f8) = mkConstF 0.0 elTy 1 f7
      (c1,  f9) = addNd OpParam 0 i64T 2 [] (ArgParamSlot 0 Borrow) f8
      (ix1,f10) = addNd OpAlu   0 i64T 2 [rOff, c1] (ArgAlu AluAdd) f9
      (ld1,f11) = addNd OpLoad  0 elTy 2 [pX, ix1] (ArgLoad LoadBorrow) f10
      (r2, f12) = addNd OpReturn 0 TUnit 2 [ld1] ArgNone f11
      (rMx,f13) = addNd OpReduce nfGpuKernelFlag elTy 1 [pC, z0] (ArgReduce AcMax 2) f12
      (c2, f14) = addNd OpParam 0 i64T 3 [] (ArgParamSlot 0 Borrow) f13
      (ix2,f15) = addNd OpAlu   0 i64T 3 [rOff, c2] (ArgAlu AluAdd) f14
      (ld2,f16) = addNd OpLoad  0 elTy 3 [pX, ix2] (ArgLoad LoadBorrow) f15
      (df2,f17) = addNd OpAlu   0 elTy 3 [ld2, rMx] (ArgAlu AluFSub) f16
      (ex2,f18) = addNd OpAlu   0 elTy 3 [df2] (ArgAlu AluExp) f17
      (r3, f19) = addNd OpReturn 0 TUnit 3 [ex2] ArgNone f18
      (rSm,f20) = addNd OpReduce nfGpuKernelFlag elTy 1 [pC, z1] (ArgReduce AcAdd 3) f19
      (c3, f21) = addNd OpParam 0 i64T 4 [] (ArgParamSlot 0 Borrow) f20
      (ix3,f22) = addNd OpAlu   0 i64T 4 [rOff, c3] (ArgAlu AluAdd) f21
      (ld3,f23) = addNd OpLoad  0 elTy 4 [pX, ix3] (ArgLoad LoadBorrow) f22
      (df3,f24) = addNd OpAlu   0 elTy 4 [ld3, rMx] (ArgAlu AluFSub) f23
      (ex3,f25) = addNd OpAlu   0 elTy 4 [df3] (ArgAlu AluExp) f24
      (dv3,f26) = addNd OpAlu   0 elTy 4 [ex3, rSm] (ArgAlu AluFDiv) f25
      (st3,f27) = addNd OpStore 0 TUnit 4 [pO, ix3, dv3] (ArgStore StoreRaw) f26
      (r4, f28) = mkUnitRet 4 f27
      (rnW,f29) = addNd OpRange nfGpuKernelFlag TUnit 1 [pC] (ArgRange AxisLocal 4) f28
      (r1, f30) = mkUnitRet 1 f29
      (rnR,f31) = addNd OpRange nfGpuKernelFlag TUnit 0 [pR] (ArgRange AxisGlobal 1) f30
      (r0, f32) = mkUnitRet 0 f31
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pO, pR, pC] [rnR]           r0
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow]           [rMx, rSm, rnW] r1
             , MkRegionNode 2 (Just 1) RgnReduceBody [c1]             [ld1]           r2
             , MkRegionNode 3 (Just 1) RgnReduceBody [c2]             [ld2]           r3
             , MkRegionNode 4 (Just 1) RgnRangeBody  [c3]             [ld3, st3]      r4 ]
  in { regions := rgns } f32

public export
mkLayerNormFn : String -> Bool -> FnGraph
mkLayerNormFn nm withAffine =
  let fArr = TLArray 1 TF32
  in if not withAffine then
       let fg0  = MkFnGraph nm [(fArr, Borrow), (fArr, Borrow), (TF32, Borrow), (i64T, Borrow), (i64T, Borrow)] TUnit 0 [] []
           (pX,   f1) = addNd OpParam 0 fArr 0 [] (ArgParamSlot 0 Borrow) fg0
           (pO,   f2) = addNd OpParam 0 fArr 0 [] (ArgParamSlot 1 Borrow) f1
           (pEps, f3) = addNd OpParam 0 TF32 0 [] (ArgParamSlot 2 Borrow) f2
           (pR,   f4) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 3 Borrow) f3
           (pC,   f5) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 4 Borrow) f4
           (pRow, f6) = addNd OpParam 0 i64T 1 [] (ArgParamSlot 0 Borrow) f5
           (rOff, f7) = addNd OpAlu   0 i64T 1 [pRow, pC] (ArgAlu AluMul) f6
           (z0,   f8) = mkConstF 0.0 TF32 1 f7
           (z1,   f9) = mkConstF 0.0 TF32 1 f8
           (c1,  f10) = addNd OpParam 0 i64T 2 [] (ArgParamSlot 0 Borrow) f9
           (ix1, f11) = addNd OpAlu   0 i64T 2 [rOff, c1] (ArgAlu AluAdd) f10
           (ld1, f12) = addNd OpLoad  0 TF32 2 [pX, ix1] (ArgLoad LoadBorrow) f11
           (r2,  f13) = addNd OpReturn 0 TUnit 2 [ld1] ArgNone f12
           (rS1, f14) = addNd OpReduce nfGpuKernelFlag TF32 1 [pC, z0] (ArgReduce AcAdd 2) f13
           (cF,  f15) = addNd OpCast  0 TF32 1 [pC] (ArgCast CastSIToFP) f14
           (mu,  f16) = addNd OpAlu   0 TF32 1 [rS1, cF] (ArgAlu AluFDiv) f15
           (c2,  f17) = addNd OpParam 0 i64T 3 [] (ArgParamSlot 0 Borrow) f16
           (ix2, f18) = addNd OpAlu   0 i64T 3 [rOff, c2] (ArgAlu AluAdd) f17
           (ld2, f19) = addNd OpLoad  0 TF32 3 [pX, ix2] (ArgLoad LoadBorrow) f18
           (df2, f20) = addNd OpAlu   0 TF32 3 [ld2, mu] (ArgAlu AluFSub) f19
           (sq2, f21) = addNd OpAlu   0 TF32 3 [df2, df2] (ArgAlu AluFMul) f20
           (r3,  f22) = addNd OpReturn 0 TUnit 3 [sq2] ArgNone f21
           (rS2, f23) = addNd OpReduce nfGpuKernelFlag TF32 1 [pC, z1] (ArgReduce AcAdd 3) f22
           (vr,  f24) = addNd OpAlu   0 TF32 1 [rS2, cF] (ArgAlu AluFDiv) f23
           (ve,  f25) = addNd OpAlu   0 TF32 1 [vr, pEps] (ArgAlu AluFAdd) f24
           (sd,  f26) = addNd OpAlu   0 TF32 1 [ve] (ArgAlu AluSqrt) f25
           (c3,  f27) = addNd OpParam 0 i64T 4 [] (ArgParamSlot 0 Borrow) f26
           (ix3, f28) = addNd OpAlu   0 i64T 4 [rOff, c3] (ArgAlu AluAdd) f27
           (ld3, f29) = addNd OpLoad  0 TF32 4 [pX, ix3] (ArgLoad LoadBorrow) f28
           (df3, f30) = addNd OpAlu   0 TF32 4 [ld3, mu] (ArgAlu AluFSub) f29
           (nm3, f31) = addNd OpAlu   0 TF32 4 [df3, sd] (ArgAlu AluFDiv) f30
           (st3, f32) = addNd OpStore 0 TUnit 4 [pO, ix3, nm3] (ArgStore StoreRaw) f31
           (r4,  f33) = mkUnitRet 4 f32
           (rnW, f34) = addNd OpRange nfGpuKernelFlag TUnit 1 [pC] (ArgRange AxisLocal 4) f33
           (r1,  f35) = mkUnitRet 1 f34
           (rnR, f36) = addNd OpRange nfGpuKernelFlag TUnit 0 [pR] (ArgRange AxisGlobal 1) f35
           (r0,  f37) = mkUnitRet 0 f36
           rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pO, pEps, pR, pC] [rnR]           r0
                  , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow]                 [rS1, rS2, rnW] r1
                  , MkRegionNode 2 (Just 1) RgnReduceBody [c1]                   [ld1]           r2
                  , MkRegionNode 3 (Just 1) RgnReduceBody [c2]                   [ld2]           r3
                  , MkRegionNode 4 (Just 1) RgnRangeBody  [c3]                   [ld3, st3]      r4 ]
       in { regions := rgns } f37
     else
       let fg0  = MkFnGraph nm [(fArr, Borrow), (fArr, Borrow), (fArr, Borrow), (fArr, Borrow),
                                (TF32, Borrow), (i64T, Borrow), (i64T, Borrow)] TUnit 0 [] []
           (pX,   f1) = addNd OpParam 0 fArr 0 [] (ArgParamSlot 0 Borrow) fg0
           (pG,   f2) = addNd OpParam 0 fArr 0 [] (ArgParamSlot 1 Borrow) f1
           (pB,   f3) = addNd OpParam 0 fArr 0 [] (ArgParamSlot 2 Borrow) f2
           (pO,   f4) = addNd OpParam 0 fArr 0 [] (ArgParamSlot 3 Borrow) f3
           (pEps, f5) = addNd OpParam 0 TF32 0 [] (ArgParamSlot 4 Borrow) f4
           (pR,   f6) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 5 Borrow) f5
           (pC,   f7) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 6 Borrow) f6
           (pRow, f8) = addNd OpParam 0 i64T 1 [] (ArgParamSlot 0 Borrow) f7
           (rOff, f9) = addNd OpAlu   0 i64T 1 [pRow, pC] (ArgAlu AluMul) f8
           (z0,  f10) = mkConstF 0.0 TF32 1 f9
           (z1,  f11) = mkConstF 0.0 TF32 1 f10
           (c1,  f12) = addNd OpParam 0 i64T 2 [] (ArgParamSlot 0 Borrow) f11
           (ix1, f13) = addNd OpAlu   0 i64T 2 [rOff, c1] (ArgAlu AluAdd) f12
           (ld1, f14) = addNd OpLoad  0 TF32 2 [pX, ix1] (ArgLoad LoadBorrow) f13
           (r2,  f15) = addNd OpReturn 0 TUnit 2 [ld1] ArgNone f14
           (rS1, f16) = addNd OpReduce nfGpuKernelFlag TF32 1 [pC, z0] (ArgReduce AcAdd 2) f15
           (cF,  f17) = addNd OpCast  0 TF32 1 [pC] (ArgCast CastSIToFP) f16
           (mu,  f18) = addNd OpAlu   0 TF32 1 [rS1, cF] (ArgAlu AluFDiv) f17
           (c2,  f19) = addNd OpParam 0 i64T 3 [] (ArgParamSlot 0 Borrow) f18
           (ix2, f20) = addNd OpAlu   0 i64T 3 [rOff, c2] (ArgAlu AluAdd) f19
           (ld2, f21) = addNd OpLoad  0 TF32 3 [pX, ix2] (ArgLoad LoadBorrow) f20
           (df2, f22) = addNd OpAlu   0 TF32 3 [ld2, mu] (ArgAlu AluFSub) f21
           (sq2, f23) = addNd OpAlu   0 TF32 3 [df2, df2] (ArgAlu AluFMul) f22
           (r3,  f24) = addNd OpReturn 0 TUnit 3 [sq2] ArgNone f23
           (rS2, f25) = addNd OpReduce nfGpuKernelFlag TF32 1 [pC, z1] (ArgReduce AcAdd 3) f24
           (vr,  f26) = addNd OpAlu   0 TF32 1 [rS2, cF] (ArgAlu AluFDiv) f25
           (ve,  f27) = addNd OpAlu   0 TF32 1 [vr, pEps] (ArgAlu AluFAdd) f26
           (sd,  f28) = addNd OpAlu   0 TF32 1 [ve] (ArgAlu AluSqrt) f27
           (c3,  f29) = addNd OpParam 0 i64T 4 [] (ArgParamSlot 0 Borrow) f28
           (ix3, f30) = addNd OpAlu   0 i64T 4 [rOff, c3] (ArgAlu AluAdd) f29
           (ld3, f31) = addNd OpLoad  0 TF32 4 [pX, ix3] (ArgLoad LoadBorrow) f30
           (lg3, f32) = addNd OpLoad  0 TF32 4 [pG, c3]  (ArgLoad LoadBorrow) f31
           (lb3, f33) = addNd OpLoad  0 TF32 4 [pB, c3]  (ArgLoad LoadBorrow) f32
           (df3, f34) = addNd OpAlu   0 TF32 4 [ld3, mu] (ArgAlu AluFSub) f33
           (nm3, f35) = addNd OpAlu   0 TF32 4 [df3, sd] (ArgAlu AluFDiv) f34
           (af3, f36) = addNd OpAlu   0 TF32 4 [nm3, lg3, lb3] (ArgAlu AluFma) f35
           (st3, f37) = addNd OpStore 0 TUnit 4 [pO, ix3, af3] (ArgStore StoreRaw) f36
           (r4,  f38) = mkUnitRet 4 f37
           (rnW, f39) = addNd OpRange nfGpuKernelFlag TUnit 1 [pC] (ArgRange AxisLocal 4) f38
           (r1,  f40) = mkUnitRet 1 f39
           (rnR, f41) = addNd OpRange nfGpuKernelFlag TUnit 0 [pR] (ArgRange AxisGlobal 1) f40
           (r0,  f42) = mkUnitRet 0 f41
           rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pG, pB, pO, pEps, pR, pC] [rnR]                r0
                  , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow]                         [rS1, rS2, rnW]      r1
                  , MkRegionNode 2 (Just 1) RgnReduceBody [c1]                           [ld1]                r2
                  , MkRegionNode 3 (Just 1) RgnReduceBody [c2]                           [ld2]                r3
                  , MkRegionNode 4 (Just 1) RgnRangeBody  [c3]                           [ld3, lg3, lb3, st3] r4 ]
       in { regions := rgns } f42

public export
mkGemmFn : String -> GemmMode -> FnGraph
mkGemmFn nm GmBiasReluF32 =
  let arrT = TLArray 1 TF32
      fg0  = MkFnGraph nm [(arrT, Borrow), (arrT, Borrow), (arrT, Borrow), (arrT, Borrow),
                           (i64T, Borrow), (i64T, Borrow), (i64T, Borrow)] TUnit 0 [] []
      (pA,  f1) = addNd OpParam 0 arrT 0 [] (ArgParamSlot 0 Borrow) fg0
      (pB,  f2) = addNd OpParam 0 arrT 0 [] (ArgParamSlot 1 Borrow) f1
      (pC,  f3) = addNd OpParam 0 arrT 0 [] (ArgParamSlot 2 Borrow) f2
      (pBi, f4) = addNd OpParam 0 arrT 0 [] (ArgParamSlot 3 Borrow) f3
      (pM,  f5) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 4 Borrow) f4
      (pN,  f6) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 5 Borrow) f5
      (pK,  f7) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 6 Borrow) f6
      (pI,  f8) = addNd OpParam 0 i64T 1 [] (ArgParamSlot 0 Borrow) f7
      (pJ,  f9) = addNd OpParam 0 i64T 2 [] (ArgParamSlot 0 Borrow) f8
      (z0, f10) = mkConstF 0.0 TF32 2 f9
      (pKi,f11) = addNd OpParam 0 i64T 3 [] (ArgParamSlot 0 Borrow) f10
      (iK, f12) = addNd OpAlu   0 i64T 3 [pI, pK] (ArgAlu AluMul) f11
      (aIx,f13) = addNd OpAlu   0 i64T 3 [iK, pKi] (ArgAlu AluAdd) f12
      (aV, f14) = addNd OpLoad  0 TF32 3 [pA, aIx] (ArgLoad LoadBorrow) f13
      (kN, f15) = addNd OpAlu   0 i64T 3 [pKi, pN] (ArgAlu AluMul) f14
      (bIx,f16) = addNd OpAlu   0 i64T 3 [kN, pJ] (ArgAlu AluAdd) f15
      (bV, f17) = addNd OpLoad  0 TF32 3 [pB, bIx] (ArgLoad LoadBorrow) f16
      (pr, f18) = addNd OpAlu   0 TF32 3 [aV, bV] (ArgAlu AluFMul) f17
      (r3, f19) = addNd OpReturn 0 TUnit 3 [pr] ArgNone f18
      (red,f20) = addNd OpReduce (nfGpuKernelFlag .|. nfTensorMmaFlag) TF32 2 [pK, z0] (ArgReduce AcAdd 3) f19
      (ldB,f21) = addNd OpLoad  0 TF32 2 [pBi, pJ] (ArgLoad LoadBorrow) f20
      (adB,f22) = addNd OpAlu   0 TF32 2 [red, ldB] (ArgAlu AluFAdd) f21
      (zR, f23) = mkConstF 0.0 TF32 2 f22
      (rel,f24) = addNd OpAlu   0 TF32 2 [adB, zR] (ArgAlu AluMax) f23
      (iN, f25) = addNd OpAlu   0 i64T 2 [pI, pN] (ArgAlu AluMul) f24
      (cIx,f26) = addNd OpAlu   0 i64T 2 [iN, pJ] (ArgAlu AluAdd) f25
      (stC,f27) = addNd OpStore 0 TUnit 2 [pC, cIx, rel] (ArgStore StoreRaw) f26
      (r2, f28) = mkUnitRet 2 f27
      (rnN,f29) = addNd OpRange (nfGpuKernelFlag .|. nfTensorMmaFlag) TUnit 1 [pN] (ArgRange AxisTensor 2) f28
      (r1, f30) = mkUnitRet 1 f29
      (rnM,f31) = addNd OpRange (nfGpuKernelFlag .|. nfTensorMmaFlag) TUnit 0 [pM] (ArgRange AxisGlobal 1) f30
      (r0, f32) = mkUnitRet 0 f31
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pA, pB, pC, pBi, pM, pN, pK] [rnM]           r0
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pI]                          [rnN]           r1
             , MkRegionNode 2 (Just 1) RgnRangeBody  [pJ]                          [red, ldB, stC] r2
             , MkRegionNode 3 (Just 2) RgnReduceBody [pKi]                         [aV, bV]        r3 ]
  in { regions := rgns } f32
mkGemmFn nm mode =
  let (inTy, outTy) = case mode of
        GmF32    => (TF32, TF32)
        GmF16    => (TF16, TF16)
        GmF16F32 => (TF16, TF32)
        _        => (TF32, TF32)
      aT  = TLArray 1 inTy
      cT  = TLArray 1 outTy
      fg0 = MkFnGraph nm [(aT, Borrow), (aT, Borrow), (cT, Borrow),
                          (i64T, Borrow), (i64T, Borrow), (i64T, Borrow)] TUnit 0 [] []
      (pA, f1) = addNd OpParam 0 aT   0 [] (ArgParamSlot 0 Borrow) fg0
      (pB, f2) = addNd OpParam 0 aT   0 [] (ArgParamSlot 1 Borrow) f1
      (pC, f3) = addNd OpParam 0 cT   0 [] (ArgParamSlot 2 Borrow) f2
      (pM, f4) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 3 Borrow) f3
      (pN, f5) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 4 Borrow) f4
      (pK, f6) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 5 Borrow) f5
      (pI, f7) = addNd OpParam 0 i64T 1 [] (ArgParamSlot 0 Borrow) f6
      (pJ, f8) = addNd OpParam 0 i64T 2 [] (ArgParamSlot 0 Borrow) f7
      (z0, f9) = mkConstF 0.0 outTy 2 f8
      (pKi,f10) = addNd OpParam 0 i64T 3 [] (ArgParamSlot 0 Borrow) f9
      (iK, f11) = addNd OpAlu   0 i64T 3 [pI, pK] (ArgAlu AluMul) f10
      (aIx,f12) = addNd OpAlu   0 i64T 3 [iK, pKi] (ArgAlu AluAdd) f11
      (aV, f13) = addNd OpLoad  0 inTy 3 [pA, aIx] (ArgLoad LoadBorrow) f12
      (kN, f14) = addNd OpAlu   0 i64T 3 [pKi, pN] (ArgAlu AluMul) f13
      (bIx,f15) = addNd OpAlu   0 i64T 3 [kN, pJ] (ArgAlu AluAdd) f14
      (bV, f16) = addNd OpLoad  0 inTy 3 [pB, bIx] (ArgLoad LoadBorrow) f15
      (aW, f17) = if inTy == outTy then (aV, f16) else addNd OpCast 0 outTy 3 [aV] (ArgCast CastNumWiden) f16
      (bW, f18) = if inTy == outTy then (bV, f17) else addNd OpCast 0 outTy 3 [bV] (ArgCast CastNumWiden) f17
      (pr, f19) = addNd OpAlu   0 outTy 3 [aW, bW] (ArgAlu AluFMul) f18
      (r3, f20) = addNd OpReturn 0 TUnit 3 [pr] ArgNone f19
      (red,f21) = addNd OpReduce (nfGpuKernelFlag .|. nfTensorMmaFlag) outTy 2 [pK, z0] (ArgReduce AcAdd 3) f20
      (iN, f22) = addNd OpAlu   0 i64T 2 [pI, pN] (ArgAlu AluMul) f21
      (cIx,f23) = addNd OpAlu   0 i64T 2 [iN, pJ] (ArgAlu AluAdd) f22
      (stC,f24) = addNd OpStore 0 TUnit 2 [pC, cIx, red] (ArgStore StoreRaw) f23
      (r2, f25) = mkUnitRet 2 f24
      (rnN,f26) = addNd OpRange (nfGpuKernelFlag .|. nfTensorMmaFlag) TUnit 1 [pN] (ArgRange AxisTensor 2) f25
      (r1, f27) = mkUnitRet 1 f26
      (rnM,f28) = addNd OpRange (nfGpuKernelFlag .|. nfTensorMmaFlag) TUnit 0 [pM] (ArgRange AxisGlobal 1) f27
      (r0, f29) = mkUnitRet 0 f28
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pA, pB, pC, pM, pN, pK] [rnM]      r0
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pI]                     [rnN]      r1
             , MkRegionNode 2 (Just 1) RgnRangeBody  [pJ]                     [red, stC] r2
             , MkRegionNode 3 (Just 2) RgnReduceBody [pKi]                    [aV, bV]   r3 ]
  in { regions := rgns } f29

public export
mkGemvFn : String -> ElemDType -> FnGraph
mkGemvFn nm dt =
  let elTy = elemTyOf dt
      wT   = TLArray 1 elTy
      fg0  = MkFnGraph nm [(wT, Borrow), (wT, Borrow), (wT, Borrow), (i64T, Borrow), (i64T, Borrow)] TUnit 0 [] []
      (pW,  f1) = addNd OpParam 0 wT   0 [] (ArgParamSlot 0 Borrow) fg0
      (pX,  f2) = addNd OpParam 0 wT   0 [] (ArgParamSlot 1 Borrow) f1
      (pY,  f3) = addNd OpParam 0 wT   0 [] (ArgParamSlot 2 Borrow) f2
      (pM,  f4) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 3 Borrow) f3
      (pK,  f5) = addNd OpParam 0 i64T 0 [] (ArgParamSlot 4 Borrow) f4
      (pRow,f6) = addNd OpParam 0 i64T 1 [] (ArgParamSlot 0 Borrow) f5
      (z0,  f7) = mkConstF 0.0 TF32 1 f6
      (pKi, f8) = addNd OpParam 0 i64T 2 [] (ArgParamSlot 0 Borrow) f7
      (rK,  f9) = addNd OpAlu   0 i64T 2 [pRow, pK] (ArgAlu AluMul) f8
      (wIx,f10) = addNd OpAlu   0 i64T 2 [rK, pKi] (ArgAlu AluAdd) f9
      (ldW,f11) = addNd OpLoad  0 elTy 2 [pW, wIx] (ArgLoad LoadBorrow) f10
      (ldX,f12) = addNd OpLoad  0 elTy 2 [pX, pKi] (ArgLoad LoadBorrow) f11
      (wF, f13) = if elTy == TF32 then (ldW, f12) else addNd OpCast 0 TF32 2 [ldW] (ArgCast CastNumWiden) f12
      (xF, f14) = if elTy == TF32 then (ldX, f13) else addNd OpCast 0 TF32 2 [ldX] (ArgCast CastNumWiden) f13
      (pr, f15) = addNd OpAlu   0 TF32 2 [wF, xF] (ArgAlu AluFMul) f14
      (r2, f16) = addNd OpReturn 0 TUnit 2 [pr] ArgNone f15
      (red,f17) = addNd OpReduce nfGpuKernelFlag TF32 1 [pK, z0] (ArgReduce AcAdd 2) f16
      (res,f18) = if elTy == TF32 then (red, f17) else addNd OpCast 0 elTy 1 [red] (ArgCast CastNumNarrow) f17
      (stY,f19) = addNd OpStore 0 TUnit 1 [pY, pRow, res] (ArgStore StoreRaw) f18
      (r1, f20) = mkUnitRet 1 f19
      (rnM,f21) = addNd OpRange nfGpuKernelFlag TUnit 0 [pM] (ArgRange AxisGlobal 1) f20
      (r0, f22) = mkUnitRet 0 f21
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pW, pX, pY, pM, pK] [rnM]      r0
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow]               [red, stY] r1
             , MkRegionNode 2 (Just 1) RgnReduceBody [pKi]                [ldW, ldX] r2 ]
  in { regions := rgns } f22
