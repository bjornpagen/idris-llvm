-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Front.Kernel.Equality

import Decidable.Equality
import UOp.Schedule.Apply
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types

%default total

-- Exact flat structural equality helpers for KernelConstruction / KernelOrder.
-- Avoids large nested-tuple DecEq searches during elaboration.
0 eqUnique : {0 x, y : a} -> (p, q : x = y) -> p = q
eqUnique Refl Refl = Refl

pairDec : Dec (a1 = b1) -> Dec (a2 = b2) -> Dec ((a1, a2) = (b1, b2))
pairDec = UOp.Types.dec2 {f = MkPair} (\case Refl => (Refl, Refl))

dec3 : Dec (a1 = b1) -> Dec (a2 = b2) -> Dec (a3 = b3) -> Dec ((a1, a2, a3) = (b1, b2, b3))
dec3 (Yes Refl) (Yes Refl) (Yes Refl) = Yes Refl
dec3 (No h)     _          _          = No (\case Refl => h Refl)
dec3 _          (No h)     _          = No (\case Refl => h Refl)
dec3 _          _          (No h)     = No (\case Refl => h Refl)

decEqRowExtent : (a, b : RowExtent) -> Dec (a = b)
decEqRowExtent ArgumentRows  ArgumentRows  = Yes Refl
decEqRowExtent (FixedRows m) (FixedRows n) = dec1 {f = FixedRows} (\case Refl => Refl) (decEq m n)
decEqRowExtent ArgumentRows  (FixedRows _) = No (\case Refl impossible)
decEqRowExtent (FixedRows _) ArgumentRows  = No (\case Refl impossible)

public export
densePrecCode : DensePrec -> Bits8
densePrecCode PrecF32             = 0
densePrecCode PrecF16F32          = 1
densePrecCode PrecF16             = 2
densePrecCode PrecBF16F32         = 3
densePrecCode PrecBF16ViaF16F32   = 4
densePrecCode PrecF16F32CastF16   = 5
densePrecCode PrecBF16F32CastBF16 = 6

densePrecInj : (x, y : DensePrec) -> densePrecCode x = densePrecCode y -> x = y
densePrecInj PrecF32             PrecF32             Refl = Refl
densePrecInj PrecF16F32          PrecF16F32          Refl = Refl
densePrecInj PrecF16             PrecF16             Refl = Refl
densePrecInj PrecBF16F32         PrecBF16F32         Refl = Refl
densePrecInj PrecBF16ViaF16F32   PrecBF16ViaF16F32   Refl = Refl
densePrecInj PrecF16F32CastF16   PrecF16F32CastF16   Refl = Refl
densePrecInj PrecBF16F32CastBF16 PrecBF16F32CastBF16 Refl = Refl

decEqByCode : (code : a -> Bits8) ->
              ((x, y : a) -> code x = code y -> Dec (x = y)) ->
              (x, y : a) -> Dec (x = y)
decEqByCode code same x y = case decEq (code x) (code y) of
  No h   => No (\eq => h (cong code eq))
  Yes eq => same x y eq

decEqDensePrec : (a, b : DensePrec) -> Dec (a = b)
decEqDensePrec = decEqByCode densePrecCode (\x, y, eq => Yes (densePrecInj x y eq))

rhsLayoutCode : RhsLayout -> Bits8
rhsLayoutCode RhsNormal       = 0
rhsLayoutCode RhsTransposed   = 1
rhsLayoutCode (RhsBlockedN _) = 2

decEqRhsLayout : (a, b : RhsLayout) -> Dec (a = b)
decEqRhsLayout = decEqByCode rhsLayoutCode same
  where
    same : (x, y : RhsLayout) -> rhsLayoutCode x = rhsLayoutCode y -> Dec (x = y)
    same RhsNormal RhsNormal Refl = Yes Refl
    same RhsTransposed RhsTransposed Refl = Yes Refl
    same (RhsBlockedN m {validBn = v1}) (RhsBlockedN n {validBn = v2}) Refl =
      case decEq m n of
        Yes Refl => Yes (rewrite eqUnique v1 v2 in Refl)
        No h     => No (\case Refl => h Refl)

export
decEqFpContract : (a, b : FpContract) -> Dec (a = b)
decEqFpContract (MkFpContract a1 a2 a3 a4 a5) (MkFpContract b1 b2 b3 b4 b5) =
  case pairDec (dec3 (decEq a1 b1) (decEq a2 b2) (decEq a3 b3)) (pairDec (decEq a4 b4) (decEq a5 b5)) of
    Yes Refl => Yes Refl
    No h     => No (\case Refl => h Refl)

rowResultCode : RowResultSpec -> Bits8
rowResultCode RawRowOut        = 0
rowResultCode (ScaledRowOut _) = 1
rowResultCode (BothRowOut _)   = 2

decEqRowResultSpec : (a, b : RowResultSpec) -> Dec (a = b)
decEqRowResultSpec = decEqByCode rowResultCode same
  where
    same : (x, y : RowResultSpec) -> rowResultCode x = rowResultCode y -> Dec (x = y)
    same RawRowOut        RawRowOut        Refl = Yes Refl
    same (ScaledRowOut x) (ScaledRowOut y) Refl = dec1 {f = ScaledRowOut} (\case Refl => Refl) (decEq x y)
    same (BothRowOut x)   (BothRowOut y)   Refl = dec1 {f = BothRowOut} (\case Refl => Refl) (decEq x y)

kcCode : KernelConstruction -> Bits8
kcCode (ConstructDenseProduct {}) = 0
kcCode (ConstructRowScale {})     = 1
kcCode (ConstructRowSum {})       = 2
kcCode (ConstructWeightedRows {}) = 3

export
decEqKernelConstruction : (a, b : KernelConstruction) -> Dec (a = b)
decEqKernelConstruction = decEqByCode kcCode same
  where
    same : (x, y : KernelConstruction) -> kcCode x = kcCode y -> Dec (x = y)
    same (ConstructDenseProduct n1 r1 c1 k1 p1 l1 f1 s1)
         (ConstructDenseProduct n2 r2 c2 k2 p2 l2 f2 s2) Refl =
      case pairDec (pairDec (pairDec (decEq n1 n2) (decEqRowExtent r1 r2)) (pairDec (decEq c1 c2) (decEq k1 k2)))
                   (pairDec (pairDec (decEqDensePrec p1 p2) (decEqRhsLayout l1 l2)) (pairDec (decEqFpContract f1 f2) (decEq s1 s2))) of
        Yes Refl => Yes Refl; No h => No (\case Refl => h Refl)
    same (ConstructRowScale n1 r1 c1 rs1 cs1 o1 b1)
         (ConstructRowScale n2 r2 c2 rs2 cs2 o2 b2) Refl =
      case pairDec (pairDec (decEq n1 n2) (decEqRowExtent r1 r2))
                   (pairDec (dec3 (decEq c1 c2) (decEq rs1 rs2) (decEq cs1 cs2)) (pairDec (decEq o1 o2) (decEq b1 b2))) of
        Yes Refl => Yes Refl; No h => No (\case Refl => h Refl)
    same (ConstructRowSum n1 r1 c1 rs1 cs1 o1 f1 b1 res1)
         (ConstructRowSum n2 r2 c2 rs2 cs2 o2 f2 b2 res2) Refl =
      case dec3 (dec3 (decEq n1 n2) (decEqRowExtent r1 r2) (decEq c1 c2))
                (dec3 (decEq rs1 rs2) (decEq cs1 cs2) (decEq o1 o2))
                (dec3 (decEqFpContract f1 f2) (decEq b1 b2) (decEqRowResultSpec res1 res2)) of
        Yes Refl => Yes Refl; No h => No (\case Refl => h Refl)
    same (ConstructWeightedRows n1 r1 b1)
         (ConstructWeightedRows n2 r2 b2) Refl =
      case dec3 (decEq n1 n2) (decEqRowExtent r1 r2) (decEq b1 b2) of
        Yes Refl => Yes Refl; No h => No (\case Refl => h Refl)

cpuProfCode : CpuProfileId -> Bits8
cpuProfCode (CpuMac _)   = 0
cpuProfCode (CpuIos _)   = 1
cpuProfCode (CpuArm64 _) = 2
cpuProfCode (CpuX86 _)   = 3

decEqCpuProfile : (a, b : CpuProfileId) -> Dec (a = b)
decEqCpuProfile = decEqByCode cpuProfCode same
  where
    same : (x, y : CpuProfileId) -> cpuProfCode x = cpuProfCode y -> Dec (x = y)
    same (CpuMac x)   (CpuMac y)   Refl = dec1 {f = CpuMac} (\case Refl => Refl) (decEq x y)
    same (CpuIos x)   (CpuIos y)   Refl = dec1 {f = CpuIos} (\case Refl => Refl) (decEq x y)
    same (CpuArm64 x) (CpuArm64 y) Refl = dec1 {f = CpuArm64} (\case Refl => Refl) (decEq x y)
    same (CpuX86 x)   (CpuX86 y)   Refl = dec1 {f = CpuX86} (\case Refl => Refl) (decEq x y)

decEqCpuRequest : (a, b : CpuRequest) -> Dec (a = b)
decEqCpuRequest CPUArray          CPUArray          = Yes Refl
decEqCpuRequest (CPUMatrix m1 n1) (CPUMatrix m2 n2) =
  UOp.Types.dec2 {f = CPUMatrix} (\case Refl => (Refl, Refl)) (decEq m1 m2) (decEq n1 n2)
decEqCpuRequest CPUArray        (CPUMatrix _ _) = No (\case Refl impossible)
decEqCpuRequest (CPUMatrix _ _) CPUArray        = No (\case Refl impossible)

decEqContractionSchedule : (a, b : ContractionSchedule) -> Dec (a = b)
decEqContractionSchedule
  (MkContractionSchedule a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18)
  (MkContractionSchedule b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18) =
  case pairDec
         (dec3 (dec3 (decEq a1 b1) (decEq a2 b2) (decEq a3 b3))
               (dec3 (decEq a4 b4) (decEq a5 b5) (decEq a6 b6))
               (dec3 (decEq a7 b7) (decEq a8 b8) (decEq a9 b9)))
         (dec3 (dec3 (decEq a10 b10) (decEq a11 b11) (decEq a12 b12))
               (dec3 (decEq a13 b13) (decEq a14 b14) (decEq a15 b15))
               (dec3 (decEq a16 b16) (decEq a17 b17) (decEq a18 b18))) of
    Yes Refl => Yes Refl
    No h     => No (\case Refl => h Refl)

planReqCode : PlanRequest p -> Bits8
planReqCode ReqElement         = 0
planReqCode ReqWarpReduce      = 1
planReqCode ReqGroupReduce     = 2
planReqCode (ReqMatrixFixed _) = 3

decEqPlanRequest : {0 p : GpuProfileId} -> (a, b : PlanRequest p) -> Dec (a = b)
decEqPlanRequest = decEqByCode planReqCode same
  where
    same : {0 q : GpuProfileId} -> (x, y : PlanRequest q) -> planReqCode x = planReqCode y -> Dec (x = y)
    same ReqElement    ReqElement    Refl = Yes Refl
    same ReqWarpReduce ReqWarpReduce Refl = Yes Refl
    same ReqGroupReduce ReqGroupReduce Refl = Yes Refl
    same (ReqMatrixFixed s1) (ReqMatrixFixed s2) Refl =
      dec1 {f = ReqMatrixFixed} (\case Refl => Refl) (decEqContractionSchedule s1 s2)

export
decEqKernelOrder : (a, b : KernelOrder) -> Dec (a = b)
decEqKernelOrder (Rows c1 r1) (Rows c2 r2) =
  UOp.Types.dec2 {f = Rows} (\case Refl => (Refl, Refl)) (decEqCpuProfile c1 c2) (decEqCpuRequest r1 r2)
decEqKernelOrder (Grid p1 r1 f1) (Grid p2 r2 f2) = case decEq p1 p2 of
  No h     => No (\case Refl => h Refl)
  Yes Refl => UOp.Types.dec2 {f = Grid p1} (\case Refl => (Refl, Refl)) (decEqPlanRequest r1 r2) (decEqFpContract f1 f2)
decEqKernelOrder (Rows _ _) (Grid _ _ _) = No (\case Refl impossible)
decEqKernelOrder (Grid _ _ _) (Rows _ _) = No (\case Refl impossible)
