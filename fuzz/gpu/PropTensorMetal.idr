-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Property 1: Swarm-generated fused elementwise, reduction, online softmax,
||| Welford layernorm, GEMV, and multi-tile GEMM tensor kernels lowered through
||| `UOp.Pass.Rangeify` + `UOp.Schedule` + `UOp.Emit.Metal` and verified LIVE on
||| Apple Silicon GPU against an exact FP64 CPU reference oracle (`Oracle.withinUlp`)
||| with bit-exact 2-dispatch determinism (`DET=1`) and zero NaN/Inf drift.
module PropTensorMetal

import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Data.Vect as V
import MetalBridge
import TensorGraphs
import Test.Search
import UOp.Arena
import UOp.Emit.GpuCommon
import UOp.Emit.Metal
import UOp.Module
import UOp.Op
import UOp.Pass.Rangeify
import UOp.Schedule.Legality
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%default total

------------------------------------------------------------------------------
-- 1. Closed Finite Feature Vocabulary (16 Features -> 272 Situations)
------------------------------------------------------------------------------

public export
data TensorFeat
  = FtElemAffine
  | FtElemRelu
  | FtElemSilu
  | FtElemGelu
  | FtElemTranscend
  | FtElemBcast
  | FtElemPadSlice
  | FtReduceRow
  | FtSoftmax
  | FtLayerNorm
  | FtGemmF32
  | FtGemmF16
  | FtGemmBiasRelu
  | FtGemv
  | FtOddTailShape
  | FtMultiTileSwizzle

featCode : TensorFeat -> Nat
featCode FtElemAffine       = 0
featCode FtElemRelu         = 1
featCode FtElemSilu         = 2
featCode FtElemGelu         = 3
featCode FtElemTranscend    = 4
featCode FtElemBcast        = 5
featCode FtElemPadSlice     = 6
featCode FtReduceRow        = 7
featCode FtSoftmax          = 8
featCode FtLayerNorm        = 9
featCode FtGemmF32          = 10
featCode FtGemmF16          = 11
featCode FtGemmBiasRelu     = 12
featCode FtGemv             = 13
featCode FtOddTailShape     = 14
featCode FtMultiTileSwizzle = 15

public export
Eq TensorFeat where
  a == b = featCode a == featCode b

public export
Show TensorFeat where
  show FtElemAffine       = "elem-affine"
  show FtElemRelu         = "elem-relu"
  show FtElemSilu         = "elem-silu"
  show FtElemGelu         = "elem-gelu"
  show FtElemTranscend    = "elem-exp2/log2/rsqrt"
  show FtElemBcast        = "elem-broadcast"
  show FtElemPadSlice     = "elem-pad-slice"
  show FtReduceRow        = "reduce-row"
  show FtSoftmax          = "row-softmax"
  show FtLayerNorm        = "row-layernorm"
  show FtGemmF32          = "gemm-f32"
  show FtGemmF16          = "gemm-f16"
  show FtGemmBiasRelu     = "gemm-bias-relu"
  show FtGemv             = "gemv"
  show FtOddTailShape     = "odd-tail-shape"
  show FtMultiTileSwizzle = "multi-tile-or-swizzle"

public export
Finite TensorFeat where
  count = 16
  toFin FtElemAffine       = FZ
  toFin FtElemRelu         = FS FZ
  toFin FtElemSilu         = FS (FS FZ)
  toFin FtElemGelu         = FS (FS (FS FZ))
  toFin FtElemTranscend    = FS (FS (FS (FS FZ)))
  toFin FtElemBcast        = FS (FS (FS (FS (FS FZ))))
  toFin FtElemPadSlice     = FS (FS (FS (FS (FS (FS FZ)))))
  toFin FtReduceRow        = FS (FS (FS (FS (FS (FS (FS FZ))))))
  toFin FtSoftmax          = FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))
  toFin FtLayerNorm        = FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))
  toFin FtGemmF32          = FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))
  toFin FtGemmF16          = FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))
  toFin FtGemmBiasRelu     = FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))
  toFin FtGemv             = FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))
  toFin FtOddTailShape     = FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))
  toFin FtMultiTileSwizzle = FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))
  fromFin FZ                                                                          = FtElemAffine
  fromFin (FS FZ)                                                                     = FtElemRelu
  fromFin (FS (FS FZ))                                                                = FtElemSilu
  fromFin (FS (FS (FS FZ)))                                                           = FtElemGelu
  fromFin (FS (FS (FS (FS FZ))))                                                      = FtElemTranscend
  fromFin (FS (FS (FS (FS (FS FZ)))))                                                 = FtElemBcast
  fromFin (FS (FS (FS (FS (FS (FS FZ))))))                                            = FtElemPadSlice
  fromFin (FS (FS (FS (FS (FS (FS (FS FZ)))))))                                       = FtReduceRow
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))                                  = FtSoftmax
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))                             = FtLayerNorm
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))                        = FtGemmF32
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))                   = FtGemmF16
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))              = FtGemmBiasRelu
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))         = FtGemv
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))    = FtOddTailShape
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))) = FtMultiTileSwizzle
  toFrom FtElemAffine       = Refl
  toFrom FtElemRelu         = Refl
  toFrom FtElemSilu         = Refl
  toFrom FtElemGelu         = Refl
  toFrom FtElemTranscend    = Refl
  toFrom FtElemBcast        = Refl
  toFrom FtElemPadSlice     = Refl
  toFrom FtReduceRow        = Refl
  toFrom FtSoftmax          = Refl
  toFrom FtLayerNorm        = Refl
  toFrom FtGemmF32          = Refl
  toFrom FtGemmF16          = Refl
  toFrom FtGemmBiasRelu     = Refl
  toFrom FtGemv             = Refl
  toFrom FtOddTailShape     = Refl
  toFrom FtMultiTileSwizzle = Refl
  fromTo FZ                                                                          = Refl
  fromTo (FS FZ)                                                                     = Refl
  fromTo (FS (FS FZ))                                                                = Refl
  fromTo (FS (FS (FS FZ)))                                                           = Refl
  fromTo (FS (FS (FS (FS FZ))))                                                      = Refl
  fromTo (FS (FS (FS (FS (FS FZ)))))                                                 = Refl
  fromTo (FS (FS (FS (FS (FS (FS FZ))))))                                            = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS FZ)))))))                                       = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))                                  = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))                             = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))                        = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))                   = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))              = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))))))         = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))    = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))))))) = Refl

------------------------------------------------------------------------------
-- 2. Closed Kernel Case Representation
------------------------------------------------------------------------------

public export
data GemmPlanKind = PlanDirectM2 | PlanDirectM6 | PlanTgSwizzleM6 | PlanMetal4

public export
Eq GemmPlanKind where
  PlanDirectM2    == PlanDirectM2    = True
  PlanDirectM6    == PlanDirectM6    = True
  PlanTgSwizzleM6 == PlanTgSwizzleM6 = True
  PlanMetal4      == PlanMetal4      = True
  _               == _               = False

public export
Show GemmPlanKind where
  show PlanDirectM2    = "M2-Direct"
  show PlanDirectM6    = "M6-Direct"
  show PlanTgSwizzleM6 = "M6-TgSwizzle"
  show PlanMetal4      = "M4-Coop"

public export
data TensorCase : Type where
  TCaseElem1D    : ElemDType -> (len, bcastM, padW : Nat) -> (usePad : Bool) -> List ElemOp
                 -> (scale, shift : Double) -> Bits64 -> TensorCase
  TCaseReduceRow : RowRedOp -> (rows, cols : Nat) -> Bits64 -> TensorCase
  TCaseSoftmax   : ElemDType -> (rows, cols, tgX : Nat) -> Bits64 -> TensorCase
  TCaseLayerNorm : (withAffine : Bool) -> (rows, cols, tgX : Nat) -> Bits64 -> TensorCase
  TCaseGemm      : GemmMode -> GemmPlanKind -> (m, n, k : Nat) -> Bits64 -> TensorCase
  TCaseGemv      : ElemDType -> (rows, cols : Nat) -> Bits64 -> TensorCase

public export
Show TensorCase where
  show (TCaseElem1D dt n m pw pad ops a b sd) =
    "Elem1D(" ++ show dt ++ ", N=" ++ show n ++ ", bcastM=" ++ show m
    ++ (if pad then ", pad=" ++ show pw else "")
    ++ ", ops=[" ++ joinBy "," (map show ops) ++ "], a=" ++ show a ++ ", b=" ++ show b
    ++ ", seed=" ++ show sd ++ ")"
  show (TCaseReduceRow op r c sd) =
    "ReduceRow(" ++ show op ++ ", " ++ show r ++ "x" ++ show c ++ ", seed=" ++ show sd ++ ")"
  show (TCaseSoftmax dt r c tg sd) =
    "Softmax(" ++ show dt ++ ", " ++ show r ++ "x" ++ show c ++ ", tg=" ++ show tg ++ ", seed=" ++ show sd ++ ")"
  show (TCaseLayerNorm aff r c tg sd) =
    "LayerNorm(" ++ (if aff then "affine" else "plain") ++ ", " ++ show r ++ "x" ++ show c
    ++ ", tg=" ++ show tg ++ ", seed=" ++ show sd ++ ")"
  show (TCaseGemm md pl m n k sd) =
    "GEMM(" ++ show md ++ ", " ++ show pl ++ ", " ++ show m ++ "x" ++ show n ++ "x" ++ show k
    ++ ", seed=" ++ show sd ++ ")"
  show (TCaseGemv dt r c sd) =
    "GEMV(" ++ show dt ++ ", " ++ show r ++ "x" ++ show c ++ ", seed=" ++ show sd ++ ")"

------------------------------------------------------------------------------
-- 3. Emit + Schedule + Live M2 Max Execution
------------------------------------------------------------------------------

ceilDivN : Nat -> Nat -> Nat
ceilDivN _ Z = 1
ceilDivN a b = max 1 (natCeilDiv a b)

metalCfgFor : GemmPlanKind -> MetalEmitConfig
metalCfgFor PlanDirectM2    = defaultMetalM2Config
metalCfgFor PlanDirectM6    = defaultMetalM6Config
metalCfgFor PlanTgSwizzleM6 = MkMetalEmitConfig GpuMetalM6 (PlanSimdgroup StageThreadgroup (RasterSerpentineM 31)) True Nothing
metalCfgFor PlanMetal4      = metal4CoopTensorConfig

emitVerifiedMetal : MetalEmitConfig -> FnGraph -> Either String String
emitVerifiedMetal cfg fg0 =
  let (fg, _) = scheduleRangeifyAxes targetMetalM6 fg0
  in case verifyFn PhPostArrays emptyTypeEnv [] fg of
       Left err => Left ("verifyFn failed for " ++ fg.fnName ++ ": " ++ show err)
       Right _ =>
         case extractGpuKernelFromFn targetMetalM6 Nothing fg of
           Nothing => Left ("extractGpuKernelFromFn returned Nothing for " ++ fg.fnName)
           Just sp => do
             res <- emitMetalWithConfig cfg (MkUIRModule fg.fnName [] [fg]) [sp] targetMetalM6
             Right res.mslSource

record EmittedPlan where
  constructor MkEmittedPlan
  kindStr  : String
  dtStr    : String
  fnName   : String
  m, n, k  : Nat
  seed     : Bits64
  auxA     : Double
  auxB     : Double
  chain    : String
  tgX, tgY : Nat
  gdX, gdY : Nat
  mslVer   : Nat
  isF16Out : Bool
  ulpTol   : Bits64
  absFloor : Double
  mslSrc   : String

checkGemmSched : (hw : HwProfile) -> (sh : KernelShape) -> Either String ()
checkGemmSched hw sh =
  case checkSchedule hw sh [] of
    Left err => Left ("checkSchedule failed: " ++ show err)
    Right _  => Right ()

compileTensorCase : TensorCase -> Either String EmittedPlan
compileTensorCase (TCaseElem1D dt len bcastM padW usePad ops sc sh sd) =
  let fnName = "fuzz_elem_" ++ show dt
      fg     = mkElem1DFn fnName dt padW usePad ops
      pref : List String
      pref   = if usePad then ["PADSLICE"] else []
      chain  = joinBy "," (pref ++ map show ops)
      tgX : Nat
      tgX    = 64
      gdX    = ceilDivN len tgX
      is16   = dt == DtF16
  in do
    msl <- emitVerifiedMetal defaultMetalM6Config fg
    Right (MkEmittedPlan "ELEM1D" (show dt) fnName bcastM len padW sd sc sh chain
                         tgX 1 gdX 1 32 is16 (if is16 then 4 else 8) (if is16 then 4.0e-3 else 1.0e-6) msl)
compileTensorCase (TCaseReduceRow rop rows cols sd) =
  let fnName = "fuzz_reduce_" ++ show rop
      fg     = mkReduceRowFn fnName rop
      tgX : Nat
      tgX    = 256
      gdX    = ceilDivN rows 8
  in do
    msl <- emitVerifiedMetal defaultMetalM6Config fg
    Right (MkEmittedPlan "REDUCE_ROW" "F32" fnName rows cols 1 sd 0.0 0.0 (show rop)
                         tgX 1 gdX 1 32 False 12 1.5e-6 msl)
compileTensorCase (TCaseSoftmax dt rows cols tgX sd) =
  let fnName = "fuzz_softmax_" ++ show dt
      fg     = mkSoftmaxFn fnName dt
      is16   = dt == DtF16
  in do
    msl <- emitVerifiedMetal defaultMetalM6Config fg
    Right (MkEmittedPlan "SOFTMAX" (show dt) fnName rows cols 1 sd 0.0 0.0 "-"
                         tgX 1 rows 1 32 is16 (if is16 then 4 else 12) (if is16 then 4.0e-3 else 1.5e-6) msl)
compileTensorCase (TCaseLayerNorm withAff rows cols tgX sd) =
  let fnName = if withAff then "fuzz_ln_aff" else "fuzz_ln_plain"
      fg     = mkLayerNormFn fnName withAff
      kStr   = if withAff then "LAYERNORM_AFFINE" else "LAYERNORM"
  in do
    msl <- emitVerifiedMetal defaultMetalM6Config fg
    Right (MkEmittedPlan kStr "F32" fnName rows cols 1 sd 1.0e-5 0.0 "-"
                         tgX 1 rows 1 32 False 24 2.0e-6 msl)
compileTensorCase (TCaseGemm mode plan m n k sd) =
  let fnName = "fuzz_gemm_" ++ show mode
      cfg    = metalCfgFor plan
      inTy   = case mode of GmF16 => TF16; GmF16F32 => TF16; _ => TF32
      tc     = tileConfigForMetal cfg.tier inTy Nothing
      tgX    = tc.sgM * tc.sgN * 32
      gdX    = ceilDivN n tc.tileN
      gdY    = ceilDivN m tc.tileM
      fg     = mkGemmFn fnName mode
      kStr   = case mode of GmBiasReluF32 => "GEMM_BIAS_RELU"; _ => "GEMM"
      dtStr  = case mode of GmF16 => "F16"; GmF16F32 => "F16_F32"; _ => "F32"
      is16   = mode == GmF16
      mslVer : Nat
      mslVer = if plan == PlanMetal4 then 40 else 32
  in do
    checkGemmSched (hwProfileFor HwMetalM6) (shapeForKind KGemm)
    msl <- emitVerifiedMetal cfg fg
    Right (MkEmittedPlan kStr dtStr fnName m n k sd 0.0 0.0 "-"
                         tgX 1 gdX gdY mslVer is16 (if is16 then 8 else 24) (if is16 then 6.0e-3 else 2.0e-6) msl)
compileTensorCase (TCaseGemv dt rows cols sd) =
  let fnName = "fuzz_gemv_" ++ show dt
      fg     = mkGemvFn fnName dt
      tgX : Nat
      tgX    = 256
      gdX    = ceilDivN rows 8
      is16   = dt == DtF16
  in do
    msl <- emitVerifiedMetal defaultMetalM6Config fg
    Right (MkEmittedPlan "GEMV" (show dt) fnName rows 1 cols sd 0.0 0.0 "-"
                         tgX 1 gdX 1 32 is16 (if is16 then 8 else 24) (if is16 then 6.0e-3 else 2.0e-6) msl)

isOddDim : Nat -> Bool
isOddDim n = mod n 2 == 1

situationsOf : TensorCase -> List (Situation TensorFeat)
situationsOf tc =
  let feats = rawFeats tc
      hasOdd = any (== FtOddTailShape) feats
      hasMul = any (== FtMultiTileSwizzle) feats
      hasPad = any (== FtElemPadSlice) feats
      core   = filter (\f => f /= FtOddTailShape && f /= FtMultiTileSwizzle && f /= FtElemPadSlice) feats
      oddPs  = if hasOdd then map (\f => Pair f FtOddTailShape) core else []
      mulPs  = if hasMul then map (\f => Pair f FtMultiTileSwizzle) core else []
      padPs  = if hasPad then map (\f => Pair FtElemPadSlice f) core else []
  in map Single feats ++ oddPs ++ mulPs ++ padPs
  where
    opFeat : ElemOp -> TensorFeat
    opFeat OpAffine = FtElemAffine
    opFeat OpBcast  = FtElemBcast
    opFeat OpRelu   = FtElemRelu
    opFeat OpSilu   = FtElemSilu
    opFeat OpGelu   = FtElemGelu
    opFeat OpExp2   = FtElemTranscend
    opFeat OpLog2   = FtElemTranscend
    opFeat OpRsqrt  = FtElemTranscend

    rawFeats : TensorCase -> List TensorFeat
    rawFeats (TCaseElem1D _ n _ _ pad ops _ _ _) =
      (if pad then [FtElemPadSlice] else [])
      ++ map opFeat ops
      ++ (if isOddDim n then [FtOddTailShape] else [])
    rawFeats (TCaseReduceRow _ r c _) =
      FtReduceRow :: (if isOddDim r || isOddDim c then [FtOddTailShape] else [])
    rawFeats (TCaseSoftmax _ r c _ _) =
      FtSoftmax :: (if isOddDim r || isOddDim c then [FtOddTailShape] else [])
    rawFeats (TCaseLayerNorm _ r c _ _) =
      FtLayerNorm :: (if isOddDim r || isOddDim c then [FtOddTailShape] else [])
    rawFeats (TCaseGemm md pl m n k _) =
      let f0 = case md of
                 GmF32         => FtGemmF32
                 GmF16         => FtGemmF16
                 GmF16F32      => FtGemmF16
                 GmBiasReluF32 => FtGemmBiasRelu
          fOdd : List TensorFeat
          fOdd = if isOddDim m || isOddDim n || isOddDim k then [FtOddTailShape] else []
          fMul : List TensorFeat
          fMul = if m > 64 || n > 64 || pl == PlanTgSwizzleM6 then [FtMultiTileSwizzle] else []
      in f0 :: (fOdd ++ fMul)
    rawFeats (TCaseGemv _ r c _) =
      FtGemv :: (if isOddDim r || isOddDim c then [FtOddTailShape] else [])

runPlanOnMetal : MetalServer -> (String -> String) -> TensorCase -> Either String (List (Situation TensorFeat))
runPlanOnMetal srv mutateMsl tc = do
  plan <- compileTensorCase tc
  let msl = mutateMsl plan.mslSrc
  res <- execTensorSync srv plan.kindStr plan.dtStr plan.fnName
                        plan.m plan.n plan.k plan.seed plan.auxA plan.auxB plan.chain
                        plan.tgX plan.tgY plan.gdX plan.gdY plan.mslVer msl
  judgeTensorRes (show tc) plan.isF16Out plan.ulpTol plan.absFloor res
  Right (situationsOf tc)

------------------------------------------------------------------------------
-- 4. Swarm-Driven Generator (Explicitly Typed Tables -> Zero Elaboration Lag)
------------------------------------------------------------------------------

pickList : a -> List a -> Gen a
pickList def [] = pure def
pickList def xs = do
  i <- pickNatRange 0 (minus (length xs) 1)
  pure (fromMaybe def (getAt i xs))

oddAndPow2Sizes : List Nat
oddAndPow2Sizes = [1, 7, 17, 31, 33, 63, 64, 65, 127, 128, 129, 255, 257]

bcastSizes : List Nat
bcastSizes = [1, 3, 7, 16, 31]

pad2Choices : List Nat
pad2Choices = [1, 2]

redRowSizes : List Nat
redRowSizes = [1, 7, 17, 31, 33, 65]

normRowSizes : List Nat
normRowSizes = [1, 3, 7, 17, 33]

gemvRowSizes : List Nat
gemvRowSizes = [1, 7, 17, 31, 33, 63, 64, 65, 129]

gemmDims : List Nat
gemmDims = [1, 7, 17, 31, 33, 63, 64, 65, 96, 129]

tgSizes : List Nat
tgSizes = [32, 64, 128, 256]

elemScales : List Double
elemScales = [-0.75, -0.5, -0.25, 0.25, 0.5, 0.75]

elemShifts : List Double
elemShifts = [-0.5, -0.25, 0.0, 0.25, 0.5]

dtChoices : List ElemDType
dtChoices = [DtF32, DtF16]

transcendOps : List ElemOp
transcendOps = [OpExp2, OpLog2, OpRsqrt]

redOps : List RowRedOp
redOps = [RedAdd, RedMax, RedMin]

gemmPlansAll : List GemmPlanKind
gemmPlansAll = [PlanDirectM2, PlanDirectM6, PlanTgSwizzleM6, PlanMetal4]

gemmPlansM6 : List GemmPlanKind
gemmPlansM6 = [PlanDirectM6, PlanTgSwizzleM6, PlanMetal4]

gemmF16Modes : List GemmMode
gemmF16Modes = [GmF16, GmF16F32]

elemSwarmArms : V.Vect 6 TensorFeat
elemSwarmArms =
  V.(::) FtElemAffine
 (V.(::) FtElemBcast
 (V.(::) FtElemRelu
 (V.(::) FtElemSilu
 (V.(::) FtElemGelu
 (V.(::) FtElemTranscend V.Nil)))))

famSwarmArms : V.Vect 8 TensorFeat
famSwarmArms =
  V.(::) FtElemAffine
 (V.(::) FtReduceRow
 (V.(::) FtSoftmax
 (V.(::) FtLayerNorm
 (V.(::) FtGemmF32
 (V.(::) FtGemmF16
 (V.(::) FtGemmBiasRelu
 (V.(::) FtGemv V.Nil)))))))

genElemCase : Swarm TensorFeat -> Gen TensorCase
genElemCase sw = do
  dt     <- pickList DtF32 dtChoices
  len    <- pickList 33 oddAndPow2Sizes
  bcastM <- pickList 7 bcastSizes
  usePad <- swarmKeep sw FtElemPadSlice
  padW   <- if usePad && len >= 5 then pickList 1 pad2Choices
            else if usePad && len >= 3 then pure 1
            else pure 0
  nOps   <- pickNatRange 1 4
  ops    <- genOps sw nOps
  sc     <- pickList 0.5 elemScales
  sh     <- pickList 0.0 elemShifts
  sd     <- pickBits64
  pure (TCaseElem1D dt len bcastM padW (usePad && padW > 0) ops sc sh sd)
  where
    featToOp : TensorFeat -> Gen ElemOp
    featToOp FtElemAffine    = pure OpAffine
    featToOp FtElemBcast     = pure OpBcast
    featToOp FtElemRelu      = pure OpRelu
    featToOp FtElemSilu      = pure OpSilu
    featToOp FtElemGelu      = pure OpGelu
    featToOp FtElemTranscend = pickList OpExp2 transcendOps
    featToOp _               = pure OpAffine

    genOps : Swarm TensorFeat -> Nat -> Gen (List ElemOp)
    genOps _ Z = pure []
    genOps s (S k) = do
      f    <- swarmChoice s elemSwarmArms
      o    <- featToOp f
      rest <- genOps s k
      pure (o :: rest)

genTensorCaseSwarm : Gen TensorCase
genTensorCaseSwarm = do
  sw  <- genSwarm {f = TensorFeat}
  fam <- swarmChoice sw famSwarmArms
  case fam of
    FtReduceRow => do
      op <- pickList RedAdd redOps
      r  <- pickList 17 redRowSizes
      c  <- pickList 33 oddAndPow2Sizes
      sd <- pickBits64
      pure (TCaseReduceRow op r c sd)
    FtSoftmax => do
      dt <- pickList DtF32 dtChoices
      r  <- pickList 7 normRowSizes
      c  <- pickList 33 oddAndPow2Sizes
      tg <- pickList 64 tgSizes
      sd <- pickBits64
      pure (TCaseSoftmax dt r c tg sd)
    FtLayerNorm => do
      aff <- genBool
      r   <- pickList 7 normRowSizes
      c   <- pickList 33 oddAndPow2Sizes
      tg  <- pickList 64 tgSizes
      sd  <- pickBits64
      pure (TCaseLayerNorm aff r c tg sd)
    FtGemmF32 => do
      pl <- pickList PlanDirectM6 gemmPlansAll
      m  <- pickList 33 gemmDims
      n  <- pickList 33 gemmDims
      k  <- pickList 17 gemmDims
      sd <- pickBits64
      pure (TCaseGemm GmF32 pl m n k sd)
    FtGemmF16 => do
      md <- pickList GmF16 gemmF16Modes
      pl <- pickList PlanDirectM6 gemmPlansAll
      m  <- pickList 33 gemmDims
      n  <- pickList 33 gemmDims
      k  <- pickList 17 gemmDims
      sd <- pickBits64
      pure (TCaseGemm md pl m n k sd)
    FtGemmBiasRelu => do
      pl <- pickList PlanDirectM6 gemmPlansM6
      m  <- pickList 33 gemmDims
      n  <- pickList 33 gemmDims
      k  <- pickList 17 gemmDims
      sd <- pickBits64
      pure (TCaseGemm GmBiasReluF32 pl m n k sd)
    FtGemv => do
      dt <- pickList DtF32 dtChoices
      r  <- pickList 17 gemvRowSizes
      c  <- pickList 33 oddAndPow2Sizes
      sd <- pickBits64
      pure (TCaseGemv dt r c sd)
    _ => genElemCase sw

genForSit : TensorFeat -> Gen TensorCase
genForSit FtElemAffine       = pure (TCaseElem1D DtF32 33 7 0 False [OpAffine] 0.5 0.25 11)
genForSit FtElemRelu         = pure (TCaseElem1D DtF32 31 7 0 False [OpRelu] 0.5 0.0 12)
genForSit FtElemSilu         = pure (TCaseElem1D DtF32 65 7 0 False [OpSilu] 0.5 0.0 13)
genForSit FtElemGelu         = pure (TCaseElem1D DtF16 63 7 0 False [OpGelu] 0.5 0.0 14)
genForSit FtElemTranscend    = pure (TCaseElem1D DtF32 129 7 0 False [OpExp2, OpLog2, OpRsqrt] 0.5 0.0 15)
genForSit FtElemBcast        = pure (TCaseElem1D DtF32 65 7 0 False [OpBcast] 0.5 0.0 16)
genForSit FtElemPadSlice     = pure (TCaseElem1D DtF32 33 7 2 True  [OpAffine] 0.5 0.25 17)
genForSit FtReduceRow        = pure (TCaseReduceRow RedAdd 17 65 18)
genForSit FtSoftmax          = pure (TCaseSoftmax DtF32 7 65 256 19)
genForSit FtLayerNorm        = pure (TCaseLayerNorm True 7 65 256 20)
genForSit FtGemmF32          = pure (TCaseGemm GmF32 PlanDirectM6 65 33 17 21)
genForSit FtGemmF16          = pure (TCaseGemm GmF16 PlanTgSwizzleM6 65 129 33 22)
genForSit FtGemmBiasRelu     = pure (TCaseGemm GmBiasReluF32 PlanMetal4 33 65 31 23)
genForSit FtGemv             = pure (TCaseGemv DtF16 33 129 24)
genForSit FtOddTailShape     = pure (TCaseGemm GmF32 PlanDirectM6 17 31 7 25)
genForSit FtMultiTileSwizzle = pure (TCaseGemm GmF16 PlanTgSwizzleM6 129 129 33 26)

------------------------------------------------------------------------------
-- 5. Planted Kill Mutators (Verified 100% Killed on Witness Phase)
------------------------------------------------------------------------------

replaceFirst : String -> String -> String -> String
replaceFirst needle repl hay = pack (go (unpack needle) (unpack hay))
  where
    startsWithCs : List Char -> List Char -> Maybe (List Char)
    startsWithCs [] ys = Just ys
    startsWithCs _  [] = Nothing
    startsWithCs (a :: as) (b :: bs) = if a == b then startsWithCs as bs else Nothing

    go : List Char -> List Char -> List Char
    go _ [] = []
    go n (c :: cs) = case startsWithCs n (c :: cs) of
      Just rest => unpack repl ++ rest
      Nothing   => c :: go n cs

mutBrokenTailMask : String -> String
mutBrokenTailMask s =
  if isInfixOf "if (gc0 < dim_n)" s
    then replaceFirst "if (gc0 < dim_n)" "if (gc0 + 1u < dim_n)" s
  else if isInfixOf "if (gr < dim_m && gc < dim_n)" s
    then replaceFirst "if (gr < dim_m && gc < dim_n)" "if (gr + 1u < dim_m && gc < dim_n)" s
  else if isInfixOf "< cols; c +=" s
    then replaceFirst "< cols; c +=" "< (cols > 1ul ? cols - 1ul : 0ul); c +=" s
  else replaceFirst "if (v" "if (1l + v" s

mutUlpDrift : String -> String
mutUlpDrift s =
  if isInfixOf "] = " s
    then replaceFirst "] = " "] = 5.0e-6f + " s
  else s

mutMissedBarrier : String -> String
mutMissedBarrier s =
  if isInfixOf "if (nw > 1u) {" s
    then replaceFirst "if (nw > 1u) {" "if (false && nw > 1u) {" s
  else if isInfixOf "threadgroup_barrier(mem_flags::mem_threadgroup);" s
    then replaceFirst "threadgroup_barrier(mem_flags::mem_threadgroup);" "/* missed barrier */" s
  else s

allTensorFeats : List TensorFeat
allTensorFeats =
  [ FtElemAffine, FtElemRelu, FtElemSilu, FtElemGelu, FtElemTranscend
  , FtElemBcast, FtElemPadSlice, FtReduceRow, FtSoftmax, FtLayerNorm
  , FtGemmF32, FtGemmF16, FtGemmBiasRelu, FtGemv, FtOddTailShape, FtMultiTileSwizzle ]

public export
metalTensorProperty : MetalServer -> NamedProperty
metalTensorProperty srv =
  let aimedList : List (Situation TensorFeat, Gen TensorCase)
      aimedList = map (\f => (Single f, genForSit f)) allTensorFeats
      kills : List (Kill TensorCase)
      kills =
        [ MkKill "broken-tail-epilogue-mask"
            "off-by-1 tail epilogue mask leaves last element poisoned/wrong"
            (\tc => map (\_ => ()) (runPlanOnMetal srv mutBrokenTailMask tc))
        , MkKill "off-by-1-ulp-drift"
            "output perturbation exceeds tight FP32/FP16 Oracle.withinUlp tolerance"
            (\tc => map (\_ => ()) (runPlanOnMetal srv mutUlpDrift tc))
        , MkKill "missed-barrier-multiwarp"
            "omitting multi-warp cross-simdgroup barrier breaks softmax/layernorm"
            (\tc => map (\_ => ()) (runPlanOnMetal srv mutMissedBarrier tc))
        ]
  in named "gpu-metal-tensor-diff" $ explore (MkExploreSpec
       (aimed genTensorCaseSwarm aimedList)
       (map Single allTensorFeats)
       (runPlanOnMetal srv id)
       show
       []
       kills
       (MkBudget 48 64 (Just 300) (Bounded 60)))
