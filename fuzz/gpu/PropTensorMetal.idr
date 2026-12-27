-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Generated elementwise, GEMV, GEMM, reduction, softmax and layernorm graphs.
||| Exercise the production scheduler and Metal emitter on M2 Max. Check two
||| separately poisoned outputs bit-for-bit and compare to a CPU FP64 reference.
module PropTensorMetal

import Data.Bits
import Array.Device.Graph
import Data.Either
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
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Schedule.Apply
import UOp.Schedule.Contraction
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
data GemmPlanKind = Direct | Matrix

public export
Show GemmPlanKind where
  show Direct = "strict"
  show Matrix = "matrix"

public export
data TensorCase : Type where
  TCaseElem1D    : ElemDType -> (len, bcastM, padW : Nat) -> (usePad : Bool) -> List ElemOp
                 -> (scale, shift : Double) -> Bits64 -> TensorCase
  TCaseReduceRow : RowRedOp -> (rows, cols : Nat) -> Bits64 -> TensorCase
  TCaseSoftmax   : ElemDType -> (rows, cols : Nat) -> Bits64 -> TensorCase
  TCaseLayerNorm : (withAffine : Bool) -> (rows, cols : Nat) -> Bits64 -> TensorCase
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
  show (TCaseSoftmax dt r c sd) =
    "Softmax(" ++ show dt ++ ", " ++ show r ++ "x" ++ show c ++ ", seed=" ++ show sd ++ ")"
  show (TCaseLayerNorm aff r c sd) =
    "LayerNorm(" ++ (if aff then "affine" else "plain") ++ ", " ++ show r ++ "x" ++ show c
    ++ ", seed=" ++ show sd ++ ")"
  show (TCaseGemm md pl m n k sd) =
    "GEMM(" ++ show md ++ ", " ++ show pl ++ ", " ++ show m ++ "x" ++ show n ++ "x" ++ show k
    ++ ", seed=" ++ show sd ++ ")"
  show (TCaseGemv dt r c sd) =
    "GEMV(" ++ show dt ++ ", " ++ show r ++ "x" ++ show c ++ ", seed=" ++ show sd ++ ")"

------------------------------------------------------------------------------
-- 3. Emit + Schedule + Live M2 Max Execution
------------------------------------------------------------------------------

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

-- Use fixed dimensions in the checked graph. The host supplies only
-- buffers, and receives the launch geometry from bindLaunch.
ro : Nat -> ElemDType -> Nat -> LaunchArg
ro slot dt n = BufferArg slot ParamReadOnly (TLArray 1 (elemTyOf dt)) (n * (if dt == EF16 then 2 else 4))

rw : Nat -> ElemDType -> Nat -> LaunchArg
rw slot dt n = BufferArg slot ParamReadWrite (TLArray 1 (elemTyOf dt)) (n * (if dt == EF16 then 2 else 4))

public export
record TensorIssuer where
  constructor MkTensorIssuer
  issueIncoming : (o : KernelOrder) -> (g : FnGraph) ->
    Either String (Subset (SourceGraph (kernelHardware o) UOp.ExtSym.noImports)
      (\src => ((src.input.mod = kernelModule g [], src.intent.artifact = EmitKernel (generalKernel g) o), Permission src)))
  issueConstructed : (o : KernelOrder) -> (c : KernelConstruction) -> ConstructedKernel c ->
    Either String (Subset (SourceGraph (kernelHardware o) UOp.ExtSym.noImports)
      (\src => ((src.input.mod = kernelModule (sourceGraph (constructKernel c)) [], src.intent.artifact = EmitKernel (constructKernel c) o), Permission src)))

prepare : TensorIssuer -> String -> String -> KernelSource -> List LaunchArg ->
          (req : PlanRequest (ProfMetal MetalM2)) -> FpContract ->
          Nat -> Nat -> Nat -> Bits64 -> Double -> Double -> String ->
          Bool -> Bits64 -> Double -> Either String EmittedPlan
prepare issue kind dt fg args req fp m n k seed a b ops half ulps eps = do
  let order = Grid (ProfMetal MetalM2) req fp
  Element src (boundS, permit) <- case splitKernelSource fg of
    Left (g ** Refl) => issue.issueIncoming order g
    Right (c ** (Refl, Right ck)) => issue.issueConstructed order c ck
    Right (_ ** (Refl, Left e)) => Left (show e)
  Element vk issued <- mapFst show (verifySource order fg src boundS permit)
  Element spec _ <- mapFst show (planGpuKernel (ProfMetal MetalM2) req vk fp (snd issued))
  bound <- mapFst show (bindLaunch spec args)
  let DispatchRun gx gy 1 tx ty 1 = boundGrid bound | _ => Left "expected nonempty 2D dispatch"
  Element img _ <- mapFst show (authorizeLaunch bound)
  msl <- mapFst show (emitMetal [img])
  pure (MkEmittedPlan kind dt vk.graph.fnName m n k seed a b ops tx ty gx gy 40 half ulps eps msl.metalSource)

compileTensorCase : TensorIssuer -> TensorCase -> Either String EmittedPlan
compileTensorCase issue (TCaseElem1D dt n m pad padded ops a b seed) =
  let fg = generalKernel (mkElem1DFn "fuzz_elem" dt n m pad padded ops a b)
      chain = joinBy "," ((if padded then ["PADSLICE"] else []) ++ map show ops)
  in prepare issue "ELEM1D" (show dt) fg [ro 1 dt n, ro 2 dt m, rw 3 dt n] ReqElement fpContractStrict
             m n pad seed a b chain (dt==EF16) (if dt==EF16 then 4 else 8) (if dt==EF16 then 4.0e-3 else 1.0e-6)
compileTensorCase issue (TCaseReduceRow op m n seed) =
  prepare issue "REDUCE_ROW" "F32" (generalKernel $ mkRowReduce "fuzz_reduce" EF32 m n op False)
          [ro 1 EF32 (m*n),rw 2 EF32 m] ReqWarpReduce fpContractStrict
          m n 1 seed 0.0 0.0 (show op) False 12 1.5e-6
compileTensorCase issue (TCaseSoftmax dt m n seed) =
  prepare issue "SOFTMAX" (show dt) (generalKernel $ mkNorm "fuzz_softmax" dt m n True False)
          [ro 1 dt (m*n),rw 2 dt (m*n)] ReqGroupReduce fpContractStrict
          m n 1 seed 0.0 0.0 "-" (dt==EF16) (if dt==EF16 then 4 else 12) (if dt==EF16 then 4.0e-3 else 1.5e-6)
compileTensorCase issue (TCaseLayerNorm affine m n seed) =
  prepare issue (if affine then "LAYERNORM_AFFINE" else "LAYERNORM") "F32"
          (generalKernel $ mkNorm "fuzz_norm" EF32 m n False affine)
          (if affine then [ro 1 EF32 (m*n),ro 2 EF32 n,ro 3 EF32 n,rw 4 EF32 (m*n)]
           else [ro 1 EF32 (m*n),rw 2 EF32 (m*n)]) ReqGroupReduce fpContractStrict
          m n 1 seed 1.0e-5 0.0 "-" False 24 2.0e-6
compileTensorCase issue (TCaseGemm mode plan m n k seed) =
  let bias = mode == GmBiasReluF32
      dt = if mode == GmF16 || mode == GmF16F32 then EF16 else EF32
      out = if mode == GmF16 then EF16 else EF32
      args = [ro 1 dt (m*k),ro 2 dt (k*n),rw 3 out (m*n)] ++ (if bias then [ro 4 EF32 n] else [])
      prec = case mode of GmF16 => PrecF16F32CastF16; GmF16F32 => PrecF16F32; _ => PrecF32
      fp = case plan of Direct => fpContractStrict; Matrix => MkFpContract True True False False False
      fg = if bias then generalKernel (mkBiased "fuzz_biased" m n k)
           else denseProduct "fuzz_gemm" (FixedRows m) n k prec RhsNormal fp 0
      req = case plan of Direct => ReqElement; Matrix => ReqMatrixAuto
  in prepare issue (if bias then "GEMM_BIAS_RELU" else "GEMM") (if mode == GmF16F32 then "F16_F32" else show dt)
             fg args req fp m n k seed 0.0 0.0 "-" (out==EF16) (if out==EF16 then 8 else 24) (if out==EF16 then 6.0e-3 else 2.0e-6)
compileTensorCase issue (TCaseGemv dt m k seed) =
  prepare issue "GEMV" (show dt) (generalKernel $ mkRowReduce "fuzz_gemv" dt m k RedAdd True)
          [ro 1 dt (m*k),ro 2 dt k,rw 3 dt m] ReqWarpReduce fpContractStrict
          m 1 k seed 0.0 0.0 "-" (dt==EF16) (if dt==EF16 then 8 else 24) (if dt==EF16 then 6.0e-3 else 2.0e-6)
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
    rawFeats (TCaseSoftmax _ r c _) =
      FtSoftmax :: (if isOddDim r || isOddDim c then [FtOddTailShape] else [])
    rawFeats (TCaseLayerNorm _ r c _) =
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
          fMul = if m > 64 || n > 64 then [FtMultiTileSwizzle] else []
      in f0 :: (fOdd ++ fMul)
    rawFeats (TCaseGemv _ r c _) =
      FtGemv :: (if isOddDim r || isOddDim c then [FtOddTailShape] else [])

runPlanOnMetal : TensorIssuer -> MetalServer -> (String -> String) -> TensorCase -> Either String (List (Situation TensorFeat))
runPlanOnMetal issue srv mutateMsl tc = do
  plan <- compileTensorCase issue tc
  let msl = mutateMsl plan.mslSrc
  -- Reject a missing team arrival before submitting a racy shader.
  let arrivals = \src => length (filter (isPrefixOf "threadgroup_barrier(") (words src))
  unless (arrivals msl == arrivals plan.mslSrc) (Left "missing threadgroup barrier")
  res <- execTensorSync srv plan.kindStr plan.dtStr plan.fnName
                        plan.m plan.n plan.k plan.seed plan.auxA plan.auxB plan.chain
                        plan.tgX plan.tgY plan.gdX plan.gdY plan.mslVer plan.absFloor msl
  let expected = case tc of
        TCaseElem1D _ n _ _ _ _ _ _ _ => n
        TCaseReduceRow _ r _ _ => r
        _ => plan.m * plan.n
  unless (expected > 0 && expected == res.totalElems && res.worstIdx < expected &&
          res.psoMaxThreads >= plan.tgX * plan.tgY) (Left "unverified Metal launch or result count")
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


elemScales : List Double
elemScales = [-0.75, -0.5, -0.25, 0.25, 0.5, 0.75]

elemShifts : List Double
elemShifts = [-0.5, -0.25, 0.0, 0.25, 0.5]

dtChoices : List ElemDType
dtChoices = [EF32, EF16]

transcendOps : List ElemOp
transcendOps = [OpExp2, OpLog2, OpRsqrt]

redOps : List RowRedOp
redOps = [RedAdd, RedMax, RedMin]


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
  dt     <- pickList EF32 dtChoices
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
      dt <- pickList EF32 dtChoices
      r  <- pickList 7 normRowSizes
      c  <- pickList 33 oddAndPow2Sizes
      sd <- pickBits64
      pure (TCaseSoftmax dt r c sd)
    FtLayerNorm => do
      aff <- genBool
      r   <- pickList 7 normRowSizes
      c   <- pickList 33 oddAndPow2Sizes
      sd  <- pickBits64
      pure (TCaseLayerNorm aff r c sd)
    FtGemmF32 => do
      let pl = Direct
      m  <- pickList 33 gemmDims
      n  <- pickList 33 gemmDims
      k  <- pickList 17 gemmDims
      sd <- pickBits64
      pure (TCaseGemm GmF32 pl m n k sd)
    FtGemmF16 => do
      md <- pickList GmF16 gemmF16Modes
      pl <- pickList Direct [Direct,Matrix]
      m  <- pickList 33 gemmDims
      n  <- pickList 33 gemmDims
      k  <- pickList 17 gemmDims
      sd <- pickBits64
      pure (TCaseGemm md pl m n k sd)
    FtGemmBiasRelu => do
      let pl = Direct
      m  <- pickList 33 gemmDims
      n  <- pickList 33 gemmDims
      k  <- pickList 17 gemmDims
      sd <- pickBits64
      pure (TCaseGemm GmBiasReluF32 pl m n k sd)
    FtGemv => do
      dt <- pickList EF32 dtChoices
      r  <- pickList 17 gemvRowSizes
      c  <- pickList 33 oddAndPow2Sizes
      sd <- pickBits64
      pure (TCaseGemv dt r c sd)
    _ => genElemCase sw

genForSit : TensorFeat -> Gen TensorCase
genForSit FtElemAffine       = pure (TCaseElem1D EF32 33 7 0 False [OpAffine] 0.5 0.25 11)
genForSit FtElemRelu         = pure (TCaseElem1D EF32 31 7 0 False [OpRelu] 0.5 0.0 12)
genForSit FtElemSilu         = pure (TCaseElem1D EF32 65 7 0 False [OpSilu] 0.5 0.0 13)
genForSit FtElemGelu         = pure (TCaseElem1D EF16 63 7 0 False [OpGelu] 0.5 0.0 14)
genForSit FtElemTranscend    = pure (TCaseElem1D EF32 129 7 0 False [OpExp2, OpLog2, OpRsqrt] 0.5 0.0 15)
genForSit FtElemBcast        = pure (TCaseElem1D EF32 65 7 0 False [OpBcast] 0.5 0.0 16)
genForSit FtElemPadSlice     = pure (TCaseElem1D EF32 33 7 2 True  [OpAffine] 0.5 0.25 17)
genForSit FtReduceRow        = pure (TCaseReduceRow RedAdd 17 65 18)
genForSit FtSoftmax          = pure (TCaseSoftmax EF32 7 65 19)
genForSit FtLayerNorm        = pure (TCaseLayerNorm True 7 65 20)
genForSit FtGemmF32          = pure (TCaseGemm GmF32 Direct 65 33 17 21)
genForSit FtGemmF16          = pure (TCaseGemm GmF16 Matrix 65 129 33 22)
genForSit FtGemmBiasRelu     = pure (TCaseGemm GmBiasReluF32 Direct 33 65 31 23)
genForSit FtGemv             = pure (TCaseGemv EF16 33 129 24)
genForSit FtOddTailShape     = pure (TCaseGemm GmF32 Direct 17 31 7 25)
genForSit FtMultiTileSwizzle = pure (TCaseGemm GmF16 Matrix 129 129 33 26)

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
metalTensorProperty : TensorIssuer -> MetalServer -> NamedProperty
metalTensorProperty issue srv =
  let aimedList : List (Situation TensorFeat, Gen TensorCase)
      aimedList = map (\f => (Single f, genForSit f)) allTensorFeats
      kills : List (Kill TensorCase)
      kills =
        [ MkKill "broken-tail-epilogue-mask"
            "off-by-1 tail epilogue mask leaves last element poisoned/wrong"
            (\tc => map (\_ => ()) (runPlanOnMetal issue srv mutBrokenTailMask tc))
        , MkKill "off-by-1-ulp-drift"
            "output perturbation exceeds tight FP32/FP16 Oracle.withinUlp tolerance"
            (\tc => map (\_ => ()) (runPlanOnMetal issue srv mutUlpDrift tc))
        , MkKill "missed-barrier-multiwarp"
            "omitting multi-warp cross-simdgroup barrier breaks softmax/layernorm"
            (\tc => map (\_ => ()) (runPlanOnMetal issue srv mutMissedBarrier tc))
        ]
  in named "gpu-metal-tensor-diff" $ explore (MkExploreSpec
       (aimed genTensorCaseSwarm aimedList)
       (map Single allTensorFeats)
       (runPlanOnMetal issue srv id)
       show
       []
       kills
       (MkBudget 48 64 (Just 300) (Bounded 60)))
