-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Generated elementwise, GEMV, GEMM, reduction, softmax and layernorm graphs
||| exercising the production scheduler and Metal emitter on a Metal GPU.
module PropTensorMetal

import Array.Device.Graph
import Data.Bits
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
import UOp.Op
import UOp.Schedule.Apply
import UOp.Schedule.Contraction
import UOp.Schedule.Legality
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types

%default total

data TensorTag : Type where

public export
TensorFeat : Type
TensorFeat = Tag TensorTag 16

public export
Show (Tag TensorTag 16) where
  show (MkTag i) = index i
    [ "elem-affine", "elem-relu", "elem-silu", "elem-gelu", "elem-exp2/log2/rsqrt"
    , "elem-broadcast", "elem-pad-slice", "reduce-row", "row-softmax", "row-layernorm"
    , "gemm-f32", "gemm-f16", "gemm-bias-relu", "gemv", "odd-tail-shape", "multi-tile-or-swizzle" ]

ftElemAffine, ftElemRelu, ftElemSilu, ftElemGelu, ftElemTranscend, ftElemBcast,
  ftElemPadSlice, ftReduceRow, ftSoftmax, ftLayerNorm, ftGemmF32, ftGemmF16,
  ftGemmBiasRelu, ftGemv, ftOddTailShape, ftMultiTileSwizzle : TensorFeat
ftElemAffine = MkTag 0; ftElemRelu = MkTag 1; ftElemSilu = MkTag 2; ftElemGelu = MkTag 3
ftElemTranscend = MkTag 4; ftElemBcast = MkTag 5; ftElemPadSlice = MkTag 6; ftReduceRow = MkTag 7
ftSoftmax = MkTag 8; ftLayerNorm = MkTag 9; ftGemmF32 = MkTag 10; ftGemmF16 = MkTag 11
ftGemmBiasRelu = MkTag 12; ftGemv = MkTag 13; ftOddTailShape = MkTag 14; ftMultiTileSwizzle = MkTag 15

public export
data GemmPlanKind = Direct | Matrix

public export
Show GemmPlanKind where
  show Direct = "strict"
  show Matrix = "matrix"

public export
data TensorCase : Type where
  TCaseElem1D    : ElemDType -> (len, bcastM, padW : Nat) -> (usePad : Bool) -> List ElemOp -> (scale, shift : Double) -> Bits64 -> TensorCase
  TCaseReduceRow : RowRedOp -> (rows, cols : Nat) -> Bits64 -> TensorCase
  TCaseSoftmax   : ElemDType -> (rows, cols : Nat) -> Bits64 -> TensorCase
  TCaseLayerNorm : (withAffine : Bool) -> (rows, cols : Nat) -> Bits64 -> TensorCase
  TCaseGemm      : GemmMode -> GemmPlanKind -> (m, n, k : Nat) -> Bits64 -> TensorCase
  TCaseGemv      : ElemDType -> (rows, cols : Nat) -> Bits64 -> TensorCase

public export
Show TensorCase where
  show (TCaseElem1D dt n m pw pad ops a b sd) =
    "Elem1D(" ++ show dt ++ ", N=" ++ show n ++ ", bcastM=" ++ show m ++ (if pad then ", pad=" ++ show pw else "")
    ++ ", ops=[" ++ joinBy "," (map show ops) ++ "], a=" ++ show a ++ ", b=" ++ show b ++ ", seed=" ++ show sd ++ ")"
  show (TCaseReduceRow op r c sd) = "ReduceRow(" ++ show op ++ ", " ++ show r ++ "x" ++ show c ++ ", seed=" ++ show sd ++ ")"
  show (TCaseSoftmax dt r c sd) = "Softmax(" ++ show dt ++ ", " ++ show r ++ "x" ++ show c ++ ", seed=" ++ show sd ++ ")"
  show (TCaseLayerNorm aff r c sd) = "LayerNorm(" ++ (if aff then "affine" else "plain") ++ ", " ++ show r ++ "x" ++ show c ++ ", seed=" ++ show sd ++ ")"
  show (TCaseGemm md pl m n k sd) = "GEMM(" ++ show md ++ ", " ++ show pl ++ ", " ++ show m ++ "x" ++ show n ++ "x" ++ show k ++ ", seed=" ++ show sd ++ ")"
  show (TCaseGemv dt r c sd) = "GEMV(" ++ show dt ++ ", " ++ show r ++ "x" ++ show c ++ ", seed=" ++ show sd ++ ")"

record EmittedPlan where
  constructor MkEmittedPlan
  kindStr, dtStr, fnName : String
  m, n, k : Nat
  seed : Bits64
  auxA, auxB : Double
  chain : String
  tgX, tgY, gdX, gdY, mslVer : Nat
  isF16Out : Bool
  ulpTol : Bits64
  absFloor : Double
  mslSrc : String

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
compileTensorCase issue tc =
  let tol = \out => (out == EF16, if out == EF16 then 8 else 24, if out == EF16 then 6.0e-3 else 2.0e-6)
  in case tc of
    TCaseElem1D dt n m pad padded ops a b seed =>
      prepare issue "ELEM1D" (show dt) (generalKernel (mkElem1DFn "fuzz_elem" dt n m pad padded ops a b))
              [ro 1 dt n, ro 2 dt m, rw 3 dt n] ReqElement fpContractStrict
              m n pad seed a b (joinBy "," ((if padded then ["PADSLICE"] else []) ++ map show ops))
              (dt == EF16) (if dt == EF16 then 4 else 8) (if dt == EF16 then 4.0e-3 else 1.0e-6)
    TCaseReduceRow op m n seed =>
      prepare issue "REDUCE_ROW" "F32" (generalKernel $ mkRowReduce "fuzz_reduce" EF32 m n op False)
              [ro 1 EF32 (m * n), rw 2 EF32 m] ReqWarpReduce fpContractStrict m n 1 seed 0.0 0.0 (show op) False 12 1.5e-6
    TCaseSoftmax dt m n seed =>
      let (hf, u, fl) = (dt == EF16, if dt == EF16 then 4 else 12, if dt == EF16 then 4.0e-3 else 1.5e-6)
      in prepare issue "SOFTMAX" (show dt) (generalKernel $ mkNorm "fuzz_softmax" dt m n True False)
                 [ro 1 dt (m * n), rw 2 dt (m * n)] ReqGroupReduce fpContractStrict m n 1 seed 0.0 0.0 "-" hf u fl
    TCaseLayerNorm affine m n seed =>
      prepare issue (if affine then "LAYERNORM_AFFINE" else "LAYERNORM") "F32"
              (generalKernel $ mkNorm "fuzz_norm" EF32 m n False affine)
              (if affine then [ro 1 EF32 (m * n), ro 2 EF32 n, ro 3 EF32 n, rw 4 EF32 (m * n)]
               else [ro 1 EF32 (m * n), rw 2 EF32 (m * n)]) ReqGroupReduce fpContractStrict m n 1 seed 1.0e-5 0.0 "-" False 24 2.0e-6
    TCaseGemm mode plan m n k seed =>
      let bias = mode == GmBiasReluF32
          dt = if mode == GmF16 || mode == GmF16F32 then EF16 else EF32
          out = if mode == GmF16 then EF16 else EF32
          (hf, u, fl) = tol out
          args = [ro 1 dt (m * k), ro 2 dt (k * n), rw 3 out (m * n)] ++ (if bias then [ro 4 EF32 n] else [])
          prec = case mode of GmF16 => PrecF16F32CastF16; GmF16F32 => PrecF16F32; _ => PrecF32
          fp = case plan of Direct => fpContractStrict; Matrix => MkFpContract True True False False False
          fg = if bias then generalKernel (mkBiased "fuzz_biased" m n k)
               else denseProduct "fuzz_gemm" (FixedRows m) n k prec RhsNormal fp 0
          req = case (plan, productClaim fg) of
                  (Matrix, Just (Right (d, _, _, _))) =>
                    ReqMatrixFixed (withExactSharedBytes (ProfMetal MetalM2) d
                      (MkContractionSchedule 64 64 32 2 2 128 1 False False 0 1 False False 0 1 1 TileSimdgroupMma 0))
                  _ => ReqElement
      in prepare issue (if bias then "GEMM_BIAS_RELU" else "GEMM") (if mode == GmF16F32 then "F16_F32" else show dt)
                 fg args req fp m n k seed 0.0 0.0 "-" hf u fl
    TCaseGemv dt m k seed =>
      let (hf, u, fl) = tol dt
      in prepare issue "GEMV" (show dt) (generalKernel $ mkRowReduce "fuzz_gemv" dt m k RedAdd True)
                 [ro 1 dt (m * k), ro 2 dt k, rw 3 dt m] ReqWarpReduce fpContractStrict m 1 k seed 0.0 0.0 "-" hf u fl

isOddDim : Nat -> Bool
isOddDim n = mod n 2 == 1

situationsOf : TensorCase -> List (Situation TensorFeat)
situationsOf tc =
  let feats = rawFeats tc
      core = filter (\f => f /= ftOddTailShape && f /= ftMultiTileSwizzle && f /= ftElemPadSlice) feats
      addIf = \flag, mk => if any (== flag) feats then map mk core else []
  in map Single feats ++ addIf ftOddTailShape (`Pair` ftOddTailShape)
     ++ addIf ftMultiTileSwizzle (`Pair` ftMultiTileSwizzle) ++ addIf ftElemPadSlice (Pair ftElemPadSlice)
  where
    opFeat : ElemOp -> TensorFeat
    opFeat OpAffine = ftElemAffine; opFeat OpBcast = ftElemBcast; opFeat OpRelu = ftElemRelu
    opFeat OpSilu = ftElemSilu; opFeat OpGelu = ftElemGelu; opFeat _ = ftElemTranscend

    rawFeats : TensorCase -> List TensorFeat
    rawFeats (TCaseElem1D _ n _ _ pad ops _ _ _) =
      (if pad then [ftElemPadSlice] else []) ++ map opFeat ops ++ (if isOddDim n then [ftOddTailShape] else [])
    rawFeats (TCaseReduceRow _ r c _) = ftReduceRow :: (if isOddDim r || isOddDim c then [ftOddTailShape] else [])
    rawFeats (TCaseSoftmax _ r c _) = ftSoftmax :: (if isOddDim r || isOddDim c then [ftOddTailShape] else [])
    rawFeats (TCaseLayerNorm _ r c _) = ftLayerNorm :: (if isOddDim r || isOddDim c then [ftOddTailShape] else [])
    rawFeats (TCaseGemm md _ m n k _) =
      let f0 = case md of GmF32 => ftGemmF32; GmF16 => ftGemmF16; GmF16F32 => ftGemmF16; GmBiasReluF32 => ftGemmBiasRelu
      in f0 :: (if isOddDim m || isOddDim n || isOddDim k then [ftOddTailShape] else [])
            ++ (if m > 64 || n > 64 then [ftMultiTileSwizzle] else [])
    rawFeats (TCaseGemv _ r c _) = ftGemv :: (if isOddDim r || isOddDim c then [ftOddTailShape] else [])

runPlanOnMetal : TensorIssuer -> MetalServer -> (String -> String) -> TensorCase -> Either String (List (Situation TensorFeat))
runPlanOnMetal issue srv mutateMsl tc = do
  plan <- compileTensorCase issue tc
  let msl = mutateMsl plan.mslSrc
      arrivals = \src => length (filter (isPrefixOf "threadgroup_barrier(") (words src))
  unless (arrivals msl == arrivals plan.mslSrc) (Left "missing threadgroup barrier")
  res <- execTensorSync srv plan.kindStr plan.dtStr plan.fnName
                        plan.m plan.n plan.k plan.seed plan.auxA plan.auxB plan.chain
                        plan.tgX plan.tgY plan.gdX plan.gdY plan.mslVer plan.absFloor msl
  let expected = case tc of TCaseElem1D _ n _ _ _ _ _ _ _ => n; TCaseReduceRow _ r _ _ => r; _ => plan.m * plan.n
  unless (expected > 0 && expected == res.totalElems && res.worstIdx < expected &&
          res.psoMaxThreads >= plan.tgX * plan.tgY) (Left "unverified Metal launch or result count")
  judgeTensorRes (show tc) plan.isF16Out plan.ulpTol plan.absFloor res
  Right (situationsOf tc)

oddAndPow2Sizes : V.Vect 13 Nat
oddAndPow2Sizes = [1, 7, 17, 31, 33, 63, 64, 65, 127, 128, 129, 255, 257]

gemmDims : V.Vect 10 Nat
gemmDims = [1, 7, 17, 31, 33, 63, 64, 65, 96, 129]

genTensorCaseSwarm : Gen TensorCase
genTensorCaseSwarm = do
  sw <- genSwarm {f = TensorFeat}
  fam <- swarmChoice sw [ftElemAffine, ftReduceRow, ftSoftmax, ftLayerNorm, ftGemmF32, ftGemmF16, ftGemmBiasRelu, ftGemv]
  let dt = pickV [EF32, EF16]
  case finToNat fam.idx of
    7 => [| TCaseReduceRow (pickV [RedAdd, RedMax, RedMin]) (pickV [1, 7, 17, 31, 33, 65]) (pickV oddAndPow2Sizes) pickBits64 |]
    8 => [| TCaseSoftmax dt (pickV [1, 3, 7, 17, 33]) (pickV oddAndPow2Sizes) pickBits64 |]
    9 => [| TCaseLayerNorm genBool (pickV [1, 3, 7, 17, 33]) (pickV oddAndPow2Sizes) pickBits64 |]
    10 => [| TCaseGemm (pure GmF32) (pure Direct) (pickV gemmDims) (pickV gemmDims) (pickV gemmDims) pickBits64 |]
    11 => [| TCaseGemm (pickV [GmF16, GmF16F32]) (pickV [Direct, Matrix]) (pickV gemmDims) (pickV gemmDims) (pickV gemmDims) pickBits64 |]
    12 => [| TCaseGemm (pure GmBiasReluF32) (pure Direct) (pickV gemmDims) (pickV gemmDims) (pickV gemmDims) pickBits64 |]
    13 => [| TCaseGemv dt (pickV [1, 7, 17, 31, 33, 63, 64, 65, 129]) (pickV oddAndPow2Sizes) pickBits64 |]
    _ => do
      d <- dt
      len <- pickV oddAndPow2Sizes
      bcastM <- pickV [1, 3, 7, 16, 31]
      usePad <- swarmKeep sw ftElemPadSlice
      padW <- if usePad && len >= 5 then pickV [1, 2] else if usePad && len >= 3 then pure 1 else pure 0
      nOps <- pickNatRange 1 4
      ops <- genOps sw nOps
      sc <- pickV [-0.75, -0.5, -0.25, 0.25, 0.5, 0.75]
      sh <- pickV [-0.5, -0.25, 0.0, 0.25, 0.5]
      sd <- pickBits64
      pure (TCaseElem1D d len bcastM padW (usePad && padW > 0) ops sc sh sd)
  where
    genOps : Swarm TensorFeat -> Nat -> Gen (List ElemOp)
    genOps _ Z = pure []
    genOps s (S k) = do
      f <- swarmChoice s [ftElemAffine, ftElemBcast, ftElemRelu, ftElemSilu, ftElemGelu, ftElemTranscend]
      o <- case finToNat f.idx of
        0 => pure OpAffine; 5 => pure OpBcast; 1 => pure OpRelu; 2 => pure OpSilu; 3 => pure OpGelu
        _ => pickV [OpExp2, OpLog2, OpRsqrt]
      map (o ::) (genOps s k)

genForSit : TensorFeat -> Gen TensorCase
genForSit f = pure $ index f.idx
  [ TCaseElem1D EF32 33 7 0 False [OpAffine] 0.5 0.25 11
  , TCaseElem1D EF32 31 7 0 False [OpRelu] 0.5 0.0 12
  , TCaseElem1D EF32 65 7 0 False [OpSilu] 0.5 0.0 13
  , TCaseElem1D EF16 63 7 0 False [OpGelu] 0.5 0.0 14
  , TCaseElem1D EF32 129 7 0 False [OpExp2, OpLog2, OpRsqrt] 0.5 0.0 15
  , TCaseElem1D EF32 65 7 0 False [OpBcast] 0.5 0.0 16
  , TCaseElem1D EF32 33 7 2 True [OpAffine] 0.5 0.25 17
  , TCaseReduceRow RedAdd 17 65 18
  , TCaseSoftmax EF32 7 65 19
  , TCaseLayerNorm True 7 65 20
  , TCaseGemm GmF32 Direct 65 33 17 21
  , TCaseGemm GmF16 Matrix 65 129 33 22
  , TCaseGemm GmBiasReluF32 Direct 33 65 31 23
  , TCaseGemv EF16 33 129 24
  , TCaseGemm GmF32 Direct 17 31 7 25
  , TCaseGemm GmF16 Matrix 129 129 33 26 ]

mutFirst : List (String, String) -> String -> String
mutFirst [] s = s
mutFirst ((pat, rep) :: rest) s = if isInfixOf pat s then replaceFirstSub pat rep s else mutFirst rest s

public export
metalTensorProperty : TensorIssuer -> MetalServer -> NamedProperty
metalTensorProperty issue srv =
  let feats = allFiniteList TensorFeat
      mutTail = mutFirst
        [ ("if (gc0 < dim_n)", "if (gc0 + 1u < dim_n)")
        , ("if (gr < dim_m && gc < dim_n)", "if (gr + 1u < dim_m && gc < dim_n)")
        , ("< cols; c +=", "< (cols > 1ul ? cols - 1ul : 0ul); c +=")
        , ("if (v", "if (1l + v") ]
      mutBarrier = mutFirst
        [ ("if (nw > 1u) {", "if (false && nw > 1u) {")
        , ("threadgroup_barrier(mem_flags::mem_threadgroup);", "/* missed barrier */") ]
      kills =
        [ MkKill "broken-tail-epilogue-mask" "off-by-1 tail epilogue mask leaves last element poisoned/wrong"
            (\tc => map (const ()) (runPlanOnMetal issue srv mutTail tc))
        , MkKill "off-by-1-ulp-drift" "output perturbation exceeds tight FP32/FP16 Oracle.withinUlp tolerance"
            (\tc => map (const ()) (runPlanOnMetal issue srv (mutFirst [("] = ", "] = 5.0e-6f + ")]) tc))
        , MkKill "missed-barrier-multiwarp" "omitting multi-warp cross-simdgroup barrier breaks softmax/layernorm"
            (\tc => map (const ()) (runPlanOnMetal issue srv mutBarrier tc)) ]
  in named "gpu-metal-tensor-diff" $ explore $ MkExploreSpec
       (aimed genTensorCaseSwarm (map (\f => (Single f, genForSit f)) feats))
       (map Single feats) (runPlanOnMetal issue srv id) show [] kills
       (MkBudget 48 64 (Just 300) (Bounded 60))
