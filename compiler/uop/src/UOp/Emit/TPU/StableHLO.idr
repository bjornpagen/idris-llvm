-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure-Idris `%default total` plain-text StableHLO MLIR emitter targeting
||| Google TPU v7 (Ironwood+) via `libtpu.so` / PJRT with zero MLIR C++
||| dependencies.
|||
||| Emits `module @...`, `func.func`, FP8/BF16 `stablehlo.dot_general`,
||| `stablehlo.reduce`, 3D-torus ICI collectives (`stablehlo.all_reduce`,
||| `stablehlo.all_to_all`, `stablehlo.collective_permute`), and Mosaic kernel
||| dispatch via `stablehlo.custom_call @tpu_custom_call`.
module UOp.Emit.TPU.StableHLO

import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.Emit.TPU.Types
import UOp.ExtSym
import UOp.Op
import UOp.Proof.TpuV7
import UOp.Schedule.Search
import UOp.Schedule.Spec
import UOp.Typed
import UOp.Types

%default total

-- 1. Closed StableHLO Typed Graph IR (Zero Stringly-Typed Ops)

public export
record ShloTensorTy where
  constructor MkShloTensorTy
  shape : List Nat
  dtype : TpuDType

public export
Eq ShloTensorTy where
  a == b = a.shape == b.shape && a.dtype == b.dtype

public export
formatShloTy : ShloTensorTy -> String
formatShloTy t = formatTensorTy t.shape t.dtype

public export
data ShloElemOp
  = ShloAdd
  | ShloSub
  | ShloMul
  | ShloDiv
  | ShloMax
  | ShloMin
  | ShloExp
  | ShloLog
  | ShloSqrt
  | ShloRsqrt
  | ShloNeg
  | ShloTanh

public export
shloElemOpName : ShloElemOp -> String
shloElemOpName ShloAdd   = "stablehlo.add"
shloElemOpName ShloSub   = "stablehlo.subtract"
shloElemOpName ShloMul   = "stablehlo.multiply"
shloElemOpName ShloDiv   = "stablehlo.divide"
shloElemOpName ShloMax   = "stablehlo.maximum"
shloElemOpName ShloMin   = "stablehlo.minimum"
shloElemOpName ShloExp   = "stablehlo.exponential"
shloElemOpName ShloLog   = "stablehlo.log"
shloElemOpName ShloSqrt  = "stablehlo.sqrt"
shloElemOpName ShloRsqrt = "stablehlo.rsqrt"
shloElemOpName ShloNeg   = "stablehlo.negate"
shloElemOpName ShloTanh  = "stablehlo.tanh"

public export
data ShloReduceKind = ShloRedAdd | ShloRedMax | ShloRedMin | ShloRedMul

public export
shloReduceOpName : ShloReduceKind -> String
shloReduceOpName ShloRedAdd = "stablehlo.add"
shloReduceOpName ShloRedMax = "stablehlo.maximum"
shloReduceOpName ShloRedMin = "stablehlo.minimum"
shloReduceOpName ShloRedMul = "stablehlo.multiply"

public export
shloReduceInitLit : ShloReduceKind -> TpuDType -> String
shloReduceInitLit ShloRedAdd dt = tpuDTypeZeroLit dt
shloReduceInitLit ShloRedMul dt = if tpuDTypeIsFloat dt then "1.000000e+00" else "1"
shloReduceInitLit ShloRedMax dt = if tpuDTypeIsFloat dt then "0xFF800000" else "-2147483648"
shloReduceInitLit ShloRedMin dt = if tpuDTypeIsFloat dt then "0x7F800000" else "2147483647"

public export
shloReduceFromAcOp : AcOp -> ShloReduceKind
shloReduceFromAcOp AcAdd = ShloRedAdd
shloReduceFromAcOp AcMul = ShloRedMul
shloReduceFromAcOp AcMax = ShloRedMax
shloReduceFromAcOp AcMin = ShloRedMin
shloReduceFromAcOp _     = ShloRedAdd

public export
data ShloInst : Type where
  ShloConst             : (res : String) -> (ty : ShloTensorTy) -> (lit : String) -> ShloInst
  ShloDotGeneral        : (res : String) -> (lhs : String) -> (lhsTy : ShloTensorTy) ->
                          (rhs : String) -> (rhsTy : ShloTensorTy) -> (outTy : ShloTensorTy) ->
                          (lhsContract : Nat) -> (rhsContract : Nat) ->
                          (batchDims : List Nat) -> ShloInst
  ShloUnary             : (res : String) -> (op : ShloElemOp) -> (src : String) ->
                          (ty : ShloTensorTy) -> ShloInst
  ShloBinary            : (res : String) -> (op : ShloElemOp) -> (lhs : String) ->
                          (rhs : String) -> (ty : ShloTensorTy) -> ShloInst
  ShloConvert           : (res : String) -> (src : String) -> (srcTy : ShloTensorTy) ->
                          (dstTy : ShloTensorTy) -> ShloInst
  ShloBroadcastInDim    : (res : String) -> (src : String) -> (srcTy : ShloTensorTy) ->
                          (dstTy : ShloTensorTy) -> (dims : List Nat) -> ShloInst
  ShloReshape           : (res : String) -> (src : String) -> (srcTy : ShloTensorTy) ->
                          (dstTy : ShloTensorTy) -> ShloInst
  ShloTranspose         : (res : String) -> (src : String) -> (srcTy : ShloTensorTy) ->
                          (dstTy : ShloTensorTy) -> (perm : List Nat) -> ShloInst
  ShloReduce            : (res : String) -> (kind : ShloReduceKind) -> (src : String) ->
                          (srcTy : ShloTensorTy) -> (initVal : String) -> (initTy : ShloTensorTy) ->
                          (dims : List Nat) -> (outTy : ShloTensorTy) -> ShloInst
  ShloAllReduce         : (res : String) -> (op : IciReduceOp) -> (src : String) ->
                          (ty : ShloTensorTy) -> (replicaGroups : List (List Nat)) ->
                          (channelId : Nat) -> ShloInst
  ShloAllToAll          : (res : String) -> (src : String) -> (ty : ShloTensorTy) ->
                          (splitDim : Nat) -> (concatDim : Nat) -> (splitCount : Nat) ->
                          (replicaGroups : List (List Nat)) -> (channelId : Nat) -> ShloInst
  ShloCollectivePermute : (res : String) -> (src : String) -> (ty : ShloTensorTy) ->
                          (pairs : List (Nat, Nat)) -> (channelId : Nat) -> ShloInst
  ShloTpuCustomCall     : (res : String) -> (kernelName : String) ->
                          (args : List (String, ShloTensorTy)) -> (outTy : ShloTensorTy) ->
                          (backendConfig : String) -> ShloInst

public export
record ShloFunc where
  constructor MkShloFunc
  funcName : String
  params   : List (String, ShloTensorTy)
  retTy    : ShloTensorTy
  body     : List ShloInst
  retVal   : String
  isPublic : Bool

public export
record ShloModule where
  constructor MkShloModule
  modName       : String
  numPartitions : Nat
  numReplicas   : Nat
  funcs         : List ShloFunc

-- 2. Plain-Text StableHLO MLIR Serializer

formatNatList : List Nat -> String
formatNatList xs = "[" ++ joinWith ", " (map show xs) ++ "]"

formatDenseI64 : List Nat -> String
formatDenseI64 xs = "array<i64: " ++ joinWith ", " (map show xs) ++ ">"

emitShloInst : Nat -> ShloInst -> MlirBuilder -> MlirBuilder
emitShloInst ind (ShloConst res ty lit) b =
  emitMlirLine ind (res ++ " = stablehlo.constant dense<" ++ lit ++ "> : " ++ formatShloTy ty) b

emitShloInst ind (ShloDotGeneral res lhs lhsTy rhs rhsTy outTy lCon rCon bDims) b =
  let bAttr = if isNil bDims
                then ""
                else "batching_dims = " ++ formatNatList bDims ++ " x " ++ formatNatList bDims ++ ", "
      line  = res ++ " = stablehlo.dot_general " ++ lhs ++ ", " ++ rhs
           ++ ", " ++ bAttr
           ++ "contracting_dims = [" ++ show lCon ++ "] x [" ++ show rCon ++ "]"
           ++ ", precision = [DEFAULT, DEFAULT]"
           ++ " : (" ++ formatShloTy lhsTy ++ ", " ++ formatShloTy rhsTy ++ ") -> "
           ++ formatShloTy outTy
  in emitMlirLine ind line b

emitShloInst ind (ShloUnary res op src ty) b =
  emitMlirLine ind (res ++ " = " ++ shloElemOpName op ++ " " ++ src ++ " : " ++ formatShloTy ty) b

emitShloInst ind (ShloBinary res op lhs rhs ty) b =
  emitMlirLine ind
    (res ++ " = " ++ shloElemOpName op ++ " " ++ lhs ++ ", " ++ rhs ++ " : " ++ formatShloTy ty) b

emitShloInst ind (ShloConvert res src srcTy dstTy) b =
  emitMlirLine ind
    (res ++ " = stablehlo.convert " ++ src ++ " : (" ++ formatShloTy srcTy ++ ") -> " ++ formatShloTy dstTy) b

emitShloInst ind (ShloBroadcastInDim res src srcTy dstTy dims) b =
  emitMlirLine ind
    (res ++ " = stablehlo.broadcast_in_dim " ++ src ++ ", dims = " ++ formatNatList dims
     ++ " : (" ++ formatShloTy srcTy ++ ") -> " ++ formatShloTy dstTy) b

emitShloInst ind (ShloReshape res src srcTy dstTy) b =
  emitMlirLine ind
    (res ++ " = stablehlo.reshape " ++ src ++ " : (" ++ formatShloTy srcTy ++ ") -> " ++ formatShloTy dstTy) b

emitShloInst ind (ShloTranspose res src srcTy dstTy perm) b =
  emitMlirLine ind
    (res ++ " = stablehlo.transpose " ++ src ++ ", dims = " ++ formatNatList perm
     ++ " : (" ++ formatShloTy srcTy ++ ") -> " ++ formatShloTy dstTy) b

emitShloInst ind (ShloReduce res kind src srcTy initVal initTy dims outTy) b =
  let scalarTy = formatShloTy initTy
      redOp    = shloReduceOpName kind
      b1 = emitMlirLine ind
             (res ++ " = stablehlo.reduce(" ++ src ++ " init: " ++ initVal ++ ") across dimensions = "
              ++ formatNatList dims ++ " : (" ++ formatShloTy srcTy ++ ", " ++ scalarTy ++ ") -> "
              ++ formatShloTy outTy) b
      b2 = emitMlirLine ind (" reducer(%lhs: " ++ scalarTy ++ ", %rhs: " ++ scalarTy ++ ") {") b1
      b3 = emitMlirLine (S ind) ("%acc = " ++ redOp ++ " %lhs, %rhs : " ++ scalarTy) b2
      b4 = emitMlirLine (S ind) ("stablehlo.return %acc : " ++ scalarTy) b3
  in emitMlirLine ind "}" b4

emitShloInst ind (ShloAllReduce res op src ty groups chId) b =
  let scalarTy = formatTensorTy [] ty.dtype
      redOp    = iciReduceMlirOp op
      b1 = emitMlirLine ind (res ++ " = \"stablehlo.all_reduce\"(" ++ src ++ ") ({") b
      b2 = emitMlirLine (S ind) ("^bb0(%arg_l: " ++ scalarTy ++ ", %arg_r: " ++ scalarTy ++ "):") b1
      b3 = emitMlirLine (S (S ind)) ("%comb = " ++ redOp ++ " %arg_l, %arg_r : " ++ scalarTy) b2
      b4 = emitMlirLine (S (S ind)) ("stablehlo.return %comb : " ++ scalarTy) b3
      b5 = emitMlirLine ind
             ("}) {replica_groups = " ++ formatReplicaGroups groups
              ++ ", channel_handle = #stablehlo.channel_handle<handle = " ++ show chId ++ ", type = 1>"
              ++ ", use_global_device_ids} : (" ++ formatShloTy ty ++ ") -> " ++ formatShloTy ty) b4
  in b5

emitShloInst ind (ShloAllToAll res src ty sDim cDim sCnt groups chId) b =
  let line = res ++ " = \"stablehlo.all_to_all\"(" ++ src ++ ") {"
          ++ "split_dimension = " ++ show sDim ++ " : i64"
          ++ ", concat_dimension = " ++ show cDim ++ " : i64"
          ++ ", split_count = " ++ show sCnt ++ " : i64"
          ++ ", replica_groups = " ++ formatReplicaGroups groups
          ++ ", channel_handle = #stablehlo.channel_handle<handle = " ++ show chId ++ ", type = 1>"
          ++ "} : (" ++ formatShloTy ty ++ ") -> " ++ formatShloTy ty
  in emitMlirLine ind line b

emitShloInst ind (ShloCollectivePermute res src ty pairs chId) b =
  let line = res ++ " = \"stablehlo.collective_permute\"(" ++ src ++ ") {"
          ++ "source_target_pairs = " ++ formatSourceTargetPairs pairs
          ++ ", channel_handle = #stablehlo.channel_handle<handle = " ++ show chId ++ ", type = 1>"
          ++ "} : (" ++ formatShloTy ty ++ ") -> " ++ formatShloTy ty
  in emitMlirLine ind line b

emitShloInst ind (ShloTpuCustomCall res kName args outTy bcfg) b =
  let argNames = joinWith ", " (map Builtin.fst args)
      argTys   = joinWith ", " (map (\(_, t) => formatShloTy t) args)
      line     = res ++ " = stablehlo.custom_call @tpu_custom_call(" ++ argNames ++ ") {"
              ++ "api_version = 1 : i32"
              ++ ", backend_config = \"" ++ bcfg ++ "\""
              ++ ", has_side_effect = false"
              ++ ", mhlo.original_value = \"" ++ kName ++ "\""
              ++ "} : (" ++ argTys ++ ") -> " ++ formatShloTy outTy
  in emitMlirLine ind line b

emitShloFunc : Nat -> ShloFunc -> MlirBuilder -> MlirBuilder
emitShloFunc ind fn b =
  let vis    = if fn.isPublic then "public " else "private "
      pStr   = joinWith ", " (map (\(nm, t) => nm ++ ": " ++ formatShloTy t) fn.params)
      hdr    = "func.func " ++ vis ++ "@" ++ fn.funcName ++ "(" ++ pStr ++ ") -> " ++ formatShloTy fn.retTy ++ " {"
      b1     = emitMlirLine ind hdr b
      b2     = foldl (\acc, inst => emitShloInst (S ind) inst acc) b1 fn.body
      b3     = emitMlirLine (S ind) ("return " ++ fn.retVal ++ " : " ++ formatShloTy fn.retTy) b2
  in emitMlirLine ind "}" b3

||| Emit a complete PJRT-compatible StableHLO MLIR module string.
public export
emitShloModule : ShloModule -> String
emitShloModule m =
  let hdr = "module @" ++ m.modName
         ++ " attributes {mhlo.num_partitions = " ++ show m.numPartitions ++ " : i32"
         ++ ", mhlo.num_replicas = " ++ show m.numReplicas ++ " : i32"
         ++ ", tpu.target = \"" ++ tpuV7Ironwood.archName ++ "\""
         ++ ", tpu.tensor_cores = " ++ show v7TensorCoresPerChip ++ " : i32"
         ++ ", tpu.sparse_cores = " ++ show v7SparseCoresPerChip ++ " : i32"
         ++ ", tpu.mxu_dim = " ++ show v7MxuDim ++ " : i32"
         ++ ", tpu.mxu_subtile_dim = " ++ show v7SubTileDim ++ " : i32"
         ++ ", tpu.vreg_shape = [" ++ show v7Sublanes ++ ", " ++ show v7Lanes ++ "]"
         ++ ", tpu.vmem_per_core_bytes = " ++ show v7VmemPerCoreBytes ++ " : i64"
         ++ ", tpu.ici_bw_gbs = " ++ show v7IciBwGBs ++ " : i32} {"
      b0  = emitMlirLine 0 hdr initMlirBuilder
      b1  = foldl (\acc, f => emitShloFunc 1 f acc) b0 m.funcs
      b2  = emitMlirLine 0 "}" b1
  in finishMlir b2

-- 3. `TpuKernel` -> PJRT StableHLO Graph (FP8 GEMM + ICI Collectives + Mosaic Custom Call)

emitCollectivesChain : String -> ShloTensorTy -> Nat -> List IciCollective -> (String, List ShloInst)
emitCollectivesChain cur _ _ [] = (cur, [])
emitCollectivesChain cur ty idx (coll :: rest) =
  let nxt = "%ici_" ++ show idx
      instOpt : Maybe ShloInst
      instOpt = case coll of
        CollAllReduce op _ gs ch       => Just (ShloAllReduce nxt op cur ty gs ch)
        CollAllToAll sd cd sc _ gs ch  => Just (ShloAllToAll nxt cur ty sd cd sc gs ch)
        CollCollectivePermute _ ps ch  => Just (ShloCollectivePermute nxt cur ty ps ch)
        CollRemoteRdma _ src dst _ _   => Just (ShloCollectivePermute nxt cur ty [(src, dst)] (idx + 10))
  in case instOpt of
       Nothing   => emitCollectivesChain cur ty (S idx) rest
       Just inst =>
         let (fin, more) = emitCollectivesChain nxt ty (S idx) rest
         in (fin, inst :: more)

emitEpilogueInsts : TpuEpilogue -> String -> ShloTensorTy -> (String, List ShloInst)
emitEpilogueInsts TpuEpiNone cur _ = (cur, [])
emitEpilogueInsts TpuEpiRelu cur ty =
  let zName = "%epi_zero"
      rName = "%epi_relu"
  in (rName, [ ShloConst zName ty (tpuDTypeZeroLit ty.dtype)
             , ShloBinary rName ShloMax cur zName ty ])
emitEpilogueInsts TpuEpiSilu cur ty =
  let negV = "%epi_neg"
      expV = "%epi_exp"
      oneV = "%epi_one"
      denV = "%epi_den"
      sigV = "%epi_sig"
      outV = "%epi_silu"
  in (outV, [ ShloUnary negV ShloNeg cur ty
            , ShloUnary expV ShloExp negV ty
            , ShloConst oneV ty "1.000000e+00"
            , ShloBinary denV ShloAdd oneV expV ty
            , ShloBinary sigV ShloDiv oneV denV ty
            , ShloBinary outV ShloMul cur sigV ty ])
emitEpilogueInsts (TpuEpiBiasAdd biasName) cur ty =
  let outV = "%epi_bias"
  in (outV, [ ShloBinary outV ShloAdd cur ("%" ++ biasName) ty ])
emitEpilogueInsts (TpuEpiRmsNorm epsLit) cur ty =
  let sqV   = "%rms_sq"
      zV    = "%rms_zero"
      redV  = "%rms_sum"
      epsV  = "%rms_eps"
      addV  = "%rms_add"
      rsqV  = "%rms_rsqrt"
      bcV   = "%rms_bcast"
      outV  = "%rms_out"
      rowTy = MkShloTensorTy (take 1 ty.shape) ty.dtype
      scTy  = MkShloTensorTy [] ty.dtype
  in (outV, [ ShloBinary sqV ShloMul cur cur ty
            , ShloConst zV scTy (tpuDTypeZeroLit ty.dtype)
            , ShloReduce redV ShloRedAdd sqV ty zV scTy [1] rowTy
            , ShloConst epsV rowTy epsLit
            , ShloBinary addV ShloAdd redV epsV rowTy
            , ShloUnary rsqV ShloRsqrt addV rowTy
            , ShloBroadcastInDim bcV rsqV rowTy ty [0]
            , ShloBinary outV ShloMul cur bcV ty ])

||| Build a complete PJRT-ready StableHLO module from a verified `TpuKernel`:
||| - `@main`: FP8/BF16 `stablehlo.dot_general` + epilogue + 3D-torus ICI collectives
|||   (`all_reduce` / `all_to_all` / `collective_permute`) + output conversion
||| - `@<kernelName>_mosaic_dispatch`: `stablehlo.custom_call @tpu_custom_call` wrapper
|||   binding the persistent Mosaic megakernel directly into XLA/PJRT.
public export
buildTpuKernelShloModule : TpuKernel -> ShloModule
buildTpuKernelShloModule k =
  let lhsTy  = MkShloTensorTy [k.mDim, k.kDim] k.inDType
      rhsTy  = MkShloTensorTy [k.kDim, k.nDim] k.inDType
      accTy  = MkShloTensorTy [k.mDim, k.nDim] k.accDType
      outTy  = MkShloTensorTy [k.mDim, k.nDim] k.outDType
      dotOp  = ShloDotGeneral "%dot_acc" "%arg0" lhsTy "%arg1" rhsTy accTy 1 0 []
      (epiVar, epiOps) = emitEpilogueInsts k.epilogue "%dot_acc" accTy
      (iciVar, iciOps) = emitCollectivesChain epiVar accTy 0 k.iciCollectives
      (finVar, cvtOps) =
        if k.accDType == k.outDType
          then (iciVar, the (List ShloInst) [])
          else ("%out_cast", [ShloConvert "%out_cast" iciVar accTy outTy])
      mainFn = MkShloFunc "main" [("%arg0", lhsTy), ("%arg1", rhsTy)] outTy
                 ([dotOp] ++ epiOps ++ iciOps ++ cvtOps) finVar True
      bcfg   = "{\\\"kernel\\\":\\\"" ++ k.kernelName
            ++ "\\\",\\\"arch\\\":\\\"tpu7x\\\",\\\"layers\\\":" ++ show (layerCount k.layers)
            ++ ",\\\"mxu_dim\\\":" ++ show v7MxuDim
            ++ ",\\\"tile_m\\\":" ++ show k.tileM
            ++ ",\\\"tile_n\\\":" ++ show k.tileN
            ++ ",\\\"tile_k\\\":" ++ show k.tileK
            ++ ",\\\"vmem_peak_bytes\\\":" ++ show (peakVmemBytes k.vmemPlan.plan) ++ "}"
      callOp = ShloTpuCustomCall "%mosaic_out" k.kernelName
                 [("%arg0", lhsTy), ("%arg1", rhsTy)] outTy bcfg
      dispFn = MkShloFunc (k.kernelName ++ "_mosaic_dispatch")
                 [("%arg0", lhsTy), ("%arg1", rhsTy)] outTy [callOp] "%mosaic_out" True
      nParts = max 1 (length k.iciCollectives * 4)
  in MkShloModule k.kernelName nParts 1 [mainFn, dispFn]

public export
emitTpuKernelStableHlo : TpuKernel -> String
emitTpuKernelStableHlo = emitShloModule . buildTpuKernelShloModule

-- 4. Direct `UOp.Arena.FnGraph` -> StableHLO Lowering

constNatFromNode : List UOpNode -> UOpId -> Maybe Nat
constNatFromNode ns uid =
  case lookupNode uid ns of
    Just nd =>
      case nd.instr of
        InstConst (CBits w s raw) =>
          let v = interpBits w s raw
          in if v > 0 then Just (cast v) else Nothing
        _ => Nothing
    Nothing => Nothing

staticExtent : FnGraph -> Maybe UOpId -> Either TpuEmitErr Nat
staticExtent fg uid = case uid >>= constNatFromNode fg.nodes of
  Just n => Right n
  Nothing => Left (ErrMalformedGraph ("expected a positive static extent in " ++ fg.fnName))

hasAluOpInGraph : AluOp -> List UOpNode -> Bool
hasAluOpInGraph target = any (\nd => nd.instr == InstAlu target)

extractParamArrayDTypes : List (Ty, a) -> List TpuDType
extractParamArrayDTypes [] = []
extractParamArrayDTypes ((TArray _ el, _) :: rest)  = tpuDTypeFromUOpTy el :: extractParamArrayDTypes rest
extractParamArrayDTypes ((TLArray _ el, _) :: rest) = tpuDTypeFromUOpTy el :: extractParamArrayDTypes rest
extractParamArrayDTypes (_ :: rest)                 = extractParamArrayDTypes rest

-- Only admit exact representations. In particular, f16 and bf16 have
-- different bit layouts, and dot_general may reassociate a floating sum.
dotDType : ContractionDesc -> Either TpuEmitErr TpuDType
dotDType d = case d.accTy of
  TInt W32 Signed => Right TpuS32
  ty => if d.fpMode == FpAllowFmaReassoc && elem ty [TF32, TBF16, TF8E4M3, TF8E5M2]
           then Right (tpuDTypeFromUOpTy ty)
           else Left (ErrUnsupportedUOp OpReduce)

lowerDenseDot : FnGraph -> List IciCollective -> Either TpuEmitErr String
lowerDenseDot fg colls = do
  d <- case extractContractionChecked fg of
         Left reason => Left (ErrMalformedGraph (show reason))
         Right desc => Right desc
  case checkDenseContraction fg d of
    Left reason => Left (ErrMalformedGraph (show reason))
    Right () => pure ()
  if d.lhs.repr /= ReprDense d.accTy False || d.rhs.repr /= ReprDense d.accTy False
    then Left (ErrUnsupportedUOp OpCast)
    else pure ()
  if length fg.params /= 3 || d.lhs.bufSlot /= 0 || d.rhs.bufSlot /= 1 || d.outBufSlot /= 2
    then Left (ErrUnsupportedUOp OpParam)
    else pure ()
  m <- staticExtent fg d.mExtent
  n <- staticExtent fg d.nExtent
  k <- staticExtent fg d.kExtent
  dt <- dotDType d
  let lhsTy = MkShloTensorTy [m, k] dt
      rhsTy = MkShloTensorTy [k, n] dt
      outTy = MkShloTensorTy [m, n] dt
      dot = ShloDotGeneral "%dot0" "%arg0" lhsTy "%arg1" rhsTy outTy 1 0 []
      (fVar, cOps) = emitCollectivesChain "%dot0" outTy 0 colls
      fn = MkShloFunc fg.fnName [("%arg0", lhsTy), ("%arg1", rhsTy)] outTy (dot :: cOps) fVar True
  Right (emitShloModule (MkShloModule fg.fnName (max 1 (length colls * 4)) 1 [fn]))

||| Classify by the loop nest before resolving sizes so a rejected dot
||| cannot be reinterpreted as a row reduction when one extent is dynamic.
public export
lowerUOpToStableHlo : FnGraph -> List IciCollective -> Either TpuEmitErr String
lowerUOpToStableHlo fg colls =
  let ranges = filter (\n => n.op == OpRange) fg.nodes
      reds = filter (\n => n.op == OpReduce) fg.nodes
  in case (ranges, reds) of
       (_ :: _ :: _, _ :: _) => lowerDenseDot fg colls
       ([r], [red]) => do
         InstReduce ac _ <- pure red.instr | _ => Left (ErrUnsupportedUOp OpReduce)
         if hasAluOpInGraph AluFMul fg.nodes || hasAluOpInGraph AluFma fg.nodes ||
            length (filter (\n => n.op == OpLoad || n.op == OpArrayIndex) fg.nodes) > 1
           then Left (ErrUnsupportedUOp OpReduce)
           else pure ()
         rows <- staticExtent fg (head' r.src)
         cols <- staticExtent fg (head' red.src)
         let elDt  = tpuDTypeFromUOpTy red.ty
             inTy  = MkShloTensorTy [rows, cols] elDt
             scTy  = MkShloTensorTy [] elDt
             outTy = MkShloTensorTy [rows] elDt
             rKind = shloReduceFromAcOp ac
             cOp   = ShloConst "%init0" scTy (shloReduceInitLit rKind elDt)
             rOp   = ShloReduce "%red0" rKind "%arg0" inTy "%init0" scTy [1] outTy
             (fVar, cOps) = emitCollectivesChain "%red0" outTy 0 colls
             fn = MkShloFunc fg.fnName [("%arg0", inTy)] outTy ([cOp, rOp] ++ cOps) fVar True
         Right (emitShloModule (MkShloModule fg.fnName 1 1 [fn]))
       ([r], []) => do
         n <- staticExtent fg (head' r.src)
         Just inDt <- pure (head' (extractParamArrayDTypes fg.params)) | Nothing => Left (ErrUnsupportedUOp OpParam)
         let inTy = MkShloTensorTy [n] inDt
             op   = if hasAluOpInGraph AluFMul fg.nodes then ShloMul
                    else if hasAluOpInGraph AluMax fg.nodes then ShloMax
                    else ShloAdd
             bOp  = ShloBinary "%elem0" op "%arg0" "%arg1" inTy
             (fVar, cOps) = emitCollectivesChain "%elem0" inTy 0 colls
             fn = MkShloFunc fg.fnName [("%arg0", inTy), ("%arg1", inTy)] inTy (bOp :: cOps) fVar True
         Right (emitShloModule (MkShloModule fg.fnName 1 1 [fn]))
       _ => Left (ErrMalformedGraph ("cannot infer tensor shape extents for " ++ fg.fnName))
