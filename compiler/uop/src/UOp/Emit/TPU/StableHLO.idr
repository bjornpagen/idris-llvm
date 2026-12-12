-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure-Idris `%default total` plain-text StableHLO MLIR emitter targeting
||| Google TPU v7 (Ironwood+) via `libtpu.so` / PJRT with zero MLIR C++
||| dependencies.
|||
||| Emits `module @...`, `func.func`, `stablehlo.dot_general`, `stablehlo.reduce`,
||| 3D-torus ICI collectives (`stablehlo.all_reduce`, `stablehlo.all_to_all`,
||| `stablehlo.collective_permute`), and Mosaic kernel dispatch via
||| `stablehlo.custom_call @tpu_custom_call`.
module UOp.Emit.TPU.StableHLO

import Data.Bits
import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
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
data ShloUnaryOp = ShloExp | ShloRsqrt | ShloNeg

public export
shloUnaryOpName : ShloUnaryOp -> String
shloUnaryOpName ShloExp   = "stablehlo.exponential"
shloUnaryOpName ShloRsqrt = "stablehlo.rsqrt"
shloUnaryOpName ShloNeg   = "stablehlo.negate"

public export
data ShloBinOp = ShloAdd | ShloSub | ShloMul | ShloDiv | ShloMax | ShloMin

public export
shloBinOpName : ShloBinOp -> String
shloBinOpName ShloAdd = "stablehlo.add"
shloBinOpName ShloSub = "stablehlo.subtract"
shloBinOpName ShloMul = "stablehlo.multiply"
shloBinOpName ShloDiv = "stablehlo.divide"
shloBinOpName ShloMax = "stablehlo.maximum"
shloBinOpName ShloMin = "stablehlo.minimum"

public export
data ShloReduceKind = ShloRedAdd | ShloRedMax | ShloRedMin | ShloRedMul

public export
shloReduceOpName : ShloReduceKind -> String
shloReduceOpName ShloRedAdd = "stablehlo.add"
shloReduceOpName ShloRedMax = "stablehlo.maximum"
shloReduceOpName ShloRedMin = "stablehlo.minimum"
shloReduceOpName ShloRedMul = "stablehlo.multiply"

-- Single source of truth for float identity bit patterns and exact MLIR dense
-- constant literals (respecting target bit widths and finite-only f8E4M3FN).
record FloatSpec where
  constructor MkFloatSpec
  bitWidth : Width
  posZero, negZero, oneBits : Integer
  minF64 : Bits64
  minRaw : Integer
  minLit : String
  maxF64 : Bits64
  maxRaw : Integer
  maxLit : String

floatSpecOf : TpuDType -> Maybe FloatSpec
floatSpecOf TpuF32      = Just (MkFloatSpec W32 0 0x80000000 0x3F800000 f64NegInfBits 0xFF800000 "0xFF800000" f64PosInfBits 0x7F800000 "0x7F800000")
floatSpecOf TpuBF16     = Just (MkFloatSpec W16 0 0x8000 0x3F80 f64NegInfBits 0xFF80 "0xFF80" f64PosInfBits 0x7F80 "0x7F80")
floatSpecOf TpuF8E5M2   = Just (MkFloatSpec W8  0 0x80 0x3C f64NegInfBits 0xFC "0xFC" f64PosInfBits 0x7C "0x7C")
floatSpecOf TpuF8E4M3FN = Just (MkFloatSpec W8  0 0x80 0x38 0xC07C000000000000 0xFE "-4.480000e+02" 0x407C000000000000 0x7E "4.480000e+02")
floatSpecOf _           = Nothing

public export
shloReduceInitLit : ShloReduceKind -> TpuDType -> String
shloReduceInitLit ShloRedAdd dt          = tpuDTypeZeroLit dt
shloReduceInitLit ShloRedMul dt          = if tpuDTypeIsFloat dt then "1.000000e+00" else "1"
shloReduceInitLit ShloRedMax TpuS32      = "-2147483648"
shloReduceInitLit ShloRedMax TpuI4Packed = "-8"
shloReduceInitLit ShloRedMax TpuF32      = "0xFF800000"
shloReduceInitLit ShloRedMax TpuBF16     = "0xFF80"
shloReduceInitLit ShloRedMax TpuF8E5M2   = "0xFC"
shloReduceInitLit ShloRedMax TpuF8E4M3FN = "-4.480000e+02"
shloReduceInitLit ShloRedMin TpuS32      = "2147483647"
shloReduceInitLit ShloRedMin TpuI4Packed = "7"
shloReduceInitLit ShloRedMin TpuF32      = "0x7F800000"
shloReduceInitLit ShloRedMin TpuBF16     = "0x7F80"
shloReduceInitLit ShloRedMin TpuF8E5M2   = "0x7C"
shloReduceInitLit ShloRedMin TpuF8E4M3FN = "4.480000e+02"

public export
data ShloInst : Type where
  ShloConst             : (res : String) -> (ty : ShloTensorTy) -> (lit : String) -> ShloInst
  ShloDotGeneral        : (res : String) -> (lhs : String) -> (lhsTy : ShloTensorTy) ->
                          (rhs : String) -> (rhsTy : ShloTensorTy) -> (outTy : ShloTensorTy) ->
                          (lhsContract : Nat) -> (rhsContract : Nat) ->
                          (batchDims : List Nat) -> ShloInst
  ShloUnary             : (res : String) -> (op : ShloUnaryOp) -> (src : String) ->
                          (ty : ShloTensorTy) -> ShloInst
  ShloBinary            : (res : String) -> (op : ShloBinOp) -> (lhs : String) ->
                          (rhs : String) -> (ty : ShloTensorTy) -> ShloInst
  ShloConvert           : (res : String) -> (src : String) -> (srcTy : ShloTensorTy) ->
                          (dstTy : ShloTensorTy) -> ShloInst
  ShloBroadcastInDim    : (res : String) -> (src : String) -> (srcTy : ShloTensorTy) ->
                          (dstTy : ShloTensorTy) -> (dims : List Nat) -> ShloInst
  ShloReduce            : (res : String) -> (kind : ShloReduceKind) -> (src : String) ->
                          (srcTy : ShloTensorTy) -> (initVal : String) -> (initTy : ShloTensorTy) ->
                          (dims : List Nat) -> (outTy : ShloTensorTy) -> ShloInst
  ShloAllReduce         : (res : String) -> (op : IciReduceOp) -> (src : String) ->
                          (ty : ShloTensorTy) -> (replicaGroups : List (List Nat)) ->
                          (channelId : Nat) -> ShloInst
  ShloAllToAll          : (res : String) -> (src : String) -> (inTy : ShloTensorTy) ->
                          (outTy : ShloTensorTy) -> (splitDim : Nat) -> (concatDim : Nat) ->
                          (splitCount : Nat) -> (replicaGroups : List (List Nat)) ->
                          (channelId : Nat) -> ShloInst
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

escapeMlirString : String -> String
escapeMlirString s = pack (concatMap esc (unpack s))
  where
    esc : Char -> List Char
    esc '"'  = ['\\', '"']
    esc '\\' = ['\\', '\\']
    esc '\n' = ['\\', 'n']
    esc '\r' = ['\\', 'r']
    esc '\t' = ['\\', 't']
    esc c    = [c]

formatMlirSymbol : String -> String
formatMlirSymbol s =
  let ok = case unpack s of
             (c :: cs) => (isAlpha c || c == '_') && all (\x => isAlphaNum x || x == '_' || x == '$' || x == '.') cs
             []        => False
  in if ok then "@" ++ s else "@\"" ++ escapeMlirString s ++ "\""

-- An explicit dot_algorithm requires DEFAULT precision_config and pins exact
-- operand/accumulator precision so TPU MXU does not silently downcast f32.
dotAlgorithmAttr : TpuDType -> TpuDType -> TpuDType -> String
dotAlgorithmAttr TpuF32 TpuF32 TpuF32 =
  ", algorithm = #stablehlo.dot_algorithm<lhs_precision_type = f32, rhs_precision_type = f32, "
  ++ "accumulation_type = f32, lhs_component_count = 1, rhs_component_count = 1, "
  ++ "num_primitive_operations = 1, allow_imprecise_accumulation = false>"
dotAlgorithmAttr TpuBF16 TpuBF16 TpuF32 =
  ", algorithm = #stablehlo.dot_algorithm<lhs_precision_type = bf16, rhs_precision_type = bf16, "
  ++ "accumulation_type = f32, lhs_component_count = 1, rhs_component_count = 1, "
  ++ "num_primitive_operations = 1, allow_imprecise_accumulation = false>"
dotAlgorithmAttr _ _ _ = ""

channelHandleAttr : Nat -> String
channelHandleAttr Z  = ""
channelHandleAttr ch = ", channel_handle = #stablehlo.channel_handle<handle = " ++ show ch ++ ", type = 1>"

emitShloInst : Nat -> ShloInst -> MlirBuilder -> MlirBuilder
emitShloInst ind (ShloConst res ty lit) b =
  emitMlirLine ind (res ++ " = stablehlo.constant dense<" ++ lit ++ "> : " ++ formatShloTy ty) b
emitShloInst ind (ShloDotGeneral res lhs lhsTy rhs rhsTy outTy lCon rCon bDims) b =
  let batch = formatNatList bDims
      line  = res ++ " = \"stablehlo.dot_general\"(" ++ lhs ++ ", " ++ rhs ++ ") {"
           ++ "dot_dimension_numbers = #stablehlo.dot<lhs_batching_dimensions = " ++ batch
           ++ ", rhs_batching_dimensions = " ++ batch
           ++ ", lhs_contracting_dimensions = [" ++ show lCon ++ "]"
           ++ ", rhs_contracting_dimensions = [" ++ show rCon ++ "]>"
           ++ ", precision_config = [#stablehlo<precision DEFAULT>, #stablehlo<precision DEFAULT>]"
           ++ dotAlgorithmAttr lhsTy.dtype rhsTy.dtype outTy.dtype
           ++ "} : (" ++ formatShloTy lhsTy ++ ", " ++ formatShloTy rhsTy ++ ") -> " ++ formatShloTy outTy
  in emitMlirLine ind line b
emitShloInst ind (ShloUnary res op src ty) b =
  emitMlirLine ind (res ++ " = " ++ shloUnaryOpName op ++ " " ++ src ++ " : " ++ formatShloTy ty) b
emitShloInst ind (ShloBinary res op lhs rhs ty) b =
  emitMlirLine ind (res ++ " = " ++ shloBinOpName op ++ " " ++ lhs ++ ", " ++ rhs ++ " : " ++ formatShloTy ty) b
emitShloInst ind (ShloConvert res src srcTy dstTy) b =
  emitMlirLine ind (res ++ " = stablehlo.convert " ++ src ++ " : (" ++ formatShloTy srcTy ++ ") -> " ++ formatShloTy dstTy) b
emitShloInst ind (ShloBroadcastInDim res src srcTy dstTy dims) b =
  emitMlirLine ind (res ++ " = stablehlo.broadcast_in_dim " ++ src ++ ", dims = " ++ formatNatList dims
                    ++ " : (" ++ formatShloTy srcTy ++ ") -> " ++ formatShloTy dstTy) b
emitShloInst ind (ShloReduce res kind src srcTy initVal initTy dims outTy) b =
  let scalarTy = formatShloTy initTy
      b1 = emitMlirLine ind (res ++ " = stablehlo.reduce(" ++ src ++ " init: " ++ initVal ++ ") across dimensions = "
                             ++ formatNatList dims ++ " : (" ++ formatShloTy srcTy ++ ", " ++ scalarTy ++ ") -> " ++ formatShloTy outTy) b
      b2 = emitMlirLine ind (" reducer(%lhs: " ++ scalarTy ++ ", %rhs: " ++ scalarTy ++ ") {") b1
      b3 = emitMlirLine (S ind) ("%acc = " ++ shloReduceOpName kind ++ " %lhs, %rhs : " ++ scalarTy) b2
      b4 = emitMlirLine (S ind) ("stablehlo.return %acc : " ++ scalarTy) b3
  in emitMlirLine ind "}" b4
emitShloInst ind (ShloAllReduce res op src ty groups chId) b =
  -- StableHLO C4/C5 requires channel_id > 0 whenever use_global_device_ids is set.
  let scalarTy = formatTensorTy [] ty.dtype
      chAttrs  = case chId of Z => ""; _ => channelHandleAttr chId ++ ", use_global_device_ids"
      b1 = emitMlirLine ind (res ++ " = \"stablehlo.all_reduce\"(" ++ src ++ ") ({") b
      b2 = emitMlirLine (S ind) ("^bb0(%arg_l: " ++ scalarTy ++ ", %arg_r: " ++ scalarTy ++ "):") b1
      b3 = emitMlirLine (S (S ind)) ("%comb = " ++ iciReduceMlirOp op ++ " %arg_l, %arg_r : " ++ scalarTy) b2
      b4 = emitMlirLine (S (S ind)) ("stablehlo.return %comb : " ++ scalarTy) b3
  in emitMlirLine ind ("}) {replica_groups = " ++ formatReplicaGroups groups ++ chAttrs
                       ++ "} : (" ++ formatShloTy ty ++ ") -> " ++ formatShloTy ty) b4
emitShloInst ind (ShloAllToAll res src inTy outTy sDim cDim sCnt groups chId) b =
  emitMlirLine ind (res ++ " = \"stablehlo.all_to_all\"(" ++ src ++ ") {"
                    ++ "split_dimension = " ++ show sDim ++ " : i64"
                    ++ ", concat_dimension = " ++ show cDim ++ " : i64"
                    ++ ", split_count = " ++ show sCnt ++ " : i64"
                    ++ ", replica_groups = " ++ formatReplicaGroups groups
                    ++ channelHandleAttr chId
                    ++ "} : (" ++ formatShloTy inTy ++ ") -> " ++ formatShloTy outTy) b
emitShloInst ind (ShloCollectivePermute res src ty pairs chId) b =
  emitMlirLine ind (res ++ " = \"stablehlo.collective_permute\"(" ++ src ++ ") {"
                    ++ "source_target_pairs = " ++ formatSourceTargetPairs pairs
                    ++ channelHandleAttr chId
                    ++ "} : (" ++ formatShloTy ty ++ ") -> " ++ formatShloTy ty) b
emitShloInst ind (ShloTpuCustomCall res kName args outTy bcfg) b =
  let argNames = joinWith ", " (map Builtin.fst args)
      argTys   = joinWith ", " (map (\(_, t) => formatShloTy t) args)
  in emitMlirLine ind (res ++ " = stablehlo.custom_call @tpu_custom_call(" ++ argNames ++ ") {"
                       ++ "api_version = 1 : i32"
                       ++ ", backend_config = \"" ++ escapeMlirString bcfg ++ "\""
                       ++ ", has_side_effect = false"
                       ++ ", mhlo.original_value = \"" ++ escapeMlirString kName ++ "\""
                       ++ "} : (" ++ argTys ++ ") -> " ++ formatShloTy outTy) b

emitShloFunc : Nat -> ShloFunc -> MlirBuilder -> MlirBuilder
emitShloFunc ind fn b =
  let vis  = if fn.isPublic then "public " else "private "
      pStr = joinWith ", " (map (\(nm, t) => nm ++ ": " ++ formatShloTy t) fn.params)
      b1   = emitMlirLine ind ("func.func " ++ vis ++ formatMlirSymbol fn.funcName ++ "(" ++ pStr ++ ") -> " ++ formatShloTy fn.retTy ++ " {") b
      b2   = foldl (\acc, inst => emitShloInst (S ind) inst acc) b1 fn.body
      b3   = emitMlirLine (S ind) ("return " ++ fn.retVal ++ " : " ++ formatShloTy fn.retTy) b2
  in emitMlirLine ind "}" b3

||| Emit a complete PJRT-compatible StableHLO MLIR module string.
public export
emitShloModule : ShloModule -> String
emitShloModule m =
  let hdr = "module " ++ formatMlirSymbol m.modName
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
  in finishMlir (emitMlirLine 0 "}" (foldl (\acc, f => emitShloFunc 1 f acc) (emitMlirLine 0 hdr initMlirBuilder) m.funcs))

-- 3. Collectives, Epilogues, and `TpuKernel` -> PJRT StableHLO

allToAllShape : List Nat -> Nat -> Nat -> Nat -> Maybe (List Nat)
allToAllShape shape sDim cDim sCnt = do
  guard (sCnt > 0)
  dimS <- listNth sDim shape
  dimC <- listNth cDim shape
  guard (natMod dimS sCnt == 0)
  pure (if sDim == cDim then shape else replaceAt cDim (dimC * sCnt) (replaceAt sDim (natDiv dimS sCnt) shape))

validReplicaGroups : List (List Nat) -> Maybe Nat
validReplicaGroups [] = Nothing
validReplicaGroups (g :: gs) =
  let cols = length g
  in if cols > 0 && all (\r => length r == cols) gs then Just cols else Nothing

-- Single dispatch over IciCollective used by both total TpuKernel emission and checked UOp lowering.
stepCollective : String -> ShloTensorTy -> Nat -> IciCollective -> (Maybe TpuEmitErr, ShloInst, ShloTensorTy)
stepCollective cur ty idx coll =
  let nxt = "%ici_" ++ show idx
  in case coll of
       CollAllReduce op _ gs ch =>
         let err = maybe (Just (ErrMalformedGraph "all_reduce requires non-empty rectangular replica_groups")) (const Nothing) (validReplicaGroups gs)
         in (err, ShloAllReduce nxt op cur ty gs ch, ty)
       CollAllToAll sd cd sc _ gs ch =>
         case (validReplicaGroups gs, allToAllShape ty.shape sd cd sc) of
           (Just cols, Just nextShape) =>
             let outTy = MkShloTensorTy nextShape ty.dtype
                 err   = if cols == sc then Nothing else Just (ErrMalformedGraph "all_to_all split_count must match replica_group size")
             in (err, ShloAllToAll nxt cur ty outTy sd cd sc gs ch, outTy)
           _ =>
             (Just (ErrMalformedGraph "invalid all_to_all split/concat dimension or replica_groups"),
              ShloAllToAll nxt cur ty ty sd cd sc gs ch, ty)
       CollCollectivePermute _ ps ch =>
         let err = if null ps then Just (ErrMalformedGraph "collective_permute requires non-empty source_target_pairs") else Nothing
         in (err, ShloCollectivePermute nxt cur ty ps ch, ty)
       CollRemoteRdma _ src dst _ _ =>
         (Nothing, ShloCollectivePermute nxt cur ty [(src, dst)] (idx + 10), ty)

emitCollectivesTotal : String -> ShloTensorTy -> Nat -> List IciCollective -> (String, ShloTensorTy, List ShloInst)
emitCollectivesTotal cur ty _ [] = (cur, ty, [])
emitCollectivesTotal cur ty idx (c :: rest) =
  let (_, inst, nextTy) = stepCollective cur ty idx c
      (finVar, finTy, more) = emitCollectivesTotal ("%ici_" ++ show idx) nextTy (S idx) rest
  in (finVar, finTy, inst :: more)

lowerCollectivesChecked : String -> ShloTensorTy -> Nat -> List IciCollective -> Either TpuEmitErr (String, ShloTensorTy, List ShloInst)
lowerCollectivesChecked cur ty _ [] = Right (cur, ty, [])
lowerCollectivesChecked cur ty idx (c :: rest) =
  case stepCollective cur ty idx c of
    (Just err, _, _) => Left err
    (Nothing, inst, nextTy) => do
      (finVar, finTy, more) <- lowerCollectivesChecked ("%ici_" ++ show idx) nextTy (S idx) rest
      Right (finVar, finTy, inst :: more)

numPartitionsFor : List IciCollective -> Nat
numPartitionsFor [] = 1
numPartitionsFor cs = S (foldl (\m, c => max m (maxDev c)) 0 cs)
  where
    maxDev : IciCollective -> Nat
    maxDev (CollAllReduce _ _ gs _)       = foldl (\m, g => foldl max m g) 0 gs
    maxDev (CollAllToAll _ _ sc _ gs _)   = max (minus sc 1) (foldl (\m, g => foldl max m g) 0 gs)
    maxDev (CollCollectivePermute _ ps _) = foldl (\m, (s, t) => max m (max s t)) 0 ps
    maxDev (CollRemoteRdma _ s d _ _)     = max s d

biasArgName : String -> String
biasArgName raw =
  let cleaned = pack (map (\c => if isAlphaNum c || c == '_' then c else '_') (unpack raw))
  in case unpack cleaned of
       (c :: _) => if (isAlpha c || c == '_') && cleaned /= "arg0" && cleaned /= "arg1"
                     then "%" ++ cleaned else "%epi_bias_" ++ cleaned
       []       => "%epi_bias_in"

emitEpilogueInsts : TpuEpilogue -> String -> ShloTensorTy -> (String, List ShloInst)
emitEpilogueInsts TpuEpiNone cur _ = (cur, [])
emitEpilogueInsts TpuEpiRelu cur ty =
  ("%epi_relu", [ ShloConst "%epi_zero" ty (tpuDTypeZeroLit ty.dtype)
                , ShloBinary "%epi_relu" ShloMax cur "%epi_zero" ty ])
emitEpilogueInsts TpuEpiSilu cur ty =
  ("%epi_silu", [ ShloUnary "%epi_neg" ShloNeg cur ty
                , ShloUnary "%epi_exp" ShloExp "%epi_neg" ty
                , ShloConst "%epi_one" ty (shloReduceInitLit ShloRedMul ty.dtype)
                , ShloBinary "%epi_den" ShloAdd "%epi_one" "%epi_exp" ty
                , ShloBinary "%epi_sig" ShloDiv "%epi_one" "%epi_den" ty
                , ShloBinary "%epi_silu" ShloMul cur "%epi_sig" ty ])
emitEpilogueInsts (TpuEpiBiasAdd biasName) cur ty =
  ("%epi_bias", [ ShloBinary "%epi_bias" ShloAdd cur (biasArgName biasName) ty ])
emitEpilogueInsts (TpuEpiRmsNorm epsLit) cur ty =
  let rowTy   = MkShloTensorTy (take 1 ty.shape) ty.dtype
      scTy    = MkShloTensorTy [] ty.dtype
      cols    = max 1 (fromMaybe 1 (listNth 1 ty.shape))
      colsLit = if tpuDTypeIsFloat ty.dtype then show cols ++ ".0" else show cols
  in ("%rms_out", [ ShloBinary "%rms_sq" ShloMul cur cur ty
                  , ShloConst "%rms_zero" scTy (tpuDTypeZeroLit ty.dtype)
                  , ShloReduce "%rms_sum" ShloRedAdd "%rms_sq" ty "%rms_zero" scTy [1] rowTy
                  , ShloConst "%rms_cols" rowTy colsLit
                  , ShloBinary "%rms_mean" ShloDiv "%rms_sum" "%rms_cols" rowTy
                  , ShloConst "%rms_eps" rowTy epsLit
                  , ShloBinary "%rms_add" ShloAdd "%rms_mean" "%rms_eps" rowTy
                  , ShloUnary "%rms_rsqrt" ShloRsqrt "%rms_add" rowTy
                  , ShloBroadcastInDim "%rms_bcast" "%rms_rsqrt" rowTy ty [0]
                  , ShloBinary "%rms_out" ShloMul cur "%rms_bcast" ty ])

||| Build a complete PJRT-ready StableHLO module from a verified `TpuKernel`.
public export
buildTpuKernelShloModule : TpuKernel -> ShloModule
buildTpuKernelShloModule k =
  let lhsTy  = MkShloTensorTy [k.mDim, k.kDim] k.inDType
      rhsTy  = MkShloTensorTy [k.kDim, k.nDim] k.inDType
      accTy  = MkShloTensorTy [k.mDim, k.nDim] k.accDType
      fnParams = [("%arg0", lhsTy), ("%arg1", rhsTy)] ++
                 (case k.epilogue of TpuEpiBiasAdd nm => [(biasArgName nm, accTy)]; _ => [])
      dotOp  = ShloDotGeneral "%dot_acc" "%arg0" lhsTy "%arg1" rhsTy accTy 1 0 []
      (epiVar, epiOps) = emitEpilogueInsts k.epilogue "%dot_acc" accTy
      (iciVar, postTy, iciOps) = emitCollectivesTotal epiVar accTy 0 k.iciCollectives
      outTy  = MkShloTensorTy postTy.shape k.outDType
      (finVar, cvtOps) =
        if postTy.dtype == k.outDType
          then (iciVar, the (List ShloInst) [])
          else ("%out_cast", [ShloConvert "%out_cast" iciVar postTy outTy])
      mainFn = MkShloFunc "main" fnParams outTy ([dotOp] ++ epiOps ++ iciOps ++ cvtOps) finVar True
      bcfg   = "{\"kernel\":\"" ++ escapeMlirString k.kernelName
            ++ "\",\"arch\":\"tpu7x\",\"layers\":" ++ show (layerCount k.layers)
            ++ ",\"mxu_dim\":" ++ show v7MxuDim
            ++ ",\"tile_m\":" ++ show k.tileM ++ ",\"tile_n\":" ++ show k.tileN ++ ",\"tile_k\":" ++ show k.tileK
            ++ ",\"vmem_peak_bytes\":" ++ show (peakVmemBytes k.vmemPlan.plan) ++ "}"
      callOp = ShloTpuCustomCall "%mosaic_out" k.kernelName fnParams outTy bcfg
      dispFn = MkShloFunc (k.kernelName ++ "_mosaic_dispatch") fnParams outTy [callOp] "%mosaic_out" True
  in MkShloModule k.kernelName (numPartitionsFor k.iciCollectives) 1 [mainFn, dispFn]

public export
emitTpuKernelStableHlo : TpuKernel -> String
emitTpuKernelStableHlo = emitShloModule . buildTpuKernelShloModule

-- 4. Direct `UOp.Arena.FnGraph` -> StableHLO Lowering (Parse Once at Boundary)

-- Exact element-type mapping only: never coerce TF16 -> TpuBF16, TF64 -> TpuF32,
-- or mismatched integer widths/signedness.
tensorDType : Ty -> Maybe TpuDType
tensorDType (TInt W32 Signed) = Just TpuS32
tensorDType TF32              = Just TpuF32
tensorDType TBF16             = Just TpuBF16
tensorDType TF8E4M3           = Just TpuF8E4M3FN
tensorDType TF8E5M2           = Just TpuF8E5M2
tensorDType _                 = Nothing

staticExtent : SM.SortedMap UOpId UOpNode -> String -> Maybe UOpId -> Either TpuEmitErr Nat
staticExtent nm fnName mUid =
  case mUid >>= (\u => SM.lookup u nm) of
    Just (MkUOpNode _ _ ty _ [] (InstConst (CBits w s raw))) =>
      let v = interpBits w s raw
      in if ty == TInt w s && v > 0
           then Right (cast v)
           else Left (ErrMalformedGraph ("expected a positive static extent in " ++ fnName))
    _ => Left (ErrMalformedGraph ("expected a positive static extent in " ++ fnName))

record KernelCore where
  constructor MkKernelCore
  params : List (String, ShloTensorTy)
  outTy  : ShloTensorTy
  outVar : String
  insts  : List ShloInst

lowerDenseDot : FnGraph -> SM.SortedMap UOpId UOpNode -> Either TpuEmitErr KernelCore
lowerDenseDot fg nm = do
  d <- case extractContractionChecked fg of
         Left reason => Left (ErrMalformedGraph (show reason))
         Right desc  => Right desc
  if d.lhs.addr /= AddrDirect || d.rhs.addr /= AddrDirect
    then Left (ErrMalformedGraph "indexed contraction operands cannot lower to dense dot_general")
    else pure ()
  if isPackedRepr d.lhs.repr || isPackedRepr d.rhs.repr
    then Left (ErrMalformedGraph "packed or quantized contraction operands cannot lower to dense dot_general")
    else pure ()
  if d.epilogue /= CEpiNone
    then Left (ErrMalformedGraph "contraction epilogue is not supported in dense dot_general")
    else pure ()
  case checkDenseContraction fg d of
    Left reason => Left (ErrMalformedGraph (show reason))
    Right ()    => pure ()
  Just root <- pure (lookupRegion fg.root fg.regions)
    | Nothing => Left (ErrMalformedGraph ("missing root region in " ++ fg.fnName))
  -- Refuse extra unaccounted params while preserving arbitrary slot order of (lhs, rhs, out).
  if length fg.params /= 3 || length root.params /= 3
    then Left (ErrUnsupportedUOp OpParam)
    else pure ()
  ReprDense inEl False <- pure d.lhs.repr | _ => Left (ErrUnsupportedUOp OpCast)
  if d.rhs.repr /= ReprDense inEl False then Left (ErrUnsupportedUOp OpCast) else pure ()
  Just inDt  <- pure (tensorDType inEl)    | Nothing => Left (ErrUnsupportedUOp OpCast)
  Just accDt <- pure (tensorDType d.accTy) | Nothing => Left (ErrUnsupportedUOp OpReduce)
  if (tpuDTypeIsFloat inDt || tpuDTypeIsFloat accDt) && d.fpMode /= FpAllowFmaReassoc
    then Left (ErrUnsupportedUOp OpReduce)
    else pure ()
  m <- staticExtent nm fg.fnName d.mExtent
  n <- staticExtent nm fg.fnName d.nExtent
  k <- staticExtent nm fg.fnName d.kExtent
  let lhsTy = MkShloTensorTy [m, k] inDt
      rhsTy = MkShloTensorTy [k, n] inDt
      outTy = MkShloTensorTy [m, n] accDt
      (ps, lhsArg, rhsArg) =
        if d.lhs.bufSlot < d.rhs.bufSlot
          then ([("%arg0", lhsTy), ("%arg1", rhsTy)], "%arg0", "%arg1")
          else ([("%arg0", rhsTy), ("%arg1", lhsTy)], "%arg1", "%arg0")
  Right (MkKernelCore ps outTy "%dot0" [ShloDotGeneral "%dot0" lhsArg lhsTy rhsArg rhsTy outTy 1 0 []])

-- StableHLO reduce evaluates across an implementation-defined tree schedule
-- where init_values may be applied multiple times; only true identities preserve semantics.
matchFloatIdentity : Eq a => AcOp -> (posZ, negZ, oneV, minV, maxV : a) ->
                     (minLit, maxLit : String) -> a -> Maybe (ShloReduceKind, String)
matchFloatIdentity AcAdd posZ negZ _ _ _ _ _ v =
  if v == posZ then Just (ShloRedAdd, "0.000000e+00")
  else if v == negZ then Just (ShloRedAdd, "-0.000000e+00")
  else Nothing
matchFloatIdentity AcMul _ _ oneV _ _ _ _ v = if v == oneV then Just (ShloRedMul, "1.000000e+00") else Nothing
matchFloatIdentity AcMax _ _ _ minV _ minLit _ v = if v == minV then Just (ShloRedMax, minLit) else Nothing
matchFloatIdentity AcMin _ _ _ _ maxV _ maxLit v = if v == maxV then Just (ShloRedMin, maxLit) else Nothing
matchFloatIdentity _ _ _ _ _ _ _ _ _ = Nothing

parseReduceIdentity : SM.SortedMap UOpId UOpNode -> AcOp -> TpuDType -> UOpNode -> Maybe (ShloReduceKind, String)
parseReduceIdentity _ ac TpuS32 seed =
  case (seed.instr, seed.src) of
    (InstConst (CBits W32 Signed bits), []) =>
      if seed.ty /= TInt W32 Signed then Nothing
      else case (ac, interpBits W32 Signed bits) of
             (AcAdd, 0)           => Just (ShloRedAdd, "0")
             (AcMul, 1)           => Just (ShloRedMul, "1")
             (AcMax, -2147483648) => Just (ShloRedMax, "-2147483648")
             (AcMin, 2147483647)  => Just (ShloRedMin, "2147483647")
             _                    => Nothing
    _ => Nothing
parseReduceIdentity nm ac dt seed = do
  sp <- floatSpecOf dt
  case (seed.instr, seed.src) of
    (InstCast CastNumNarrow, [u]) => do
      c <- SM.lookup u nm
      InstConst (CF64 bits) <- pure c.instr | _ => Nothing
      guard (isFloatTy seed.ty && c.ty == TF64)
      matchFloatIdentity ac f64PosZeroBits f64NegZeroBits 0x3FF0000000000000 sp.minF64 sp.maxF64 sp.minLit sp.maxLit bits
    (InstCast CastBitcast, [u]) => do
      c <- SM.lookup u nm
      InstConst (CBits w s bits) <- pure c.instr | _ => Nothing
      guard (isFloatTy seed.ty && w == sp.bitWidth && c.ty == TInt w s)
      matchFloatIdentity ac sp.posZero sp.negZero sp.oneBits sp.minRaw sp.maxRaw sp.minLit sp.maxLit (interpBits w Unsigned bits)
    _ => Nothing

induction : SM.SortedMap UOpId UOpNode -> RegionNode -> RegionId -> RegionKind -> Maybe UOpId
induction nm rn parent kind = do
  guard (rn.parent == Just parent && rn.kind == kind)
  [iv] <- pure rn.params | _ => Nothing
  p <- SM.lookup iv nm
  InstParam 0 _ <- pure p.instr | _ => Nothing
  guard (p.home == rn.rgnId && p.ty == TInt W64 Signed)
  pure iv

unitReturn : SM.SortedMap UOpId UOpNode -> RegionNode -> Bool
unitReturn nm rn = fromMaybe False $ do
  ret <- SM.lookup rn.term nm
  [u] <- pure ret.src | _ => Nothing
  val <- SM.lookup u nm
  pure (ret.home == rn.rgnId && ret.instr == InstReturn && val.instr == InstConst CUnit)

removeOnce : Eq a => a -> List a -> Maybe (List a)
removeOnce _ [] = Nothing
removeOnce x (y :: ys) = if x == y then Just ys else map (y ::) (removeOnce x ys)

record TensorLoop where
  constructor MkTensorLoop
  inputs  : List UOpId
  body    : RegionNode
  index   : UOpId
  element : Ty
  dtype   : TpuDType
  store   : UOpNode
  value   : UOpId

parseTensorLoop : FnGraph -> SM.SortedMap UOpId UOpNode -> UOpNode -> Maybe TensorLoop
parseTensorLoop fg nm r = do
  root <- lookupRegion fg.root fg.regions
  guard (fg.retTy == TUnit && root.kind == RgnFnBody && isNothing root.parent &&
         root.stmts == [r.nodeId] && r.home == fg.root && length fg.params == length root.params)
  InstRange ax rowR <- pure r.instr | _ => Nothing
  guard (length r.src == 1 && (ax == AxisLoop || ax == AxisGlobal))
  row <- lookupRegion rowR fg.regions
  i <- induction nm row fg.root RgnRangeBody
  guard (unitReturn nm root && unitReturn nm row)
  st <- last' row.stmts >>= (\sid => SM.lookup sid nm)
  [output, dst, value] <- pure st.src | _ => Nothing
  guard (st.home == rowR && st.instr == InstStore StoreRaw && dst == i)
  v <- SM.lookup value nm
  dt <- tensorDType v.ty
  guard (v.home == rowR && checkBuffers v.ty 0 root.params)
  inBufs <- removeOnce output root.params
  guard (length (filter (\n => n.op == OpLoad || n.op == OpArrayIndex || n.op == OpStore) fg.nodes) == length root.params)
  pure (MkTensorLoop inBufs row i v.ty dt st value)
  where
    checkBuffers : Ty -> Nat -> List UOpId -> Bool
    checkBuffers _ _ [] = True
    checkBuffers el slot (u :: us) =
      fromMaybe False (do
        p <- SM.lookup u nm
        (ty, mode) <- listNth slot fg.params
        pure (p.home == fg.root && p.instr == InstParam slot mode && p.ty == ty &&
              (ty == TLArray 1 el || ty == TArray 1 el)))
      && checkBuffers el (S slot) us

-- The only value crossing the row reduction boundary must be input[row * cols + col],
-- and the outer store must write that reduction result.
lowerRowReduce : FnGraph -> SM.SortedMap UOpId UOpNode -> UOpNode -> UOpNode -> Either TpuEmitErr KernelCore
lowerRowReduce fg nm r red = do
  Just (colsId, elDt, rKind, initLit) <- pure matchRowRed
    | Nothing => Left (ErrUnsupportedUOp OpReduce)
  rows <- staticExtent nm fg.fnName (head' r.src)
  cols <- staticExtent nm fg.fnName (Just colsId)
  let inTy  = MkShloTensorTy [rows, cols] elDt
      scTy  = MkShloTensorTy [] elDt
      outTy = MkShloTensorTy [rows] elDt
  Right (MkKernelCore [("%arg0", inTy)] outTy "%red0"
           [ ShloConst "%init0" scTy initLit
           , ShloReduce "%red0" rKind "%arg0" inTy "%init0" scTy [1] outTy ])
  where
    matchRowRed : Maybe (UOpId, TpuDType, ShloReduceKind, String)
    matchRowRed = do
      loop <- parseTensorLoop fg nm r
      [input] <- pure loop.inputs | _ => Nothing
      guard (length fg.regions == 3 && loop.value == red.nodeId &&
             red.home == loop.body.rgnId && loop.body.stmts == [red.nodeId, loop.store.nodeId])
      guard (not (tpuDTypeIsFloat loop.dtype) || (red.flags .&. nfFpContract) /= 0)
      InstReduce ac colR <- pure red.instr | _ => Nothing
      [colsId, initId] <- pure red.src | _ => Nothing
      seed <- SM.lookup initId nm
      guard (seed.ty == red.ty)
      (kind, initLit) <- parseReduceIdentity nm ac loop.dtype seed
      col <- lookupRegion colR fg.regions
      j <- induction nm col loop.body.rgnId RgnReduceBody
      ret <- SM.lookup col.term nm
      [u] <- pure ret.src | _ => Nothing
      guard (ret.home == colR && ret.instr == InstReturn)
      ld <- SM.lookup u nm
      [buf, ix] <- pure ld.src | _ => Nothing
      guard (buf == input && ld.ty == red.ty && ld.home == colR && denseIndex nm loop.index colsId j ix)
      guard ((ld.instr == InstLoad LoadBorrow && col.stmts == [u]) ||
             (ld.instr == InstArrayIndex && (null col.stmts || col.stmts == [u])))
      pure (colsId, loop.dtype, kind, initLit)

lowerBinaryMap : FnGraph -> SM.SortedMap UOpId UOpNode -> UOpNode -> Either TpuEmitErr KernelCore
lowerBinaryMap fg nm r = do
  n <- staticExtent nm fg.fnName (head' r.src)
  Just (op, dt, lhsArg, rhsArg) <- pure matchBinMap
    | Nothing => Left (ErrUnsupportedUOp OpAlu)
  let inTy = MkShloTensorTy [n] dt
  Right (MkKernelCore [("%arg0", inTy), ("%arg1", inTy)] inTy "%elem0"
           [ShloBinary "%elem0" op lhsArg rhsArg inTy])
  where
    isBodyRead : RegionId -> Ty -> UOpNode -> Bool
    isBodyRead rgn el nd =
      nd.home == rgn && nd.ty == el && (nd.instr == InstLoad LoadBorrow || nd.instr == InstArrayIndex)

    validStmts : UOpNode -> UOpNode -> UOpId -> List UOpId -> Bool
    validStmts a b stId stmts =
      case reverse stmts of
        (lastId :: preRev) =>
          let pre = reverse preRev
              noDup = case pre of [u1, u2] => u1 /= u2; _ => True
          in lastId == stId && length pre <= 2 && noDup
             && all (\u => u == a.nodeId || u == b.nodeId) pre
             && (a.op /= OpLoad || elem a.nodeId pre) && (b.op /= OpLoad || elem b.nodeId pre)
        [] => False

    matchBinMap : Maybe (ShloBinOp, TpuDType, String, String)
    matchBinMap = do
      loop <- parseTensorLoop fg nm r
      [arg0, arg1] <- pure loop.inputs | _ => Nothing
      guard (length fg.regions == 2)
      val <- SM.lookup loop.value nm
      InstAlu alu <- pure val.instr | _ => Nothing
      [x, y] <- pure val.src | _ => Nothing
      a <- SM.lookup x nm
      b <- SM.lookup y nm
      guard (isBodyRead loop.body.rgnId loop.element a && isBodyRead loop.body.rgnId loop.element b)
      (lhsArg, rhsArg) <-
        if a.src == [arg0, loop.index] && b.src == [arg1, loop.index] then Just ("%arg0", "%arg1")
        else if a.src == [arg1, loop.index] && b.src == [arg0, loop.index] then Just ("%arg1", "%arg0")
        else Nothing
      guard (validStmts a b loop.store.nodeId loop.body.stmts)
      op <- case (tpuDTypeIsFloat loop.dtype, alu) of
              (True,  AluFAdd) => Just ShloAdd
              (False, AluAdd)  => Just ShloAdd
              (True,  AluFSub) => Just ShloSub
              (False, AluSub)  => Just ShloSub
              (True,  AluFMul) => Just ShloMul
              (False, AluMul)  => Just ShloMul
              (True,  AluFDiv) => Just ShloDiv
              (_,     AluMax)  => Just ShloMax
              (_,     AluMin)  => Just ShloMin
              _                => Nothing
      pure (op, loop.dtype, lhsArg, rhsArg)

||| Classify by the loop nest before resolving sizes so a rejected dot
||| cannot be reinterpreted as a row reduction when one extent is dynamic.
public export
lowerUOpToStableHlo : FnGraph -> List IciCollective -> Either TpuEmitErr String
lowerUOpToStableHlo fg colls = do
  let nm     = foldl (\m, n => SM.insert n.nodeId n m) SM.empty fg.nodes
      ranges = filter (\n => n.op == OpRange) fg.nodes
      reds   = filter (\n => n.op == OpReduce) fg.nodes
  core <- case (ranges, reds) of
            (_ :: _ :: _, _ :: _) => lowerDenseDot fg nm
            ([r], [red])          => lowerRowReduce fg nm r red
            ([r], [])             => lowerBinaryMap fg nm r
            _                     => Left (ErrMalformedGraph ("cannot infer tensor shape extents for " ++ fg.fnName))
  (fVar, outTy, cOps) <- lowerCollectivesChecked core.outVar core.outTy 0 colls
  let fn = MkShloFunc fg.fnName core.params outTy (core.insts ++ cOps) fVar True
  Right (emitShloModule (MkShloModule fg.fnName (numPartitionsFor colls) 1 [fn]))
