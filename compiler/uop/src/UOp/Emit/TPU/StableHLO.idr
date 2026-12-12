-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure-Idris `%default total` plain-text StableHLO MLIR emitter targeting
||| Google TPU via `libtpu.so` / PJRT with zero MLIR C++ dependencies.
|||
||| Emits whole-program `module @...` containing one or more `func.func`
||| definitions, `stablehlo.dot_general` (with batching dims, zero-copy
||| transposed RHS contracting dims, and type-safe precision/algorithm policy),
||| `stablehlo.gather`, `stablehlo.broadcast_in_dim`, `stablehlo.convert`,
||| `stablehlo.reshape`, `stablehlo.transpose`, `stablehlo.slice`,
||| `stablehlo.reduce`, 3D-torus ICI collectives (`stablehlo.all_reduce`,
||| `stablehlo.all_to_all`, `stablehlo.collective_permute`), Mosaic dispatch
||| (`stablehlo.custom_call @tpu_custom_call`), and an explicit `TpuBindingPlan`
||| carrying format `"stablehlo-text-v1"` (`"mlir"`) and rung `"emitted"`.
module UOp.Emit.TPU.StableHLO

import Data.Bits
import Data.List
import Data.List1
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.String
import UOp.Arena
import UOp.Bits
import public UOp.Emit.TPU.Types
import UOp.ExtSym
import UOp.Op
import UOp.Proof.TpuV7
import UOp.Schedule.Contraction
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
data ShloBinOp
  = ShloAdd
  | ShloSub
  | ShloMul
  | ShloDiv
  | ShloMax
  | ShloMin
  | ShloAnd
  | ShloOr
  | ShloXor
  | ShloShiftRightLogical
  | ShloShiftLeft

public export
shloBinOpName : ShloBinOp -> String
shloBinOpName ShloAdd               = "stablehlo.add"
shloBinOpName ShloSub               = "stablehlo.subtract"
shloBinOpName ShloMul               = "stablehlo.multiply"
shloBinOpName ShloDiv               = "stablehlo.divide"
shloBinOpName ShloMax               = "stablehlo.maximum"
shloBinOpName ShloMin               = "stablehlo.minimum"
shloBinOpName ShloAnd               = "stablehlo.and"
shloBinOpName ShloOr                = "stablehlo.or"
shloBinOpName ShloXor               = "stablehlo.xor"
shloBinOpName ShloShiftRightLogical = "stablehlo.shift_right_logical"
shloBinOpName ShloShiftLeft         = "stablehlo.shift_left"

public export
data ShloReduceKind = ShloRedAdd | ShloRedMax | ShloRedMin | ShloRedMul

public export
shloReduceOpName : ShloReduceKind -> String
shloReduceOpName ShloRedAdd = "stablehlo.add"
shloReduceOpName ShloRedMax = "stablehlo.maximum"
shloReduceOpName ShloRedMin = "stablehlo.minimum"
shloReduceOpName ShloRedMul = "stablehlo.multiply"

||| Closed StableHLO `dot_general` precision / algorithm policy.
||| Makes the illegal StableHLO C26 combination (explicit `dot_algorithm` paired
||| with non-`DEFAULT` `precision_config`) unrepresentable by type.
public export
data ShloDotPrecision
  = DotPrecDefault
  | DotPrecHigh
  | DotPrecHighest
  | DotPrecAlgorithm TpuDType TpuDType TpuDType Bool

public export
Eq ShloDotPrecision where
  DotPrecDefault                  == DotPrecDefault                  = True
  DotPrecHigh                     == DotPrecHigh                     = True
  DotPrecHighest                  == DotPrecHighest                  = True
  DotPrecAlgorithm l1 r1 a1 imp1  == DotPrecAlgorithm l2 r2 a2 imp2  =
    l1 == l2 && r1 == r2 && a1 == a2 && imp1 == imp2
  _                               == _                               = False

||| Select the StableHLO precision policy matching the declared arithmetic
||| contract and operand/accumulator dtypes:
||| - F32 operands require an explicit F32 algorithm. A precision preference
|||   leaves the backend free to approximate the product with narrower inputs.
||| - `bf16 x bf16 -> f32` pins exact `bf16 -> f32` accumulation with
|||   `allow_imprecise_accumulation = false` and `[DEFAULT, DEFAULT]`.
||| - Native `bf16 -> bf16`, `f8 -> f32`, and exact `i32` use `[DEFAULT, DEFAULT]`.
public export
defaultDotPrecision : TpuArithContract -> TpuDType -> TpuDType -> TpuDType -> ShloDotPrecision
defaultDotPrecision ArithExactInt _       _       _      = DotPrecDefault
defaultDotPrecision _             TpuF32  TpuF32  TpuF32 = DotPrecAlgorithm TpuF32 TpuF32 TpuF32 False
defaultDotPrecision _             TpuBF16 TpuBF16 TpuF32 = DotPrecAlgorithm TpuBF16 TpuBF16 TpuF32 False
defaultDotPrecision _             _       _       _      = DotPrecDefault

||| Structured `stablehlo.gather` dimension numbers and slice sizes.
public export
record ShloGatherDims where
  constructor MkShloGatherDims
  offsetDims         : List Nat
  collapsedSliceDims : List Nat
  startIndexMap      : List Nat
  indexVectorDim     : Nat
  sliceSizes         : List Nat
  indicesAreSorted   : Bool

public export
Eq ShloGatherDims where
  a == b = a.offsetDims == b.offsetDims
        && a.collapsedSliceDims == b.collapsedSliceDims
        && a.startIndexMap == b.startIndexMap
        && a.indexVectorDim == b.indexVectorDim
        && a.sliceSizes == b.sliceSizes
        && a.indicesAreSorted == b.indicesAreSorted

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
shloReduceInitLit ShloRedMax TpuS64      = "-9223372036854775808"
shloReduceInitLit ShloRedMax TpuU32      = "0"
shloReduceInitLit ShloRedMax TpuI4Packed = "-8"
shloReduceInitLit ShloRedMax TpuF32      = "0xFF800000"
shloReduceInitLit ShloRedMax TpuBF16     = "0xFF80"
shloReduceInitLit ShloRedMax TpuF16      = "0xFC00"
shloReduceInitLit ShloRedMax TpuF8E5M2   = "0xFC"
shloReduceInitLit ShloRedMax TpuF8E4M3FN = "-4.480000e+02"
shloReduceInitLit ShloRedMin TpuS32      = "2147483647"
shloReduceInitLit ShloRedMin TpuS64      = "9223372036854775807"
shloReduceInitLit ShloRedMin TpuU32      = "4294967295"
shloReduceInitLit ShloRedMin TpuI4Packed = "7"
shloReduceInitLit ShloRedMin TpuF32      = "0x7F800000"
shloReduceInitLit ShloRedMin TpuBF16     = "0x7F80"
shloReduceInitLit ShloRedMin TpuF16      = "0x7C00"
shloReduceInitLit ShloRedMin TpuF8E5M2   = "0x7C"
shloReduceInitLit ShloRedMin TpuF8E4M3FN = "4.480000e+02"

-- A strict row fold needs one column at a time. A zero column stride
-- permits sharing the same gathered vector across every iteration.
public export
data ShloColumns
  = SliceColumns String
  | RepeatColumn String
  | GatherColumns String ShloTensorTy String String

public export
data ShloInst : Type where
  ShloConst             : (res : String) -> (ty : ShloTensorTy) -> (lit : String) -> ShloInst
  ShloIota              : (res : String) -> (ty : ShloTensorTy) -> (axis : Nat) -> ShloInst
  ShloBitcast           : (res, src : String) -> (srcTy, dstTy : ShloTensorTy) -> ShloInst
  ShloFoldColumns       : (res : String) -> ShloColumns -> (seed : String) -> (rows, cols : Nat) -> ShloInst
  ShloDotGeneral        : (res : String) -> (lhs : String) -> (lhsTy : ShloTensorTy) ->
                          (rhs : String) -> (rhsTy : ShloTensorTy) -> (outTy : ShloTensorTy) ->
                          (lhsContract : List Nat) -> (rhsContract : List Nat) ->
                          (lhsBatch : List Nat) -> (rhsBatch : List Nat) ->
                          (prec : ShloDotPrecision) -> ShloInst
  ShloUnary             : (res : String) -> (op : ShloUnaryOp) -> (src : String) ->
                          (ty : ShloTensorTy) -> ShloInst
  ShloBinary            : (res : String) -> (op : ShloBinOp) -> (lhs : String) ->
                          (rhs : String) -> (ty : ShloTensorTy) -> ShloInst
  ShloConvert           : (res : String) -> (src : String) -> (srcTy : ShloTensorTy) ->
                          (dstTy : ShloTensorTy) -> ShloInst
  ShloBroadcastInDim    : (res : String) -> (src : String) -> (srcTy : ShloTensorTy) ->
                          (dstTy : ShloTensorTy) -> (dims : List Nat) -> ShloInst
  ShloReshape           : (res : String) -> (src : String) -> (srcTy : ShloTensorTy) ->
                          (dstTy : ShloTensorTy) -> ShloInst
  ShloTranspose         : (res : String) -> (src : String) -> (srcTy : ShloTensorTy) ->
                          (dstTy : ShloTensorTy) -> (perm : List Nat) -> ShloInst
  ShloSlice             : (res : String) -> (src : String) -> (srcTy : ShloTensorTy) ->
                          (dstTy : ShloTensorTy) -> (starts : List Nat) ->
                          (limits : List Nat) -> (strides : List Nat) -> ShloInst
  ShloGather            : (res : String) -> (operand : String) -> (operandTy : ShloTensorTy) ->
                          (indices : String) -> (indicesTy : ShloTensorTy) ->
                          (outTy : ShloTensorTy) -> (dims : ShloGatherDims) -> ShloInst
  ShloReduce            : (res : String) -> (kind : ShloReduceKind) -> (src : String) ->
                          (srcTy : ShloTensorTy) -> (initVal : String) -> (initTy : ShloTensorTy) ->
                          (dims : List Nat) -> (outTy : ShloTensorTy) -> ShloInst
  ShloCall              : (res : List String) -> (callee : String) ->
                          (args : List (String, ShloTensorTy)) ->
                          (retTys : List ShloTensorTy) -> ShloInst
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

||| Function inside a StableHLO module, supporting single- or multi-result returns
||| (e.g. caller outputs paired with updated mutable state).
public export
record ShloFunc where
  constructor MkShloFunc
  funcName : String
  params   : List (String, ShloTensorTy)
  results  : List (String, ShloTensorTy)
  body     : List ShloInst
  isPublic : Bool

||| Convenience constructor for single-result `ShloFunc`.
public export
mkSingleResultFunc : String -> List (String, ShloTensorTy) -> ShloTensorTy ->
                     List ShloInst -> String -> Bool -> ShloFunc
mkSingleResultFunc nm ps rTy bd rVal pub =
  MkShloFunc nm ps [(rVal, rTy)] bd pub

||| Optional target-generation metadata attached to a StableHLO module.
||| Portable modules (`TargetGenericTpu`) never bake one generation's MXU size
||| into module attributes; `TpuKernel`-derived modules retain `TargetIronwoodV7`.
public export
data ShloModuleTarget
  = TargetGenericTpu
  | TargetIronwoodV7 TpuV7Profile

public export
record ShloModule where
  constructor MkShloModule
  modName       : String
  numPartitions : Nat
  numReplicas   : Nat
  target        : ShloModuleTarget
  funcs         : List ShloFunc

-- 2. Plain-Text StableHLO MLIR Serializer

formatNatList : List Nat -> String
formatNatList xs = "[" ++ joinWith ", " (map show xs) ++ "]"

formatI64Array : List Nat -> String
formatI64Array [] = "array<i64>"
formatI64Array xs = "array<i64: " ++ joinWith ", " (map show xs) ++ ">"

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

formatDotPrecisionAttrs : ShloDotPrecision -> String
formatDotPrecisionAttrs DotPrecDefault =
  ", precision_config = [#stablehlo<precision DEFAULT>, #stablehlo<precision DEFAULT>]"
formatDotPrecisionAttrs DotPrecHigh =
  ", precision_config = [#stablehlo<precision HIGH>, #stablehlo<precision HIGH>]"
formatDotPrecisionAttrs DotPrecHighest =
  ", precision_config = [#stablehlo<precision HIGHEST>, #stablehlo<precision HIGHEST>]"
formatDotPrecisionAttrs (DotPrecAlgorithm lP rP aP allowImp) =
  ", precision_config = [#stablehlo<precision DEFAULT>, #stablehlo<precision DEFAULT>]"
  ++ ", algorithm = #stablehlo.dot_algorithm<lhs_precision_type = " ++ tpuDTypeName lP
  ++ ", rhs_precision_type = " ++ tpuDTypeName rP
  ++ ", accumulation_type = " ++ tpuDTypeName aP
  ++ ", lhs_component_count = 1, rhs_component_count = 1, num_primitive_operations = 1"
  ++ ", allow_imprecise_accumulation = " ++ (if allowImp then "true" else "false") ++ ">"

channelHandleAttr : Nat -> String
channelHandleAttr Z  = ""
channelHandleAttr ch = ", channel_handle = #stablehlo.channel_handle<handle = " ++ show ch ++ ", type = 1>"

formatResultSig : List ShloTensorTy -> String
formatResultSig []  = "()"
formatResultSig [t] = formatShloTy t
formatResultSig ts  = "(" ++ joinWith ", " (map formatShloTy ts) ++ ")"

gatherLine : String -> String -> ShloTensorTy -> String -> ShloTensorTy -> ShloTensorTy -> ShloGatherDims -> String
gatherLine res opnd opndTy idx idxTy outTy d =
  res ++ " = \"stablehlo.gather\"(" ++ opnd ++ ", " ++ idx ++ ") {"
    ++ "dimension_numbers = #stablehlo.gather<"
    ++ "offset_dims = " ++ formatNatList d.offsetDims
    ++ ", collapsed_slice_dims = " ++ formatNatList d.collapsedSliceDims
    ++ ", start_index_map = " ++ formatNatList d.startIndexMap
    ++ ", index_vector_dim = " ++ show d.indexVectorDim ++ ">"
    ++ ", indices_are_sorted = " ++ (if d.indicesAreSorted then "true" else "false")
    ++ ", slice_sizes = " ++ formatI64Array d.sliceSizes
    ++ "} : (" ++ formatShloTy opndTy ++ ", " ++ formatShloTy idxTy ++ ") -> " ++ formatShloTy outTy

columnGather : ShloGatherDims
columnGather = MkShloGatherDims [] [0] [0] 1 [1] False

foldRead : ShloColumns -> Nat -> Nat -> String -> (String, List String)
foldRead (RepeatColumn values) _ _ _ = (values, [])
foldRead (SliceColumns src) rows cols zero =
  let col = formatShloTy (MkShloTensorTy [rows, 1] TpuF32)
      matrix = formatShloTy (MkShloTensorTy [rows, cols] TpuF32)
      acc = formatShloTy (MkShloTensorTy [rows] TpuF32)
  in ("%values",
       [ "%slice = \"stablehlo.dynamic_slice\"(" ++ src ++ ", " ++ zero ++ ", %column)"
         ++ " {slice_sizes = " ++ formatI64Array [rows, 1] ++ "} : (" ++ matrix
         ++ ", tensor<i64>, tensor<i64>) -> " ++ col
       , "%values = stablehlo.reshape %slice : (" ++ col ++ ") -> " ++ acc ])
foldRead (GatherColumns src ty offsets stride) rows _ _ =
  let ix = MkShloTensorTy [rows] TpuS64
      vec = formatShloTy ix
  in ("%values",
       [ "%delta = stablehlo.multiply %column, " ++ stride ++ " : tensor<i64>"
       , "%shift = stablehlo.broadcast_in_dim %delta, dims = [] : (tensor<i64>) -> " ++ vec
       , "%indices = stablehlo.add " ++ offsets ++ ", %shift : " ++ vec
       , gatherLine "%values" src ty "%indices" ix (MkShloTensorTy [rows] TpuF32) columnGather ])

emitShloInst : Nat -> ShloInst -> MlirBuilder -> MlirBuilder
emitShloInst ind (ShloConst res ty lit) b =
  emitMlirLine ind (res ++ " = stablehlo.constant dense<" ++ lit ++ "> : " ++ formatShloTy ty) b
emitShloInst ind (ShloIota res ty axis) b =
  emitMlirLine ind (res ++ " = \"stablehlo.iota\"() {iota_dimension = " ++ show axis
                    ++ " : i64} : () -> " ++ formatShloTy ty) b
emitShloInst ind (ShloBitcast res src srcTy dstTy) b =
  emitMlirLine ind (res ++ " = \"stablehlo.bitcast_convert\"(" ++ src ++ ") : ("
                    ++ formatShloTy srcTy ++ ") -> " ++ formatShloTy dstTy) b
emitShloInst ind (ShloFoldColumns res src seed rows cols) b =
  let scalar = "tensor<i64>"
      acc = formatShloTy (MkShloTensorTy [rows] TpuF32)
      pair = scalar ++ ", " ++ acc
      args = "^bb0(%column: " ++ scalar ++ ", %carry: " ++ acc ++ "):"
      zero = res ++ "_zero"
      one = res ++ "_step"
      limit = res ++ "_limit"
      (values, read) = foldRead src rows cols zero
  in emitMlirLines ind
       ([ zero ++ " = stablehlo.constant dense<0> : " ++ scalar
       , one ++ " = stablehlo.constant dense<1> : " ++ scalar
       , limit ++ " = stablehlo.constant dense<" ++ show cols ++ "> : " ++ scalar
       , res ++ "_end, " ++ res ++ " = \"stablehlo.while\"(" ++ zero ++ ", " ++ seed ++ ") ({"
       , "  " ++ args
       , "    %more = \"stablehlo.compare\"(%column, " ++ limit
         ++ ") {comparison_direction = #stablehlo<comparison_direction LT>} : (tensor<i64>, tensor<i64>) -> tensor<i1>"
       , "    stablehlo.return %more : tensor<i1>"
       , "}, {"
       , "  " ++ args ] ++ map ("    " ++) read ++
       [ "    %total = stablehlo.add %carry, " ++ values ++ " : " ++ acc
       , "    %next = stablehlo.add %column, " ++ one ++ " : " ++ scalar
       , "    stablehlo.return %next, %total : " ++ pair
       , "}) : (" ++ pair ++ ") -> (" ++ pair ++ ")" ]) b
emitShloInst ind (ShloDotGeneral res lhs lhsTy rhs rhsTy outTy lCon rCon lBatch rBatch prec) b =
  let line = res ++ " = \"stablehlo.dot_general\"(" ++ lhs ++ ", " ++ rhs ++ ") {"
          ++ "dot_dimension_numbers = #stablehlo.dot<lhs_batching_dimensions = " ++ formatNatList lBatch
          ++ ", rhs_batching_dimensions = " ++ formatNatList rBatch
          ++ ", lhs_contracting_dimensions = " ++ formatNatList lCon
          ++ ", rhs_contracting_dimensions = " ++ formatNatList rCon ++ ">"
          ++ formatDotPrecisionAttrs prec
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
emitShloInst ind (ShloReshape res src srcTy dstTy) b =
  emitMlirLine ind (res ++ " = stablehlo.reshape " ++ src ++ " : (" ++ formatShloTy srcTy ++ ") -> " ++ formatShloTy dstTy) b
emitShloInst ind (ShloTranspose res src srcTy dstTy perm) b =
  emitMlirLine ind (res ++ " = stablehlo.transpose " ++ src ++ ", dims = " ++ formatNatList perm
                    ++ " : (" ++ formatShloTy srcTy ++ ") -> " ++ formatShloTy dstTy) b
emitShloInst ind (ShloSlice res src srcTy dstTy starts limits strides) b =
  emitMlirLine ind (res ++ " = \"stablehlo.slice\"(" ++ src ++ ") {"
                    ++ "start_indices = " ++ formatI64Array starts
                    ++ ", limit_indices = " ++ formatI64Array limits
                    ++ ", strides = " ++ formatI64Array strides
                    ++ "} : (" ++ formatShloTy srcTy ++ ") -> " ++ formatShloTy dstTy) b
emitShloInst ind (ShloGather res opnd opndTy idx idxTy outTy d) b =
  emitMlirLine ind (gatherLine res opnd opndTy idx idxTy outTy d) b
emitShloInst ind (ShloReduce res kind src srcTy initVal initTy dims outTy) b =
  let scalarTy = formatShloTy initTy
  in emitMlirLines ind
       [ res ++ " = \"stablehlo.reduce\"(" ++ src ++ ", " ++ initVal ++ ") ({"
       , "  ^bb0(%lhs: " ++ scalarTy ++ ", %rhs: " ++ scalarTy ++ "):"
       , "    %acc = " ++ shloReduceOpName kind ++ " %lhs, %rhs : " ++ scalarTy
       , "    stablehlo.return %acc : " ++ scalarTy
       , "}) {dimensions = " ++ formatI64Array dims ++ "} : (" ++ formatShloTy srcTy
         ++ ", " ++ scalarTy ++ ") -> " ++ formatShloTy outTy ] b
emitShloInst ind (ShloCall res callee args retTys) b =
  let argNames = joinWith ", " (map Builtin.fst args)
      argTys   = joinWith ", " (map (\(_, t) => formatShloTy t) args)
      lhsPfx   = case res of
                   [] => ""
                   rs => joinWith ", " rs ++ " = "
  in emitMlirLine ind (lhsPfx ++ "func.call " ++ formatMlirSymbol callee ++ "(" ++ argNames ++ ") : ("
                       ++ argTys ++ ") -> " ++ formatResultSig retTys) b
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
  let vis     = if fn.isPublic then "public " else "private "
      pStr    = joinWith ", " (map (\(nm, t) => nm ++ ": " ++ formatShloTy t) fn.params)
      retSig  = case fn.results of
                  []         => ""
                  [(_, t)]   => " -> " ++ formatShloTy t
                  rs         => " -> (" ++ joinWith ", " (map (\(_, t) => formatShloTy t) rs) ++ ")"
      retLine = case fn.results of
                  []         => "return"
                  [(v, t)]   => "return " ++ v ++ " : " ++ formatShloTy t
                  rs         => "return " ++ joinWith ", " (map Builtin.fst rs)
                                ++ " : " ++ joinWith ", " (map (\(_, t) => formatShloTy t) rs)
      b1      = emitMlirLine ind ("func.func " ++ vis ++ formatMlirSymbol fn.funcName ++ "(" ++ pStr ++ ")" ++ retSig ++ " {") b
      b2      = foldl (\acc, inst => emitShloInst (S ind) inst acc) b1 fn.body
      b3      = emitMlirLine (S ind) retLine b2
  in emitMlirLine ind "}" b3

||| Emit a complete PJRT-compatible plain-text StableHLO MLIR module string.
public export
emitShloModule : ShloModule -> String
emitShloModule m =
  let extraAttrs = case m.target of
        TargetGenericTpu => ""
        TargetIronwoodV7 prof =>
          ", tpu.target = \"" ++ prof.archName ++ "\""
          ++ ", tpu.tensor_cores = " ++ show prof.tensorCores ++ " : i32"
          ++ ", tpu.sparse_cores = " ++ show prof.sparseCores ++ " : i32"
          ++ ", tpu.mxu_dim = " ++ show prof.mxuDim ++ " : i32"
          ++ ", tpu.mxu_subtile_dim = " ++ show prof.subTileDim ++ " : i32"
          ++ ", tpu.vreg_shape = [" ++ show prof.sublanes ++ ", " ++ show prof.lanes ++ "]"
          ++ ", tpu.vmem_per_core_bytes = " ++ show prof.vmemPerCoreBytes ++ " : i64"
          ++ ", tpu.ici_bw_gbs = " ++ show prof.iciBwGBs ++ " : i32"
      hdr = "module " ++ formatMlirSymbol m.modName
         ++ " attributes {mhlo.num_partitions = " ++ show m.numPartitions ++ " : i32"
         ++ ", mhlo.num_replicas = " ++ show m.numReplicas ++ " : i32"
         ++ extraAttrs ++ "} {"
  in finishMlir (emitMlirLine 0 "}" (foldl (\acc, f => emitShloFunc 1 f acc) (emitMlirLine 0 hdr initMlirBuilder) m.funcs))

-- 3. Collectives, Epilogues, and `TpuKernel` -> PJRT StableHLO + Binding Plan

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
  let lhsTy    = MkShloTensorTy [k.mDim, k.kDim] k.inDType
      rhsTy    = MkShloTensorTy [k.kDim, k.nDim] k.inDType
      accTy    = MkShloTensorTy [k.mDim, k.nDim] k.accDType
      fnParams = [("%arg0", lhsTy), ("%arg1", rhsTy)] ++
                 (case k.epilogue of TpuEpiBiasAdd nm => [(biasArgName nm, accTy)]; _ => [])
      arith    = if tpuDTypeIsFloat k.inDType || tpuDTypeIsFloat k.accDType
                   then ArithFpContractReassoc else ArithExactInt
      dotPrec  = defaultDotPrecision arith k.inDType k.inDType k.accDType
      dotOp    = ShloDotGeneral "%dot_acc" "%arg0" lhsTy "%arg1" rhsTy accTy [1] [0] [] [] dotPrec
      (epiVar, epiOps) = emitEpilogueInsts k.epilogue "%dot_acc" accTy
      (iciVar, postTy, iciOps) = emitCollectivesTotal epiVar accTy 0 k.iciCollectives
      outTy    = MkShloTensorTy postTy.shape k.outDType
      (finVar, cvtOps) =
        if postTy.dtype == k.outDType
          then (iciVar, the (List ShloInst) [])
          else ("%out_cast", [ShloConvert "%out_cast" iciVar postTy outTy])
      mainFn   = mkSingleResultFunc "main" fnParams outTy ([dotOp] ++ epiOps ++ iciOps ++ cvtOps) finVar True
      bcfg     = "{\"kernel\":\"" ++ escapeMlirString k.kernelName
              ++ "\",\"arch\":\"tpu7x\",\"layers\":" ++ show (layerCount k.layers)
              ++ ",\"mxu_dim\":" ++ show v7MxuDim
              ++ ",\"tile_m\":" ++ show k.tileM ++ ",\"tile_n\":" ++ show k.tileN ++ ",\"tile_k\":" ++ show k.tileK
              ++ ",\"vmem_peak_bytes\":" ++ show (peakVmemBytes k.vmemPlan.plan) ++ "}"
      callOp   = ShloTpuCustomCall "%mosaic_out" k.kernelName fnParams outTy bcfg
      dispFn   = mkSingleResultFunc (k.kernelName ++ "_mosaic_dispatch") fnParams outTy [callOp] "%mosaic_out" True
  in MkShloModule k.kernelName (numPartitionsFor k.iciCollectives) 1 (TargetIronwoodV7 k.profile) [mainFn, dispFn]

public export
emitTpuKernelStableHlo : TpuKernel -> String
emitTpuKernelStableHlo = emitShloModule . buildTpuKernelShloModule

mkArgBinding : Nat -> String -> TpuArgRole -> ShloTensorTy -> Maybe Nat -> TpuArgBinding
mkArgBinding idx nm role ty aliasOf =
  MkTpuArgBinding idx nm role ty.dtype ty.dtype ty.shape ty.shape aliasOf 128 (mkTpuMxuPaddingNote ty.shape)

||| Build the explicit `TpuBindingPlan` (`RungEmitted`, `"stablehlo-text-v1"` / `"mlir"`)
||| for a verified `TpuKernel`.
public export
buildTpuKernelBindingPlan : TpuKernel -> TpuBindingPlan
buildTpuKernelBindingPlan k =
  let m       = buildTpuKernelShloModule k
      lhsTy   = MkShloTensorTy [k.mDim, k.kDim] k.inDType
      rhsTy   = MkShloTensorTy [k.kDim, k.nDim] k.inDType
      accTy   = MkShloTensorTy [k.mDim, k.nDim] k.accDType
      outTy   = case head' m.funcs >>= (\f => head' f.results) of
                  Just (_, t) => t
                  Nothing     => MkShloTensorTy [k.mDim, k.nDim] k.outDType
      biasB   = case k.epilogue of
                  TpuEpiBiasAdd nm => [mkArgBinding 2 (biasArgName nm) ReadOnlyWeight accTy Nothing]
                  _                => []
      argsB   = [ mkArgBinding 0 "%arg0" CallerInput lhsTy Nothing
                , mkArgBinding 1 "%arg1" ReadOnlyWeight rhsTy Nothing
                ] ++ biasB
      outB    = [mkArgBinding 0 "%out0" CallerOutput outTy Nothing]
      arith   = if tpuDTypeIsFloat k.inDType || tpuDTypeIsFloat k.accDType
                  then ArithFpContractReassoc else ArithExactInt
  in MkTpuBindingPlan
       k.kernelName "main" FormatStableHloTextV1 (tpuPjrtFormatName FormatStableHloTextV1)
       RungEmitted arith m.numPartitions m.numReplicas argsB outB defaultTpuMxuPolicyNote

public export
emitTpuKernelArtifact : TpuKernel -> TpuEmitArtifact
emitTpuKernelArtifact k = MkTpuEmitArtifact (emitTpuKernelStableHlo k) (buildTpuKernelBindingPlan k)

-- 4. Direct `UOp.Arena.FnGraph` -> StableHLO Lowering (Parse Once at Boundary)

refuse : String -> TpuRefusalRule -> String -> String -> Either TpuEmitErr a
refuse site rule what guid = Left (ErrUnsupported (MkTpuRefusal what site rule guid))

-- Exact compute element-type mapping only: never coerce TF16 -> TpuBF16,
-- TF64 -> TpuF32, TPacked4 -> dense words, or mismatched integer widths/signedness.
tensorDType : Ty -> Maybe TpuDType
tensorDType (TInt W32 Signed) = Just TpuS32
tensorDType TF32              = Just TpuF32
tensorDType TBF16             = Just TpuBF16
tensorDType TF8E4M3           = Just TpuF8E4M3FN
tensorDType TF8E5M2           = Just TpuF8E5M2
tensorDType _                 = Nothing

staticExtentAllowZero : SM.SortedMap UOpId UOpNode -> String -> Maybe UOpId -> Either TpuEmitErr Nat
staticExtentAllowZero nm fnName mUid =
  case mUid >>= (\u => SM.lookup u nm) of
    Just (MkUOpNode _ _ ty _ [] (InstConst (CBits w s raw))) =>
      let v = interpBits w s raw
      in if ty == TInt w s && v >= 0
           then Right (cast v)
           else refuse fnName RuleNonStaticShape
                  "negative or ill-typed static tensor extent"
                  "supply a non-negative static 64-bit integer extent"
    _ => refuse fnName RuleNonStaticShape
           "dynamic or unresolved tensor extent in StableHLO lowering"
           "specialize extents to static non-negative integer constants before TPU emission"

||| Enforce strict separation between `nfFpContract` (512, FMA contraction only)
||| and `nfReduceReassoc` (4096, K-reduction reordering) for `stablehlo.dot_general`.
||| Float `dot_general` on TPU MXU contracts mul+add AND reorders the K reduction,
||| so BOTH flags are required; exact integer `i32` contractions are associative
||| by algebra and need neither flag.
requireDotArith : String -> Bool -> TpuArithContract -> Either TpuEmitErr TpuArithContract
requireDotArith _    False _ = Right ArithExactInt
requireDotArith site True  ArithExactInt =
  refuse site RuleStrictFpOrder
    "integer-only arithmetic contract cannot license floating-point stablehlo.dot_general"
    "supply ArithFpContractReassoc (both nfFpContract 512 and nfReduceReassoc 4096) for float dot_general"
requireDotArith site True  ArithFpExactOrder =
  refuse site RuleStrictFpOrder
    "strict exact-order floating-point contraction cannot lower to unordered stablehlo.dot_general"
    "set both nfFpContract (512) and nfReduceReassoc (4096) on OpReduce to authorize MXU FMA contraction and K-reduction reordering"
requireDotArith site True  ArithFpContractOnly =
  refuse site RuleContractWithoutReassoc
    "nfFpContract (512) authorizes FMA contraction only, not K-reduction reordering in stablehlo.dot_general"
    "also set nfReduceReassoc (4096) on OpReduce to authorize MXU dot_general K-reduction reordering"
requireDotArith site True  ArithFpReassocOnly =
  refuse site RuleReassocWithoutContract
    "nfReduceReassoc (4096) alone forbids multiply-add contraction performed by TPU MXU stablehlo.dot_general"
    "also set nfFpContract (512) alongside nfReduceReassoc (4096) on OpReduce to authorize MXU dot_general"
requireDotArith _    True  ArithFpContractReassoc = Right ArithFpContractReassoc

||| Enforce strict separation between `nfFpContract` (512) and `nfReduceReassoc`
||| (4096) for tree-reordered `stablehlo.reduce`. Parallel `stablehlo.reduce` has
||| no multiply-add contraction and requires `nfReduceReassoc` (4096) on floats;
||| `nfFpContract` (512) alone NEVER authorizes reduction tree reordering.
requireReduceArith : String -> Bool -> TpuArithContract -> Either TpuEmitErr TpuArithContract
requireReduceArith _    False _                      = Right ArithExactInt
requireReduceArith site True  ArithExactInt          =
  refuse site RuleStrictFpOrder
    "integer-only arithmetic contract cannot license floating-point stablehlo.reduce"
    "supply ArithFpReassocOnly or ArithFpContractReassoc (nfReduceReassoc 4096) for float reduce"
requireReduceArith _    True  ArithFpReassocOnly     = Right ArithFpReassocOnly
requireReduceArith _    True  ArithFpContractReassoc = Right ArithFpContractReassoc
requireReduceArith site True  ArithFpExactOrder      =
  refuse site RuleStrictFpOrder
    "strict exact-order floating-point reduction forbids tree-reordered stablehlo.reduce"
    "set nfReduceReassoc (4096) on OpReduce to authorize associative parallel reduction"
requireReduceArith site True  ArithFpContractOnly    =
  refuse site RuleContractWithoutReassoc
    "nfFpContract (512) authorizes FMA contraction only, not tree-reordered stablehlo.reduce"
    "set nfReduceReassoc (4096) on OpReduce (nfFpContract alone does not authorize reduction reordering)"

record KernelCore where
  constructor MkKernelCore
  inputs     : List TpuArgBinding
  outputs    : List1 TpuArgBinding
  insts      : List ShloInst
  arith      : TpuArithContract

inputBinding : Nat -> ShloTensorTy -> TpuArgBinding
inputBinding slot ty = mkArgBinding slot ("%arg" ++ show slot) CallerInput ty Nothing

-- The signature names exactly the physical tensor that must be supplied.
-- A strided logical matrix can consume only a prefix of its backing array.
bindingParam : TpuArgBinding -> (String, ShloTensorTy)
bindingParam b = (b.argName, MkShloTensorTy b.physicalShape b.physicalDType)

oneOutput : String -> ShloTensorTy -> List1 TpuArgBinding
oneOutput name ty = mkArgBinding 0 name CallerOutput ty Nothing ::: []

-- Emit rounded bits directly to preserve signed zero and avoid another
-- decimal rounding of the source literal.
f32Splat : String -> ShloTensorTy -> Bits32 -> List ShloInst
f32Splat name ty bits =
  let raw = MkShloTensorTy [] TpuU32
      scalar = MkShloTensorTy [] TpuF32
      payload = name ++ "_bits"
      rounded = name ++ "_rounded"
  in [ ShloConst payload raw (show bits)
     , ShloBitcast rounded payload raw scalar
     , ShloBroadcastInDim name rounded scalar ty [] ]

-- The half input path represents an explicit widening in the product body.
-- Keep the physical parameter shape and precision separate from the dot.
dotInput : String -> String -> ShloTensorTy -> (String, ShloTensorTy, List ShloInst)
dotInput name arg ty =
  if ty.dtype == TpuF16
    then let wide = MkShloTensorTy ty.shape TpuF32
         in (name, wide, [ShloConvert name arg ty wide])
    else (arg, ty, [])

lowerDenseDot : FnGraph -> VerifiedContraction -> Bits32 -> Either ContractionReject DenseBounds ->
                Either TpuEmitErr KernelCore
lowerDenseDot fg vc seed bounds = do
  let d = vc.desc
  if vc.form /= FormDenseSingle || isJust d.rowOffSlot
    then refuse fg.fnName RuleUnsupportedEpilogue
           "contraction form (GateUp or row-offset shard) is outside single contiguous dot_general"
           "lower multi-op or sliced contractions via buildTpuSubgraphArtifact"
    else pure ()
  case vc.inputRounding of
    InputExact  => pure ()
    InputViaF16 =>
      refuse fg.fnName RuleUnsupportedDType
        "explicit InputViaF16 operand rounding cannot be silently dropped by exact-input stablehlo.dot_general"
        "emit explicit f16 conversion ops via buildTpuSubgraphArtifact or use InputExact BF16/F32 inputs"
  rhsTrans <- case vc.rhsStorage of
    RhsStrided isTrans _ => Right isTrans
    RhsBlockedN bn =>
      refuse fg.fnName RulePackedQuantizedInput
        ("tile-blocked RHS storage [N/" ++ show bn ++ ", K, " ++ show bn
         ++ "] cannot be emitted as flat 2D stablehlo.dot_general")
        "provide contiguous 2D row-major [K, N] or transposed [N, K] RHS storage, or unpack blocked tiles via buildTpuSubgraphArtifact"
  -- The parser ties each slot to its root parameter. Read ownership in
  -- operand order since any of the three slots can be the output.
  let modes = map (\sl => map snd (listNth sl fg.params))
                  [d.lhs.bufSlot, d.rhs.bufSlot, d.outBufSlot]
  if length fg.params /= 3 || modes /= [Just Borrow, Just Borrow, Just Unique]
    then refuse fg.fnName RuleMalformedIr
           "dense contraction requires two borrowed inputs and a unique output"
           "supply exactly the three distinct buffer slots used by the contraction"
    else pure ()
  let inEl = reprElemTy d.lhs.repr
  Right layout <- pure bounds
    | Left reason => refuse fg.fnName RuleNonStaticShape (show reason)
                       "supply fixed non-negative extents and row strides"
  let (BoundNat m, BoundNat n, BoundNat k) = (layout.rows, layout.cols, layout.inner)
        | _ => refuse fg.fnName RuleNonStaticShape
                 "dynamic or unresolved tensor extent in StableHLO lowering"
                 "specialize extents to static non-negative integer constants before TPU emission"
  -- The stride of a zero-element tensor cannot affect its physical signature.
  -- A nonempty result still requires its actual layout when K is zero.
  let tight : Nat -> Nat -> AffineBound -> Nat -> Bool
      tight rows cols pitch width = rows == 0 || cols == 0 || pitch == BoundNat width
  if not (tight m k layout.lhsPitch k
          && tight k n layout.rhsPitch (if rhsTrans then k else n)
          && tight m n layout.outPitch n)
    then refuse fg.fnName RuleNonStaticShape
           "non-tight row strides cannot lower directly to contiguous stablehlo.dot_general"
           "use contiguous row strides matching extent (or explicit stablehlo.slice in subgraph)"
    else pure ()
  let storage = case (inEl, d.accTy) of
                  (TF16, TF32) => Just TpuF16
                  _ => tensorDType inEl
  Just inDt <- pure storage
    | Nothing => refuse fg.fnName RuleUnsupportedDType
                   ("unsupported TPU compute input dtype " ++ show inEl)
                   "supply an exact compute type or f16 storage with explicit f32 multiplication"
  Just accDt <- pure (tensorDType d.accTy)
    | Nothing => refuse fg.fnName RuleUnsupportedDType
                   ("unsupported TPU accumulator dtype " ++ show d.accTy)
                   "use exact TPU accumulator types (f32, bf16, f8E4M3FN, f8E5M2, or signed i32)"
  Just outDt <- pure (tensorDType d.outTy)
    | Nothing => refuse fg.fnName RuleUnsupportedDType
                   ("unsupported TPU output dtype " ++ show d.outTy)
                   "use exact TPU output types (f32, bf16, f8E4M3FN, f8E5M2, or signed i32)"
  let lhsTy   = MkShloTensorTy [m, k] inDt
      rhsTy   = if rhsTrans then MkShloTensorTy [n, k] inDt else MkShloTensorTy [k, n] inDt
      rhsCon  : List Nat = if rhsTrans then [1] else [0]
      accTy   = MkShloTensorTy [m, n] accDt
      outTy   = MkShloTensorTy [m, n] outDt
      (ps, lhsArg, rhsArg) =
        if d.lhs.bufSlot < d.rhs.bufSlot
          then ([inputBinding 0 lhsTy, inputBinding 1 rhsTy], "%arg0", "%arg1")
          else ([inputBinding 0 rhsTy, inputBinding 1 lhsTy], "%arg1", "%arg0")
      isFp = tpuDTypeIsFloat inDt || tpuDTypeIsFloat accDt || tpuDTypeIsFloat outDt
  -- The verified product admits only exact positive zero for non-F32
  -- accumulators. Materialize that identity at the declared precision.
  (arith, steps) <- if m == 0 || n == 0 || k == 0
    then let seedOps = if accDt == TpuF32
                         then f32Splat "%dot0" accTy seed
                         else [ShloConst "%dot0" accTy (tpuDTypeZeroLit accDt)]
         in Right (if isFp then ArithFpExactOrder else ArithExactInt, seedOps)
    else do
      arith <- requireDotArith fg.fnName isFp (tpuFpArithmetic d.fpContract)
      if seed /= 0 then refuse fg.fnName RuleUnsupportedEpilogue
        "a nonempty stablehlo.dot_general cannot carry this reduction seed"
        "use a +0 seed or an ordered product kernel"
        else pure ()
      let (lhs, lt, lOps) = dotInput "%lhs" lhsArg lhsTy
          (rhs, rt, rOps) = dotInput "%rhs" rhsArg rhsTy
          prec = defaultDotPrecision arith lt.dtype rt.dtype accDt
          dot = ShloDotGeneral "%dot0" lhs lt rhs rt accTy [1] rhsCon [] [] prec
      Right (arith, lOps ++ rOps ++ [dot])
  let (outVar, insts) = if accDt == outDt
        then ("%dot0", steps)
        else ("%dot_cast", steps ++ [ShloConvert "%dot_cast" "%dot0" accTy outTy])
  Right (MkKernelCore ps (oneOutput outVar outTy) insts arith)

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
  Just loop <- pure (parseTensorLoop fg nm r)
    | Nothing => refuse fg.fnName RuleUnsupportedDType
                   "row reduction has unsupported element dtype or non-canonical loop structure"
                   "use exact TPU compute types (f32, bf16, f8E4M3FN, f8E5M2, signed i32) and a canonical single-range row reduction"
  [input] <- pure loop.inputs
    | _ => refuse fg.fnName RuleMalformedIr
             "row reduction must take exactly 1 input buffer and 1 output buffer"
             "supply (input, output) array parameters"
  if length fg.regions /= 3 || loop.value /= red.nodeId
     || red.home /= loop.body.rgnId || loop.body.stmts /= [red.nodeId, loop.store.nodeId]
    then refuse fg.fnName RuleMalformedIr
           "row reduction body must contain only the OpReduce and output OpStore"
           "keep row reduction region free of extra statements"
    else pure ()
  let isFp  = tpuDTypeIsFloat loop.dtype
      arith = if isFp then tpuFpArithmetic (parseFpContract red.flags) else ArithExactInt
  _ <- requireReduceArith fg.fnName isFp arith
  InstReduce ac colR <- pure red.instr
    | _ => refuse fg.fnName RuleMalformedIr "expected InstReduce in row reduction" "use OpReduce"
  [colsId, initId] <- pure red.src
    | _ => refuse fg.fnName RuleMalformedIr "OpReduce must carry [cols, init] operands" "supply static extent and identity seed"
  Just seed <- pure (SM.lookup initId nm)
    | Nothing => refuse fg.fnName RuleMalformedIr "missing OpReduce seed node" "supply valid seed node"
  if seed.ty /= red.ty
    then refuse fg.fnName RuleUnsupportedDType "OpReduce seed type mismatches reduction result type" "match seed and reduction dtypes"
    else pure ()
  Just (rKind, initLit) <- pure (parseReduceIdentity nm ac loop.dtype seed)
    | Nothing => refuse fg.fnName RuleUnsupportedEpilogue
                   ("reduction seed is not a valid identity for " ++ show loop.dtype)
                   "seed stablehlo.reduce with the exact algebraic identity for the target dtype (finite min/max for f8E4M3FN)"
  Just col <- pure (lookupRegion colR fg.regions)
    | Nothing => refuse fg.fnName RuleMalformedIr "missing reduction body region" "supply valid RgnReduceBody"
  Just j <- pure (induction nm col loop.body.rgnId RgnReduceBody)
    | Nothing => refuse fg.fnName RuleMalformedIr "invalid reduction induction variable" "use 64-bit signed induction parameter"
  Just ret <- pure (SM.lookup col.term nm)
    | Nothing => refuse fg.fnName RuleMalformedIr "missing reduction return terminator" "terminate reduction body with OpReturn"
  [u] <- pure ret.src
    | _ => refuse fg.fnName RuleMalformedIr "reduction return must carry single value" "return loaded element"
  if ret.home /= colR || ret.instr /= InstReturn
    then refuse fg.fnName RuleMalformedIr "invalid reduction terminator" "terminate reduction body with InstReturn"
    else pure ()
  Just ld <- pure (SM.lookup u nm)
    | Nothing => refuse fg.fnName RuleMalformedIr "missing reduction body load" "load input[row * cols + col]"
  [buf, ix] <- pure ld.src
    | _ => refuse fg.fnName RuleMalformedIr "reduction load must carry [buf, idx]" "index 2D input buffer"
  let readOk = buf == input && ld.ty == red.ty && ld.home == colR
               && denseIndex nm loop.index colsId j ix
               && ((ld.instr == InstLoad LoadBorrow && col.stmts == [u])
                   || (ld.instr == InstArrayIndex && (null col.stmts || col.stmts == [u])))
  if not readOk
    then refuse fg.fnName RuleMalformedIr
           "row reduction body must directly load input[row * cols + col]"
           "avoid extra ops or non-dense indexing inside row reduction body"
    else pure ()
  rows <- staticExtentAllowZero nm fg.fnName (head' r.src)
  cols <- staticExtentAllowZero nm fg.fnName (Just colsId)
  let inTy  = MkShloTensorTy [rows, cols] loop.dtype
      scTy  = MkShloTensorTy [] loop.dtype
      outTy = MkShloTensorTy [rows] loop.dtype
  Right (MkKernelCore [inputBinding 0 inTy] (oneOutput "%red0" outTy)
           [ ShloConst "%init0" scTy initLit
           , ShloReduce "%red0" rKind "%arg0" inTy "%init0" scTy [1] outTy ]
           arith)

lowerBinaryMap : FnGraph -> SM.SortedMap UOpId UOpNode -> UOpNode -> Either TpuEmitErr KernelCore
lowerBinaryMap fg nm r = do
  n <- staticExtentAllowZero nm fg.fnName (head' r.src)
  Just (op, dt, lhsArg, rhsArg) <- pure matchBinMap
    | Nothing => refuse fg.fnName RuleUnsupportedEpilogue
                   "elementwise kernel is outside the direct StableHLO binaryMap subset"
                   "compose general elementwise graphs via buildTpuSubgraphArtifact"
  let inTy  = MkShloTensorTy [n] dt
      arith = if tpuDTypeIsFloat dt then ArithFpExactOrder else ArithExactInt
  Right (MkKernelCore [inputBinding 0 inTy, inputBinding 1 inTy] (oneOutput "%elem0" inTy)
           [ShloBinary "%elem0" op lhsArg rhsArg inTy] arith)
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

rowOffsets : AffineRead -> ShloTensorTy -> List ShloInst
rowOffsets k ix =
  [ ShloIota "%i" ix 0
  , ShloConst "%rs" ix (show k.rowStride)
  , ShloConst "%base" ix (show k.offset)
  , ShloBinary "%ri" ShloMul "%i" "%rs" ix
  , ShloBinary "%offsets" ShloAdd "%ri" "%base" ix ]

-- Signed byte addressing applies to physical tensors, including temporary
-- indices. A logical view can be larger than any one tensor in the program.
tensorFits : ShloTensorTy -> Bool
tensorFits ty =
  let limit : Nat = 0x7FFFFFFFFFFFFFFF in
  all (<= limit) ty.shape && tpuTensorBytes (foldl (*) 1 ty.shape) ty.dtype <= limit

matrixIndices : ShloTensorTy -> ShloTensorTy
matrixIndices view = MkShloTensorTy view.shape TpuS64

-- Only maps and tree reductions require a matrix of indices.
matrixRead : AffineRead -> Bool -> ShloTensorTy -> ShloTensorTy -> List ShloInst
matrixRead _ True src view = [ShloReshape "%view" "%arg0" src view]
matrixRead k False src view =
  let ix = matrixIndices view
  in rowOffsets k ix ++
     [ ShloIota "%j" ix 1, ShloConst "%cs" ix (show k.colStride)
     , ShloBinary "%cj" ShloMul "%j" "%cs" ix
     , ShloBinary "%indices" ShloAdd "%offsets" "%cj" ix
     , ShloGather "%view" "%arg0" src "%indices" ix view
         (MkShloGatherDims [] [0] [0] 2 [1] False) ]

foldColumns : AffineRead -> Bool -> ShloTensorTy -> Nat -> Nat -> List ShloInst
foldColumns k dense src rows cols =
  let ix = MkShloTensorTy [rows] TpuS64
      (setup, source) = if dense
        then ([ShloReshape "%view" "%arg0" src (MkShloTensorTy [rows, cols] TpuF32)], SliceColumns "%view")
        else if k.colStride == 0
          then (rowOffsets k ix ++
                 [ShloGather "%values" "%arg0" src "%offsets" ix (MkShloTensorTy [rows] TpuF32) columnGather],
                RepeatColumn "%values")
          else (rowOffsets k ix ++ [ShloConst "%cs" (MkShloTensorTy [] TpuS64) (show k.colStride)],
                GatherColumns "%arg0" src "%offsets" "%cs")
  in setup ++ [ShloFoldColumns "%sum" source "%seed" rows cols]

scaleValue : String -> ShloTensorTy -> Bits64 -> List ShloInst
scaleValue value ty factor =
  f32Splat "%factor" ty (f64BitsToF32Bits factor) ++ [ShloBinary "%scaled" ShloMul value "%factor" ty]

-- The second result consumes exactly the first fold. The output order
-- follows parameter order even when the stores occur in reverse order.
sumResults : String -> ShloTensorTy -> SumOutput -> (List1 TpuArgBinding, List ShloInst)
sumResults value ty (SumOnly _) = (oneOutput value ty, [])
sumResults value ty (ScaledOnly factor _) = (oneOutput "%scaled" ty, scaleValue value ty factor)
sumResults value ty (SumAndScaled raw factor scaled) =
  let (lhs, rhs) = if raw < scaled then (value, "%scaled") else ("%scaled", value)
  in (mkArgBinding 0 lhs CallerOutput ty Nothing ::: [mkArgBinding 1 rhs CallerOutput ty Nothing],
      scaleValue value ty factor)

lowerAffine : FnGraph -> ArrayKernel -> Either TpuEmitErr KernelCore
lowerAffine fg k = do
  source <- case k.action of
    ScaleMap x _ _ => Right x
    SumRows (ReadRows x) _ _ _ => Right x
    SumRows (SegmentedRows {}) _ _ _ =>
      refuse fg.fnName RuleIndexedOperand "row offsets and gathered sample indices require a segmented fold"
        "use an ordered CPU, Metal or PTX row kernel for ragged segments"
  (BoundNat rows, BoundNat cols) <- pure (k.rows, source.cols)
    | _ => refuse fg.fnName RuleNonStaticShape "parametric affine view in a static StableHLO function"
             "specialize the runtime dimensions before requesting StableHLO"
  let empty = rows == 0 || cols == 0
      dense = empty || (source.offset == 0 && source.rowStride == cols && source.colStride == 1)
      src = MkShloTensorTy [storageSpan rows cols source.rowStride source.colStride source.offset] TpuF32
      view = MkShloTensorTy [rows, cols] TpuF32
      ps = [{ physicalShape := src.shape } (inputBinding 0 view)]
      out = MkShloTensorTy [rows] TpuF32
  core <- case k.action of
    ScaleMap _ factor _ =>
      let read = matrixRead source dense src view
      in Right (MkKernelCore ps (oneOutput "%scaled" view) (read ++ scaleValue "%view" view factor) ArithFpExactOrder)
    SumRows _ seed policy outputs =>
      let init = f32Splat "%seed" out (f64BitsToF32Bits seed)
          scalar = MkShloTensorTy [] TpuF32
          -- Reassociation permits a tree only if its read can be represented.
          -- Its identity can occur repeatedly, so apply the seed once outside.
          tree = policy.allowReassoc && (dense || tensorFits (matrixIndices view))
          (value, arith, steps) = if empty then ("%seed", ArithFpExactOrder, the (List ShloInst) [])
            else if tree
            then ("%sum", tpuFpArithmetic policy, matrixRead source dense src view ++
                 [ ShloConst "%identity" scalar "-0.000000e+00"
                 , ShloReduce "%subtotal" ShloRedAdd "%view" view "%identity" scalar [1] out
                 , ShloBinary "%sum" ShloAdd "%seed" "%subtotal" out ])
            else ("%sum", ArithFpExactOrder, foldColumns source dense src rows cols)
          (results, epilogue) = sumResults value out outputs
      in Right (MkKernelCore ps results (init ++ steps ++ epilogue) arith)
  if length fg.params == S (length core.outputs)
    then Right core
    else refuse fg.fnName RuleMalformedIr "unaccounted affine kernel arguments"
           "supply one borrowed input and the distinct output buffers used by the graph"

collectResults : String -> List1 TpuArgBinding -> List IciCollective ->
                 Either TpuEmitErr (List TpuArgBinding, List ShloInst)
collectResults _ (b ::: bs) [] = Right (b :: bs, [])
collectResults _ (b ::: []) colls = do
  let (v, ty) = bindingParam b
  (out, outTy, ops) <- lowerCollectivesChecked v ty 0 colls
  Right ([mkArgBinding 0 out CallerOutput outTy Nothing], ops)
collectResults site _ _ =
  refuse site RuleUnsupportedEpilogue "collective target is ambiguous for multiple results"
    "bind each collective to its result in a composed StableHLO subgraph"

-- Only the remaining tensor primitives need a target-local node index.
lowerTensorLoop : FnGraph -> ContractionReject -> Either TpuEmitErr KernelCore
lowerTensorLoop fg err =
  let (nm, ranges, reds) = foldl collect (SM.empty, [], []) fg.nodes in
  case (ranges, reds) of
    ([r], [red]) => lowerRowReduce fg nm r red
    ([r], []) => lowerBinaryMap fg nm r
    ([_, _], []) => refuse fg.fnName RuleUnsupportedEpilogue (show err)
                      "supply a complete strided scale map with one output"
    (_ :: _ :: _, _ :: _) => case err of
      RejectUnsupportedEpilogue why => refuse fg.fnName RuleUnsupportedEpilogue why
        "supply a single product reduction with a known seed"
      reason => refuse fg.fnName RuleMalformedIr (show reason)
        "supply direct dense operands or lower explicit gathers and unpacking before the product"
    _ => refuse fg.fnName RuleMalformedIr
           ("cannot classify tensor loop nest for " ++ fg.fnName)
           "supply a dense contraction, row reduction, or binary elementwise map"
  where
    collect : (SM.SortedMap UOpId UOpNode, List UOpNode, List UOpNode) -> UOpNode ->
              (SM.SortedMap UOpId UOpNode, List UOpNode, List UOpNode)
    collect (m, rs, ds) n =
      let next = SM.insert n.nodeId n m in
      case n.op of
        OpRange => (next, n :: rs, ds)
        OpReduce => (next, rs, n :: ds)
        _ => (next, rs, ds)

-- Source spans describe accesses. The emitted signature also names unused
-- inputs, and a compact broadcast need never materialize its logical matrix.
checkKernelStorage : ShloFunc -> Either TpuEmitErr ()
checkKernelStorage fn = do
  traverse_ (check . snd) (fn.params ++ fn.results)
  traverse_ temporary fn.body
  where
    check : ShloTensorTy -> Either TpuEmitErr ()
    check ty =
      if tensorFits ty
        then Right ()
        else refuse fn.funcName RuleNonStaticShape
               (formatShloTy ty ++ " exceeds signed 64-bit tensor addressing")
               "use a smaller physical tensor or an ordered row fold"

    -- The index grid bounds each gather. A conversion can widen either
    -- side of a dot, and all-to-all can increase a single dimension.
    temporary : ShloInst -> Either TpuEmitErr ()
    temporary (ShloIota _ ty _) = check ty
    temporary (ShloConvert _ _ src dst) = check src *> check dst
    temporary (ShloAllToAll _ _ _ ty _ _ _ _ _) = check ty
    temporary _ = Right ()

lowerOneFnGraph : VerifiedKernel -> List IciCollective -> Either TpuEmitErr (ShloFunc, TpuBindingPlan)
lowerOneFnGraph checked colls = do
  let fg = checked.graph
  core <- case kernelForm checked of
    ArrayForm op => lowerAffine fg op
    ProductForm vc seed bounds => lowerDenseDot fg vc seed bounds
    OtherForm err => lowerTensorLoop fg err
  (outsB, cOps) <- collectResults fg.fnName core.outputs colls
  let fn    = MkShloFunc fg.fnName (map bindingParam core.inputs) (map bindingParam outsB) (core.insts ++ cOps) True
      nPart = numPartitionsFor colls
      plan  = MkTpuBindingPlan
                fg.fnName fg.fnName FormatStableHloTextV1 (tpuPjrtFormatName FormatStableHloTextV1)
                RungEmitted core.arith nPart 1 core.inputs outsB defaultTpuMxuPolicyNote
  checkKernelStorage fn
  Right (fn, plan)

||| Lower a single `FnGraph` into both StableHLO MLIR text (`"stablehlo-text-v1"`)
||| and its explicit `TpuBindingPlan` (always `RungEmitted`).
public export
lowerUOpWithBindingPlan : VerifiedKernel -> List IciCollective -> Either TpuEmitErr TpuEmitArtifact
lowerUOpWithBindingPlan checked colls = do
  (fn, plan) <- lowerOneFnGraph checked colls
  let modTxt = emitShloModule (MkShloModule fn.funcName plan.numPartitions plan.numReplicas TargetGenericTpu [fn])
  Right (MkTpuEmitArtifact modTxt plan)

||| Classify by the loop nest before resolving sizes so a rejected dot
||| cannot be reinterpreted as a row reduction when one extent is dynamic.
public export
lowerUOpToStableHlo : VerifiedKernel -> List IciCollective -> Either TpuEmitErr String
lowerUOpToStableHlo fg colls = map (.stableHloText) (lowerUOpWithBindingPlan fg colls)

-- 5. Whole-Program StableHLO Module & Composed Subgraph Emission (Wave 2)

hasDuplicateNames : List String -> Bool
hasDuplicateNames []        = False
hasDuplicateNames (x :: xs) = elem x xs || hasDuplicateNames xs

||| Lower multiple `FnGraph`s into a single whole-program StableHLO `module @modName`
||| alongside its `TpuBindingPlan` (`FormatStableHloTextV1`, `RungEmitted`).
||| The last function in `fns` is treated as the module's primary entry binding
||| (or the only function when `fns` is a singleton).
public export
lowerModuleToStableHlo : String -> List VerifiedKernel -> List IciCollective -> Either TpuEmitErr TpuEmitArtifact
lowerModuleToStableHlo modName [] _ =
  refuse modName RuleMalformedIr "cannot emit empty StableHLO module" "supply at least one FnGraph"
lowerModuleToStableHlo modName fns colls = do
  if hasDuplicateNames (map (\k => k.graph.fnName) fns)
    then refuse modName RuleMalformedIr
           "duplicate function names inside whole-program StableHLO module"
           "assign distinct fnName values to each FnGraph in the module"
    else pure ()
  -- Other functions' permissions never change the entry point's contract.
  (shloFns, entry) <- lowerAll fns
  let modPlan = { moduleName := modName } entry
      modTxt = emitShloModule (MkShloModule modName entry.numPartitions entry.numReplicas TargetGenericTpu shloFns)
  Right (MkTpuEmitArtifact modTxt modPlan)
  where
    lowerAll : List VerifiedKernel -> Either TpuEmitErr (List ShloFunc, TpuBindingPlan)
    lowerAll [] = refuse modName RuleMalformedIr "empty StableHLO module" "supply a verified kernel"
    lowerAll [g] = do
      (fn, plan) <- lowerOneFnGraph g colls
      Right ([fn], plan)
    lowerAll (g :: gs) = do
      (fn, _) <- lowerOneFnGraph g []
      (rest, entry) <- lowerAll gs
      Right (fn :: rest, entry)

||| Explicit parameter/output binding descriptor for whole-program composed subgraphs
||| (supports tied-weight `aliasOf`, `ReadOnlyWeight`, `MutableState`, `CallerInput`,
||| `CallerOutput`, and distinct logical vs physical dtype/shape metadata).
public export
record TpuSubgraphParam where
  constructor MkTpuSubgraphParam
  name          : String
  role          : TpuArgRole
  logicalDType  : TpuDType
  physicalDType : TpuDType
  logicalShape  : List Nat
  physicalShape : List Nat
  aliasOf       : Maybe Nat
  alignBytes    : Nat

||| Complete whole-program StableHLO subgraph specification (multiple composed
||| functions inside one `module @...`) verified once at the emitter boundary.
public export
record TpuSubgraphSpec where
  constructor MkTpuSubgraphSpec
  moduleName    : String
  entryFunc     : ShloFunc
  helperFuncs   : List ShloFunc
  arithContract : TpuArithContract
  numPartitions : Nat
  numReplicas   : Nat
  inputParams   : List TpuSubgraphParam
  outputParams  : List TpuSubgraphParam

isRawPackedDType : TpuDType -> Bool
isRawPackedDType TpuI4Packed = True
isRawPackedDType TpuU32      = True
isRawPackedDType _           = False

validateSubgraphInst : String -> TpuArithContract -> ShloInst -> Either TpuEmitErr ()
validateSubgraphInst site arith (ShloDotGeneral _ _ lhsTy _ rhsTy outTy _ _ _ _ _) = do
  if isRawPackedDType lhsTy.dtype || isRawPackedDType rhsTy.dtype || isRawPackedDType outTy.dtype
    then refuse site RulePackedQuantizedInput
           "stablehlo.dot_general cannot operate directly on packed integer storage words (i4/ui32)"
           "emit explicit gather + bit extraction + codebook conversion + scaling before dot_general"
    else pure ()
  let isFp = tpuDTypeIsFloat lhsTy.dtype || tpuDTypeIsFloat rhsTy.dtype || tpuDTypeIsFloat outTy.dtype
  _ <- requireDotArith site isFp arith
  pure ()
validateSubgraphInst site arith (ShloReduce _ _ _ srcTy _ _ _ outTy) = do
  let isFp = tpuDTypeIsFloat srcTy.dtype || tpuDTypeIsFloat outTy.dtype
  _ <- requireReduceArith site isFp arith
  pure ()
validateSubgraphInst _ _ _ = pure ()

validateSubgraphFunc : TpuArithContract -> ShloFunc -> Either TpuEmitErr ()
validateSubgraphFunc arith fn = go fn.body
  where
    go : List ShloInst -> Either TpuEmitErr ()
    go []        = Right ()
    go (i :: is) = do validateSubgraphInst fn.funcName arith i; go is

validateAliases : String -> Bool -> Nat -> List TpuSubgraphParam -> Either TpuEmitErr ()
validateAliases site allowSelf totalInputs = go 0
  where
    go : Nat -> List TpuSubgraphParam -> Either TpuEmitErr ()
    go _ [] = Right ()
    go idx (p :: ps) =
      case p.aliasOf of
        Nothing => go (S idx) ps
        Just target =>
          if target < totalInputs && (allowSelf || target /= idx)
            then go (S idx) ps
            else refuse site RuleMalformedIr
                   ("invalid aliasOf target " ++ show target ++ " for parameter " ++ p.name)
                   "aliasOf must reference a valid existing input parameter index (and a distinct index for input-to-input aliasing)"

validateParamShapeList : String -> List (String, ShloTensorTy) -> List TpuSubgraphParam -> Either TpuEmitErr ()
validateParamShapeList _ [] [] = Right ()
validateParamShapeList site ((fnArg, ty) :: fs) (p :: ps) =
  if ty.dtype == p.logicalDType && ty.shape == p.logicalShape
    then validateParamShapeList site fs ps
    else refuse site RuleMalformedIr
           ("binding plan mismatch on " ++ fnArg ++ " vs " ++ p.name)
           "ensure TpuSubgraphParam logical dtype and shape match the entry ShloFunc signature"
validateParamShapeList site _ _ =
  refuse site RuleMalformedIr
    "entry ShloFunc arity does not match TpuSubgraphSpec bindings"
    "provide one TpuSubgraphParam per entry function parameter/result"

toArgBindings : Nat -> List TpuSubgraphParam -> List TpuArgBinding
toArgBindings _   []        = []
toArgBindings idx (p :: ps) =
  MkTpuArgBinding idx p.name p.role p.logicalDType p.physicalDType
    p.logicalShape p.physicalShape p.aliasOf (max 1 p.alignBytes)
    (mkTpuMxuPaddingNote p.logicalShape)
  :: toArgBindings (S idx) ps

||| Verify and emit a whole-program composed StableHLO module (`helperFuncs ++ [entryFunc]`)
||| together with its explicit `TpuBindingPlan` (`"stablehlo-text-v1"`, `"mlir"`, `"emitted"`).
||| Enforces:
||| - Zero duplicate function names
||| - Exact entry signature / binding-plan agreement and valid `aliasOf` targets
||| - Strict `TpuArithContract` permission gate on every `dot_general` and `reduce`
||| - Prohibition of dense `dot_general` over raw packed integer storage words.
public export
buildTpuSubgraphArtifact : TpuSubgraphSpec -> Either TpuEmitErr TpuEmitArtifact
buildTpuSubgraphArtifact sp = do
  let allFuncs = sp.helperFuncs ++ [sp.entryFunc]
  if hasDuplicateNames (map (.funcName) allFuncs)
    then refuse sp.moduleName RuleMalformedIr
           "duplicate function names inside composed StableHLO subgraph"
           "give every helper function and the entry function unique names"
    else pure ()
  validateParamShapeList sp.entryFunc.funcName sp.entryFunc.params sp.inputParams
  validateParamShapeList sp.entryFunc.funcName sp.entryFunc.results sp.outputParams
  validateAliases sp.entryFunc.funcName False (length sp.inputParams) sp.inputParams
  validateAliases sp.entryFunc.funcName True  (length sp.inputParams) sp.outputParams
  validateAllFuncs allFuncs
  let nPart  = max 1 sp.numPartitions
      nRepl  = max 1 sp.numReplicas
      shloM  = MkShloModule sp.moduleName nPart nRepl TargetGenericTpu allFuncs
      modTxt = emitShloModule shloM
      plan   = MkTpuBindingPlan
                 sp.moduleName sp.entryFunc.funcName
                 FormatStableHloTextV1 (tpuPjrtFormatName FormatStableHloTextV1)
                 RungEmitted sp.arithContract nPart nRepl
                 (toArgBindings 0 sp.inputParams)
                 (toArgBindings 0 sp.outputParams)
                 defaultTpuMxuPolicyNote
  Right (MkTpuEmitArtifact modTxt plan)
  where
    validateAllFuncs : List ShloFunc -> Either TpuEmitErr ()
    validateAllFuncs []        = Right ()
    validateAllFuncs (f :: fs) = do validateSubgraphFunc sp.arithContract f; validateAllFuncs fs
