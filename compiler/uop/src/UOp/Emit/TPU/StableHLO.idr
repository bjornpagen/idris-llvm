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
||| `stablehlo.all_to_all`, `stablehlo.collective_permute`) and an explicit `TpuBindingPlan`
||| carrying format `"stablehlo-text-v1"` (`"mlir"`) and rung `"emitted"`.
module UOp.Emit.TPU.StableHLO

import Data.Bits
import Data.List
import Data.List1
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.String
import UOp.Arena
import UOp.Bits
import public UOp.Emit.TPU.Types
import UOp.ExtSym
import UOp.Op
import UOp.Request
import UOp.Schedule.Contraction
import UOp.Schedule.Physical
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
  let hdr = "module " ++ formatMlirSymbol m.modName
         ++ " attributes {mhlo.num_partitions = " ++ show m.numPartitions ++ " : i32"
         ++ ", mhlo.num_replicas = " ++ show m.numReplicas ++ " : i32"
         ++ "} {"
  in finishMlir (emitMlirLine 0 "}" (foldl (\acc, f => emitShloFunc 1 f acc) (emitMlirLine 0 hdr initMlirBuilder) m.funcs))

-- 3. Collectives and physical bindings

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

refuse : String -> TpuRefusalRule -> String -> String -> Either TpuEmitErr a
refuse site rule what guid = Left (ErrUnsupported (MkTpuRefusal what site rule guid))

||| A floating-point reduction tree requires permission to reassociate.
||| Permission to fuse a multiply and add is independent.
requireReduceArith : String -> Bool -> TpuArithContract -> Either TpuEmitErr TpuArithContract
requireReduceArith _    False _                      = Right ArithExactInt
requireReduceArith site True  ArithExactInt          =
  refuse site RuleStrictFpOrder
    "integer-only arithmetic contract cannot license floating-point stablehlo.reduce"
    "supply ArithFpReassocOnly or ArithFpContractReassoc for float reduce"
requireReduceArith _    True  ArithFpReassocOnly     = Right ArithFpReassocOnly
requireReduceArith _    True  ArithFpContractReassoc = Right ArithFpContractReassoc
requireReduceArith site True  ArithFpExactOrder      =
  refuse site RuleStrictFpOrder
    "strict exact-order floating-point reduction forbids tree-reordered stablehlo.reduce"
    "allow reassociation on the reduction to authorize a parallel tree"
requireReduceArith site True  ArithFpContractOnly    =
  refuse site RuleContractWithoutReassoc
    "FMA contraction alone cannot authorize a tree-reordered stablehlo.reduce"
    "allow reassociation on the reduction"

-- A rejected step has no successor tensor. Bind the next operation to
-- the shape produced by the accepted step.
lowerCollectives : String -> TpuArithContract -> String -> ShloTensorTy -> Nat -> List IciCollective ->
                   Either TpuEmitErr (String, ShloTensorTy, List ShloInst)
lowerCollectives _ _ cur ty _ [] = Right (cur, ty, [])
lowerCollectives site arith cur ty idx (coll :: rest) = do
  let nxt = "%ici_" ++ show idx
  (op, next) <- case coll of
    CollAllReduce op _ groups channel => do
      _ <- requireReduceArith site (tpuDTypeIsFloat ty.dtype) arith
      Just _ <- pure (validReplicaGroups groups)
        | Nothing => Left (ErrMalformedGraph "all_reduce requires non-empty rectangular replica_groups")
      Right (ShloAllReduce nxt op cur ty groups channel, ty)
    CollAllToAll sd cd count _ groups channel => do
      let bad = ErrMalformedGraph "invalid all_to_all split/concat dimension or replica_groups"
      Just width <- pure (validReplicaGroups groups) | Nothing => Left bad
      unless (width == count) (Left (ErrMalformedGraph "all_to_all split_count must match replica_group size"))
      Just shape <- pure (allToAllShape ty.shape sd cd count) | Nothing => Left bad
      let out = MkShloTensorTy shape ty.dtype
      Right (ShloAllToAll nxt cur ty out sd cd count groups channel, out)
    CollCollectivePermute _ pairs channel => do
      when (null pairs) (Left (ErrMalformedGraph "collective_permute requires non-empty source_target_pairs"))
      Right (ShloCollectivePermute nxt cur ty pairs channel, ty)
    CollRemoteRdma {} => refuse site RuleUnsupportedEpilogue
      "StableHLO cannot bind remote DMA semaphores"
      "use a collective with an explicit channel and peer mapping"
  (result, final, more) <- lowerCollectives site arith nxt next (S idx) rest
  Right (result, final, op :: more)

numPartitionsFor : List IciCollective -> Nat
numPartitionsFor [] = 1
numPartitionsFor cs = S (foldl (\m, c => max m (maxDev c)) 0 cs)
  where
    maxDev : IciCollective -> Nat
    maxDev (CollAllReduce _ _ gs _)       = foldl (\m, g => foldl max m g) 0 gs
    maxDev (CollAllToAll _ _ sc _ gs _)   = max (minus sc 1) (foldl (\m, g => foldl max m g) 0 gs)
    maxDev (CollCollectivePermute _ ps _) = foldl (\m, (s, t) => max m (max s t)) 0 ps
    maxDev (CollRemoteRdma _ s d _ _)     = max s d

mkArgBinding : Nat -> String -> TpuArgRole -> ShloTensorTy -> Maybe Nat -> TpuArgBinding
mkArgBinding idx nm role ty aliasOf =
  MkTpuArgBinding idx nm role ty.dtype ty.dtype ty.shape ty.shape aliasOf 128 (mkTpuMxuPaddingNote ty.shape)

-- 4. Direct `UOp.Arena.FnGraph` -> StableHLO Lowering (Parse Once at Boundary)

-- Exact compute element-type mapping only: never coerce TF16 -> TpuBF16,
-- TF64 -> TpuF32, TPacked4 -> dense words, or mismatched integer widths/signedness.
tensorDType : Ty -> Maybe TpuDType
tensorDType (TInt W32 Signed) = Just TpuS32
tensorDType TF32              = Just TpuF32
tensorDType TBF16             = Just TpuBF16
tensorDType TF8E4M3           = Just TpuF8E4M3FN
tensorDType TF8E5M2           = Just TpuF8E5M2
tensorDType _                 = Nothing

-- Half storage is admitted separately from the arithmetic performed on it.
storageType : Ty -> Maybe TpuDType
storageType TF16 = Just TpuF16
storageType ty = tensorDType ty

staticExtentAllowZero : SM.SortedMap UOpId UOpNode -> String -> Maybe UOpId -> Either TpuEmitErr Nat
staticExtentAllowZero nm fnName mUid =
  case map viewNode (mUid >>= (\u => SM.lookup u nm)) of
    Just (ty, [], InstConst (CBits w s raw)) =>
      let v = interpBits w s raw
      in if ty == TInt w s && v >= 0
           then Right (cast v)
           else refuse fnName RuleNonStaticShape
                  "negative or ill-typed static tensor extent"
                  "supply a non-negative static 64-bit integer extent"
    _ => refuse fnName RuleNonStaticShape
           "dynamic or unresolved tensor extent in StableHLO lowering"
           "specialize extents to static non-negative integer constants before TPU emission"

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

lowerDenseDot : FnGraph -> ContractionDesc -> Bits32 -> Either ContractionReject DenseBounds ->
                Either TpuEmitErr KernelCore
lowerDenseDot fg d seed bounds = do
  if d.form /= FormDenseSingle || isJust d.rowOffSlot
    then refuse fg.fnName RuleUnsupportedEpilogue
           "contraction form (GateUp or row-offset shard) is outside single contiguous dot_general"
           "lower multi-op or sliced contractions via buildTpuSubgraphArtifact"
    else pure ()
  case d.inputRounding of
    InputExact  => pure ()
    InputViaF16 =>
      refuse fg.fnName RuleUnsupportedDType
        "explicit InputViaF16 operand rounding cannot be silently dropped by exact-input stablehlo.dot_general"
        "emit explicit f16 conversion ops via buildTpuSubgraphArtifact or use InputExact BF16/F32 inputs"
  -- The two reads can name the same backing. They occupy distinct ports.
  if length fg.params /= 3
    then refuse fg.fnName RuleMalformedIr "extra parameters on a dense product"
           "supply exactly the three buffer slots used by the contraction"
    else pure ()
  let inEl = d.inputTy
  Right layout <- pure bounds
    | Left reason => refuse fg.fnName RuleNonStaticShape (show reason)
                       "supply fixed non-negative extents and row strides"
  (rhsTrans, rhsPitch) <- case layout.rhs of
    RhsStrided isTrans pitch => Right (isTrans, pitch)
    RhsBlockedN bn =>
      refuse fg.fnName RulePackedQuantizedInput
        ("tile-blocked RHS storage [N/" ++ show bn ++ ", K, " ++ show bn
         ++ "] cannot be emitted as flat 2D stablehlo.dot_general")
        "provide contiguous 2D row-major [K, N] or transposed [N, K] RHS storage, or unpack blocked tiles via buildTpuSubgraphArtifact"
  let (BoundNat m, BoundNat n, BoundNat k) = (layout.rows, layout.cols, layout.inner)
        | _ => refuse fg.fnName RuleNonStaticShape
                 "dynamic or unresolved tensor extent in StableHLO lowering"
                 "specialize extents to static non-negative integer constants before TPU emission"
  -- The stride of a zero-element tensor cannot affect its physical signature.
  -- A nonempty result still requires its actual layout when K is zero.
  let tight : Nat -> Nat -> AffineBound -> Nat -> Bool
      tight rows cols pitch width = rows == 0 || cols == 0 || pitch == BoundNat width
  if not (tight m k layout.lhsPitch k
          && tight k n rhsPitch (if rhsTrans then k else n)
          && tight m n layout.outPitch n)
    then refuse fg.fnName RuleNonStaticShape
           "non-tight row strides cannot lower directly to contiguous stablehlo.dot_general"
           "use contiguous row strides matching extent (or explicit stablehlo.slice in subgraph)"
    else pure ()
  let storage = if d.accTy == TF32 then storageType inEl else tensorDType inEl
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
        if d.lhsSlot < d.rhsSlot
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

-- A tree can apply its padding to many lanes. Its identity comes from
-- the fold permission. Combine the caller's seed once, outside the tree.
rowTree : FoldPermission -> String -> ShloTensorTy -> ShloTensorTy ->
          Maybe (TpuArithContract, List ShloInst)
rowTree permission input view out = do
  pad <- mergeIdentity permission
  let dt = view.dtype
  (kind, combine, literal) <- case (pad, dt) of
    (AddZero, TpuS32) => Just (ShloRedAdd, ShloAdd, "0")
    (NegativeZero, _) => Just (ShloRedAdd, ShloAdd, "-0.000000e+00")
    (MulOne, _) => Just (ShloRedMul, ShloMul, if tpuDTypeIsFloat dt then "1.000000e+00" else "1")
    (DomainMax, TpuS32) => Just (ShloRedMin, ShloMin, "2147483647")
    (DomainMin, TpuS32) => Just (ShloRedMax, ShloMax, "-2147483648")
    _ => Nothing
  let scalar = MkShloTensorTy [] dt
      arith = if tpuDTypeIsFloat dt then tpuFpArithmetic (foldArithmetic permission) else ArithExactInt
  pure (arith, [ ShloConst "%identity" scalar literal
               , ShloReduce "%subtotal" kind input view "%identity" scalar [1] out
               , ShloBinary "%sum" combine "%seed" "%subtotal" out ])

-- Keep an exact, representable source seed. The tree never uses this
-- value as padding, including for the positive-zero case.
rowSeed : SM.SortedMap UOpId UOpNode -> TpuDType -> UOpNode -> Maybe String
rowSeed nm dt seed = case (seed.instr, seed.src) of
  (InstConst (CBits W32 Signed bits), []) => do
    guard (dt == TpuS32)
    pure (show (interpBits W32 Signed bits))
  (InstCast CastNumNarrow, [u]) => do
    c <- SM.lookup u nm
    InstConst (CF64 bits) <- pure c.instr | _ => Nothing
    guard (tpuDTypeIsFloat dt && c.ty == TF64)
    literal (cast bits) 0x8000000000000000 0x3FF0000000000000
  (InstCast CastBitcast, [u]) => do
    c <- SM.lookup u nm
    InstConst (CBits w s bits) <- pure c.instr | _ => Nothing
    guard (c.ty == TInt w s)
    let raw = interpBits w Unsigned bits
    case (dt, w) of
      (TpuF32, W32) => literal raw 0x80000000 0x3F800000
      (TpuBF16, W16) => literal raw 0x8000 0x3F80
      (TpuF8E5M2, W8) => literal raw 0x80 0x3C
      (TpuF8E4M3FN, W8) => literal raw 0x80 0x38
      _ => Nothing
  _ => Nothing
  where
    literal : Integer -> Integer -> Integer -> Maybe String
    literal bits negZero one =
      if bits == 0 then Just "0.000000e+00"
      else if bits == negZero then Just "-0.000000e+00"
      else if bits == one then Just "1.000000e+00"
      else Nothing

induction : RegionNode -> RegionId -> RegionKind -> Maybe UOpId
induction rn parent kind = do
  guard (rn.parent == Just parent && rn.kind == kind && null rn.decls)
  singleInduction rn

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
         root.stmts == [r.nodeId] && r.home == fg.root && null root.decls)
  InstRange ax rowR <- pure r.instr | _ => Nothing
  guard (length r.src == 1 && (ax == AxisLoop || ax == AxisGlobal))
  row <- lookupRegion rowR fg.regions
  i <- induction row fg.root RgnRangeBody
  guard (unitReturn nm root && unitReturn nm row)
  st <- last' row.stmts >>= (\sid => SM.lookup sid nm)
  [output, dst, value] <- pure st.src | _ => Nothing
  guard (st.home == rowR && st.instr == InstStore && dst == i)
  -- Dropping the destination from the inputs turns it into a fresh
  -- tensor result. A borrowed parameter cannot supply that permission.
  (_, out) <- parameterAt root output
  guard (out.argMode == Unique)
  v <- SM.lookup value nm
  dt <- tensorDType v.ty
  guard (v.home == rowR && all (\p => p.argTy == TLArray 1 v.ty || p.argTy == TArray 1 v.ty) root.args)
  inBufs <- removeOnce output root.params
  guard (length (filter (\n => n.op == OpLoad || n.op == OpArrayIndex || n.op == OpStore) fg.nodes) == length root.params)
  pure (MkTensorLoop inBufs row i v.ty dt st value)

-- The only value crossing the row reduction boundary must be input[row * cols + col],
-- and the outer store must write that reduction result.
lowerRowReduce : FnGraph -> SM.SortedMap UOpId UOpNode -> UOpNode -> UOpNode -> Either TpuEmitErr KernelCore
lowerRowReduce fg nm r red = do
  Just loop <- pure (parseTensorLoop fg nm r)
    | Nothing => refuse fg.fnName RuleUnsupportedDType
                   "row reduction has unsupported element dtype or non-canonical loop structure"
                   "use an exact TPU compute type and a single-range row reduction writing to a unique output"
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
  let Just step = viewReduction red
        | Nothing => refuse fg.fnName RuleMalformedIr "invalid row reduction" "supply a typed scalar reduction"
  let colR = step.bodyId
      colsId = step.extent
  Just seed <- pure (SM.lookup step.seed nm)
    | Nothing => refuse fg.fnName RuleMalformedIr "missing OpReduce seed node" "supply valid seed node"
  Just initLit <- pure (rowSeed nm loop.dtype seed)
    | Nothing => refuse fg.fnName RuleUnsupportedEpilogue "unsupported row reduction seed"
                   "supply a constant i32 or an exact floating zero or one"
  Just col <- pure (lookupRegion colR fg.regions)
    | Nothing => refuse fg.fnName RuleMalformedIr "missing reduction body region" "supply valid RgnReduceBody"
  Just j <- pure (induction col loop.body.rgnId RgnReduceBody)
    | Nothing => refuse fg.fnName RuleMalformedIr "invalid reduction induction variable" "use 64-bit signed induction parameter"
  Just u <- pure (returnedValue nm col)
    | Nothing => refuse fg.fnName RuleMalformedIr "invalid reduction terminator" "return a single loaded element"
  Just ld <- pure (SM.lookup u nm)
    | Nothing => refuse fg.fnName RuleMalformedIr "missing reduction body load" "load input[row * cols + col]"
  [buf, ix] <- pure ld.src
    | _ => refuse fg.fnName RuleMalformedIr "reduction load must carry [buf, idx]" "index 2D input buffer"
  let readOk = buf == input && ld.ty == red.ty && ld.home == colR
               && denseIndex nm loop.index colsId j ix
               && col.stmts == [u] && (ld.instr == InstLoad || ld.instr == InstArrayIndex)
  if not readOk
    then refuse fg.fnName RuleMalformedIr
           "row reduction body must directly load input[row * cols + col]"
           "avoid extra ops or non-dense indexing inside row reduction body"
    else pure ()
  rows <- staticExtentAllowZero nm fg.fnName (head' r.src)
  cols <- staticExtentAllowZero nm fg.fnName (Just colsId)
  let inTy  = MkShloTensorTy [rows, cols] loop.dtype
      outTy = MkShloTensorTy [rows] loop.dtype
      exact = if tpuDTypeIsFloat loop.dtype then ArithFpExactOrder else ArithExactInt
  (value, arith, steps) <- if rows == 0 || cols == 0 then Right ("%seed", exact, the (List ShloInst) [])
    else case rowTree step.permission "%arg0" inTy outTy of
      Just (policy, ops) => Right ("%sum", policy, ops)
      Nothing => case (step.combiner, loop.dtype) of
        (AcAdd, TpuF32) => Right ("%sum", exact, [ShloFoldColumns "%sum" (SliceColumns "%arg0") "%seed" rows cols])
        _ => if mayReassociate step.permission
               then refuse fg.fnName RuleUnsupportedEpilogue "no exact StableHLO padding for this reduction"
                      "use an ordered row kernel"
               else refuse fg.fnName (if mayContract step.permission then RuleContractWithoutReassoc else RuleStrictFpOrder)
                      "ordered floating reduction cannot use a StableHLO tree"
                      "use an ordered kernel or grant reduction reassociation"
  Right (MkKernelCore [inputBinding 0 inTy] (oneOutput value outTy)
           (ShloConst "%seed" outTy initLit :: steps) arith)

lowerBinaryMap : FnGraph -> SM.SortedMap UOpId UOpNode -> UOpNode -> Either TpuEmitErr KernelCore
lowerBinaryMap fg nm r = do
  n <- staticExtentAllowZero nm fg.fnName (head' r.src)
  Just (op, dt, lhsArg, rhsArg) <- pure matchBinMap
    | Nothing => refuse fg.fnName RuleUnsupportedEpilogue
                   "elementwise kernel is outside the direct StableHLO binaryMap subset"
                   "write to a unique output or compose a general graph via buildTpuSubgraphArtifact"
  let inTy  = MkShloTensorTy [n] dt
      arith = if tpuDTypeIsFloat dt then ArithFpExactOrder else ArithExactInt
  Right (MkKernelCore [inputBinding 0 inTy, inputBinding 1 inTy] (oneOutput "%elem0" inTy)
           [ShloBinary "%elem0" op lhsArg rhsArg inTy] arith)
  where
    isBodyRead : RegionId -> Ty -> UOpNode -> Bool
    isBodyRead rgn el nd =
      nd.home == rgn && nd.ty == el && (nd.instr == InstLoad || nd.instr == InstArrayIndex)

    validStmts : UOpNode -> UOpNode -> UOpId -> List UOpId -> Bool
    validStmts a b stId stmts =
      stmts == [a.nodeId, b.nodeId, stId] || stmts == [b.nodeId, a.nodeId, stId]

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
matrixRead _ True _ _ = []
matrixRead k False src view = if elem 0 view.shape then [ShloReshape "%view" "%arg0" src view] else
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
        then (the (List ShloInst) [], SliceColumns "%arg0")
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
      dense = source.offset == 0 && source.rowStride == cols && source.colStride == 1
      view = MkShloTensorTy [rows, cols] TpuF32
      src = if dense then view else MkShloTensorTy [storageSpan rows cols source.rowStride source.colStride source.offset] TpuF32
      input = if dense then "%arg0" else "%view"
      ps = [{ physicalShape := src.shape } (inputBinding 0 view)]
      out = MkShloTensorTy [rows] TpuF32
  core <- case k.action of
    ScaleMap _ factor _ =>
      Right (MkKernelCore ps (oneOutput "%scaled" view) (matrixRead source dense src view ++ scaleValue input view factor) ArithFpExactOrder)
    SumRows _ seed policy outputs =>
      let init = f32Splat "%seed" out (f64BitsToF32Bits seed)
          tree = if dense || tensorFits (matrixIndices view) then rowTree policy input view out else Nothing
          (value, arith, steps) = if empty then ("%seed", ArithFpExactOrder, the (List ShloInst) [])
            else case tree of
              Just (mode, ops) => ("%sum", mode, matrixRead source dense src view ++ ops)
              Nothing => ("%sum", ArithFpExactOrder, foldColumns source dense src rows cols)
          (results, epilogue) = sumResults value out outputs
      in Right (MkKernelCore ps results (init ++ steps ++ epilogue) arith)
  if length fg.params == S (length core.outputs)
    then Right core
    else refuse fg.fnName RuleMalformedIr "unaccounted affine kernel arguments"
           "supply one borrowed input and the distinct output buffers used by the graph"

collectResults : String -> TpuArithContract -> List1 TpuArgBinding -> List IciCollective ->
                 Either TpuEmitErr (List TpuArgBinding, List ShloInst)
collectResults _ _ (b ::: bs) [] = Right (b :: bs, [])
collectResults site arith (b ::: []) colls = do
  let (v, ty) = bindingParam b
  (out, outTy, ops) <- lowerCollectives site arith v ty 0 colls
  Right ([mkArgBinding 0 out CallerOutput outTy Nothing], ops)
collectResults site _ _ _ =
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
  if isTpuKernel checked then Right ()
    else refuse fg.fnName RuleMalformedIr "kernel planned for a different target"
           "plan the kernel for a TPU before StableHLO lowering"
  core <- case kernelForm checked of
    ArrayForm op => lowerAffine fg op
    ProductForm vc seed bounds => lowerDenseDot fg vc seed bounds
    OtherForm err => lowerTensorLoop fg err
  (outsB, cOps) <- collectResults fg.fnName core.arith core.outputs colls
  let fn    = MkShloFunc fg.fnName (map bindingParam core.inputs) (map bindingParam outsB) (core.insts ++ cOps) True
      nPart = numPartitionsFor colls
      plan  = MkTpuBindingPlan
                fg.fnName fg.fnName core.arith nPart 1 core.inputs outsB
  checkKernelStorage fn
  Right (fn, plan)

||| Lower a single `FnGraph` into both StableHLO MLIR text (`"stablehlo-text-v1"`)
||| and its explicit `TpuBindingPlan`.
public export
lowerUOpWithBindingPlan : VerifiedKernel -> List IciCollective -> Either TpuEmitErr TpuEmitArtifact
lowerUOpWithBindingPlan checked colls = do
  (fn, plan) <- lowerOneFnGraph checked colls
  let modTxt = emitShloModule (MkShloModule fn.funcName plan.numPartitions plan.numReplicas [fn])
  Right (MkTpuEmitArtifact modTxt plan)

||| Caller storage follows the tensor ABI in argument then result order.
||| Even a dot with zero output rows has a formal right-hand tensor.
||| Its full backing must fit although the graph performs no reads.
export
lowerBoundRows : VerifiedKernel -> List LaunchArg -> Either TpuEmitErr TpuEmitArtifact
lowerBoundRows checked args = do
  Right (slots, env) <- pure (bindRows checked args)
    | Left err => bad err
  artifact <- lowerUOpWithBindingPlan checked []
  let plan = artifact.bindingPlan
  (base, results) <- cover env CallerInput 0 0 slots plan.argBindings
  (_, []) <- cover env CallerOutput base 0 results plan.outBindings
    | _ => bad "unused caller storage"
  pure artifact
  where
    bad : String -> Either TpuEmitErr a
    bad msg = refuse checked.graph.fnName RuleMalformedIr msg
                "bind the ordered physical input tensors followed by distinct output tensors"

    cover : DomainEnv -> TpuArgRole -> Nat -> Nat -> List KernelParam -> List TpuArgBinding ->
            Either TpuEmitErr (Nat, List KernelParam)
    cover _ _ i _ rest [] = Right (i, rest)
    cover _ _ _ _ [] (_ :: _) = bad "missing tensor storage"
    cover env role i j (slot :: rest) (b :: bs) = do
      unless (b.role == role && b.argIndex == j && isOutputParam slot == (role == CallerOutput)
              && storageType (arrayElemTy slot.ty) == Just b.physicalDType)
             (bad ("tensor binding mismatch at " ++ slot.name))
      let bytes = tpuTensorBytes (foldl (*) 1 b.physicalShape) b.physicalDType
      Right () <- pure (env.requireBytes (AtSlot i) bytes) | Left err => bad err
      cover env role (S i) (S j) rest bs

||| Classify by the loop nest before resolving sizes so a rejected dot
||| cannot be reinterpreted as a row reduction when one extent is dynamic.
public export
lowerUOpToStableHlo : VerifiedKernel -> List IciCollective -> Either TpuEmitErr String
lowerUOpToStableHlo fg colls = map (.stableHloText) (lowerUOpWithBindingPlan fg colls)

-- 5. Whole-Program StableHLO Module & Composed Subgraph Emission (Wave 2)

hasDuplicateNames : List String -> Bool
hasDuplicateNames = go SS.empty
  where
    go : SS.SortedSet String -> List String -> Bool
    go _ [] = False
    go seen (x :: xs) = SS.contains x seen || go (SS.insert x seen) xs

||| Lower multiple `FnGraph`s into a single whole-program StableHLO `module @modName`
||| alongside its `TpuBindingPlan`.
||| The last function in `fns` is treated as the module's primary entry binding
||| (or the only function when `fns` is a singleton).
public export
lowerModuleToStableHlo : String -> List VerifiedKernel -> List IciCollective -> Either TpuEmitErr TpuEmitArtifact
lowerModuleToStableHlo modName [] _ =
  refuse modName RuleMalformedIr "cannot emit empty StableHLO module" "supply at least one FnGraph"
lowerModuleToStableHlo modName fns@(first :: more) colls = do
  let hw = targetKey (kernelTarget first)
  unless (all (\k => targetKey (kernelTarget k) == hw) more)
    (refuse modName RuleMalformedIr "mixed device plans in StableHLO module"
       "schedule all functions for the same TPU profile")
  if hasDuplicateNames (map (\k => k.graph.fnName) fns)
    then refuse modName RuleMalformedIr
           "duplicate function names inside whole-program StableHLO module"
           "assign distinct fnName values to each FnGraph in the module"
    else pure ()
  -- Other functions' permissions never change the entry point's contract.
  (shloFns, entry) <- lowerAll fns
  let modPlan = { moduleName := modName } entry
      modTxt = emitShloModule (MkShloModule modName entry.numPartitions entry.numReplicas shloFns)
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
validateSubgraphInst site arith (ShloAllReduce _ _ _ ty _ _) = do
  _ <- requireReduceArith site (tpuDTypeIsFloat ty.dtype) arith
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
      shloM  = MkShloModule sp.moduleName nPart nRepl allFuncs
      modTxt = emitShloModule shloM
      plan   = MkTpuBindingPlan
                 sp.moduleName sp.entryFunc.funcName sp.arithContract nPart nRepl
                 (toArgBindings 0 sp.inputParams)
                 (toArgBindings 0 sp.outputParams)
  Right (MkTpuEmitArtifact modTxt plan)
  where
    validateAllFuncs : List ShloFunc -> Either TpuEmitErr ()
    validateAllFuncs []        = Right ()
    validateAllFuncs (f :: fs) = do validateSubgraphFunc sp.arithContract f; validateAllFuncs fs
