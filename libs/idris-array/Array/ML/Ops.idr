-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Ordinary typed array contractions, row reductions, and inspectable
||| declarative execution plans over `Array.ML.View` and `Array.ML.Contract`.
|||
||| Every numerical operation executes a genuine, total, left-to-right indexed
||| fold over `Array.Core`, with zero hidden layout copies and explicit edge
||| behavior for `K = 0`, `M = 0`, and `N = 0`.
module Array.ML.Ops

import Array
import Array.Core
import Array.ML.Contract
import Array.ML.View
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as M
import Data.String

%default total

------------------------------------------------------------------------------
-- Row reduction kinds and identities
------------------------------------------------------------------------------

||| Generic row-wise reduction family over `[m, k] -> [m, 1]`.
public export
data RowReduceKind
  = ReduceSum
  | ReduceMax
  | ReduceOnlineLse

public export
Eq RowReduceKind where
  ReduceSum       == ReduceSum       = True
  ReduceMax       == ReduceMax       = True
  ReduceOnlineLse == ReduceOnlineLse = True
  _               == _               = False

public export
rowReduceTag : RowReduceKind -> String
rowReduceTag ReduceSum       = "sum"
rowReduceTag ReduceMax       = "max"
rowReduceTag ReduceOnlineLse = "online_lse"

public export
Show RowReduceKind where
  show = rowReduceTag

||| Negative infinity in IEEE 754 `Double`.
public export
negInf : Double
negInf = -1.0 / 0.0

||| Positive infinity in IEEE 754 `Double`.
public export
posInf : Double
posInf = 1.0 / 0.0

||| Algebraic neutral element for each row reduction family.
public export
reduceIdentity : RowReduceKind -> Double
reduceIdentity ReduceSum       = 0.0
reduceIdentity ReduceMax       = negInf
reduceIdentity ReduceOnlineLse = negInf

------------------------------------------------------------------------------
-- Boundary contract validation
------------------------------------------------------------------------------

||| Validate that a floating-point `Double` projection receives floating types
||| across decode, multiply, accumulate, output, and view operands.
public export
validateProjectionContract :
  (whereLoc : String) ->
  PrecisionSpec ->
  (lhsDType : DType) ->
  (rhsDType : DType) ->
  Either Refusal ()
validateProjectionContract whereLoc prec lhsDt rhsDt =
  if not (isFloatDType prec.decodeDType &&
          isFloatDType prec.mulDType    &&
          isFloatDType prec.accumDType  &&
          isFloatDType prec.outputDType)
    then Left (MkRefusal
           ("non-floating stage in PrecisionSpec (" ++ show prec ++ ")")
           whereLoc
           UnsupportedArithContract
           "Use floating-point DTypes (f16, bf16, f32, f64) for Double projections.")
    else if not (isFloatDType lhsDt && isFloatDType rhsDt)
      then Left (MkRefusal
             ("non-floating operand DType (lhs=" ++ dtypeTag lhsDt ++ ", rhs=" ++ dtypeTag rhsDt ++ ")")
             whereLoc
             UnsupportedArithContract
             "Use floating-point operand views for Double projections.")
      else Right ()

||| Validate that a floating-point `Double` row reduction receives a floating
||| input view.
public export
validateRowReduceContract :
  (whereLoc : String) ->
  (inputDType : DType) ->
  Either Refusal ()
validateRowReduceContract whereLoc dt =
  if isFloatDType dt
    then Right ()
    else Left (MkRefusal
           ("non-floating operand DType (" ++ dtypeTag dt ++ ") for row reduction")
           whereLoc
           UnsupportedArithContract
           "Use a floating-point input view (f16, bf16, f32, f64) for Double row reductions.")

------------------------------------------------------------------------------
-- Ordered pure contraction kernels
------------------------------------------------------------------------------

-- A row's ViewFits at its current origin. Taking a step removes one
-- logical element even when a broadcast leaves the physical slot fixed.
0 RunFits : (capacity, left, base, stride : Nat) -> Type
RunFits n left base stride = (j : Fin left) -> LT (base + finToNat j * stride) n

0 advance : RunFits n (S k) base stride -> RunFits n k (base + stride) stride
advance {base} {stride} fits j =
  rewrite sym (plusAssociative base stride (finToNat j * stride)) in fits (FS j)

rowBase : MatrixView m k Double -> Fin m -> Nat
rowBase x i = x.offset + finToNat i * x.rowStride

%inline
sample : Vector n Double -> (base : Nat) -> (0 fits : RunFits n (S k) base stride) -> Double
sample xs base fits =
  index1 xs (natToFinLT base {prf = rewrite sym (plusZeroRightNeutral base) in fits FZ})

dot : Vector m Double -> Vector n Double -> (dx, dy, left, i, j : Nat) ->
      (0 x : RunFits m left i dx) -> (0 y : RunFits n left j dy) -> Double -> Double
dot _ _ _ _ Z _ _ _ _ acc = acc
dot xs ys dx dy (S k) i j x y acc =
  dot xs ys dx dy k (i + dx) (j + dy) (advance x) (advance y)
      (acc + sample xs i x * sample ys j y)

||| Direct seeded matrix projection `[m, k] x [k, n] -> [m, n]` in strict
||| left-to-right index order over `k`.
||| - When `k = 0`, every nonempty `(i, j)` output position receives `seed`.
||| - When `m = 0` or `n = 0`, returns an empty `[m, n]` view cleanly.
export
projectWithSeed : ArithPolicy
               -> PrecisionSpec
               -> Double
               -> MatrixView m k Double
               -> MatrixView k n Double
               -> Either Refusal (MatrixView m n Double)
projectWithSeed _ prec seed x w = do
  validateProjectionContract "Array.ML.Ops.projectWithSeed" prec x.dtype w.dtype
  let [<r, k]  = x.extents
      rhs      = transposeView w
      [<c, _]  = rhs.extents
      outMat   : Matrix r c Double
      outMat   = tabulate [<r, c] $ \[<i, j] =>
                   dot x.backing rhs.backing x.colStride rhs.colStride k (rowBase x i) (rowBase rhs j)
                       (x.fits i) (rhs.fits j) seed
  pure (rowMajorView 0 prec.outputDType CallerOutput outMat)

||| Direct zero-seeded matrix projection `[m, k] x [k, n] -> [m, n]`.
export
project : ArithPolicy
       -> PrecisionSpec
       -> MatrixView m k Double
       -> MatrixView k n Double
       -> Either Refusal (MatrixView m n Double)
project policy prec x w = projectWithSeed policy prec 0.0 x w

||| Projection `X x W^T` where `W : MatrixView n k Double` stays in checkpoint
||| `[n, k]` storage and is transposed in O(1) via `transposeView` with zero
||| weight copies and identical `backingId`.
export
projectTransposed : ArithPolicy
                 -> PrecisionSpec
                 -> MatrixView m k Double
                 -> MatrixView n k Double
                 -> Either Refusal (MatrixView m n Double)
projectTransposed policy prec x w = project policy prec x (transposeView w)

||| Tied-weight projection pair computing both `X x W^T : [m, n]` and
||| `P x W : [m, k]` over the exact same physical weight allocation `W : [n, k]`
||| in two orientations without copying `W`.
export
projectTiedPair : ArithPolicy
               -> PrecisionSpec
               -> MatrixView m k Double
               -> MatrixView m n Double
               -> MatrixView n k Double
               -> Either Refusal (MatrixView m n Double, MatrixView m k Double)
projectTiedPair policy prec x p w = do
  fwd <- project policy prec x (transposeView w)
  rev <- project policy prec p w
  pure (fwd, rev)

------------------------------------------------------------------------------
-- Ordered pure row reduction kernels
------------------------------------------------------------------------------

-- Numerically stable online log-sum-exp step maintaining `(runningMax, scaledSum)`
-- so `exp` only ever receives non-positive arguments.
onlineLseStep : (Double, Double) -> Double -> (Double, Double)
onlineLseStep (mAcc, lAcc) v =
  if lAcc == 0.0
    then if v == negInf then (negInf, 0.0) else (v, 1.0)
    else if v == negInf
      then (mAcc, lAcc)
      else if v > mAcc
        then (v, lAcc * exp (mAcc - v) + 1.0)
        else (mAcc, lAcc + exp (v - mAcc))

-- Choose the recurrence once per row. Each loop carries only its own state.
reduceRow : RowReduceKind -> Double -> Vector n Double -> (stride, k, base : Nat) ->
            (0 fits : RunFits n k base stride) -> Double
reduceRow {n} kind seed xs stride k base fits = case kind of
  ReduceSum => add k base fits seed
  ReduceMax => peak k base fits seed
  ReduceOnlineLse => lse k base fits (if seed == negInf then (negInf, 0.0) else (seed, 1.0))
  where
    add, peak : (left, i : Nat) -> (0 ok : RunFits n left i stride) -> Double -> Double
    add Z _ _ acc = acc
    add (S left) i ok acc = add left (i + stride) (advance ok) (acc + sample xs i ok)
    peak Z _ _ acc = acc
    peak (S left) i ok acc =
      let v = sample xs i ok in peak left (i + stride) (advance ok) (if v > acc then v else acc)

    lse : (left, i : Nat) -> (0 ok : RunFits n left i stride) -> (Double, Double) -> Double
    lse Z _ _ (m, l) = if l == 0.0 then seed else m + log l
    lse (S left) i ok acc = lse left (i + stride) (advance ok) (onlineLseStep acc (sample xs i ok))

||| Generic row reduction `[m, k] -> [m, 1]` in strict left-to-right index
||| order over `k`. When `k = 0`, every row `i : Fin m` receives `seed`.
export
rowReduce : ArithPolicy
         -> RowReduceKind
         -> Double
         -> MatrixView m k Double
         -> Either Refusal (MatrixView m 1 Double)
rowReduce _ kind seed x = do
  validateRowReduceContract "Array.ML.Ops.rowReduce" x.dtype
  let [<r, k] = x.extents
      outMat : Matrix r 1 Double
      outMat = case k of
        Z => fill [<r, 1] seed
        S cols => tabulate [<r, 1] (\[<i, _] => reduceRow kind seed x.backing x.colStride (S cols) (rowBase x i) (x.fits i))
  pure (rowMajorView 0 x.dtype CallerOutput outMat)

------------------------------------------------------------------------------
-- Declarative user-level execution plan descriptors
------------------------------------------------------------------------------

||| Semantic role of a tensor binding inside an execution plan.
public export
data BindingRole
  = RoleLhsInput
  | RoleRhsWeight
  | RoleReduceInput
  | RoleMapInput
  | RoleOffsets
  | RoleIndices
  | RoleOutput

public export
Eq BindingRole where
  RoleLhsInput    == RoleLhsInput    = True
  RoleRhsWeight   == RoleRhsWeight   = True
  RoleReduceInput == RoleReduceInput = True
  RoleMapInput    == RoleMapInput    = True
  RoleOffsets     == RoleOffsets     = True
  RoleIndices     == RoleIndices     = True
  RoleOutput      == RoleOutput      = True
  _               == _               = False

public export
bindingRoleTag : BindingRole -> String
bindingRoleTag RoleLhsInput    = "lhs_input"
bindingRoleTag RoleRhsWeight   = "rhs_weight"
bindingRoleTag RoleReduceInput = "reduce_input"
bindingRoleTag RoleMapInput    = "map_input"
bindingRoleTag RoleOffsets     = "offsets"
bindingRoleTag RoleIndices     = "indices"
bindingRoleTag RoleOutput      = "output"

public export
Show BindingRole where
  show = bindingRoleTag

||| Scaling follows the final addition. Both results may share that sum.
public export
data RowResult a = RawRows | ScaledRows a | BothRows a

||| Operation signature described by an execution plan.
public export
data OpKind
  = OpProject Nat Nat Nat Double
  | OpRowReduce RowReduceKind Nat Nat Double (RowResult Double)
  | OpScale Nat Nat Double
  | OpWeightedRows Nat Nat Nat Double

public export
opKindTag : OpKind -> String
opKindTag (OpProject _ _ _ _)       = "project"
opKindTag (OpRowReduce kind _ _ _ _) = "row_reduce_" ++ rowReduceTag kind
opKindTag (OpScale _ _ _)           = "scale"
opKindTag (OpWeightedRows _ _ _ _)  = "weighted_rows"

||| Concrete binding descriptor for one tensor operand or result.
public export
record TensorBindingDesc where
  constructor MkTensorBindingDesc
  slotName       : String
  role           : BindingRole
  backingId      : Nat
  rows           : Nat
  cols           : Nat
  offset         : Nat
  rowStride      : Nat
  colStride      : Nat
  orientation    : Orientation
  dtype          : DType
  placement      : Placement
  packing        : PackingPolicy
  backingElems   : Nat

||| The entire backing is resident even when the view spans only part of it.
public export
(.backingBytes) : TensorBindingDesc -> Nat
(.backingBytes) b = b.backingElems * dtypeBytes b.dtype

public export
(.extraPackBytes) : TensorBindingDesc -> Nat
(.extraPackBytes) b = packingExtraBytes b.packing

||| Group of bindings sharing the same physical `backingId` allocation.
public export
record AliasGroupDesc where
  constructor MkAliasGroupDesc
  backingId    : Nat
  bindingNames : List String

||| Pure declarative execution plan consumable by an external runtime runner
||| without referencing any compiler internals.
public export
record ExecutionPlanDesc where
  constructor MkExecutionPlanDesc
  planName    : String
  opKind      : OpKind
  target      : DeviceTarget
  arithPolicy : ArithPolicy
  precision   : PrecisionSpec
  bindings    : List TensorBindingDesc

||| Build a binding descriptor directly from a typed `MatrixView`.
public export
describeBinding : String -> BindingRole -> MatrixView m n a -> TensorBindingDesc
describeBinding nm role v =
  let [<r, c] = v.extents
  in MkTensorBindingDesc nm role v.backingId r c v.offset v.rowStride v.colStride
       v.orientation v.dtype v.placement v.packing (backingLength v)

||| Build a binding descriptor for a planned contiguous row-major output.
public export
describeOutputBinding : String -> (backingId : Nat) -> (rows, cols : Nat) -> DType -> TensorBindingDesc
describeOutputBinding nm bid r c dt =
  MkTensorBindingDesc nm RoleOutput bid r c 0 c 1 RowMajor dt CallerOutput KeepStrided (r * c)

-- The encounter ordinal orders groups independently of physical ids.
-- Zero denotes an ephemeral binding and has no entry in this index.
Aliases : Type
Aliases = (Nat, M.SortedMap Nat (Nat, List String))

insertAlias : String -> Aliases -> TensorBindingDesc -> Aliases
insertAlias path state@(n, seen) b =
  if b.backingId == 0 then state else
  let (first, names) = fromMaybe (n, []) (M.lookup b.backingId seen)
  in (S n, M.insert b.backingId (first, (path ++ b.slotName) :: names) seen)

orderedAliases : Aliases -> List AliasGroupDesc
orderedAliases (_, seen) = map (\(bid, _, names) => MkAliasGroupDesc bid (reverse names))
                              (sortBy (comparing (fst . snd)) (M.toList seen))

||| Compute physical allocation alias groups for all non-ephemeral (`backingId > 0`)
||| bindings.
public export
computeAliasGroups : List TensorBindingDesc -> List AliasGroupDesc
computeAliasGroups = orderedAliases . foldl (insertAlias "") (0, M.empty)

public export
(.aliasGroups) : ExecutionPlanDesc -> List AliasGroupDesc
(.aliasGroups) = computeAliasGroups . (.bindings)

||| Compute cross-plan alias groups across a bundle of plans (e.g., showing that
||| two projections share one physical resident weight in two orientations).
public export
computeBundleAliasGroups : List ExecutionPlanDesc -> List AliasGroupDesc
computeBundleAliasGroups = orderedAliases . foldl
  (\acc, p => foldl (insertAlias (p.planName ++ ".")) acc p.bindings) (0, M.empty)

||| Build a declarative execution plan for a matrix projection `[m, k] x [k, n]`.
public export
planProjection : String
              -> DeviceTarget
              -> ArithPolicy
              -> PrecisionSpec
              -> Double
              -> MatrixView m k a
              -> MatrixView k n a
              -> ExecutionPlanDesc
planProjection name target policy prec seed x w =
  let [<r, k] = x.extents
      [<_, c] = w.extents
      bLhs    = describeBinding "lhs" RoleLhsInput x
      bRhs    = describeBinding "rhs" RoleRhsWeight w
      bOut    = describeOutputBinding "out" 0 r c prec.outputDType
  in MkExecutionPlanDesc name (OpProject r k c seed) target policy prec [bLhs, bRhs, bOut]

||| Build a declarative execution plan for `X x W^T` over checkpoint `W : [n, k]`.
public export
planProjectionTransposed : String
                        -> DeviceTarget
                        -> ArithPolicy
                        -> PrecisionSpec
                        -> Double
                        -> MatrixView m k a
                        -> MatrixView n k a
                        -> ExecutionPlanDesc
planProjectionTransposed name target policy prec seed x w =
  planProjection name target policy prec seed x (transposeView w)

||| Build declarative execution plans for a tied-weight pair (`X x W^T` and `P x W`)
||| plus the cross-plan alias groups witnessing shared physical backing storage.
public export
planTiedPair : String
            -> DeviceTarget
            -> ArithPolicy
            -> PrecisionSpec
            -> MatrixView m k a
            -> MatrixView m n a
            -> MatrixView n k a
            -> (ExecutionPlanDesc, ExecutionPlanDesc, List AliasGroupDesc)
planTiedPair prefixName target policy prec x p w =
  let fwd = planProjection (prefixName ++ "_fwd") target policy prec 0.0 x (transposeView w)
      rev = planProjection (prefixName ++ "_rev") target policy prec 0.0 p w
  in (fwd, rev, computeBundleAliasGroups [fwd, rev])

||| Build a declarative execution plan for a generic row reduction `[m, k] -> [m, 1]`.
public export
planRowReduce : String
             -> DeviceTarget
             -> ArithPolicy
             -> PrecisionSpec
             -> RowReduceKind
             -> Double
             -> RowResult Double
             -> MatrixView m k a
             -> ExecutionPlanDesc
planRowReduce name target policy prec kind seed outputs x =
  let [<r, k] = x.extents
      bIn     = describeBinding "input" RoleReduceInput x
      result  = \slot => describeOutputBinding slot 0 r 1 prec.outputDType
      bs      = bIn :: case outputs of
                  RawRows => [result "out"]
                  ScaledRows _ => [result "scaled"]
                  BothRows _ => [result "out", result "scaled"]
  in MkExecutionPlanDesc name (OpRowReduce kind r k seed outputs) target policy prec bs

||| Scale an immutable strided input into a fresh contiguous matrix.
public export
planScale : String -> DeviceTarget -> Double -> MatrixView m n a -> ExecutionPlanDesc
planScale name target factor x =
  let [<r, c] = x.extents
      bs = [describeBinding "input" RoleMapInput x, describeOutputBinding "out" 0 r c x.dtype]
  in MkExecutionPlanDesc name (OpScale r c factor) target StrictOrder
       (uniformPrecision x.dtype) bs

------------------------------------------------------------------------------
-- CPU projection metadata
------------------------------------------------------------------------------

formatDoubleJson : Double -> String
formatDoubleJson d =
  if d == negInf then "\"-inf\""
  else if d == posInf then "\"+inf\""
  else if d /= d then "\"nan\""
  else show d

boolLower : Bool -> String
boolLower True  = "true"
boolLower False = "false"

escapeJsonChars : List Char -> List Char
escapeJsonChars [] = []
escapeJsonChars ('"' :: cs)  = '\\' :: '"'  :: escapeJsonChars cs
escapeJsonChars ('\\' :: cs) = '\\' :: '\\' :: escapeJsonChars cs
escapeJsonChars ('\n' :: cs) = '\\' :: 'n'  :: escapeJsonChars cs
escapeJsonChars ('\t' :: cs) = '\\' :: 't'  :: escapeJsonChars cs
escapeJsonChars (c :: cs)    = c :: escapeJsonChars cs

jsonStr : String -> String
jsonStr s = "\"" ++ pack (escapeJsonChars (unpack s)) ++ "\""

renderBindingJson : TensorBindingDesc -> String
renderBindingJson b =
  "{" ++
  "\"slot\":" ++ jsonStr b.slotName ++ "," ++
  "\"role\":" ++ jsonStr (bindingRoleTag b.role) ++ "," ++
  "\"backingId\":" ++ show b.backingId ++ "," ++
  "\"shape\":[" ++ show b.rows ++ "," ++ show b.cols ++ "]," ++
  "\"offset\":" ++ show b.offset ++ "," ++
  "\"strides\":[" ++ show b.rowStride ++ "," ++ show b.colStride ++ "]," ++
  "\"orientation\":" ++ jsonStr (orientationTag b.orientation) ++ "," ++
  "\"dtype\":" ++ jsonStr (dtypeTag b.dtype) ++ "," ++
  "\"placement\":" ++ jsonStr (placementTag b.placement) ++ "," ++
  "\"packing\":" ++ jsonStr (packingTag b.packing) ++ "," ++
  "\"backingElems\":" ++ show b.backingElems ++ "," ++
  "\"backingBytes\":" ++ show b.backingBytes ++ "," ++
  "\"extraPackBytes\":" ++ show b.extraPackBytes ++
  "}"

renderAliasJson : AliasGroupDesc -> String
renderAliasJson g =
  "{\"backingId\":" ++ show g.backingId ++
  ",\"bindings\":[" ++ fastConcat (intersperse "," (map jsonStr g.bindingNames)) ++ "]}"

renderOpJson : OpKind -> String
renderOpJson (OpWeightedRows m entries samples seed) =
  "{\"kind\":\"weighted_rows\",\"m\":" ++ show m ++ ",\"entries\":" ++ show entries ++
  ",\"samples\":" ++ show samples ++ ",\"seed\":" ++ formatDoubleJson seed ++ "}"
renderOpJson (OpScale m n factor) =
  "{\"kind\":\"scale\",\"m\":" ++ show m ++ ",\"n\":" ++ show n ++
  ",\"factor\":" ++ formatDoubleJson factor ++ "}"
renderOpJson (OpProject m k n seed) =
  "{\"kind\":\"project\",\"m\":" ++ show m ++ ",\"k\":" ++ show k ++
  ",\"n\":" ++ show n ++ ",\"seed\":" ++ formatDoubleJson seed ++ "}"
renderOpJson (OpRowReduce kind m k seed outputs) =
  "{\"kind\":\"row_reduce\",\"reduce\":\"" ++ rowReduceTag kind ++
  "\",\"m\":" ++ show m ++ ",\"k\":" ++ show k ++
  ",\"seed\":" ++ formatDoubleJson seed ++
  case outputs of
    RawRows => "}"
    ScaledRows f => ",\"outputs\":\"scaled\",\"factor\":" ++ formatDoubleJson f ++ "}"
    BothRows f => ",\"outputs\":\"both\",\"factor\":" ++ formatDoubleJson f ++ "}"

||| Render a single execution plan as compact valid JSON.
public export
renderPlanJson : ExecutionPlanDesc -> String
renderPlanJson p =
  "{" ++
  "\"planName\":" ++ jsonStr p.planName ++ "," ++
  "\"op\":" ++ renderOpJson p.opKind ++ "," ++
  "\"target\":" ++ jsonStr (deviceTargetTag p.target) ++ "," ++
  "\"arithPolicy\":{" ++
    "\"mode\":" ++ jsonStr (arithPolicyTag p.arithPolicy) ++ "," ++
    "\"allowFma\":" ++ boolLower (allowsFmaContraction p.arithPolicy) ++ "," ++
    "\"allowReassoc\":" ++ boolLower (allowsReductionReassoc p.arithPolicy) ++ "," ++
    "\"allowApproxMath\":" ++ boolLower (allowsApproxMath p.arithPolicy) ++ "," ++
    "\"allowScaleFactoring\":" ++ boolLower (allowsScaleFactoring p.arithPolicy) ++ "," ++
    "\"allowAccumWidening\":" ++ boolLower (allowsAccumWidening p.arithPolicy) ++
  "}," ++
  "\"precision\":{" ++
    "\"storage\":" ++ jsonStr (dtypeTag p.precision.storageDType) ++ "," ++
    "\"decode\":" ++ jsonStr (dtypeTag p.precision.decodeDType) ++ "," ++
    "\"mul\":" ++ jsonStr (dtypeTag p.precision.mulDType) ++ "," ++
    "\"accum\":" ++ jsonStr (dtypeTag p.precision.accumDType) ++ "," ++
    "\"output\":" ++ jsonStr (dtypeTag p.precision.outputDType) ++
  "}," ++
  "\"bindings\":[" ++ fastConcat (intersperse "," (map renderBindingJson p.bindings)) ++ "]," ++
  "\"aliasGroups\":[" ++ fastConcat (intersperse "," (map renderAliasJson p.aliasGroups)) ++ "]" ++
  "}"
