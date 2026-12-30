-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typed array contractions, row reductions, and inspectable execution plans.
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

public export data RowReduceKind = ReduceSum | ReduceMax | ReduceOnlineLse

public export
rowReduceTag : RowReduceKind -> String
rowReduceTag ReduceSum = "sum"; rowReduceTag ReduceMax = "max"; rowReduceTag ReduceOnlineLse = "online_lse"

public export
Eq RowReduceKind where a == b = rowReduceTag a == rowReduceTag b
public export
Show RowReduceKind where show = rowReduceTag

public export negInf : Double; negInf = -1.0 / 0.0
public export posInf : Double; posInf = 1.0 / 0.0

public export reduceIdentity : RowReduceKind -> Double
reduceIdentity ReduceSum = 0.0; reduceIdentity _ = negInf

public export
validateProjectionContract : String -> PrecisionSpec -> DType -> DType -> Either Refusal ()
validateProjectionContract whereLoc prec lhsDt rhsDt =
  if not (all isFloatDType [prec.decodeDType, prec.mulDType, prec.accumDType, prec.outputDType])
    then Left (MkRefusal ("non-floating stage in PrecisionSpec (" ++ show prec ++ ")") whereLoc UnsupportedArithContract
                 "Use floating-point DTypes (f16, bf16, f32, f64) for Double projections.")
  else if not (isFloatDType lhsDt && isFloatDType rhsDt)
    then Left (MkRefusal ("non-floating operand DType (lhs=" ++ dtypeTag lhsDt ++ ", rhs=" ++ dtypeTag rhsDt ++ ")")
                 whereLoc UnsupportedArithContract "Use floating-point operand views for Double projections.")
  else Right ()

public export
validateRowReduceContract : String -> DType -> Either Refusal ()
validateRowReduceContract whereLoc dt =
  if isFloatDType dt then Right ()
  else Left (MkRefusal ("non-floating operand DType (" ++ dtypeTag dt ++ ") for row reduction")
               whereLoc UnsupportedArithContract "Use a floating-point input view (f16, bf16, f32, f64) for Double row reductions.")

0 RunFits : (capacity, left, base, stride : Nat) -> Type
RunFits n left base stride = (j : Fin left) -> LT (base + finToNat j * stride) n

0 advance : RunFits n (S k) base stride -> RunFits n k (base + stride) stride
advance {base} {stride} fits j = rewrite sym (plusAssociative base stride (finToNat j * stride)) in fits (FS j)

rowBase : MatrixView m k Double -> Fin m -> Nat
rowBase x i = x.offset + finToNat i * x.rowStride

%inline
sample : Vector n Double -> (base : Nat) -> (0 fits : RunFits n (S k) base stride) -> Double
sample xs base fits = index1 xs (natToFinLT base {prf = rewrite sym (plusZeroRightNeutral base) in fits FZ})

dot : Vector m Double -> Vector n Double -> (dx, dy, left, i, j : Nat) ->
      (0 x : RunFits m left i dx) -> (0 y : RunFits n left j dy) -> Double -> Double
dot _ _ _ _ Z _ _ _ _ acc = acc
dot xs ys dx dy (S k) i j x y acc =
  dot xs ys dx dy k (i + dx) (j + dy) (advance x) (advance y) (acc + sample xs i x * sample ys j y)

export
projectWithSeed : ArithPolicy -> PrecisionSpec -> Double -> MatrixView m k Double -> MatrixView k n Double
               -> Either Refusal (MatrixView m n Double)
projectWithSeed _ prec seed x w = do
  validateProjectionContract "Array.ML.Ops.projectWithSeed" prec x.dtype w.dtype
  let Ext2 r0 k0 er ek = x.extents
      rhs = transposeView w
      Ext2 c0 _ ec _ = rhs.extents
      x' : MatrixView (dimNat r0) (dimNat k0) Double
      x' = replace {p = \y => MatrixView (dimNat r0) y Double} (sym ek)
             (replace {p = \x1 => MatrixView x1 k Double} (sym er) x)
      rhs' : MatrixView (dimNat c0) (dimNat k0) Double
      rhs' = replace {p = \y => MatrixView (dimNat c0) y Double} (sym ek)
               (replace {p = \x1 => MatrixView x1 k Double} (sym ec) rhs)
  pure (replace {p = \y => MatrixView m y Double} ec
         (replace {p = \x1 => MatrixView x1 (dimNat c0) Double} er
           (rowMajorView 0 prec.outputDType CallerOutput $
             tabulate [<dimNat r0, dimNat c0] $ \idx =>
               let (i, j) = toFin2 idx in
               dot x'.backing rhs'.backing x'.colStride rhs'.colStride (dimNat k0)
                   (rowBase x' i) (rowBase rhs' j) (x'.fits i) (rhs'.fits j) seed)))

export
project : ArithPolicy -> PrecisionSpec -> MatrixView m k Double -> MatrixView k n Double -> Either Refusal (MatrixView m n Double)
project policy prec x w = projectWithSeed policy prec 0.0 x w

export
projectTransposed : ArithPolicy -> PrecisionSpec -> MatrixView m k Double -> MatrixView n k Double -> Either Refusal (MatrixView m n Double)
projectTransposed policy prec x w = project policy prec x (transposeView w)

export
projectTiedPair : ArithPolicy -> PrecisionSpec -> MatrixView m k Double -> MatrixView m n Double -> MatrixView n k Double
               -> Either Refusal (MatrixView m n Double, MatrixView m k Double)
projectTiedPair policy prec x p w = [| MkPair (project policy prec x (transposeView w)) (project policy prec p w) |]

onlineLseStep : (Double, Double) -> Double -> (Double, Double)
onlineLseStep (mAcc, lAcc) v =
  if lAcc == 0.0 then if v == negInf then (negInf, 0.0) else (v, 1.0)
  else if v == negInf then (mAcc, lAcc)
  else if v > mAcc then (v, lAcc * exp (mAcc - v) + 1.0)
  else (mAcc, lAcc + exp (v - mAcc))

reduceRow : RowReduceKind -> Double -> Vector n Double -> (stride, k, base : Nat) -> (0 fits : RunFits n k base stride) -> Double
reduceRow {n} kind seed xs stride k base fits = case kind of
  ReduceSum       => goD (+) seed k base fits
  ReduceMax       => goD (\a, v => if v > a then v else a) seed k base fits
  ReduceOnlineLse => lse k base fits (if seed == negInf then (negInf, 0.0) else (seed, 1.0))
  where
    goD : (Double -> Double -> Double) -> Double -> (left, i : Nat) -> (0 ok : RunFits n left i stride) -> Double
    goD _ acc Z _ _ = acc
    goD f acc (S left) i ok = goD f (f acc (sample xs i ok)) left (i + stride) (advance ok)
    lse : (left, i : Nat) -> (0 ok : RunFits n left i stride) -> (Double, Double) -> Double
    lse Z _ _ (m, l) = if l == 0.0 then seed else m + log l
    lse (S left) i ok acc = lse left (i + stride) (advance ok) (onlineLseStep acc (sample xs i ok))

export
rowReduce : ArithPolicy -> RowReduceKind -> Double -> MatrixView m k Double -> Either Refusal (MatrixView m 1 Double)
rowReduce _ kind seed x = do
  validateRowReduceContract "Array.ML.Ops.rowReduce" x.dtype
  let Ext2 r0 k0 er ek = x.extents
      x' : MatrixView (dimNat r0) (dimNat k0) Double
      x' = replace {p = \y => MatrixView (dimNat r0) y Double} (sym ek)
             (replace {p = \x1 => MatrixView x1 k Double} (sym er) x)
      outMat : Matrix (dimNat r0) 1 Double
      outMat = case isItSucc (dimNat k0) of
        No _  => fill [<dimNat r0, 1] seed
        Yes _ => tabulate [<dimNat r0, 1] (\idx => let (i, _) = toFin2 idx in reduceRow kind seed x'.backing x'.colStride (dimNat k0) (rowBase x' i) (x'.fits i))
  pure (replace {p = \x1 => MatrixView x1 1 Double} er (rowMajorView 0 x.dtype CallerOutput outMat))

public export
data BindingRole
  = RoleLhsInput | RoleRhsWeight | RoleReduceInput | RoleMapInput | RoleOffsets | RoleIndices | RoleOutput

public export
bindingRoleTag : BindingRole -> String
bindingRoleTag RoleLhsInput    = "lhs_input";    bindingRoleTag RoleRhsWeight   = "rhs_weight"
bindingRoleTag RoleReduceInput = "reduce_input"; bindingRoleTag RoleMapInput    = "map_input"
bindingRoleTag RoleOffsets     = "offsets";      bindingRoleTag RoleIndices     = "indices"
bindingRoleTag RoleOutput      = "output"

public export
Eq BindingRole where a == b = bindingRoleTag a == bindingRoleTag b
public export
Show BindingRole where show = bindingRoleTag

public export data RowResult a = RawRows | ScaledRows a | BothRows a

public export
data OpKind
  = OpProject Nat Nat Nat Double
  | OpRowReduce RowReduceKind Nat Nat Double (RowResult Double)
  | OpScale Nat Nat Double
  | OpWeightedRows Nat Nat Nat Double

public export opKindTag : OpKind -> String
opKindTag (OpProject _ _ _ _)        = "project"
opKindTag (OpRowReduce kind _ _ _ _) = "row_reduce_" ++ rowReduceTag kind
opKindTag (OpScale _ _ _)            = "scale"
opKindTag (OpWeightedRows _ _ _ _)   = "weighted_rows"

public export
record TensorBindingDesc where
  constructor MkTensorBindingDesc
  slotName : String; role : BindingRole; backingId, rows, cols, offset, rowStride, colStride : Nat
  orientation : Orientation; dtype : DType; placement : Placement; packing : PackingPolicy; backingElems : Nat

public export (.backingBytes) : TensorBindingDesc -> Nat; (.backingBytes) b = b.backingElems * dtypeBytes b.dtype
public export (.extraPackBytes) : TensorBindingDesc -> Nat; (.extraPackBytes) b = packingExtraBytes b.packing

public export
record AliasGroupDesc where
  constructor MkAliasGroupDesc
  backingId : Nat
  bindingNames : List String

public export
record ExecutionPlanDesc where
  constructor MkExecutionPlanDesc
  planName : String; opKind : OpKind; target : DeviceTarget; arithPolicy : ArithPolicy
  precision : PrecisionSpec; bindings : List TensorBindingDesc

public export
describeBinding : String -> BindingRole -> MatrixView m n a -> TensorBindingDesc
describeBinding nm role v =
  let (r, c) = extDims2 v.extents
  in MkTensorBindingDesc nm role v.backingId r c v.offset v.rowStride v.colStride
       v.orientation v.dtype v.placement v.packing (backingLength v)

public export
describeOutputBinding : String -> (backingId, rows, cols : Nat) -> DType -> TensorBindingDesc
describeOutputBinding nm bid r c dt = MkTensorBindingDesc nm RoleOutput bid r c 0 c 1 RowMajor dt CallerOutput KeepStrided (r * c)

Aliases : Type; Aliases = (Nat, M.SortedMap Nat (Nat, List String))

insertAlias : String -> Aliases -> TensorBindingDesc -> Aliases
insertAlias path state@(n, seen) b = if b.backingId == 0 then state else
  let (first, names) = fromMaybe (n, []) (M.lookup b.backingId seen)
  in (S n, M.insert b.backingId (first, (path ++ b.slotName) :: names) seen)

orderedAliases : Aliases -> List AliasGroupDesc
orderedAliases (_, seen) = map (\(bid, _, names) => MkAliasGroupDesc bid (reverse names))
  (sortBy (comparing (fst . snd)) (M.toList seen))

public export computeAliasGroups : List TensorBindingDesc -> List AliasGroupDesc
computeAliasGroups = orderedAliases . foldl (insertAlias "") (0, M.empty)

public export (.aliasGroups) : ExecutionPlanDesc -> List AliasGroupDesc
(.aliasGroups) = computeAliasGroups . (.bindings)

public export computeBundleAliasGroups : List ExecutionPlanDesc -> List AliasGroupDesc
computeBundleAliasGroups = orderedAliases . foldl (\acc, p => foldl (insertAlias (p.planName ++ ".")) acc p.bindings) (0, M.empty)

public export
planProjection : String -> DeviceTarget -> ArithPolicy -> PrecisionSpec -> Double -> MatrixView m k a -> MatrixView k n a -> ExecutionPlanDesc
planProjection name target policy prec seed x w =
  let (r, k) = extDims2 x.extents; (_, c) = extDims2 w.extents in
  MkExecutionPlanDesc name (OpProject r k c seed) target policy prec
    [describeBinding "lhs" RoleLhsInput x, describeBinding "rhs" RoleRhsWeight w, describeOutputBinding "out" 0 r c prec.outputDType]

public export
planProjectionTransposed : String -> DeviceTarget -> ArithPolicy -> PrecisionSpec -> Double -> MatrixView m k a -> MatrixView n k a -> ExecutionPlanDesc
planProjectionTransposed name target policy prec seed x w = planProjection name target policy prec seed x (transposeView w)

public export
planTiedPair : String -> DeviceTarget -> ArithPolicy -> PrecisionSpec -> MatrixView m k a -> MatrixView m n a -> MatrixView n k a
            -> (ExecutionPlanDesc, ExecutionPlanDesc, List AliasGroupDesc)
planTiedPair pfx target policy prec x p w =
  let fwd = planProjection (pfx ++ "_fwd") target policy prec 0.0 x (transposeView w)
      rev = planProjection (pfx ++ "_rev") target policy prec 0.0 p w
  in (fwd, rev, computeBundleAliasGroups [fwd, rev])

public export
planRowReduce : String -> DeviceTarget -> ArithPolicy -> PrecisionSpec -> RowReduceKind -> Double -> RowResult Double -> MatrixView m k a -> ExecutionPlanDesc
planRowReduce name target policy prec kind seed outputs x =
  let (r, k) = extDims2 x.extents
      res = \slot => describeOutputBinding slot 0 r 1 prec.outputDType
      bs = describeBinding "input" RoleReduceInput x :: case outputs of RawRows => [res "out"]; ScaledRows _ => [res "scaled"]; BothRows _ => [res "out", res "scaled"]
  in MkExecutionPlanDesc name (OpRowReduce kind r k seed outputs) target policy prec bs

public export
planScale : String -> DeviceTarget -> Double -> MatrixView m n a -> ExecutionPlanDesc
planScale name target factor x =
  let (r, c) = extDims2 x.extents in
  MkExecutionPlanDesc name (OpScale r c factor) target StrictOrder (uniformPrecision x.dtype)
    [describeBinding "input" RoleMapInput x, describeOutputBinding "out" 0 r c x.dtype]

formatD : Double -> String
formatD d = if d == negInf then "\"-inf\"" else if d == posInf then "\"+inf\"" else if d /= d then "\"nan\"" else show d

jsonStr : String -> String
jsonStr s = "\"" ++ pack (concatMap (\case '"' => ['\\','"']; '\\' => ['\\','\\']; '\n' => ['\\','n']; '\t' => ['\\','t']; c => [c]) (unpack s)) ++ "\""

jsonKV : String -> String -> String
jsonKV k v = jsonStr k ++ ":" ++ v

jsonObj : List (String, String) -> String
jsonObj fs = "{" ++ fastConcat (intersperse "," (map (uncurry jsonKV) fs)) ++ "}"

jsonArr : List String -> String
jsonArr xs = "[" ++ fastConcat (intersperse "," xs) ++ "]"

public export
renderPlanJson : ExecutionPlanDesc -> String
renderPlanJson p = jsonObj
  [ ("planName", jsonStr p.planName)
  , ("op", case p.opKind of
      OpWeightedRows m e s sd => jsonObj [("kind",jsonStr "weighted_rows"),("m",show m),("entries",show e),("samples",show s),("seed",formatD sd)]
      OpScale m n f           => jsonObj [("kind",jsonStr "scale"),("m",show m),("n",show n),("factor",formatD f)]
      OpProject m k n sd      => jsonObj [("kind",jsonStr "project"),("m",show m),("k",show k),("n",show n),("seed",formatD sd)]
      OpRowReduce knd m k sd o => jsonObj $ [("kind",jsonStr "row_reduce"),("reduce",jsonStr (rowReduceTag knd)),("m",show m),("k",show k),("seed",formatD sd)] ++
        case o of RawRows => []; ScaledRows f => [("outputs",jsonStr "scaled"),("factor",formatD f)]; BothRows f => [("outputs",jsonStr "both"),("factor",formatD f)])
  , ("target", jsonStr (deviceTargetTag p.target))
  , ("arithPolicy", jsonObj
      [ ("mode", jsonStr (arithPolicyTag p.arithPolicy))
      , ("allowFma", if allowsFmaContraction p.arithPolicy then "true" else "false")
      , ("allowReassoc", if allowsReductionReassoc p.arithPolicy then "true" else "false")
      , ("allowApproxMath", if allowsApproxMath p.arithPolicy then "true" else "false")
      , ("allowScaleFactoring", if allowsScaleFactoring p.arithPolicy then "true" else "false")
      , ("allowAccumWidening", if allowsAccumWidening p.arithPolicy then "true" else "false") ])
  , ("precision", jsonObj
      [ ("storage", jsonStr (dtypeTag p.precision.storageDType)), ("decode", jsonStr (dtypeTag p.precision.decodeDType))
      , ("mul", jsonStr (dtypeTag p.precision.mulDType)), ("accum", jsonStr (dtypeTag p.precision.accumDType))
      , ("output", jsonStr (dtypeTag p.precision.outputDType)) ])
  , ("bindings", jsonArr (map (\b => jsonObj
      [ ("slot", jsonStr b.slotName), ("role", jsonStr (bindingRoleTag b.role)), ("backingId", show b.backingId)
      , ("shape", jsonArr [show b.rows, show b.cols]), ("offset", show b.offset), ("strides", jsonArr [show b.rowStride, show b.colStride])
      , ("orientation", jsonStr (orientationTag b.orientation)), ("dtype", jsonStr (dtypeTag b.dtype))
      , ("placement", jsonStr (placementTag b.placement)), ("packing", jsonStr (packingTag b.packing))
      , ("backingElems", show b.backingElems), ("backingBytes", show b.backingBytes), ("extraPackBytes", show b.extraPackBytes) ]) p.bindings))
  , ("aliasGroups", jsonArr (map (\g => jsonObj [("backingId", show g.backingId), ("bindings", jsonArr (map jsonStr g.bindingNames))]) p.aliasGroups)) ]
