-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Compile explicit array operations. The client supplies typed views and
||| actual data. The compiler owns the graph, schedule and buffer ABI.
module Array.Device

import Array
import Array.Core
import Array.Device.Graph
import public Array.ML
import Data.Bits
import Data.Buffer
import Data.Fin
import Data.List
import Data.Nat
import Data.String
import System.File
import UOp.Arena
import UOp.Emit.LLVM.Module
import UOp.Emit.Metal
import UOp.Emit.PTX
import UOp.Emit.TPU.StableHLO
import UOp.Schedule.Contraction
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%default total

||| Runtime rows have an i64 argument. Static rows are graph constants.
public export
data RowBinding = StaticRows | RuntimeRows

||| Half inputs already hold their exact storage bits. Widen them before
||| multiplication, without passing through a second storage conversion.
public export
data Storage : Type -> Type where
  Singles : Storage Double
  HalfBits : Storage Bits16
  BrainBits : Storage Bits16

precision : Storage a -> PrecisionSpec
precision Singles = f32Precision
precision HalfBits = f16DecodeF32Precision
precision BrainBits = bf16DecodeF32Precision

||| The ABI separates read-only backing storage from a fresh result.
||| A tied product owns one input, so both reads necessarily agree.
public export
data ArrayCall : Type where
  Multiply : Storage a -> ArithPolicy -> Double -> MatrixView m k a -> MatrixView k n a -> ArrayCall
  Gram : MatrixView m k Double -> ArrayCall
  RowSum : ArithPolicy -> Double -> RowResult Double -> MatrixView m k Double -> ArrayCall
  WeightedRows : Double -> Vector n Double -> List (List (Fin n, Double)) -> ArrayCall
  ScaleBy : Double -> MatrixView m n Double -> ArrayCall

data Encoding : Type -> Type where
  Elements : Storage a -> Encoding a
  Index64 : Encoding Nat

elementType : Encoding a -> DType
elementType (Elements fmt) = (precision fmt).storageDType
elementType Index64 = I64

data Input : Type where
  Backing : Nat -> Encoding a -> Vector n a -> Input

identity : Input -> Nat
identity (Backing i _ _) = i

input : Storage a -> MatrixView m n a -> Input
input fmt v = Backing v.backingId (Elements fmt) v.backing

-- Adjacent differences are row lengths. The last offset is the size
-- of both entry arrays, and Fin bounds every read of the sample vector.
offsets : Nat -> List (List a) -> List Nat
offsets start [] = [start]
offsets start (xs :: rest) = start :: offsets (start + length xs) rest

column : String -> BindingRole -> Nat -> Encoding a -> Vector n a -> (TensorBindingDesc, Input)
column name role bid enc xs =
  let [<rows] = shape xs
      dt = elementType enc
      b = MkTensorBindingDesc name role bid rows 1 0 1 1 RowMajor dt CallerInput KeepStrided
            rows (rows * dtypeBytes dt) 0
  in (b, Backing bid enc xs)

describe : DeviceTarget -> ArrayCall -> (ExecutionPlanDesc, List Input)
describe target (Multiply fmt arith seed x w) =
  (planProjection "projection" target arith (precision fmt) seed x w, [input fmt x, input fmt w])
describe target (Gram x) =
  (planProjectionTransposed "gram" target StrictOrder f32Precision 0.0 x x, [input Singles x])
describe target (RowSum policy seed outputs x) =
  (planRowReduce "row_sum" target policy f32Precision ReduceSum seed outputs x, [input Singles x])
describe target (WeightedRows seed xs groups) =
  let [<n] = shape xs
      m = length groups
      entries = concat groups
      inputs = [column "offsets" RoleOffsets 1 Index64 (Array.fromList (offsets 0 groups)),
                column "indices" RoleIndices 2 Index64 (Array.fromList (map (finToNat . fst) entries)),
                column "weights" RoleRhsWeight 3 (Elements Singles) (Array.fromList (map snd entries)),
                column "samples" RoleReduceInput 4 (Elements Singles) xs]
      bs = map fst inputs ++ [describeOutputBinding "out" 0 m 1 F32]
      op = OpWeightedRows m (length entries) n seed
  in (MkExecutionPlanDesc "weighted_rows" op target StrictOrder f32Precision bs (computeAliasGroups bs),
      map snd inputs)
describe target (ScaleBy factor x) =
  (planScale "scale" target factor x, [input Singles x])

flags : ArithPolicy -> Bits16
flags p = grant (allowsFmaContraction p) nfFpContractFlag
      .|. grant (allowsReductionReassoc p) nfReduceReassocFlag
      .|. grant (allowsScaleFactoring p) nfScaleFactorFlag
      .|. grant (allowsApproxMath p) nfApproxMathFlag
      .|. grant (allowsAccumWidening p) nfAllowAccWidenFlag
  where
    grant : Bool -> Bits16 -> Bits16
    grant True bit = bit
    grant False _ = 0

refuse : RefusalReason -> String -> String -> Either Refusal a
refuse reason what advice = Left (MkRefusal what "Array.Device" reason advice)

compiled : Either String a -> Either Refusal a
compiled (Left err) = refuse CompileError err "Check the kernel's shape, addressing and arithmetic contract."
compiled (Right x) = Right x

-- The largest physical byte offset must fit the signed addressing domain.
-- ViewFits already proves the relationship between indices and storage.
checkView : DType -> TensorBindingDesc -> Either Refusal ()
checkView storage b =
  let expected = case b.role of
        RoleOutput => F32
        RoleIndices => I64
        RoleOffsets => I64
        _ => storage
  in if b.dtype /= expected || b.packing /= KeepStrided
    then refuse UnsupportedArithContract b.slotName "Supply unpacked storage matching the declared element type."
    else if any (> 9223372036854775807) [b.rows, b.cols, b.offset, b.rowStride, b.colStride, b.backingBytes]
      then refuse InvalidBounds b.slotName "Use dimensions and byte addresses representable by i64."
      else Right ()

dense : TensorBindingDesc -> Bool
dense x = x.offset == 0 && x.rowStride == x.cols && x.colStride == 1

lower : RowBinding -> ExecutionPlanDesc -> Bits64 -> RowResult Bits64 -> Either Refusal VerifiedKernel
lower mode p bits outputs = do
  prec <- case p.precision.storageDType of
    F32 => Right PrecF32
    F16 => Right PrecF16F32
    BF16 => Right PrecBF16F32
    _ => refuse UnsupportedArithContract p.planName "Use F32 accumulation over F32, F16 or BF16."
  traverse_ (checkView p.precision.storageDType) p.bindings
  let rows = case mode of
               StaticRows => FixedRows
               RuntimeRows => const ArgumentRows
  fg <- case (p.opKind, p.bindings) of
    (OpProject m k n _, [a, b, _]) => do
      layout <- if dense b then Right RhsNormal
                else if b.offset == 0 && b.rowStride == 1 && b.colStride == k then Right RhsTransposed
                else refuse UnsupportedShape b.slotName "Use a contiguous RHS or its transpose."
      if dense a
        then Right (denseGraph p.planName (rows m) n k prec layout (flags p.arithPolicy) bits)
        else refuse UnsupportedShape a.slotName "Use contiguous left-hand rows."
    (OpRowReduce ReduceSum m _ _ _, x :: _) =>
      Right (rowGraph p.planName (rows m) x (Sum (flags p.arithPolicy) bits outputs))
    (OpScale m _ _, [x, _]) => Right (rowGraph p.planName (rows m) x (Scale bits))
    (OpWeightedRows m _ _ _, _) => Right (weightedGraph p.planName (rows m) bits)
    _ => refuse UnsupportedShape p.planName "Use a projection, row sum, weighted rows or scale."
  compiled (verifyKernel fg)

record Product where
  constructor Emitted
  suffix : String
  code : String
  metadata : String

tripleJson : (Nat, Nat, Nat) -> String
tripleJson (x, y, z) = "[" ++ joinBy "," [show x, show y, show z] ++ "]"

launchJson : DispatchGrid -> String
launchJson DispatchEmpty = "\"empty\":true"
launchJson (DispatchRun x y z a b c) =
  "\"grid\":" ++ tripleJson (x,y,z) ++ ",\"block\":" ++ tripleJson (a,b,c)

-- Metal and PTX consume the same verified iteration domain. StableHLO
-- receives it directly, without threadgroup or shared-memory decisions.
emit : ExecutionPlanDesc -> List Nat -> VerifiedKernel -> Either Refusal Product
emit p args verified =
  let fg = verified.graph
      program = MkUIRModule fg.fnName [] [fg]
      lookupArg = argument (length p.bindings) args
      gpu : HwTarget -> Either Refusal GpuKernelSpec
      gpu = \hw => do
        let Just spec = extractGpuKernelFromFn hw verified
              | Nothing => refuse UnsupportedTarget fg.fnName "The graph has no legal device launch."
        Right spec
  in case p.target of
    TargetCpuNative => do
      let cpu = targetHardware TgtAppleM2
      ir <- compiled (emitArrayModule cpu verified)
      Right (Emitted "ll" ir "\"profile\":\"apple-m2\"")
    TargetMetalApple => do
      let hw = targetHardware TgtMetalM2
      spec <- gpu hw
      grid <- case evalLaunchGrid spec.launch lookupArg of
        Left err => refuse InvalidBounds (show err) "Supply a representable Metal launch extent."
        Right g => Right g
      msl <- compiled (emitMetal program [spec] hw)
      Right (Emitted "metal" msl.mslSource
        ("\"profile\":\"metal-m2\",\"scratch\":" ++ show spec.sharedMemBytes ++ "," ++ launchJson grid))
    TargetNvidiaSm86 => do
      spec <- gpu targetPtxSm86
      grid <- case evalPtxLaunchGrid spec.launch lookupArg of
        Left err => refuse InvalidBounds err "Supply a representable sm_86 launch extent."
        Right DispatchEmpty => refuse UnsupportedShape "empty PTX launch" "No threads are required. Omit dispatch."
        Right g => Right g
      ptx <- compiled (emitPTX program [spec] targetPtxSm86)
      let [plan] = ptx.bindingPlans
            | _ => refuse CompileError fg.fnName "Expected one PTX entry."
      Right (Emitted "ptx" ptx.ptxSource
        ("\"profile\":\"sm_86\",\"scratch\":" ++ show (plan.staticSharedBytes + plan.dynamicSharedBytes)
         ++ ",\"registerLimit\":" ++ show plan.maxRegsPerThread ++ "," ++ launchJson grid))
    TargetTpuStableHlo => case lowerUOpWithBindingPlan verified [] of
      Left err => refuse UnsupportedTarget (show err) "Retain the source arithmetic contract on a supported backend."
      Right hlo => Right (Emitted "mlir" hlo.stableHloText
        ("\"profile\":\"stablehlo\",\"argumentShapes\":" ++ show (map (.physicalShape) hlo.bindingPlan.argBindings)
          ++ ",\"resultShapes\":" ++ show (map (.physicalShape) hlo.bindingPlan.outBindings)))
  where
    argument : Nat -> List Nat -> Nat -> Maybe Integer
    argument slot [n] i = if slot == i then Just (cast n) else Nothing
    argument _ _ _ = Nothing

payload : Buffer -> Double -> IO Bits64
payload scratch value = do
  setDouble scratch 0 value
  getBits64 scratch 0

putValue : Buffer -> Buffer -> Encoding a -> Int -> a -> IO ()
putValue _ buf Index64 i x = setBits64 buf (i * 8) (cast x)
putValue scratch buf (Elements Singles) i x = do
  bits <- payload scratch x
  setBits32 buf (i * 4) (UOp.Schedule.Spec.f64BitsToF32Bits bits)
putValue _ buf (Elements HalfBits) i x = setBits16 buf (i * 2) x
putValue _ buf (Elements BrainBits) i x = setBits16 buf (i * 2) x

-- Read each backing directly. Building a boxed list of samples doubles
-- the lifetime of the source and erases the bound we already know.
packValues : Vector n a -> (Int -> a -> IO ()) -> (i, left : Nat) -> (0 fits : i + left = n) -> IO ()
packValues _ _ _ Z _ = pure ()
packValues xs put i (S left) fits = do
  let 0 next = trans (plusSuccRightSucc i left) fits
      0 inside : LT i n
      inside = replace {p = LTE (S i)} next (lteAddRight (S i))
  put (cast i) (index1 xs (natToFinLT i {prf = inside}))
  packValues xs put (S i) left next

writeInput : Buffer -> String -> Input -> IO (Either Refusal ())
writeInput scratch dir (Backing bid fmt xs) = do
  let [<n] = shape xs
      bytes : Int = cast (n * dtypeBytes (elementType fmt))
  Just buf <- newBuffer (max 1 bytes)
    | Nothing => pure (refuse InvalidBounds "input allocation" "Reduce the backing size.")
  packValues xs (putValue scratch buf fmt) 0 n Refl
  Right () <- writeBufferToFile (dir ++ "/" ++ show bid ++ ".bin") buf bytes
    | Left (err, _) => pure (refuse CompileError (show err) "Supply a writable output directory.")
  pure (Right ())

writeText : String -> String -> IO (Either Refusal ())
writeText path str = do
  Right () <- writeFile path str
    | Left err => pure (refuse CompileError (show err) "Supply a writable output directory.")
  pure (Right ())

||| Produce the source, original backing storage and a launch manifest.
export
compileArray : String -> DeviceTarget -> RowBinding -> ArrayCall -> IO (Either Refusal ())
compileArray dir target mode call = do
  let (p, sources) = describe target call
      (rows, literal, results) = case p.opKind of
        OpProject m _ _ seed => (m, seed, RawRows)
        OpRowReduce _ m _ seed outs => (m, seed, outs)
        OpScale m _ factor => (m, factor, RawRows)
        OpWeightedRows m _ _ seed => (m, seed, RawRows)
      args : List Nat = case mode of
        StaticRows => []
        RuntimeRows => [rows]
  Just scratch <- newBuffer 8
    | Nothing => pure (refuse CompileError "scalar conversion" "Provide an eight-byte scratch buffer.")
  bits <- payload scratch literal
  outputs <- case results of
    RawRows => pure RawRows
    ScaledRows f => ScaledRows <$> payload scratch f
    BothRows f => BothRows <$> payload scratch f
  let Right kernel = lower mode p bits outputs | Left err => pure (Left err)
  let Right artifact = emit p args kernel | Left err => pure (Left err)
  if length (nub (map identity sources)) /= length sources
    then pure (refuse InvalidBounds "ambiguous allocation identity"
                 "Use Gram for tied storage or assign distinct backing identities.")
    else do
      written <- traverse (writeInput scratch dir) sources
      let Right _ = sequence written | Left err => pure (Left err)
      Right () <- writeText (dir ++ "/kernel." ++ artifact.suffix) artifact.code
        | Left err => pure (Left err)
      writeText (dir ++ "/plan.json")
        ("{\"operation\":" ++ renderPlanJson p ++ ",\"args\":" ++ show args ++ "," ++ artifact.metadata ++ "}\n")
