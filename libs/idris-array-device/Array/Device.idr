-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Compile explicit array operations. The client supplies typed views and
||| actual data. The compiler owns the graph, schedule and buffer ABI.
module Array.Device

import Array.Core
import Array.Device.Graph
import public Array.ML
import Data.Bits
import Data.Buffer
import Data.List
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

||| The ABI separates read-only backing storage from a fresh result.
||| A tied product owns one input, so both reads necessarily agree.
public export
data ArrayCall : Type where
  Multiply : ArithPolicy -> Double -> MatrixView m k Double -> MatrixView k n Double -> ArrayCall
  Gram : MatrixView m k Double -> ArrayCall
  RowSum : Double -> MatrixView m k Double -> ArrayCall
  ScaleBy : Double -> MatrixView m n Double -> ArrayCall

record Input where
  constructor Backing
  identity : Nat
  values : List Double

input : MatrixView m n Double -> Input
input v = Backing v.backingId (foldrArray (::) [] v.backing)

inputs : ArrayCall -> List Input
inputs (Multiply _ _ x w) = [input x, input w]
inputs (Gram x) = [input x]
inputs (RowSum _ x) = [input x]
inputs (ScaleBy _ x) = [input x]

describe : DeviceTarget -> ArrayCall -> ExecutionPlanDesc
describe target (Multiply arith seed x w) = planProjection "projection" target arith f32Precision seed x w
describe target (Gram x) = planProjectionTransposed "gram" target StrictOrder f32Precision 0.0 x x
describe target (RowSum seed x) = planRowReduce "row_sum" target StrictOrder f32Precision ReduceSum seed x
describe target (ScaleBy factor x) = planScale "scale" target factor x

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
checkView : TensorBindingDesc -> Either Refusal ()
checkView b =
  if b.dtype /= F32 || b.packing /= KeepStrided
    then refuse UnsupportedArithContract b.slotName "Supply unpacked F32 storage."
    else if any (> 9223372036854775807) [b.rows, b.cols, b.offset, b.rowStride, b.colStride, b.backingBytes]
      then refuse InvalidBounds b.slotName "Use dimensions and byte addresses representable by i64."
      else Right ()

dense : TensorBindingDesc -> Bool
dense x = x.offset == 0 && x.rowStride == x.cols && x.colStride == 1

lower : RowBinding -> ExecutionPlanDesc -> Bits64 -> Either Refusal VerifiedKernel
lower mode p bits = do
  traverse_ checkView p.bindings
  let rows = case mode of
               StaticRows => FixedRows
               RuntimeRows => const ArgumentRows
  fg <- case (p.opKind, p.bindings) of
    (OpProject m k n _, [a, b, _]) => do
      layout <- if dense b then Right RhsNormal
                else if b.offset == 0 && b.rowStride == 1 && b.colStride == k then Right RhsTransposed
                else refuse UnsupportedShape b.slotName "Use a contiguous RHS or its transpose."
      if dense a
        then Right (denseGraph p.planName (rows m) n k PrecF32 layout (flags p.arithPolicy) bits)
        else refuse UnsupportedShape a.slotName "Use contiguous left-hand rows."
    (OpRowReduce ReduceSum m _ _, [x, _]) =>
      Right (rowGraph p.planName (rows m) x (Sum (flags p.arithPolicy) bits))
    (OpScale m _ _, [x, _]) => Right (rowGraph p.planName (rows m) x (Scale bits))
    _ => refuse UnsupportedShape p.planName "Use a projection, row sum or scale."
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
        ("\"profile\":\"stablehlo\",\"argumentShapes\":" ++ show (map (.physicalShape) hlo.bindingPlan.argBindings)))
  where
    argument : Nat -> List Nat -> Nat -> Maybe Integer
    argument slot [n] i = if slot == i then Just (cast n) else Nothing
    argument _ _ _ = Nothing

payload : Buffer -> Double -> IO Bits64
payload scratch value = do
  setDouble scratch 0 value
  getBits64 scratch 0

writeInput : Buffer -> String -> Input -> IO (Either Refusal ())
writeInput scratch dir b = do
  let bytes : Int = cast (length b.values * 4)
  Just buf <- newBuffer (max 1 bytes)
    | Nothing => pure (refuse InvalidBounds "input allocation" "Reduce the backing size.")
  packValues buf 0 b.values
  Right () <- writeBufferToFile (dir ++ "/" ++ show b.identity ++ ".f32") buf bytes
    | Left (err, _) => pure (refuse CompileError (show err) "Supply a writable output directory.")
  pure (Right ())
  where
    packValues : Buffer -> Int -> List Double -> IO ()
    packValues buf i [] = pure ()
    packValues buf i (x :: xs) = do
      bits <- payload scratch x
      setBits32 buf i (UOp.Schedule.Spec.f64BitsToF32Bits bits)
      packValues buf (i + 4) xs

writeText : String -> String -> IO (Either Refusal ())
writeText path str = do
  Right () <- writeFile path str
    | Left err => pure (refuse CompileError (show err) "Supply a writable output directory.")
  pure (Right ())

||| Produce the source, original F32 backing storage and a typed launch
||| manifest. Publishing the manifest last keeps partial builds unusable.
export
compileArray : String -> DeviceTarget -> RowBinding -> ArrayCall -> IO (Either Refusal ())
compileArray dir target mode call = do
  let p = describe target call
      (rows, literal) = case p.opKind of
        OpProject m _ _ seed => (m, seed)
        OpRowReduce _ m _ seed => (m, seed)
        OpScale m _ factor => (m, factor)
      args : List Nat = case mode of
        StaticRows => []
        RuntimeRows => [rows]
  Just scratch <- newBuffer 8
    | Nothing => pure (refuse CompileError "scalar conversion" "Provide an eight-byte scratch buffer.")
  bits <- payload scratch literal
  let Right kernel = lower mode p bits | Left err => pure (Left err)
  let Right artifact = emit p args kernel | Left err => pure (Left err)
  let sources = inputs call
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
