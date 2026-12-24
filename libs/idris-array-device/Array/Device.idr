-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Compile explicit array operations. The client supplies typed views and
||| actual data. The compiler owns the graph, schedule and buffer ABI.
module Array.Device

import Array
import Array.Core
import Array.Device.Graph
import public Array.ML
import Data.Buffer
import Data.Fin
import Data.List
import Data.Nat
import Data.String
import System.File
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Emit.LLVM.Module
import UOp.Emit.Metal
import UOp.Emit.PTX
import UOp.Schedule.Contraction
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types

%default total

||| Runtime rows have an i64 argument. Static rows are graph constants.
public export
data RowBinding = StaticRows | RuntimeRows

arithmetic : ArithPolicy -> FpContract
arithmetic p = MkFpContract (allowsFmaContraction p) (allowsReductionReassoc p)
                            (allowsScaleFactoring p) (allowsApproxMath p) (allowsAccumWidening p)

refuse : RefusalReason -> String -> String -> Either Refusal a
refuse reason what advice = Left (MkRefusal what "Array.Device" reason advice)

compiled : Either String a -> Either Refusal a
compiled (Left err) = refuse CompileError err "Check the kernel's shape, addressing and arithmetic contract."
compiled (Right x) = Right x

dense : TensorBindingDesc -> Bool
dense x = x.offset == 0 && x.rowStride == x.cols && x.colStride == 1

-- The packed vector determines input capacity. Two views of one read-only
-- input can name the same vector. Each anonymous output gets fresh storage.
checkView : List Input -> DType -> TensorBindingDesc -> Either Refusal ()
checkView sources storage b = do
  let expected = case b.role of
        RoleOutput => F32
        RoleIndices => I64
        RoleOffsets => I64
        _ => storage
  if b.dtype /= expected || b.packing /= KeepStrided
    then refuse UnsupportedArithContract b.slotName "Supply unpacked storage matching the declared element type."
    else Right ()
  capacity <- case b.role of
    RoleOutput => do
      if b.backingId == 0 && b.placement == CallerOutput && dense b
        then Right (b.rows * b.cols)
        else refuse InvalidBounds b.slotName "Use a fresh, contiguous result per output."
    _ => do
      let Just (Backing _ fmt xs) = find (\x => identity x == b.backingId) sources
            | Nothing => refuse InvalidBounds b.slotName "Supply the referenced input backing."
          [<n] = shape xs
      if elementType fmt == b.dtype
        then Right n
        else refuse UnsupportedArithContract b.slotName "Match input encoding to the view."
  if any (> 9223372036854775807) [b.rows, b.cols, b.offset, b.rowStride, b.colStride, b.backingBytes]
    then refuse InvalidBounds b.slotName "Use dimensions and byte addresses representable by i64."
    else if capacity /= b.backingElems || capacity * dtypeBytes b.dtype /= b.backingBytes
         || storageSpan b.rows b.cols b.rowStride b.colStride b.offset > capacity
      then refuse InvalidBounds b.slotName "Supply backing storage covering every element of the view."
      else Right ()

lower : RowBinding -> ExecutionPlanDesc -> Bits64 -> RowResult Bits64 -> Either Refusal FnGraph
lower mode p bits outputs = do
  prec <- case p.precision.storageDType of
    F32 => Right PrecF32
    F16 => Right PrecF16F32
    BF16 => Right PrecBF16F32
    _ => refuse UnsupportedArithContract p.planName "Use F32 accumulation over F32, F16 or BF16."
  let rows = case mode of
               StaticRows => FixedRows
               RuntimeRows => const ArgumentRows
  case (p.opKind, p.bindings) of
    (OpProject m k n _, [a, b, _]) => do
      layout <- if dense b then Right RhsNormal
                else if b.offset == 0 && b.rowStride == 1 && b.colStride == k then Right RhsTransposed
                else refuse UnsupportedShape b.slotName "Use a contiguous RHS or its transpose."
      if dense a
        then Right (denseGraph p.planName (rows m) n k prec layout (arithmetic p.arithPolicy) bits)
        else refuse UnsupportedShape a.slotName "Use contiguous left-hand rows."
    (OpRowReduce ReduceSum m _ _ _, x :: _) =>
      Right (rowGraph p.planName (rows m) x (Sum (arithmetic p.arithPolicy) bits outputs))
    (OpScale m _ _, [x, _]) => Right (rowGraph p.planName (rows m) x (Scale bits))
    (OpWeightedRows m _ _ _, _) => Right (weightedGraph p.planName (rows m) bits)
    _ => refuse UnsupportedShape p.planName "Use a projection, row sum, weighted rows or scale."

data Product = Emitted String String String | NoLaunch String

tripleJson : (Nat, Nat, Nat) -> String
tripleJson (x, y, z) = "[" ++ joinBy "," [show x, show y, show z] ++ "]"

launchJson : DispatchGrid -> String
launchJson DispatchEmpty = "\"empty\":true"
launchJson (DispatchRun x y z a b c) =
  "\"grid\":" ++ tripleJson (x,y,z) ++ ",\"block\":" ++ tripleJson (a,b,c)

-- Keep the actual ABI order, including runtime extents. The CPU worker
-- emits byte-aligned accesses. Metal matrix tiles can load scalar pairs.
metalAlignment : GpuKernelSpec p -> KernelParam -> Nat
metalAlignment spec slot =
  let lanes : Nat = if spec.usesTensorMma && isArrayTy slot.ty then 2 else 1
  in lanes * deviceStride (arrayElemTy slot.ty)

executable : List LaunchArg -> List Nat -> String -> String -> String -> Either Refusal Product
executable slots alignment ext code fields =
  if length alignment == length slots && all (> 0) alignment
    then Right (Emitted ext code ("\"alignBytes\":" ++ show alignment ++ "," ++ fields))
    else refuse CompileError "unsupported binding layout" "Supply an alignment for every argument."

metalProduct : {p : GpuProfileId} -> {auto 0 apple : gpuBackend p = BackendMetal} ->
               GpuKernelSpec p -> List LaunchArg -> DispatchGrid -> Either Refusal Product
metalProduct spec args grid = do
  msl <- compiled (emitMetal [spec])
  executable args (map (metalAlignment spec) spec.params) "metal" msl
    ("\"profile\":" ++ show (show spec.profile) ++ ",\"simdWidth\":32,\"scratch\":" ++
     show spec.sharedMemBytes ++ "," ++ launchJson grid)

ptxProduct : (tier : PtxTier) -> GpuKernelSpec (ptxProfile tier) -> List LaunchArg ->
             DispatchGrid -> Either Refusal Product
ptxProduct tier spec args grid = do
  ptx <- compiled (emitPTX tier [spec])
  let [plan] = ptx.bindingPlans | _ => refuse CompileError spec.name "Expected one PTX entry."
  executable args (map (.alignBytes) plan.params) "ptx" ptx.ptxSource
    ("\"profile\":" ++ show (show (ptxProfile tier)) ++ ",\"scratch\":" ++ show plan.staticSharedBytes
     ++ ",\"registerLimit\":" ++ show plan.maxRegsPerThread ++ "," ++ launchJson grid)

gpuProduct : (p : GpuProfileId) -> GpuKernelSpec p -> List LaunchArg -> DispatchGrid -> Either Refusal Product
gpuProduct ProfMetalM2Max   = metalProduct
gpuProduct ProfMetalM5Ultra = metalProduct
gpuProduct ProfPtxSm86      = ptxProduct PtxSm86
gpuProduct ProfPtxSm100a    = ptxProduct PtxSm100a
gpuProduct ProfPtxSm120a    = ptxProduct PtxSm120a

deviceTarget : DeviceTarget -> Maybe GpuProfileId
deviceTarget TargetCpuNative = Nothing
deviceTarget TargetMetalApple = Just ProfMetalM2Max
deviceTarget TargetMetalM5Ultra = Just ProfMetalM5Ultra
deviceTarget TargetNvidiaSm86 = Just ProfPtxSm86
deviceTarget TargetNvidiaSm100a = Just ProfPtxSm100a
deviceTarget TargetNvidiaSm120a = Just ProfPtxSm120a

emit : ExecutionPlanDesc -> List Input -> List Nat -> FnGraph -> Either Refusal Product
emit p sources args fg = do
  let fresh = S (foldl (\n, b => max n b.backingId) 0 p.bindings)
  buffers <- bind fresh p.bindings
  let bindings = buffers ++ map (IntArg W64 Signed . cast) args
  case deviceTarget p.target of
    Nothing => do
      let host = resolveHost SpecHost
      verified <- compiled (verifyKernel (targetHardware host) fg)
      ir <- compiled (emitArrayModule verified bindings)
      executable bindings (map (const 1) bindings) "ll" ir ("\"profile\":" ++ show (targetName host))
    Just profile => do
      verified <- compiled (verifyKernel (gpuProfileTarget profile) fg)
      let request : PlanRequest profile = case (p.opKind, p.arithPolicy) of
            (OpProject {}, RelaxedMma _) => ReqMatrixAuto
            _ => ReqElement
      Right spec <- pure (planGpuKernel profile request verified)
        | Left err => refuse UnsupportedTarget (show err) "Supply a realizable kernel and arithmetic policy."
      Right receipt <- pure (bindLaunch spec bindings)
        | Left err => refuse InvalidBounds (show err) "Supply representable launch extents and matching storage."
      case boundGrid receipt of
        DispatchEmpty => Right (NoLaunch (show profile))
        grid => gpuProduct profile (boundSpec receipt) (boundArgs receipt) grid
  where
    indexInput : Nat -> List Input -> Either Refusal LaunchArg
    indexInput key [] = refuse InvalidBounds (show key) "Bind the checked index vector."
    indexInput key (Backing k Index64 xs :: rest) =
      if key == k then Right (IndexArg W64 k xs) else indexInput key rest
    indexInput key (_ :: rest) = indexInput key rest

    binding : Nat -> TensorBindingDesc -> Either Refusal LaunchArg
    binding fresh b = do
      let False = b.dtype == I64 | True => indexInput b.backingId sources
      t <- case b.dtype of
        F32 => Right TF32
        F16 => Right TF16
        BF16 => Right TBF16
        _ => refuse UnsupportedArithContract b.slotName "Use a supported device element type."
      let (key, access) = case b.role of
            RoleOutput => (fresh, ParamReadWrite)
            _ => (b.backingId, ParamReadOnly)
      Right (BufferArg key access (TLArray 1 t) b.backingBytes)

    bind : Nat -> List TensorBindingDesc -> Either Refusal (List LaunchArg)
    bind _ [] = Right []
    bind fresh (b :: bs) = [| binding fresh b :: bind (S fresh) bs |]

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
  let True = length (nub (map identity sources)) == length sources
        | False => pure (refuse InvalidBounds "ambiguous allocation identity"
                           "Use Gram for tied storage or assign distinct backing identities.")
  let Right () = traverse_ (checkView sources p.precision.storageDType) p.bindings
        | Left err => pure (Left err)
  Just scratch <- newBuffer 8
    | Nothing => pure (refuse CompileError "scalar conversion" "Provide an eight-byte scratch buffer.")
  bits <- payload scratch literal
  outputs <- case results of
    RawRows => pure RawRows
    ScaledRows f => ScaledRows <$> payload scratch f
    BothRows f => BothRows <$> payload scratch f
  let Right kernel = lower mode p bits outputs | Left err => pure (Left err)
  let Right artifact = emit p sources args kernel | Left err => pure (Left err)
  let publish = \metadata => writeText (dir ++ "/plan.json")
        ("{\"operation\":" ++ renderPlanJson p ++ ",\"args\":" ++ show args ++ "," ++ metadata ++ "}\n")
  case artifact of
    NoLaunch profile => publish ("\"profile\":" ++ show profile ++ "," ++ launchJson DispatchEmpty)
    Emitted suffix code metadata => do
      written <- traverse (writeInput scratch dir) sources
      let Right _ = sequence written | Left err => pure (Left err)
      Right () <- writeText (dir ++ "/kernel." ++ suffix) code
        | Left err => pure (Left err)
      publish metadata
