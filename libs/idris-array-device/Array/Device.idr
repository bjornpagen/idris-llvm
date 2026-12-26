-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Compile explicit array operations. The client supplies typed views and
||| actual data. The compiler owns the graph, schedule and buffer ABI.
module Array.Device

import Array
import Array.Core
import public Array.Device.DagPlan
import Array.Device.GpuPlan
import Array.Device.Graph
import Data.Bits
import Data.Maybe
import Data.SortedMap as M
import Hash.KT128
import System.Directory
import UOp.Emit.GpuCommon
import UOp.Schedule.Legality
import UOp.Schedule.Physical
import UOp.Wire
import public Array.ML
import Data.Buffer
import Data.Fin
import Data.List
import Data.Nat
import Data.String
import Data.Vect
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

export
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
  if any (> 9223372036854775807) (the (List Nat) [b.rows, b.cols, b.offset, b.rowStride, b.colStride, b.backingBytes])
    then refuse InvalidBounds b.slotName "Use dimensions and byte addresses representable by i64."
    else if capacity /= b.backingElems || capacity * dtypeBytes b.dtype /= b.backingBytes
         || b.offset > capacity || storageSpan b.rows b.cols b.rowStride b.colStride b.offset > capacity
      then refuse InvalidBounds b.slotName "Supply backing storage covering every element of the view."
      else Right ()

lower : RowBinding -> ExecutionPlanDesc -> Bits64 -> RowResult Bits64 -> Either Refusal KernelSource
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
    (OpProject m k n _, [a, b, c]) => do
      unless (a.rows == m && a.cols == k && b.rows == k && b.cols == n && c.rows == m && c.cols == n)
        (refuse UnsupportedShape p.planName "Match each projection view to its ordered axes.")
      layout <- if dense b then Right RhsNormal
                else if b.offset == 0 && b.rowStride == 1 && b.colStride == k then Right RhsTransposed
                else refuse UnsupportedShape b.slotName "Use a contiguous RHS or its transpose."
      if dense a
        then Right (denseProduct p.planName (rows m) n k prec layout (arithmetic p.arithPolicy) bits)
        else refuse UnsupportedShape a.slotName "Use contiguous left-hand rows."
    (OpRowReduce ReduceSum m _ _ _, x :: _) =>
      Right (generalKernel (rowGraph p.planName (rows m) x (Sum (arithmetic p.arithPolicy) bits outputs)))
    (OpScale m _ _, [x, _]) => Right (generalKernel (rowGraph p.planName (rows m) x (Scale bits)))
    (OpWeightedRows m _ _ _, _) => Right (generalKernel (weightedGraph p.planName (rows m) bits))
    _ => refuse UnsupportedShape p.planName "Use a projection, row sum, weighted rows or scale."

||| Only indexed shaders carry strides. The device host independently
||| refuses to reinterpret a strided buffer as a dense session binding.
data CheckIndex = Csr Nat Nat | Bounded Nat Nat

data ABI = Indexed OpKind (List LaunchArg) | Dense

roleCode : Placement -> Bits8
roleCode ResidentReadOnly = 1
roleCode MutableState = 2
roleCode CallerInput = 3
roleCode CallerOutput = 4
roleCode ScratchWorkspace = 5

encoding : DType -> (Bits8,Ty)
encoding F32 = (1,TF32)
encoding F16 = (2,TF16)
encoding BF16 = (3,TBF16)
encoding F64 = (4,TF64)
encoding I64 = (5,TInt W64 Signed)
encoding I32 = (6,TInt W32 Signed)

access : DagAccess -> Bits8
access AccRead = 1
access AccWrite = 2
access AccReadWrite = 3

numbered : List a -> List (Nat,a)
numbered = go 0 where
  go : Nat -> List a -> List (Nat,a)
  go _ [] = []
  go n (x::xs) = (n,x) :: go (S n) xs

Registry : Type -> Type
Registry a = M.SortedMap String (Nat,a)

keysFor : (a -> String) -> List a -> Either String (Registry a)
keysFor name xs =
  let m = M.fromList (map (\p => (name (snd p),p)) (numbered xs)) in
  if length (M.toList m) == length xs then Right m else Left "duplicate GPU identifier"

resolve : Registry a -> String -> Either String (Nat,a)
resolve m s = maybe (Left ("unbound GPU reference " ++ s)) Right (M.lookup s m)

storage : String -> Maybe Block -> DagAlloc -> Either String Block
storage src weights a = do
  let align : Bits64 = cast a.align
  unless (a.align > 0 && (align .&. (align - 1)) == 0) (Left "invalid GPU alignment")
  back <- case a.backing of
    BackZero => Right (byte 1)
    BackCaller => Right (byte 2)
    BackSafetensors path ten => do
      Just image <- pure weights | Nothing => Left "missing weight image"
      unless (path == src && a.role == ResidentReadOnly) (Left "inconsistent weight source")
      pure (image <+> label ten)
    BackFile => Right (byte 5)
  pure (label a.id <+> byte (roleCode a.role) <+> extent a.bytes <+> extent a.align <+> back)

record Port where
  constructor Resolved
  ordinal : Nat
  view : DagView
  owner : Nat
  alloc : DagAlloc

port : Registry DagAlloc -> (Nat,DagView) -> Either String Port
port allocs (ord,v) = do
  (i,a) <- resolve allocs v.allocId
  let u = dtypeBytes v.dtype
      end = storageSpan v.rows v.cols v.rowStride v.colStride 0
  unless (v.byteOffset + u * end <= a.bytes && mod v.byteOffset u == 0)
      (Left ("GPU view outside storage " ++ v.id))
  pure (Resolved ord v i a)

viewBlock : M.SortedMap String Bits8 -> Port -> Either String Block
viewBlock uses (Resolved _ v a owner) = do
  Just mode <- pure (M.lookup v.id uses) | Nothing => Left ("unused view " ++ v.id)
  let u = dtypeBytes v.dtype
  when ((mode .&. 2) /= 0 && owner.role == ResidentReadOnly) (Left "weight mutation")
  pure (label v.id <+> count32 a <+> byte (fst (encoding v.dtype))
        <+> byte (if v.transposed then 1 else 0) <+> byte mode <+> count32 2
        <+> extent v.byteOffset <+> extent v.rows <+> extent v.cols
        <+> extent (v.rowStride * u) <+> extent (v.colStride * u))

mark : M.SortedMap String Bits8 -> DagBinding -> M.SortedMap String Bits8
mark m (BindBuf v r) = M.insert v (access r .|. fromMaybe 0 (M.lookup v m)) m
mark m _ = m

viewAt : Registry Port -> String -> Either String Port
viewAt vs s = snd <$> resolve vs s

denseArg : Registry Port -> DagBinding -> Either String LaunchArg
denseArg _ (BindI64 i) = Right (IntArg W64 Signed i)
denseArg vs (BindBuf s r) = do
  Resolved _ v a owner <- viewAt vs s
  unless (not v.transposed && v.rowStride == v.cols && v.colStride == 1)
    (Left ("dense kernel requires contiguous " ++ s))
  let bytes = v.rows * v.cols * dtypeBytes v.dtype
  pure (SliceArg a v.byteOffset bytes owner.bytes owner.align
        (if access r == 1 then ParamReadOnly else ParamReadWrite) (TLArray 1 (snd (encoding v.dtype))))

-- A contiguous slice can have the right byte count and still exchange
-- the two weight axes. Dense sessions bind physical, prepacked shapes.
denseArgs : Registry Port -> VerifiedKernel -> List DagBinding -> Either String (List LaunchArg)
denseArgs vs kernel slots = do
  args <- traverse (denseArg vs) slots
  let Just (_,_,b) = productGrid kernel | Nothing => Right args
      (BindBuf x _ :: BindBuf w _ :: BindBuf y _ :: rest) = slots | _ => Left "product ports"
  a <- (.view) <$> viewAt vs x
  r <- (.view) <$> viewAt vs w
  c <- (.view) <$> viewAt vs y
  let rows = case (b.rows, rest) of
        (BoundNat m, []) => a.rows == m
        (BoundArg 3, [BindI64 m]) => cast a.rows == m
        _ => False
      dims = case b.rhs of
        RhsStrided False _ => (a.cols, c.cols)
        RhsStrided True _ => (c.cols, a.cols)
        RhsBlockedN width => (natCeilDiv c.cols width * a.cols, width)
  unless (rows && a.rows == c.rows && b.inner == BoundNat a.cols && b.cols == BoundNat c.cols &&
          (r.rows,r.cols) == dims) (Left "product view shape mismatch")
  Right args

record Render where
  constructor Rendered
  source : String
  alignment : List Nat
  registers : Nat

render : (p : GpuProfileId) -> GpuKernelSpec p -> Either String Render
render (ProfMetal tier) s = do
  code <- mapFst show (emitMetal [s])
  let align = \t => (if s.usesTensorMma && isArrayTy t then 2 else 1) * deviceStride (arrayElemTy t)
  pure (Rendered code (map (align . (.ty)) s.params) 0)
render (ProfPtx tier) s = do
  ptx <- mapFst show (emitPTX tier [s])
  [plan] <- pure ptx.bindingPlans | _ => Left "expected one PTX entry"
  pure (Rendered ptx.ptxSource (map (.alignBytes) plan.params) plan.maxRegsPerThread)

engine : MatrixEngine p -> Bits64
engine AppleMatrix = 1
engine Metal4CoopMatrix = 3
engine (TcGen05Matrix _) = 9
engine (AmpereMatrix _) = 1

features : GpuKernelSpec p -> Bits64
features s =
  let flag : Bits64 = if any (\a => arrayElemTy a.ty == TBF16) s.params then 4 else 0
  in case s.launch of MapTiledMma c => flag .|. engine c.engine; _ => flag

slot : Registry Port -> DagBinding -> KernelParam -> Nat -> Either String (Block, Block)
slot vs (BindBuf s r) param align = do
  Resolved i v _ a <- viewAt vs s
  let (dt,t) = encoding v.dtype
  unless (isArrayTy param.ty && arrayElemTy param.ty == t && align >= dtypeBytes v.dtype &&
          align <= a.align && (param.access == ParamReadOnly) == (access r == 1))
    (Left ("GPU argument ABI mismatch " ++ s))
  pure (byte 1 <+> byte dt <+> byte (access r) <+> extent align, count32 i)
slot _ (BindI64 i) param align = do
  unless (param.ty == TInt W64 Signed && align == 8 && i >= -9223372036854775808 && i <= 9223372036854775807)
    (Left "GPU scalar ABI mismatch")
  pure (byte 2 <+> byte 5 <+> byte 0 <+> extent 8, word64 (cast i))

record Operation where
  constructor Op
  definition : Block
  dispatch : Block
  needs : Bits64

encodeOp : {p : GpuProfileId} -> {0 spec : GpuKernelSpec p} -> BoundLaunch p spec ->
           Bits8 -> Registry Port -> String -> DagKernel -> Either String Operation
encodeOp ready law vs name k = do
  let s = boundSpec ready
  DispatchRun x y z bx by bz <- pure (boundGrid ready) | _ => Left "empty operation in live DAG"
  rendered <- render p s
  unless (length s.params == length k.bindings && length rendered.alignment == length s.params)
    (Left ("GPU argument count mismatch " ++ name))
  args <- sequence (zipWith3 (slot vs) k.bindings s.params rendered.alignment)
  let needs = features s
      def = label s.name <+> codeBytes rendered.source <+> byte law <+> word64 needs
          <+> label (launchModeName s.launch) <+> count32 (gpuLimits p).group.subgroupWidth
          <+> extent s.staticBill.staticSharedBytes <+> extent s.staticBill.dynamicSharedBytes
          <+> count32 rendered.registers <+> table fst args
      run = foldMap (\n => byte 1 <+> extent n) (the (List Nat) [x,y,z])
          <+> count32 bx <+> count32 by <+> count32 bz <+> foldMap snd args <+> byte 1
  pure (Op def run needs)

compile : (p : GpuProfileId) -> ABI -> Registry Port -> String -> DagKernel -> Either String (Maybe Operation)
compile p abi vs name k = do
  verified <- mapFst show (verifySource (gpuProfileTarget p) k.kernel)
  let request : PlanRequest p = case (abi,k.arith) of
        (Indexed (OpProject {}) _, RelaxedMma _) => ReqMatrixAuto
        (Dense, RelaxedMma _) => ReqMatrixAuto
        _ => ReqElement
  spec <- mapFst show (planGpuKernel p request verified)
  law <- fpCode <$> mapFst show (requireArithmetic (arithmetic k.arith) spec)
  args <- case abi of Dense => denseArgs vs verified k.bindings; Indexed _ xs => Right xs
  Right ready <- pure (bindLaunch spec args) | Left e => Left (show e)
  case (abi, boundGrid ready) of
    (Indexed _ _,DispatchEmpty) => Right Nothing
    _ => Just <$> encodeOp ready law vs name k

record Batch where
  constructor Acc
  next : Nat
  programs : List Operation
  calls : List Block

-- Only an invocation's identity and predecessors vary between uses.
-- The first binding survives intervening local declarations unchanged.
assemble : GpuProfileId -> ABI -> Registry Port -> Registry String -> Batch -> Series -> Either String Batch
assemble p abi vs ids acc (Begin (Run name deps k) rest) = do
  emit <- site name deps
  Just op <- compile p abi vs name k | Nothing => Right acc
  foldlM (later op) (add acc op emit) rest
  where
    earlier : Nat -> List Nat -> Bool
    earlier _ [] = True
    earlier i [x] = x < i
    earlier i (x :: xs@(y :: _)) = x < y && earlier i xs

    site : String -> List String -> Either String (Nat -> Block)
    site key names = do
      (i,_) <- resolve ids key
      parents <- sort . map fst <$> traverse (resolve ids) names
      unless (earlier i parents) (Left "invalid dispatch dependencies")
      let mode : Bits8 = case abi of Dense => 2; Indexed _ _ => 1
      pure (\j => label key <+> count32 j <+> byte mode <+> table count32 parents)

    add : Batch -> Operation -> (Nat -> Block) -> Batch
    add (Acc n ops calls) op emit = Acc (S n) (op :: ops) ((emit n <+> op.dispatch) :: calls)

    later : Operation -> Batch -> Dispatch Later -> Either String Batch
    later first b (Run key names action) = do
      emit <- site key names
      case action of
        RepeatFirst => pure ({calls $= ((emit acc.next <+> first.dispatch) ::)} b)
        Local body => do
          Just op <- compile p abi vs key body | Nothing => Right b
          pure (add b op emit)

record Program where
  constructor Built
  launches : Nat
  featuresUsed : Bits64
  layouts, definitions, runs, results : Block

obligation : CheckIndex -> Block
obligation (Csr i n) = byte 1 <+> count32 i <+> extent n
obligation (Bounded i n) = byte 2 <+> count32 i <+> extent n

declarations : Series -> List DagKernel
declarations (Begin first rest) = first.action :: mapMaybe (\d => case d.action of
  Local body => Just body
  RepeatFirst => Nothing) rest

prepare : GpuProfileId -> ABI -> List DagAlloc -> List DagView -> List Series ->
          Either String (Program, List FnGraph)
prepare p abi allocs views kernels = do
  owners <- keysFor (.id) allocs
  ports <- traverse (port owners) (numbered views)
  vs <- keysFor (\x => x.view.id) ports
  ks <- keysFor id (concatMap (\s => s.first.id :: map (.id) s.rest) kernels)
  let bodies = concatMap declarations kernels
      uses = foldl (\u,k => foldl mark u k.bindings) M.empty bodies
      outputs = filter (\x => x.alloc.role == CallerOutput) ports
      checks = case abi of
        Indexed (OpWeightedRows _ entries samples _) _ => [Csr 0 entries, Bounded 1 samples]
        _ => []
  layouts <- traverse (viewBlock uses) ports
  batch <- foldlM (assemble p abi vs ks) (Acc 0 [] []) kernels
  let ops = reverse batch.programs
  when (null outputs || (null ops && any (\x => x.alloc.bytes /= 0) outputs))
    (Left "no producer for GPU output")
  let flags = foldl (\a,o => a .|. o.needs) 0 ops
      program = Built (length batch.calls) flags (table id layouts) (table (.definition) ops)
                  (count32 0 <+> table id (reverse batch.calls))
                  (table (\x => count32 x.ordinal <+> byte 1) outputs <+> table obligation (if null ops then [] else checks))
  pure (program, map (sourceGraph . (.kernel)) bodies)

Image : Type
Image = (Buffer, Digest)

issue : {p : GpuProfileId} -> Origin p -> Program -> List DagAlloc -> String ->
        WeightSet -> IO (Either String (String,Image))
issue {p} src code allocs path w = do
  let physical = if code.launches == 0 then map ({backing := BackZero}) allocs else allocs
  weights <- if any (\a => case a.backing of BackSafetensors _ _ => True; _ => False) physical
                then Just <$> weightsFile w.outDir w.safetensorsPath
                else pure Nothing
  let Right storageRows = traverse (storage path weights) physical
        | Left err => pure (Left err)
  Right artifact <- seal p src code.featuresUsed
    [label w.planName <+> table id storageRows,code.layouts,code.definitions,code.runs,code.results]
    | Left err => pure (Left err)
  pure (Right (w.outDir,artifact))

writePlans : List (String, Image) -> IO (Either String ())
writePlans [] = pure (Right ())
writePlans ((dir,image) :: rest) = do
  created <- createDir dir
  case created of
    Left FileExists => write
    Left err => pure (Left ("cannot create " ++ dir ++ ": " ++ show err))
    Right () => write
  where
    write : IO (Either String ())
    write = do
      Right () <- publish dir image | Left err => pure (Left err)
      writePlans rest

distinctTargets : String -> List String -> Either String ()
distinctTargets _ [] = Right ()
distinctTargets what (x :: xs) =
  if elem x xs then Left ("duplicate plan " ++ what ++ ": '" ++ x ++ "'") else distinctTargets what xs

||| Validate every weight binding and seal every plan before publication.
export
emitWeightSets : DagPlan -> WeightSet -> List WeightSet -> IO (Either String (Nat, Nat))
emitWeightSets plan first more = do
  let targets = first :: more
      profile = ProfMetal plan.tier
      valid = \s => s /= "" && not (elem '\0' (unpack s))
  let True = plan.name == first.planName && all (\t => valid t.planName && valid t.outDir && valid t.safetensorsPath) targets
      | False => pure (Left "incomplete plan destinations")
  let Right () = distinctTargets "name" (map (.planName) targets) | Left err => pure (Left err)
  let Right () = distinctTargets "directory" (map (.outDir) targets) | Left err => pure (Left err)
  let Right (program,graphs) = prepare profile Dense plan.allocs plan.views plan.kernels | Left err => pure (Left err)
  Right src <- origin profile graphs | Left err => pure (Left err)
  Right plans <- sequence <$> traverse (issue src program plan.allocs first.safetensorsPath) targets
    | Left err => pure (Left err)
  Right () <- writePlans plans | Left err => pure (Left err)
  pure (Right (program.launches, length plans))

-- Output names identify distinct fresh storage. Tied read-only operands
-- contribute two views but only one physical allocation.
rootId : TensorBindingDesc -> String
rootId b = if b.placement == CallerOutput then b.slotName else show b.backingId

arrayAllocation : TensorBindingDesc -> DagAlloc
arrayAllocation b = MkDagAlloc (rootId b) b.placement b.backingBytes 16
  (if b.placement == CallerOutput then BackZero else BackFile)

arrayView : TensorBindingDesc -> DagView
arrayView b = MkDagView b.slotName (rootId b) b.dtype b.rows b.cols b.rowStride b.colStride
                         (b.offset * dtypeBytes b.dtype) (b.orientation == Transposed)

indexed : GpuProfileId -> ExecutionPlanDesc -> List Nat -> List LaunchArg -> KernelSource -> List Input ->
          IO (Either String (Image, List Input))
indexed profile p args bindings graph sources = do
  let allocs = nubBy (\a,b => a.id == b.id) (map arrayAllocation p.bindings)
      slots = map (\b => BindBuf b.slotName (if b.placement == CallerOutput then AccWrite else AccRead)) p.bindings
      op = MkDagKernel graph p.arithPolicy (slots ++ map (BindI64 . cast) args)
      abi = Indexed p.opKind bindings
  let Right (prog,graphs) = prepare profile abi allocs (map arrayView p.bindings) [Begin (Run p.planName [] op) []] | Left err => pure (Left err)
  Right src <- origin profile graphs | Left err => pure (Left err)
  Right (_,image) <- issue src prog allocs "" (MkWeightSet "" p.planName "") | Left err => pure (Left err)
  pure (Right (image, if prog.launches == 0 then [] else sources))

arguments : ExecutionPlanDesc -> List Input -> List Nat -> Either Refusal (List LaunchArg)
arguments p sources args = do
  let fresh = S (foldl (\n, b => max n b.backingId) 0 p.bindings)
  buffers <- bind fresh p.bindings
  pure (buffers ++ map (IntArg W64 Signed . cast) args)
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
packValues : {0 n : Nat} -> Vector n a -> (Int -> a -> IO ()) -> (i, left : Nat) -> (0 fits : i + left = n) -> IO ()
packValues _ _ _ Z _ = pure ()
packValues {n} xs put i (S left) fits = do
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

||| Verify one launch and emit its executable and backing storage.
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
  let Right bindings = arguments p sources args | Left err => pure (Left err)
  case p.target of
    TargetGpu profile => do
      Right (image,required) <- indexed profile p args bindings kernel sources | Left err => pure (compiled (Left err))
      Right _ <- sequence <$> traverse (writeInput scratch dir) required | Left err => pure (Left err)
      compiled <$> publish dir image
    TargetCpuNative => do
      let host = resolveHost SpecHost
      let Right ir = verifySource (targetHardware host) kernel >>= flip emitArrayModule bindings
            | Left err => pure (compiled (Left (show err)))
      Right _ <- sequence <$> traverse (writeInput scratch dir) sources | Left err => pure (Left err)
      Right () <- writeText (dir ++ "/kernel.ll") ir | Left err => pure (Left err)
      writeText (dir ++ "/plan.json")
        ("{\"operation\":" ++ renderPlanJson p ++ ",\"args\":" ++ show args ++
         ",\"alignBytes\":" ++ show (map (const (the Nat 1)) bindings) ++
         ",\"profile\":" ++ show (targetName host) ++ "}\n")
