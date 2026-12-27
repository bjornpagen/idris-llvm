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
import Data.DPair
import Data.Maybe
import Data.SortedMap as M
import Front
import Hash.KT128
import Hash.KT128.Raw
import System.Directory
import UOp.Emit.GpuCommon
import UOp.ExtSym
import UOp.Request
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
import UOp.Schedule.Contraction
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types

%default total

||| Runtime rows have an i64 argument. Static rows are graph constants.
public export
data RowBinding = StaticRows | RuntimeRows

||| Lowering supplies the exact translation of each requested kernel.
||| This library cannot issue a source from a standalone function.
public export
KernelSources : Type
KernelSources = (hw : HwTarget) -> (input : KernelSource) ->
  Either String (Subset (SourceGraph hw UOp.ExtSym.noImports) (\src => src.input.mod = kernelModule (sourceGraph input) []))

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
      let Just (Backing _ src) = find (\x => identity x == b.backingId) sources
            | Nothing => refuse InvalidBounds b.slotName "Supply the referenced input backing."
          (dt, [<n]) = layout src
      if dt == b.dtype
        then Right n
        else refuse UnsupportedArithContract b.slotName "Match input encoding to the view."
  if any (> 9223372036854775807) (the (List Nat) [b.rows, b.cols, b.offset, b.rowStride, b.colStride, b.backingBytes])
    then refuse InvalidBounds b.slotName "Use dimensions and byte addresses representable by i64."
    else if capacity /= b.backingElems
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

||| Only indexed shaders carry strides.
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

engine : MatrixEngine p -> Bits64
engine AppleMatrix = 1
engine Metal4CoopMatrix = 3
engine (TcGen05Matrix _) = 9
engine (AmpereMatrix _) = 1

features : GpuKernelSpec p -> Bits64
features s =
  let flag : Bits64 = if any (\a => arrayElemTy a.ty == TBF16) s.params then 4 else 0
  in case s.launch of MapTiledMma c => flag .|. engine c.engine; _ => flag

slot : Registry Port -> DagBinding -> (KernelParam, Nat) -> Either String (Block, Block)
slot vs (BindBuf s r) (param, align) = do
  Resolved i v _ a <- viewAt vs s
  let (dt,t) = encoding v.dtype
  unless (isArrayTy param.ty && arrayElemTy param.ty == t && align >= dtypeBytes v.dtype &&
          align <= a.align && (param.access == ParamReadOnly) == (access r == 1))
    (Left ("GPU argument ABI mismatch " ++ s))
  pure (byte 1 <+> byte dt <+> byte (access r) <+> extent align, count32 i)
slot _ (BindI64 i) (param, align) = do
  unless (param.ty == TInt W64 Signed && align == 8 && i >= -9223372036854775808 && i <= 9223372036854775807)
    (Left "GPU scalar ABI mismatch")
  pure (byte 2 <+> byte 5 <+> byte 0 <+> extent 8, word64 (cast i))

request : ABI -> ArithPolicy -> PlanRequest p
request (Indexed (OpProject {}) _) (RelaxedMma _) = ReqMatrixAuto
request Dense (RelaxedMma _) = ReqMatrixAuto
request _ _ = ReqElement

Packet : Type
Packet = (Bits64, Block, Block)

-- The binding supplies the grid, arithmetic, generated code and ABI together.
-- An empty indexed operation still contributes its checked source.
encodeOp : {p : GpuProfileId} -> ABI -> Registry Port -> DagKernel -> GpuKernelSpec p -> Either String (Maybe Packet)
encodeOp abi vs k spec = do
  law <- fpCode <$> mapFst show (requireArithmetic (arithmetic k.arith) spec)
  actual <- case abi of Dense => denseArgs vs (plannedKernel spec) k.bindings; Indexed _ xs => Right xs
  ready <- mapFst show (bindLaunch spec actual)
  let s = boundSpec ready
  DispatchRun x y z bx by bz <- pure (boundGrid ready)
    | DispatchEmpty => case abi of Indexed {} => Right Nothing; Dense => Left "empty operation in live DAG"
  let ps = launchParams s
  unless (length ps == length k.bindings) (Left ("GPU argument count mismatch " ++ s.name))
  args <- sequence (zipWith (slot vs) k.bindings ps)
  (code, registers) <- launchCode p ready
  let needs = features s
      def = label s.name <+> code <+> byte law <+> word64 needs
          <+> label (launchModeName s.launch) <+> count32 (gpuLimits p).group.subgroupWidth
          <+> extent (boundBill ready).staticSharedBytes <+> extent (boundBill ready).dynamicSharedBytes
          <+> count32 registers <+> table fst args
      run = foldMap (\n => byte 1 <+> extent n) (the (List Nat) [x,y,z])
          <+> count32 bx <+> count32 by <+> count32 bz <+> foldMap snd args <+> byte 1
  pure (Just (needs, def, run))

record UnitImage (0 p : GpuProfileId) (0 abi : ABI) (0 vs : Registry Port) where
  constructor Recorded
  source : SourceGraph (gpuProfileTarget p) UOp.ExtSym.noImports
  0 canonical : CanonicalCapture (gpuProfileTarget p) source
  0 op : DagKernel
  0 verified : VerifiedKernel
  0 issued : (kernelTarget verified = gpuProfileTarget p, kernelInput verified = op.kernel, kernelSource verified ~=~ source)
  0 spec : GpuKernelSpec p
  0 selected : (plannedKernel spec = verified, plannedRequest spec = request abi op.arith)
  packet : Maybe Packet
  0 encoded : encodeOp abi vs op spec = Right packet

compile : KernelSources -> (p : GpuProfileId) -> (abi : ABI) -> (vs : Registry Port) ->
          DagKernel -> Either String (UnitImage p abi vs)
compile origins p abi vs k = do
  let hw = gpuProfileTarget p
  Element src bound <- origins hw k.kernel
  Element v issued <- mapFst show (verifySource hw k.kernel src bound)
  Element spec chosen <- mapFst show (planGpuKernel p (request abi k.arith) v)
  Because canonical <- mapFst show (captureProof hw src)
  Element packet exact <- completed (encodeOp abi vs k spec)
  pure (Recorded src canonical k v issued spec chosen packet exact)
  where
    completed : (r : Either String a) -> Either String (Subset a (\answer => r = Right answer))
    completed (Left err) = Left err
    completed (Right answer) = Right (Element answer Refl)

record Batch (0 p : GpuProfileId) (0 abi : ABI) (0 vs : Registry Port) where
  constructor Acc
  next : Nat
  programs : List (UnitImage p abi vs)
  calls : List Block

-- Only an invocation's identity and predecessors vary between uses.
-- The first binding survives intervening local declarations unchanged.
assemble : KernelSources -> (p : GpuProfileId) -> (abi : ABI) -> (vs : Registry Port) ->
           Registry String -> Batch p abi vs -> Series -> Either String (Batch p abi vs)
assemble origins p abi vs ids acc (Begin (Run name deps k) rest) = do
  emit <- site name deps
  (start, Just run) <- add acc emit k | (empty, Nothing) => Right empty
  foldlM (later run) start rest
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

    add : Batch p abi vs -> (Nat -> Block) -> DagKernel -> Either String (Batch p abi vs, Maybe Block)
    add (Acc n ops calls) emit body = do
      unit <- compile origins p abi vs body
      Just (_, _, run) <- pure unit.packet
        | Nothing => case M.toList ids of
            [_] => Right (Acc 0 [unit] [], Nothing)
            _ => Left "empty dispatch in GPU series"
      pure (Acc (S n) (unit :: ops) ((emit n <+> run) :: calls), Just run)

    later : Block -> Batch p abi vs -> Dispatch Later -> Either String (Batch p abi vs)
    later first b (Run key names action) = do
      emit <- site key names
      case action of
        RepeatFirst => pure ({calls $= ((emit acc.next <+> first) ::)} b)
        Local body => fst <$> add b emit body

Image : Type
Image = (Buffer, Digest)

publish : String -> Image -> IO (Either String ())
publish dir (buf,key) = do
  Right () <- writeBufferToFile (dir ++ "/plan.gpup") buf !(rawSize buf)
    | Left _ => pure (Left "cannot write plan.gpup")
  putStrLn ("GPUP " ++ toHex key)
  pure (Right ())

uses : M.SortedMap String Bits8 -> Series -> M.SortedMap String Bits8
uses used (Begin first rest) = foldl later (foldl mark used first.action.bindings) rest where
  later : M.SortedMap String Bits8 -> Dispatch Later -> M.SortedMap String Bits8
  later m (Run _ _ RepeatFirst) = m
  later m (Run _ _ (Local k)) = foldl mark m k.bindings

Writer : Type
Writer = String -> WeightSet -> IO (Either String (String,Image))

-- Project code and requests from one ordered set of admitted units. The
-- resulting writer can only rebind the weight image of these allocations.
prepare : KernelSources -> (p : GpuProfileId) -> ABI -> List DagAlloc -> List DagView -> List Series ->
          Either String (Nat, IO (Either String Writer))
prepare origins p abi allocs views kernels = do
  owners <- keysFor (.id) allocs
  ports <- traverse (port owners) (numbered views)
  vs <- keysFor (\x => x.view.id) ports
  ks <- keysFor id (concatMap (\s => s.first.id :: map (.id) s.rest) kernels)
  let outputs = filter (\x => x.alloc.role == CallerOutput) ports
  layouts <- traverse (viewBlock (foldl uses M.empty kernels)) ports
  batch <- foldlM (assemble origins p abi vs ks) (Acc 0 [] []) kernels
  when (null outputs || (null batch.calls && any (\x => x.alloc.bytes /= 0) outputs))
    (Left "no producer for GPU output")
  let checks = case (abi, batch.calls) of
        (Indexed (OpWeightedRows _ entries samples _) _, _ :: _) =>
          count32 2 <+> byte 1 <+> count32 0 <+> extent entries <+> byte 2 <+> count32 1 <+> extent samples
        _ => count32 0
      runs = count32 0 <+> table id (reverse batch.calls)
      results = table (\x => count32 x.ordinal <+> byte 1) outputs <+> checks
      units = reverse batch.programs
      defs = mapMaybe (.packet) units
      flags = foldl (\a,d => a .|. fst d) 0 defs
      code : Vect 4 Block = [table id layouts, table (fst . snd) defs, runs, results]
      physical = case (abi, batch.calls) of
        (Indexed {}, []) => map ({backing := BackZero}) allocs
        _ => allocs
      weighted = any (\a => case a.backing of BackSafetensors _ _ => True; _ => False) physical
  pure (length batch.calls, do
    Right (req,build) <- receipts (gpuProfileTarget p) (map (\u => Element u.source u.canonical) units)
      | Left err => pure (Left err)
    pure $ Right $ \path,w => do
      weights <- if weighted then Just <$> weightsFile w.outDir w.safetensorsPath else pure Nothing
      let Right rows = traverse (storage path weights) physical | Left err => pure (Left err)
      let sections = (label w.planName <+> table id rows) :: code
          payload = foldMap id sections
          header = word64 0x0000000250555047 <+> size 176 payload
              <+> foldMap (size 0) sections <+> byte (gpuTargetCode p) <+> byte (gpuProfileCode p)
              <+> byte (gpuLanguageCode p) <+> byte 0 <+> count32 (cast wireVersion)
              <+> word64 flags <+> word64 1 <+> digest req <+> digest build
      Right buf <- materialize (header <+> foldMap byte (Data.List.replicate 32 0) <+> payload)
        | Left e => pure (Left e)
      Just first <- slice buf 0 144 | Nothing => pure (Left "short header")
      Just rest <- slice buf 176 (!(rawSize buf) - 176) | Nothing => pure (Left "short payload")
      key <- hashRawSlices [first,rest]
      True <- writeDigest buf 144 key | False => pure (Left "short plan")
      pure (Right (w.outDir,(buf,key))))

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
emitWeightSets : KernelSources -> DagPlan -> WeightSet -> List WeightSet -> IO (Either String (Nat, Nat))
emitWeightSets origins plan first more = do
  let targets = first :: more
      profile = ProfMetal plan.tier
      valid = \s => s /= "" && not (elem '\0' (unpack s))
  let True = plan.name == first.planName && all (\t => valid t.planName && valid t.outDir && valid t.safetensorsPath) targets
      | False => pure (Left "incomplete plan destinations")
  let Right () = distinctTargets "name" (map (.planName) targets) | Left err => pure (Left err)
  let Right () = distinctTargets "directory" (map (.outDir) targets) | Left err => pure (Left err)
  let Right (count,link) = prepare origins profile Dense plan.allocs plan.views plan.kernels | Left err => pure (Left err)
  Right write <- link | Left err => pure (Left err)
  Right plans <- sequence <$> traverse (write first.safetensorsPath) targets
    | Left err => pure (Left err)
  Right () <- writePlans plans | Left err => pure (Left err)
  pure (Right (count, length plans))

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

indexed : KernelSources -> GpuProfileId -> ExecutionPlanDesc -> List Nat -> List LaunchArg -> KernelSource -> List Input ->
          IO (Either String (Image, List Input))
indexed origins profile p args bindings graph sources = do
  let allocs = nubBy (\a,b => a.id == b.id) (map arrayAllocation p.bindings)
      slots = map (\b => BindBuf b.slotName (if b.placement == CallerOutput then AccWrite else AccRead)) p.bindings
      op = MkDagKernel graph p.arithPolicy (slots ++ map (BindI64 . cast) args)
      abi = Indexed p.opKind bindings
  let Right (count,link) = prepare origins profile abi allocs (map arrayView p.bindings) [Begin (Run p.planName [] op) []] | Left err => pure (Left err)
  Right write <- link | Left err => pure (Left err)
  Right (_,image) <- write "" (MkWeightSet "" p.planName "") | Left err => pure (Left err)
  pure (Right (image, if count == 0 then [] else sources))

arguments : ExecutionPlanDesc -> List Input -> List Nat -> Either Refusal (List LaunchArg)
arguments p sources args = do
  let fresh = S (foldl (\n, b => max n b.backingId) 0 p.bindings)
  buffers <- bind fresh p.bindings
  pure (buffers ++ map (IntArg W64 Signed . cast) args)
  where
    binding : Nat -> TensorBindingDesc -> Either Refusal LaunchArg
    binding fresh b = do
      let False = b.dtype == I64
            | True => case find (\x => identity x == b.backingId) sources of
                Just (Backing k (Index64 xs)) => Right (IndexArg W64 k xs)
                _ => refuse InvalidBounds (show b.backingId) "Bind the checked index vector."
      t <- case b.dtype of
        F32 => Right TF32
        F16 => Right TF16
        BF16 => Right TBF16
        _ => refuse UnsupportedArithContract b.slotName "Use a supported device element type."
      let (key, access) = case b.role of
            RoleOutput => (fresh, ParamReadWrite)
            _ => (b.backingId, ParamReadOnly)
      Right $ case p.target of
        TargetCpuNative => BufferArg key access (TLArray 1 t) b.backingBytes
        TargetGpu _ => let a = arrayAllocation b in SliceArg key 0 a.bytes a.bytes a.align access (TLArray 1 t)

    bind : Nat -> List TensorBindingDesc -> Either Refusal (List LaunchArg)
    bind _ [] = Right []
    bind fresh (b :: bs) = [| binding fresh b :: bind (S fresh) bs |]

payload : Buffer -> Double -> IO Bits64
payload scratch value = do
  setDouble scratch 0 value
  getBits64 scratch 0

-- Read each backing directly. Building a boxed list of samples doubles
-- the lifetime of the source and erases the bound we already know.
packValues : {0 n : Nat} -> Vector n a -> (Int -> a -> IO ()) -> (step, off : Int) ->
             (i, left : Nat) -> (0 fits : i + left = n) -> IO ()
packValues _ _ _ _ _ Z _ = pure ()
packValues {n} xs put step off i (S left) fits = do
  let 0 next = trans (plusSuccRightSucc i left) fits
      0 inside : LT i n
      inside = replace {p = LTE (S i)} next (lteAddRight (S i))
  put off (index1 xs (natToFinLT i {prf = inside}))
  packValues xs put step (off + step) (S i) left next

writeInput : Buffer -> String -> Input -> IO (Either Refusal ())
writeInput scratch dir (Backing bid src) = do
  let (dt, [<n]) = layout src
      width = dtypeBytes dt
      bytes : Int = cast (n * width)
  Just buf <- newBuffer (max 1 bytes)
    | Nothing => pure (refuse InvalidBounds "input allocation" "Reduce the backing size.")
  case src of
    Packed16 _ xs => packValues xs (setBits16 buf) (cast width) 0 0 n Refl
    Index64 xs => packValues xs (\i,x => setBits64 buf i (cast x)) (cast width) 0 0 n Refl
    Singles xs => packValues xs (\i,x => do
      bits <- payload scratch x
      setBits32 buf i (UOp.Schedule.Spec.f64BitsToF32Bits bits)) (cast width) 0 0 n Refl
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
compileArray : KernelSources -> String -> DeviceTarget -> RowBinding -> ArrayCall -> IO (Either Refusal ())
compileArray origins dir target mode call = do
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
      Right (image,required) <- indexed origins profile p args bindings kernel sources | Left err => pure (compiled (Left err))
      Right _ <- sequence <$> traverse (writeInput scratch dir) required | Left err => pure (Left err)
      compiled <$> publish dir image
    TargetCpuNative => do
      let host = resolveHost SpecHost
      let Right (Element src bound) = origins (targetHardware host) kernel | Left err => pure (compiled (Left err))
      let Right (Element verified _) = verifySource (targetHardware host) kernel src bound
            | Left err => pure (compiled (Left (show err)))
      let Right ir = emitArrayModule verified bindings
            | Left err => pure (compiled (Left (show err)))
      Right _ <- sequence <$> traverse (writeInput scratch dir) sources | Left err => pure (Left err)
      Right () <- writeText (dir ++ "/kernel.ll") ir | Left err => pure (Left err)
      writeText (dir ++ "/plan.json")
        ("{\"operation\":" ++ renderPlanJson p ++ ",\"args\":" ++ show args ++
         ",\"alignBytes\":" ++ show (map (const (the Nat 1)) bindings) ++
         ",\"profile\":" ++ show (targetName host) ++ "}\n")
