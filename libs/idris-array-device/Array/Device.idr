-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Compile typed views and backing data under an explicit physical order.
module Array.Device

import Array
import Array.Core
import public Array.Device.DagPlan
import Array.Device.GpuPlan
import Array.Device.Graph
import Control.Monad.Either
import Data.Bits
import Data.DPair
import Data.Maybe
import Data.SortedMap as M
import Front
import Hash.KT128
import Hash.KT128.Raw
import Idris.Snapshot
import System.Directory
import UOp.Emit.Delivery
import UOp.Emit.Error
import UOp.Emit.GpuBatch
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
import UOp.Emit.LLVM.Contraction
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
Translation : KernelOrder -> KernelSource -> Type
Translation o k = Subset (SourceGraph (kernelHardware o) UOp.ExtSym.noImports)
  (\src => ((src.input.mod = kernelModule (sourceGraph k) [], src.intent.artifact = EmitKernel k o), Permission src))

||| Typed innermost consumer keyed by the closed `KernelConstruction` law.
public export
ConstructedTranslation : KernelOrder -> KernelConstruction -> Type
ConstructedTranslation o c = AuthorizedKernel o c

||| Sole origin callback for `compileArray`: requires a sealed `ConstructedKernel c`
||| witness and preserves the `KernelConstruction` witness through both `OnGpu` and
||| `OnCpu` paths. Loose `KernelSource` graphs cannot satisfy this interface.
public export
ConstructedSources : Type
ConstructedSources = (o : KernelOrder) -> (c : KernelConstruction) -> ConstructedKernel c -> IO (Either String (ConstructedTranslation o c))

||| Direct `Array.Device` consumer for a dependent `deriveAndAuthorizeKernel` result:
||| verifies the admitted source and plans the GPU kernel without re-deciding
||| `KernelOrder` or `KernelConstruction` equality.
export
planAuthorizedGpu :
  (p : GpuProfileId) -> (req : PlanRequest p) -> (grant : FpContract) ->
  (spec : KernelConstruction) ->
  AuthorizedKernel (Grid p req grant) spec ->
  Either String (Subset (GpuKernelSpec p) (\s =>
    (plannedRequest s = req, plannedGrant s = grant)))
planAuthorizedGpu p req grant spec (Element src prf) = do
  Element v issued <- mapFst show (verifySource (Grid p req grant) (constructKernel spec) src (fst prf) (snd prf))
  Element kspec selected <- mapFst show (planGpuKernel p req v grant (snd issued))
  Right (Element kspec (fst (snd selected), snd (snd selected)))

||| Explicit delivery mode preserving `Save`, `Revalidate`, and `RequestOnly`
||| for executables that do not import `Front` directly.
public export
data RequestMode
  = FreshDelivery
  | SaveRequest String
  | RevalidateRequest String
  | RequestOnlyTo String

deliveryOf : RequestMode -> (Delivery, String)
deliveryOf FreshDelivery         = (GenerateCode Nothing, "")
deliveryOf (SaveRequest p)       = (GenerateCode (Just (Save, p)), p)
deliveryOf (RevalidateRequest p) = (GenerateCode (Just (Revalidate, p)), p)
deliveryOf (RequestOnlyTo p)     = (RequestOnly, p)

||| End-to-end checked-source GPU planner using an explicit `ProjectCheckerConfig`:
||| derives and admits the declaration once, refines `ord` to `Grid` (rejecting
||| CPU `Rows` before `authorizeOutput` can write any request file), then
||| authorizes and plans the GPU kernel from the same checked world and owner.
export covering
planCheckedSourceFile :
  (cfg : ProjectCheckerConfig) ->
  (sourcePath, modName, declName : String) ->
  (delivery : Delivery) ->
  (requestPath : String) ->
  IO (Either String
    (p : GpuProfileId ** req : PlanRequest p ** grant : FpContract **
     Subset (GpuKernelSpec p) (\s => (plannedRequest s = req, plannedGrant s = grant))))
planCheckedSourceFile cfg sourcePath modName declName delivery requestPath = do
  Right (_ ** ord ** spec ** _ ** (_, admitted)) <-
    deriveAdmittedSourceFile cfg sourcePath modName declName delivery
    | Left err => pure (Left (show err))
  case ord of
    Rows _ _ => pure (Left "checked declaration targets CPU Rows, expected GPU Grid")
    Grid p planReq grant => do
      Right authorized <- authorizeAdmittedKernelIO (Grid p planReq grant) requestPath admitted
        | Left err => pure (Left (show err))
      pure $ do
        planned <- planAuthorizedGpu p planReq grant spec authorized
        Right (p ** planReq ** grant ** planned)

||| Human-readable summary of `planCheckedSourceFile` with an explicit
||| `ProjectCheckerConfig`.
export covering
describeCheckedSourceFileWith :
  (cfg : ProjectCheckerConfig) ->
  (sourcePath, modName, declName : String) ->
  RequestMode ->
  IO (Either String String)
describeCheckedSourceFileWith cfg sourcePath modName declName mode = do
  let (delivery, reqPath) = deliveryOf mode
  Right (p ** _ ** _ ** Element kspec _) <-
    planCheckedSourceFile cfg sourcePath modName declName delivery reqPath
    | Left err => pure (Left err)
  pure (Right ("OK " ++ show p ++ " " ++ kspec.name
    ++ " launch=" ++ show (launchBlockDims kspec.launch)
    ++ " shared=" ++ show kspec.staticBill.staticSharedBytes))

||| Resolve `ProjectCheckerConfig` once at the IO boundary and summarize
||| `planCheckedSourceFile` for executables without direct compiler imports.
||| Fails closed when `IDRIS_LLVM_CHECKER_PREFIX` is absent or empty.
export covering
describeCheckedSourceFile :
  (sourcePath, modName, declName : String) ->
  RequestMode ->
  IO (Either String String)
describeCheckedSourceFile sourcePath modName declName mode = do
  Right cfg <- resolveProjectCheckerConfig | Left err => pure (Left (show err))
  describeCheckedSourceFileWith cfg sourcePath modName declName mode

||| Exact `ConstructedSources` producer backed by `checkKernelSourceExact`
||| with an explicit `ProjectCheckerConfig`.
export covering
checkedSourceForWith :
  (cfg : ProjectCheckerConfig) ->
  (sourcePath, modName, declName : String) ->
  RequestMode ->
  ConstructedSources
checkedSourceForWith cfg sourcePath modName declName mode ord spec _ =
  let (delivery, reqPath) = deliveryOf mode
  in mapFst show <$> checkKernelSourceExact cfg sourcePath modName declName delivery reqPath ord spec

||| Resolve `ProjectCheckerConfig` once at the IO boundary for `compileArray`'s
||| exact `ConstructedSources` callback (fails closed without ambient fallback).
export covering
checkedSourceFor :
  (sourcePath, modName, declName : String) ->
  RequestMode ->
  ConstructedSources
checkedSourceFor sourcePath modName declName mode ord spec ck = do
  Right cfg <- resolveProjectCheckerConfig | Left err => pure (Left (show err))
  checkedSourceForWith cfg sourcePath modName declName mode ord spec ck

||| Fixed-order callback strictly for non-constructed `Incoming` graphs.
||| Never accepts or upgrades an `Incoming` graph into a `ConstructedKernel`.
public export
IncomingSources : Type
IncomingSources = (o : KernelOrder) -> (g : FnGraph) -> IO (Either String (Translation o (generalKernel g)))

||| Dispatch a `KernelSource` to its matching sealed `ConstructedSources` or
||| `IncomingSources` callback without ever upgrading an `Incoming` graph.
export
translateKernelSource : ConstructedSources -> IncomingSources ->
                        (o : KernelOrder) -> (k : KernelSource) ->
                        IO (Either String (Translation o k))
translateKernelSource constructed incoming order k = case splitKernelSource k of
  Left (g ** kEq) => do
    Right tr <- incoming order g | Left err => pure (Left err)
    pure (Right (rewrite kEq in tr))
  Right (_ ** (_, Left rej)) => pure (Left (show rej))
  Right (c ** (kEq, Right ck)) => do
    Right tr <- constructed order c ck | Left err => pure (Left err)
    pure (Right (rewrite kEq in tr))

public export
arithmetic : ArithPolicy -> FpContract
arithmetic p = MkFpContract (allowsFmaContraction p) (allowsReductionReassoc p)
                            (allowsScaleFactoring p) (allowsApproxMath p) (allowsAccumWidening p)

||| The schedule travels with each translated kernel, including local
||| declarations. A repeated dispatch consumes the original selection.
public export
GpuSources : GpuProfileId -> Type
GpuSources p = (k : DagKernel) -> IO (Either String (req : PlanRequest p ** Translation (Grid p req (arithmetic k.arith)) k.kernel))

refuse : RefusalReason -> String -> String -> Either Refusal a
refuse reason what advice = Left (MkRefusal what "Array.Device" reason advice)

compiled : Either String a -> Either Refusal a
compiled (Left err) = refuse CompileError err "Check the kernel's shape, addressing and arithmetic contract."
compiled (Right x) = Right x

completed : (r : Either e a) -> Either e (Subset a (\answer => r = Right answer))
completed (Left err) = Left err
completed (Right answer) = Right (Element answer Refl)

dense : TensorBindingDesc -> Bool
dense x = x.orientation == RowMajor && x.offset == 0 && x.rowStride == x.cols && x.colStride == 1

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
  let strideBytes = b.rowStride * dtypeBytes b.dtype
  if any (> 9223372036854775807) (the (List Nat) [b.rows, b.cols, b.offset, b.rowStride, b.colStride, strideBytes, b.backingBytes])
    then refuse InvalidBounds b.slotName "Use dimensions and byte addresses representable by i64."
    else if capacity /= b.backingElems
         || b.offset > capacity || storageSpan b.rows b.cols b.rowStride b.colStride b.offset > capacity
      then refuse InvalidBounds b.slotName "Supply backing storage covering every element of the view."
      else Right ()

lower : RowBinding -> ExecutionPlanDesc -> Bits64 -> RowResult Bits64 -> Either Refusal KernelConstruction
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
                else if b.orientation == Transposed && b.offset == 0 && b.rowStride == 1 && b.colStride == k then Right RhsTransposed
                else refuse UnsupportedShape b.slotName "Use a contiguous RHS or its transpose."
      if dense a
        then Right (ConstructDenseProduct p.planName (rows m) n k prec layout (arithmetic p.arithPolicy) bits)
        else refuse UnsupportedShape a.slotName "Use contiguous left-hand rows."
    (OpRowReduce ReduceSum m _ _ _, x :: _) =>
      Right (rowConstruction p.planName (rows m) x (Sum (arithmetic p.arithPolicy) bits outputs))
    (OpScale m _ _, [x, _]) => Right (rowConstruction p.planName (rows m) x (Scale bits))
    (OpWeightedRows m _ _ _, _) => Right (weightedConstruction p.planName (rows m) bits)
    _ => refuse UnsupportedShape p.planName "Use a projection, row sum, weighted rows or scale."

||| Only indexed shaders carry strides.
data ABI = Indexed OpKind (List Input) | Dense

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

-- Binding and wire encoding share a resolved slot. Indexed kernels
-- address the entire backing, dense kernels borrow just the view.
data Slot = Tensor Port DagAccess | Count Integer

resolveSlot : Registry Port -> DagBinding -> Either String Slot
resolveSlot _ (BindI64 i) = Right (Count i)
resolveSlot vs (BindBuf s r) = (\(_,p) => Tensor p r) <$> resolve vs s

argument : ABI -> Slot -> Either String LaunchArg
argument _ (Count i) = Right (IntArg W64 Signed i)
argument abi (Tensor (Resolved _ v a owner) r) =
  let mode = case access r of
        1 => ParamReadOnly
        2 => ParamWriteOnly
        _ => ParamReadWrite
      slice = \off,len => SliceArg a off len owner.bytes owner.align mode (TLArray 1 (snd (encoding v.dtype)))
  in case abi of
    Dense => if not v.transposed && v.rowStride == v.cols && v.colStride == 1
               then Right (slice v.byteOffset (v.rows * v.cols * dtypeBytes v.dtype))
               else Left ("dense kernel requires contiguous " ++ v.id)
    Indexed _ inputs => case v.dtype of
      I64 => case find (\x => show (identity x) == owner.id) inputs of
        Just (Backing _ (Index64 xs)) => Right (IndexArg W64 a xs)
        _ => Left ("missing index vector " ++ owner.id)
      _ => Right (slice 0 owner.bytes)

-- A contiguous slice can have the right byte count and still exchange
-- the two weight axes. Dense sessions bind physical, prepacked shapes.
denseShape : VerifiedKernel -> List Slot -> Either String ()
denseShape kernel slots = do
  let Just (_,_,b) = productGrid kernel | Nothing => Right ()
      (Tensor x _ :: Tensor w _ :: Tensor y _ :: rest) = slots | _ => Left "product ports"
      (a,r,c) = (x.view,w.view,y.view)
  let rows = case (b.rows, rest) of
        (BoundNat m, []) => a.rows == m
        (BoundArg 3, [Count m]) => cast a.rows == m
        _ => False
      dims = case b.rhs of
        RhsStrided False _ => (a.cols, c.cols)
        RhsStrided True _ => (c.cols, a.cols)
        RhsBlockedN width => (natCeilDiv c.cols width * a.cols, width)
  unless (rows && a.rows == c.rows && b.inner == BoundNat a.cols && b.cols == BoundNat c.cols &&
          (r.rows,r.cols) == dims) (Left "product view shape mismatch")

engine : MatrixEngine p -> Bits64
engine (AppleMatrix _ _) = 1
engine (Metal4CoopMatrix _ _) = 3
engine (TcGen05Matrix _ _ _) = 9
engine (AmpereMatrix _ _) = 1

features : GpuKernelSpec p -> Bits64
features s =
  let flag : Bits64 = if s.body.retTy == TBF16 || any (\a => arrayElemTy a.ty == TBF16) s.params then 4 else 0
  in case s.launch of MapTiledMma c => flag .|. engine c.engine; _ => flag

slot : Slot -> (KernelParam, Nat) -> (Block, Block)
slot (Tensor p r) (_, align) =
  (byte 1 <+> byte (fst (encoding p.view.dtype)) <+> byte (access r) <+> extent align, count32 p.ordinal)
slot (Count i) (_, align) = (byte 2 <+> byte 5 <+> byte 0 <+> extent align, word64 (cast i))

Packet : Type
Packet = (Bits64, Block, Block)

-- The binding supplies the grid, arithmetic, generated code and ABI together.
-- An empty indexed operation still contributes its checked source.
encodeOp : {p : GpuProfileId} -> ABI -> Registry Port -> DagKernel -> GpuKernelSpec p -> Either String (Maybe Packet)
encodeOp abi vs k spec = do
  slots <- traverse (resolveSlot vs) k.bindings
  case abi of Dense => denseShape (plannedKernel spec) slots; Indexed {} => Right ()
  actual <- traverse (argument abi) slots
  ready <- mapFst show (bindLaunch spec actual)
  Element image granted <- mapFst show (authorizeLaunch ready)
  let encode : (a : GpuArtifact p) -> (0 _ : artifactLaunch a ~=~ ready) -> Either String (Maybe Packet)
      encode a _ = do
        let launch = artifactLaunch a
            s = artifactSpec a
            args = zipWith slot slots (launchParams s)
        DispatchRun x y z bx by bz <- pure (boundGrid launch)
          | DispatchEmpty => case abi of Indexed {} => Right Nothing; Dense => Left "empty operation in live DAG"
        code <- launchCode p a
        let needs = features s
            bill = boundBill launch
            def = label s.name <+> shaderBytes code <+> byte (fpCode (artifactArithmetic a)) <+> word64 needs
                <+> label (launchModeName s.launch) <+> count32 (gpuLimits p).group.subgroupWidth
                <+> extent bill.staticSharedBytes <+> extent bill.dynamicSharedBytes
                <+> count32 (registerLimit code) <+> table fst args
            run = foldMap (\n => byte 1 <+> extent n) (the (List Nat) [x,y,z])
                <+> count32 bx <+> count32 by <+> count32 bz <+> foldMap snd args <+> byte 1
        pure (Just (needs, def, run))
  encode image granted

record UnitImage (0 p : GpuProfileId) (0 abi : ABI) (0 vs : Registry Port) where
  constructor Recorded
  source : SourceGraph (gpuProfileTarget p) UOp.ExtSym.noImports
  0 canonical : CanonicalCapture (gpuProfileTarget p) source
  0 op : DagKernel
  0 verified : VerifiedKernel
  0 request : PlanRequest p
  0 issued : ((kernelTarget verified = gpuProfileTarget p, kernelInput verified = op.kernel, kernelSource verified ~=~ source),
              kernelOrder verified = Grid p request (arithmetic op.arith))
  0 spec : GpuKernelSpec p
  0 selected : (plannedKernel spec = verified, plannedRequest spec = request, plannedGrant spec = arithmetic op.arith)
  packet : Maybe Packet
  0 encoded : encodeOp abi vs op spec = Right packet

compileWith : {p : GpuProfileId} -> (abi : ABI) -> (vs : Registry Port) ->
              (k : DagKernel) -> (req : PlanRequest p) ->
              Translation (Grid p req (arithmetic k.arith)) k.kernel ->
              Either String (UnitImage p abi vs)
compileWith abi vs k req (Element src authority) = do
  -- A relaxed matrix cannot silently fall back to an element kernel.
  case (k.arith, req) of
    (RelaxedMma _, ReqMatrixFixed _) => Right ()
    (RelaxedMma _, _) => Left "relaxed MMA requires an explicit matrix schedule"
    _ => Right ()
  Element v issued <- mapFst show (verifySource (Grid p req (arithmetic k.arith)) k.kernel src (fst authority) (snd authority))
  Element spec chosen <- mapFst show (planGpuKernel p req v (arithmetic k.arith) (snd issued))
  Element packet exact <- completed (encodeOp abi vs k spec)
  pure (Recorded src (canonicalOf (snd authority)) k v req issued spec chosen packet exact)

compile : {p : GpuProfileId} -> GpuSources p -> (abi : ABI) -> (vs : Registry Port) ->
          DagKernel -> IO (Either String (UnitImage p abi vs))
compile origins abi vs k = do
  Right (req ** tr) <- origins k | Left err => pure (Left err)
  pure (compileWith abi vs k req tr)

-- Sealed code-table reference: only a bounds-checked lookup inside `add`
-- can construct a `ProgramRef`. `requests` keeps every occurrence in order
-- for `receipts` even when `codeDefs` shares identical wire code bytes.
data ProgramRef : Type where
  MkProgramRef : (slot : Nat) -> (0 tag : Digest) -> ProgramRef

mkRef : (limit, slot : Nat) -> Digest -> Either String ProgramRef
mkRef limit slot tag =
  if slot < limit then Right (MkProgramRef slot tag)
  else Left ("dangling GPU program reference " ++ show slot ++ " >= " ++ show limit)

record Batch (0 p : GpuProfileId) (0 abi : ABI) (0 vs : Registry Port) where
  constructor Acc
  next : Nat
  requests : List (UnitImage p abi vs)
  codeDefs : List (Bits64, Block)
  calls : List Block
  seenDefs : M.SortedMap Digest ProgramRef

-- Only an invocation's identity and predecessors vary between uses.
-- Identical program entries share one GPUP code slot keyed by exact wire
-- KT128 digest, while every occurrence stays in `requests` for `receipts`.
assemble : {p : GpuProfileId} -> GpuSources p -> (abi : ABI) -> (vs : Registry Port) ->
           Registry String -> Batch p abi vs -> Series -> IO (Either String (Batch p abi vs))
assemble origins abi vs ids acc (Begin (Run name deps k) rest) = do
  let Right emit = site name deps | Left err => pure (Left err)
  Right (start, Just (ref, run)) <- add acc emit k
    | Left err => pure (Left err)
    | Right (empty, Nothing) => pure (Right empty)
  go rest ref run start
  where
    earlier : Nat -> List Nat -> Bool
    earlier _ [] = True
    earlier i [x] = x < i
    earlier i (x :: xs@(y :: _)) = x < y && earlier i xs

    site : String -> List String -> Either String (ProgramRef -> Block)
    site key names = do
      (i,_) <- resolve ids key
      parents <- sort . map fst <$> traverse (resolve ids) names
      unless (earlier i parents) (Left "invalid dispatch dependencies")
      let mode : Bits8 = case abi of Dense => 2; Indexed _ _ => 1
      pure (\(MkProgramRef j _) => label key <+> count32 j <+> byte mode <+> table count32 parents)

    add : Batch p abi vs -> (ProgramRef -> Block) -> DagKernel -> IO (Either String (Batch p abi vs, Maybe (ProgramRef, Block)))
    add (Acc n reqs codeDefs calls defs) emit body = do
      Right unit <- compile {p} origins abi vs body | Left err => pure (Left err)
      case unit.packet of
        Nothing => pure $ case M.toList ids of
          [_] => Right (Acc 0 (unit :: reqs) [] [] defs, Nothing)
          _ => Left "empty dispatch in GPU series"
        Just (flags, def, run) => do
          Right defBuf <- materialize def | Left err => pure (Left err)
          defKey <- hashRawSlices [!(wholeBuffer defBuf)]
          case M.lookup defKey defs of
            Just ref@(MkProgramRef prev _) =>
              case mkRef n prev defKey of
                Left err => pure (Left err)
                Right _ => pure (Right (Acc n (unit :: reqs) codeDefs ((emit ref <+> run) :: calls) defs, Just (ref, run)))
            Nothing =>
              case mkRef (S n) n defKey of
                Left err => pure (Left err)
                Right ref => pure (Right (Acc (S n) (unit :: reqs) ((flags, def) :: codeDefs) ((emit ref <+> run) :: calls) (M.insert defKey ref defs), Just (ref, run)))

    go : List (Dispatch Later) -> ProgramRef -> Block -> Batch p abi vs -> IO (Either String (Batch p abi vs))
    go [] _ _ b = pure (Right b)
    go (Run key names action :: xs) ref first b = do
      let Right emit = site key names | Left err => pure (Left err)
      case action of
        RepeatFirst => case mkRef b.next (case ref of MkProgramRef s _ => s) (fromWordsLE 0 0 0 0) of
          Left err => pure (Left err)
          Right _ => go xs ref first ({calls $= ((emit ref <+> first) ::)} b)
        Local body => do
          Right (b', _) <- add b emit body | Left err => pure (Left err)
          go xs ref first b'

uses : M.SortedMap String Bits8 -> Series -> M.SortedMap String Bits8
uses used (Begin first rest) = foldl later (foldl mark used first.action.bindings) rest where
  later : M.SortedMap String Bits8 -> Dispatch Later -> M.SortedMap String Bits8
  later m (Run _ _ RepeatFirst) = m
  later m (Run _ _ (Local k)) = foldl mark m k.bindings

Publication : Type
Publication = IO (Either String ())

Writer : Type
Writer = String -> WeightSet -> IO (Either String Publication)

-- Build the writer from admitted units. Both `prepare` (DAG `GpuSources`) and
-- `indexed` (single `ConstructedTranslation`) converge here.
sealBatch : (p : GpuProfileId) -> (abi : ABI) -> {0 vs : Registry Port} ->
            List DagAlloc -> List Port -> List Series ->
            List (UnitImage p abi vs) -> List (Bits64, Block) -> List Block ->
            IO (Either String (Nat, Writer))
sealBatch p abi allocs ports kernels units defs calls = do
  let outputs = filter (\x => x.alloc.role == CallerOutput) ports
  let Right layouts = traverse (viewBlock (foldl uses M.empty kernels)) ports
        | Left err => pure (Left err)
  if null outputs || (null calls && any (\x => x.alloc.bytes /= 0) outputs)
    then pure (Left "no producer for GPU output")
    else do
      let checks = case (abi, calls) of
            (Indexed (OpWeightedRows _ entries samples _) _, _ :: _) =>
              count32 2 <+> byte 1 <+> count32 0 <+> extent entries <+> byte 2 <+> count32 1 <+> extent samples
            _ => count32 0
          runs = count32 0 <+> table id calls
          results = table (\x => count32 x.ordinal <+> byte 1) outputs <+> checks
          flags = foldl (\a,d => a .|. fst d) (the Bits64 0) defs
          code : Vect 4 Block = [table id layouts, table snd defs, runs, results]
          physical = case (abi, calls) of
            (Indexed {}, []) => map ({backing := BackZero}) allocs
            _ => allocs
          weighted = any (\a => case a.backing of BackSafetensors _ _ => True; _ => False) physical
      Right (req,build) <- receipts (gpuProfileTarget p) (map (\u => Element u.source u.canonical) units)
        | Left err => pure (Left err)
      pure $ Right (length calls, \path,w => do
        weights <- if weighted then Just <$> weightsFile w.outDir w.safetensorsPath else pure Nothing
        let Right rows = traverse (storage path weights) physical | Left err => pure (Left err)
        let sections = (label w.planName <+> table id rows) :: code
            payload = foldMap id sections
            header = word64 0x0000000250555047 <+> size 176 payload
                <+> foldMap (size 0) sections <+> byte (gpuTargetCode p) <+> byte (gpuProfileCode p)
                <+> byte (gpuLanguageCode p) <+> byte 0 <+> count32 (cast wireVersion)
                <+> word64 flags <+> word64 1 <+> digest req <+> digest build
        Right buf <- materialize (header <+> digest (fromWordsLE 0 0 0 0) <+> payload)
          | Left e => pure (Left e)
        Just first <- slice buf 0 144 | Nothing => pure (Left "short header")
        Just rest <- slice buf 176 (!(rawSize buf) - 176) | Nothing => pure (Left "short payload")
        key <- hashRawSlices [first,rest]
        True <- writeDigest buf 144 key | False => pure (Left "short plan")
        let publish : Publication = do
              Right () <- writeBufferToFile (w.outDir ++ "/plan.gpup") buf !(rawSize buf)
                | Left _ => pure (Left "cannot write plan.gpup")
              putStrLn ("GPUP " ++ toHex key)
              pure (Right ())
        pure $ Right $ do
          case !(createDir w.outDir) of
            Left FileExists => publish
            Left err => pure (Left ("cannot create " ++ w.outDir ++ ": " ++ show err))
            Right () => publish)

resolvePorts : List DagAlloc -> List DagView -> Either String (List Port, Registry Port)
resolvePorts allocs views = do
  owners <- keysFor (.id) allocs
  ports <- traverse (port owners) (numbered views)
  vs <- keysFor (\x => x.view.id) ports
  Right (ports, vs)

-- Project code and requests from one ordered set of admitted units. The
-- resulting writer can only rebind the weight image of these allocations.
prepare : (p : GpuProfileId) -> GpuSources p -> ABI -> List DagAlloc -> List DagView -> List Series ->
          IO (Either String (Nat, Writer))
prepare p origins abi allocs views kernels = do
  let Right (ports, vs, ks) = do
        (ports, vs) <- resolvePorts allocs views
        ks <- keysFor id (concatMap (\s => s.first.id :: map (.id) s.rest) kernels)
        Right (ports, vs, ks)
      | Left err => pure (Left err)
  let foldKernels : Batch p abi vs -> List Series -> IO (Either String (Batch p abi vs))
      foldKernels acc [] = pure (Right acc)
      foldKernels acc (s :: ss) = do
        Right next <- assemble {p} origins abi vs ks acc s | Left err => pure (Left err)
        foldKernels next ss
  Right batch <- foldKernels (Acc 0 [] [] [] M.empty) kernels | Left err => pure (Left err)
  sealBatch p abi allocs ports kernels (reverse batch.requests) (reverse batch.codeDefs) (reverse batch.calls)

writePlans : List Publication -> Publication
writePlans [] = pure (Right ())
writePlans (publish :: rest) = do
  Right () <- publish | Left err => pure (Left err)
  writePlans rest

distinctTargets : String -> List String -> Either String ()
distinctTargets _ [] = Right ()
distinctTargets what (x :: xs) =
  if elem x xs then Left ("duplicate plan " ++ what ++ ": '" ++ x ++ "'") else distinctTargets what xs

||| Validate every weight binding and seal every plan before publication.
||| Generalized over `GpuProfileId` (Apple Metal and NVIDIA PTX profiles).
export
preparePlan : (plan : DagPlan) -> GpuSources plan.profile -> WeightSet -> List WeightSet -> IO (Either String (Nat, Nat))
preparePlan plan origins first more = do
  let targets = first :: more
      valid = \s => s /= "" && not (elem '\0' (unpack s))
  let True = plan.name == first.planName && all (\t => valid t.planName && valid t.outDir && valid t.safetensorsPath) targets
      | False => pure (Left "incomplete plan destinations")
  let Right () = distinctTargets "name" (map (.planName) targets) | Left err => pure (Left err)
  let Right () = distinctTargets "directory" (map (.outDir) targets) | Left err => pure (Left err)
  Right (count, write) <- prepare plan.profile origins Dense plan.allocs plan.views plan.kernels
    | Left err => pure (Left err)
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

indexed : (profile : GpuProfileId) -> (request : PlanRequest profile) ->
          (p : ExecutionPlanDesc) -> List Nat ->
          {0 mode : RowBinding} -> {0 bits : Bits64} -> {0 results : RowResult Bits64} ->
          (spec : KernelConstruction) ->
          (0 lowered : lower mode p bits results = Right spec) ->
          ConstructedTranslation (Grid profile request (arithmetic p.arithPolicy)) spec ->
          List Input -> String -> IO (Either String (Publication, List Input))
indexed profile request p args spec _ translated sources dir = do
  let allocs = nubBy (\a,b => a.id == b.id) (map arrayAllocation p.bindings)
      views  = map arrayView p.bindings
      slots  = map (\b => BindBuf b.slotName (if b.placement == CallerOutput then AccWrite else AccRead)) p.bindings
      abi    = Indexed p.opKind sources
      series = [Begin (Run p.planName [] (MkDagKernel (constructKernel spec) p.arithPolicy (slots ++ map (BindI64 . cast) args))) []]
  let Right (ports, vs) = resolvePorts allocs views
      | Left err => pure (Left err)
  let Right unit = compileWith {p = profile} abi vs (MkDagKernel (constructKernel spec) p.arithPolicy (slots ++ map (BindI64 . cast) args)) request translated
      | Left err => pure (Left err)
  let (defs, calls) : (List (Bits64, Block), List Block) = case unit.packet of
        Nothing => ([], [])
        Just (flags, def, run) => ([(flags, def)], [label p.planName <+> count32 0 <+> byte 1 <+> count32 0 <+> run])
  Right (count, write) <- sealBatch profile abi allocs ports series [unit] defs calls
    | Left err => pure (Left err)
  Right publish <- write "" (MkWeightSet dir p.planName "") | Left err => pure (Left err)
  pure (Right (publish, if count == 0 then [] else sources))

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
      let (key, access) = case b.role of
            RoleOutput => (fresh, ParamWriteOnly)
            _ => (b.backingId, ParamReadOnly)
      Right (BufferArg key access (TLArray 1 (snd (encoding b.dtype))) b.backingBytes)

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
             (left : Nat) -> IO ()
packValues xs put step off left = case asROFlat xs of
  Nothing => pure ()
  Just ro => loop ro off 0 left
  where
    loop : ROFlat n a -> Int -> Int -> Nat -> IO ()
    loop _  _   _   Z     = pure ()
    loop ro cur idx (S k) = do
      put cur (readRO ro idx)
      loop ro (cur + step) (idx + 1) k

writeInput : Buffer -> String -> Input -> IO (Either Refusal ())
writeInput scratch dir (Backing bid src) = do
  let (dt, [<n]) = layout src
      width = dtypeBytes dt
      bytes : Int = cast (n * width)
  Just buf <- newBuffer (max 1 bytes)
    | Nothing => pure (refuse InvalidBounds "input allocation" "Reduce the backing size.")
  case src of
    Packed16 _ xs => packValues xs (setBits16 buf) (cast width) 0 n
    Index64 xs => packValues xs (\i,x => setBits64 buf i (cast x)) (cast width) 0 n
    Singles xs => packValues xs (\i,x => do
      bits <- payload scratch x
      setBits32 buf i (UOp.Schedule.Spec.f64BitsToF32Bits bits)) (cast width) 0 n
  Right () <- writeBufferToFile (dir ++ "/" ++ show bid ++ ".bin") buf bytes
    | Left (err, _) => pure (refuse CompileError (show err) "Supply a writable output directory.")
  pure (Right ())

utf8Char : Char -> List Bits8
utf8Char c =
  let cp : Bits32 = cast (ord c)
  in if cp < 0x80 then [cast cp]
     else if cp < 0x800 then
       [ cast (0xC0 .|. (cp `shiftR` 6))
       , cast (0x80 .|. (cp .&. 0x3F)) ]
     else if cp < 0x10000 then
       [ cast (0xE0 .|. (cp `shiftR` 12))
       , cast (0x80 .|. ((cp `shiftR` 6) .&. 0x3F))
       , cast (0x80 .|. (cp .&. 0x3F)) ]
     else
       [ cast (0xF0 .|. (cp `shiftR` 18))
       , cast (0x80 .|. ((cp `shiftR` 12) .&. 0x3F))
       , cast (0x80 .|. ((cp `shiftR` 6) .&. 0x3F))
       , cast (0x80 .|. (cp .&. 0x3F)) ]

utf8Bytes : String -> List Bits8
utf8Bytes = concatMap utf8Char . unpack

escapeBytes : List Bits8 -> String
escapeBytes = fastConcat . map (\b =>
  if b >= 32 && b < 127 && b /= 34 && b /= 92 then singleton (chr (cast b))
  else let d : Bits8 -> Char
           d n = chr (cast n + (if n < 10 then ord '0' else ord 'a' - 10))
       in pack ['\\', d (b `shiftR` 4), d (b .&. 15)])

-- One immutable product binds the address of the worker to its descriptor.
-- Neither a file lookup nor the operation's display name selects a callee.
cpuProduct : (p : ExecutionPlanDesc) -> {0 mode : RowBinding} -> {0 bits : Bits64} ->
              {0 results : RowResult Bits64} -> {0 spec : KernelConstruction} ->
              {0 inputs : List Input} -> {0 rows : List Nat} -> (args : List LaunchArg) ->
              (cpu : CpuProfileId) -> (v : VerifiedKernel) -> (choice : CpuRequest) ->
              (0 _ : lower mode p bits results = Right spec) ->
              (0 _ : arguments p inputs rows = Right args) ->
              {0 src : SourceGraph (cpuTargetOf cpu) UOp.ExtSym.noImports} ->
              (0 _ : (kernelTarget v = cpuTargetOf cpu, kernelInput v = constructKernel spec, kernelSource v ~=~ src)) ->
              (0 selected : kernelOrder v = Rows cpu choice) -> Either Refusal String
cpuProduct p args cpu v choice _ _ _ selected = do
  let Right (Element physical exact) = completed (planCpuKernel cpu v args choice selected)
        | Left err => compiled (Left (show err))
  let scalars = mapMaybe (\case IntArg _ _ n => Just n; _ => Nothing) args
  m <- case physical.partition.rows of
    BoundNat n => Right n
    BoundArg i => case drop i args of
      IntArg W64 Signed n :: _ => Right (cast n)
      _ => refuse InvalidBounds "CPU row slot" "Bind the partition's signed i64 extent."
  let op = case p.opKind of
        OpProject _ k n x => OpProject m k n x
        OpRowReduce kind _ k x ys => OpRowReduce kind m k x ys
        OpScale _ n x => OpScale m n x
        OpWeightedRows _ n s x => OpWeightedRows m n s x
      tid = hwTargetId (cpuTargetOf cpu)
      plan = {planName := v.graph.fnName, opKind := op} p
      desc = utf8Bytes ("{\"operation\":" ++ renderPlanJson plan ++ ",\"args\":" ++ show scalars ++
              ",\"alignBytes\":" ++ show (map (const abiAlignment) physical.slots) ++
              ",\"profile\":" ++ show (targetName tid) ++ "}")
      size = show (length desc)
  Right $ unlines (["target triple = \"" ++ targetTriple tid ++ "\"",
    "@description = private constant [" ++ size ++ " x i8] c\"" ++ escapeBytes desc ++ "\"",
    "@idris_cpu_product = constant {ptr,ptr,i64} {ptr @rows, ptr @description, i64 " ++ size ++ "}",
    "define private void @rows(ptr %args, i64 %begin, i64 %end) {"] ++
    rowBody cpu v physical {args} {choice} selected exact ++ ["}"])

public export
data ArrayOrder : DeviceTarget -> Type where
  OnCpu : CpuProfileId -> CpuRequest -> ArrayOrder TargetCpuNative
  OnGpu : (p : GpuProfileId) -> PlanRequest p -> ArrayOrder (TargetGpu p)

||| Explicit non-heuristic order selection; refuses relaxed matrix ops and CPU
||| matrices that require an explicit checked schedule via `--check-source`.
export
defaultArrayOrder : (t : DeviceTarget) -> ArrayCall -> Either Refusal (ArrayOrder t)
defaultArrayOrder (TargetGpu p) (ScaleBy _ _) = Right (OnGpu p ReqElement)
defaultArrayOrder (TargetGpu p) (WeightedRows _ _ _) = Right (OnGpu p ReqElement)
defaultArrayOrder (TargetGpu p) (RowSum policy _ _ _) =
  Right (OnGpu p (if allowsReductionReassoc policy then ReqWarpReduce else ReqElement))
defaultArrayOrder (TargetGpu p) (Multiply StrictOrder _ _ _) = Right (OnGpu p ReqElement)
defaultArrayOrder (TargetGpu p) (Multiply16 _ StrictOrder _ _ _) = Right (OnGpu p ReqElement)
defaultArrayOrder (TargetGpu p) (Gram _) = Right (OnGpu p ReqElement)
defaultArrayOrder (TargetGpu _) (Multiply _ _ _ _) =
  refuse UnsupportedArithContract "relaxed matrix"
    "Supply an explicit checked schedule via --check-source (ReqMatrixFixed); no hardwired winner."
defaultArrayOrder (TargetGpu _) (Multiply16 _ _ _ _ _) =
  refuse UnsupportedArithContract "relaxed matrix"
    "Supply an explicit checked schedule via --check-source (ReqMatrixFixed); no hardwired winner."
defaultArrayOrder TargetCpuNative (ScaleBy _ _) = Right (OnCpu (CpuMac MacM2) CPUArray)
defaultArrayOrder TargetCpuNative (RowSum _ _ _ _) = Right (OnCpu (CpuMac MacM2) CPUArray)
defaultArrayOrder TargetCpuNative (WeightedRows _ _ _) = Right (OnCpu (CpuMac MacM2) CPUArray)
defaultArrayOrder TargetCpuNative _ =
  refuse UnsupportedArithContract "CPU matrix"
    "Supply an explicit checked Rows CPUMatrix schedule via --check-source; no hardwired tile."

||| Verify one launch and emit its executable and backing storage.
||| Consumes `ConstructedSources` directly so the `KernelConstruction`
||| lowering witness survives through both `OnGpu` and `OnCpu` issuance.
export
compileArray : ConstructedSources -> String -> (target : DeviceTarget) -> ArrayOrder target ->
               RowBinding -> ArrayCall -> IO (Either Refusal ())
compileArray origins dir target order mode call = do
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
  let Right (Element spec lowered) = completed (lower mode p bits outputs) | Left err => pure (Left err)
  let Right ck = constructClaimed spec
        | Left err => pure (refuse InvalidBounds p.planName (show err))
  case order of
    OnGpu profile request => do
      Right translated <- origins (Grid profile request (arithmetic p.arithPolicy)) spec ck
        | Left err => pure (compiled (Left err))
      Right (publish, required) <- indexed profile request p args spec lowered translated sources dir
        | Left err => pure (compiled (Left err))
      Right () <- publish | Left err => pure (compiled (Left err))
      Right _ <- sequence <$> traverse (writeInput scratch dir) required | Left err => pure (Left err)
      pure (Right ())
    OnCpu profile choice => do
      let Right (Element bindings actual) = completed (arguments p sources args) | Left err => pure (Left err)
      Right (Element src authority) <- origins (Rows profile choice) spec ck | Left err => pure (compiled (Left err))
      let Right (Element verified issued) = verifySource (Rows profile choice) (constructKernel spec) src (fst authority) (snd authority)
            | Left err => pure (compiled (Left (show err)))
      let Right product = cpuProduct p bindings profile verified choice lowered actual {src} (fst issued) (snd issued)
            | Left err => pure (Left err)
      Right _ <- sequence <$> traverse (writeInput scratch dir) sources | Left err => pure (Left err)
      Right () <- fPutStr stdout product
        | Left err => pure (refuse CompileError (show err) "Supply a writable IR stream.")
      pure (Right ())

-- ---------------------------------------------------------------------------
-- Explicit GPUCC Add-Zero Column-Batch Production Entry Points (HQ 05:39 UTC)
-- Pure production boundary: ZERO CPU oracle imports.
-- ---------------------------------------------------------------------------

readBufferBytes : Buffer -> IO (List Bits8)
readBufferBytes buf = do
  sz <- rawSize buf
  if sz <= 0 then pure [] else go (cast sz) 0 []
  where
    go : Nat -> Int -> List Bits8 -> IO (List Bits8)
    go Z _ acc = pure (reverse acc)
    go (S k) idx acc = do
      b <- getBits8 buf idx
      go k (idx + 1) (b :: acc)

readInt32List : Buffer -> Nat -> IO (List Int32)
readInt32List buf count = go count 0 []
  where
    go : Nat -> Int -> List Int32 -> IO (List Int32)
    go Z _ acc = pure (reverse acc)
    go (S k) idx acc = do
      v <- getInt32 buf (idx * 4)
      go k (idx + 1) (v :: acc)

writeBytesFile : String -> List Bits8 -> IO (Either String ())
writeBytesFile path bs = do
  let bytes : Int = cast (length bs)
  Just buf <- newBuffer (max 1 bytes)
    | Nothing => pure (Left "module buffer allocation failed")
  fillBuf buf 0 bs
  Right () <- writeBufferToFile path buf bytes
    | Left (err, _) => pure (Left (show err))
  pure (Right ())

writeInt32VectorFile : {0 n : Nat} -> String -> Vector n Int32 -> Nat -> IO (Either String ())
writeInt32VectorFile path xs count = do
  let bytes : Int = cast (count * 4)
  Just buf <- newBuffer (max 1 bytes)
    | Nothing => pure (Left "column buffer allocation failed")
  packValues xs (setInt32 buf) 4 0 count
  Right () <- writeBufferToFile path buf bytes
    | Left (err, _) => pure (Left (show err))
  pure (Right ())

writeSentinelFile : String -> Nat -> IO (Either String ())
writeSentinelFile path count = do
  let bytes : Int = cast (count * 4)
  Just buf <- newBuffer (max 1 bytes)
    | Nothing => pure (Left "sentinel buffer allocation failed")
  fill count 0 buf
  Right () <- writeBufferToFile path buf bytes
    | Left (err, _) => pure (Left (show err))
  pure (Right ())
  where
    fill : Nat -> Int -> Buffer -> IO ()
    fill Z _ _ = pure ()
    fill (S k) idx buf = do
      setInt32 buf (idx * 4) noWriteSentinel
      fill k (idx + 1) buf

ensureOutDir : String -> IO (Either String ())
ensureOutDir dir = do
  res <- createDir dir
  case res of
    Right () => pure (Right ())
    Left FileExists => pure (Right ())
    Left err => pure (Left ("cannot create output directory " ++ dir ++ ": " ++ show err))

readVerifiedPostArrays :
  String -> IO (Either String (m : UIRModule ** LinkedProof PhPostArrays UOp.ExtSym.noImports m))
readVerifiedPostArrays path = do
  Right buf <- runEitherT (readArtifact path Nothing)
    | Left err => pure (Left (show err))
  bs <- readBufferBytes buf
  pure $ do
    m <- mapFst show (decodeModule bs)
    lp <- mapFst show (checkLinked PhPostArrays UOp.ExtSym.noImports m)
    Right (m ** lp)

writeTextFile : String -> String -> IO (Either String ())
writeTextFile path content = do
  Right () <- writeFile path content | Left err => pure (Left (show err))
  pure (Right ())

||| Prepare aligned dense `I32` input columns, a no-write `-1` sentinel output
||| buffer, and the checked `addZeroBatchGraph` UIRM kernel for an explicit GPU
||| profile. Does NOT claim or run physical dispatch (`PREPARED_UNRUN`).
export
prepareGpuAddZeroBatch :
  (profile : GpuProfileId) -> (rev : Bits64) -> (inUirm, outDir : String) ->
  IO (Either String String)
prepareGpuAddZeroBatch profile rev inUirm outDir = do
  Right (_ ** lp) <- readVerifiedPostArrays inUirm | Left err => pure (Left err)
  Right batch <- pure (mapFst show (extractLinkedColumnBatch rev lp)) | Left err => pure (Left err)
  let kern = addZeroBatchGraph batch.defCount
      kmod = kernelModule kern []
  Right _ <- pure (mapFst show (checkLinked PhPostArrays UOp.ExtSym.noImports kmod)) | Left err => pure (Left err)
  Right () <- ensureOutDir outDir | Left err => pure (Left err)
  let colCount = S batch.defCount
      h2dBytes = expectedAddZeroH2dBytes batch.defCount
      d2hBytes = expectedAddZeroD2hBytes batch.defCount
      digHex   = hex16 (columnBatchDigest batch)
  Right () <- writeInt32VectorFile (outDir ++ "/opTag.bin")     batch.opTag     colCount | Left err => pure (Left err)
  Right () <- writeInt32VectorFile (outDir ++ "/intWidth.bin")  batch.intWidth  colCount | Left err => pure (Left err)
  Right () <- writeInt32VectorFile (outDir ++ "/lhsRow.bin")    batch.lhsRow    colCount | Left err => pure (Left err)
  Right () <- writeInt32VectorFile (outDir ++ "/rhsRow.bin")    batch.rhsRow    colCount | Left err => pure (Left err)
  Right () <- writeInt32VectorFile (outDir ++ "/isZeroInt.bin") batch.isZeroInt colCount | Left err => pure (Left err)
  Right () <- writeSentinelFile    (outDir ++ "/out.sentinel.bin") batch.defCount        | Left err => pure (Left err)
  Right () <- writeBytesFile       (outDir ++ "/add_zero_batch.uirm") (encodeModule kmod) | Left err => pure (Left err)
  let meta = unlines
        [ "revision_id\t" ++ show rev
        , "device_target\t" ++ show profile
        , "row_count\t" ++ show batch.defCount
        , "h2d_bytes\t" ++ show h2dBytes
        , "d2h_bytes\t" ++ show d2hBytes
        , "batch_digest\t" ++ digHex
        , "schedule\tReqElement"
        , "fp_contract\tstrict"
        , "dispatch_status\tPREPARED_UNRUN" ]
  Right () <- writeTextFile (outDir ++ "/batch-meta.tsv") meta | Left err => pure (Left err)
  pure (Right ("PREPARED_UNRUN profile=" ++ show profile
    ++ " rev=" ++ show rev
    ++ " rows=" ++ show batch.defCount
    ++ " h2d=" ++ show h2dBytes
    ++ " d2h=" ++ show d2hBytes
    ++ " batch_digest=" ++ digHex
    ++ " dir=" ++ outDir
    ++ " physical_dispatch=UNRUN"))

||| Commit decoded physical GPU add-zero proposals strictly through the sealed
||| `ValidatedAddZeroBatch` boundary and HB 05's shared checked editor
||| (`resolveChainST` + `editCheckedBodies` + `checkRevision`). Zero CPU oracle.
export
commitGpuAddZeroBatch :
  (inUirm, jobPath, receiptPath, outBinPath, outUirm : String) ->
  IO (Either String String)
commitGpuAddZeroBatch inUirm jobPath receiptPath outBinPath outUirm = do
  Right (m ** lp) <- readVerifiedPostArrays inUirm | Left err => pure (Left err)
  Right jobTxt <- readFile jobPath | Left err => pure (Left (show err))
  Right job <- pure (mapFst show (parseExpectedJobTsv jobTxt)) | Left err => pure (Left err)
  Right rcptTxt <- readFile receiptPath | Left err => pure (Left (show err))
  Right receipt <- pure (mapFst show (parseRunnerReceipt job.revisionId job.rowCount job.batchDigest rcptTxt))
    | Left err => pure (Left err)
  let expectedOutBytes = cast {to = Int} (expectedAddZeroD2hBytes job.rowCount)
  Right outBuf <- runEitherT (readArtifact outBinPath (Just expectedOutBytes))
    | Left err => pure (Left (show err))
  rawOut <- readInt32List outBuf job.rowCount
  pureErr <- pure $ do
    batch <- mapFst show (extractLinkedColumnBatch job.revisionId lp)
    decoded <- mapFst show (decodeProposals batch rawOut)
    validated <- mapFst show (validateProposalsForEditor lp job receipt batch decoded)
    (outMod ** _) <- mapFst show (applyValidatedAddZero m lp validated)
    Right (validatedCount validated, encodeModule outMod)
  case pureErr of
    Left err => pure (Left err)
    Right (accepted, outBytes) => do
      Right () <- writeBytesFile outUirm outBytes | Left err => pure (Left err)
      pure (Right ("COMMITTED profile=" ++ show job.deviceTarget
        ++ " rev=" ++ show job.revisionId
        ++ " accepted=" ++ show accepted
        ++ " out=" ++ outUirm))
