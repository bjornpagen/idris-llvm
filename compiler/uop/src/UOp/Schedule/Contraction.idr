-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact counted views of verified array graphs. Keep the source extent,
||| memory map and every arithmetic conversion together until scheduling.
module UOp.Schedule.Contraction

import Core.Context
import Core.Core
import Core.Directory
import Core.Identity
import Core.Name
import Core.Name.Namespace
import Core.Options
import Data.DPair
import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap as SM
import Data.String
import Front
import Front.Diag
import Idris.Error
import Idris.Package.Types
import Idris.REPL.Opts
import Idris.Snapshot
import Idris.Syntax
import Libraries.Utils.Path
import System
import System.Directory
import System.File
import UOp.Arena
import UOp.Bits
import UOp.Emit.Delivery
import UOp.Emit.Error
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Pass.Pipeline
import UOp.Schedule.Apply
import UOp.Schedule.Legality
import UOp.Schedule.Search
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

||| A dynamic bound is the signed i64 supplied at this argument slot.
public export
data AffineBound = BoundNat Nat | BoundArg Nat

public export
Eq AffineBound where
  BoundNat a == BoundNat b = a == b
  BoundArg a == BoundArg b = a == b
  _ == _ = False

public export
data SumOutput = SumOnly Nat | ScaledOnly Bits64 Nat | SumAndScaled Nat Bits64 Nat

public export
record AffineRead where
  constructor MkAffineRead
  cols : AffineBound
  inputSlot, offset, rowStride, colStride : Nat

public export
data RowSource : Type where
  ReadRows : AffineRead -> RowSource
  SegmentedRows : (offsets, indices, weights, samples : Nat) -> RowSource

public export
data ArrayAction
  = ScaleMap AffineRead Bits64 Nat
  | SumRows RowSource Bits64 FoldPermission SumOutput

i64 : Ty
i64 = TInt W64 Signed

export
storageSpan : (rows, cols, pitch, step, offset : Nat) -> Nat
storageSpan (S i) (S j) pitch step offset = S (offset + i * pitch + j * step)
storageSpan _ _ _ _ _ = 0

public export
data StorageDomain
  = Pitched AffineBound AffineBound AffineBound AffineBound AffineBound
  | Interleaved AffineBound AffineBound Nat

public export
rectangle : AffineBound -> AffineBound -> AffineBound -> StorageDomain
rectangle rows cols pitch = Pitched rows cols pitch (BoundNat 0) (BoundNat 0)

export
rowWidth : ArrayAction -> AffineBound
rowWidth (ScaleMap v _ _) = v.cols
rowWidth (SumRows {}) = BoundNat 1

export
data ArrayKernel = MkArrayKernel AffineBound ArrayAction

export (.rows) : ArrayKernel -> AffineBound
(.rows) (MkArrayKernel rows _) = rows
export (.action) : ArrayKernel -> ArrayAction
(.action) (MkArrayKernel _ action) = action

public export
data StoragePort = AtSlot Nat | ResultBuffers | ScratchBytes Nat

public export
Show StoragePort where
  show (AtSlot i)       = "slot " ++ show i
  show ResultBuffers    = "output"
  show (ScratchBytes n) = "scratch (" ++ show n ++ " bytes)"

public export
data StorageFault
  = NegativeBound Nat Integer | PitchTooSmall StoragePort | NegativeOrigin StoragePort
  | SpanOverflow StoragePort | ShortBuffer StoragePort | BadChunks | RowOverlap
  | CoordOverflow | UnorderedOffsets Nat | EmptyWindow | OutsideWindow | IndexWidth Width
  | CountMismatch | WrongArgument Nat | Misaligned Nat | SliceOutside Nat | SizeConflict Nat
  | Overlap Nat | DuplicateSnapshot Nat | MissingInteger Nat | MissingIndex Nat | MissingBuffer Nat

public export
Show StorageFault where
  show (NegativeBound i n) = "negative extent " ++ show n ++ " in argument " ++ show i
  show (PitchTooSmall p) = show p ++ " pitch smaller than row width"
  show (NegativeOrigin p) = show p ++ " negative origin"
  show (SpanOverflow p) = show p ++ " byte span exceeds signed i64 addressing"
  show (ShortBuffer p) = "buffer too small at " ++ show p
  show BadChunks = "chunks must span the columns in signed i64"
  show RowOverlap = "output pitch must be positive and span a complete row"
  show CoordOverflow = "coordinate arithmetic overflows signed i64"
  show (UnorderedOffsets i) = "decreasing segment offsets at slot " ++ show i
  show EmptyWindow = "empty index window"
  show OutsideWindow = "outside index backing"
  show (IndexWidth w) = "index exceeds signed storage width " ++ show w
  show CountMismatch = "incorrect binding count"
  show (WrongArgument i) = "incorrect launch argument " ++ show i
  show (Misaligned i) = "misaligned backing slice at slot " ++ show i
  show (SliceOutside i) = "backing slice out of bounds at slot " ++ show i
  show (SizeConflict i) = "conflicting backing size at slot " ++ show i
  show (Overlap i) = "overlapping or conflicting backing slice at slot " ++ show i
  show (DuplicateSnapshot i) = "duplicate index snapshot at slot " ++ show i
  show (MissingInteger i) = "missing integer argument " ++ show i
  show (MissingIndex i) = "missing index snapshot at slot " ++ show i
  show (MissingBuffer i) = "missing buffer " ++ show i

public export
data KernelError
  = GraphPlan PipelineError | KernelStorage StorageFault
  | NonProduct ContractionReject | SignatureChanged | NotClosed | BadPorts | BadABI
  | MissingRange UOpId | BadRange UOpId | RangeBinding UOpId
  | CpuLegality LegalErr | CpuRequestMismatch
  | CpuSlot Nat | CpuRows | CpuRhs | CpuOperand Ty MmaInputRounding
  | CpuOutput Ty | CpuAccumulator Ty | ConstructionMismatch String

public export
Show KernelError where
  show (GraphPlan err) = show err
  show (KernelStorage err) = show err
  show (NonProduct err) = show err
  show SignatureChanged = "planning changed the device entry signature"
  show NotClosed = "device entry must be closed after planning"
  show BadPorts = "product requires borrowed inputs and a unique output"
  show BadABI = "array kernel requires scalar values and caller-owned buffers"
  show (MissingRange u) = "missing product range " ++ show u
  show (BadRange u) = "invalid product range " ++ show u
  show (RangeBinding u) = "product range binding mismatch at " ++ show u
  show (CpuLegality err) = show err
  show CpuRequestMismatch = "CPU row operation and requested schedule disagree"
  show (CpuSlot i) = "CPU kernel expects a flat view or signed i64 bound at slot " ++ show i
  show CpuRows = "row output requires a unique buffer"
  show CpuRhs = "CPU tiles require a strided RHS"
  show (CpuOperand t r) = "unsupported CPU input " ++ show t ++ " with " ++ show r
  show (CpuOutput t) = "unsupported CPU result type " ++ show t
  show (CpuAccumulator t) = "CPU register tiles require F32 accumulation, got " ++ show t
  show (ConstructionMismatch msg) = "kernel construction mismatch: " ++ msg

||| Monomorphic wrapper around A4's sealed `CheckedBody` carried from `ArrayProgram.checked`.
export
data KernelChecked : Type where
  MkKernelChecked : {0 ds : Declarations} -> CheckedBody PhPostArrays ds -> KernelChecked

export kcGraph : KernelChecked -> FnGraph
kcGraph (MkKernelChecked cb) = checkedGraph cb
export kcNode : KernelChecked -> UOpId -> Maybe UOpNode
kcNode (MkKernelChecked cb) = bodyNode cb
export kcRegion : KernelChecked -> RegionId -> Maybe RegionNode
kcRegion (MkKernelChecked cb) = bodyRegion cb
export kcDef : KernelChecked -> UOpId -> Maybe Definition
kcDef (MkKernelChecked cb) = bodyDef cb
export kcIsSubtree : KernelChecked -> (anc, child : RegionId) -> Bool
kcIsSubtree (MkKernelChecked cb) = bodyIsSubtree cb
export kcHasPosition : KernelChecked -> UOpId -> Bool
kcHasPosition (MkKernelChecked cb) = bodyHasPosition cb
export kcScopeVisible : KernelChecked -> (siteR, ownerR : RegionId) -> Maybe Point
kcScopeVisible (MkKernelChecked cb) = bodyScopeVisible cb

boundValue : (Nat -> Either StorageFault (Maybe Integer)) -> AffineBound -> Either StorageFault (Maybe Integer)
boundValue _ (BoundNat n) = Right (Just (cast n))
boundValue lookupArg (BoundArg slot) = lookupArg slot

boundExtent : (Nat -> Either StorageFault (Maybe Integer)) -> AffineBound -> Either StorageFault (Maybe Nat)
boundExtent _ (BoundNat n) = Right (Just n)
boundExtent lookupArg (BoundArg slot) = do
  Just n <- lookupArg slot | Nothing => Right Nothing
  if n < 0 then Left (NegativeBound slot n) else Right (Just (cast n))

public export
record IndexBounds where
  constructor Observed
  low, high : Nat
  nondecreasing : Bool

public export
record DomainEnv where
  constructor Domains
  scalar : Nat -> Either StorageFault (Maybe Integer)
  requireBytes : StoragePort -> Nat -> Either StorageFault ()
  indexBounds : (slot, start, endExclusive : Nat) -> Either StorageFault (Maybe IndexBounds)

export planning : DomainEnv
planning = Domains (const (Right Nothing)) (\_, _ => Right ()) (\_, _, _ => Right Nothing)

export
deviceStride : Ty -> Nat
deviceStride (TVec n el) = (if n == 3 then 4 else n) * deviceStride el
deviceStride t = tyElemBytes t

export
checkSpan : DomainEnv -> StoragePort -> Ty -> Nat -> Either StorageFault ()
checkSpan env port ty count =
  let bytes = count * deviceStride ty
  in if bytes <= 0x7FFFFFFFFFFFFFFF then env.requireBytes port bytes else Left (SpanOverflow port)

checkMatrix : DomainEnv -> StoragePort -> Ty -> Nat -> Nat ->
              AffineBound -> Maybe Integer -> Maybe Integer -> Nat -> Either StorageFault ()
checkMatrix env port ty rows cols pitch dr dc extra = do
  Just stride <- boundValue env.scalar pitch | Nothing => Right ()
  when (stride < cast cols) (Left (PitchTooSmall port))
  -- Check intermediate signed i64 overflow BEFORE cancellation (e.g. `2^61 * 4 + (-2^63) = 0`).
  let i64Lo : Integer = -9223372036854775808
      i64Hi : Integer = 9223372036854775807
  offset <- case (dr, dc) of
    (Just r, Just c) => do
      let term = r * stride
          sum  = term + c
      when (term < i64Lo || term > i64Hi || sum < i64Lo || sum > i64Hi) (Left CoordOverflow)
      Right sum
    _ => Right 0
  when (offset < 0) (Left (NegativeOrigin port))
  checkSpan env port ty (if rows == 0 || cols == 0 then cast offset
                             else extra + storageSpan rows cols (cast stride) 1 (cast offset))

interleavedSpan : Nat -> Nat -> Nat -> Nat
interleavedSpan (S i) n b = storageSpan (S (natDiv i b)) n (n * b) b (natMod i b)
interleavedSpan Z _ _ = 0

export
checkDomain : DomainEnv -> StoragePort -> Ty -> StorageDomain -> Either StorageFault ()
checkDomain env port ty (Pitched rows cols pitch dr dc) = do
  Just m <- boundExtent env.scalar rows | Nothing => Right ()
  Just n <- boundExtent env.scalar cols | Nothing => Right ()
  checkMatrix env port ty m n pitch !(boundValue env.scalar dr) !(boundValue env.scalar dc) 0
checkDomain env port ty (Interleaved rows cols b) = do
  Just m <- boundExtent env.scalar rows | Nothing => Right ()
  Just n <- boundExtent env.scalar cols | Nothing => Right ()
  checkSpan env port ty (interleavedSpan m n b)

export
checkStorage : DomainEnv -> ArrayKernel -> Either StorageFault ()
checkStorage env (MkArrayKernel rows action) = do
  Just m <- boundExtent env.scalar rows | Nothing => Right ()
  Just width <- boundExtent env.scalar (rowWidth action) | Nothing => Right ()
  checkSpan env ResultBuffers TF32 (m * width)
  case action of
    ScaleMap v _ _ => affine m width v
    SumRows (ReadRows v) _ _ _ => do
      Just n <- boundExtent env.scalar v.cols | Nothing => Right ()
      affine m n v
    SumRows (SegmentedRows offsets indices weights samples) _ _ _ => when (m > 0) $ do
      checkSpan env (AtSlot offsets) i64 (S m)
      Just bounds <- env.indexBounds offsets 0 (S m) | Nothing => Right ()
      unless bounds.nondecreasing (Left (UnorderedOffsets offsets))
      when (bounds.low < bounds.high) $ do
        checkSpan env (AtSlot indices) i64 bounds.high
        checkSpan env (AtSlot weights) TF32 bounds.high
        Just keys <- env.indexBounds indices bounds.low bounds.high | Nothing => Right ()
        checkSpan env (AtSlot samples) TF32 (S keys.high)
  where
    affine : Nat -> Nat -> AffineRead -> Either StorageFault ()
    affine m n v = checkSpan env (AtSlot v.inputSlot) TF32 (storageSpan m n v.rowStride v.colStride v.offset)

slotOf : FnGraph -> Ty -> OwnershipMode -> UOpId -> Maybe Nat
slotOf fg ty mode u = do
  root <- fastRootRegion fg
  (slot, arg) <- parameterAt root u
  guard (arg.argTy == ty && arg.argMode == mode) $> slot

export
affineBoundAt : (UOpId -> Maybe UOpNode) -> FnGraph -> UOpId -> Maybe AffineBound
affineBoundAt at fg u = do
  let Just n = at u | Nothing => BoundArg <$> slotOf fg i64 Borrow u
  let (TInt W64 Signed, InstConst (CBits W64 Signed raw), []) = (n.ty, n.instr, n.src) | _ => Nothing
      v = interpBits W64 Signed raw
  guard (v >= 0) $> BoundNat (cast v)

constantAt : (UOpId -> Maybe UOpNode) -> FnGraph -> UOpId -> Maybe Nat
constantAt at fg u = case affineBoundAt at fg u of Just (BoundNat k) => Just k; _ => Nothing

floatOperandAt : (UOpId -> Maybe UOpNode) -> UOpId -> Maybe Bits64
floatOperandAt at u = do
  castNd <- at u
  let (TF32, InstCast CastNumNarrow, [src]) = (castNd.ty, castNd.instr, castNd.src) | _ => Nothing
  raw <- at src
  let (TF64, InstConst (CF64 payload), []) = (raw.ty, raw.instr, raw.src) | _ => Nothing
  Just payload

binaryAt : (UOpId -> Maybe UOpNode) -> Ty -> AluOp -> UOpId -> Maybe (UOpId, UOpId)
binaryAt at ty op u = do
  n <- at u
  let [x, y] = n.src | _ => Nothing
  guard (n.ty == ty && n.instr == InstAlu op) $> (x, y)

data Iteration = FreeAxis | AddAxis Bits64 FoldPermission

record Counted where
  constructor MkCounted
  iteration : Iteration
  extent, iv : UOpId
  body : RegionNode

countedAt : KernelChecked -> RegionNode -> UOpNode -> Maybe Counted
countedAt kc parent n = do
  (ext, bodyId, iteration) <- case (n.instr, n.ty, n.src) of
    (InstRange AxisGlobal b, TUnit, [e]) => Just (e, b, FreeAxis)
    (InstRange AxisLoop b, TUnit, [e])   => Just (e, b, FreeAxis)
    _ => do
      red <- viewReduction n
      let (AcAdd, TF32) = (red.combiner, red.accTy) | _ => Nothing
      bits <- floatOperandAt (kcNode kc) red.seed
      Just (red.extent, red.bodyId, AddAxis bits red.permission)
  let kind = case iteration of FreeAxis => RgnRangeBody; AddAxis _ _ => RgnReduceBody
  body <- kcRegion kc bodyId
  iv <- singleInduction body
  guard (n.home == parent.rgnId && body.parent == Just parent.rgnId && body.kind == kind && null body.decls)
  Just (MkCounted iteration ext iv body)

extractArray : KernelChecked -> Maybe ArrayKernel
extractArray kc = do
  let fg = kcGraph kc
      at = kcNode kc
  root <- kcRegion kc fg.root
  guard (null root.decls)
  let [outer] = root.stmts | _ => Nothing
  row <- at outer >>= countedAt kc root
  let FreeAxis = row.iteration | _ => Nothing
  rows <- affineBoundAt at fg row.extent
  guard (unitReturn at root && unitReturn at row.body)
  let (first :: following) = row.body.stmts | _ => Nothing
  head <- at first
  (before, inner, rest) <- case head.instr of
    InstLoad => do
      let (hi :: axis :: stores) = following | _ => Nothing
      loop <- at axis
      Just ([first, hi], loop, stores)
    _ => Just ([], head, following)
  col <- countedAt kc row.body inner
  action <- case col.iteration of
    FreeAxis => do
      let ([], [], [ld, st]) = (before, rest, col.body.stmts) | _ => Nothing
      guard (unitReturn at col.body)
      src <- affineRead at fg row.iv col ld
      (slot, ix, v) <- output at fg st
      stride <- rowPitch at row.iv col.iv ix >>= affineBoundAt at fg
      bits <- scale at ld v
      guard (stride == src.cols) $> ScaleMap src bits slot
    AddAxis bits contract => do
      value <- returnedValue at col.body
      src <- rowSource at fg row.iv col before value
      outputs <- rowOutputs at fg row.iv inner.nodeId rest
      Just (SumRows src bits contract outputs)
  let consumed = [outer, root.term, row.body.term, col.body.term] ++ row.body.stmts ++ col.body.stmts
  guard (not (any (uncovered consumed) fg.nodes)) $> MkArrayKernel rows action
  where
    readAt : (UOpId -> Maybe UOpNode) -> FnGraph -> Ty -> UOpId -> Maybe (Nat, UOpId)
    readAt at fg ty id = do
      ld <- at id
      let (InstLoad, [src, ix]) = (ld.instr, ld.src) | _ => Nothing
      slot <- slotOf fg (TLArray 1 ty) Borrow src
      guard (ld.ty == ty) $> (slot, ix)

    inputMap : (UOpId -> Maybe UOpNode) -> FnGraph -> UOpId -> UOpId -> UOpId -> Maybe (Nat, Nat, Nat)
    inputMap at fg i j addr =
      maybe (do (base, offset) <- binaryAt at i64 AluAdd addr
                (row, col) <- binaryAt at i64 AluAdd base
                (x, rs) <- binaryAt at i64 AluMul row
                (y, cs) <- binaryAt at i64 AluMul col
                guard (x == i && y == j)
                [| (,,) (constantAt at fg offset) (constantAt at fg rs) (constantAt at fg cs) |])
            (\pitch => map (\p => (0, p, 1)) (constantAt at fg pitch))
            (rowPitch at i j addr)

    affineRead : (UOpId -> Maybe UOpNode) -> FnGraph -> UOpId -> Counted -> UOpId -> Maybe AffineRead
    affineRead at fg i col ld = do
      cols <- affineBoundAt at fg col.extent
      (input, ix) <- readAt at fg TF32 ld
      (off, rs, cs) <- inputMap at fg i col.iv ix
      Just (MkAffineRead cols input off rs cs)

    rowSource : (UOpId -> Maybe UOpNode) -> FnGraph -> UOpId -> Counted -> List UOpId -> UOpId -> Maybe RowSource
    rowSource at fg i col before value = case (before, col.body.stmts) of
      ([], [ld]) => guard (value == ld) *> (ReadRows <$> affineRead at fg i col ld)
      ([lo, hi], [idx, weight, sample]) => do
        (offsets, start) <- readAt at fg i64 lo
        (other, stop) <- readAt at fg i64 hi
        (row, step) <- binaryAt at i64 AluAdd stop
        one <- constantAt at fg step
        (end, begin) <- binaryAt at i64 AluSub col.extent
        guard (offsets == other && start == i && row == i && one == 1 && begin == lo && end == hi)
        (indices, pos) <- readAt at fg i64 idx
        (base, j) <- binaryAt at i64 AluAdd pos
        (weights, atW) <- readAt at fg TF32 weight
        (samples, key) <- readAt at fg TF32 sample
        (x, w) <- binaryAt at TF32 AluFMul value
        guard (base == lo && j == col.iv && pos == atW && key == idx && x == sample && w == weight)
        Just (SegmentedRows offsets indices weights samples)
      _ => Nothing

    output : (UOpId -> Maybe UOpNode) -> FnGraph -> UOpId -> Maybe (Nat, UOpId, UOpId)
    output at fg id = do
      st <- at id
      let (InstStore, TUnit, [dst, ix, val]) = (st.instr, st.ty, st.src) | _ => Nothing
      slot <- slotOf fg (TLArray 1 TF32) Unique dst
      Just (slot, ix, val)

    scale : (UOpId -> Maybe UOpNode) -> UOpId -> UOpId -> Maybe Bits64
    scale at source scaled = do
      (v, coeff) <- binaryAt at TF32 AluFMul scaled
      guard (v == source) *> floatOperandAt at coeff

    rowOutputs : (UOpId -> Maybe UOpNode) -> FnGraph -> UOpId -> UOpId -> List UOpId -> Maybe SumOutput
    rowOutputs at fg i red [st] = do
      (slot, ix, val) <- output at fg st
      if ix /= i then Nothing else if val == red then Just (SumOnly slot) else (`ScaledOnly` slot) <$> scale at red val
    rowOutputs at fg i red [raw, scaled] = do
      (first, ix, val) <- output at fg raw
      (second, jx, result) <- output at fg scaled
      bits <- scale at red result
      guard (ix == i && jx == i && val == red && first /= second) $> SumAndScaled first bits second
    rowOutputs _ _ _ _ _ = Nothing

    uncovered : List UOpId -> UOpNode -> Bool
    uncovered ids n = case n.instr of
      InstConst _ => False; InstAlu _ => False; InstCast _ => False
      _ => not (elem n.nodeId ids)

public export
record DenseBounds where
  constructor MkDenseBounds
  rows, cols, inner, lhsPitch : AffineBound
  rhs : RhsStorage AffineBound
  outPitch : AffineBound

export
productBounds : Applicative f => (UOpId -> f AffineBound) -> ContractionDesc -> f DenseBounds
productBounds {f} bound d =
  let ap : {a, b : Type} -> f (a -> b) -> f a -> f b
      ap = Prelude.Interfaces.(<*>)
      rhs = case d.rhsStorage of
              RhsStrided tr pitch => map (RhsStrided tr) (bound pitch)
              RhsBlockedN width   => Prelude.Interfaces.pure (RhsBlockedN width)
  in ap (ap (ap (ap (ap (map MkDenseBounds (bound d.mExtent)) (bound d.nExtent)) (bound d.kExtent))
                (bound d.lhsStride)) rhs) (bound d.outStride)

directBounds : KernelChecked -> ContractionDesc -> Either ContractionReject DenseBounds
directBounds kc vc = do
  let FormDenseSingle = vc.form | _ => Left (RejectForm vc.form)
  let Nothing = vc.rowOffSlot | Just slot => Left (RejectRowOffset slot)
  productBounds (\u => maybe (Left (RejectBound u)) Right (affineBoundAt (kcNode kc) (kcGraph kc) u)) vc

public export
data ProductColumns
  = SameWidth
  | SecondSlice AffineBound
  | Partials AffineBound AffineBound ColumnRead (Maybe (Nat, Ty, ColumnRead))

export
checkProduct : DomainEnv -> ContractionDesc -> DenseBounds ->
               ProductColumns -> Either StorageFault ()
checkProduct env d b shape = do
  let arg = env.scalar
  -- Do NOT short-circuit `rows == 0`: dynamic cols, inner, pitches, shifts,
  -- and chunk padding must still be checked (`checkMatrix` handles `rows == 0`).
  Just m <- boundExtent arg b.rows | Nothing => Right ()
  columns <- boundExtent arg b.cols
  (output, extra) <- the (Either StorageFault (Maybe Nat, Nat)) $ case shape of
    Partials count width read mask => do
      nc <- boundExtent arg count
      cc <- boundValue arg width
      case (nc, cc, columns) of
        (Just c, Just w, Just n) => do
          Just pad <- pure (chunkPadding (cast c) w (cast n)) | Nothing => Left BadChunks
          let padding = \r => case r of LogicalColumns => 0; WholeChunks => pad
          traverse_ (\(slot, t, r) => checkSpan env (AtSlot slot) t (n + padding r)) mask
          Right (nc, padding read)
        _ => Right (nc, 0)
    _ => Right (columns, 0)
  shift <- maybe (Right (Just 0)) arg d.rowOffSlot
  traverse_ (\outs => checkMatrix env ResultBuffers d.outTy m outs b.outPitch shift (Just 0) 0) output
  let Just jCols = columns | Nothing => Right ()
  Just k <- boundExtent arg b.inner | Nothing => Right ()
  checkMatrix env (AtSlot d.lhsSlot) d.inputTy m k b.lhsPitch shift (Just 0) 0
  cols <- case shape of
    SecondSlice offset => do Just off <- boundExtent arg offset | Nothing => Right jCols; Right (off + jCols)
    _ => Right jCols
  let port = AtSlot d.rhsSlot
      reached = cols + extra
  case b.rhs of
    RhsStrided True pitch  => checkMatrix env port d.inputTy reached k pitch (Just 0) (Just 0) 0
    RhsStrided False pitch => checkMatrix env port d.inputTy k cols pitch (Just 0) (Just 0) extra
    RhsBlockedN width      => when (m > 0 && jCols > 0) $ checkSpan env port d.inputTy (interleavedSpan reached k width)

public export
data KernelForm
  = ArrayForm ArrayKernel
  | ProductForm ContractionDesc Bits32 (Either ContractionReject DenseBounds)
  | OtherForm ContractionReject

-- Closed-op, zero-GC GPU admissibility gate (moved in-line when Rangeify.idr retired).
isFnGpuAdmissible : FnGraph -> Bool
isFnGpuAdmissible fg =
  if isNil fg.nodes || isNil fg.regions || not (isGpuParamTy fg.retTy) then False
  else all (\r => all (isGpuParamTy . argTy) r.args) fg.regions
       && all (\n => gpuOpAllowed n.op && isGpuParamTy n.ty
                     && (n.op /= OpConst || isGpuScalarTy n.ty)
                     && (case n.instr of InstAlloc a => isGpuAllocKind a; _ => True)) fg.nodes

classify : KernelChecked -> Either StorageFault KernelForm
classify kc@(MkKernelChecked cb) = case extractArray kc of
  Just op => checkStorage planning op $> ArrayForm op
  Nothing => case parseSeededContraction cb of
    Left err => Right (OtherForm err)
    Right (vc, seed) => do
      let bounds = directBounds kc vc
      traverse_ (\b => checkProduct planning vc b SameWidth) bounds
      Right (ProductForm vc seed bounds)

portModes : List BlockArg -> KernelForm -> Bool
portModes ps (ProductForm d _ _) =
  let mode = \i => map argMode (listNth i ps)
  in mode d.outBufSlot == Just Unique && mode d.lhsSlot == Just Borrow && mode d.rhsSlot == Just Borrow
portModes _ _ = True

rowExtentMatches : RowExtent -> AffineBound -> Bool
rowExtentMatches (FixedRows m) (BoundNat n) = m == n
rowExtentMatches ArgumentRows  (BoundArg _) = True
rowExtentMatches _             _            = False

rowShapeOk : RowExtent -> Nat -> Nat -> Nat -> Nat -> AffineBound -> AffineRead -> Bool
rowShapeOk rows cols rs cs off m view =
  rowExtentMatches rows m && view.cols == BoundNat cols
  && view.rowStride == rs && view.colStride == cs && view.offset == off

sumOutMatches : RowResultSpec -> SumOutput -> Bool
sumOutMatches RawRowOut        (SumOnly _)          = True
sumOutMatches (ScaledRowOut f) (ScaledOnly g _)     = f == g
sumOutMatches (BothRowOut f)   (SumAndScaled _ g _) = f == g
sumOutMatches _                _                    = False

rhsLayoutMatches : RhsLayout -> RhsStorage AffineBound -> Bool
rhsLayoutMatches RhsNormal        (RhsStrided False _) = True
rhsLayoutMatches RhsTransposed    (RhsStrided True _)  = True
rhsLayoutMatches (RhsBlockedN bn) (RhsBlockedN bn')    = bn == bn'
rhsLayoutMatches _                _                    = False

inspect : KernelChecked -> KernelSource -> FnGraph -> Either KernelError (KernelForm, Maybe (UOpId, UOpId))
inspect kc input fg = do
  let original = sourceGraph input
  let Just fgArgs = fg.rootArgs | Nothing => Left NotClosed
      Just origArgs = original.rootArgs | Nothing => Left NotClosed
  unless (fg.fnId == original.fnId && sameArgumentSpecs fgArgs origArgs && fg.retTy == original.retTy)
    (Left SignatureChanged)
  let external = \a => a.argMode /= Owned || isGpuScalarTy a.argTy
  unless (isFnGpuAdmissible fg && isGpuScalarTy fg.retTy && all external fgArgs) (Left BadABI)
  form <- mapFst KernelStorage (classify kc)
  let guardClaim = \ok, msg => if ok then Right (form, Nothing) else Left (ConstructionMismatch msg)
  case constructionClaim input of
    Nothing => Right (form, Nothing)
    Just (_, Left err) => Left (NonProduct err)
    Just (ConstructDenseProduct _ rows cols inner prec layout fp seed, Right (ProductClaim _)) => case form of
      OtherForm err => Left (NonProduct err)
      ProductForm _ _ (Left err) => Left (NonProduct err)
      ProductForm d gotSeed (Right b) => do
        let ps = densePrecSpec prec
        unless (rowExtentMatches rows b.rows && b.cols == BoundNat cols && b.inner == BoundNat inner
                && d.inputTy == floatTy ps.inDt && d.outTy == floatTy ps.outDt && d.accTy == floatTy ps.accDt
                && d.inputRounding == ps.rounding && d.fpContract == fp
                && gotSeed == f64BitsToF32Bits seed && rhsLayoutMatches layout b.rhs)
          (Left (ConstructionMismatch "dense product shape, precision, layout, contract, or seed differs from construction"))
        Just root <- pure (kcRegion kc fg.root) | Nothing => Left NotClosed
        (y, row) <- axis root d.mExtent
        (x, _) <- axis row d.nExtent
        Right (form, Just (y, x))
      ArrayForm _ => Left (NonProduct RejectNoContractionNest)
    Just (ConstructRowScale _ rows cols rs cs off bits, Right (ArrayClaim _ _)) => case form of
      ArrayForm (MkArrayKernel m (ScaleMap view gotBits _)) =>
        guardClaim (rowShapeOk rows cols rs cs off m view && gotBits == bits)
          "row scale view, stride, offset, or factor differs from construction"
      _ => Left (ConstructionMismatch "expected row scale array kernel")
    Just (ConstructRowSum _ rows cols rs cs off fp seed res, Right (ArrayClaim _ _)) => case form of
      ArrayForm (MkArrayKernel m (SumRows (ReadRows view) gotSeed perm out)) =>
        guardClaim (rowShapeOk rows cols rs cs off m view && gotSeed == seed && foldArithmetic perm == fp && sumOutMatches res out)
          "row sum view, contract, seed, or result spec differs from construction"
      _ => Left (ConstructionMismatch "expected row sum array kernel")
    Just (ConstructWeightedRows _ rows seed, Right (ArrayClaim _ _)) => case form of
      ArrayForm (MkArrayKernel m (SumRows (SegmentedRows _ _ _ _) gotSeed perm out)) =>
        guardClaim (rowExtentMatches rows m && gotSeed == seed && foldArithmetic perm == fpContractStrict && sumOutMatches RawRowOut out)
          "weighted rows extent, seed, contract, or output differs from construction"
      _ => Left (ConstructionMismatch "expected weighted rows array kernel")
    Just _ => Left (ConstructionMismatch "claim kind disagrees with kernel construction")
  where
    axis : RegionNode -> UOpId -> Either KernelError (UOpId, RegionNode)
    axis parent bound = do
      let [site] = parent.stmts | _ => Left (NonProduct (RejectSpine parent.rgnId))
      Just n <- pure (kcNode kc site) | Nothing => Left (MissingRange site)
      InstRange AxisGlobal _ <- pure n.instr | _ => Left (BadRange site)
      Just loop <- pure (countedAt kc parent n) | Nothing => Left (BadRange site)
      unless (loop.extent == bound) (Left (RangeBinding site))
      Right (site, loop.body)

record Admission (0 order : KernelOrder) (0 entry : FnGraph) (0 form : KernelForm) where
  constructor Planned
  0 src : SourceGraph (kernelHardware order) UOp.ExtSym.noImports
  0 input : KernelSource
  0 bound : (src.input.mod = kernelModule (sourceGraph input) [], src.intent.artifact = EmitKernel input order)
  0 permit : Permission src
  0 plan : ArrayProgram UOp.ExtSym.noImports (kernelHardware order) (subjectOf src)
  0 scheduled : prepareArrays OptNotesOff (kernelHardware order) UOp.ExtSym.noImports (subjectOf src) = Right plan
  0 exact : (arrayModule plan).fns = [entry]
  0 checked : KernelChecked
  axes : Maybe (UOpId, UOpId)
  0 matched : inspect checked input entry = Right (form, axes)

export
data VerifiedKernel : Type where
  Checked : (0 order : KernelOrder) -> (fg : FnGraph) -> (form : KernelForm) ->
            (cb : KernelChecked) -> (0 cbEq : kcGraph cb = fg) ->
            Admission order fg form ->
            (0 owned : portModes (fromMaybe [] fg.rootArgs) form = True) -> VerifiedKernel

export 0 kernelOrder : VerifiedKernel -> KernelOrder
kernelOrder (Checked order _ _ _ _ _ _) = order
export 0 kernelTarget : VerifiedKernel -> HwTarget
kernelTarget k = kernelHardware (kernelOrder k)
export (.graph) : VerifiedKernel -> FnGraph
(.graph) (Checked _ fg _ _ _ _ _) = fg
export kernelChecked : VerifiedKernel -> KernelChecked
kernelChecked (Checked _ _ _ cb _ _ _) = cb
export 0 kernelCheckedEq : (k : VerifiedKernel) -> kcGraph (kernelChecked k) = k.graph
kernelCheckedEq (Checked _ _ _ _ cbEq _ _) = cbEq
export 0 kernelSource : (k : VerifiedKernel) -> SourceGraph (kernelTarget k) UOp.ExtSym.noImports
kernelSource (Checked _ _ _ _ _ a _) = a.src
export 0 kernelInput : VerifiedKernel -> KernelSource
kernelInput (Checked _ _ _ _ _ a _) = a.input
export kernelForm : VerifiedKernel -> KernelForm
kernelForm (Checked _ _ form _ _ _ _) = form

export productGrid : VerifiedKernel -> Maybe (UOpId, UOpId, DenseBounds)
productGrid (Checked _ _ (ProductForm _ _ (Right b)) _ _ admission _) = map (\(y, x) => (y, x, b)) admission.axes
productGrid _ = Nothing

export
verifySource : (order : KernelOrder) -> (input : KernelSource) -> (src : SourceGraph (kernelHardware order) UOp.ExtSym.noImports) ->
               (0 bound : (src.input.mod = kernelModule (sourceGraph input) [], src.intent.artifact = EmitKernel input order)) ->
               (0 permit : Permission src) ->
               Either KernelError (Subset VerifiedKernel (\k =>
                 ((kernelTarget k = kernelHardware order, kernelInput k = input, kernelSource k ~=~ src), kernelOrder k = order)))
verifySource order input src bound permit with (prepareArrays OptNotesOff (kernelHardware order) UOp.ExtSym.noImports (subjectOf src)) proof scheduled
  _ | Left err = Left (GraphPlan err)
  _ | Right plan with ((arrayModule plan).fns) proof exact
    _ | [entry] with (linkedBodies plan.checked) proof cbs
      _ | [cb] with (inspect (MkKernelChecked cb) input entry) proof matched
        _ | Left err = Left err
        _ | Right (form, axes) = case decideBool (portModes (fromMaybe [] entry.rootArgs) form) of
          IsFalse _ => Left BadPorts
          IsTrue owned =>
            let kc = MkKernelChecked cb
                0 cbEq : kcGraph kc = entry
                cbEq = case trans (cong (map checkedGraph) (sym cbs)) (trans (linkedBodiesGraphs plan.checked) exact) of Refl => Refl
            in Right (Element (Checked order entry form kc cbEq
                                       (Planned src input bound permit plan scheduled exact kc axes matched) owned)
                              ((Refl, Refl, Refl), Refl))
      _ | _ = Left NotClosed
    _ | _ = Left NotClosed

||| Authorized kernel source carrying an output `Permission` from `UOp.Emit.Delivery`.
public export
AuthorizedKernel : KernelOrder -> KernelConstruction -> Type
AuthorizedKernel ord spec =
  Subset (SourceGraph (kernelHardware ord) UOp.ExtSym.noImports)
    (\src => ((src.input.mod = kernelModule (sourceGraph (constructKernel spec)) [],
               src.intent.artifact = EmitKernel (constructKernel spec) ord),
              Permission src))

coreErrMsg : Error -> String
coreErrMsg (Fatal err) = coreErrMsg err
coreErrMsg (TTCError msg) = "Error in TTC file: " ++ show msg
coreErrMsg (FileErr fname err) = "File error in " ++ fname ++ ": " ++ show err
coreErrMsg (CantFindPackage pkg) = "Can't find package " ++ pkg
coreErrMsg (InternalError msg) = "INTERNAL ERROR: " ++ msg
coreErrMsg (UserError msg) = msg
coreErrMsg err = maybe "checker error" (\fc => "checker error at " ++ show fc) (getErrorLoc err)

public export
data KernelSourceError
  = NeedGenerateCode | DeliveryError CompileError | AdmissionError FrontErr
  | CheckerError Error | CheckerDiagnostic String
  | MissingPrefix | EmptyPrefix | EmptyPackagePath
  | RootRead String FileError | PackageRead String FileError | SourceRead String FileError
  | IncompatiblePackage String String String | MissingPrelude (List String)
  | NoKernelDecl String String | ManyKernelDecls String String

export
Show KernelSourceError where
  show NeedGenerateCode = "kernel admission requires GenerateCode delivery"
  show (DeliveryError err) = show err
  show (AdmissionError err) = formatFrontErr err
  show (CheckerError err) = coreErrMsg err
  show (CheckerDiagnostic msg) = msg
  show MissingPrefix = "missing IDRIS_LLVM_CHECKER_PREFIX: explicit project-checker prefix required (ambient IDRIS2_PREFIX is not used)"
  show EmptyPrefix = "project checker prefix must be nonempty (ambient IDRIS2_PREFIX is not used)"
  show EmptyPackagePath = "project checker supplemental package paths must be nonempty"
  show (RootRead root FileNotFound) = "project checker package root does not exist: " ++ root
  show (RootRead root err) = "cannot read project checker package root " ++ root ++ ": " ++ show err
  show (PackageRead dir err) = "cannot read project checker package directory " ++ dir ++ ": " ++ show err
  show (SourceRead path err) = "cannot read kernel source " ++ path ++ ": " ++ show err
  show (IncompatiblePackage pkg dir ver) = "incompatible TTC version for package " ++ pkg ++ " at " ++ dir ++ " (missing TTC version " ++ ver ++ ")"
  show (MissingPrelude roots) = "project checker prefix missing required package prelude under " ++ joinBy ":" roots
  show (NoKernelDecl m n) = "declaration not found: " ++ m ++ "." ++ n
  show (ManyKernelDecls m n) = "ambiguous declaration: " ++ m ++ "." ++ n

||| Sole A8 caller of `UOp.Emit.Delivery.authorizeOutput`. Refuses `RequestOnly`
||| deliveries so every kernel passed to `verifySource` carries an output `Permission`.
export
authorizeAdmittedKernel :
  (ord : KernelOrder) -> {0 spec : KernelConstruction} ->
  {0 intent : Execution (kernelHardware ord) UOp.ExtSym.noImports} ->
  {0 world : _} -> String -> AdmittedKernel ord spec intent world ->
  Build (Either KernelSourceError (AuthorizedKernel ord spec))
authorizeAdmittedKernel ord requestPath (Element src prf) = do
  Just permit <- authorizeOutput (kernelHardware ord) requestPath src
    | Nothing => pure (Left NeedGenerateCode)
  pure (Right (Element src (fst prf, permit)))

export
authorizeAdmittedKernelIO :
  (ord : KernelOrder) -> {0 spec : KernelConstruction} ->
  {0 intent : Execution (kernelHardware ord) UOp.ExtSym.noImports} ->
  {0 world : _} -> String -> AdmittedKernel ord spec intent world ->
  IO (Either KernelSourceError (AuthorizedKernel ord spec))
authorizeAdmittedKernelIO ord requestPath admitted = do
  Right out <- runEitherT (authorizeAdmittedKernel ord requestPath admitted)
    | Left err => pure (Left (DeliveryError err))
  pure out

export
deriveAndAuthorizeKernel :
  (world : CheckedWorld) -> (env : KernelEnv world) ->
  {0 gd : GlobalDef} -> (owner : Declaration world gd) ->
  (mkIntent : (ord : KernelOrder) -> (spec : KernelConstruction) ->
              Subset (Execution (kernelHardware ord) UOp.ExtSym.noImports)
                     (\intent => intent.artifact = EmitKernel (constructKernel spec) ord)) ->
  (requestPath : String) ->
  IO (Either KernelSourceError
    (ord : KernelOrder ** spec : KernelConstruction ** (ConstructedKernel spec, AuthorizedKernel ord spec)))
deriveAndAuthorizeKernel world env owner mkIntent requestPath =
  coreRun (deriveAndAdmitKernelWithEnv world env owner mkIntent requestPath)
    (pure . Left . CheckerError)
    (\case
      Left err => pure (Left (AdmissionError err))
      Right (ord ** spec ** _ ** (ck ** admitted)) => do
        Right authorized <- authorizeAdmittedKernelIO ord requestPath admitted | Left err => pure (Left err)
        pure (Right (ord ** spec ** (ck, authorized))))

public export
kernelIntent :
  (delivery : Delivery) -> (ord : KernelOrder) -> (spec : KernelConstruction) ->
  Subset (Execution (kernelHardware ord) UOp.ExtSym.noImports)
         (\intent => intent.artifact = EmitKernel (constructKernel spec) ord)
kernelIntent delivery ord spec =
  Element (Requested 1 Nothing True False False False [] []
             (EmitKernel (constructKernel spec) ord)
             (sourceGraph (constructKernel spec)).fnName
             delivery
             (BoundInputs (ord, spec))) Refl

||| Validated explicit project-checker configuration (never reads ambient `IDRIS2_*`).
export
data ProjectCheckerConfig : Type where
  MkProjectCheckerConfig :
    (prefixDir : String) -> (0 nonEmpty : prefixDir /= "" = True) ->
    (extraPaths : List String) -> ProjectCheckerConfig

export checkerPrefix : ProjectCheckerConfig -> String
checkerPrefix (MkProjectCheckerConfig p _ _) = p
export checkerExtraPaths : ProjectCheckerConfig -> List String
checkerExtraPaths (MkProjectCheckerConfig _ _ xs) = xs

export
mkProjectCheckerConfig :
  (prefixDir : String) -> (extraPaths : List String) ->
  Either KernelSourceError ProjectCheckerConfig
mkProjectCheckerConfig p extras with (p /= "") proof ok
  _ | False = Left EmptyPrefix
  _ | True  = if any (== "") extras then Left EmptyPackagePath else Right (MkProjectCheckerConfig p ok extras)

export
resolveProjectCheckerConfig : IO (Either KernelSourceError ProjectCheckerConfig)
resolveProjectCheckerConfig = do
  Just rawPrefix <- getEnv "IDRIS_LLVM_CHECKER_PREFIX" | Nothing => pure (Left MissingPrefix)
  rawPkg <- getEnv "IDRIS_LLVM_CHECKER_PACKAGE_PATH"
  let extras : List String = case rawPkg of
        Nothing  => []
        Just ""  => []
        Just raw => forget (Data.String.split (== ':') raw)
  pure (mkProjectCheckerConfig rawPrefix extras)

parsePkgDirName : String -> (String, Maybe PkgVersion)
parsePkgDirName dirName = case unsnoc (Data.String.split (== '-') dirName) of
  (init@(_ :: _), last) =>
    case traverse (\s => case parseInteger {a = Integer} s of
                           Just n => if n >= 0 && show n == s then Just (cast n) else Nothing
                           Nothing => Nothing) (Data.String.split (== '.') last) of
      Just v  => (concat (intersperse "-" init), Just (MkPkgVersion v))
      Nothing => (dirName, Nothing)
  _ => (dirName, Nothing)

export
selectWinningPackageDirs : List PackageDir -> List PackageDir
selectWinningPackageDirs pkgs = case sortBy (\x, y => compare y.version x.version) pkgs of
  [] => []
  (best :: rest) => best :: filter (\p => p.version == best.version) rest

data PackageKey = ByPackage String
Eq PackageKey where ByPackage x == ByPackage y = x == y
Ord PackageKey where compare (ByPackage x) (ByPackage y) = compare x y
data Candidates = WrongTTC String | Compatible PackageDir (List PackageDir)

-- Dynamically discover all installed packages across explicit roots (no hardcoded
-- 15-package list); skip non-dirs (`ENOTDIR` = 20) and fail closed on unreadable dirs.
indexPackageRootsAt : String -> List String -> IO (Either KernelSourceError (SM.SortedMap PackageKey Candidates))
indexPackageRootsAt ttcVer roots = goRoots roots SM.empty
  where
    goEntries : String -> List String -> SM.SortedMap PackageKey Candidates ->
                IO (Either KernelSourceError (SM.SortedMap PackageKey Candidates))
    goEntries _ [] m = pure (Right m)
    goEntries root ("." :: rest) m = goEntries root rest m
    goEntries root (".." :: rest) m = goEntries root rest m
    goEntries root (entry :: rest) m = do
      let (name, ver) = parsePkgDirName entry
          dir = root </> entry
      if isNothing ver && name /= "prelude" then goEntries root rest m else do
        Right d <- openDir dir
          | Left (GenericFileError 20) => goEntries root rest m
          | Left err => pure (Left (PackageRead dir err))
        closeDir d
        Right files <- listDir dir | Left err => pure (Left (PackageRead dir err))
        let prev = SM.lookup (ByPackage name) m
            next = case (elem ttcVer files, prev) of
              (True, Just (Compatible p ps)) => Just (Compatible (MkPackageDir name ver dir) (p :: ps))
              (True, _)                      => Just (Compatible (MkPackageDir name ver dir) [])
              (False, Just (Compatible _ _)) => prev
              (False, _)                     => if name == "prelude" || any (isSuffixOf ".ttc") files
                                                  then Just (WrongTTC dir) else prev
        goEntries root rest (maybe m (\v => SM.insert (ByPackage name) v m) next)

    goRoots : List String -> SM.SortedMap PackageKey Candidates ->
              IO (Either KernelSourceError (SM.SortedMap PackageKey Candidates))
    goRoots [] acc = pure (Right acc)
    goRoots (r :: rs) acc = do
      Right entries <- listDir r | Left err => pure (Left (RootRead r err))
      Right acc' <- goEntries r entries acc | Left err => pure (Left err)
      goRoots rs acc'

covering
runCheckedSource :
  ProjectCheckerConfig -> (sourcePath, modName, declName : String) ->
  ((world : CheckedWorld) -> {0 gd : GlobalDef} -> Declaration world gd -> Core (Either KernelSourceError a)) ->
  IO (Either KernelSourceError a)
runCheckedSource cfg sourcePath modName declName k =
  coreRun
    (do c <- newRef Ctxt !initDefs
        s <- newRef Syn initSyntax
        o <- newRef ROpts (defaultOpts ErrorLvl)
        catch
          (do update Ctxt { options->dirs := MkDirs Nothing "build" "depends" Nothing (checkerPrefix cfg) [] [] [] }
              globalRoot <- pkgGlobalDirectory
              let roots = nub (globalRoot :: checkerExtraPaths cfg)
              Right pkgIdx <- coreLift (indexPackageRootsAt (show ttcVersion) roots)
                | Left err => pure (Left err)
              traverse_ addPackageSearchPath roots
              Right () <- (case SM.lookup (ByPackage "prelude") pkgIdx of
                Nothing           => pure (Left (MissingPrelude roots))
                Just (WrongTTC d) => pure (Left (IncompatiblePackage "prelude" d (show ttcVersion)))
                Just (Compatible _ _) => foldlM (\acc, (ByPackage pkg, cand) => case acc of
                  Left e => pure (Left e)
                  Right () => case cand of
                    Compatible p ps => traverse_ addPackageDir (selectWinningPackageDirs (p :: ps)) $> Right ()
                    WrongTTC d      => pure (Left (IncompatiblePackage pkg d (show ttcVersion)))) (Right ()) (SM.toList pkgIdx))
                | Left err => pure (Left err)
              Right bytes <- coreLift (sourceFromFile sourcePath) | Left err => pure (Left (SourceRead sourcePath err))
              parts <- traverse intern (forget (Data.String.split (== '.') modName))
              let origin = nsAsModuleIdent (nsOf parts)
              checked <- checkSource Nothing origin sourcePath bytes
              world <- checked.reload
              decls <- moduleDeclarations world origin
              case filter (\(_ ** owner) => nameRoot (declarationDef owner).fullname == declName) decls of
                []    => pure (Left (NoKernelDecl modName declName))
                [(_ ** owner)] => k world owner
                _     => pure (Left (ManyKernelDecls modName declName)))
          (\err => (Left . CheckerDiagnostic) <$> errorText err))
    (pure . Left . CheckerError)
    pure

export covering
deriveAdmittedSourceFile :
  ProjectCheckerConfig -> (sourcePath, modName, declName : String) -> Delivery ->
  IO (Either KernelSourceError
    (world : CheckedWorld ** ord : KernelOrder ** spec : KernelConstruction **
     intent : Execution (kernelHardware ord) UOp.ExtSym.noImports **
     (ConstructedKernel spec, AdmittedKernel ord spec intent world)))
deriveAdmittedSourceFile cfg sourcePath modName declName delivery =
  runCheckedSource cfg sourcePath modName declName $ \world, owner => do
    Right env <- resolveKernelEnv world sourcePath | Left err => pure (Left (AdmissionError err))
    Right (ord ** spec ** intent ** (ck ** admitted)) <-
      deriveAndAdmitKernelWithEnv world env owner (kernelIntent delivery) sourcePath
      | Left err => pure (Left (AdmissionError err))
    pure (Right (world ** ord ** spec ** intent ** (ck, admitted)))

export covering
deriveAdmittedExactSourceFile :
  ProjectCheckerConfig -> (sourcePath, modName, declName : String) -> Delivery ->
  (ord : KernelOrder) -> (spec : KernelConstruction) ->
  IO (Either KernelSourceError
    (world : CheckedWorld **
     intent : Execution (kernelHardware ord) UOp.ExtSym.noImports **
     AdmittedKernel ord spec intent world))
deriveAdmittedExactSourceFile cfg sourcePath modName declName delivery ord spec =
  runCheckedSource cfg sourcePath modName declName $ \world, owner => do
    let Element intent intentEq = kernelIntent delivery ord spec
    Right admitted <- deriveAndAdmitExactKernel world owner ord spec intent intentEq sourcePath
      | Left err => pure (Left (AdmissionError err))
    pure (Right (world ** intent ** admitted))

export covering
checkKernelSourceExact :
  ProjectCheckerConfig -> (sourcePath, modName, declName : String) -> Delivery ->
  (requestPath : String) -> (ord : KernelOrder) -> (spec : KernelConstruction) ->
  IO (Either KernelSourceError (AuthorizedKernel ord spec))
checkKernelSourceExact cfg sourcePath modName declName delivery requestPath ord spec = do
  Right (_ ** _ ** admitted) <-
    deriveAdmittedExactSourceFile cfg sourcePath modName declName delivery ord spec
    | Left err => pure (Left err)
  authorizeAdmittedKernelIO ord requestPath admitted
