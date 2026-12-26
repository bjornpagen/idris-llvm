-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact counted views of verified array graphs. Keep the source extent,
||| memory map and every arithmetic conversion together until scheduling.
module UOp.Schedule.Contraction

import Data.List
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Pass.InlineUtil
import UOp.Pass.Pipeline
import UOp.Pass.Rangeify
import UOp.Schedule.Apply
import UOp.Schedule.Legality
import UOp.Schedule.Search
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

||| A dynamic bound is the signed i64 supplied at this argument slot.
||| The caller must establish its range before using it to size storage.
public export
data AffineBound = BoundNat Nat | BoundArg Nat

public export
Eq AffineBound where
  BoundNat a == BoundNat b = a == b
  BoundArg a == BoundArg b = a == b
  _ == _ = False

||| A row can expose the ordered result, a scaled result, or both.
||| Scaling follows the reduction, including when it returns the seed.
public export
data SumOutput
  = SumOnly Nat
  | ScaledOnly Bits64 Nat
  | SumAndScaled Nat Bits64 Nat

||| The single read is at offset + row * rowStride + col * colStride.
||| A zero stride broadcasts.
public export
record AffineRead where
  constructor MkAffineRead
  cols : AffineBound
  inputSlot : Nat
  offset, rowStride, colStride : Nat

||| A segment reads [offsets[i], offsets[i+1]) in order. Bindings prove
||| monotone offsets spanning the entries and bounded sample indices.
public export
data RowSource : Type where
  ReadRows : AffineRead -> RowSource
  SegmentedRows : (offsets, indices, weights, samples : Nat) -> RowSource

||| A map needs a rectangular result. A fold can reduce a different
||| number of elements per row. Keep literals until their F32 narrowing.
public export
data ArrayAction
  = ScaleMap AffineRead Bits64 Nat
  | SumRows RowSource Bits64 FoldPermission SumOutput

i64 : Ty
i64 = TInt W64 Signed

-- Nonnegative strides put the last element at the far corner. An empty
-- domain reads no prefix of the backing, even with a nonzero offset.
export
storageSpan : (rows, cols, pitch, step, offset : Nat) -> Nat
storageSpan (S i) (S j) pitch step offset = S (offset + i * pitch + j * step)
storageSpan _ _ _ _ _ = 0

||| A pitched matrix has a contiguous row per independent writer.
||| Only an input view may broadcast or transpose those coordinates.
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

||| The caller establishes exclusivity of every contiguous output.
export
data ArrayKernel = MkArrayKernel AffineBound ArrayAction

export
(.rows) : ArrayKernel -> AffineBound
(.rows) (MkArrayKernel rows _) = rows

export
(.action) : ArrayKernel -> ArrayAction
(.action) (MkArrayKernel _ action) = action

boundValue : (Nat -> Either String (Maybe Integer)) -> AffineBound -> Either String (Maybe Integer)
boundValue _ (BoundNat n) = Right (Just (cast n))
boundValue lookupArg (BoundArg slot) = lookupArg slot

-- A missing extent at planning time cannot establish a live domain.
-- At dispatch every referenced argument is required.
boundExtent : (Nat -> Either String (Maybe Integer)) -> String -> AffineBound -> Either String (Maybe Nat)
boundExtent lookupArg name b = do
  Just n <- boundValue lookupArg b | Nothing => Right Nothing
  if n < 0 then Left (name ++ " negative extent") else Right (Just (cast n))

-- Planning knows literal dimensions. Launch additionally supplies the
-- actual integer arguments and the byte budget at each storage port.
public export
data StoragePort = AtSlot Nat | ResultBuffers | ScratchBytes Nat

||| An ordered offset window covers exactly [low, high) entries.
||| An unordered gather observes both extrema but requires no ordering.
public export
record IndexBounds where
  constructor Observed
  low, high : Nat
  nondecreasing : Bool

public export
record DomainEnv where
  constructor Domains
  scalar : Nat -> Either String (Maybe Integer)
  requireBytes : StoragePort -> Nat -> Either String ()
  indexBounds : (slot, start, endExclusive : Nat) -> Either String (Maybe IndexBounds)

export
planning : DomainEnv
planning = Domains (const (Right Nothing)) (\_, _ => Right ()) (\_, _, _ => Right Nothing)

-- Metal's three-lane vector occupies four scalar slots. PTX accepts
-- scalar buffer elements only. Both layouts agree on scalar pitches.
export
deviceStride : Ty -> Nat
deviceStride (TVec n el) = (if n == 3 then 4 else n) * deviceStride el
deviceStride t = tyElemBytes t

export
checkSpan : DomainEnv -> StoragePort -> String -> Ty -> Nat -> Either String ()
checkSpan env port name ty count = do
  let bytes = count * deviceStride ty
  if bytes <= 0x7FFFFFFFFFFFFFFF
    then env.requireBytes port bytes
    else Left (name ++ " byte span exceeds signed i64 addressing")

-- A row of an ordinary chunk loop can read beyond its logical width.
-- Require those extra elements at the far corner independently of pitch.
checkMatrix : DomainEnv -> StoragePort -> String -> Ty -> Nat -> Nat ->
              AffineBound -> Maybe Integer -> Maybe Integer -> Nat -> Either String ()
checkMatrix env port name ty rows cols pitch dr dc extra = do
  Just stride <- boundValue env.scalar pitch | Nothing => Right ()
  when (stride < cast cols) (Left (name ++ " pitch smaller than row width"))
  -- A valid origin is nonnegative. At planning time the unshifted
  -- rectangle is a lower bound until both signed shifts are known.
  let offset : Integer = case (dr, dc) of
        (Just r, Just c) => r * stride + c
        _ => 0
  when (offset < 0) (Left (name ++ " negative origin"))
  -- A zero-area view may start one past its buffer, but cannot fabricate
  -- an out-of-bounds origin or dispense with its backing identity.
  checkSpan env port name ty (if rows == 0 || cols == 0 then cast offset
                             else extra + storageSpan rows cols (cast stride) 1 (cast offset))

-- Only the occupied lanes of the last tile contribute.
interleavedSpan : Nat -> Nat -> Nat -> Nat
interleavedSpan (S i) n b = storageSpan (S (natDiv i b)) n (n * b) b (natMod i b)
interleavedSpan Z _ _ = 0

export
checkDomain : DomainEnv -> StoragePort -> String -> Ty -> StorageDomain -> Either String ()
checkDomain env port name ty (Pitched rows cols pitch dr dc) = do
  Just m <- boundExtent env.scalar name rows | Nothing => Right ()
  Just n <- boundExtent env.scalar name cols | Nothing => Right ()
  checkMatrix env port name ty m n pitch !(boundValue env.scalar dr) !(boundValue env.scalar dc) 0
checkDomain env port name ty (Interleaved rows cols b) = do
  Just m <- boundExtent env.scalar name rows | Nothing => Right ()
  Just n <- boundExtent env.scalar name cols | Nothing => Right ()
  checkSpan env port name ty (interleavedSpan m n b)

-- Read the same row action the emitter consumes. A zero-length fold
-- still writes a seed for each row. Empty segments read only offsets.
export
checkStorage : DomainEnv -> ArrayKernel -> Either String ()
checkStorage env (MkArrayKernel rows action) = do
  let width = rowWidth action
  checkDomain env ResultBuffers "output" TF32 (rectangle rows width width)
  Just m <- boundExtent env.scalar "rows" rows | Nothing => Right ()
  case action of
    ScaleMap v _ _ => affine m v
    SumRows (ReadRows v) _ _ _ => affine m v
    SumRows (SegmentedRows offsets indices weights samples) _ _ _ => when (m > 0) $ do
      checkSpan env (AtSlot offsets) "offsets" i64 (S m)
      Just bounds <- env.indexBounds offsets 0 (S m) | Nothing => Right ()
      unless bounds.nondecreasing (Left "segment offsets must be nondecreasing")
      when (bounds.low < bounds.high) $ do
        checkSpan env (AtSlot indices) "indices" i64 bounds.high
        checkSpan env (AtSlot weights) "weights" TF32 bounds.high
        Just keys <- env.indexBounds indices bounds.low bounds.high | Nothing => Right ()
        checkSpan env (AtSlot samples) "samples" TF32 (S keys.high)
  where
    affine : Nat -> AffineRead -> Either String ()
    affine m v = do
      Just n <- boundExtent env.scalar "columns" v.cols | Nothing => Right ()
      checkSpan env (AtSlot v.inputSlot) "input" TF32 (storageSpan m n v.rowStride v.colStride v.offset)

node : FnGraph -> UOpId -> Either ContractionReject UOpNode
node fg u = maybe (Left (RejectMissingOperand ("v" ++ show u))) Right (lookupNode u fg.nodes)

region : FnGraph -> RegionId -> Either ContractionReject RegionNode
region fg r = maybe (Left RejectNoContractionNest) Right (lookupRegion r fg.regions)

||| Only a root parameter can name an invocation argument.
slotOf : FnGraph -> Ty -> OwnershipMode -> UOpId -> Either ContractionReject Nat
slotOf fg ty mode u = do
  root <- region fg fg.root
  let Just (slot, arg) = parameterAt root u | _ => Left (RejectMissingOperand "parameter")
  if argSpec arg == (ty, mode)
    then Right slot
    else Left (RejectMissingOperand ("root parameter " ++ show slot))

export
affineBound : FnGraph -> UOpId -> Either ContractionReject AffineBound
affineBound fg u = do
  let Just n = lookupNode u fg.nodes | Nothing => BoundArg <$> slotOf fg i64 Borrow u
  case (n.ty, n.instr, n.src) of
    (TInt W64 Signed, InstConst (CBits W64 Signed raw), []) =>
      let v = interpBits W64 Signed raw in
      if v >= 0 then Right (BoundNat (cast v)) else Left (RejectMissingOperand "nonnegative bound")
    _ => Left (RejectMissingOperand "constant or parameter i64 bound")

constant : FnGraph -> UOpId -> Either ContractionReject Nat
constant fg u = do
  BoundNat k <- affineBound fg u | _ => Left (RejectMissingOperand "fixed view stride or offset")
  Right k

export
floatOperand : (UOpId -> Either ContractionReject UOpNode) -> UOpId -> Either ContractionReject Bits64
floatOperand getNode u = do
  castNd <- getNode u
  let (TF32, InstCast CastNumNarrow, [src]) = (castNd.ty, castNd.instr, castNd.src)
        | _ => Left (RejectMissingOperand "narrowing to f32")
  raw <- getNode src
  let (TF64, InstConst (CF64 payload), []) = (raw.ty, raw.instr, raw.src)
        | _ => Left (RejectMissingOperand "binary64 literal")
  Right payload

binary : FnGraph -> Ty -> AluOp -> UOpId -> Either ContractionReject (UOpId, UOpId)
binary fg ty op u = do
  n <- node fg u
  case n.src of
    [x, y] => if n.ty == ty && n.instr == InstAlu op then Right (x, y)
                else Left (RejectMissingOperand "array expression")
    _ => Left (RejectMissingOperand "binary expression")

||| Parse the complete input map. Matching an axis somewhere inside the
||| address expression would also accept permutations and indirect loads.
inputMap : FnGraph -> UOpId -> UOpId -> UOpId -> Either ContractionReject (Nat, Nat, Nat)
inputMap fg i j addr = do
  let Nothing = rowPitch (flip lookupNode fg.nodes) i j addr
        | Just pitch => [| (,,) (pure 0) (constant fg pitch) (pure 1) |]
  (base, offset) <- binary fg i64 AluAdd addr
  (row, col) <- binary fg i64 AluAdd base
  (x, rs) <- binary fg i64 AluMul row
  (y, cs) <- binary fg i64 AluMul col
  if x == i && y == j
    then [| (,,) (constant fg offset) (constant fg rs) (constant fg cs) |]
    else Left (RejectMissingOperand "row and column induction variables")

data Iteration = FreeAxis | AddAxis Bits64 FoldPermission

record Counted where
  constructor MkCounted
  iteration : Iteration
  extent : UOpId
  iv : UOpId
  body : RegionNode

returned : FnGraph -> RegionNode -> Either ContractionReject UOpId
returned fg body = do
  t <- node fg body.term
  let (InstReturn, [v]) = (t.instr, t.src) | _ => Left (RejectUnsupportedEpilogue "expected return")
  Right v

unitExit : FnGraph -> RegionNode -> Either ContractionReject ()
unitExit fg body = do
  v <- returned fg body >>= node fg
  if v.instr == InstConst CUnit then Right () else Left (RejectUnsupportedEpilogue "live return value")

counted : FnGraph -> RegionNode -> UOpNode -> Either ContractionReject Counted
counted fg parent n = do
  (ext, bodyId, iteration) <- case (n.instr, n.ty, n.src) of
    (InstRange AxisGlobal b, TUnit, [e]) => Right (e, b, FreeAxis)
    (InstRange AxisLoop b, TUnit, [e]) => Right (e, b, FreeAxis)
    _ => do
      let Just red = viewReduction n | Nothing => Left RejectNoContractionNest
      let (AcAdd, TF32) = (red.combiner, red.accTy) | _ => Left RejectNoContractionNest
      bits <- floatOperand (node fg) red.seed
      Right (red.extent, red.bodyId, AddAxis bits red.permission)
  let kind = case iteration of FreeAxis => RgnRangeBody; AddAxis _ _ => RgnReduceBody
  body <- region fg bodyId
  let Just iv = singleInduction body | _ => Left RejectNoContractionNest
  if n.home == parent.rgnId && body.parent == Just parent.rgnId && body.kind == kind
     && null body.decls
    then Right (MkCounted iteration ext iv body)
    else Left RejectNoContractionNest

readAt : FnGraph -> Ty -> UOpId -> Either ContractionReject (Nat, UOpId)
readAt fg ty id = do
  ld <- node fg id
  let (InstLoad, [src, ix]) = (ld.instr, ld.src)
        | _ => Left (RejectMissingOperand "borrowed read")
  slot <- slotOf fg (TLArray 1 ty) Borrow src
  if ld.ty == ty then Right (slot, ix)
                 else Left (RejectMissingOperand "input element type")

affineRead : FnGraph -> UOpId -> Counted -> UOpId -> Either ContractionReject AffineRead
affineRead fg i col ld = do
  cols <- affineBound fg col.extent
  (input, ix) <- readAt fg TF32 ld
  (off, rs, cs) <- inputMap fg i col.iv ix
  Right (MkAffineRead cols input off rs cs)

-- Both offset loads, the count, both uses of the entry position and
-- the final gather belong to a single ordered read. Repeated sample
-- indices contribute once per entry, including across segment boundaries.
rowSource : FnGraph -> UOpId -> Counted -> List UOpId -> UOpId -> Either ContractionReject RowSource
rowSource fg i col before value = case (before, col.body.stmts) of
  ([], [ld]) =>
    if value == ld then ReadRows <$> affineRead fg i col ld
                   else Left (RejectUnsupportedEpilogue "expected direct row read")
  ([lo, hi], [idx, weight, sample]) => do
    (offsets, start) <- readAt fg i64 lo
    (other, stop) <- readAt fg i64 hi
    (row, step) <- binary fg i64 AluAdd stop
    one <- constant fg step
    (end, begin) <- binary fg i64 AluSub col.extent
    if offsets /= other || start /= i || row /= i || one /= 1 || begin /= lo || end /= hi
      then Left (RejectMissingOperand "consecutive segment offsets")
      else Right ()
    (indices, pos) <- readAt fg i64 idx
    (base, j) <- binary fg i64 AluAdd pos
    (weights, at) <- readAt fg TF32 weight
    (samples, key) <- readAt fg TF32 sample
    (x, w) <- binary fg TF32 AluFMul value
    if base == lo && j == col.iv && pos == at && key == idx && x == sample && w == weight
      then Right (SegmentedRows offsets indices weights samples)
      else Left (RejectMissingOperand "weighted gather at the segment position")
  _ => Left (RejectUnsupportedEpilogue "unaccounted reads in row reduction")

output : FnGraph -> UOpId -> Either ContractionReject (Nat, UOpId, UOpId)
output fg id = do
  st <- node fg id
  let (InstStore, TUnit, [dst, ix, val]) = (st.instr, st.ty, st.src)
        | _ => Left RejectNoOutputStore
  slot <- slotOf fg (TLArray 1 TF32) Unique dst
  Right (slot, ix, val)

scale : FnGraph -> UOpId -> UOpId -> Either ContractionReject Bits64
scale fg source scaled = do
  (v, coeff) <- binary fg TF32 AluFMul scaled
  if v == source then floatOperand (node fg) coeff
                 else Left (RejectUnsupportedEpilogue "unrelated scale operand")

||| Preserve both the value and the order of the stores. Unique arguments
||| require disjoint bindings, and the same destination cannot occur twice.
rowOutputs : FnGraph -> UOpId -> UOpId -> List UOpId -> Either ContractionReject SumOutput
rowOutputs fg i red [st] = do
  (slot, ix, val) <- output fg st
  if ix /= i then Left RejectNoOutputStore
    else if val == red then Right (SumOnly slot)
    else [| ScaledOnly (scale fg red val) (pure slot) |]
rowOutputs fg i red [raw, scaled] = do
  (first, ix, val) <- output fg raw
  (second, jx, result) <- output fg scaled
  bits <- scale fg red result
  if ix == i && jx == i && val == red && first /= second
    then Right (SumAndScaled first bits second)
    else Left (RejectUnsupportedEpilogue "expected distinct raw and scaled row outputs")
rowOutputs _ _ _ _ = Left (RejectUnsupportedEpilogue "unaccounted row statements")

||| A verified function anchors heap reads and effects in statement spines.
||| Consume the entire three-region spine, including all return values.
||| Any extra use or effect keeps the ordinary graph lowering.
extractArray : FnGraph -> Either ContractionReject ArrayKernel
extractArray fg = do
  root <- region fg fg.root
  unless (null root.decls) (Left RejectNoContractionNest)
  let [outer] = root.stmts | _ => Left RejectNoContractionNest
  row <- node fg outer >>= counted fg root
  let FreeAxis = row.iteration | _ => Left RejectNoContractionNest
  rows <- affineBound fg row.extent
  unitExit fg root
  unitExit fg row.body
  -- Only a ragged row reads its two bounds before entering the fold.
  let (first :: following) = row.body.stmts | _ => Left RejectNoContractionNest
  head <- node fg first
  (before, inner, rest) <- case head.instr of
    InstLoad => do
      let (hi :: axis :: stores) = following | _ => Left RejectNoContractionNest
      loop <- node fg axis
      Right ([first, hi], loop, stores)
    _ => Right ([], head, following)
  col <- counted fg row.body inner
  -- Only the map has a second free axis. A reduction writes its
  -- results after the last term, independently of the row length.
  action <- case col.iteration of
    FreeAxis => do
      let ([], [], [ld, st]) = (before, rest, col.body.stmts)
            | _ => Left (RejectUnsupportedEpilogue "unaccounted map statements")
      unitExit fg col.body
      src <- affineRead fg row.iv col ld
      (slot, ix, v) <- output fg st
      let Just width = rowPitch (flip lookupNode fg.nodes) row.iv col.iv ix
            | Nothing => Left RejectNoOutputStore
      stride <- affineBound fg width
      bits <- scale fg ld v
      if stride == src.cols
        then Right (ScaleMap src bits slot)
        else Left (RejectUnsupportedEpilogue "expected contiguous scaled map")
    AddAxis bits contract => do
      value <- returned fg col.body
      src <- rowSource fg row.iv col before value
      outputs <- rowOutputs fg row.iv inner.nodeId rest
      Right (SumRows src bits contract outputs)
  -- Shape verification establishes scope. Even an unreferenced read
  -- or effect outside the matched spines cannot disappear on emission.
  let consumed = [outer, root.term, row.body.term, col.body.term] ++ row.body.stmts ++ col.body.stmts
  case find (uncovered consumed) fg.nodes of
    Just n => Left (RejectUnsupportedEpilogue ("unaccounted " ++ opName n.op ++ " in array graph"))
    Nothing => Right (MkArrayKernel rows action)
  where
    uncovered : List UOpId -> UOpNode -> Bool
    uncovered ids n = case n.instr of
      InstConst _ => False
      InstAlu _ => False
      InstCast _ => False
      _ => not (elem n.nodeId ids)

||| Extents and leading dimensions come from the exact index expressions.
||| A scheduling estimate cannot name a scalar argument or an empty axis.
public export
record DenseBounds where
  constructor MkDenseBounds
  rows, cols, inner, lhsPitch : AffineBound
  rhs : RhsStorage AffineBound
  outPitch : AffineBound

||| Resolve exactly the operands used by this layout. A blocked RHS
||| carries its own width and has no leading-dimension expression.
export
productBounds : Applicative f => (UOpId -> f AffineBound) -> ContractionDesc -> f DenseBounds
productBounds bound d =
  let rhs = case d.rhsStorage of
              RhsStrided tr pitch => RhsStrided tr <$> bound pitch
              RhsBlockedN width => pure (RhsBlockedN width)
  in [| MkDenseBounds (bound d.mExtent) (bound d.nExtent) (bound d.kExtent)
                      (bound d.lhsStride) rhs (bound d.outStride) |]

directBounds : FnGraph -> ContractionDesc -> Either ContractionReject DenseBounds
directBounds fg vc = do
  let FormDenseSingle = vc.form
        | _ => Left (RejectUnsupportedEpilogue ("expected one dense product, got " ++ show vc.form))
  let Nothing = vc.rowOffSlot
        | Just slot => Left (RejectUnsupportedEpilogue ("row offset in argument " ++ show slot))
  productBounds (affineBound fg) vc

||| The result and the right-hand input need not have the same width.
||| Gate/up reads a second slice. A chunk fold writes one partial per
||| chunk to each of four separate buffers with four-byte elements.
public export
data ProductColumns
  = SameWidth
  | SecondSlice AffineBound
  | Partials AffineBound AffineBound ColumnRead (Maybe (Nat, Ty, ColumnRead))

-- Every output row stores even when K is zero. Inputs are live only
-- when both free axes run. A dynamic free axis can still make them empty.
export
checkProduct : DomainEnv -> ContractionDesc -> DenseBounds ->
               ProductColumns -> Either String ()
checkProduct env d b shape = do
  let arg = env.scalar
  Just (S i) <- boundExtent arg "rows" b.rows | _ => Right ()
  columns <- boundExtent arg "columns" b.cols
  (output, extra) <- the (Either String (Maybe Nat, Nat)) $ case shape of
    Partials count width read mask => do
      nc <- boundExtent arg "chunks" count
      cc <- boundValue arg width
      case (nc, cc, columns) of
        (Just c, Just w, Just n) => do
          Just pad <- pure (chunkPadding (cast c) w (cast n))
            | Nothing => Left "chunks must span the columns in signed i64"
          let padding : ColumnRead -> Nat
              padding LogicalColumns = 0
              padding WholeChunks = pad
          traverse_ (\(slot,t,r) => checkSpan env (AtSlot slot) "mask" t (n + padding r)) mask
          Right (nc, padding read)
        _ => Right (nc, 0)
    _ => Right (columns, 0)
  shift <- maybe (Right (Just 0)) arg d.rowOffSlot
  traverse_ (\outs => checkMatrix env ResultBuffers "output" d.outTy (S i) outs b.outPitch shift (Just 0) 0) output
  let Just (S j) = columns | _ => Right ()
  Just k <- boundExtent arg "reduction" b.inner | Nothing => Right ()
  checkMatrix env (AtSlot d.lhsSlot) "lhs" d.inputTy
              (S i) k b.lhsPitch shift (Just 0) 0
  cols <- case shape of
    SecondSlice offset => do
      Just off <- boundExtent arg "second slice" offset | Nothing => Right (S j)
      Right (off + S j)
    _ => Right (S j)
  let port = AtSlot d.rhsSlot
      reached : Nat
      reached = cols + extra
  case b.rhs of
    RhsStrided True pitch => checkMatrix env port "rhs" d.inputTy reached k pitch (Just 0) (Just 0) 0
    RhsStrided False pitch => checkMatrix env port "rhs" d.inputTy k cols pitch (Just 0) (Just 0) extra
    RhsBlockedN width => checkSpan env port "rhs" d.inputTy (interleavedSpan reached k width)

-- The region trees are disjoint. A rejected match retains its diagnostic
-- for specialized consumers while the graph remains available to others.
public export
data KernelForm
  = ArrayForm ArrayKernel
  | ProductForm ContractionDesc Bits32 (Either ContractionReject DenseBounds)
  | OtherForm ContractionReject

classify : FnGraph -> Either String KernelForm
classify fg = case extractArray fg of
  Right op => checkStorage planning op $> ArrayForm op
  Left _ => do
    let Right (vc, seed) = parseSeededContraction fg | Left err => Right (OtherForm err)
    let bounds = directBounds fg vc
    traverse_ (\b => checkProduct planning vc b SameWidth) bounds
    Right (ProductForm vc seed bounds)

-- Identify each product read and write by its real entry slot. The matcher
-- checks element types and auxiliary stores. Distinct slots may still name
-- the same backing, so binding must establish physical separation.
portModes : FnGraph -> KernelForm -> Bool
portModes fg (ProductForm d _ _) =
  let ps = fg.params
      mode : Nat -> Maybe OwnershipMode
      mode i = map snd (nthList i ps)
  in mode d.outBufSlot == Just Unique && mode d.lhsSlot == Just Borrow && mode d.rhsSlot == Just Borrow
portModes _ _ = True

kernel : FnGraph -> UIRModule
kernel fg = MkUIRModule fg.fnName [] [] [fg]

-- A generated product already has closed regions. Keep its exact range
-- sites on the checked graph. Only external graphs undergo array planning.
data Admission : HwTarget -> FnGraph -> Type where
  Planned : (0 plan : ArrayProgram UOp.ExtSym.noImports chip (DeviceGraph raw)) ->
            (0 exact : (arrayModule plan).fns = [entryGraph]) -> Admission chip entryGraph
  Declared : (0 ok : LinkedProof PhPostArrays UOp.ExtSym.noImports (kernel entryGraph)) ->
             UOpId -> UOpId -> DenseBounds -> Admission chip entryGraph

export
data VerifiedKernel : Type where
  Checked : (chip : HwTarget) -> (fg : FnGraph) -> Admission chip fg ->
            (form : KernelForm) -> (0 owned : portModes fg form = True) -> VerifiedKernel

export
kernelTarget : VerifiedKernel -> HwTarget
kernelTarget (Checked chip _ _ _ _) = chip

export
(.graph) : VerifiedKernel -> FnGraph
(.graph) (Checked _ fg _ _ _) = fg

export
kernelForm : VerifiedKernel -> KernelForm
kernelForm (Checked _ _ _ form _) = form

export productGrid : VerifiedKernel -> Maybe (UOpId, UOpId, DenseBounds)
productGrid (Checked _ _ (Declared _ y x b) _ _) = Just (y,x,b)
productGrid _ = Nothing

admit : (target : HwTarget) -> (entry : FnGraph) -> Admission target entry -> KernelForm -> Either String VerifiedKernel
admit target entry admission form = do
  -- The caller owns all backing storage. An entry can write through an
  -- exclusive view but cannot consume a managed value or return a buffer.
  unless (isFnGpuAdmissible entry && isGpuScalarTy entry.retTy && all external entry.params)
    (Left (entry.fnName ++ ": array kernel requires scalar values and caller-owned buffers"))
  let IsTrue owned = decideBool (portModes entry form)
        | IsFalse _ => Left (entry.fnName ++ ": product requires borrowed inputs and a unique output")
  Right (Checked target entry admission form owned)
  where
    external : (Ty, OwnershipMode) -> Bool
    external (t, Owned) = isGpuScalarTy t
    external _ = True

admitEntry : (target : HwTarget) -> (fg : FnGraph) ->
             ArrayProgram UOp.ExtSym.noImports target (DeviceGraph (kernel fg)) -> Either String VerifiedKernel
admitEntry target fg plan with ((arrayModule plan).fns) proof exact
 admitEntry target fg plan | [entry] = do
  unless (graphSignature entry == graphSignature fg)
    (Left (fg.fnName ++ ": planning changed the device entry signature"))
  admit target entry (Planned plan exact) !(classify entry)
 admitEntry target fg plan | _ = Left (fg.fnName ++ ": device entry must be closed after planning")

export
verifyKernel : HwTarget -> FnGraph -> Either String VerifiedKernel
verifyKernel target fg = do
  Right plan <- pure (prepareArrays target noImports (kernel fg))
    | Left err => Left (fg.fnName ++ ": " ++ show err)
  admitEntry target fg plan

export
verifySource : HwTarget -> KernelSource -> Either String VerifiedKernel
verifySource target src = do
  let fg = sourceGraph src
      Just claim = productClaim src | Nothing => verifyKernel target fg
  (d,seed,y,x) <- claim
  Right ok <- pure (checkLinked PhPostArrays noImports (kernel fg)) | Left e => Left (show e)
  row <- axis fg fg.root y d.mExtent
  _ <- axis fg row x d.nExtent
  Right bounds <- pure (directBounds fg d) | Left e => Left (show e)
  checkProduct planning d bounds SameWidth
  admit target fg (Declared ok y x bounds) (ProductForm d seed (Right bounds))
  where
    axis : FnGraph -> RegionId -> UOpId -> UOpId -> Either String RegionId
    axis fg home site bound = do
      Just n <- pure (lookupNode site fg.nodes) | Nothing => Left "missing product range"
      InstRange AxisGlobal r <- pure n.instr | _ => Left "invalid product range"
      unless (n.home == home && n.src == [bound]) (Left "product range binding mismatch")
      pure r
