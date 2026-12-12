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
import UOp.Schedule.Spec
import UOp.Typed
import UOp.Types

%default total

||| Array entry points are closed over their arguments. Separate this
||| boundary from verification of whole programs with linked calls.
export
data VerifiedKernel : Type where
  MkVerifiedKernel : FnGraph -> VerifiedKernel

export
(.graph) : VerifiedKernel -> FnGraph
(.graph) (MkVerifiedKernel fg) = fg

export
verifyKernel : FnGraph -> Either String VerifiedKernel
verifyKernel fg = case verifyFn PhPostArrays emptyTypeEnv [] fg of
  Left err => Left (show err)
  Right _ => Right (MkVerifiedKernel fg)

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
  | SumRows RowSource Bits64 FpContract SumOutput

||| The caller establishes exclusivity of every contiguous output.
public export
record ArrayKernel where
  constructor MkArrayKernel
  rows : AffineBound
  action : ArrayAction

i64 : Ty
i64 = TInt W64 Signed

node : FnGraph -> UOpId -> Either ContractionReject UOpNode
node fg u = maybe (Left (RejectMissingOperand ("v" ++ show u))) Right (lookupNode u fg.nodes)

region : FnGraph -> RegionId -> Either ContractionReject RegionNode
region fg r = maybe (Left RejectNoContractionNest) Right (lookupRegion r fg.regions)

||| Only a root parameter can name an invocation argument. An induction
||| variable has the same instruction but a different binder.
slotOf : FnGraph -> Ty -> OwnershipMode -> UOpNode -> Either ContractionReject Nat
slotOf fg ty mode n = do
  let InstParam slot usage = n.instr | _ => Left (RejectMissingOperand "parameter")
  root <- region fg fg.root
  if n.home == fg.root && n.ty == ty && usage == mode
     && nthList slot root.params == Just n.nodeId && nthList slot fg.params == Just (ty, mode)
    then Right slot
    else Left (RejectMissingOperand ("root parameter " ++ show slot))

export
affineBound : FnGraph -> UOpId -> Either ContractionReject AffineBound
affineBound fg u = do
  n <- node fg u
  case (n.ty, n.instr, n.src) of
    (TInt W64 Signed, InstConst (CBits W64 Signed raw), []) =>
      let v = interpBits W64 Signed raw in
      if v >= 0 then Right (BoundNat (cast v)) else Left (RejectMissingOperand "nonnegative bound")
    (_, InstParam _ _, []) => BoundArg <$> slotOf fg i64 Borrow n
    _ => Left (RejectMissingOperand "constant or parameter i64 bound")

constant : FnGraph -> UOpId -> Either ContractionReject Nat
constant fg u = do
  BoundNat k <- affineBound fg u | _ => Left (RejectMissingOperand "fixed view stride or offset")
  Right k

floatOperand : FnGraph -> UOpId -> Either ContractionReject Bits64
floatOperand fg u = do
  castNd <- node fg u
  let (TF32, InstCast CastNumNarrow, [src]) = (castNd.ty, castNd.instr, castNd.src)
        | _ => Left (RejectMissingOperand "narrowing to f32")
  raw <- node fg src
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
  (base, offset) <- binary fg i64 AluAdd addr
  (row, col) <- binary fg i64 AluAdd base
  (x, rs) <- binary fg i64 AluMul row
  (y, cs) <- binary fg i64 AluMul col
  if x == i && y == j
    then [| (,,) (constant fg offset) (constant fg rs) (constant fg cs) |]
    else Left (RejectMissingOperand "row and column induction variables")

data Iteration = FreeAxis | AddAxis Bits64 FpContract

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
    (InstReduce AcAdd b, TF32, [e, seed]) => do
      bits <- floatOperand fg seed
      Right (e, b, AddAxis bits (parseFpContract n.flags))
    _ => Left RejectNoContractionNest
  let kind = case iteration of FreeAxis => RgnRangeBody; AddAxis _ _ => RgnReduceBody
  body <- region fg bodyId
  let [iv] = body.params | _ => Left RejectNoContractionNest
  p <- node fg iv
  if n.home == parent.rgnId && body.parent == Just parent.rgnId && body.kind == kind
     && p.ty == i64 && p.instr == InstParam 0 Borrow && p.home == bodyId
    then Right (MkCounted iteration ext iv body)
    else Left RejectNoContractionNest

readAt : FnGraph -> Ty -> UOpId -> Either ContractionReject (Nat, UOpId)
readAt fg ty id = do
  ld <- node fg id
  let (InstLoad LoadBorrow, [src, ix]) = (ld.instr, ld.src)
        | _ => Left (RejectMissingOperand "borrowed read")
  slot <- node fg src >>= slotOf fg (TLArray 1 ty) Borrow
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
  let (InstStore StoreRaw, TUnit, [dst, ix, val]) = (st.instr, st.ty, st.src)
        | _ => Left RejectNoOutputStore
  slot <- node fg dst >>= slotOf fg (TLArray 1 TF32) Unique
  Right (slot, ix, val)

scale : FnGraph -> UOpId -> UOpId -> Either ContractionReject Bits64
scale fg source scaled = do
  (v, coeff) <- binary fg TF32 AluFMul scaled
  if v == source then floatOperand fg coeff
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
export
parseArrayKernel : VerifiedKernel -> Either ContractionReject ArrayKernel
parseArrayKernel (MkVerifiedKernel fg) = do
  let [_, _, _] = fg.regions | _ => Left RejectNoContractionNest
  root <- region fg fg.root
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
    InstLoad LoadBorrow => do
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
      (base, j) <- binary fg i64 AluAdd ix
      (i, width) <- binary fg i64 AluMul base
      stride <- affineBound fg width
      bits <- scale fg ld v
      if i == row.iv && j == col.iv && stride == src.cols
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
      InstParam _ _ => False
      InstAlu _ => False
      InstCast _ => False
      _ => not (elem n.nodeId ids)
