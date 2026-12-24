-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Physical kernel bindings, aligned backing slices, step-by-step checked i64
||| intervals, and checked CPU row schedules over borrowed storage.
module UOp.Schedule.Physical

import Array.Core
import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.So
import Data.SortedMap as SM
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.InlineUtil
import UOp.Schedule.Contraction
import UOp.Schedule.Legality
import UOp.Schedule.Search
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types

%default total

public export
data ParamAccess = ParamReadOnly | ParamReadWrite

public export
Eq ParamAccess where
  ParamReadOnly  == ParamReadOnly  = True
  ParamReadWrite == ParamReadWrite = True
  _              == _              = False

public export
Show ParamAccess where
  show ParamReadOnly  = "read_only"
  show ParamReadWrite = "read_write"

public export
record KernelParam where
  constructor MkKernelParam
  name    : String
  ty      : Ty
  access  : ParamAccess
  passing : OwnershipMode

public export
isOutputParam : KernelParam -> Bool
isOutputParam p = p.access == ParamReadWrite

public export
isArrayTy : Ty -> Bool
isArrayTy (TArray _ _)  = True
isArrayTy (TLArray _ _) = True
isArrayTy _             = False

public export
arrayElemTy : Ty -> Ty
arrayElemTy (TArray _ el)  = el
arrayElemTy (TLArray _ el) = el
arrayElemTy t              = t

public export
record OutputWrites where
  constructor Writes
  slot    : Nat
  element : Ty
  common  : Maybe UOpId

export
kernelBindings : FnGraph -> SM.SortedMap UOpId (RegionId, Nat, BlockArg) -> (UOpId -> Bool) ->
                 Maybe (List KernelParam, SM.SortedMap Nat OutputWrites)
kernelBindings fg args scratch = do
  written <- collect SM.empty fg.nodes
  pure (params 0 written fg.params, written)
  where
    collect : SM.SortedMap Nat OutputWrites -> List UOpNode -> Maybe (SM.SortedMap Nat OutputWrites)
    collect acc [] = Just acc
    collect acc (n :: ns) = case n.instr of
      InstStore => do
        [buf, ix, _] <- pure n.src | _ => Nothing
        if scratch buf then collect acc ns else do
          (home, slot, arg) <- SM.lookup buf args
          guard (home == fg.root && arg.argMode == Unique)
          let site = case SM.lookup slot acc of
                Nothing => Writes slot (arrayElemTy arg.argTy) (Just ix)
                Just w  => if w.common == Just ix then w else { common := Nothing } w
          collect (SM.insert slot site acc) ns
      _ => collect acc ns

    params : Nat -> SM.SortedMap Nat OutputWrites -> List (Ty, OwnershipMode) -> List KernelParam
    params _ _ [] = []
    params i written ((t, mode) :: rest) =
      let access = if isJust (SM.lookup i written) then ParamReadWrite else ParamReadOnly
      in MkKernelParam ("p" ++ show i) t access mode :: params (S i) written rest

-- Step-by-step checked signed 64-bit interval arithmetic (catches intermediate
-- overflow BEFORE cancellation such as 4*2^62 + 4*(-2^62) = 0).

public export
i64Min : Integer
i64Min = -9223372036854775808

public export
i64Max : Integer
i64Max = 9223372036854775807

public export
checkedI64Range : (Integer, Integer) -> Either String (Integer, Integer)
checkedI64Range (lo, hi) =
  if lo >= i64Min && hi <= i64Max then Right (lo, hi)
  else Left "GPU coordinate arithmetic overflows signed i64"

public export
euclidDivPos : Integer -> Integer -> Integer
euclidDivPos a d =
  if a >= 0 then a `div` d
  else let aa = negate a
           q = aa `div` d
           r = aa `mod` d
       in if r == 0 then negate q else negate (q + 1)

public export
i64RangeAdd : (Integer, Integer) -> (Integer, Integer) -> Either String (Integer, Integer)
i64RangeAdd (a0, a1) (b0, b1) = checkedI64Range (a0 + b0, a1 + b1)

public export
i64RangeSub : (Integer, Integer) -> (Integer, Integer) -> Either String (Integer, Integer)
i64RangeSub (a0, a1) (b0, b1) = checkedI64Range (a0 - b1, a1 - b0)

public export
i64RangeMul : (Integer, Integer) -> (Integer, Integer) -> Either String (Integer, Integer)
i64RangeMul (a0, a1) (b0, b1) =
  let p0 = a0 * b0; p1 = a0 * b1; p2 = a1 * b0; p3 = a1 * b1
  in checkedI64Range (min (min p0 p1) (min p2 p3), max (max p0 p1) (max p2 p3))

public export
i64RangeSum : List (Integer, Integer) -> Either String (Integer, Integer)
i64RangeSum = foldlM i64RangeAdd (0, 0)

-- Backing slices with power-of-2 alignment and byte-interval disjointness.

isPow2Nat : Nat -> Bool
isPow2Nat Z = False
isPow2Nat n = let u : Bits64 = cast n in (u .&. (u - 1)) == 0

||| Physical launch argument. `SliceArg` carries explicit byte offset, slice
||| length, total backing size, and power-of-two alignment so disjoint slices of
||| one pooled allocation pass while overlapping writable slices are refused.
public export
data LaunchArg : Type where
  IntArg    : Width -> Signedness -> Integer -> LaunchArg
  ScalarArg : Ty -> LaunchArg
  BufferArg : (allocation : Nat) -> ParamAccess -> Ty -> (bytes : Nat) -> LaunchArg
  SliceArg  : (allocation, baseOffset, byteLength, allocBytes, alignBytes : Nat) ->
              ParamAccess -> Ty -> LaunchArg
  IndexArg  : (width : Width) -> {auto 0 supported : (width == W32 || width == W64) = True} ->
              (allocation : Nat) -> Vector len Nat -> LaunchArg

record SliceDesc where
  constructor MkSliceDesc
  allocKey   : Nat
  baseOff    : Nat
  byteLen    : Nat
  allocBytes : Nat
  alignBytes : Nat
  access     : ParamAccess
  ty         : Ty

bufferLayout : LaunchArg -> Maybe SliceDesc
bufferLayout (BufferArg key access t bytes) =
  Just (MkSliceDesc key 0 bytes bytes (max 1 (deviceStride (arrayElemTy t))) access t)
bufferLayout (SliceArg key off len bytes align access t) =
  Just (MkSliceDesc key off len bytes align access t)
bufferLayout (IndexArg w key xs) =
  let [<len] = shape xs
      t = TInt w Signed
      stride = deviceStride t
  in Just (MkSliceDesc key 0 (stride * len) (stride * len) stride ParamReadOnly (TLArray 1 t))
bufferLayout _ = Nothing

observe : Width -> Vector size Nat -> Nat -> Nat -> Either String IndexBounds
observe w xs start endExclusive = do
  let [<len] = shape xs
  Left present <- pure (choose (start < endExclusive)) | _ => Left "empty index window"
  Left fits <- pure (choose (endExclusive < S len)) | _ => Left "outside index backing"
  let 0 lo = ltOpReflectsLT start endExclusive present
      0 hi = fromLteSucc (ltOpReflectsLT endExclusive (S len) fits)
      first = index1 xs (natToFinLT start {prf = transitive lo hi})
      0 stop = trans (plusCommutative (S start) (minus endExclusive (S start)))
                     (plusMinusLte (S start) endExclusive lo)
      bounds = loop xs (S start) (minus endExclusive (S start))
                    (replace {p = \m => LTE m len} (sym stop) hi) (Observed first first True)
  let maximum = cast {to = Integer} bounds.high
  if interpBits w Signed maximum == maximum then Right bounds else Left "index exceeds signed storage width"
  where
    loop : Vector dim Nat -> (i, left : Nat) -> (0 fits : LTE (i + left) dim) -> IndexBounds -> IndexBounds
    loop _ _ Z _ b = b
    loop v i (S left) fits b =
      let 0 next = replace {p = \m => LTE m dim} (sym (plusSuccRightSucc i left)) fits
          0 inside : LT i dim
          inside = transitive (lteAddRight (S i)) next
          x = index1 v (natToFinLT i {prf = inside})
      in loop v (S i) left next (Observed (min b.low x) (max b.high x) (b.nondecreasing && x >= b.high))

record BackingEntry where
  constructor MkBackingEntry
  allocBytes : Nat
  slices     : List (OwnershipMode, Ty, Nat, Nat)
  indexed    : Bool

Backings : Type
Backings = SM.SortedMap Nat BackingEntry

intervalsOverlap : (Nat, Nat) -> (Nat, Nat) -> Bool
intervalsOverlap (a0, a1) (b0, b1) = a0 < b1 && b0 < a1

||| Validate actual launch arguments (types, alignment, slice bounds, interval
||| aliasing, and index snapshots) in O(P log P) using indexed slot lookup.
export
bindArguments : List KernelParam -> List LaunchArg -> Either String DomainEnv
bindArguments ps args = do
  _ <- validate SM.empty ps args
  let argMap = buildMap 0 args SM.empty
  pure (Domains (scalar argMap) (require argMap) (indices argMap))
  where
    buildMap : Nat -> List LaunchArg -> SM.SortedMap Nat LaunchArg -> SM.SortedMap Nat LaunchArg
    buildMap _ [] m = m
    buildMap i (a :: rest) m = buildMap (S i) rest (SM.insert i a m)

    compatibleTy : LaunchArg -> Ty -> Ty -> Bool
    compatibleTy (IndexArg w _ _) pTy _ =
      pTy == TLArray 1 (TInt w Signed) || pTy == TArray 1 (TInt w Signed)
    compatibleTy _ pTy bTy = pTy == bTy

    validate : Backings -> List KernelParam -> List LaunchArg -> Either String Backings
    validate seen [] [] = Right seen
    validate seen (p :: rest) (a :: more) = do
      let mismatch = "incorrect launch argument " ++ p.name
      case a of
        IntArg w s i => do
          unless (p.ty == TInt w s && interpBits w s i == i) (Left mismatch)
          validate seen rest more
        ScalarArg t => case t of
          TInt _ _ => Left mismatch
          _ => if t == p.ty && isGpuScalarTy t then validate seen rest more else Left mismatch
        _ => do
          Just sd <- pure (bufferLayout a) | Nothing => Left mismatch
          let elemAlign = max 1 (deviceStride (arrayElemTy p.ty))
          unless (isArrayTy p.ty && compatibleTy a p.ty sd.ty && p.access == sd.access) (Left mismatch)
          unless (isPow2Nat sd.alignBytes && sd.alignBytes >= elemAlign && natMod sd.baseOff sd.alignBytes == 0)
                 (Left ("misaligned backing slice for " ++ p.name))
          unless (sd.baseOff + sd.byteLen <= sd.allocBytes && sd.allocBytes <= 0x7FFFFFFFFFFFFFFF)
                 (Left ("backing slice out of bounds for " ++ p.name))
          let lo = sd.baseOff
              hi = sd.baseOff + sd.byteLen
              entry0 = fromMaybe (MkBackingEntry sd.allocBytes [] False) (SM.lookup sd.allocKey seen)
          when (entry0.allocBytes /= sd.allocBytes) (Left ("conflicting backing size for " ++ p.name))
          let conflict = any (\(m, t, s0, s1) =>
                intervalsOverlap (lo, hi) (s0, s1)
                && (p.passing /= Borrow || m /= Borrow || arrayElemTy t /= arrayElemTy p.ty)) entry0.slices
          when conflict (Left ("overlapping or conflicting backing slice for " ++ p.name))
          let snapshot = case a of IndexArg {} => True; _ => False
          when (snapshot && entry0.indexed) (Left "ambiguous duplicate index snapshots")
          let entry1 = MkBackingEntry entry0.allocBytes ((p.passing, p.ty, lo, hi) :: entry0.slices) (snapshot || entry0.indexed)
          validate (SM.insert sd.allocKey entry1 seen) rest more
    validate _ _ _ = Left "incorrect binding count"

    scalar : SM.SortedMap Nat LaunchArg -> Nat -> Either String (Maybe Integer)
    scalar m slot = case SM.lookup slot m of
      Just (IntArg _ _ i) => Right (Just i)
      _ => Left ("missing integer argument " ++ show slot)

    require : SM.SortedMap Nat LaunchArg -> StoragePort -> Nat -> Either String ()
    require _ (ScratchBytes bytes) need = unless (need <= bytes) (Left "GPU scratch buffer too small")
    require m (AtSlot slot) need = case SM.lookup slot m >>= bufferLayout of
      Just sd => unless (need <= sd.byteLen) (Left ("buffer too small at slot " ++ show slot))
      Nothing => Left ("missing buffer " ++ show slot)
    require _ ResultBuffers need =
      traverse_ (\case BufferArg _ ParamReadWrite _ b   => unless (need <= b) (Left "output buffer too small")
                       SliceArg _ _ b _ _ ParamReadWrite _ => unless (need <= b) (Left "output buffer too small")
                       _ => Right ()) args

    indices : SM.SortedMap Nat LaunchArg -> Nat -> Nat -> Nat -> Either String (Maybe IndexBounds)
    indices m slot start endExclusive = case SM.lookup slot m of
      Just (IndexArg w _ xs) => Just <$> observe w xs start endExclusive
      _ => Left ("missing index snapshot at slot " ++ show slot)

||| Row separation forbids broadcast destinations (`pitch == 0` refused).
public export
separateRows : AffineBound -> AffineBound -> Bool
separateRows (BoundNat width) (BoundNat pitch) = pitch > 0 && width <= pitch
separateRows (BoundArg width) (BoundArg pitch) = width == pitch
separateRows _ _ = False

public export
record RowPartition where
  constructor PartitionRows
  rows, cols, pitch : AffineBound
  0 disjoint : separateRows cols pitch = True

export
rowPartition : AffineBound -> AffineBound -> AffineBound -> Either String RowPartition
rowPartition m n pitch = case decideBool (separateRows n pitch) of
  IsTrue prf => Right (PartitionRows m n pitch prf)
  IsFalse _  => Left "output pitch must be positive and provably span a complete row"

public export
data ShortFloat = Binary16 | BFloat16

public export
data CpuInput = ReadF32 | Widen ShortFloat | RoundBF16ViaF16

public export
data CpuResult = WriteF32 | Narrow ShortFloat

public export
record CpuDot (0 cpu : CpuProfileId) where
  constructor MkCpuDot
  desc          : ContractionDesc
  decision      : ValidCpuSchedule cpu desc
  input         : CpuInput
  result        : CpuResult
  seedBits      : Bits32
  inner, lhsPitch, rhsPitch : AffineBound
  rhsTransposed : Bool

public export
data RowWork : (0 cpu : CpuProfileId) -> Type where
  OrderedDot   : CpuDot cpu -> RowWork cpu
  OrderedArray : ArrayAction -> RowWork cpu

public export
record CpuKernel (0 cpu : CpuProfileId) where
  constructor ScopedRows
  slots     : List KernelParam
  partition : RowPartition
  work      : RowWork cpu

conversions : ContractionDesc -> Either String (CpuInput, CpuResult)
conversions vc = do
  let TF32 = vc.accTy | _ => Left "CPU register tiles require F32 accumulation"
  src <- case (vc.inputTy, vc.inputRounding) of
    (TF32, InputExact)   => Right ReadF32
    (TF16, InputExact)   => Right (Widen Binary16)
    (TBF16, InputExact)  => Right (Widen BFloat16)
    (TBF16, InputViaF16) => Right RoundBF16ViaF16
    _ => Left "CPU register tiles require F32 operands or explicit F16/BF16 widening"
  dst <- case vc.outTy of
    TF32  => Right WriteF32
    TF16  => Right (Narrow Binary16)
    TBF16 => Right (Narrow BFloat16)
    _     => Left "CPU register tiles require F32 result or F16/BF16 narrowing"
  Right (src, dst)

export
bindRows : VerifiedKernel -> List LaunchArg -> Either String (List KernelParam, DomainEnv)
bindRows kernel args = do
  let fg = kernel.graph
  Just (slots, _) <- pure (kernelBindings fg (indexArgs fg.regions) (const False))
    | Nothing => Left "row output requires a unique buffer"
  env <- bindArguments slots args
  case kernelForm kernel of
    ArrayForm op => checkStorage env op
    ProductForm vc _ (Right shape) => case shape.rhs of
      RhsStrided {} => checkProduct env vc shape SameWidth
      RhsBlockedN _ => Left (show (RejectUnsupportedEpilogue "blocked RHS requires tiled addressing"))
    ProductForm _ _ (Left err) => Left (show err)
    OtherForm err => Left (show err)
  pure (slots, env)

||| Check supplied storage and plan a strict CPU row kernel tied to an admitted CPU profile.
export
planCpuKernel : (cpu : CpuProfileId) -> (kernel : VerifiedKernel) -> List LaunchArg ->
                Either String (CpuKernel cpu)
planCpuKernel cpu kernel args = do
  when (hwTargetId (kernelTarget kernel) /= cpuConcreteTarget cpu)
       (Left "CPU kernel target does not match requested CPU profile")
  (slots, _) <- bindRows kernel args
  traverse_ cpuSlot slots
  case kernelForm kernel of
    ArrayForm op => do
      let width = rowWidth op.action
      part <- rowPartition op.rows width width
      Right (ScopedRows slots part (OrderedArray op.action))
    ProductForm vc seed (Right shape) => do
      let RhsStrided tr pitch = shape.rhs | _ => Left "CPU tiles require a strided RHS"
      (src, dst) <- conversions vc
      part <- rowPartition shape.rows shape.cols shape.outPitch
      let (tm, tn) = defaultCpuTile cpu vc
      Right dec <- pure (checkCpuSchedule cpu vc tm tn) | Left err => Left (show err)
      Right (ScopedRows slots part (OrderedDot (MkCpuDot vc dec src dst seed shape.inner shape.lhsPitch pitch tr)))
    ProductForm _ _ (Left err) => Left (show err)
    OtherForm err => Left (show err)
  where
    cpuSlot : KernelParam -> Either String ()
    cpuSlot p = case (p.ty, p.passing) of
      (TLArray 1 _, Borrow)       => Right ()
      (TArray 1 _, Borrow)        => Right ()
      (TLArray 1 _, Unique)       => Right ()
      (TInt W64 Signed, Borrow)   => Right ()
      _ => Left ("CPU kernel expects a flat view or signed i64 bound at " ++ p.name)
