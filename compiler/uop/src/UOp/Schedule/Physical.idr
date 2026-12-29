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
import UOp.Schedule.Contraction
import UOp.Schedule.Legality
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types

%default total

public export
data ParamAccess = ParamReadOnly | ParamWriteOnly | ParamReadWrite

public export
Eq ParamAccess where
  ParamReadOnly  == ParamReadOnly  = True
  ParamWriteOnly == ParamWriteOnly = True
  ParamReadWrite == ParamReadWrite = True
  _              == _              = False

public export
Show ParamAccess where
  show ParamReadOnly  = "read_only"
  show ParamWriteOnly = "write_only"
  show ParamReadWrite = "read_write"

||| Capability subtyping: a write-only kernel accepts either write-only or
||| read-write storage, whereas an RMW kernel rejects write-only storage.
public export
accessPermits : (required, supplied : ParamAccess) -> Bool
accessPermits ParamReadOnly  ParamReadOnly  = True
accessPermits ParamWriteOnly ParamWriteOnly = True
accessPermits ParamWriteOnly ParamReadWrite = True
accessPermits ParamReadWrite ParamReadWrite = True
accessPermits _              _              = False

public export
record KernelParam where
  constructor MkKernelParam
  name    : String
  ty      : Ty
  access  : ParamAccess
  passing : OwnershipMode

public export
isOutputParam : KernelParam -> Bool
isOutputParam p = p.access /= ParamReadOnly

public export
arrayElemTy : Ty -> Ty
arrayElemTy (TArray _ el) = el; arrayElemTy (TLArray _ el) = el; arrayElemTy t = t

public export
isArrayTy : Ty -> Bool
isArrayTy (TArray _ _) = True; isArrayTy (TLArray _ _) = True; isArrayTy _ = False

public export
record OutputWrites where
  constructor Writes
  slot    : Nat
  element : Ty
  common  : Maybe UOpId

-- Resolve root-level `BlockArg` slots directly without rebuilding a full
-- `indexArgs` map over all regions. Derive 3-state `ParamAccess` from real
-- `InstLoad`/`InstStore`/`InstExchange`/`InstArrayIndex` uses (following views).
export
kernelBindings : FnGraph -> (UOpId -> Bool) ->
                 Maybe (List KernelParam, SM.SortedMap Nat OutputWrites)
kernelBindings fg scratch = do
  rootArgs <- fg.rootArgs
  let rootSlots = foldl (\m, (i, a) => SM.insert a.argId (i, a) m) SM.empty (zip [0..length rootArgs] rootArgs)
      viewBase  = foldl (\m, n => case (n.instr, n.src) of
                          (InstArrayView _, b :: _) => SM.insert n.nodeId b m
                          _                         => m) SM.empty fg.nodes
      rootOf : List UOpNode -> UOpId -> UOpId
      rootOf []        u = u
      rootOf (_ :: rs) u = maybe u (rootOf rs) (SM.lookup u viewBase)
      markRead : SM.SortedMap Nat () -> UOpId -> SM.SortedMap Nat ()
      markRead rds buf =
        let base = rootOf fg.nodes buf
        in if scratch base then rds
           else maybe rds (\(slot, _) => SM.insert slot () rds) (SM.lookup base rootSlots)
  (written, readSet) <- collect rootSlots rootOf markRead SM.empty SM.empty fg.nodes
  pure (params 0 written readSet rootArgs, written)
  where
    collect : SM.SortedMap UOpId (Nat, BlockArg) -> (List UOpNode -> UOpId -> UOpId) ->
              (SM.SortedMap Nat () -> UOpId -> SM.SortedMap Nat ()) ->
              SM.SortedMap Nat OutputWrites -> SM.SortedMap Nat () -> List UOpNode ->
              Maybe (SM.SortedMap Nat OutputWrites, SM.SortedMap Nat ())
    collect _ _ _ acc rds [] = Just (acc, rds)
    collect rootSlots rootOf markRead acc rds (n :: ns) = case n.instr of
      InstStore => do
        [buf, ix, _] <- pure n.src | _ => Nothing
        let base = rootOf fg.nodes buf
        if scratch base then collect rootSlots rootOf markRead acc rds ns else do
          (slot, arg) <- SM.lookup base rootSlots
          guard (arg.argMode == Unique)
          let next = case SM.lookup slot acc of
                Nothing => SM.insert slot (Writes slot (arrayElemTy arg.argTy) (Just ix)) acc
                Just w => if maybe False (/= ix) w.common
                            then SM.insert slot ({ common := Nothing } w) acc else acc
          collect rootSlots rootOf markRead next rds ns
      InstExchange _ _ => do
        buf :: ix :: _ <- pure n.src | _ => Nothing
        let base = rootOf fg.nodes buf
        if scratch base then collect rootSlots rootOf markRead acc rds ns else do
          (slot, arg) <- SM.lookup base rootSlots
          guard (arg.argMode == Unique)
          let next = case SM.lookup slot acc of
                Nothing => SM.insert slot (Writes slot (arrayElemTy arg.argTy) (Just ix)) acc
                Just w => if maybe False (/= ix) w.common
                            then SM.insert slot ({ common := Nothing } w) acc else acc
          collect rootSlots rootOf markRead next (markRead rds base) ns
      InstLoad => case n.src of
        buf :: _ => collect rootSlots rootOf markRead acc (markRead rds buf) ns
        _        => collect rootSlots rootOf markRead acc rds ns
      InstArrayIndex => case n.src of
        buf :: _ => collect rootSlots rootOf markRead acc (markRead rds buf) ns
        _        => collect rootSlots rootOf markRead acc rds ns
      _ => collect rootSlots rootOf markRead acc rds ns

    params : Nat -> SM.SortedMap Nat OutputWrites -> SM.SortedMap Nat () -> List BlockArg -> List KernelParam
    params _ _ _ [] = []
    params i written readSet (a :: rest) =
      let access = case (isJust (SM.lookup i written), isJust (SM.lookup i readSet)) of
            (True,  True)  => ParamReadWrite
            (True,  False) => ParamWriteOnly
            (False, _)     => ParamReadOnly
      in MkKernelParam ("p" ++ show i) a.argTy access a.argMode :: params (S i) written readSet rest

-- Step-by-step checked signed 64-bit interval arithmetic (catches intermediate
-- overflow BEFORE cancellation such as 4*2^62 + 4*(-2^62) = 0).

public export
checkedI64Range : (Integer, Integer) -> Either StorageFault (Integer, Integer)
checkedI64Range (lo, hi) =
  if lo >= -9223372036854775808 && hi <= 9223372036854775807 then Right (lo, hi)
  else Left CoordOverflow

public export
euclidDivPos : Integer -> Integer -> Integer
euclidDivPos a d =
  if a >= 0 then a `div` d
  else let aa = negate a
           q = aa `div` d
           r = aa `mod` d
       in if r == 0 then negate q else negate (q + 1)

public export
i64RangeAdd : (Integer, Integer) -> (Integer, Integer) -> Either StorageFault (Integer, Integer)
i64RangeAdd (a0, a1) (b0, b1) = checkedI64Range (a0 + b0, a1 + b1)

public export
i64RangeSub : (Integer, Integer) -> (Integer, Integer) -> Either StorageFault (Integer, Integer)
i64RangeSub (a0, a1) (b0, b1) = checkedI64Range (a0 - b1, a1 - b0)

public export
i64RangeMul : (Integer, Integer) -> (Integer, Integer) -> Either StorageFault (Integer, Integer)
i64RangeMul (a0, a1) (b0, b1) =
  let p0 = a0 * b0; p1 = a0 * b1; p2 = a1 * b0; p3 = a1 * b1
  in checkedI64Range (min (min p0 p1) (min p2 p3), max (max p0 p1) (max p2 p3))

public export
i64RangeSum : List (Integer, Integer) -> Either StorageFault (Integer, Integer)
i64RangeSum = foldlM i64RangeAdd (0, 0)

-- Backing slices with power-of-2 alignment and byte-interval disjointness.

isPow2Nat : Nat -> Bool
isPow2Nat Z = False
isPow2Nat n = let u : Integer = cast n in (u .&. (u - 1)) == 0

||| A whole buffer promises natural element alignment. A slice names the
||| allocation's alignment separately from its byte offset and byte extent.
public export
data LaunchArg : Type where
  IntArg    : Width -> Signedness -> Integer -> LaunchArg
  ScalarArg : Ty -> LaunchArg
  BufferArg : (allocation : Nat) -> ParamAccess -> Ty -> (bytes : Nat) -> LaunchArg
  SliceArg  : (allocation, baseOffset, byteLength, allocBytes, alignBytes : Nat) ->
              ParamAccess -> Ty -> LaunchArg
  IndexArg  : (width : Width) -> {auto 0 supported : (width == W32 || width == W64) = True} ->
              (allocation : Nat) -> Vector len Nat -> LaunchArg

-- A footprint needs the admitted byte count, not a second rendering of
-- the original argument. Only an index snapshot can answer window queries.
data IndexWindow : Type where
  Snapshot : Width -> Vector n Nat -> IndexWindow

data CheckedSlot = IntegerSlot Integer | BufferSlot Nat (Maybe IndexWindow)

CheckedSlots : Type
CheckedSlots = SM.SortedMap Nat CheckedSlot

observe : Width -> Vector size Nat -> Nat -> Nat -> Either StorageFault IndexBounds
observe w xs start endExclusive = do
  let [<len] = shape xs
  Left present <- pure (choose (start < endExclusive)) | _ => Left EmptyWindow
  Left fits <- pure (choose (endExclusive < S len)) | _ => Left OutsideWindow
  let 0 lo = ltOpReflectsLT start endExclusive present
      0 hi = fromLteSucc (ltOpReflectsLT endExclusive (S len) fits)
      first = index1 xs (natToFinLT start {prf = transitive lo hi})
      0 stop = trans (plusCommutative (S start) (minus endExclusive (S start)))
                     (plusMinusLte (S start) endExclusive lo)
      bounds = loop xs (S start) (minus endExclusive (S start))
                    (replace {p = \m => LTE m len} (sym stop) hi) (Observed first first True)
  let maximum = cast {to = Integer} bounds.high
  if interpBits w Signed maximum == maximum then Right bounds else Left (IndexWidth w)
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
  alignBytes : Nat
  slices     : List (OwnershipMode, Ty, Nat, Nat)
  indexed    : Bool

Backings : Type
Backings = SM.SortedMap Nat BackingEntry

export
naturalAlignment : KernelParam -> Nat
naturalAlignment p = max 1 (deviceStride (arrayElemTy p.ty))

||| The selected access must fit both the allocation promise and the offset.
||| Neither the slice length nor another argument establishes base alignment.
export
bindAligned : List (KernelParam, Nat) -> List LaunchArg -> Either StorageFault DomainEnv
bindAligned ps args = do
  (m, output) <- validate 0 SM.empty SM.empty Nothing ps args
  pure (Domains (scalar m) (require m output) (indices m))
  where
    validate : Nat -> Backings -> CheckedSlots -> Maybe Nat -> List (KernelParam, Nat) -> List LaunchArg ->
               Either StorageFault (CheckedSlots, Maybe Nat)
    validate _ _ m budget [] [] = Right (m, budget)
    validate i seen m budget ((p, required) :: rest) (a :: more) = do
      let mismatch = Left (WrongArgument i)
      (next, slots, limit) <- case a of
        IntArg w s x => if p.ty == TInt w s && interpBits w s x == x
                          then Right (seen, SM.insert i (IntegerSlot x) m, budget) else mismatch
        ScalarArg (TInt _ _) => mismatch
        ScalarArg t => if t == p.ty && isGpuScalarTy t then Right (seen,m,budget) else mismatch
        BufferArg key access t bytes => buffer key 0 bytes bytes (naturalAlignment p) access t Nothing
        SliceArg key off len bytes align access t => buffer key off len bytes align access t Nothing
        IndexArg w key xs =>
          let [<len] = shape xs
              t = TInt w Signed
              bytes = deviceStride t * len
          in buffer key 0 bytes bytes (deviceStride t) ParamReadOnly (TLArray 1 t) (Just (Snapshot w xs))
      validate (S i) next slots limit rest more
      where
        buffer : (key, lo, len, bytes, alignment : Nat) -> ParamAccess -> Ty -> Maybe IndexWindow ->
                 Either StorageFault (Backings, CheckedSlots, Maybe Nat)
        buffer key lo len bytes alignment access ty window = do
          let el = arrayElemTy ty
              compatible = p.ty == ty || (isJust window && p.ty == TArray 1 el)
          unless (isArrayTy p.ty && compatible && accessPermits p.access access) (Left (WrongArgument i))
          let hi = lo + len
          unless (isPow2Nat alignment && isPow2Nat required && alignment >= required &&
                  required >= naturalAlignment p && natMod lo required == 0) (Left (Misaligned i))
          unless (hi <= bytes && bytes <= 0x7FFFFFFFFFFFFFFF) (Left (SliceOutside i))
          let entry = fromMaybe (MkBackingEntry bytes alignment [] False) (SM.lookup key seen)
          when (entry.allocBytes /= bytes || entry.alignBytes /= alignment) (Left (SizeConflict i))
          when (any (\(mode, t, s0, s1) => lo < s1 && s0 < hi &&
                  (p.passing /= Borrow || mode /= Borrow || t /= el)) entry.slices) (Left (Overlap i))
          when (isJust window && entry.indexed) (Left (DuplicateSnapshot i))
          let updated = MkBackingEntry bytes alignment ((p.passing, el, lo, hi) :: entry.slices) (isJust window || entry.indexed)
              cap = if isOutputParam p then Just (maybe len (min len) budget) else budget
          Right (SM.insert key updated seen, SM.insert i (BufferSlot len window) m, cap)
    validate _ _ _ _ _ _ = Left CountMismatch

    scalar : CheckedSlots -> Nat -> Either StorageFault (Maybe Integer)
    scalar m slot = case SM.lookup slot m of
      Just (IntegerSlot i) => Right (Just i)
      _ => Left (MissingInteger slot)

    require : CheckedSlots -> Maybe Nat -> StoragePort -> Nat -> Either StorageFault ()
    require m output port need = case port of
      ScratchBytes bytes => fits bytes
      AtSlot slot => case SM.lookup slot m of
        Just (BufferSlot bytes _) => fits bytes
        _ => Left (MissingBuffer slot)
      ResultBuffers => traverse_ fits output
      where
        fits : Nat -> Either StorageFault ()
        fits bytes = unless (need <= bytes) (Left (ShortBuffer port))

    indices : CheckedSlots -> Nat -> Nat -> Nat -> Either StorageFault (Maybe IndexBounds)
    indices m slot start endExclusive = case SM.lookup slot m of
      Just (BufferSlot _ (Just (Snapshot w xs))) => Just <$> observe w xs start endExclusive
      _ => Left (MissingIndex slot)

export
bindArguments : List KernelParam -> List LaunchArg -> Either StorageFault DomainEnv
bindArguments = bindAligned . map (\p => (p, naturalAlignment p))

||| Row separation forbids broadcast destinations (`pitch == 0` refused).
||| For `BoundArg`, equality checks the parameter slot index (slot 0 is valid;
||| runtime positivity of the slot value is checked by `checkDomain` / `i64Range*`).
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
rowPartition : AffineBound -> AffineBound -> AffineBound -> Either StorageFault RowPartition
rowPartition m n pitch = case decideBool (separateRows n pitch) of
  IsTrue prf => Right (PartitionRows m n pitch prf)
  IsFalse _  => Left RowOverlap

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

conversions : ContractionDesc -> Either KernelError (CpuInput, CpuResult)
conversions vc = do
  let TF32 = vc.accTy | _ => Left (CpuAccumulator vc.accTy)
  src <- case (vc.inputTy, vc.inputRounding) of
    (TF32, InputExact)   => Right ReadF32
    (TF16, InputExact)   => Right (Widen Binary16)
    (TBF16, InputExact)  => Right (Widen BFloat16)
    (TBF16, InputViaF16) => Right RoundBF16ViaF16
    _ => Left (CpuOperand vc.inputTy vc.inputRounding)
  dst <- case vc.outTy of
    TF32  => Right WriteF32
    TF16  => Right (Narrow Binary16)
    TBF16 => Right (Narrow BFloat16)
    _     => Left (CpuOutput vc.outTy)
  Right (src, dst)

export
planCpuKernel : (cpu : CpuProfileId) -> (kernel : VerifiedKernel) -> List LaunchArg ->
                (choice : CpuRequest) -> (0 selected : kernelOrder kernel = Rows cpu choice) ->
                Either KernelError (CpuKernel cpu)
planCpuKernel cpu kernel args choice selected = do
  let fg = kernel.graph
      Just (slots, _) = kernelBindings fg (const False) | Nothing => Left CpuRows
  env <- mapFst KernelStorage (bindArguments slots args)
  case (kernelForm kernel, choice) of
    (ArrayForm op, CPUArray) => do
      mapFst KernelStorage (checkStorage env op)
      cpuSlots 0 slots
      let width = rowWidth op.action
      part <- mapFst KernelStorage (rowPartition op.rows width width)
      Right (ScopedRows slots part (OrderedArray op.action))
    (ProductForm vc seed (Right shape), CPUMatrix tm tn) => do
      let RhsStrided tr pitch = shape.rhs | _ => Left CpuRhs
      mapFst KernelStorage (checkProduct env vc shape SameWidth)
      cpuSlots 0 slots
      (src, dst) <- conversions vc
      part <- mapFst KernelStorage (rowPartition shape.rows shape.cols shape.outPitch)
      dec <- mapFst CpuLegality (checkCpuSchedule cpu vc tm tn)
      Right (ScopedRows slots part (OrderedDot (MkCpuDot vc dec src dst seed shape.inner shape.lhsPitch pitch tr)))
    (ProductForm _ _ (Left err), _) => Left (NonProduct err)
    (OtherForm err, _) => Left (NonProduct err)
    _ => Left CpuRequestMismatch
  where
    cpuSlots : Nat -> List KernelParam -> Either KernelError ()
    cpuSlots _ [] = Right ()
    cpuSlots i (p :: ps) = case (p.ty, p.passing) of
      (TLArray 1 _, Borrow)     => cpuSlots (S i) ps
      (TArray 1 _, Borrow)      => cpuSlots (S i) ps
      (TLArray 1 _, Unique)     => cpuSlots (S i) ps
      (TInt W64 Signed, Borrow) => cpuSlots (S i) ps
      _ => Left (CpuSlot i)
