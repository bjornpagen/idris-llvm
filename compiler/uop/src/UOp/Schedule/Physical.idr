-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Physical kernel bindings and checked row schedules over borrowed storage.
module UOp.Schedule.Physical

import Array.Core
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

||| An output is a buffer to which the admitted graph actually writes.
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
  name   : String
  ty     : Ty
  access : ParamAccess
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

-- A parallel output needs a single partition. Two different indices
-- into the same buffer could alias across invocations.
public export
record OutputWrites where
  constructor Writes
  slot : Nat
  element : Ty
  common : Maybe UOpId

-- The store targets in the verified graph determine the writable slots.
-- A unique argument with no store is not another result. scratch is
-- private to the launch and never has an external argument.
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
                Just w => if w.common == Just ix then w else { common := Nothing } w
          collect (SM.insert slot site acc) ns
      _ => collect acc ns

    params : Nat -> SM.SortedMap Nat OutputWrites -> List (Ty, OwnershipMode) -> List KernelParam
    params _ _ [] = []
    params i written ((t, mode) :: rest) =
      let access = if isJust (SM.lookup i written) then ParamReadWrite else ParamReadOnly
      in MkKernelParam ("p" ++ show i) t access mode :: params (S i) written rest

||| Bind an entire allocation at its origin. A view supplies its own
||| element offset. Repeated identities must name the same read-only data.
public export
data LaunchArg : Type where
  IntArg : Width -> Signedness -> Integer -> LaunchArg
  ScalarArg : Ty -> LaunchArg
  BufferArg : (allocation : Nat) -> ParamAccess -> Ty -> (bytes : Nat) -> LaunchArg
  IndexArg : (allocation : Nat) -> Vector n Nat -> LaunchArg

bufferLayout : LaunchArg -> Maybe (Nat, ParamAccess, Ty, Nat)
bufferLayout (BufferArg key access t bytes) = Just (key, access, t, bytes)
bufferLayout (IndexArg key xs) =
  let [<len] = shape xs
  in Just (key, ParamReadOnly, TLArray 1 (TInt W64 Signed), 8 * len)
bufferLayout _ = Nothing

-- The snapshot stays tied to the allocation. Before submission, prove the
-- whole index window fits once, including the last row's terminal offset.
data Snapshot : Type where
  Indices : Vector n Nat -> Snapshot

observe : Snapshot -> Nat -> Nat -> Either String IndexBounds
observe (Indices xs) start endExclusive = do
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
  if bounds.high <= 0x7FFFFFFFFFFFFFFF then Right bounds else Left "index exceeds signed i64"
  where
    loop : Vector n Nat -> (i, left : Nat) -> (0 fits : LTE (i + left) n) -> IndexBounds -> IndexBounds
    loop _ _ Z _ b = b
    loop v i (S left) fits b =
      let 0 next = replace {p = \m => LTE m n} (sym (plusSuccRightSucc i left)) fits
          0 inside : LT i n
          inside = transitive (lteAddRight (S i)) next
          x = index1 v (natToFinLT i {prf = inside})
      in loop v (S i) left next (Observed (min b.low x) (max b.high x) (b.nondecreasing && x >= b.high))

-- Other borrowed slots may refer to one immutable payload by identity and layout.
Backings : Type
Backings = SM.SortedMap Nat ((OwnershipMode, Ty, Nat), Maybe Snapshot)

||| Validate the actual argument table before resolving the launch domains.
export
bindArguments : List KernelParam -> List LaunchArg -> Either String DomainEnv
bindArguments ps args = do
  storage <- validate SM.empty ps args
  pure (Domains scalar require (indices storage))
  where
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
          Just (key, access, ty, bytes) <- pure (bufferLayout a) | Nothing => Left mismatch
          unless (isArrayTy ty && p.ty == ty && p.access == access && bytes <= 0x7FFFFFFFFFFFFFFF) (Left mismatch)
          let layout = (p.passing, arrayElemTy ty, bytes)
          previous <- case SM.lookup key seen of
            Nothing => Right Nothing
            Just (other, facts) => do
              unless (p.passing == Borrow && layout == other) (Left ("conflicting backing for " ++ p.name))
              Right facts
          observed <- case a of
            IndexArg _ xs => do
              unless (isNothing previous) (Left ("duplicate index payload for " ++ p.name))
              Right (Just (Indices xs))
            _ => Right previous
          validate (SM.insert key (layout, observed) seen) rest more
    validate _ _ _ = Left "incorrect binding count"

    scalar : Nat -> Either String (Maybe Integer)
    scalar slot = case nthList slot args of
      Just (IntArg _ _ i) => Right (Just i)
      _ => Left ("missing integer argument " ++ show slot)

    require : StoragePort -> Nat -> Either String ()
    require (ScratchBytes bytes) need = unless (need <= bytes) (Left "GPU scratch buffer too small")
    require (AtSlot slot) need = case nthList slot args >>= bufferLayout of
      Just (_, _, _, bytes) => unless (need <= bytes) (Left ("buffer too small at slot " ++ show slot))
      _ => Left ("missing buffer " ++ show slot)
    require ResultBuffers need =
      traverse_ (\case BufferArg _ ParamReadWrite _ b => unless (need <= b) (Left "output buffer too small")
                       _ => Right ()) args

    indices : Backings -> Nat -> Nat -> Nat -> Either String (Maybe IndexBounds)
    indices storage slot start endExclusive = do
      Just (key, _, _, _) <- pure (nthList slot args >>= bufferLayout) | Nothing => Left "missing index buffer"
      Just (_, Just snapshot) <- pure (SM.lookup key storage)
        | _ => Left ("missing index snapshot at slot " ++ show slot)
      Just <$> observe snapshot start endExclusive

-- Two unrelated symbolic bounds carry no ordering evidence.
public export
separateRows : AffineBound -> AffineBound -> Bool
separateRows (BoundNat width) (BoundNat pitch) = width <= pitch
separateRows (BoundArg width) (BoundArg pitch) = width == pitch
separateRows _ _ = False

||| Row i owns [i * pitch, i * pitch + cols) in every exclusive output.
||| This also covers the two independent destinations of a shared fold.
public export
record RowPartition where
  constructor PartitionRows
  rows, cols, pitch : AffineBound
  0 disjoint : separateRows cols pitch = True

export
rowPartition : AffineBound -> AffineBound -> AffineBound -> Either String RowPartition
rowPartition m n pitch = case decideBool (separateRows n pitch) of
  IsTrue prf => Right (PartitionRows m n pitch prf)
  IsFalse _ => Left "output pitch must provably span a complete row"

||| Operand and result conversions bracket a strict F32 product and sum.
||| Narrowing a BF16 value through half has observable overflow and rounding.
public export
data ShortFloat = Binary16 | BFloat16

public export
data CpuInput = ReadF32 | Widen ShortFloat | RoundBF16ViaF16

public export
data CpuResult = WriteF32 | Narrow ShortFloat

public export
record CpuDot (0 hw : HwProfile) where
  constructor MkCpuDot
  desc : ContractionDesc
  decision : ValidContractionSchedule hw desc
  input : CpuInput
  result : CpuResult
  seedBits : Bits32
  inner, lhsPitch, rhsPitch : AffineBound
  rhsTransposed : Bool

public export
data RowWork : (0 hw : HwProfile) -> Type where
  OrderedDot : CpuDot hw -> RowWork hw
  OrderedArray : ArrayAction -> RowWork hw

||| Bindings name caller-owned storage. The caller must keep borrowed inputs
||| and extents immutable until join, prove all actual byte spans, and supply
||| mutually disjoint outputs separate from every input and the argument table.
||| Only the outer row range is split. Each worker owns complete reductions.
public export
record CpuKernel (0 hw : HwProfile) where
  constructor ScopedRows
  slots : List KernelParam
  partition : RowPartition
  work : RowWork hw

-- The graph parser proves identical input types and conversions on both
-- operands, including the type of the product fed to the reduction.
conversions : ContractionDesc -> Either String (CpuInput, CpuResult)
conversions vc = do
  let TF32 = vc.accTy
        | _ => Left "CPU register tiles require an F32 product and F32 accumulation"
  src <- case (vc.inputTy, vc.inputRounding) of
    (TF32, InputExact) => Right ReadF32
    (TF16, InputExact) => Right (Widen Binary16)
    (TBF16, InputExact) => Right (Widen BFloat16)
    (TBF16, InputViaF16) => Right RoundBF16ViaF16
    _ => Left "CPU register tiles require F32 operands or explicit widening from F16 or BF16"
  dst <- case vc.outTy of
    TF32 => Right WriteF32
    TF16 => Right (Narrow Binary16)
    TBF16 => Right (Narrow BFloat16)
    _ => Left "CPU register tiles require an F32 result or a final narrowing to F16 or BF16"
  Right (src, dst)

-- CPU and static tensor clients submit the original row layout.
-- GPU launch plans also account for implicit outputs and tiled addressing.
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

||| Check the supplied storage against the same graph whose row kernel
||| will be emitted. The partition is valid for every invocation.
export
planCpuKernel : (kernel : VerifiedKernel) -> List LaunchArg ->
                Either String (CpuKernel (hwProfileForTarget (kernelTarget kernel)))
planCpuKernel kernel args = do
  if (kernelTarget kernel).backend /= BackendLLVM || isTpuKernel kernel
    then Left "CPU kernel generation requires an LLVM CPU profile"
    else Right ()
  (slots, _) <- bindRows kernel args
  traverse_ cpuSlot slots
  case kernelForm kernel of
    ArrayForm op => do
      let width = rowWidth op.action
      part <- rowPartition op.rows width width
      Right (ScopedRows slots part (OrderedArray op.action))
    ProductForm vc seed (Right shape) => do
      let RhsStrided tr pitch = shape.rhs
            | _ => Left "CPU tiles require a strided RHS"
      (src, dst) <- conversions vc
      part <- rowPartition shape.rows shape.cols shape.outPitch
      let Just op = selectExecution (hwProfileForTarget (kernelTarget kernel)) vc
                      (\win => Just (MkCpuDot vc win src dst seed shape.inner shape.lhsPitch pitch tr))
            | Nothing => Left "no legal CPU register tile"
      Right (ScopedRows slots part (OrderedDot op))
    ProductForm _ _ (Left err) => Left (show err)
    OtherForm err => Left (show err)
  where
    cpuSlot : KernelParam -> Either String ()
    cpuSlot p = case (p.ty, p.passing) of
      (TLArray 1 _, Borrow) => Right ()
      (TArray 1 _, Borrow) => Right ()
      (TLArray 1 _, Unique) => Right ()
      (TInt W64 Signed, Borrow) => Right ()
      _ => Left ("CPU kernel expects a flat view or signed i64 bound at " ++ p.name)
