-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| QTT-linear validated row-index snapshots for quantized gather kernels.
|||
||| Holding a `FrozenIndices rows n` proves that every entry `idx[i]` satisfied
||| `idx[i] < rows` in a single branchless `max(idx) < rows` scan at freeze
||| time. Because both `MutableIndices` and `FrozenIndices` keep private
||| constructors and transition through linear (`1`) ownership, mutating a
||| buffer after freezing it or reusing a validated snapshot after thawing it
||| is rejected at compile time by Idris 2's QTT linearity checker.
module ValidatedIndices

import Data.Bits
import Data.IOArray.Prims
import Data.Nat

%default total

public export
record InvalidIndex (rows : Nat) where
  constructor MkInvalidIndex
  maxObserved : Bits32
  rowLimit    : Nat

export
data MutableIndices : (n : Nat) -> Type where
  MkMutableIndices : (n : Nat) -> ArrayData Bits32 -> MutableIndices n

export
data FrozenIndices : (rows : Nat) -> (n : Nat) -> Type where
  MkFrozenIndices : (n : Nat) -> ArrayData Bits32 -> FrozenIndices rows n

||| Scoped, read-only borrow of a validated index buffer indexed by an erased
||| rank-2 region `0 s : Type`. Private constructor + zero setter + rank-2 `0 s`
||| make both in-place mutation and escaping past `withFrozenReadOnly` (and
||| therefore past `thaw`) compile-time type errors, while erasing directly to
||| `ArrayData Bits32` with zero runtime overhead.
export
data ReadOnlyIndices : (0 s : Type) -> (rows : Nat) -> (n : Nat) -> Type where
  MkReadOnlyIndices : (buf : ArrayData Bits32) -> ReadOnlyIndices s rows n

||| Read one validated index from a scoped `ReadOnlyIndices` borrow.
export
readOnlyIndexPrim : ReadOnlyIndices s rows n -> Int -> PrimIO Bits32
readOnlyIndexPrim (MkReadOnlyIndices buf) i w = prim__arrayGet buf i w

scanMaxPrim : ArrayData Bits32 -> Int -> Nat -> Bits32 -> PrimIO Bits32
scanMaxPrim _   _ Z        mx w = MkIORes mx w
scanMaxPrim buf i (S left) mx w =
  let MkIORes v w1 = prim__arrayGet buf i w
      mx' = if v > mx then v else mx
  in scanMaxPrim buf (i + 1) left mx' w1

||| Allocate a linear mutable index buffer of length `n` (zero-initialized).
export
withMutableIndices : (n : Nat) -> ((1 _ : MutableIndices n) -> IO a) -> IO a
withMutableIndices n k = do
  buf <- primIO (prim__newArray (cast n) 0)
  k (MkMutableIndices n buf)

||| Mutate one slot of a linear mutable index buffer and thread linear ownership.
export
writeMutableIndex :
  (1 raw : MutableIndices n) ->
  Int ->
  Bits32 ->
  ((1 _ : MutableIndices n) -> IO a) ->
  IO a
writeMutableIndex (MkMutableIndices n buf) idx val k = do
  primIO (prim__arraySet buf idx val)
  k (MkMutableIndices n buf)

||| Validate all `n` indices ONCE via a single branchless `max(idx) < rows` pass,
||| threading QTT `1` linear ownership through both continuations (zero
||| unrestricted `IO (Either ...)` escape hatch that could drop linearity).
export
withFrozenIndices :
  (rows : Nat) ->
  (1 raw : MutableIndices n) ->
  (InvalidIndex rows -> (1 _ : MutableIndices n) -> IO a) ->
  ((1 _ : FrozenIndices rows n) -> IO a) ->
  IO a
-- An empty snapshot has no maximum. Otherwise widen the index so even a
-- row limit larger than a machine word retains its full value.
withFrozenIndices _ (MkMutableIndices Z buf) _ onValid = onValid (MkFrozenIndices Z buf)
withFrozenIndices rows (MkMutableIndices (S n) buf) onInvalid onValid = do
  mx <- primIO (scanMaxPrim buf 0 (S n) 0)
  if cast mx < rows
    then onValid (MkFrozenIndices (S n) buf)
    else onInvalid (MkInvalidIndex mx rows) (MkMutableIndices (S n) buf)

||| Consume a validated `FrozenIndices` proof linearly to permit mutation again.
export
thaw : (1 snap : FrozenIndices rows n) -> MutableIndices n
thaw (MkFrozenIndices n buf) = MkMutableIndices n buf

||| Read one entry from a validated snapshot without releasing the proof.
export
readFrozenIndex :
  (1 snap : FrozenIndices rows n) ->
  Int ->
  ((1 _ : FrozenIndices rows n) -> Bits32 -> IO a) ->
  IO a
readFrozenIndex (MkFrozenIndices n buf) idx k = do
  v <- primIO (prim__arrayGet buf idx)
  k (MkFrozenIndices n buf) v

||| Borrow a scoped, rank-2 read-only view (`ReadOnlyIndices s rows n`) of the
||| validated index buffer for kernel execution while retaining linear ownership
||| of `FrozenIndices`. Raw mutable `ArrayData Bits32` is never exposed.
export
withFrozenReadOnly :
  (1 snap : FrozenIndices rows n) ->
  ((0 s : Type) -> ReadOnlyIndices s rows n -> Nat -> Int -> IO a) ->
  ((1 _ : FrozenIndices rows n) -> a -> IO b) ->
  IO b
withFrozenReadOnly (MkFrozenIndices n buf) useRO k = do
  res <- useRO () (MkReadOnlyIndices buf) n (cast n)
  k (MkFrozenIndices n buf) res

||| Release linear ownership of a mutable index buffer at scope end.
export
discardMutable : (1 raw : MutableIndices n) -> IO ()
discardMutable (MkMutableIndices _ _) = pure ()

||| Release linear ownership of a validated index snapshot at scope end.
export
discardFrozen : (1 snap : FrozenIndices rows n) -> IO ()
discardFrozen (MkFrozenIndices _ _) = pure ()

||| Release linear ownership of a mutable index buffer and run `next`.
export
discardMutableThen : (1 raw : MutableIndices n) -> IO a -> IO a
discardMutableThen (MkMutableIndices _ _) next = next

||| Release linear ownership of a validated index snapshot and run `next`.
export
discardFrozenThen : (1 snap : FrozenIndices rows n) -> IO a -> IO a
discardFrozenThen (MkFrozenIndices _ _) next = next

||| Run a logging/diagnostic `IO ()` action while preserving linear ownership.
export
tapMutable : (1 raw : MutableIndices n) -> IO () -> ((1 _ : MutableIndices n) -> IO a) -> IO a
tapMutable (MkMutableIndices n buf) act k = do
  act
  k (MkMutableIndices n buf)

||| Release a linear mutable buffer and a linear frozen snapshot together.
export
discardMutableAndFrozen : (1 raw : MutableIndices n) -> (1 snap : FrozenIndices rows m) -> IO ()
discardMutableAndFrozen (MkMutableIndices _ _) (MkFrozenIndices _ _) = pure ()

||| Consume a linear frozen snapshot and a linear mutable buffer, returning `v`.
export
finishLinear : (1 snap : FrozenIndices rows n) -> (1 raw : MutableIndices m) -> a -> IO a
finishLinear (MkFrozenIndices _ _) (MkMutableIndices _ _) v = pure v

