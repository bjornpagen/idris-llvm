-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Direct-style linear region programming (`Tok r`, `Closed r`, `Flat r cap a`,
||| `ROFlat n a`, `FlatRef r a`) with zero monadic closures,
||| erased region/length indices, machine-`Int` array access, total raw-`Int`
||| loop combinators, and O(1) zero-copy freezing via linear consumption of the
||| region write capability.
module Linear.Region

import public Array.Core
import public Linear.Notation
import Data.Nat

%default total

------------------------------------------------------------------------------
-- Single-Cell Mutable Reference in Region `r`
------------------------------------------------------------------------------

||| Unboxed single-slot mutable reference scoped to erased region `r`.
public export
FlatRef : (0 r : Type) -> Type -> Type
FlatRef r a = Flat r 1 a

||| Allocate a fresh single-cell mutable reference initialized to `x`.
export
newFlatRef : a -> (1 _ : Tok r) -> Res (FlatRef r a) (const (Tok r))
newFlatRef = newFlat 1

||| Read a `FlatRef`.
export
readFlatRef : FlatRef r a -> (1 _ : Tok r) -> Res a (const (Tok r))
readFlatRef ref tok = readFlat ref 0 tok

||| Write a `FlatRef`.
export
writeFlatRef : FlatRef r a -> a -> (1 _ : Tok r) -> Tok r
writeFlatRef ref v tok = writeFlat ref 0 v tok

------------------------------------------------------------------------------
-- Bounds-Safe Dynamic-Index Convenience Helpers (Zero Nat / Zero Boxing)
------------------------------------------------------------------------------

||| Read `arr[i]` if `0 <= i < len`, otherwise return `def`.
export
readFlatOr : Flat r cap a -> (len, i : Int) -> a -> (1 _ : Tok r) -> Res a (const (Tok r))
readFlatOr arr len i def tok =
  if i >= 0 && i < len then readFlat arr i tok else def # tok

||| Write `arr[i] := v` if `0 <= i < len`, otherwise no-op.
export
writeFlatIf : Flat r cap a -> (len, i : Int) -> a -> (1 _ : Tok r) -> Tok r
writeFlatIf arr len i v tok =
  if i >= 0 && i < len then writeFlat arr i v tok else tok

||| Read `ro[i]` if `0 <= i < len`, otherwise return `def`.
export
readROOr : ROFlat n a -> (len, i : Int) -> a -> a
readROOr ro len i def = if i >= 0 && i < len then readRO ro i else def

||| Copy an immutable `Vector n a` into a fresh `Flat r n a` in one tight
||| unboxed `Int` loop.
export
thawVecToFlat : {n : Nat} -> Vector n a -> a -> (1 _ : Tok r) -> Res (Flat r n a) (const (Tok r))
thawVecToFlat {n} vec def tok0 =
  let arr # tok1 = newFlat n def tok0
  in case asROFlat vec of
       Nothing => arr # tok1
       Just ro => arr # copyROToFlat ro 0 arr 0 (cast n) tok1

------------------------------------------------------------------------------
-- Total Unboxed Machine-Int Loop Combinators (Zero Nat / Zero Closures)
------------------------------------------------------------------------------

||| Run `step i tok` for every `i` in `[lo, hi)` (ascending), threading linear
||| `Tok r` with zero `Nat` fuel overhead.
export %inline
forInt : (lo, hi : Int) -> (Int -> (1 _ : Tok r) -> Tok r) -> (1 _ : Tok r) -> Tok r
forInt lo hi step tok = go lo hi tok
  where
    go : Int -> Int -> (1 _ : Tok r) -> Tok r
    go i end t =
      if i >= end then t
      else go (assert_smaller i (i + 1)) end (step i t)

||| Run `step i tok` for every `i` from `hi - 1` down to `0` (descending).
export %inline
forIntDown : (hi : Int) -> (Int -> (1 _ : Tok r) -> Tok r) -> (1 _ : Tok r) -> Tok r
forIntDown hi step tok = go hi tok
  where
    go : Int -> (1 _ : Tok r) -> Tok r
    go end t = if end <= 0 then t
               else let i = end - 1 in go (assert_smaller end i) (step i t)

||| Left-fold `step acc i tok` over `[lo, hi)` with zero `Nat` fuel overhead.
export %inline
foldInt : (lo, hi : Int) -> acc -> (acc -> Int -> (1 _ : Tok r) -> Res acc (const (Tok r))) ->
          (1 _ : Tok r) -> Res acc (const (Tok r))
foldInt lo hi init step tok = go lo hi init tok
  where
    go : Int -> Int -> acc -> (1 _ : Tok r) -> Res acc (const (Tok r))
    go i end acc t =
      if i >= end then acc # t
      else let acc' # t1 = step acc i t
           in go (assert_smaller i (i + 1)) end acc' t1

||| Step outcome for bounded linear state loops (`loopLin`).
public export
data LinStep : Type -> Type where
  LinDone : (1 _ : s) -> LinStep s
  LinMore : (1 _ : s) -> LinStep s

||| Bounded linear state loop driven by a machine-`Int` iteration budget `fuel`
||| (zero `Nat` BigInt overhead, 100% total).
export %inline
loopLin : (fuel : Int) -> (1 st : s) -> ((1 _ : s) -> LinStep s) -> s
loopLin fuel st step =
  if fuel <= 0 then st
  else case step st of
    LinDone st' => st'
    LinMore st' => loopLin (assert_smaller fuel (fuel - 1)) st' step

||| Bounded pure value loop driven by a machine-`Int` iteration budget `fuel`.
export %inline
loopInt : (fuel : Int) -> s -> (s -> Either s s) -> s
loopInt fuel st step =
  if fuel <= 0 then st
  else case step st of
    Left  done => done
    Right more => loopInt (assert_smaller fuel (fuel - 1)) more step

||| Execute `act i` in `IO` for every `i` in `[lo, hi)` with zero `Nat` overhead.
export %inline
forIntIO : (lo, hi : Int) -> (Int -> IO ()) -> IO ()
forIntIO lo hi act = go lo hi
  where
    go : Int -> Int -> IO ()
    go i end =
      if i >= end then pure ()
      else do
        act i
        go (assert_smaller i (i + 1)) end

||| Execute `act i` in `IO` for every `i` in `[lo, hi)`, stopping on first `Left`.
export %inline
forIntEitherIO : (lo, hi : Int) -> (Int -> IO (Either e ())) -> IO (Either e ())
forIntEitherIO lo hi act = go lo hi
  where
    go : Int -> Int -> IO (Either e ())
    go i end =
      if i >= end then pure (Right ())
      else do
        Right () <- act i
          | Left err => pure (Left err)
        go (assert_smaller i (i + 1)) end
