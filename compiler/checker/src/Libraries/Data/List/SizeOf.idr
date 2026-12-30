-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020, 2026 Edwin Brady, Bjorn Pagen
module Libraries.Data.List.SizeOf

import Data.List
import Data.List.HasLength

%default total

public export
record SizeOf {0 a : Type} (0 xs : List a) where
  constructor MkSizeOf
  sizeInt     : Int
  {sizeNat    : Nat}
  0 hasLength : HasLength sizeNat xs

public export %inline
size : SizeOf xs -> Nat
size s = s.sizeNat

public export %inline
(.size) : SizeOf xs -> Nat
(.size) = size

public export
zero : SizeOf []
zero = MkSizeOf 0 Z

public export
suc : SizeOf as -> SizeOf (a :: as)
suc (MkSizeOf n {sizeNat} p) = MkSizeOf (n + 1) {sizeNat = S sizeNat} (S p)

export
sucR : SizeOf as -> SizeOf (as ++ [a])
sucR (MkSizeOf n {sizeNat} p) = MkSizeOf (n + 1) {sizeNat = S sizeNat} (sucR p)

0 tailHasLen : HasLength (S k) (x :: xs) -> HasLength k xs
tailHasLen (S p) = p

export
tailSize : SizeOf (x :: xs) -> SizeOf xs
tailSize (MkSizeOf n {sizeNat = S k} p) = MkSizeOf (n - 1) {sizeNat = k} (tailHasLen p)
tailSize (MkSizeOf _ {sizeNat = Z} Z) impossible

export
(+) : SizeOf xs -> SizeOf ys -> SizeOf (xs ++ ys)
MkSizeOf m {sizeNat = mNat} p + MkSizeOf n {sizeNat = nNat} q =
  MkSizeOf (m + n) {sizeNat = mNat + nNat} (hasLengthAppend p q)

listLenInt : Int -> List a -> Int
listLenInt acc [] = acc
listLenInt acc (_ :: xs) = listLenInt (acc + 1) xs

export
mkSizeOf : (xs : List a) -> SizeOf xs
mkSizeOf xs = MkSizeOf (listLenInt 0 xs) {sizeNat = length xs} (hasLength xs)
