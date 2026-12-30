-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020, 2026 Edwin Brady, Bjorn Pagen
module Libraries.Data.SnocList.SizeOf

import Data.Nat
import Data.SnocList
import Data.List.HasLength as L
import Libraries.Data.List.SizeOf as L

%default total

public export
LHasLength : Nat -> List a -> Type
LHasLength = L.HasLength

public export
0 LSizeOf : {0 a : Type} -> List a -> Type
LSizeOf xs = L.SizeOf xs

%hide L.HasLength
%hide L.SizeOf

public export
data HasLength : Nat -> SnocList a -> Type where
  Z : HasLength Z [<]
  S : HasLength n sa -> HasLength (S n) (sa :< a)

export
hlChips : HasLength m sx -> LHasLength n ys -> LHasLength (m + n) (sx <>> ys)
hlChips Z y = y
hlChips {m = S m} {n} (S x) y =
  rewrite plusSuccRightSucc m n in hlChips x (S y)

public export
record SizeOf {0 a : Type} (0 sx : SnocList a) where
  constructor MkSizeOf
  sizeInt     : Int
  {sizeNat    : Nat}
  0 hasLength : HasLength sizeNat sx

public export %inline
size : SizeOf sx -> Nat
size s = s.sizeNat

public export %inline
(.size) : SizeOf sx -> Nat
(.size) = size

public export
Lin : SizeOf [<]
Lin = MkSizeOf 0 Z

public export
(:<) : SizeOf as -> (0 a : _) -> SizeOf (as :< a)
MkSizeOf n {sizeNat} p :< _ = MkSizeOf (n + 1) {sizeNat = S sizeNat} (S p)

public export
zero : SizeOf [<]
zero = MkSizeOf 0 Z

public export
(<>>) : SizeOf {a} sx -> LSizeOf {a} ys -> LSizeOf (sx <>> ys)
MkSizeOf m {sizeNat = mNat} p <>> L.MkSizeOf n {sizeNat = nNat} q =
  L.MkSizeOf (m + n) {sizeNat = mNat + nNat} (hlChips p q)
