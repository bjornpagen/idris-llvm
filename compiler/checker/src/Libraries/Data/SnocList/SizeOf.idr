-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Libraries.Data.SnocList.SizeOf

import Data.Nat
import Data.SnocList
-- A list's length and size are reached as `LHasLength` and `LSizeOf` and
-- their own names hidden, so that this module's snoc-list `HasLength` and
-- `SizeOf` keep the plain names.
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
hlChips {m = S m} {n} (S x) y
  = rewrite plusSuccRightSucc m n in
    hlChips x (S y)

public export
record SizeOf {a : Type} (sx : SnocList a) where
  constructor MkSizeOf
  size        : Nat
  0 hasLength : HasLength size sx

public export
Lin : SizeOf [<]
Lin = MkSizeOf Z Z

public export
(:<) : SizeOf as -> (0 a : _) -> SizeOf (as :< a)
MkSizeOf n p :< _ = MkSizeOf (S n) (S p)

public export
zero : SizeOf [<]
zero = MkSizeOf Z Z

public export
(<>>) : SizeOf {a} sx -> LSizeOf {a} ys -> LSizeOf (sx <>> ys)
MkSizeOf m p <>> MkSizeOf n q = MkSizeOf (m + n) (hlChips p q)
