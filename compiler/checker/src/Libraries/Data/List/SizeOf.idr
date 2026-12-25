-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Libraries.Data.List.SizeOf

import Data.List
import Data.List.HasLength

%default total

public export
record SizeOf {a : Type} (xs : List a) where
  constructor MkSizeOf
  size        : Nat
  0 hasLength : HasLength size xs

public export
zero : SizeOf []
zero = MkSizeOf Z Z

public export
suc : SizeOf as -> SizeOf (a :: as)
suc (MkSizeOf n p) = MkSizeOf (S n) (S p)

-- ||| suc but from the right
export
sucR : SizeOf as -> SizeOf (as ++ [a])
sucR (MkSizeOf n p) = MkSizeOf (S n) (sucR p)

export
(+) : SizeOf xs -> SizeOf ys -> SizeOf (xs ++ ys)
MkSizeOf m p + MkSizeOf n q = MkSizeOf (m + n) (hasLengthAppend p q)

export
mkSizeOf : (xs : List a) -> SizeOf xs
mkSizeOf xs = MkSizeOf (length xs) (hasLength xs)

||| The size of two lists put together is the sum of theirs.
export
0 sizeAppend : (p : SizeOf xs) -> (q : SizeOf ys) -> size (p + q) = size p + size q
sizeAppend (MkSizeOf _ _) (MkSizeOf _ _) = Refl
