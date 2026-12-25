-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Indexed

%default total

public export
data At : Nat -> Type where
  Here : At n

public export
next : (n : Nat) -> At (S n)
next n = Here

public export
data Boxed : (0 n : Nat) -> Type where
  Box : (w : Nat) -> (0 fits : w = n) -> Boxed n

public export
Holds : {0 n : Nat} -> (0 at : At n) -> Type
Holds {n} _ = Boxed n

public export
open' : {0 n : Nat} -> (1 box : Boxed n) -> Boxed n
open' (Box w fits) = Box w fits
