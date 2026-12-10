-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Sel

%default total

data Tag = A | B

data Sel : Tag -> Type where
  SA : Sel A
  SB : Sel B

||| Its argument's type is the type the constructors are fitted to.
probe : Sel A -> Tag
probe SA = A
