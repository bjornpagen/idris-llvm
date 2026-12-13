-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Nested

%default total

public export
data Mode = Read | Write | Both

public export
record Item where
  constructor MkItem
  enabled : Bool
  title : String
  mode : Maybe Mode
  version : Bits16

public export
data Tree = Tip | Leaf Item | Branch Tree Tree

export
check : Tree -> Either Bool String
check Tip = Left False
check (Branch _ _) = Left True
check (Leaf item) = if item.enabled then Right item.title else Left False

export
trees : List Tree -> List Tree
trees xs = xs

grow : Nat -> Bits16 -> Tree
grow Z i = Leaf (MkItem True "" Nothing i)
grow (S k) i = Branch (Leaf (MkItem True "" Nothing i)) (grow k (i + 1))

export
trim : Bits32 -> Either Bool String
trim n = check (grow (cast n) 0)
