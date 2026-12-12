-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Negative Attack 2.3: Attempt to forge a `FrozenIndices 10 4` witness directly
||| from outside `ValidatedIndices` by invoking its private constructor
||| `MkFrozenIndices` on an unvalidated `ArrayData Bits32` containing 999999.
||| MUST BE REJECTED by Idris 2's visibility / constructor encapsulation check!
module NegForgedSnapshot

import Data.IOArray.Prims
import ValidatedIndices

%default total

forgeUnvalidatedSnapshot : IO (FrozenIndices 10 4)
forgeUnvalidatedSnapshot = do
  buf <- primIO (prim__newArray 4 (the Bits32 999999))
  pure (MkFrozenIndices 4 10 4 buf)
