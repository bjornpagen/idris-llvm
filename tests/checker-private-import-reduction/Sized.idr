module Sized

import Prelude
-- Imported privately, so no module that imports Sized loads it.
import Data.List.HasLength

%default total

public export
record SizeOf {a : Type} (xs : List a) where
  constructor MkSizeOf
  size : Nat
  0 hasLength : HasLength size xs

public export
zero : SizeOf []
zero = MkSizeOf Z Z
