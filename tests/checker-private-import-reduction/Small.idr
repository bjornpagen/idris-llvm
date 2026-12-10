module Small

import Prelude
-- Imported privately, so no module that imports Small loads it.
import Data.DPair

%default total

public export
Three : Type
Three = Subset Nat (\n => n = 3)

public export
small : Three
small = Element 3 Refl

public export
valueOf : Three -> Nat
valueOf x = Subset.fst x
