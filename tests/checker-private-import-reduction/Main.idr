module Main

import Prelude

-- Neither Data.DPair nor Data.List.HasLength is imported: Small and Sized
-- import them privately and export definitions that reach into them.
import Small
import Sized

%default total

-- valueOf small reduces through Data.DPair's projection.
three : valueOf Small.small = 3
three = Refl

-- The linearity check of this type looks up Data.DPair's Subset, which Three
-- reduces to.
pick : (s : Three) -> s = Small.small -> Nat -> Nat
pick s prf n = case n of
  Z => valueOf s
  S k => k

-- The coverage check needs Data.List.HasLength's constructors to see that a
-- nonzero size of the empty list has none.
sized : (s : SizeOf {a = Nat} []) -> Nat
sized (MkSizeOf Z _) = 0

main : IO ()
main = printLn (pick Small.small Refl 0 + sized Sized.zero)
