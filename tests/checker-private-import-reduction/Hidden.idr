module Hidden

import Prelude
import Small

-- Reading Data.DPair's definitions for Small makes none of its names visible
-- here: Subset is not in scope.
x : Subset Nat (\n => n = 3)
x = small

main : IO ()
main = pure ()
