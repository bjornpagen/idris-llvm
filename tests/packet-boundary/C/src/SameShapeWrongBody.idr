-- SPDX-License-Identifier: 0BSD
module SameShapeWrongBody

import Sequence

%default total

-- Same signature shape as `forget`, wrong body (drops all elements): MUST NOT be elided.
sameShapeDrop : Packet a n -> List a
sameShapeDrop Empty = []
sameShapeDrop (Cons _ _) = []

-- Same signature shape as `forget`, swaps head with False via helper: MUST NOT be elided.
sameShapeFlip : Packet Bool n -> List Bool
sameShapeFlip Empty = []
sameShapeFlip (Cons x xs) = not x :: sameShapeFlip xs

main : IO ()
main = do
  printLn (sameShapeDrop (remember [True, False]))
  printLn (sameShapeFlip (remember [True, False]))
