-- SPDX-License-Identifier: 0BSD
module SharedOperandTwoUses

import Capture

%default total

||| Real specialization sharing one `Packet Bool n` operand across two
||| elided `forget` crossings (direct formal operand and field-projected
||| `saved.original`), plus a tail-position crossing.
export
sharedTwoUses : Packet Bool n -> (List Bool, List Bool, List Bool)
sharedTwoUses p =
  let saved = capture p
      direct = forget p
      projected = forget saved.original
      reused = forget p
  in (direct, projected, reused)

export
tailShared : Packet Bool n -> List Bool
tailShared p = forget p

main : IO ()
main = do
  let p = remember [True, False]
      (direct, projected, reused) = sharedTwoUses p
  traverse_ printLn [direct, projected, reused, tailShared p]
