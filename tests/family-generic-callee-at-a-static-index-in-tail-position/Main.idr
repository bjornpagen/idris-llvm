-- case: no-input		[0, 2, 3]\n
-- case: one	x\n	[1, 2, 3]\n
module Main

-- A function generic in a family `tm` whose layout reads its index: `V`,
-- whose constructors refine its length, so a `V 3` is laid out at its
-- length and a `V n` at no length known. `go`, at the static length 3,
-- hands its value to `twice` in tail position, and `twice`, generic in
-- `tm`, hands it to `swapHeads` in tail position: each call's instance
-- reads the family it is given (`V`) where that family's layout reads its
-- index, so each holds the length 3, and every value is laid out as the
-- `V 3` the caller has, with no re-pack after a tail call.

import Prelude

data V : Nat -> Type where
  VNil : V 0
  VCons : Int -> V n -> V (S n)

interface Swap (0 tm : Nat -> Type) where
  swapHeads : tm n -> tm n

Swap V where
  swapHeads VNil = VNil
  swapHeads (VCons x VNil) = VCons x VNil
  swapHeads (VCons x (VCons y r)) = VCons y (VCons x r)

twice : Swap tm => tm n -> tm n
twice v = swapHeads (swapHeads v)

go : V 3 -> V 3
go v = twice v

toListV : V n -> List Int
toListV VNil = []
toListV (VCons x r) = x :: toListV r

main : IO ()
main = do
  line <- getLine
  printLn (toListV (go (VCons (cast (length line)) (VCons 2 (VCons 3 VNil)))))
