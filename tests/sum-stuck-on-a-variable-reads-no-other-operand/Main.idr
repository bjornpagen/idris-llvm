-- expect-stdout: 12\n
module Main

-- `mult 10000 n` against its one unfolding, `plus n (mult 9999 n)`, by
-- Refl. The sum is stuck on its first operand, the variable n, so nothing
-- reads its second: computing on counts needs every operand to be a
-- closed natural, and once one is not, an operand past it is read only
-- by the sum's own body, which does not read it. Read anyway, the second
-- operand would unfold 10000 levels of products.

import Prelude

0 once : (n : Nat) -> mult 10000 n = plus n (mult 9999 n)
once n = Refl

main : IO ()
main = printLn (mult 3 4)
