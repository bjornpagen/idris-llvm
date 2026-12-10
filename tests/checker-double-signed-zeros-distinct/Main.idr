-- expect: elaboration, line 18
module Main

-- A type that holds only if 0.0 and -0.0 are one Double. They are two
-- IEEE 754 values, which `1.0 / x` tells apart, an infinity of each sign,
-- so a proof that they are one proves `Void`. Definitional equality reads
-- a Double by its bits, and the type, the constant 0.0 against the
-- constant -0.0 that `negate 0.0` evaluates to, is refused; compared by
-- the program's `==`, by which 0.0 equals -0.0, the two would be one and
-- this accepted. The stock Idris compares by `==` and accepts this; the
-- type checker reads the bits, and this test checks that it refuses.

import Prelude

%default total

0 zeros : the Double 0.0 = negate 0.0
zeros = Refl

main : IO ()
main = putStrLn "unreached"
