-- expect-stdout: 3\n
module Main

import Prelude

-- An auto-implicit whose kind the shape of the argument before it decides:
-- an implementation where the argument is a `C`, a plain value where it is
-- `N`. Each instance of `f` is keyed by that shape, so a call at a `C` is
-- given the implementation as its static argument, and the growth check
-- reads the binder's kind at the same shape, so the two agree on the
-- instance the call is.
data D = N | C D Nat

0 Pre : D -> Type
Pre N = ()
Pre (C _ _) = Show Nat

f : (d : D) -> Pre d => Nat
f N = 0
f (C N n) @{s} = length (show @{s} n)
f (C (C d m) n) @{s} = f (C d m) @{s} + length (show @{s} n)

main : IO ()
main = printLn (f (C (C N 1) 22))
