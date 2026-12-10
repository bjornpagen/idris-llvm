-- expect: pragma, line 14
-- message: %macro
module Main
import Prelude
import Language.Reflection

%language ElabReflection

-- `%macro` makes a function an elaborator script, run where it is
-- applied. This compiler runs no script, so the pragma is refused where it
-- is written, before the function it marks is elaborated, and the refusal
-- is of the pragma, not of an elaboration.

%macro
twice : Nat -> Elab Nat
twice n = pure (n + n)

main : IO ()
main = printLn (the Nat (twice 2))
