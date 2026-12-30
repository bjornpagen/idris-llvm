-- expect-stdout: 42\n
module Main

import Prelude

-- A closure used once is used by its one application, and an action's
-- continuation is such a closure: io_bind applies the continuation it was
-- given once. The application takes the closure as it is given, so the
-- module raises no binder used once to many uses, which the verifier
-- refuses after every pass: a rise binds its value at many uses, and that
-- uses every variable the value was made from many times.

applyOnce : (1 f : Nat -> Nat) -> Nat -> Nat
applyOnce f x = f x

main : IO ()
main = do
  n <- pure (applyOnce S 41)
  printLn n
