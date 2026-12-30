-- case: 0	0\n	0 0\n
-- case: 2-62	4611686018427387904\n	9223372036854775808 4611686018427387904\n
-- case: 2-64	18446744073709551616\n	36893488147419103232 18446744073709551616\n
-- case: 3	3\n	6 3\n
module Main

-- A linear handle's size, read through an unqualified `size` on the right
-- of a linear pattern `let` and of a plain `let`. The name has two
-- candidates, and only the linear one fits the linear handle, so Idris
-- settles on it. The elaborator retries the value at quantity one where
-- every candidate fails at the context's quantity, as on a bare linearity
-- error; retried on the bare error alone, the ambiguity would refuse the
-- program.

import Prelude

%default total

data Handle : Type where
  MkHandle : Nat -> Handle

namespace Plain
  export
  size : List a -> Nat
  size = length

namespace Linear
  export
  size : (1 _ : Handle) -> Res Nat (const Handle)
  size (MkHandle n) = n # MkHandle n

twice : (1 _ : Handle) -> Res Nat (const Handle)
twice h = let n # h = size h in
          let m # h = size h in
          (n + m) # h

once : (1 _ : Handle) -> Res Nat (const Handle)
once h = let r = size h in r

close : (1 _ : Handle) -> ()
close (MkHandle _) = ()

-- What `f` gives of a fresh handle of size `k`, the handle closed.
measured : ((1 _ : Handle) -> Res Nat (const Handle)) -> Nat -> Nat
measured f k = let n # h = f (MkHandle k) in let () = close h in n

-- The size is read, a natural of any size, and both measures are one line.
main : IO ()
main = do
  line <- getLine
  let k = the Nat (cast line)
  putStrLn (show (measured twice k) ++ " " ++ show (measured once k))
