-- expect-stdout: 2\n
module Main

import Prelude

-- `go`'s erased `let` binds `unwrap (wrapped xs)`, which the frontend reads
-- as an index where it binds it, at the sorts of `unwrap`'s binders:
-- `Wrap Nat`, a family nothing the program runs makes or names. The growth
-- check reads a compile-time value a `let` binds, and bounds it.
record Wrap a where
  constructor MkWrap
  unwrap : a

wrapped : List Nat -> Wrap Nat
wrapped [] = MkWrap 0
wrapped (x :: xs) = MkWrap (x + unwrap (wrapped xs))

go : (xs : List Nat) -> Nat
go xs = let 0 m = unwrap (wrapped xs) in length xs

main : IO ()
main = printLn (go [1, 2])
