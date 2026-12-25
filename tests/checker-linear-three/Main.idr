-- expect: elaboration
-- message: 3 uses of linear name x
module Main
data Three : Type where
  Pack : (1 a, b, c : Int) -> Three

build : (1 x : Int) -> Three
build x = Pack x x x

main : IO ()
main = let Pack a b c = build 2 in printLn (a + b + c)
