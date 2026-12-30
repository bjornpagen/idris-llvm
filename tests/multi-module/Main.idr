-- expect-stdout: hello, world\n10\n0\n
module Main

import Prelude
import Greeting
import Counter

main : IO ()
main = do
  greet "world"
  putStrLn (prim__cast_IntString (count 5))
  putStrLn (prim__cast_IntString (count 0))
