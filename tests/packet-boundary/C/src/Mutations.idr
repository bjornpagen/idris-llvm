-- SPDX-License-Identifier: 0BSD
module Mutations

import Witness

%default total

swap : List a -> List a
swap (x :: y :: xs) = y :: x :: xs
swap xs = xs

-- Keep the input label independent of the deliberately wrong observations.
controls : List Bool -> IO ()
controls xs = do
  putStrLn (trace xs (remember (reverse xs)))
  putStrLn (trace xs (remember (swap xs)))
  putStrLn (trace xs (invert (remember xs)))

main : IO ()
main = traverse_ controls examples
