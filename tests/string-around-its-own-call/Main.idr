-- case: no-input		4000001\n
-- case: one-more	x\n	4000003\n
module Main

-- The text of a nest two million deep, each level its own call's text in
-- parentheses: `render (S k) = "(" ++ render k ++ ")"`. Each level writes
-- ")" after its own call, so the call returns to the level and runs on
-- idr-frames' stack: the level's writer passes its builder to the call and
-- takes it back from the base frame's slot. A concatenation at each level
-- copies the text of every level inside it, about 4 * 10^12 bytes here,
-- which no run finishes within its step limit; written into one builder,
-- each level's pieces after the last, it is built once. The depth is read,
-- so no compile can fold the text away.

import Prelude

render : Nat -> String
render Z = "."
render (S k) = "(" ++ render k ++ ")"

main : IO ()
main = do
  line <- getLine
  printLn (length (render (2000000 + length line)))
