-- case: no-input		7000002\n
-- case: one-more	x\n	7000009\n
module Main

-- The text of a value nested a million deep: each level's is its
-- constructor's name before the text of the level inside it, in
-- parentheses, `"(" ++ "Wrap " ++ showPrec App n ++ ")"`. A concatenation
-- at each level copies the text of every level inside it, about
-- 3.5 * 10^12 bytes here, which no run finishes within its step limit;
-- written by the levels' writer into one builder, each level's pieces after
-- the last, it is built once. The depth is read, so no compile can fold
-- the text away.

import Prelude

data Nest = Leaf | Wrap Nest

Show Nest where
  showPrec d Leaf = "Leaf"
  showPrec d (Wrap n) = showParens (d >= App) ("Wrap " ++ showPrec App n)

nest : Nat -> Nest
nest Z = Leaf
nest (S k) = Wrap (nest k)

main : IO ()
main = do
  line <- getLine
  printLn (length (show (nest (1000000 + length line))))
