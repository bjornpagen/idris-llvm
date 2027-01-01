-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2027 Bjorn Pagen
-- case: zero	\n	L:L:\n
-- case: one	a\n	Ra:La:a\n
-- case: two	xy\n	Lxy:Lxy:xy\n
-- case: three	cat\n	Rcat:Lcat:cat\n
-- case: stop	end\n	Lend:Lend:end\n
-- case: five	hello\n	Rhello:Lhello:hello\n
module Main

import Linear.ST

%hide Prelude.(>>)
%default total

flipSide : Either String String -> Either String String
flipSide (Left x) = Right x
flipSide (Right x) = Left x

render : Either String String -> String
render (Left x) = "L" ++ x
render (Right x) = "R" ++ x

-- Read after each update. Keep the result of the first walk alive while
-- running the action a second time on the same reference.
walk : STRef s (Either String String) -> Nat -> ST s (Either String String)
walk ref Z = readSTRef ref
walk ref (S n) = do
  modifySTRef ref flipSide
  value <- readSTRef ref
  case value of
    Left "end" => pure value
    _ => walk ref n

check : String -> String
check x = runST (\s => do
  ref <- newSTRef (Left x)
  let act = walk ref (length x)
  first <- act
  second <- act
  pure (render first ++ ":" ++ render second ++ ":" ++ x))

main : IO ()
main = putStrLn (check !getLine)
