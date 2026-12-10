module Main

import Prelude

-- A top-level suspended action that runs itself again: one program cell,
-- forced where main first runs it, its value computed once. The
-- continuation that runs it again runs only once that cell is forced, so
-- it reads the cell with no test of its state; and it runs the action in
-- tail position, so a run of any length grows no stack.
loop : Lazy (IO ())
loop = do
  c <- getChar
  if c == 'x' then loop else putStrLn "done"

main : IO ()
main = loop
