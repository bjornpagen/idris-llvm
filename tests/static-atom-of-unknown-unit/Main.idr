-- case: halt	ah	1\n
-- case: pause	bp	3\n
module Main

import Prelude

-- A constructor none of whose fields takes a word is its family's atom:
-- its value is its tag, and its one cell is static data, whatever value of
-- such a field it is built of. Step holds itself, so it is laid out in
-- cells; Halt and Pause each hold a unit, which takes no word, so each is
-- an atom. The unit each is built of is read off a pair the first byte
-- picks, which no fold knows, so neither construction is a constant: only
-- the layout says it builds no cell. stepsOf calls itself, so it is a
-- function of its own and the step reaches it as a value. Nothing is
-- allocated on the heap.

data Step = Halt () | Pause () | Then Step

stepsOf : Step -> Int
stepsOf (Halt _) = 0
stepsOf (Pause _) = 1
stepsOf (Then s) = 1 + stepsOf s

main : IO ()
main = do
  c <- getChar
  d <- getChar
  let p = if c == 'a' then ((), 1) else ((), 2)
  printLn (snd p + stepsOf (if d == 'h' then Halt (fst p) else Pause (fst p)))
