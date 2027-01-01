-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2027 Bjorn Pagen
-- case: alias	alias\n7\nxy\n	before\n8:xy:xy 9:xy!:xy 10:xy:xy 10:xy:xy\n
-- case: separate	other\n0\nhello\n	before\n1:hello:hello 2:hello:hello 3:hello:hello 0:B!:B\n
-- case: large	alias\n4611686018427387903\nabc\n	before\n4611686018427387904:abc:abc 4611686018427387905:abc!:abc 4611686018427387906:abc:abc 4611686018427387906:abc:abc\n
-- case: overwritten	alias\n2\n\n	before\n	prog: fatal: Main.idr:45:30: cast of a non-finite Double\n	crashed non_finite_cast
-- case: indices	cells\n4\nabc\n	before\n4:abc:abc 6:abc:abc\n
module Main

import Data.Nat
import Linear.ST

%hide Prelude.(>>)
%default total

record Meter where
  constructor MkMeter
  ticks : Nat
  label, original : String
  limit : Int
  step : Nat

display : Meter -> String
display m = show m.ticks ++ ":" ++ m.label ++ ":" ++ m.original

-- The saved handle may refer to the same cell as ref.
-- The next read sees a write through this alias. The earlier
-- snapshot and base must keep their original fields.
exercise : Bool -> Nat -> String -> String
exercise same start text = runST (\s => do
  ref <- newSTRef (MkMeter start text text 0 1)
  modifySTRef ref ({ ticks $= S })
  snapshot <- readSTRef ref
  modifySTRef ref ({ ticks $= S })
  other <- newSTRef (MkMeter 0 "B" "B" 0 2)
  slot <- newSTRef (if same then ref else other)
  base <- readSTRef ref
  handle <- readSTRef slot
  rival <- readSTRef handle
  writeSTRef handle ({ label $= (++ "!") } rival)
  seen <- readSTRef ref
  writeSTRef ref ({ ticks $= (+ base.step) } base)
  -- This field is overwritten, but the cast still fails for empty input.
  m <- readSTRef ref
  writeSTRef ref ({ limit := prim__cast_DoubleInt (12.0 / cast (length m.label)) } m)
  latest <- readSTRef ref
  writeSTRef ref ({ limit := 0 } latest)
  current <- readSTRef ref
  through <- readSTRef handle
  pure (display snapshot ++ " " ++ display seen ++ " " ++ display current ++ " " ++ display through))

-- A shared array address alone cannot justify moving the loaded record.
differentSlots : Nat -> String -> String
differentSlots start text = runST (\s => do
  cells <- newSTArray 2 (MkMeter 0 "" "" 0 0)
  writeSTArray cells 0 (MkMeter start text text 0 1)
  old <- readSTArray cells 0
  writeSTArray cells 1 ({ ticks $= S } old)
  modifySTArray cells 1 ({ ticks $= S })
  a <- readSTArray cells 0
  b <- readSTArray cells 1
  pure (display a ++ " " ++ display b))

main : IO ()
main = do
  mode <- getLine
  start <- getLine
  text <- getLine
  _ <- putStrLn "before"
  putStrLn (if mode == "cells" then differentSlots (cast start) text
            else exercise (mode == "alias") (cast start) text)
