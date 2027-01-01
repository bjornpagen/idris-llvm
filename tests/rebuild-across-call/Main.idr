-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2027 Bjorn Pagen
-- case: empty	0\nabc\n	abc!\nabc\nabc!!\n
-- case: shared	2\nxy\n	xy/xy/2 xy/xy/1 xy!\nxy/xy/2 xy/xy/1 xy\nxy/xy/2 xy/xy/1 xy!!\n
-- case: missing	257\n\n	missing\n
module Main

%default total

data Path = End String | Step String String String Path

build : Nat -> String -> Path
build Z s = End s
build (S n) s = Step s s (show (S n)) (build n s)

-- Three fields survive a recursive call. Two own the same string.
change : Path -> Maybe Path
change (End s) = if s == "" then Nothing else Just (End (s ++ "!"))
change (Step a b c rest) = do
  next <- change rest
  pure (Step a b c next)

render : Path -> String
render (End s) = s
render (Step a b c rest) = a ++ "/" ++ b ++ "/" ++ c ++ " " ++ render rest

main : IO ()
main = do
  count <- getLine
  word <- getLine
  let path = build (cast count) word
  Just changed <- pure (change path) | Nothing => putStrLn "missing"
  putStrLn (render changed)
  putStrLn (render path)
  Just final <- pure (change changed) | Nothing => putStrLn "missing"
  putStrLn (render final)
