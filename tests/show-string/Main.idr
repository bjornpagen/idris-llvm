-- expect-stdout: "x"\n"a\\nb\\tc\\\\d\\"e\\DEL"\n
module Main

import Prelude

-- `show` on a String quotes it and escapes as upstream's Prelude does
-- (showLitString, showLitChar): a quote and a backslash by a backslash, a
-- control character by its escape, DEL by name, any other character as it
-- is. Every character not escaped takes the default case of the escape
-- match, beside the cases the recursion's frames split around.
main : IO ()
main = do
  putStrLn (show "x")
  putStrLn (show "a\nb\tc\\d\"e\DEL")
