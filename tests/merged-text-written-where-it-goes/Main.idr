-- case: byte-97	a	[yes]\n
-- case: byte-98	b	[no: b]\n
-- case: no-input		[no: \xc3\xbf]\n
module Main

-- A line whose middle is an if: the string the if gives is read only as a
-- piece of the line, so each branch writes its own text to the output
-- where the line goes, after the line's pieces before it, and no string is
-- built for the if; the character read is among the pieces. getChar reads
-- a byte as the character of that number, written in UTF-8; on empty
-- stdin the Prelude's getChar returns character 255, U+00FF (C3 BF).

import Prelude

main : IO ()
main = do
  c <- getChar
  putStrLn ("[" ++ (if c == 'a' then "yes" else "no: " ++ pack [c]) ++ "]")
