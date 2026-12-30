-- case: byte-195	\xc3	(\xc3\x83\xc3\x83)\n
-- case: byte-97	a	(aa)\n
-- case: no-input		(\xc3\xbf\xc3\xbf)\n
module Main

-- base's fastConcat and pack, each of a list the program writes out: a
-- list's cells are built only for the concatenation to read, so its
-- elements are the text's pieces, in order, and no cell is built. The
-- line is then its pieces written to the output, the character read
-- among them, and nothing is allocated. getChar reads a byte as the
-- character of that number, written in UTF-8; on empty stdin the
-- Prelude's getChar returns character 255, U+00FF (C3 BF).

import Prelude

line : Char -> String
line c = fastConcat ["(", pack [c, c], ")"]

main : IO ()
main = do
  c <- getChar
  putStrLn (line c)
