-- case: byte-edges	\0\x7f\x80\xff\x01	0\n127\n128\n255\n1\n255\n
-- case: given	a\xc3\xa9Z	97\n195\n169\n90\n255\n255\n
-- case: no-input		255\n255\n255\n255\n255\n255\n
module Main

-- A program that uses only the Prelude, reading input with its getChar,
-- whose output alternates with its reads: bytes, not UTF-8 scalar values,
-- and 255 at the end of input.

import Prelude

echo : Int -> IO ()
echo 0 = pure ()
echo k = do
  c <- getChar
  printLn (ord c)
  echo (k - 1)

main : IO ()
main = echo 6
