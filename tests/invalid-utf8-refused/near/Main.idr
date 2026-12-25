module Main
import Prelude

-- Characters of two, three and four bytes: é € 😀
main : IO ()
main = printLn (map ord (unpack "é€😀�"))
