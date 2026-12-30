-- expect-stdout: [233, 8364, 128512, 65533]\n
module Main
import Prelude

-- Characters of two, three and four bytes: é € 😀
main : IO ()
main = printLn (map ord (unpack "é€😀�"))
