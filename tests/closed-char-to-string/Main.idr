-- expect-stdout: \xc3\xa9\n\0\n\x7f\n\xc2\x80\n\xdf\xbf\n\xe0\xa0\x80\n\xef\xbf\xbf\n\xf0\x90\x80\x80\n\xf4\x8f\xbf\xbf\n
module Main

import Prelude
import Prog

main : IO ()
main = do
  putStrLn Prog.eAcute
  traverse_ putStrLn Prog.ends
