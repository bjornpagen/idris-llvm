-- expect-stdout: inf\n-inf\nnan\ninf\n5e-324\n-5e-324\n1e-323\n2.225073858507201e-308\n2.2250738585072014e-308\n1.7976931348623157e308\n
module Main

import Prelude
import Prog

partial
main : IO ()
main = do
  traverse_ putStrLn Prog.specials
  traverse_ putStrLn Prog.ends
