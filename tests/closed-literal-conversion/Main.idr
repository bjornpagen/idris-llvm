-- expect-stdout: 0\n12.886856079101562\n[12, -16, -9223372036854775808, 1000, 0]\n0.1\n0.001\n9.999e-4\n1e10\n9999999999.0\n1e21\n
module Main

import Prelude
import Prog

main : IO ()
main = do
  printLn (number Prog.viaString)
  putStrLn Prog.viaDouble
  printLn (map number Prog.viaStrings)
  traverse_ putStrLn Prog.viaDoubles
