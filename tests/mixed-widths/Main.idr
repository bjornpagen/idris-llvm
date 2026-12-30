-- expect-stdout: 110\n0\n-32768\n0\n-2147483648\n255\n32767\n18446744073709551615\n2147483647\n0\n-32768\n9223372036854775808\n-2147483648\n
module Main

import Prelude
import Prog

main : IO ()
main = do
  printLn Prog.result
  printLn (byte least)
  printLn (short least)
  printLn (word least)
  printLn (int least)
  printLn (byte greatest)
  printLn (short greatest)
  printLn (word greatest)
  printLn (int greatest)
  printLn (byte past)
  printLn (short past)
  printLn (word past)
  printLn (int past)
