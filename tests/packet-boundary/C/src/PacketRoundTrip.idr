-- SPDX-License-Identifier: 0BSD
module Main

import Sequence

%default total

main : IO ()
main = printLn (forget (remember [True, False, True]))
