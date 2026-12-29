-- SPDX-License-Identifier: 0BSD
module ListBaseline

%default total

baseline : List Bool -> List Bool
baseline xs = xs

main : IO ()
main = printLn (baseline [True, False, True])
