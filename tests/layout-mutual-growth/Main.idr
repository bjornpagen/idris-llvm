-- expect: dependent field
-- message: recursive layout grows
module Main

mutual
  data A a = LastA a | MoreA (B (List a))
  data B b = LastB b | MoreB (A b)

headVal : A Int -> Int
headVal (LastA n) = n
headVal _ = 0

main : IO ()
main = printLn (headVal (LastA 42))
