module Main

-- Inputs cross both immediate boundaries through the runtime decimal parser.
cases : IO ()
cases = do
  a <- getLine
  if a == "" then pure () else do
    b <- getLine
    let x = the Integer (cast a)
        y = the Integer (cast b)
    putStrLn (show (x + y) ++ " " ++ show (x - y)
          ++ " " ++ show (x * y) ++ " " ++ show (prim__negate_Integer x))
    cases

main : IO ()
main = cases
