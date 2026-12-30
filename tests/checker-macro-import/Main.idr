-- expect-stdout: ledger.accounts.balance\n
module Main

import Columns

%language ElabReflection

%macro
column : String -> Elab String
column "" = fail "a column needs a name"
column name = do
  MkFC _ _ _ <- getFC | _ => fail "missing column location"
  syntax <- quote name
  check syntax

-- The last argument belongs to the function returned by the installed macro.
main : IO ()
main = putStrLn (qualify {schema = "ledger"} "accounts" (column "balance"))
