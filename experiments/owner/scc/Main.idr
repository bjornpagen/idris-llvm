module Main
import ExitChecks
import CycleChecks

%default total

main : IO ()
main = do
  verifyExits
  verifyCycles
