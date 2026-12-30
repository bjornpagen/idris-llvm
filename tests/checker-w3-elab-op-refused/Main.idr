-- expect: unsupported, line 16
-- message: unsupported elaborator operation
module Main

import Prelude
import Language.Reflection

%language ElabReflection
%default total

%macro
runImpure : Elab ()
runImpure = logMsg "elab" 0 "a script ran"

main : IO ()
main = let () = runImpure in putStrLn "unreached"
