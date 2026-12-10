-- expect: pragma, line 13
-- message: %start
module Main
import Prelude

-- `%start` names the expression a REPL session runs first. This compiler
-- runs no REPL, so the pragma is refused where it is written, never
-- ignored. Upstream's checker gives `%start` no meaning either: it stops
-- with "INTERNAL ERROR: %start not implemented" (its --check still exits
-- 0). So this is no program upstream runs, and the test holds this
-- compiler's answer, the strict subset's: a named `unsupported` refusal.

%start main

main : IO ()
main = putStrLn "main"
