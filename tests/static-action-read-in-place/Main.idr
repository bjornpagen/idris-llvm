-- expect-stdout: static\n
module Main

import Prelude

-- An action of literals is static data, and so is every field read off
-- it: putStr's action holds the text, which running the action reads out
-- of it, so the text is static data by its type wherever a cast held the
-- action at a counted grade. Nothing counts it, takes it apart or
-- allocates it.
main : IO ()
main = putStr "static\n"
