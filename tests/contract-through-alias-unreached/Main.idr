-- expect-stdout: contracts hold\n
-- Every loaded registry entry is checked against its definition's type
-- in normal form, whether or not the program reaches the definition. Two
-- such types are spelled through aliases this program never names: base's
-- `decEq` on `Int` gives `Dec (x === y)`, where `x === y` is `Equal x y`,
-- and `System.File.Virtual.prim__stdin` is a `FilePtr`, which is `AnyPtr`.
-- Each contract states the type the alias stands for, so the program
-- compiles: a type the frontend compares is normalised with every
-- definition it reaches, the aliases among them.
module Main

import Prelude
import Decidable.Equality
import System.File

main : IO ()
main = putStrLn "contracts hold"
