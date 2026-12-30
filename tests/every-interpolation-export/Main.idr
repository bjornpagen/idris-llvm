-- expect-stdout: plain\n\nhello, world\nworldworld\nnested <world> and empty  end\nescapes tab\there \\{not interpolated}\nred, green and blue\nblue\nmoss (green)\nswatch: brick world (red)\nvoid kept out!\neither\n[red][blue][green]\n
module Main

-- Every run-time export of Prelude.Interpolation (String, Void, declared, MkInterpolation).

import Prelude

data Colour = Red | Green | Blue

Interpolation Colour where
  interpolate Red = "red"
  interpolate Green = "green"
  interpolate Blue = "blue"

record Swatch where
  constructor MkSwatch
  colour : Colour
  name : String

swatchInterpolation : Interpolation Swatch
swatchInterpolation = MkInterpolation (\s => "\{name s} (\{colour s})")

noVoid : Either Void String -> String
noVoid (Left v) = "never \{v}"
noVoid (Right s) = "\{s}!"

voidOrString : Either Void String -> String
voidOrString = either interpolate interpolate

main : IO ()
main = do
  let who = "world"
  putStrLn (interpolate "plain")
  putStrLn (interpolate "")
  putStrLn "hello, \{who}"
  putStrLn "\{who}\{who}"
  putStrLn "nested \{"<\{who}>"} and empty \{""} end"
  putStrLn "escapes \{"tab\there"} \\{not interpolated}"
  putStrLn "\{Red}, \{Green} and \{Blue}"
  putStrLn (interpolate Blue)
  putStrLn (interpolate @{swatchInterpolation} (MkSwatch Green "moss"))
  putStrLn "swatch: \{interpolate @{swatchInterpolation} (MkSwatch Red "brick \{who}")}"
  putStrLn (noVoid (Right "void kept out"))
  putStrLn (voidOrString (Right "either"))
  putStrLn (concat (map (\c => "[\{c}]") [Red, Blue, Green]))