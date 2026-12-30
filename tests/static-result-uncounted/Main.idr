-- case: g	g	greengreen\n
-- case: r	r	redred\n
-- case: x	x	blueblue\n
module Main

import Prelude

-- A function every value it returns of which is static data gives static
-- data: name's every way out yields a literal, or what name itself gives,
-- so its result is static and so is main's value of it, which nothing
-- counts though main passes it twice. name and output each call
-- themselves on one step of fuel, so each stays a function of its own.

data Colour = Red | Green | Blue

colourOf : Char -> Colour
colourOf 'r' = Red
colourOf 'g' = Green
colourOf _ = Blue

name : List () -> Colour -> String
name (_ :: k) c = name k c
name [] Red = "red"
name [] Green = "green"
name [] Blue = "blue"

output : List () -> String -> String -> IO ()
output (_ :: k) a b = output k a b
output [] a b = putStrLn (a ++ b)

main : IO ()
main = do
  c <- getChar
  let s = name [()] (colourOf c)
  output [()] s s
