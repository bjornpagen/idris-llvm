-- expect-stdout: local text\nB7\n
module Main

%default total

prim__putStr : String -> IO ()
prim__putStr s = putStrLn ("local " ++ s)

prim__putChar : Char -> IO ()
prim__putChar c = putChar (if c == 'A' then 'B' else '?')

prim__getStr : IO String
prim__getStr = pure "text"

prim__getChar : IO Char
prim__getChar = pure 'A'

prim__exit : Int -> IO ()
prim__exit n = printLn n

main : IO ()
main = do
  s <- Main.prim__getStr
  c <- Main.prim__getChar
  Main.prim__putStr s
  Main.prim__putChar c
  Main.prim__exit 7
