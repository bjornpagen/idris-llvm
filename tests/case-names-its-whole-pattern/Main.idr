-- expect-stdout: b/c\nc\n5\n
module Main

%default total

data Path = In String Path | End String

-- A case that names the whole of what it matches, `whole@(In dir rest)`,
-- gives the case inside it that value under two names. Reading the inner
-- one's patterns through them ends, and a call on a part of the value stays
-- a call on a part of it however deep the cases stand.
upTo : String -> Path -> Path
upTo stop path = case path of
  whole@(In dir rest) => if dir == stop then whole else upTo stop rest
  _ => path

steps : Path -> Nat -> Nat
steps path n = case path of
  whole@(In dir rest) => case n of
    Z => 0
    S k => if dir == "skip" then steps rest n else S (steps rest k)
  End _ => n

render : Path -> String
render (In dir rest) = dir ++ "/" ++ render rest
render (End file) = file

main : IO ()
main = do
  let path = In "a" (In "skip" (In "b" (End "c")))
  putStrLn (render (upTo "b" path))
  putStrLn (render (upTo "none" path))
  printLn (steps path 5)
