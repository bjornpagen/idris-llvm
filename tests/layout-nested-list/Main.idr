-- expect-stdout: 17\n
module Main

data Wrapper a = Stored a
data Rose a = Twig a | Branch (List (List (Wrapper (Rose a))))

-- The input and the children have different element types. The inner
-- tree reuses the same layout even though its path includes a wrapper.
readLeaf : List (List (Rose Int)) -> Int
readLeaf [[Branch [[Stored (Twig n)]]]] = n
readLeaf _ = 0

main : IO ()
main = printLn (readLeaf [[Branch [[Stored (Twig 17)]]]])
