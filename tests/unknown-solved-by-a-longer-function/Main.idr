-- expect-stdout: top down down\n
module Main

-- A number is a function here, and a type indexed by one asks for numbers
-- that only a function can fill in: `down` and `top` leave `n` out, and it
-- is solved by \r, z, s => ..., which takes more arguments than `n` was
-- given. Such a solution is well typed, and so is its use.

Num : Type
Num = (r : Type) -> r -> (r -> r) -> r

suc : Num -> Num
suc = \n, r, z, s => s (n r z s)

At : Num -> Type
At = \n => (F : Num -> Type) -> ({n : _} -> F (suc n)) -> ({n : _} -> F (suc n) -> F n) -> F n

top : {n : _} -> At (suc n)
top = \f, top, down => top

down : {n : _} -> At (suc n) -> At n
down = \t, f, top, down => down (t f top down)

twice : {n : _} -> At n
twice = down (down top)

main : IO ()
main = putStrLn (twice {n = \_, z, _ => z} (\_ => String) "top" (++ " down"))
