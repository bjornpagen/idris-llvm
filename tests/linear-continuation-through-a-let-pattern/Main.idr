-- expect-stdout: the continuation ran once\nand again through a second pattern\n
module Main

-- The prelude's binds of IO, in their shape: a pattern bound by `let`
-- desugars to a case block, whose environment holds a linear continuation.
-- The case block binds each variable of its environment as an as-pattern
-- over a wildcard, and the continuation stays usable, once, on the block's
-- right-hand side. Both shapes, over PrimIO (IO's constructor is the
-- prelude's own): the continuation applied at once (as prim__io_bind), and
-- its result taken apart by a second let-pattern (as io_bind's body).

import Prelude

bindPrim : (1 act : PrimIO a) -> (1 k : a -> PrimIO b) -> PrimIO b
bindPrim fn k w = let MkIORes x' w' = fn w in k x' w'

bindThen : (1 act : PrimIO a) -> (1 k : a -> PrimIO b) -> PrimIO b
bindThen fn k w = let MkIORes x' w' = fn w
                      MkIORes y w'' = k x' w' in
                      MkIORes y w''

main : IO ()
main = do
  primIO (bindPrim (toPrim (pure "the continuation ran once")) (\s => toPrim (putStrLn s)))
  primIO (bindThen (toPrim (pure "and again through a second pattern")) (\s => toPrim (putStrLn s)))
