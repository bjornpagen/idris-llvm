module Main

-- Every run-time export of PrimIO (io_pure/bind, prim__io_pure/bind, toPrim/fromPrim, pointer casts).

import Prelude
import System.File

counted : Int -> PrimIO Int
counted n w = MkIORes (n * 2) w

nullity : AnyPtr -> (Int, Int)
nullity h =
  let p : Ptr Int = prim__castPtr h
  in (prim__nullAnyPtr (prim__forgetPtr p), prim__nullPtr p)

main : IO ()
main = do
  io_bind (io_pure (the Int 1)) printLn
  x <- fromPrim (counted 21)
  printLn x
  y <- fromPrim (prim__io_bind (prim__io_pure (the Int 3)) (\v => prim__io_pure (v + 1)))
  printLn y
  fromPrim (toPrim (putStrLn "toPrim"))
  z <- fromPrim (prim__io_bind (toPrim getLine) (\s => counted (cast (length s))))
  printLn z
  printLn (nullity prim__getNullAnyPtr)
  let FHandle input = stdin
  printLn (nullity input)