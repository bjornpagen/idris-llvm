module Main

-- Every run-time export of Prelude.IO (IO, HasIO, primIO, prim__getString via getEnv).

import Prelude
import System

record App a where
  constructor MkApp
  runApp : IO a

Functor App where map f (MkApp io) = MkApp (map f io)
Applicative App where
  pure x = MkApp (pure x)
  MkApp f <*> MkApp x = MkApp (f <*> x)
Monad App where MkApp x >>= k = MkApp (x >>= \a => runApp (k a))
HasIO App where liftIO = MkApp

greet : App Int
greet = do
  putStr "app: "
  name <- getLine
  putStrLn ("hello, " ++ name)
  c <- getChar
  putChar c
  putCharLn '!'
  print (the Int 1)
  putChar '\n'
  printLn [c, c]
  liftIO (pure (cast (length name)))

main : IO ()
main = do
  n <- runApp greet
  printLn n
  line <- getLine
  putStrLn ("io: " ++ line)
  c <- getChar
  printLn c
  liftIO {io = IO} (putStrLn "liftIO")
  liftIO1 (putStrLn "liftIO1")
  five <- primIO (toPrim (pure (the Int 5)))
  printLn five
  primIO1 (toPrim (putStrLn "primIO1"))
  ignore (setEnv "IDRIS_LLVM_IO" "held" True)
  held <- getEnv "IDRIS_LLVM_IO"
  printLn held