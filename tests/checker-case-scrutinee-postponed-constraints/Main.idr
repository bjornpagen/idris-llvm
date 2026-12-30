-- expect-stdout: 42\n0\n0\n-7\n0\nRight 0\nRight 0\nRight 2\nRight 4\nLeft "read"\n
module Main

-- Case blocks on a bind whose type is fixed only through constraints
-- postponed while its arguments are checked: `given`'s `Maybe String`
-- against the bind's `?m ?a` is outside the pattern fragment until the
-- search for `Monad ?m` fails on `m` and makes it invertible, which
-- happens when constraints are next solved, after the case has read its
-- scrutinee's type. The case solves the postponed constraints before it
-- gives the type up, and the type is `Maybe Integer`; read before them,
-- the type is `?m ?b`, and each definition would be refused: "Can't infer
-- type for case scrutinee". `parsed` is the same with a function of no
-- implicit argument: the bind alone fixes nothing sooner.
-- The stock Idris is patched for it (upstream/117-case-scrutinee-
-- postponed-constraints); the type checker has the change as its own
-- code, and this test checks it.

import Prelude
import Data.String
import Data.Fin

seed : Maybe String -> Integer
seed given =
  case given >>= parseInteger of
    Just s => s
    Nothing => 0

parse : String -> Maybe Integer
parse = parseInteger

parsed : Maybe String -> Integer
parsed given =
  case given >>= parse of
    Just s => s
    Nothing => 0

-- The bind waits for the conditional. The match knows the shape of Either
-- before it knows the type of got. The comparison needs the read's Int.
clipRead : HasIO io => Int -> io (Either String Int) -> io (Either String Int)
clipRead limit readResult = do
  res <- if limit == 0
           then pure {f = io} (Right {a = String} (the Int 0))
           else readResult
  liftIO (pure ())
  case res of
    Left err => pure (Left err)
    Right got => do
      let actual = if got < 0 then 0 else min got limit
      pure (Right actual)

main : IO ()
main = do
  printLn (seed (Just "42"))
  printLn (seed (Just "x"))
  printLn (seed Nothing)
  printLn (parsed (Just "-7"))
  printLn (parsed Nothing)
  printLn !(clipRead 0 (pure (Left "empty")))
  printLn !(clipRead 4 (pure (Right (-1))))
  printLn !(clipRead 4 (pure (Right 2)))
  printLn !(clipRead 4 (pure (Right 7)))
  printLn !(clipRead 4 (pure (Left "read")))
