-- expect-stdout: ['a', 'b', 'c']\nab\n
module Main

import Prelude
import Data.String

-- base's `rtrim` is `reverse . ltrim . reverse`, and `(.)` is given by a
-- value, so it is defined at its type's arity, three arguments. Each call
-- of it on known closures calls a copy keyed to those closures, which the
-- optimizer builds from `(.)`'s body as it stands; that body already calls
-- copies its own turn asked for in the same wave, so a copy holds a call of
-- a copy placed after it. That copy's unread parameters are dropped from
-- every call of it, the call in the copy built beside it among them.
-- `letters` views the string through `strM`, as string-view does.

covering
letters : String -> List Char
letters s with (strM s)
  letters "" | StrNil = []
  letters (strCons c cs) | StrCons c cs = c :: letters cs

main : IO ()
main = do
  printLn (letters "abc")
  putStrLn (rtrim "ab  ")
