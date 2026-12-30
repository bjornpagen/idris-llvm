-- stdin: abc\n
-- expect-stdout: abc\nnone\nabc\n
module Main

import Prelude
import Data.Maybe
import Data.SortedMap
import Data.SortedMap.Dependent
import Decidable.Equality

-- Dependent maps whose values' type a closed lambda computes from the
-- run-time key, one representation for every key: `lookupPrecise` hands
-- the family to its case blocks as it was given, and they apply it to the
-- key.
record Reading (held : Nat) where
  constructor MkReading
  text : String

Readings : Type
Readings = SortedDMap Nat (\held => SortedMap String (Reading held))

Texts : Type
Texts = SortedDMap Nat (\_ => String)

reading : (held : Nat) -> String -> Readings -> Maybe (Reading held)
reading held key table = lookupPrecise held table >>= lookup key

main : IO ()
main = do
  line <- getLine
  let held = length line
  let readings = the Readings (Dependent.insert held (SortedMap.insert "a" (MkReading line) empty) Dependent.empty)
  let texts = the Texts (Dependent.insert held line Dependent.empty)
  putStrLn (maybe "none" text (reading held "a" readings))
  putStrLn (maybe "none" text (reading (S held) "a" readings))
  putStrLn (fromMaybe "none" (lookupPrecise held texts))
