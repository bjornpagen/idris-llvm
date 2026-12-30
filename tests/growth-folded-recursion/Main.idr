-- expect-stdout: [Just 11, Just 21, Just 31, Just 41, Nothing]\nJust 31\n
module Main

import Prelude
import Data.DPair
import Control.Monad.Identity
import Lookup

-- A map traversed at Identity and at IO, each value raised by one: the
-- program compiles, and every key holds its value raised.

raised : Map Int -> Map Int
raised m = case runIdentity (traverseAlike {p = id} {q = (+ 1)} {e = String} (\x => Id (Right (Element (x + 1) Refl))) m) of
  Left _ => Empty
  Right (Element m' _) => m'

main : IO ()
main = do
  let m = M 2 (Branch (Branch (Leaf 1 10) 1 (Leaf 2 20)) 2 (Branch (Leaf 3 30) 3 (Leaf 4 40)))
  printLn (map (\k => lookup k (raised m)) [1, 2, 3, 4, 5])
  Right (Element m' _) <- traverseAlike {p = id} {q = (+ 1)} {e = String} (\x => pure (Right (Element (x + 1) Refl))) m
    | Left err => putStrLn err
  printLn (lookup 3 m')
