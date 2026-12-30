-- case: 0	0	(0, 0)\n2\n
-- case: 2	2	(2, 2)\n4\n
-- case: 3	3	(3, 3)\n5\n
module Main

import Prelude

-- Each call goes to the version of its callee its own arguments ask for.
-- `len` is called on a list a row still holds, read again after the call,
-- and on a list built for the call and given away. The first call lends
-- the row's list and reaches the version of `len` that takes it as a view;
-- the second moves its list into the general version, which may take each
-- cell apart as it walks. With one convention for every caller, the moved
-- list made `len`'s parameter counted for both, and the first call passed
-- a counted copy of a list its row still held.

record Row where
  constructor MkRow
  label : Int
  cells : List Int

len : List Int -> Int -> Int
len [] n = n
len (_ :: xs) n = len xs (n + 1)

upto : Int -> List Int -> List Int
upto k acc = if k <= 0 then acc else upto (k - 1) (k :: acc)

main : IO ()
main = do
  c <- getChar
  let n = cast (ord c - ord '0')
  let r = MkRow n (upto n [])
  printLn (len (cells r) 0, label r)
  printLn (len (upto (n + 2) []) 0)
