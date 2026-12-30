-- case: 1000	1000\n	(3, "1000 109900000000000000000000")\n
-- case: 7	7\n	(3, "7 10600000000000000000000")\n
-- case: no-input		(3, "0 9900000000000000000000")\n
module Main

-- A constructor of 300 fields, each holding a counted word: a string, a
-- list and an integer past the small range, a hundred times over. The
-- release of its type gives up every one of its fields. Held three
-- times by a list and once more by a match, every reference is given up by
-- a drop of its type, and the program runs under the checked runtime, which
-- ends a run that touches a freed cell or returns with one still held; so it
-- prints what it read and returns.

import Prelude

readInt : IO Int
readInt = go 0
  where
    go : Int -> IO Int
    go acc = do
      c <- getChar
      if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

data Wide = MkWide
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer
  String (List Int) Integer

-- Each field made from n: a string, a one-element list and an integer
-- of 10^20 times n + k, past the small range for every n.
make : Int -> Wide
make n = MkWide
  (show (n + 0)) [n + 0] (cast (n + 0) * 100000000000000000000)
  (show (n + 1)) [n + 1] (cast (n + 1) * 100000000000000000000)
  (show (n + 2)) [n + 2] (cast (n + 2) * 100000000000000000000)
  (show (n + 3)) [n + 3] (cast (n + 3) * 100000000000000000000)
  (show (n + 4)) [n + 4] (cast (n + 4) * 100000000000000000000)
  (show (n + 5)) [n + 5] (cast (n + 5) * 100000000000000000000)
  (show (n + 6)) [n + 6] (cast (n + 6) * 100000000000000000000)
  (show (n + 7)) [n + 7] (cast (n + 7) * 100000000000000000000)
  (show (n + 8)) [n + 8] (cast (n + 8) * 100000000000000000000)
  (show (n + 9)) [n + 9] (cast (n + 9) * 100000000000000000000)
  (show (n + 10)) [n + 10] (cast (n + 10) * 100000000000000000000)
  (show (n + 11)) [n + 11] (cast (n + 11) * 100000000000000000000)
  (show (n + 12)) [n + 12] (cast (n + 12) * 100000000000000000000)
  (show (n + 13)) [n + 13] (cast (n + 13) * 100000000000000000000)
  (show (n + 14)) [n + 14] (cast (n + 14) * 100000000000000000000)
  (show (n + 15)) [n + 15] (cast (n + 15) * 100000000000000000000)
  (show (n + 16)) [n + 16] (cast (n + 16) * 100000000000000000000)
  (show (n + 17)) [n + 17] (cast (n + 17) * 100000000000000000000)
  (show (n + 18)) [n + 18] (cast (n + 18) * 100000000000000000000)
  (show (n + 19)) [n + 19] (cast (n + 19) * 100000000000000000000)
  (show (n + 20)) [n + 20] (cast (n + 20) * 100000000000000000000)
  (show (n + 21)) [n + 21] (cast (n + 21) * 100000000000000000000)
  (show (n + 22)) [n + 22] (cast (n + 22) * 100000000000000000000)
  (show (n + 23)) [n + 23] (cast (n + 23) * 100000000000000000000)
  (show (n + 24)) [n + 24] (cast (n + 24) * 100000000000000000000)
  (show (n + 25)) [n + 25] (cast (n + 25) * 100000000000000000000)
  (show (n + 26)) [n + 26] (cast (n + 26) * 100000000000000000000)
  (show (n + 27)) [n + 27] (cast (n + 27) * 100000000000000000000)
  (show (n + 28)) [n + 28] (cast (n + 28) * 100000000000000000000)
  (show (n + 29)) [n + 29] (cast (n + 29) * 100000000000000000000)
  (show (n + 30)) [n + 30] (cast (n + 30) * 100000000000000000000)
  (show (n + 31)) [n + 31] (cast (n + 31) * 100000000000000000000)
  (show (n + 32)) [n + 32] (cast (n + 32) * 100000000000000000000)
  (show (n + 33)) [n + 33] (cast (n + 33) * 100000000000000000000)
  (show (n + 34)) [n + 34] (cast (n + 34) * 100000000000000000000)
  (show (n + 35)) [n + 35] (cast (n + 35) * 100000000000000000000)
  (show (n + 36)) [n + 36] (cast (n + 36) * 100000000000000000000)
  (show (n + 37)) [n + 37] (cast (n + 37) * 100000000000000000000)
  (show (n + 38)) [n + 38] (cast (n + 38) * 100000000000000000000)
  (show (n + 39)) [n + 39] (cast (n + 39) * 100000000000000000000)
  (show (n + 40)) [n + 40] (cast (n + 40) * 100000000000000000000)
  (show (n + 41)) [n + 41] (cast (n + 41) * 100000000000000000000)
  (show (n + 42)) [n + 42] (cast (n + 42) * 100000000000000000000)
  (show (n + 43)) [n + 43] (cast (n + 43) * 100000000000000000000)
  (show (n + 44)) [n + 44] (cast (n + 44) * 100000000000000000000)
  (show (n + 45)) [n + 45] (cast (n + 45) * 100000000000000000000)
  (show (n + 46)) [n + 46] (cast (n + 46) * 100000000000000000000)
  (show (n + 47)) [n + 47] (cast (n + 47) * 100000000000000000000)
  (show (n + 48)) [n + 48] (cast (n + 48) * 100000000000000000000)
  (show (n + 49)) [n + 49] (cast (n + 49) * 100000000000000000000)
  (show (n + 50)) [n + 50] (cast (n + 50) * 100000000000000000000)
  (show (n + 51)) [n + 51] (cast (n + 51) * 100000000000000000000)
  (show (n + 52)) [n + 52] (cast (n + 52) * 100000000000000000000)
  (show (n + 53)) [n + 53] (cast (n + 53) * 100000000000000000000)
  (show (n + 54)) [n + 54] (cast (n + 54) * 100000000000000000000)
  (show (n + 55)) [n + 55] (cast (n + 55) * 100000000000000000000)
  (show (n + 56)) [n + 56] (cast (n + 56) * 100000000000000000000)
  (show (n + 57)) [n + 57] (cast (n + 57) * 100000000000000000000)
  (show (n + 58)) [n + 58] (cast (n + 58) * 100000000000000000000)
  (show (n + 59)) [n + 59] (cast (n + 59) * 100000000000000000000)
  (show (n + 60)) [n + 60] (cast (n + 60) * 100000000000000000000)
  (show (n + 61)) [n + 61] (cast (n + 61) * 100000000000000000000)
  (show (n + 62)) [n + 62] (cast (n + 62) * 100000000000000000000)
  (show (n + 63)) [n + 63] (cast (n + 63) * 100000000000000000000)
  (show (n + 64)) [n + 64] (cast (n + 64) * 100000000000000000000)
  (show (n + 65)) [n + 65] (cast (n + 65) * 100000000000000000000)
  (show (n + 66)) [n + 66] (cast (n + 66) * 100000000000000000000)
  (show (n + 67)) [n + 67] (cast (n + 67) * 100000000000000000000)
  (show (n + 68)) [n + 68] (cast (n + 68) * 100000000000000000000)
  (show (n + 69)) [n + 69] (cast (n + 69) * 100000000000000000000)
  (show (n + 70)) [n + 70] (cast (n + 70) * 100000000000000000000)
  (show (n + 71)) [n + 71] (cast (n + 71) * 100000000000000000000)
  (show (n + 72)) [n + 72] (cast (n + 72) * 100000000000000000000)
  (show (n + 73)) [n + 73] (cast (n + 73) * 100000000000000000000)
  (show (n + 74)) [n + 74] (cast (n + 74) * 100000000000000000000)
  (show (n + 75)) [n + 75] (cast (n + 75) * 100000000000000000000)
  (show (n + 76)) [n + 76] (cast (n + 76) * 100000000000000000000)
  (show (n + 77)) [n + 77] (cast (n + 77) * 100000000000000000000)
  (show (n + 78)) [n + 78] (cast (n + 78) * 100000000000000000000)
  (show (n + 79)) [n + 79] (cast (n + 79) * 100000000000000000000)
  (show (n + 80)) [n + 80] (cast (n + 80) * 100000000000000000000)
  (show (n + 81)) [n + 81] (cast (n + 81) * 100000000000000000000)
  (show (n + 82)) [n + 82] (cast (n + 82) * 100000000000000000000)
  (show (n + 83)) [n + 83] (cast (n + 83) * 100000000000000000000)
  (show (n + 84)) [n + 84] (cast (n + 84) * 100000000000000000000)
  (show (n + 85)) [n + 85] (cast (n + 85) * 100000000000000000000)
  (show (n + 86)) [n + 86] (cast (n + 86) * 100000000000000000000)
  (show (n + 87)) [n + 87] (cast (n + 87) * 100000000000000000000)
  (show (n + 88)) [n + 88] (cast (n + 88) * 100000000000000000000)
  (show (n + 89)) [n + 89] (cast (n + 89) * 100000000000000000000)
  (show (n + 90)) [n + 90] (cast (n + 90) * 100000000000000000000)
  (show (n + 91)) [n + 91] (cast (n + 91) * 100000000000000000000)
  (show (n + 92)) [n + 92] (cast (n + 92) * 100000000000000000000)
  (show (n + 93)) [n + 93] (cast (n + 93) * 100000000000000000000)
  (show (n + 94)) [n + 94] (cast (n + 94) * 100000000000000000000)
  (show (n + 95)) [n + 95] (cast (n + 95) * 100000000000000000000)
  (show (n + 96)) [n + 96] (cast (n + 96) * 100000000000000000000)
  (show (n + 97)) [n + 97] (cast (n + 97) * 100000000000000000000)
  (show (n + 98)) [n + 98] (cast (n + 98) * 100000000000000000000)
  (show (n + 99)) [n + 99] (cast (n + 99) * 100000000000000000000)

-- The first field and the last.
ends : Wide -> String
ends (MkWide first _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ last) = first ++ " " ++ show last

main : IO ()
main = do
  n <- readInt
  let w = make n
  printLn (length [w, w, w], ends w)
