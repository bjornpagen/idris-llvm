-- SPDX-License-Identifier: 0BSD
module Witness

import public Capture

%default total

binary : Nat -> List (List Bool)
binary Z = [[]]
binary (S k) =
  let tails = binary k in map (False ::) tails ++ map (True ::) tails

stripe : Nat -> Bool -> List Bool
stripe Z x = []
stripe (S k) x = x :: stripe k (not x)

export
examples : List (List Bool)
examples = concatMap binary [0, 1, 2, 3, 4, 5] ++
           [stripe 6 True, stripe 9 False, stripe 17 True]

digit : Bool -> Char
digit False = '0'
digit True = '1'

bits : List Bool -> String
bits xs = pack (map digit xs)

-- A dash denotes a projection outside the domain of the corresponding function.
heads : Packet Bool n -> String
heads Empty = "-|-"
heads p@(Cons _ Empty) = pack [digit (first p), '|', '-']
heads p@(Cons _ (Cons _ _)) = pack [digit (first p), '|', digit (second p)]

view : Front {a=Bool} p -> String
view Done = "E"
view (More x xs) = pack [digit x, ':'] ++ bits (forget xs)

positions : Packet a n -> List (Fin n)
positions Empty = []
positions (Cons _ xs) = FZ :: map FS (positions xs)

-- This deliberately constructs a changed spine while the original and callback remain live.
export
invert : Packet Bool n -> Packet Bool n
invert Empty = Empty
invert (Cons x xs) = Cons (not x) (invert xs)

nested : Packet Bool n -> Packet Bool n -> String
nested p changed =
  let row = Cons p (Cons changed (Cons (invert changed) (Cons p Empty)))
   in concatMap (\xs => "/" ++ bits (forget xs)) (forget row)

export
trace : List Bool -> Packet Bool n -> String
trace input p =
  let saved = capture p
      indices = positions p
      changed = invert p
   in bits input ++ "|" ++ show (size p) ++ "|" ++ heads p ++ "|" ++
      view (splitPacket p) ++ "|" ++ bits (map (\i => pick i p) indices) ++ "|" ++
      bits (forget changed) ++ "|" ++ bits (map saved.later indices) ++ "|" ++
      bits (forget saved.original) ++ "|" ++ bits (forget p) ++ "|" ++ nested p changed
