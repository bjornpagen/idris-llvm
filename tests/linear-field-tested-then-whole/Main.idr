-- case: open	o	1015\n2001\n
-- case: shut	s	1005\n2001\n
-- A match on a linear value whose clause tests a field the value holds at
-- many uses, and whose other clause gives the value on whole: the path that
-- gives it whole reads only the field it tested, and no field held once.
-- A lambda that captures a field held once captures that field, so the
-- other field passed beside it is no second use of the value.
module Main
import Prelude

data T : Type where
  L : T
  N : (1 l : T) -> Int -> T

data Mode = Open | Shut

data W : Type where
  MkW : (1 t : T) -> Mode -> W

data P : Type where
  MkP : (1 a : T) -> (1 b : T) -> P

sz : (1 t : T) -> Int -> Int
sz L acc = acc
sz (N l k) acc = sz l (acc + k)

-- the second clause gives on whole the value the first clause took apart
shut : (1 w : W) -> W
shut (MkW t Open) = MkW (N t 10) Shut
shut w = w

measure : (1 w : W) -> Int
measure (MkW t Open) = sz t 0
measure (MkW t Shut) = sz t 1000

-- the lambda captures a, and b is passed beside it
swapped : (1 p : P) -> P
swapped (MkP a b) = put (\x => MkP x a) b
  where
    put : (1 f : (1 _ : T) -> P) -> (1 x : T) -> P
    put f x = f x

-- the first tree's sum, then the second's after it a hundredfold
weighed : (1 a : T) -> (1 b : T) -> Int -> Int
weighed L b acc = sz b (acc * 100)
weighed (N l k) b acc = weighed l b (acc + k)

total2 : (1 p : P) -> Int
total2 (MkP a b) = weighed a b 0

-- 'o' reaches the first clause of shut, anything else the second.
main : IO ()
main = do
  c <- getChar
  let mode = if c == 'o' then Open else Shut
  printLn (measure (shut (MkW (N (N L 2) 3) mode)))
  printLn (total2 (swapped (MkP (N L 1) (N L 20))))
