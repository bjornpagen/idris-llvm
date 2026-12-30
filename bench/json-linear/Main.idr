-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

-- JSON and arithmetic expressions over linear parser combinators in the
-- manner of typed algebraic parsing: nothing backtracks inside a parse, a
-- parser carries the set of bytes it may start with and whether it
-- accepts nothing, and a choice reads one byte of lookahead, held beside
-- the input. The input is all of stdin, read once into a buffer, frozen in
-- place behind a quantity-1 handle (Linear.Bytes) and parsed line by line
-- with no copy; only a line that is no JSON value is read again, from its
-- start, as an expression. The same lines and summary as json-hand, which
-- parses them by hand, and json-comb, whose combinators backtrack.

import Prelude
import Data.Buffer
import System.File
import Linear.Notation
import Array
import Linear.Bytes

%default covering

------------------------------------------------------------------------------
-- The combinators
------------------------------------------------------------------------------

data St : (0 r : Type) -> (0 n : Nat) -> Type where
  AtEnd : (pos : Nat) -> (1 input : Bytes r n) -> St r n
  At : (c : Bits8) -> (pos : Nat) -> (1 input : Bytes r n) -> St r n

data LRes : (0 r : Type) -> (0 n : Nat) -> Type -> Type where
  LFail : (1 st : St r n) -> LRes r n a
  LOk : a -> (1 st : St r n) -> LRes r n a

record LP (0 r : Type) (0 n : Nat) (a : Type) where
  constructor MkLP
  firstSet : Bits8 -> Bool
  nullable : Bool
  runLP : (1 _ : St r n) -> LRes r n a

atByte : (pos : Nat) -> (1 _ : Peeked r n Bits8 pos) -> St r n
atByte pos (End input) = AtEnd pos input
atByte pos (Holds input b _) = At b pos input

advance : Nat -> (1 _ : Bytes r n) -> St r n
advance pos input = atByte pos (peek input pos)

release : (1 _ : St r n) -> Bytes r n
release (AtEnd _ input) = input
release (At _ _ input) = input

satisfyRun : (Bits8 -> Bool) -> (1 _ : St r n) -> LRes r n Bits8
satisfyRun _ (AtEnd pos input) = LFail (AtEnd pos input)
satisfyRun f (At c pos input) = if f c then LOk c (advance (S pos) input) else LFail (At c pos input)

satisfy : (Bits8 -> Bool) -> LP r n Bits8
satisfy f = MkLP f False (satisfyRun f)

pureLP : a -> LP r n a
pureLP x = MkLP (const False) True (LOk x)

mapRes : (a -> b) -> (1 _ : LRes r n a) -> LRes r n b
mapRes _ (LFail st) = LFail st
mapRes f (LOk x st) = LOk (f x) st

mapLP : (a -> b) -> LP r n a -> LP r n b
mapLP f p = MkLP p.firstSet p.nullable (\st => mapRes f (p.runLP st))

apRes : LP r n a -> (1 _ : LRes r n (a -> b)) -> LRes r n b
apRes _ (LFail st) = LFail st
apRes q (LOk f st) = mapRes f (q.runLP st)

ap : LP r n (a -> b) -> LP r n a -> LP r n b
ap p q = MkLP (\c => p.firstSet c || (p.nullable && q.firstSet c))
              (p.nullable && q.nullable) (\st => apRes q (p.runLP st))

seqL : LP r n a -> LP r n b -> LP r n a
seqL p q = ap (mapLP (\x, _ => x) p) q

seqR : LP r n a -> LP r n b -> LP r n b
seqR p q = ap (mapLP (\_, y => y) p) q

-- The one byte of lookahead chooses: the parser that may start with it,
-- else the one that accepts nothing.
altRun : LP r n a -> LP r n a -> (1 _ : St r n) -> LRes r n a
altRun p q (AtEnd pos input) =
  (if p.nullable then p.runLP else q.runLP) (AtEnd pos input)
altRun p q (At c pos input) =
  if p.firstSet c then p.runLP (At c pos input)
  else if q.firstSet c then q.runLP (At c pos input)
  else (if p.nullable then p.runLP else q.runLP) (At c pos input)

alt : LP r n a -> LP r n a -> LP r n a
alt p q = MkLP (\c => p.firstSet c || q.firstSet c) (p.nullable || q.nullable) (altRun p q)

mutual
  manyGo : LP r n a -> SnocList a -> (1 _ : St r n) -> LRes r n (List a)
  manyGo p acc (AtEnd pos input) = LOk (acc <>> []) (AtEnd pos input)
  manyGo p acc (At c pos input) =
    if p.firstSet c then manyStep p acc (p.runLP (At c pos input))
    else LOk (acc <>> []) (At c pos input)

  manyStep : LP r n a -> SnocList a -> (1 _ : LRes r n a) -> LRes r n (List a)
  manyStep p acc (LFail st) = LFail st
  manyStep p acc (LOk x st) = manyGo p (acc :< x) st

many : LP r n a -> LP r n (List a)
many p = MkLP p.firstSet True (manyGo p [<])

some : LP r n a -> LP r n (List a)
some p = ap (mapLP (::) p) (many p)

sepBy : LP r n a -> LP r n s -> LP r n (List a)
sepBy p sep = alt (ap (mapLP (::) p) (many (seqR sep p))) (pureLP [])

between : LP r n o -> LP r n c -> LP r n a -> LP r n a
between o c p = seqL (seqR o p) c

------------------------------------------------------------------------------
-- JSON and expressions
------------------------------------------------------------------------------

data JSON = JNull | JBool Bool | JNum Integer | JStr | JArr (List JSON) | JObj (List JSON)

isBlank : Bits8 -> Bool
isBlank b = b == 32 || b == 9 || b == 13

isDigitByte : Bits8 -> Bool
isDigitByte b = b >= 48 && b <= 57

spaces : LP r n ()
spaces = mapLP (const ()) (many (satisfy isBlank))

token : LP r n a -> LP r n a
token p = seqL p spaces

symbol : Bits8 -> LP r n Bits8
symbol c = token (satisfy (== c))

word : List Bits8 -> LP r n ()
word [] = pureLP ()
word (c :: cs) = seqR (satisfy (== c)) (word cs)

keyword : String -> a -> LP r n a
keyword w v = token (mapLP (const v) (word (map (\ch => cast (ord ch)) (unpack w))))

number : LP r n Integer
number = token (ap (mapLP (\neg, v => if neg then negate v else v)
                          (alt (mapLP (const True) (satisfy (== 45))) (pureLP False)))
                   (mapLP (foldl (\acc, d => acc * 10 + cast d - 48) 0) (some (satisfy isDigitByte))))

str : LP r n ()
str = token (mapLP (const ()) (between (satisfy (== 34)) (satisfy (== 34))
                                        (many (satisfy (\b => b /= 34 && b /= 10)))))

valueFirst : Bits8 -> Bool
valueFirst c = c == 110 || c == 116 || c == 102 || c == 34 || c == 91 || c == 123 || c == 45 || isDigitByte c

mutual
  value : LP r n JSON
  value = MkLP valueFirst False (\st => valueAlternatives.runLP st)

  valueAlternatives : LP r n JSON
  valueAlternatives =
    alt (keyword "null" JNull)
      (alt (keyword "true" (JBool True))
        (alt (keyword "false" (JBool False))
          (alt (mapLP JNum number)
            (alt (mapLP (const JStr) str)
              (alt (mapLP JArr array) (mapLP JObj object))))))

  array : LP r n (List JSON)
  array = between (symbol 91) (symbol 93) (sepBy value (symbol 44))

  member : LP r n JSON
  member = seqR str (seqR (symbol 58) value)

  object : LP r n (List JSON)
  object = between (symbol 123) (symbol 125) (sepBy member (symbol 44))

exprFirst : Bits8 -> Bool
exprFirst c = c == 40 || c == 45 || isDigitByte c

applyAll : Integer -> List (Integer -> Integer -> Integer, Integer) -> Integer
applyAll = foldl (\acc, (f, y) => f acc y)

addop : LP r n (Integer -> Integer -> Integer)
addop = alt (mapLP (const (+)) (symbol 43)) (mapLP (const (-)) (symbol 45))

mulop : LP r n (Integer -> Integer -> Integer)
mulop = alt (mapLP (const (*)) (symbol 42)) (mapLP (const div) (symbol 47))

mutual
  expr : LP r n Integer
  expr = ap (mapLP applyAll term) (many (ap (mapLP MkPair addop) term))

  inner : LP r n Integer
  inner = MkLP exprFirst False (\st => expr.runLP st)

  term : LP r n Integer
  term = ap (mapLP applyAll factor) (many (ap (mapLP MkPair mulop) factor))

  factor : LP r n Integer
  factor = alt number (between (symbol 40) (symbol 41) inner)

size : JSON -> Integer
size (JArr xs) = 1 + sum (map size xs)
size (JObj ms) = 1 + sum (map size ms)
size _ = 1

numbers : JSON -> Integer
numbers (JNum n) = n
numbers (JArr xs) = sum (map numbers xs)
numbers (JObj ms) = sum (map numbers ms)
numbers _ = 0

------------------------------------------------------------------------------
-- The lines and input
------------------------------------------------------------------------------

record Tally where
  constructor MkTally
  jsonLines, nodes, jsonSum, exprLines, exprSum, errorLines : Integer

jsonLine : LP r n JSON
jsonLine = seqR spaces value

exprLine : LP r n Integer
exprLine = seqR spaces expr

mutual
  linesFrom : Tally -> Nat -> (1 _ : Bytes r n) -> Res Tally (const (Bytes r n))
  linesFrom s pos input = startLine s pos (peek input pos)

  startLine : Tally -> (pos : Nat) -> (1 _ : Peeked r n Bits8 pos) -> Res Tally (const (Bytes r n))
  startLine s _ (End input) = s # input
  startLine s pos (Holds input _ _) = tryJson s pos (jsonLine.runLP (advance pos input))

  runExpr : Tally -> Nat -> (1 _ : St r n) -> Res Tally (const (Bytes r n))
  runExpr s pos st = tryExpr s pos (exprLine.runLP (advance pos (release st)))

  tryJson : Tally -> Nat -> (1 _ : LRes r n JSON) -> Res Tally (const (Bytes r n))
  tryJson s pos (LOk j (At 10 q input)) =
    linesFrom ({ jsonLines $= (+ 1), nodes $= (+ size j), jsonSum $= (+ numbers j) } s) (S q) input
  tryJson s pos (LOk j (AtEnd q input)) =
    linesFrom ({ jsonLines $= (+ 1), nodes $= (+ size j), jsonSum $= (+ numbers j) } s) q input
  tryJson s pos (LOk _ st) = runExpr s pos st
  tryJson s pos (LFail st) = runExpr s pos st

  runSkip : Tally -> Nat -> (1 _ : St r n) -> Res Tally (const (Bytes r n))
  runSkip s pos st = skipLine ({ errorLines $= (+ 1) } s) pos (release st)

  tryExpr : Tally -> Nat -> (1 _ : LRes r n Integer) -> Res Tally (const (Bytes r n))
  tryExpr s pos (LOk v (At 10 q input)) = linesFrom ({ exprLines $= (+ 1), exprSum $= (+ v) } s) (S q) input
  tryExpr s pos (LOk v (AtEnd q input)) = linesFrom ({ exprLines $= (+ 1), exprSum $= (+ v) } s) q input
  tryExpr s pos (LOk _ st) = runSkip s pos st
  tryExpr s pos (LFail st) = runSkip s pos st

  skipLine : Tally -> Nat -> (1 _ : Bytes r n) -> Res Tally (const (Bytes r n))
  skipLine s at input = skipAt s at (peek input at)

  skipAt : Tally -> (at : Nat) -> (1 _ : Peeked r n Bits8 at) -> Res Tally (const (Bytes r n))
  skipAt s _ (End input) = s # input
  skipAt s at (Holds input b _) = if b == 10 then linesFrom s (S at) input else skipLine s (S at) input

summary : (n : Nat) -> Array [<n] Bits8 -> Tally
summary n arr = unrestricted (LArray.thaw arr (\buf => let s # buf = LArray.withFrozen buf (\input => linesFrom (MkTally 0 0 0 0 0 0) 0 input) in done s buf))
  where
    done : Tally -> (1 _ : LArray [<n] Bits8) -> !* Tally
    done s buf = let MkBang _ = LArray.freeze buf in MkBang s

alloc : Int -> IO Buffer
alloc n = do
  Just buf <- newBuffer n | Nothing => emptyBuffer
  pure buf

readAll : IO (Buffer, Int)
readAll = go !(alloc 1048576) 1048576 0
  where
    go : Buffer -> Int -> Int -> IO (Buffer, Int)
    go buf cap len = do
      Right got <- readBufferData stdin buf len (cap - len)
        | Left _ => pure (buf, len)
      let len' = len + got
      if got == 0 || len' < cap then pure (buf, len')
      else do
        let cap' = cap * 2
        bigger <- alloc cap'
        copyData buf 0 len' bigger 0
        go bigger cap' len'

main : IO ()
main = do
  (buf, len) <- readAll
  let n : Nat = cast len
  arr <- bufferBytes buf n
  let s = summary n arr
  putStrLn ("json " ++ show s.jsonLines ++ " size " ++ show s.nodes ++ " sum " ++ show s.jsonSum)
  putStrLn ("expr " ++ show s.exprLines ++ " sum " ++ show s.exprSum)
  putStrLn ("error " ++ show s.errorLines)
