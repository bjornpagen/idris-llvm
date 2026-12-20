module Main

-- Same-group local definitions lift to functions demanded at each use,
-- while a nested `let` evaluates once before mapping. Keep both forms
-- distinct without automatic hoisting: unforced crashes must not run,
-- and demanded or strictly let-bound crashes must occur.

import Prelude

repeated : Nat -> List Int -> List Int
repeated n xs =
  let cost : Nat -> Int -> Int
      cost Z x = x
      cost (S k) x = cost k (x + 1)
      localValue = cost n 1
  in map (\x => x + localValue) xs

shared : Nat -> List Int -> List Int
shared n xs =
  let cost : Nat -> Int -> Int
      cost Z x = x
      cost (S k) x = cost k (x + 1)
  in let value = cost n 1
     in map (\x => x + value) xs

delayed : Nat -> List Bool -> List Int
delayed n xs =
  let cost : Nat -> Int -> Int
      cost Z x = x
      cost (S k) x = cost k (x + 1)
      table = cost n 1
  in map (\active => if active then table else 0) xs

partial
repeatedCrash : Nat -> Int -> List Int -> List Int
repeatedCrash n d xs =
  let cost : Nat -> Int -> Int
      cost Z x = prim__div_Int x d
      cost (S k) x = cost k (x + 1)
      localValue = cost n 1
  in map (\x => x + localValue) xs

partial
delayedCrash : Nat -> Int -> List Bool -> List Int
delayedCrash n d xs =
  let cost : Nat -> Int -> Int
      cost Z x = prim__div_Int x d
      cost (S k) x = cost k (x + 1)
      table = cost n 1
  in map (\active => if active then table else 0) xs

partial
sharedCrash : Nat -> Int -> List Int -> List Int
sharedCrash n d xs =
  let cost : Nat -> Int -> Int
      cost Z x = prim__div_Int x d
      cost (S k) x = cost k (x + 1)
  in let value = cost n 1
     in map (\x => x + value) xs

iota : Int -> Nat -> List Int
iota _ Z = []
iota i (S k) = i :: iota (i + 1) k

parseMask : List Char -> List Bool
parseMask [] = []
parseMask ('1' :: cs) = True :: parseMask cs
parseMask ('0' :: cs) = False :: parseMask cs
parseMask (_ :: cs) = parseMask cs

readNat : IO Nat
readNat = do
  s <- getLine
  pure (cast {to = Nat} (the Integer (cast s)))

readInt : IO Int
readInt = do
  s <- getLine
  pure (the Int (cast s))

partial
main : IO ()
main = do
  mode <- getLine
  n <- readNat
  case mode of
    "p" => do
      k <- readNat
      mask <- getLine
      let xs = iota 1 k
      printLn (repeated n xs, shared n xs)
      printLn (delayed n (parseMask (unpack mask)))
    "u" => do
      d <- readInt
      k <- readNat
      mask <- getLine
      let xs = iota 1 k
      let ms = parseMask (unpack mask)
      printLn (repeatedCrash n d xs, delayedCrash n d ms)
    "f" => do
      d <- readInt
      mask <- getLine
      printLn (delayedCrash n d (parseMask (unpack mask)))
    "r" => do
      d <- readInt
      k <- readNat
      printLn (repeatedCrash n d (iota 1 k))
    "s" => do
      d <- readInt
      k <- readNat
      printLn (sharedCrash n d (iota 1 k))
    _ => putStrLn "mode"
