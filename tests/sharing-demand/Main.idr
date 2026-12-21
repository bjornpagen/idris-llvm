module Main

-- Same-group local definitions lift to functions demanded at each use,
-- while a nested `let` evaluates once before mapping. Reuse only total,
-- non-crashing, pure, non-Unique values without newly forcing work.

import Data.IORef
import System
repeated : Nat -> List Int -> List Int
repeated n xs =
  let cost : Nat -> Int -> Int; cost Z x = x; cost (S k) x = cost k (x + 1); localValue = cost n 1
  in map (\x => x + localValue) xs
shared : Nat -> List Int -> List Int
shared n xs =
  let cost : Nat -> Int -> Int; cost Z x = x; cost (S k) x = cost k (x + 1)
  in let value = cost n 1 in map (\x => x + value) xs
delayed : Nat -> List Bool -> List Int
delayed n xs =
  let cost : Nat -> Int -> Int; cost Z x = x; cost (S k) x = cost k (x + 1); table = cost n 1
  in map (\active => if active then table else 0) xs
sameRegionDup : Nat -> Int
sameRegionDup n =
  let helper : Nat -> Int -> Int; helper Z x = x; helper (S k) x = helper k (x + 1); v = helper n 1
  in v + v
dominatedDup : Nat -> Bool -> Int
dominatedDup n b =
  let helper : Nat -> Int -> Int; helper Z x = x; helper (S k) x = helper k (x + 1); v = helper n 1
  in let a = v in if b then a + v else a
siblingArms : Nat -> Bool -> Int
siblingArms n b =
  let helper : Nat -> Int -> Int; helper Z x = x; helper (S k) x = helper k (x + 1); v = helper n 1
  in if b then v + 1 else v + 2
routingShape : Nat -> List Int -> List Int
routingShape n xs =
  let helper : Nat -> Int -> Int; helper Z x = x; helper (S k) x = helper k (x + 1)
      edges = map (\x => x + helper n 1) xs; arms = edges ++ map negate edges
  in map (\x => x + sum arms) xs
partial repeatedCrash : Nat -> Int -> List Int -> List Int
repeatedCrash n d xs =
  let cost : Nat -> Int -> Int; cost Z x = prim__div_Int x d; cost (S k) x = cost k (x + 1); localValue = cost n 1
  in map (\x => x + localValue) xs
partial delayedCrash : Nat -> Int -> List Bool -> List Int
delayedCrash n d xs =
  let cost : Nat -> Int -> Int; cost Z x = prim__div_Int x d; cost (S k) x = cost k (x + 1); table = cost n 1
  in map (\active => if active then table else 0) xs
partial sharedCrash : Nat -> Int -> List Int -> List Int
sharedCrash n d xs =
  let cost : Nat -> Int -> Int; cost Z x = prim__div_Int x d; cost (S k) x = cost k (x + 1)
  in let value = cost n 1 in map (\x => x + value) xs
partial delayedDiv : Nat -> List Bool -> List Int
delayedDiv n xs =
  let spin : Nat -> Int -> Int; spin k x = spin k (x + 1); table = spin n 1
  in map (\active => if active then table else 0) xs
bumpRef : IORef Int -> IO Int
bumpRef r = do v <- readIORef r; writeIORef r (v + 1); pure (v + 1)
repeatedIO : IORef Int -> List Int -> IO (List Int)
repeatedIO _ [] = pure []
repeatedIO r (x :: xs) = do v <- bumpRef r; pure ((x + v) :: !(repeatedIO r xs))
delayedIO : IORef Int -> List Bool -> IO (List Int)
delayedIO _ [] = pure []
delayedIO r (b :: bs) = do v <- if b then bumpRef r else pure 0; pure (v :: !(delayedIO r bs))
iota : Int -> Nat -> List Int
iota _ Z = []
iota i (S k) = i :: iota (i + 1) k
parseMask : List Char -> List Bool
parseMask [] = []
parseMask ('1' :: cs) = True :: parseMask cs
parseMask ('0' :: cs) = False :: parseMask cs
parseMask (_ :: cs) = parseMask cs
readNat : IO Nat
readNat = map (\s => cast {to = Nat} (the Integer (cast s))) getLine
readInt : IO Int
readInt = map (\s => the Int (cast s)) getLine
partial main : IO ()
main = do
  mode <- getLine; n <- readNat
  case mode of
    "p" => do k <- readNat; mask <- getLine; let xs = iota 1 k
              printLn (repeated n xs, shared n xs); printLn (delayed n (parseMask (unpack mask)))
    "u" => do d <- readInt; k <- readNat; mask <- getLine
              printLn (repeatedCrash n d (iota 1 k), delayedCrash n d (parseMask (unpack mask)))
    "f" => do d <- readInt; mask <- getLine; printLn (delayedCrash n d (parseMask (unpack mask)))
    "r" => do d <- readInt; k <- readNat; printLn (repeatedCrash n d (iota 1 k))
    "s" => do d <- readInt; k <- readNat; printLn (sharedCrash n d (iota 1 k))
    "d" => do k <- readNat; let xs = iota 1 k
              printLn (sameRegionDup n, dominatedDup n True, dominatedDup n False, siblingArms n True, siblingArms n False, routingShape n xs, (xs, repeated n xs), delayedDiv n [False, False])
              r1 <- newIORef (the Int 0); a <- bumpRef r1; b <- bumpRef r1; c1 <- readIORef r1
              r2 <- newIORef (the Int 0); ys <- repeatedIO r2 [1, 2, 3, 4]; c2 <- readIORef r2
              r3 <- newIORef (the Int 0); zs <- delayedIO r3 [False, True, False, True]; c3 <- readIORef r3
              r4 <- newIORef (the Int 5); x0 <- readIORef r4; writeIORef r4 (x0 + 10); x1 <- readIORef r4
              printLn (a + b, c1, ys, c2, zs, c3, (x0, x1))
    "x" => do d <- readInt; when (prim__div_Int 10 d < 0) (putStrLn "neg"); exitWith (ExitFailure 42)
    "e" => do d <- readInt; exitWith (ExitFailure 7); printLn (prim__div_Int 10 d)
    "h" => do d <- readInt; printLn (cast (prim__strHead "") + prim__div_Int 10 d)
    "v" => printLn (delayedDiv n [False, True])
    _ => putStrLn "mode"
