module Main

-- Checks generating array ops, linear arrays, Vec, and Bytes/Parser against a
-- row-major list model using seeded lengths 0..4 over frames of rank 0..2.

import Prelude
import Data.IORef
import Data.List
import Data.Nat
import Linear.Notation
import Array
import Linear.Vec
import Linear.Parser

-- Draws
step : Int -> Int
step s = (s * 1103515245 + 12345) `mod` 2147483648

below : Int -> Int -> (Int, Int)
below bound s = let s' = step s in ((s' `div` 65536) `mod` bound, s')

len : Int -> (Nat, Int)
len s = let (k, s') = below 5 s in (cast k, s')

elems : Nat -> Int -> (List Int, Int)
elems Z s = ([], s)
elems (S k) s = let (x, s1) = below 1000 s; (xs, s2) = elems k s1 in (x :: xs, s2)

-- Model
at : Nat -> List Int -> Int
at _ [] = 0
at Z (x :: _) = x
at (S k) (_ :: xs) = at k xs

rowsOf : (rows, width : Nat) -> List a -> List (List a)
rowsOf Z _ _ = []
rowsOf (S r) w xs = List.take w xs :: rowsOf r w (List.drop w xs)

position : Extents s -> Index s -> Nat
position [<] [<] = 0
position (e :< n) (p :< j) = position e p * n + finToNat j

arrayOf : Extents s -> List Int -> Array s Int
arrayOf e xs = tabulate e (\i => at (position e i) xs)

indexAt : Extents s -> Int -> Maybe (Index s)
indexAt [<] _ = Just [<]
indexAt (e :< Z) _ = Nothing
indexAt (e :< S m) s = let (r, s1) = below (cast (S m)) s in case natToFin (cast r) (S m) of
  Just j => map (:< j) (indexAt e s1)
  Nothing => Nothing

counting : Nat -> List Int
counting Z = []
counting (S j) = map cast [0 .. j]

replaceAt : Nat -> Int -> List Int -> List Int
replaceAt _ _ [] = []
replaceAt Z v (_ :: xs) = v :: xs
replaceAt (S k) v (x :: xs) = x :: replaceAt k v xs

transposeModel : (frames, m, n : Nat) -> List Int -> List Int
transposeModel frames m n xs = concatMap (\frame => columns (rowsOf m n frame) 0 n) (rowsOf frames (m * n) xs)
  where
    columns : List (List Int) -> Nat -> Nat -> List Int
    columns _ _ Z = []
    columns rs j (S k) = map (at j) rs ++ columns rs (S j) k

mix : Int -> Int -> Int
mix acc x = (acc * 31 + x) `mod` 1000003

-- Property harness
record Tally where
  constructor MkTally
  agreed : Nat
  first : Maybe Int

checkAll : (Int -> Bool) -> Nat -> Int -> Tally
checkAll _ Z _ = MkTally 0 Nothing
checkAll p (S k) seed =
  let rest = checkAll p k (step (seed + 7919))
  in if p seed then { agreed $= S } rest else { first := Just seed } rest

line : String -> Nat -> Tally -> String
line name k t =
  name ++ ": " ++ show t.agreed ++ " of " ++ show k ++ " agree" ++
  maybe "" (\s => ", the draw from seed " ++ show s ++ " does not") t.first

report : String -> Nat -> Int -> (Int -> Bool) -> IO ()
report name k seed p = putStrLn (line name k (checkAll p k seed))

checkAllIO : (Int -> IO Bool) -> Nat -> Int -> IO Tally
checkAllIO _ Z _ = pure (MkTally 0 Nothing)
checkAllIO p (S k) seed = do
  ok <- p seed
  rest <- checkAllIO p k (step (seed + 7919))
  pure (if ok then { agreed $= S } rest else { first := Just seed } rest)

overFrames : ({0 f : Shape} -> Extents f -> Int -> r) -> Int -> r
overFrames p s = let (rank, s1) = below 3 s in case rank of
  0 => p (the (Extents [<]) [<]) s1
  1 => let (a, s2) = len s1 in p (the (Extents [<a]) [<a]) s2
  _ => let (a, s2) = len s1; (b, s3) = len s2 in p (the (Extents [<a, b]) [<a, b]) s3

-- Array properties
tabulates : Extents f -> Int -> Bool
tabulates fe s =
  let (n, s1) = len s; (xs, s2) = elems (volume fe * n) s1; x = arrayOf (fe :< n) xs
  in toList x == xs && maybe True (\i => x !! i == at (position (fe :< n) i) xs) (indexAt (fe :< n) s2)

takes : Extents f -> Int -> Bool
takes fe s =
  let (k, s1) = len s; (rest, s2) = len s1; (xs, _) = elems (volume fe * (k + rest)) s2
  in toList (take k @{lteAddRight k} (arrayOf (fe :< k + rest) xs)) ==
       concatMap (List.take k) (rowsOf (volume fe) (k + rest) xs)

drops : Extents f -> Int -> Bool
drops fe s =
  let (k, s1) = len s; (rest, s2) = len s1; (xs, _) = elems (volume fe * (k + rest)) s2
  in toList (drop k @{lteAddRight k} (arrayOf (fe :< k + rest) xs)) ==
       concatMap (List.drop k) (rowsOf (volume fe) (k + rest) xs)

appends : Extents f -> Int -> Bool
appends fe s =
  let (n, s1) = len s; (m, s2) = len s1
      (xs, s3) = elems (volume fe * n) s2; (ys, _) = elems (volume fe * m) s3
  in toList (arrayOf (fe :< n) xs ++ arrayOf (fe :< m) ys) ==
       concat (zipWith (++) (rowsOf (volume fe) n xs) (rowsOf (volume fe) m ys))

pads : Extents f -> Int -> Bool
pads fe s =
  let (n, s1) = len s; (lo, s2) = len s1; (hi, s3) = len s2
      (v, s4) = below 1000 s3; (xs, _) = elems (volume fe * n) s4
  in toList (pad lo hi v (arrayOf (fe :< n) xs)) ==
       concatMap (\r => replicate lo v ++ r ++ replicate hi v) (rowsOf (volume fe) n xs)

transposes : Extents f -> Int -> Bool
transposes fe s =
  let (m, s1) = len s; (n, s2) = len s1; (xs, _) = elems (volume fe * m * n) s2
      x = arrayOf (fe :< m :< n) xs
  in toList (transpose x) == transposeModel (volume fe) m n xs && toList (transpose (transpose x)) == xs

updates : Extents f -> Int -> Bool
updates fe s =
  let (n, s1) = len s; (v, s2) = below 1000 s1; (xs, s3) = elems (volume fe * n) s2
      x = arrayOf (fe :< n) xs
  in case indexAt (fe :< n) s3 of
       Just i => toList (update x i v) == replaceAt (position (fe :< n) i) v xs && toList x == xs
       Nothing => True

nests : Extents f -> Int -> Bool
nests fe s =
  let (a, s1) = len s; (b, s2) = len s1; (xs, _) = elems (volume fe * a * b) s2
      x = arrayOf (fe :< a :< b) xs
      byRow = nest [<b] x; byMatrix = nest [<a, b] x; byElement = nest [<] x
  in map toList (toList byRow) == rowsOf (volume fe * a) b xs &&
     map toList (toList byMatrix) == rowsOf (volume fe) (a * b) xs &&
     map toList (toList byElement) == map (:: []) xs &&
     toList (merge [<b] byRow) == xs && toList (merge [<a, b] byMatrix) == xs && toList (merge [<] byElement) == xs

tabulatesIO : Extents f -> Int -> IO Bool
tabulatesIO fe s = do
  let (n, _) = len s
  r <- newIORef (the Int 0)
  x <- tabulateIO (fe :< n) (\_ => do k <- readIORef r; writeIORef r (k + 1); pure k)
  k <- readIORef r
  pure (toList x == counting (volume fe * n) && cast k == volume fe * n)

writeAt : Maybe (Index s) -> a -> (1 _ : LArray s a) -> LArray s a
writeAt (Just i) v arr = LArray.write arr i v
writeAt Nothing _ arr = arr

grows : Extents f -> Int -> Bool
grows fe s =
  let (n, s1) = len s; (k, s2) = len s1
      (v, s3) = below 1000 s2; (w, s4) = below 1000 s3; (u, s5) = below 1000 s4
      rows = volume fe
      grown = replicate rows (replicate n v ++ replicate k w)
      written = case indexAt (fe :< n + k) s5 of
        Just i => replaceAt (position (fe :< n + k) i) u (concat grown)
        Nothing => concat grown
      (got, extents) = unrestricted (withArray (fe :< n) v (\a =>
        let e # a1 = LArray.shape a
            MkBang arr = LArray.freeze (writeAt (indexAt (fe :< n + k) s5) u (grow k w a1))
        in MkBang (toList arr, volume e)))
  in got == written && extents == rows * n

traverses : Extents f -> Int -> Bool
traverses fe s =
  let (n, s1) = len s; (xs, _) = elems (volume fe * n) s1
      (folded, visited, got) = unrestricted (thaw (arrayOf (fe :< n) xs) (\a =>
        let a1 = LArray.map (+ 1) a
            t # a2 = LArray.foldl mix 0 a1
            MkBang seen # a3 = LArray.traverse (\i, x, (MkBang st) => x * 2 # MkBang (st + 1)) (MkBang (the Nat 0)) a2
            MkBang arr = LArray.freeze a3
        in MkBang (t, seen, toList arr)))
  in folded == foldl mix 0 (map (+ 1) xs) && visited == volume fe * n && got == map (\x => (x + 1) * 2) xs

fromLists : Int -> Bool
fromLists s = let (k, s1) = below 9 s; (xs, _) = elems (cast k) s1 in toList (fromList xs) == xs

-- Growable vector
data Op = Push Int | Pop | Write Int Int | Read Int | Reserve Nat

opOf : Int -> (Op, Int)
opOf s =
  let (k, s1) = below 5 s; (x, s2) = below 1000 s1; (y, s3) = below 1000 s2
  in case k of
       0 => (Push x, s3); 1 => (Pop, s3); 2 => (Write x y, s3)
       3 => (Read x, s3); _ => (Reserve (cast (x `mod` 9)), s3)

replay : {n : Nat} -> (1 _ : Vec n Int) -> List Op -> List Int -> !* Bool
replay v [] model = let MkBang arr = Vec.freeze v in MkBang (toList arr == model && length model == n)
replay v (Push x :: ops) model = replay (push v x) ops (model ++ [x])
replay {n = Z} v (Pop :: ops) model = replay v ops model
replay {n = S _} v (Pop :: ops) model =
  let x # v1 = pop v
  in if Just x == last' model then replay v1 ops (init' model) else let MkBang _ = Vec.freeze v1 in MkBang False
  where
    last' : List Int -> Maybe Int
    last' [] = Nothing; last' [y] = Just y; last' (_ :: ys) = last' ys
    init' : List Int -> List Int
    init' [] = []; init' [_] = []; init' (y :: ys) = y :: init' ys
replay {n} v (Write i x :: ops) model = case natToFin (cast i `mod` S n) n of
  Just j => replay (write v j x) ops (replaceAt (finToNat j) x model)
  Nothing => replay v ops model
replay {n} v (Read i :: ops) model = case natToFin (cast i `mod` S n) n of
  Just j => let x # v1 = Vec.read v j in
            if x == at (finToNat j) model then replay v1 ops model else let MkBang _ = Vec.freeze v1 in MkBang False
  Nothing => replay v ops model
replay v (Reserve k :: ops) model = replay (reserve v k) ops model

opsOf : Nat -> Int -> List Op
opsOf Z _ = []
opsOf (S k) s = let (op, s1) = opOf s in op :: opsOf k s1

vectors : Int -> Bool
vectors s =
  let (k, s1) = below 60 s; (fill, s2) = below 1000 s1
  in unrestricted (withVec 0 fill (\v => replay v (opsOf (cast k) s2) []))

-- Bytes and parsers
digit : Bits8 -> Bool
digit b = b >= 48 && b <= 57

bytesOf : Nat -> Int -> List Bits8
bytesOf Z _ = []
bytesOf (S k) s = let (c, s1) = below 12 s in cast (if c < 10 then 48 + c else 87 + c) :: bytesOf k s1

fillFrom : {n : Nat} -> (1 _ : LArray [<n] Bits8) -> Nat -> List Bits8 -> LArray [<n] Bits8
fillFrom buf _ [] = buf
fillFrom buf i (b :: bs) = case choose (i < n) of
  Left ok => fillFrom (LArray.write buf [<natToFinLt i @{ok}] b) (S i) bs
  Right _ => buf

digits : (1 _ : Bytes r n) -> Res (Maybe (Nat, Nat), List Bits8) (const (Bytes r n))
digits input =
  let out # input1 = parse (many (satisfy digit)) input
      sp # input2 = parse (spanWhile digit) input1
  in case sp of
       Parsed _ span => let got # input3 = copy input2 span in (ended out, got) # input3
       Stuck _ => (ended out, []) # input2
  where
    ended : Outcome (List Bits8) -> Maybe (Nat, Nat)
    ended (Parsed end xs) = Just (end, length xs)
    ended (Stuck _) = Nothing

parses : Int -> Bool
parses s =
  let (k, s1) = below 12 s; bytes = bytesOf (cast k) s1; run = takeWhile digit bytes
      got = unrestricted (withArray [<length bytes] (the Bits8 0) (\buf =>
              let r # buf' = LArray.withFrozen (fillFrom buf 0 bytes) digits
                  MkBang _ = LArray.freeze buf'
              in MkBang r))
  in got == (Just (length run, length run), run)

readInt : IO Int
readInt = go 0
  where
    go : Int -> IO Int
    go acc = do c <- getChar; if isDigit c then go (acc * 10 + cast (ord c - 48)) else pure acc

main : IO ()
main = do
  seed <- readInt
  draws <- readInt
  let k = cast draws
  report "tabulate" k seed (overFrames tabulates)
  report "take" k seed (overFrames takes)
  report "drop" k seed (overFrames drops)
  report "++" k seed (overFrames appends)
  report "pad" k seed (overFrames pads)
  report "transpose" k seed (overFrames transposes)
  report "update" k seed (overFrames updates)
  report "nest and merge" k seed (overFrames nests)
  checkAllIO (overFrames tabulatesIO) k seed >>= putStrLn . line "tabulateIO" k
  report "withArray, shape and grow" k seed (overFrames grows)
  report "map, foldl and traverse" k seed (overFrames traverses)
  report "fromList" k seed fromLists
  report "Vec" k seed vectors
  report "Bytes and Parser" k seed parses
