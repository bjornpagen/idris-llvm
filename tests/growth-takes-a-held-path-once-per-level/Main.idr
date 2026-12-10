-- A dictionary held ten levels deep, each level given by any of four
-- implementations, whose path down use matches to the method of its
-- bottom, a dictionary main chooses at run time. The growth check takes
-- the path down once for every root above a level, ten levels of four
-- roots, and never each of the 4^10 ways down, which would run past the
-- harness's time limit on a command.
module Main

import Prelude

interface L0 a where
  constructor MkL0
  l0 : a -> String

interface L0 a => L1 a where
  constructor MkL1
  l1 : a -> String

interface L1 a => L2 a where
  constructor MkL2
  l2 : a -> String

interface L2 a => L3 a where
  constructor MkL3
  l3 : a -> String

interface L3 a => L4 a where
  constructor MkL4
  l4 : a -> String

interface L4 a => L5 a where
  constructor MkL5
  l5 : a -> String

interface L5 a => L6 a where
  constructor MkL6
  l6 : a -> String

interface L6 a => L7 a where
  constructor MkL7
  l7 : a -> String

interface L7 a => L8 a where
  constructor MkL8
  l8 : a -> String

interface L8 a => L9 a where
  constructor MkL9
  l9 : a -> String

interface L9 a => L10 a where
  constructor MkL10
  l10 : a -> String

[l0x] L0 Int where
  l0 _ = "x"

[l0y] L0 Int where
  l0 _ = "y"

g1_0 : Bool -> L1 Int
g1_0 b = MkL1 @{if b then l0x else l0y} (\_ => "1.0")

g1_1 : Bool -> L1 Int
g1_1 b = MkL1 @{if b then l0x else l0y} (\_ => "1.1")

g1_2 : Bool -> L1 Int
g1_2 b = MkL1 @{if b then l0x else l0y} (\_ => "1.2")

g1_3 : Bool -> L1 Int
g1_3 b = MkL1 @{if b then l0x else l0y} (\_ => "1.3")

g2_0 : L1 Int => L2 Int
g2_0 = MkL2 (\_ => "2.0")

g2_1 : L1 Int => L2 Int
g2_1 = MkL2 (\_ => "2.1")

g2_2 : L1 Int => L2 Int
g2_2 = MkL2 (\_ => "2.2")

g2_3 : L1 Int => L2 Int
g2_3 = MkL2 (\_ => "2.3")

g3_0 : L2 Int => L3 Int
g3_0 = MkL3 (\_ => "3.0")

g3_1 : L2 Int => L3 Int
g3_1 = MkL3 (\_ => "3.1")

g3_2 : L2 Int => L3 Int
g3_2 = MkL3 (\_ => "3.2")

g3_3 : L2 Int => L3 Int
g3_3 = MkL3 (\_ => "3.3")

g4_0 : L3 Int => L4 Int
g4_0 = MkL4 (\_ => "4.0")

g4_1 : L3 Int => L4 Int
g4_1 = MkL4 (\_ => "4.1")

g4_2 : L3 Int => L4 Int
g4_2 = MkL4 (\_ => "4.2")

g4_3 : L3 Int => L4 Int
g4_3 = MkL4 (\_ => "4.3")

g5_0 : L4 Int => L5 Int
g5_0 = MkL5 (\_ => "5.0")

g5_1 : L4 Int => L5 Int
g5_1 = MkL5 (\_ => "5.1")

g5_2 : L4 Int => L5 Int
g5_2 = MkL5 (\_ => "5.2")

g5_3 : L4 Int => L5 Int
g5_3 = MkL5 (\_ => "5.3")

g6_0 : L5 Int => L6 Int
g6_0 = MkL6 (\_ => "6.0")

g6_1 : L5 Int => L6 Int
g6_1 = MkL6 (\_ => "6.1")

g6_2 : L5 Int => L6 Int
g6_2 = MkL6 (\_ => "6.2")

g6_3 : L5 Int => L6 Int
g6_3 = MkL6 (\_ => "6.3")

g7_0 : L6 Int => L7 Int
g7_0 = MkL7 (\_ => "7.0")

g7_1 : L6 Int => L7 Int
g7_1 = MkL7 (\_ => "7.1")

g7_2 : L6 Int => L7 Int
g7_2 = MkL7 (\_ => "7.2")

g7_3 : L6 Int => L7 Int
g7_3 = MkL7 (\_ => "7.3")

g8_0 : L7 Int => L8 Int
g8_0 = MkL8 (\_ => "8.0")

g8_1 : L7 Int => L8 Int
g8_1 = MkL8 (\_ => "8.1")

g8_2 : L7 Int => L8 Int
g8_2 = MkL8 (\_ => "8.2")

g8_3 : L7 Int => L8 Int
g8_3 = MkL8 (\_ => "8.3")

g9_0 : L8 Int => L9 Int
g9_0 = MkL9 (\_ => "9.0")

g9_1 : L8 Int => L9 Int
g9_1 = MkL9 (\_ => "9.1")

g9_2 : L8 Int => L9 Int
g9_2 = MkL9 (\_ => "9.2")

g9_3 : L8 Int => L9 Int
g9_3 = MkL9 (\_ => "9.3")

g10_0 : L9 Int => L10 Int
g10_0 = MkL10 (\_ => "10.0")

g10_1 : L9 Int => L10 Int
g10_1 = MkL10 (\_ => "10.1")

g10_2 : L9 Int => L10 Int
g10_2 = MkL10 (\_ => "10.2")

g10_3 : L9 Int => L10 Int
g10_3 = MkL10 (\_ => "10.3")

use : L10 a => a -> String
use @{MkL10 @{MkL9 @{MkL8 @{MkL7 @{MkL6 @{MkL5 @{MkL4 @{MkL3 @{MkL2 @{MkL1 @{MkL0 f} _} _} _} _} _} _} _} _} _} _} x = f x

main : IO ()
main = do
  line <- getLine
  let b = line == "a"
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_1 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_2 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_3 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_1 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_1 @{g1_1 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_1 @{g1_2 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_1 @{g1_3 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_2 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_2 @{g1_1 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_2 @{g1_2 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_2 @{g1_3 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_3 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_3 @{g1_1 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_3 @{g1_2 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_3 @{g1_3 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_1 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_2 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_3 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_1 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_1 @{g2_1 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_1 @{g2_2 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_1 @{g2_3 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_2 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_2 @{g2_1 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_2 @{g2_2 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_2 @{g2_3 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_3 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_3 @{g2_1 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_3 @{g2_2 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_3 @{g2_3 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_1 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_2 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_3 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_1 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_1 @{g3_1 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_1 @{g3_2 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_1 @{g3_3 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_2 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_2 @{g3_1 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_2 @{g3_2 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_2 @{g3_3 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_3 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_3 @{g3_1 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_3 @{g3_2 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_3 @{g3_3 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_1 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_2 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_3 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_1 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_1 @{g4_1 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_1 @{g4_2 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_1 @{g4_3 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_2 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_2 @{g4_1 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_2 @{g4_2 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_2 @{g4_3 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_3 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_3 @{g4_1 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_3 @{g4_2 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_3 @{g4_3 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_1 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_2 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_3 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_1 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_1 @{g5_1 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_1 @{g5_2 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_1 @{g5_3 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_2 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_2 @{g5_1 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_2 @{g5_2 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_2 @{g5_3 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_3 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_3 @{g5_1 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_3 @{g5_2 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_3 @{g5_3 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_1 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_2 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_3 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_1 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_1 @{g6_1 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_1 @{g6_2 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_1 @{g6_3 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_2 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_2 @{g6_1 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_2 @{g6_2 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_2 @{g6_3 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_3 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_3 @{g6_1 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_3 @{g6_2 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_3 @{g6_3 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_1 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_2 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_3 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_1 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_1 @{g7_1 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_1 @{g7_2 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_1 @{g7_3 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_2 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_2 @{g7_1 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_2 @{g7_2 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_2 @{g7_3 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_3 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_3 @{g7_1 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_3 @{g7_2 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_3 @{g7_3 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_1 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_2 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_3 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_1 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_1 @{g8_1 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_1 @{g8_2 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_1 @{g8_3 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_2 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_2 @{g8_1 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_2 @{g8_2 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_2 @{g8_3 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_3 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_3 @{g8_1 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_3 @{g8_2 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_3 @{g8_3 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_1 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_2 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_0 @{g9_3 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_1 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_1 @{g9_1 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_1 @{g9_2 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_1 @{g9_3 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_2 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_2 @{g9_1 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_2 @{g9_2 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_2 @{g9_3 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_3 @{g9_0 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_3 @{g9_1 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_3 @{g9_2 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
  putStrLn (use @{g10_3 @{g9_3 @{g8_0 @{g7_0 @{g6_0 @{g5_0 @{g4_0 @{g3_0 @{g2_0 @{g1_0 b}}}}}}}}}} 1)
