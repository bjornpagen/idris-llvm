-- expect-stdout: tag,tag\n4\n4\n
module Main

import Prelude

-- Literals as large as 2^64 where the growth check reads static
-- arguments. A template holding a natural literal is as high as its value;
-- a family applied where only such values land reads as that many heads
-- above its arguments; an integer literal's token weighs its magnitude;
-- and what lands at a position ranks a stage of the walk at its height.
-- The program compiles only if each of these is held as a number and
-- compared by value, never taken one successor or one head at a time.

data Tag : Nat -> Type where
  MkTag : Tag n

interface Named t where
  name : t -> String

Named (Tag n) where
  name _ = "tag"

-- An implementation chosen at a pair of types indexed by 2^64 and
-- 2^64 - 1: its parameters land values that high.
(Named a, Named b) => Named (a, b) where
  name (x, y) = name x ++ "," ++ name y

-- A type the growth check reads, a run-time argument's type naming it.
T : (0 t : Type) -> Maybe t -> Nat
T t _ = 4

-- A family given a value 2^64 high, applied: 2^64 heads above `x`.
W : (0 m : Type -> Type) -> (0 x : Type) -> Nat
W m x = T (m x) Nothing

data Wide : Nat -> Type -> Type where
  MkWide : a -> Wide n a

-- A type indexed by two integers near 2^63, in one static argument.
data Pair2 : Int -> Int -> Type where
  MkPair2 : Pair2 i j

main : IO ()
main = do
  putStrLn (name (MkTag {n = 18446744073709551616}, MkTag {n = 18446744073709551615}))
  printLn (W (\y => Wide 18446744073709551616 y) Int)
  printLn (T (Pair2 9223372036854775807 9223372036854775806) Nothing)
