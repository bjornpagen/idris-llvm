-- stdin: 7\n
-- expect-stdout: t0:7.\nt1:7.\nt2:7.\nt3:7.\nt4:7.\nt5:7.\nt6:7.\nt7:7.\nt8:7.\nt9:7.\nt10:7.\nt11:7.\nt12:7.\nt13:7.\nt14:7.\nt15:7.\nt16:7.\nt17:7.\nt18:7.\nt19:7.\nt20:7.\nt21:7.\nt22:7.\nt23:7.\nt0:7..\nt1:7..\nt2:7..\nt3:7..\n
-- Twenty-four types, each with an implementation of Nm, and one
-- implementation with a leading constraint, Nm a => Nm (List a),
-- dispatched from main at a list of each type and at a list of lists of
-- four of them. Each dispatch names the dictionary it applies the List
-- implementation to, so the growth check enters the List method at that
-- dictionary alone, as the translation does, and never at every element
-- type the program dispatches through it anywhere; the List method's own
-- dispatch on the rest of its list is through the dictionary it was
-- given. Each line is what its dictionary gives.
module Main

import Prelude

interface Nm a where
  nm : a -> String

data T0 = MkT0 Int

Nm T0 where
  nm (MkT0 x) = "t0:" ++ prim__cast_IntString x

data T1 = MkT1 Int

Nm T1 where
  nm (MkT1 x) = "t1:" ++ prim__cast_IntString x

data T2 = MkT2 Int

Nm T2 where
  nm (MkT2 x) = "t2:" ++ prim__cast_IntString x

data T3 = MkT3 Int

Nm T3 where
  nm (MkT3 x) = "t3:" ++ prim__cast_IntString x

data T4 = MkT4 Int

Nm T4 where
  nm (MkT4 x) = "t4:" ++ prim__cast_IntString x

data T5 = MkT5 Int

Nm T5 where
  nm (MkT5 x) = "t5:" ++ prim__cast_IntString x

data T6 = MkT6 Int

Nm T6 where
  nm (MkT6 x) = "t6:" ++ prim__cast_IntString x

data T7 = MkT7 Int

Nm T7 where
  nm (MkT7 x) = "t7:" ++ prim__cast_IntString x

data T8 = MkT8 Int

Nm T8 where
  nm (MkT8 x) = "t8:" ++ prim__cast_IntString x

data T9 = MkT9 Int

Nm T9 where
  nm (MkT9 x) = "t9:" ++ prim__cast_IntString x

data T10 = MkT10 Int

Nm T10 where
  nm (MkT10 x) = "t10:" ++ prim__cast_IntString x

data T11 = MkT11 Int

Nm T11 where
  nm (MkT11 x) = "t11:" ++ prim__cast_IntString x

data T12 = MkT12 Int

Nm T12 where
  nm (MkT12 x) = "t12:" ++ prim__cast_IntString x

data T13 = MkT13 Int

Nm T13 where
  nm (MkT13 x) = "t13:" ++ prim__cast_IntString x

data T14 = MkT14 Int

Nm T14 where
  nm (MkT14 x) = "t14:" ++ prim__cast_IntString x

data T15 = MkT15 Int

Nm T15 where
  nm (MkT15 x) = "t15:" ++ prim__cast_IntString x

data T16 = MkT16 Int

Nm T16 where
  nm (MkT16 x) = "t16:" ++ prim__cast_IntString x

data T17 = MkT17 Int

Nm T17 where
  nm (MkT17 x) = "t17:" ++ prim__cast_IntString x

data T18 = MkT18 Int

Nm T18 where
  nm (MkT18 x) = "t18:" ++ prim__cast_IntString x

data T19 = MkT19 Int

Nm T19 where
  nm (MkT19 x) = "t19:" ++ prim__cast_IntString x

data T20 = MkT20 Int

Nm T20 where
  nm (MkT20 x) = "t20:" ++ prim__cast_IntString x

data T21 = MkT21 Int

Nm T21 where
  nm (MkT21 x) = "t21:" ++ prim__cast_IntString x

data T22 = MkT22 Int

Nm T22 where
  nm (MkT22 x) = "t22:" ++ prim__cast_IntString x

data T23 = MkT23 Int

Nm T23 where
  nm (MkT23 x) = "t23:" ++ prim__cast_IntString x

Nm a => Nm (List a) where
  nm [] = "."
  nm (x :: xs) = nm x ++ nm xs

main : IO ()
main = do
  line <- getLine
  let v = prim__cast_StringInt line
  putStrLn (nm [MkT0 v])
  putStrLn (nm [MkT1 v])
  putStrLn (nm [MkT2 v])
  putStrLn (nm [MkT3 v])
  putStrLn (nm [MkT4 v])
  putStrLn (nm [MkT5 v])
  putStrLn (nm [MkT6 v])
  putStrLn (nm [MkT7 v])
  putStrLn (nm [MkT8 v])
  putStrLn (nm [MkT9 v])
  putStrLn (nm [MkT10 v])
  putStrLn (nm [MkT11 v])
  putStrLn (nm [MkT12 v])
  putStrLn (nm [MkT13 v])
  putStrLn (nm [MkT14 v])
  putStrLn (nm [MkT15 v])
  putStrLn (nm [MkT16 v])
  putStrLn (nm [MkT17 v])
  putStrLn (nm [MkT18 v])
  putStrLn (nm [MkT19 v])
  putStrLn (nm [MkT20 v])
  putStrLn (nm [MkT21 v])
  putStrLn (nm [MkT22 v])
  putStrLn (nm [MkT23 v])
  putStrLn (nm [[MkT0 v]])
  putStrLn (nm [[MkT1 v]])
  putStrLn (nm [[MkT2 v]])
  putStrLn (nm [[MkT3 v]])
