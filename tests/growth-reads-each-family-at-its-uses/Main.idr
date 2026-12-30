-- stdin: 7\n
-- expect-stdout: f0:7f1:7f2:7f0:7f1:7f2:7f0:7f1:7f2:7f0:7\nf1:7f2:7f0:7f1:7f2:7f0:7f1:7f2:7f0:7f1:7\nf2:7f0:7f1:7f2:7f0:7f1:7f2:7f0:7f1:7f2:7\n
-- Ten families, each a Type -> Type parameter of h with an interface
-- constraint, at three type constructors: each of main's three calls gives
-- h one combination of them. The growth check reads h at the
-- combinations its calls give, three, and at no other of the
-- (3 + 1)^10 its parameters could take, so the program compiles; read
-- at every combination, it would run past the harness's time limit on a
-- command.
module Main

import Prelude

interface Nm2 (f : Type -> Type) where
  nm2 : f Int -> String

data F0 a = MkF0 a

Nm2 F0 where
  nm2 (MkF0 x) = "f0:" ++ prim__cast_IntString x

data F1 a = MkF1 a

Nm2 F1 where
  nm2 (MkF1 x) = "f1:" ++ prim__cast_IntString x

data F2 a = MkF2 a

Nm2 F2 where
  nm2 (MkF2 x) = "f2:" ++ prim__cast_IntString x

h : {f0, f1, f2, f3, f4, f5, f6, f7, f8, f9 : Type -> Type} -> (Nm2 f0, Nm2 f1, Nm2 f2, Nm2 f3, Nm2 f4, Nm2 f5, Nm2 f6, Nm2 f7, Nm2 f8, Nm2 f9) => f0 Int -> f1 Int -> f2 Int -> f3 Int -> f4 Int -> f5 Int -> f6 Int -> f7 Int -> f8 Int -> f9 Int -> String
h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 = nm2 x0 ++ nm2 x1 ++ nm2 x2 ++ nm2 x3 ++ nm2 x4 ++ nm2 x5 ++ nm2 x6 ++ nm2 x7 ++ nm2 x8 ++ nm2 x9

main : IO ()
main = do
  line <- getLine
  let v = prim__cast_StringInt line
  putStrLn (h (MkF0 v) (MkF1 v) (MkF2 v) (MkF0 v) (MkF1 v) (MkF2 v) (MkF0 v) (MkF1 v) (MkF2 v) (MkF0 v))
  putStrLn (h (MkF1 v) (MkF2 v) (MkF0 v) (MkF1 v) (MkF2 v) (MkF0 v) (MkF1 v) (MkF2 v) (MkF0 v) (MkF1 v))
  putStrLn (h (MkF2 v) (MkF0 v) (MkF1 v) (MkF2 v) (MkF0 v) (MkF1 v) (MkF2 v) (MkF0 v) (MkF1 v) (MkF2 v))
