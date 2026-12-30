-- expect-stdout: 7\n
module Main

Cell : Integer -> Type
Cell 1 = Nat
Cell _ = String

data Box : Integer -> Type where
  Token : Cell n -> Box n
data Chain : Type -> Type where
  Start : Chain (Box 1) -> Chain (Box 0)
  Next : Chain (List (Box 1)) -> Chain (Box 1)
  Payload : a -> Chain a

visit : Type -> Chain (Box 0) -> Nat
visit (Box 0) x = S (visit (Box 1) x)
visit (Box 1) x = S (visit (List (Box 1)) x)
visit (List (Box 1)) x = S (visit (List (List (Box 1))) x)
visit _ (Start (Next (Payload [Token n]))) = n
visit _ _ = 0

main : IO ()
main = printLn (visit (Box 0) (Start (Next (Payload [Token 4]))))
