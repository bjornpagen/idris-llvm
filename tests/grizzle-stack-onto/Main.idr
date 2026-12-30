-- case: empty		(0, [])\n
-- case: repeated	ab\n	(4, [1, 1])\n
module Main
import Data.Fin

%default total

record Layer (n : Nat) where
  constructor MkLayer
  bases : List (Fin n)

data Stack : Nat -> Type where
  Empty : Stack Z
  Push : Stack n -> Layer n -> Stack (S n)

stackOnto : {m : Nat} -> Stack (S m) -> List Char -> (n ** Stack (S n))
stackOnto st [] = (_ ** st)
stackOnto st (_ :: rest) = stackOnto (Push (Push st (MkLayer [])) (MkLayer [FS FZ])) rest

indices : Stack n -> List Nat
indices Empty = []
indices (Push st l) = map finToNat l.bases ++ indices st

initial : Stack n -> List (Fin n)
initial _ = []

main : IO ()
main = do
  (n ** st) <- pure (stackOnto (Push Empty (MkLayer (initial Empty))) (unpack !getLine))
  printLn (n, indices st)
