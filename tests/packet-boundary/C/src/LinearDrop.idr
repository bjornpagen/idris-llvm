-- SPDX-License-Identifier: 0BSD
module LinearDrop

%default total

data LinSeq : Type -> Nat -> Type where
  LNil  : LinSeq a Z
  LCons : (1 x : a) -> LinSeq a k -> LinSeq a (S k)

-- Non-erased linear eliminator over `LinSeq`: must NOT be certified as unrestricted List carrier.
forgetLin : (1 xs : LinSeq Bool n) -> Nat
forgetLin LNil = 0
forgetLin (LCons False xs) = S (forgetLin xs)
forgetLin (LCons True xs) = S (forgetLin xs)

main : IO ()
main = printLn (forgetLin (LCons True (LCons False LNil)))
