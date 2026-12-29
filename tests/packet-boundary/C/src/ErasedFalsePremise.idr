-- SPDX-License-Identifier: 0BSD
module ErasedFalsePremise

data Flag = Off | On

partial
bogusEq : Off = On
bogusEq = bogusEq

data Witnessed : Flag -> Type where
  MkW : Nat -> {0 eq : Off = f} -> Witnessed f

-- The erased witness is partial/untrusted; live branch MUST survive (return 42).
readLive : Witnessed On -> Nat
readLive (MkW n) = n

main : IO ()
main = printLn (readLive (MkW 42 {eq = bogusEq}))
