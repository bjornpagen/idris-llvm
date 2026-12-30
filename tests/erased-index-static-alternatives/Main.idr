-- case: column	1\n	[3]\n[3]\n
-- case: literal	0\n	[]\n[]\n
module Main

import Prelude
import Data.Vect

%default total

public export
data ScalarTy = TyBool | TyInt | TyRef Nat

public export
data ScalarFn
  = FnEq ScalarTy
  | FnAtBase Nat ScalarTy

public export
record ScalarSig (n : Nat) where
  constructor MkScalarSig
  sigParams : Vect n ScalarTy
  sigReturn : ScalarTy

public export
paramList : ScalarSig n -> List ScalarTy
paramList s = toList (sigParams s)

public export
fnArity : ScalarFn -> Nat
fnArity (FnEq _) = 2
fnArity (FnAtBase _ _) = 1

public export
scalarSig : (f : ScalarFn) -> ScalarSig (fnArity f)
scalarSig (FnEq t) = MkScalarSig [t, t] TyBool
scalarSig (FnAtBase q b) = MkScalarSig [TyRef q] b

mutual
  public export
  data Expr : ScalarTy -> Type where
    ECol : Nat -> (tp : ScalarTy) -> Expr tp
    ELit : (tp : ScalarTy) -> Expr tp
    EApply : (f : ScalarFn) -> Args (paramList (scalarSig f)) -> Expr (sigReturn (scalarSig f))

  public export
  data Args : List ScalarTy -> Type where
    ArgNil : Args []
    ArgCons : Expr t -> Args ts -> Args (t :: ts)

ownCol : {0 ty : ScalarTy} -> Expr ty -> List Nat
ownCol (ECol c _) = [c]
ownCol (ELit _) = []
ownCol (EApply (FnEq _) _) = []
ownCol (EApply (FnAtBase _ _) (ArgCons x ArgNil)) = ownCol x

withFallback : {0 ty : ScalarTy} -> Expr ty -> List Nat
withFallback (ECol c _) = [c]
withFallback (EApply (FnAtBase _ _) (ArgCons x ArgNil)) = withFallback x
withFallback _ = []

main : IO ()
main = do
  c <- getChar
  let e : Expr TyInt = if c == '1'
        then EApply (FnAtBase 7 TyInt) (ArgCons (ECol 3 (TyRef 7)) ArgNil)
        else ELit TyInt
  printLn (withFallback e)
  printLn (ownCol e)
