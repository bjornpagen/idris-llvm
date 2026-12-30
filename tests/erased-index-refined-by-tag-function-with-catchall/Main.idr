-- case: col	c\n	0\n[5]\n
-- case: other	o\n	0\n[]\n
-- case: wrapped	w\n	3\n[3]\n
module Main

-- A total function matching a GADT constructor (`ArgCons`) whose erased
-- element-type index (`t`) is refined by an outer runtime tag constructor
-- (`A q` / `FnAtBase q b _`) through a type-level function (`sig` /
-- `paramList . scalarSig`) to a constructor-headed term (`TRef q`), followed
-- by an overlapping catch-all clause (`_ = ...`). Both the minimal list-indexed
-- form and the `Vect.toList` + erased-parameter form (mirroring
-- `boundOfRow0.ownCol`) are total and covering: the outer tag determines `t`,
-- so the catch-all arm on the forced erased index is unreachable.

import Prelude
import Data.Vect

%default total

public export
data Ty = TInt | TRef Nat

public export
data Tag = A Nat | B

public export
sig : Tag -> List Ty
sig (A q) = [TRef q]
sig B     = [TInt, TInt]

public export
data SmallArgs : List Ty -> Type where
  SNil  : SmallArgs []
  SCons : {0 t : Ty} -> {0 ts : List Ty} -> Nat -> SmallArgs ts -> SmallArgs (t :: ts)

public export
data Box : Type where
  MkBox : (tag : Tag) -> SmallArgs (sig tag) -> Box

readBox : Box -> Nat
readBox (MkBox (A _) (SCons n SNil)) = n
readBox _ = 0

public export
data ScalarTy : Type -> Type where
  TyBool : ScalarTy r
  TyInt  : ScalarTy r
  TyRef  : Nat -> ScalarTy r

public export
data ScalarFn : Type -> Type where
  FnEq     : ScalarTy r -> ScalarFn r
  FnAtBase : Nat -> ScalarTy r -> Nat -> ScalarFn r

public export
record ScalarSig (0 r : Type) (n : Nat) where
  constructor MkScalarSig
  sigParams : Vect n (ScalarTy r)
  sigReturn : ScalarTy r

public export
paramList : ScalarSig r n -> List (ScalarTy r)
paramList s = toList (sigParams s)

public export
fnArity : ScalarFn r -> Nat
fnArity (FnEq _) = 2
fnArity (FnAtBase _ _ _) = 1

public export
scalarSig : (f : ScalarFn r) -> ScalarSig r (fnArity f)
scalarSig (FnEq t) = MkScalarSig [t, t] TyBool
scalarSig (FnAtBase q b _) = MkScalarSig [TyRef q] b

mutual
  public export
  data Expr : {0 r : Type} -> List Nat -> ScalarTy r -> Type where
    ECol   : Nat -> (tp : ScalarTy r) -> Expr {r} ctx tp
    ELit   : (tp : ScalarTy r) -> Expr {r} ctx tp
    EApply : (f : ScalarFn r) -> Args {r} ctx (paramList (scalarSig f)) -> Expr {r} ctx (sigReturn (scalarSig f))

  public export
  data Args : {0 r : Type} -> List Nat -> List (ScalarTy r) -> Type where
    ArgNil  : Args {r} ctx []
    ArgCons : Expr {r} ctx t -> Args {r} ctx ts -> Args {r} ctx (t :: ts)

boundOfRow0 : {0 r : Type} -> {0 ctx' : List Nat} -> Expr {r} ctx' TyInt -> List Nat
boundOfRow0 e = ownCol e
  where
    ownCol : {0 ty : ScalarTy r} -> Expr {r} ctx' ty -> List Nat
    ownCol (ECol c _) = [c]
    ownCol (EApply (FnAtBase _ _ _) (ArgCons x ArgNil)) = ownCol x
    ownCol _ = []

main : IO ()
main = do
  c <- getChar
  let b : Box = if c == 'w'
        then MkBox (A 7) (SCons 3 SNil)
        else MkBox B (SCons 9 (SCons 8 SNil))
  let e : Expr {r = Unit} [0] TyInt = case c of
        'w' => EApply (FnAtBase 7 TyInt 0) (ArgCons (ECol 3 (TyRef 7)) ArgNil)
        'c' => ECol 5 TyInt
        _   => ELit TyInt
  printLn (readBox b)
  printLn (boundOfRow0 e)
