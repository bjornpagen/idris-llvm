-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Function signatures, closure signatures, and erased callee evidence.
module UOp.Module

import UOp.ExtSym
import public UOp.Id
import UOp.Types

%default total

||| Signature of a monomorphic UOp function.
public export
record FnSig where
  constructor MkFnSig
  fnId   : FnId
  params : List (Ty, OwnershipMode)
  retTy  : Ty

public export
Eq FnSig where
  a == b = a.fnId == b.fnId && a.params == b.params && a.retTy == b.retTy

||| A call's id and signature must belong to the same declaration.
public export
data FnVar : List FnSig -> FnSig -> Type where
  FHere  : FnVar (s :: ss) s
  FThere : FnVar ss s -> FnVar (q :: ss) s

||| Canonical closure signature bound to a `TClosure cid` family.
public export
record ClosSig where
  constructor MkClosSig
  argParams : List (Ty, OwnershipMode)
  resTy     : Ty

public export
Eq ClosSig where
  a == b = a.argParams == b.argParams && a.resTy == b.resTy

public export
Show ClosSig where
  show s = "(" ++ show s.argParams ++ ") -> " ++ show s.resTy

public export
ClosEnv : Type
ClosEnv = List ClosSig
