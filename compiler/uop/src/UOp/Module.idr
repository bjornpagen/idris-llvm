-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Function signatures and erased callee evidence.
module UOp.Module

import UOp.ExtSym
import UOp.Types

%default total

||| Signature of a monomorphic UOp function.
public export
record FnSig where
  constructor MkFnSig
  fnName : String
  params : List (Ty, OwnershipMode)
  retTy  : Ty

public export
Eq FnSig where
  a == b = a.fnName == b.fnName && a.params == b.params && a.retTy == b.retTy

||| A call's name and signature must belong to the same declaration.
public export
data FnVar : List FnSig -> FnSig -> Type where
  FHere  : FnVar (s :: ss) s
  FThere : FnVar ss s -> FnVar (q :: ss) s
