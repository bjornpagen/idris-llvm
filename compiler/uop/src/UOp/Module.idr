-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Whole-program UOp module schema: function signatures, typed callee indices,
||| and static `.rodata` cell declarations.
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

||| Well-scoped index into a module's function signature table (replaces raw strings).
public export
data FnVar : List FnSig -> FnSig -> Type where
  FHere  : FnVar (s :: ss) s
  FThere : FnVar ss s -> FnVar (q :: ss) s

public export
fnVarIdx : FnVar sigs s -> Nat
fnVarIdx FHere      = 0
fnVarIdx (FThere f) = S (fnVarIdx f)

public export
lookupFnSigByName : String -> List FnSig -> Maybe FnSig
lookupFnSigByName _ [] = Nothing
lookupFnSigByName nm (s :: ss) = if s.fnName == nm then Just s else lookupFnSigByName nm ss

public export
lookupFnSigByIdx : Nat -> List FnSig -> Maybe FnSig
lookupFnSigByIdx _ [] = Nothing
lookupFnSigByIdx Z (s :: _) = Just s
lookupFnSigByIdx (S k) (_ :: ss) = lookupFnSigByIdx k ss

||| Immutable `.rodata` static constant value (`rc == 0`, never mutated or freed).
public export
data StaticVal : Type where
  SVUnit : StaticVal
  SVBool : Bool -> StaticVal
  SVBits : Integer -> StaticVal
  SVF64  : Bits64 -> StaticVal
  SVChar : Char -> StaticVal
  SVBig  : Integer -> StaticVal
  SVStr  : String -> StaticVal
  SVAtom : (sumId : Nat) -> (ctorId : Nat) -> StaticVal
  SVRef  : (staticId : Nat) -> StaticVal

||| Static `.rodata` constructor cell entry.
public export
record StaticCell where
  constructor MkStaticCell
  staticId : Nat
  sumId    : Nat
  ctorId   : Nat
  fields   : List StaticVal
