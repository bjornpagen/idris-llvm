-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Declarations and lifting records for functions and suspensions.
module UOp.Pass.DefuncTypes

import Data.List
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

-- Public pass statistics & module-level verification helpers

public export
record DefuncStats where
  constructor MkDefuncStats
  lambdasLowered     : Nat
  appliesDispatched  : Nat
  sumsCreated        : Nat
  dispatchFnsCreated : Nat

public export
emptyDefuncStats : DefuncStats
emptyDefuncStats = MkDefuncStats 0 0 0 0

public export
Eq DefuncStats where
  a == b = a.lambdasLowered     == b.lambdasLowered
        && a.appliesDispatched  == b.appliesDispatched
        && a.sumsCreated        == b.sumsCreated
        && a.dispatchFnsCreated == b.dispatchFnsCreated

public export
Show DefuncStats where
  show s = "DefuncStats(lambdas=" ++ show s.lambdasLowered
        ++ ", applies=" ++ show s.appliesDispatched
        ++ ", sums=" ++ show s.sumsCreated
        ++ ", dispatchFns=" ++ show s.dispatchFnsCreated ++ ")"

public export
moduleFnSigs : UIRModule -> List FnSig
moduleFnSigs m = map graphSignature m.fns

-- A closure may enclose a suspension. Closing the latter is the
-- stronger boundary and must also exclude every remaining closure.
public export
data CloseStage = Functions | Suspensions

mutual
  public export
  closedTy : CloseStage -> Ty -> Bool
  closedTy _ (TClosure _) = False
  closedTy k (TMemo a) = case k of Functions => closedTy Functions a; Suspensions => False
  closedTy k (TProd ts) = closedTys k ts
  closedTy k (TArray _ a) = closedTy k a
  closedTy k (TLArray _ a) = closedTy k a
  closedTy k (TIOArray a) = closedTy k a
  closedTy k (TIORef a) = closedTy k a
  closedTy k (THolePtr a) = closedTy k a
  closedTy k (TVec _ a) = closedTy k a
  closedTy _ _ = True

  public export
  closedTys : CloseStage -> List Ty -> Bool
  closedTys _ [] = True
  closedTys k (a :: ts) = closedTy k a && closedTys k ts

export
allClosed : CloseStage -> FnGraph -> Bool
allClosed k fg = closedTy k fg.retTy
              && all (all (closedTy k . argTy) . args) fg.regions
              && all (closedTy k . (.ty)) fg.nodes

||| Family numbers name declarations. Body and layout errors have no
||| invented family number, even when the declaration table is empty.
public export
data DefuncError
  = InvalidFamily Nat String
  | InvalidBody String String
  | InvalidLayout String

public export
Show DefuncError where
  show (InvalidFamily n e) = "closure #" ++ show n ++ ": " ++ e
  show (InvalidBody name e) = "@" ++ name ++ ": " ++ e
  show (InvalidLayout e) = e

export
dispatchNameFor : Nat -> String
dispatchNameFor cid = "__idris_apply_clos_" ++ show cid

public export
record LambdaSite where
  constructor MkLambdaSite
  fnIdx       : Nat
  closId      : Nat
  depth       : Nat
  ctorId      : Nat
  lamNodeId   : UOpId
  bodyRgn     : RegionId
  liftedName  : String
  capParams   : List (Ty, OwnershipMode)

||| The signature is the checked declaration. Sites supply only the
||| environment fields and their deterministic constructor order.
public export
record ResolvedFamily where
  constructor MkResolvedFamily
  closId        : Nat
  sumId         : Nat
  dispatchName  : String
  sig           : ClosSig
  sites         : List LambdaSite
