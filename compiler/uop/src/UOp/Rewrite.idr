-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Checked binding transformations for the lowering proofs.
module UOp.Rewrite

import Data.List
import Data.Vect
import Decidable.Equality
import UOp.Bits
import UOp.Eval
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

||| Definitional `Maybe` bind so rewrite proofs reduce without monad indirection.
public export
bindM : Maybe a -> (a -> Maybe b) -> Maybe b
bindM Nothing  _ = Nothing
bindM (Just x) f = f x

||| Remove the head variable `Here` from a `Var (u :: ctx) t` if unused.
public export
strengthenVar : Var (u :: ctx) t -> Maybe (Var ctx t)
strengthenVar Here      = Nothing
strengthenVar (There v) = Just v

public export
strengthenAllVars : AllVars (u :: ctx) ts -> Maybe (AllVars ctx ts)
strengthenAllVars NilV = Just NilV
strengthenAllVars (ConsV v vs) =
  bindM (strengthenVar v) (\v' =>
  bindM (strengthenAllVars vs) (\vs' => Just (ConsV v' vs')))

public export
strengthenVectVars : Vect n (Var (u :: ctx) t) -> Maybe (Vect n (Var ctx t))
strengthenVectVars [] = Just []
strengthenVectVars (v :: vs) =
  bindM (strengthenVar v) (\v' =>
  bindM (strengthenVectVars vs) (\vs' => Just (v' :: vs')))

0 unshiftCast : (cop : CastOp) -> {0 gctx : GuardCtx} -> {0 i : Nat} ->
                CastDomain cop (S i) (shiftGuards gctx) -> CastDomain cop i gctx
unshiftCast cop domain with (castNeedsFinite cop)
  _ | True = unshiftGuardElem domain
  _ | False = ()

public export
strengthenBinding : Binding tenv (u :: ctx) (shiftGuards gctx) t -> Maybe (Binding tenv ctx gctx t)
strengthenBinding (EConst c) = Just (EConst c)
strengthenBinding (EAluUnary op v r {tyOk}) =
  bindM (strengthenVar v) (\v' => Just (EAluUnary op v' r {tyOk}))
strengthenBinding (EAluBin op v1 v2 r {tyOk}) =
  bindM (strengthenVar v1) (\v1' =>
  bindM (strengthenVar v2) (\v2' => Just (EAluBin op v1' v2' r {tyOk})))
strengthenBinding (EAluDiv op a v1 Here {tyOk}) = Nothing
strengthenBinding (EAluDiv op a v1 (There v2) {guarded} {tyOk}) =
  bindM (strengthenVar v1) (\v1' => Just (EAluDiv op a v1' v2 {guarded = unshiftGuardElem guarded} {tyOk}))
strengthenBinding (ECast cop Here r) = Nothing
strengthenBinding (ECast cop (There v) r {tyOk} {domain}) =
  Just (ECast cop v r {tyOk} {domain = unshiftCast cop domain})
strengthenBinding (EWhere a vc vt vf) =
  bindM (strengthenVar vc) (\vc' =>
  bindM (strengthenVar vt) (\vt' =>
  bindM (strengthenVar vf) (\vf' => Just (EWhere a vc' vt' vf'))))
strengthenBinding (EFieldVal sid cid fidx fty {ok} v) =
  bindM (strengthenVar v) (\v' => Just (EFieldVal sid cid fidx fty {ok} v'))
strengthenBinding (ETag v) =
  bindM (strengthenVar v) (\v' => Just (ETag v'))
strengthenBinding (EArrayIndex a arr idxs {slot}) =
  bindM (strengthenVar arr) (\arr' =>
  bindM (strengthenVectVars idxs) (\idxs' => Just (EArrayIndex a arr' idxs' {slot})))
strengthenBinding (EArrayView a arr rk off exts strs {slot}) =
  bindM (strengthenVar arr) (\arr' =>
  bindM (strengthenVar off) (\off' =>
  bindM (strengthenVectVars exts) (\exts' =>
  bindM (strengthenVectVars strs) (\strs' => Just (EArrayView a arr' rk off' exts' strs' {slot})))))
||| Known-constant tracking context parallel to `ctx`.
public export
data KnownConst : List Ty -> Type where
  KCNil  : KnownConst []
  KCCons : Maybe ConstVal -> KnownConst ctx -> KnownConst (t :: ctx)

public export
lookupKnown : KnownConst ctx -> Var ctx t -> Maybe ConstVal
lookupKnown (KCCons mc _) Here      = mc
lookupKnown (KCCons _ ks) (There v) = lookupKnown ks v

||| Convert a canonical runtime scalar value back into a `ConstVal`, requiring
||| an exact bitmask witness on integers so `constToVal` is a provable left-inverse.
public export
valToConst : Val -> Maybe ConstVal
valToConst (VBits w s n) =
  case decEq (maskBits w n) n of
    Yes _ => Just (CBits w s n)
    No  _ => Nothing
valToConst (VBool b)   = Just (CBool b)
valToConst (VChar ch)  = Just (CChar ch)
valToConst (VBig n)    = Just (CBig n)
valToConst (VF64 bits) = Just (CF64 bits)
valToConst _           = Nothing

public export
rightValToConst : Either MachineFault Val -> Maybe ConstVal
rightValToConst (Right v) = valToConst v
rightValToConst (Left _)  = Nothing

||| Fold `EAluUnary`, `EAluBin`, `EAluDiv`, `ECast`, and `EWhere` when operands are known constants.
public export
constFoldExpr : KnownConst ctx -> Binding tenv ctx gctx t -> Maybe ConstVal
constFoldExpr _ (EConst c) = Just c
constFoldExpr kc (EAluUnary op v _) =
  bindM (lookupKnown kc v) (\c => rightValToConst (evalAlu op [constToVal c]))
constFoldExpr kc (EAluBin op v1 v2 _) =
  bindM (lookupKnown kc v1) (\c1 =>
  bindM (lookupKnown kc v2) (\c2 => rightValToConst (evalAlu op [constToVal c1, constToVal c2])))
constFoldExpr kc (EAluDiv op _ v1 v2) =
  bindM (lookupKnown kc v1) (\c1 =>
  bindM (lookupKnown kc v2) (\c2 => rightValToConst (evalAlu op [constToVal c1, constToVal c2])))
constFoldExpr kc (ECast cop v resTy) =
  bindM (lookupKnown kc v) (\c => rightValToConst (evalCast cop resTy (constToVal c)))
constFoldExpr kc (EWhere _ vc vt vf) =
  bindM (lookupKnown kc vc) (\c =>
    case c of
      CBool b => if b then lookupKnown kc vt else lookupKnown kc vf
      _       => Nothing)
constFoldExpr _ _ = Nothing

||| A known value can replace a binding only at the very same type.
public export
foldBinding : {t : Ty} -> KnownConst ctx -> Binding tenv ctx gctx t -> Binding tenv ctx gctx t
foldBinding {t} kc e =
  case constFoldExpr kc e of
    Nothing => e
    Just c => case decEqTy (constTy c) t of
      Yes eq => rewrite sym eq in EConst c
      No _ => e
