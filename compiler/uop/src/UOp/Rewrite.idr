-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Verified algebraic, constant-folding, branch-folding, and dead-pure-binding
||| rewrites over intrinsically typed `PureExpr` and `Region` terms.
module UOp.Rewrite

import Data.List
import Data.Vect
import Decidable.Equality
import UOp.Bits
import UOp.Effects
import UOp.Eval
import UOp.ExtSym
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

public export
strengthenPure : PureExpr tenv (u :: ctx) (shiftGuards gctx) t -> Maybe (PureExpr tenv ctx gctx t)
strengthenPure (EConst c) = Just (EConst c)
strengthenPure (EAluUnary op v r {tyOk}) =
  bindM (strengthenVar v) (\v' => Just (EAluUnary op v' r {tyOk}))
strengthenPure (EAluBin op v1 v2 r {tyOk}) =
  bindM (strengthenVar v1) (\v1' =>
  bindM (strengthenVar v2) (\v2' => Just (EAluBin op v1' v2' r {tyOk})))
strengthenPure (EAluDiv op a v1 Here {tyOk}) = Nothing
strengthenPure (EAluDiv op a v1 (There v2) {guarded} {tyOk}) =
  bindM (strengthenVar v1) (\v1' => Just (EAluDiv op a v1' v2 {guarded = unshiftGuardElem guarded} {tyOk}))
strengthenPure (ECast cop v r {tyOk}) =
  bindM (strengthenVar v) (\v' => Just (ECast cop v' r {tyOk}))
strengthenPure (EWhere a vc vt vf) =
  bindM (strengthenVar vc) (\vc' =>
  bindM (strengthenVar vt) (\vt' =>
  bindM (strengthenVar vf) (\vf' => Just (EWhere a vc' vt' vf'))))
strengthenPure (EFieldVal sid cid fidx fty {ok} v) =
  bindM (strengthenVar v) (\v' => Just (EFieldVal sid cid fidx fty {ok} v'))
strengthenPure (ETag v) =
  bindM (strengthenVar v) (\v' => Just (ETag v'))
strengthenPure (EArrayIndex a arr idxs) =
  bindM (strengthenVar arr) (\arr' =>
  bindM (strengthenVectVars idxs) (\idxs' => Just (EArrayIndex a arr' idxs')))
strengthenPure (EArrayView a arr rk off exts strs) =
  bindM (strengthenVar arr) (\arr' =>
  bindM (strengthenVar off) (\off' =>
  bindM (strengthenVectVars exts) (\exts' =>
  bindM (strengthenVectVars strs) (\strs' => Just (EArrayView a arr' rk off' exts' strs')))))
strengthenPure (EExtPure sym {ok} args) =
  bindM (strengthenAllVars args) (\args' => Just (EExtPure sym {ok} args'))

||| Compute the runtime `Ty` of any `PureExpr` directly from its syntax.
public export
pureExprTy : PureExpr tenv ctx gctx t -> Ty
pureExprTy (EConst c)              = constTy c
pureExprTy (EAluUnary _ _ r)       = r
pureExprTy (EAluBin _ _ _ r)       = r
pureExprTy (EAluDiv _ a _ _)       = a
pureExprTy (ECast _ _ r)           = r
pureExprTy (EWhere a _ _ _)        = a
pureExprTy (EFieldVal _ _ _ fty _) = fty
pureExprTy (ETag _)                = TInt W32 Unsigned
pureExprTy (EArrayIndex a _ _)     = a
pureExprTy (EArrayView a _ rk _ _ _) = TArray rk a
pureExprTy (EExtPure sym _)        = sym.ret

||| Proof that `pureExprTy e = t` (exact runtime-accessible type witness).
public export
pureExprTyExact : (e : PureExpr tenv ctx gctx t) -> pureExprTy e = t
pureExprTyExact (EConst _)              = Refl
pureExprTyExact (EAluUnary _ _ _)       = Refl
pureExprTyExact (EAluBin _ _ _ _)       = Refl
pureExprTyExact (EAluDiv _ _ _ _)       = Refl
pureExprTyExact (ECast _ _ _)           = Refl
pureExprTyExact (EWhere _ _ _ _)        = Refl
pureExprTyExact (EFieldVal _ _ _ _ _)   = Refl
pureExprTyExact (ETag _)                = Refl
pureExprTyExact (EArrayIndex _ _ _)     = Refl
pureExprTyExact (EArrayView _ _ _ _ _ _) = Refl
pureExprTyExact (EExtPure _ _)          = Refl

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
constFoldExpr : KnownConst ctx -> PureExpr tenv ctx gctx t -> Maybe ConstVal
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

||| Rewrite a pure expression via constant folding using `decEqTy` + `pureExprTyExact`
||| (zero `believe_me`).
public export
rewritePureExpr : KnownConst ctx -> PureExpr tenv ctx gctx t -> PureExpr tenv ctx gctx t
rewritePureExpr kc e =
  case constFoldExpr kc e of
    Nothing => e
    Just c  =>
      case decEqTy (constTy c) (pureExprTy e) of
        Yes eq => rewrite sym (pureExprTyExact e) in rewrite sym eq in EConst c
        No  _  => e

mutual
  dceArms : KnownConst ctx ->
            List (Integer, Region tenv sigs cenv ph joins loops ctx gctx retT) ->
            List (Integer, Region tenv sigs cenv ph joins loops ctx gctx retT)
  dceArms _ [] = []
  dceArms kc ((k, r) :: rest) = (k, dcePurePrefix kc r) :: dceArms kc rest

  pickAndOptArm : KnownConst ctx -> Integer ->
                  List (Integer, Region tenv sigs cenv ph joins loops ctx gctx retT) ->
                  Region tenv sigs cenv ph joins loops ctx gctx retT ->
                  Region tenv sigs cenv ph joins loops ctx gctx retT
  pickAndOptArm kc _ [] defArm = dcePurePrefix kc defArm
  pickAndOptArm kc key ((k, r) :: rest) defArm =
    if key == k then dcePurePrefix kc r else pickAndOptArm kc key rest defArm

  ||| Constant-folding + constant-switch-folding + dead-pure-binding elimination.
  public export
  dcePurePrefix : KnownConst ctx -> Region tenv sigs cenv ph joins loops ctx gctx retT ->
                  Region tenv sigs cenv ph joins loops ctx gctx retT
  dcePurePrefix kc (SPure e k) =
    let e'  = rewritePureExpr kc e
        mc  = case e' of EConst c => Just c; _ => Nothing
        k'  = dcePurePrefix (KCCons mc kc) k
    in case k' of
         TReturn (There v)  => TReturn v
         TCrash c l Nothing => TCrash c l Nothing
         TUnreachable tr    => TUnreachable tr
         _                  => SPure e' k'
  dcePurePrefix kc (TSwitch {scrutOk} scrut arms defArm) =
    case lookupKnown kc scrut of
      Just (CBits w s raw) => pickAndOptArm kc (interpBits w s raw) arms defArm
      Just (CBool b)       => pickAndOptArm kc (if b then 1 else 0) arms defArm
      _                    => TSwitch {scrutOk} scrut (dceArms kc arms) (dcePurePrefix kc defArm)
  dcePurePrefix _ r = r

||| Apply `dcePurePrefix` to a complete `TypedFn`.
public export
optimizeTypedFn : TypedFn tenv sigs cenv ph -> TypedFn tenv sigs cenv ph
optimizeTypedFn fn =
  let initKC = mkUnknown (map Builtin.fst fn.params)
  in MkTypedFn fn.fnName fn.params fn.retTy (dcePurePrefix initKC fn.body)
  where
    mkUnknown : (ts : List Ty) -> KnownConst ts
    mkUnknown []        = KCNil
    mkUnknown (_ :: ts) = KCCons Nothing (mkUnknown ts)
