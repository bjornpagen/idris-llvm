-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Checked binding transformations for the lowering proofs.
module UOp.Rewrite

import Data.List
import Data.Vect
import UOp.Bits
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

0 unshiftDivGuard : (op : AluOp) -> (a : Ty) -> (v : Var ctx a) ->
                    (0 tyOk : AluDivTyping op a) -> {0 fctx : FactCtx ctx} ->
                    DivGuard op a (There {u} v) (shiftFacts {u} fctx) -> DivGuard op a v fctx
unshiftDivGuard _ _ v ADTUDiv      g = unshiftFactElem g
unshiftDivGuard _ _ v ADTURem      g = unshiftFactElem g
unshiftDivGuard _ _ v ADTEuclidDiv g = unshiftFactElem g
unshiftDivGuard _ _ v ADTEuclidMod g = unshiftFactElem g

0 unshiftCast : (cop : CastOp) -> {a : Ty} -> (v : Var ctx a) ->
                (0 tyOk : CastTyping cop a resTy) -> {0 fctx : FactCtx ctx} ->
                CastDomain cop (There {u} v) tyOk (shiftFacts {u} fctx) -> CastDomain cop v tyOk fctx
unshiftCast CastFPToSI    v (CTFPToSI {flt}) d = unshiftFactElem d
unshiftCast CastFPToUI    v (CTFPToUI {flt}) d = unshiftFactElem d
unshiftCast CastZExt      _ _ _ = ()
unshiftCast CastSExt      _ _ _ = ()
unshiftCast CastTrunc     _ _ _ = ()
unshiftCast CastSIToFP    _ _ _ = ()
unshiftCast CastUIToFP    _ _ _ = ()
unshiftCast CastBitcast   _ _ _ = ()
unshiftCast CastNumWiden  _ _ _ = ()
unshiftCast CastNumNarrow _ _ _ = ()

public export
strengthenBinding : Binding tenv (u :: ctx) (shiftFacts {u} fctx) t -> Maybe (Binding tenv ctx fctx t)
strengthenBinding (EConst c {constOk}) = Just (EConst c {constOk})
strengthenBinding (EAluUnary op v r {tyOk}) =
  bindM (strengthenVar v) (\v' => Just (EAluUnary op v' r {tyOk}))
strengthenBinding (EAluBin op v1 v2 r {tyOk}) =
  bindM (strengthenVar v1) (\v1' =>
  bindM (strengthenVar v2) (\v2' => Just (EAluBin op v1' v2' r {tyOk})))
strengthenBinding (EAluDiv op a v1 Here {tyOk}) = Nothing
strengthenBinding (EAluDiv op a v1 (There v2) {tyOk} {guarded}) =
  bindM (strengthenVar v1) (\v1' => Just (EAluDiv op a v1' v2 {tyOk} {guarded = unshiftDivGuard op a v2 tyOk guarded}))
strengthenBinding (EAluTernary op v1 v2 v3 r {tyOk}) =
  bindM (strengthenVar v1) (\v1' =>
  bindM (strengthenVar v2) (\v2' =>
  bindM (strengthenVar v3) (\v3' => Just (EAluTernary op v1' v2' v3' r {tyOk}))))
strengthenBinding (ECast cop Here r) = Nothing
strengthenBinding (ECast cop (There v) r {tyOk} {domain}) =
  Just (ECast cop v r {tyOk} {domain = unshiftCast cop v tyOk domain})
strengthenBinding (EWhere a {nonLin} vc vt vf) =
  bindM (strengthenVar vc) (\vc' =>
  bindM (strengthenVar vt) (\vt' =>
  bindM (strengthenVar vf) (\vf' => Just (EWhere a {nonLin} vc' vt' vf'))))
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

||| Type-indexed known-constant entry carrying erased type and schema proofs.
public export
record KnownEntry (0 tenv : TypeEnv) (0 t : Ty) where
  constructor MkKnownEntry
  val       : ConstVal
  0 tyEq    : constTy val = t
  0 validOk : constValid tenv val = True

||| Typed known-constant tracking context parallel to `ctx`.
public export
data KnownConst : (0 tenv : TypeEnv) -> List Ty -> Type where
  KCNil  : KnownConst tenv []
  KCCons : Maybe (KnownEntry tenv t) -> KnownConst tenv ctx -> KnownConst tenv (t :: ctx)

public export
lookupKnown : KnownConst tenv ctx -> Var ctx t -> Maybe (KnownEntry tenv t)
lookupKnown (KCCons mc _) Here      = mc
lookupKnown (KCCons _ ks) (There v) = lookupKnown ks v

||| Normalize scalar literal operands identically to the evaluator's literal view.
public export
scalarConst : ConstVal -> Maybe ConstVal
scalarConst (CBits w s n) = Just (CBits w s (maskBits w n))
scalarConst (CBool b)     = Just (CBool b)
scalarConst (CChar c)     = Just (CChar c)
scalarConst (CFin b v)    = Just (CFin b v)
scalarConst (CBig n)      = Just (CBig n)
scalarConst (CF64 b)      = Just (CF64 b)
scalarConst _             = Nothing

public export
0 scalarConstTy : (c, c' : ConstVal) -> scalarConst c = Just c' -> constTy c' = constTy c
scalarConstTy (CBits _ _ _) _ Refl = Refl
scalarConstTy (CBool _)     _ Refl = Refl
scalarConstTy (CChar _)     _ Refl = Refl
scalarConstTy (CFin _ _)    _ Refl = Refl
scalarConstTy (CBig _)      _ Refl = Refl
scalarConstTy (CF64 _)      _ Refl = Refl
scalarConstTy CUnit         _ Refl impossible
scalarConstTy (CStr _)      _ Refl impossible
scalarConstTy (CAtom _ _)   _ Refl impossible

0 ifJust : (b : Bool) -> (0 x : Lazy a) -> {0 y : a} ->
           (if b then Just (Force x) else Nothing) = Just y -> Force x = y
ifJust True  _ Refl = Refl
ifJust False _ Refl impossible

0 mapJustEq : {0 f : a -> b} -> (mx : Maybe a) -> {0 y : b} ->
              map f mx = Just y -> (x : a ** (mx = Just x, f x = y))
mapJustEq Nothing  Refl impossible
mapJustEq (Just x) Refl = (x ** (Refl, Refl))

0 intConstShape : (c : ConstVal) -> constTy c = TInt w s -> (n : Integer ** c = CBits w s n)
intConstShape (CBits _ _ n) Refl = (n ** Refl)
intConstShape CUnit         Refl impossible
intConstShape (CBool _)     Refl impossible
intConstShape (CF64 _)      Refl impossible
intConstShape (CChar _)     Refl impossible
intConstShape (CBig _)      Refl impossible
intConstShape (CStr _)      Refl impossible
intConstShape (CAtom _ _)   Refl impossible
intConstShape (CFin _ _)    Refl impossible

public export
0 boolConstShape : (c : ConstVal) -> constTy c = TBool -> (b : Bool ** c = CBool b)
boolConstShape (CBool b)     Refl = (b ** Refl)
boolConstShape CUnit         Refl impossible
boolConstShape (CBits _ _ _) Refl impossible
boolConstShape (CF64 _)      Refl impossible
boolConstShape (CChar _)     Refl impossible
boolConstShape (CBig _)      Refl impossible
boolConstShape (CStr _)      Refl impossible
boolConstShape (CAtom _ _)   Refl impossible
boolConstShape (CFin _ _)    Refl impossible

0 charConstShape : (c : ConstVal) -> constTy c = TChar -> (ch : Char ** c = CChar ch)
charConstShape (CChar ch)    Refl = (ch ** Refl)
charConstShape CUnit         Refl impossible
charConstShape (CBool _)     Refl impossible
charConstShape (CBits _ _ _) Refl impossible
charConstShape (CF64 _)      Refl impossible
charConstShape (CBig _)      Refl impossible
charConstShape (CStr _)      Refl impossible
charConstShape (CAtom _ _)   Refl impossible
charConstShape (CFin _ _)    Refl impossible

0 finConstShape : (c : ConstVal) -> constTy c = TFin b -> (v : Bits64 ** c = CFin b v)
finConstShape (CFin _ v)    Refl = (v ** Refl)
finConstShape CUnit         Refl impossible
finConstShape (CBool _)     Refl impossible
finConstShape (CBits _ _ _) Refl impossible
finConstShape (CF64 _)      Refl impossible
finConstShape (CChar _)     Refl impossible
finConstShape (CBig _)      Refl impossible
finConstShape (CStr _)      Refl impossible
finConstShape (CAtom _ _)   Refl impossible

0 vecConstAbsurd : (c : ConstVal) -> constTy c = TVec n el -> Void
vecConstAbsurd CUnit         Refl impossible
vecConstAbsurd (CBool _)     Refl impossible
vecConstAbsurd (CBits _ _ _) Refl impossible
vecConstAbsurd (CF64 _)      Refl impossible
vecConstAbsurd (CChar _)     Refl impossible
vecConstAbsurd (CBig _)      Refl impossible
vecConstAbsurd (CStr _)      Refl impossible
vecConstAbsurd (CAtom _ _)   Refl impossible
vecConstAbsurd (CFin _ _)    Refl impossible

0 floatConstShape : (0 flt : IsArithFloat t) -> (c : ConstVal) -> constTy c = t ->
                    (b : Bits64 ** (t = TF64, c = CF64 b))
floatConstShape AFF64  (CF64 b)      Refl = (b ** (Refl, Refl))
floatConstShape AFF64  CUnit         Refl impossible
floatConstShape AFF64  (CBool _)     Refl impossible
floatConstShape AFF64  (CBits _ _ _) Refl impossible
floatConstShape AFF64  (CChar _)     Refl impossible
floatConstShape AFF64  (CBig _)      Refl impossible
floatConstShape AFF64  (CStr _)      Refl impossible
floatConstShape AFF64  (CAtom _ _)   Refl impossible
floatConstShape AFF64  (CFin _ _)    Refl impossible
floatConstShape AFF16  CUnit         Refl impossible
floatConstShape AFF16  (CBool _)     Refl impossible
floatConstShape AFF16  (CBits _ _ _) Refl impossible
floatConstShape AFF16  (CF64 _)      Refl impossible
floatConstShape AFF16  (CChar _)     Refl impossible
floatConstShape AFF16  (CBig _)      Refl impossible
floatConstShape AFF16  (CStr _)      Refl impossible
floatConstShape AFF16  (CAtom _ _)   Refl impossible
floatConstShape AFF16  (CFin _ _)    Refl impossible
floatConstShape AFBF16 CUnit         Refl impossible
floatConstShape AFBF16 (CBool _)     Refl impossible
floatConstShape AFBF16 (CBits _ _ _) Refl impossible
floatConstShape AFBF16 (CF64 _)      Refl impossible
floatConstShape AFBF16 (CChar _)     Refl impossible
floatConstShape AFBF16 (CBig _)      Refl impossible
floatConstShape AFBF16 (CStr _)      Refl impossible
floatConstShape AFBF16 (CAtom _ _)   Refl impossible
floatConstShape AFBF16 (CFin _ _)    Refl impossible
floatConstShape AFF32  CUnit         Refl impossible
floatConstShape AFF32  (CBool _)     Refl impossible
floatConstShape AFF32  (CBits _ _ _) Refl impossible
floatConstShape AFF32  (CF64 _)      Refl impossible
floatConstShape AFF32  (CChar _)     Refl impossible
floatConstShape AFF32  (CBig _)      Refl impossible
floatConstShape AFF32  (CStr _)      Refl impossible
floatConstShape AFF32  (CAtom _ _)   Refl impossible
floatConstShape AFF32  (CFin _ _)    Refl impossible

0 evalAluUnaryTy : {0 tenv : TypeEnv} -> {0 op : AluOp} -> {0 a, r : Ty} ->
                   (0 tyOk : AluUnaryTyping op a r) -> (c : ConstVal) -> (0 cTy : constTy c = a) ->
                   (res : ConstVal) -> evalAluConst op [c] = Just res ->
                   (constTy res = r, constValid tenv res = True)
evalAluUnaryTy AUTNeg          c cTy _ eq = let (_ ** Refl) = intConstShape c cTy in case eq of Refl => (Refl, Refl)
evalAluUnaryTy AUTBitNot       c cTy _ eq = let (_ ** Refl) = intConstShape c cTy in case eq of Refl => (Refl, Refl)
evalAluUnaryTy AUTNot          c cTy _ eq = let (_ ** Refl) = boolConstShape c cTy in case eq of Refl => (Refl, Refl)
evalAluUnaryTy (AUTFNeg {flt}) c cTy _ eq =
  let (_ ** (Refl, Refl)) = floatConstShape flt c cTy in case eq of Refl => (Refl, Refl)
evalAluUnaryTy AUTPopcnt       c cTy _ eq = let (_ ** Refl) = intConstShape c cTy in case eq of Refl => (Refl, Refl)
evalAluUnaryTy AUTClz          c cTy _ eq = let (_ ** Refl) = intConstShape c cTy in case eq of Refl => (Refl, Refl)
evalAluUnaryTy AUTCtz          c cTy _ eq = let (_ ** Refl) = intConstShape c cTy in case eq of Refl => (Refl, Refl)
evalAluUnaryTy AUTBswap        c cTy _ eq = let (_ ** Refl) = intConstShape c cTy in case eq of Refl => (Refl, Refl)
evalAluUnaryTy (AUTSqrt  {flt}) c cTy _ eq = let (_ ** (Refl, Refl)) = floatConstShape flt c cTy in case eq of Refl impossible
evalAluUnaryTy (AUTSin   {flt}) c cTy _ eq = let (_ ** (Refl, Refl)) = floatConstShape flt c cTy in case eq of Refl impossible
evalAluUnaryTy (AUTCos   {flt}) c cTy _ eq = let (_ ** (Refl, Refl)) = floatConstShape flt c cTy in case eq of Refl impossible
evalAluUnaryTy (AUTTan   {flt}) c cTy _ eq = let (_ ** (Refl, Refl)) = floatConstShape flt c cTy in case eq of Refl impossible
evalAluUnaryTy (AUTASin  {flt}) c cTy _ eq = let (_ ** (Refl, Refl)) = floatConstShape flt c cTy in case eq of Refl impossible
evalAluUnaryTy (AUTACos  {flt}) c cTy _ eq = let (_ ** (Refl, Refl)) = floatConstShape flt c cTy in case eq of Refl impossible
evalAluUnaryTy (AUTATan  {flt}) c cTy _ eq = let (_ ** (Refl, Refl)) = floatConstShape flt c cTy in case eq of Refl impossible
evalAluUnaryTy (AUTExp   {flt}) c cTy _ eq = let (_ ** (Refl, Refl)) = floatConstShape flt c cTy in case eq of Refl impossible
evalAluUnaryTy (AUTLog   {flt}) c cTy _ eq = let (_ ** (Refl, Refl)) = floatConstShape flt c cTy in case eq of Refl impossible
evalAluUnaryTy (AUTFloor {flt}) c cTy _ eq = let (_ ** (Refl, Refl)) = floatConstShape flt c cTy in case eq of Refl impossible
evalAluUnaryTy (AUTCeil  {flt}) c cTy _ eq = let (_ ** (Refl, Refl)) = floatConstShape flt c cTy in case eq of Refl impossible
evalAluUnaryTy (AUTRecip {flt}) c cTy _ eq = let (_ ** (Refl, Refl)) = floatConstShape flt c cTy in case eq of Refl impossible
evalAluUnaryTy (AUTExp2  {flt}) c cTy _ eq = let (_ ** (Refl, Refl)) = floatConstShape flt c cTy in case eq of Refl impossible
evalAluUnaryTy (AUTLog2  {flt}) c cTy _ eq = let (_ ** (Refl, Refl)) = floatConstShape flt c cTy in case eq of Refl impossible
evalAluUnaryTy (AUTRsqrt {flt}) c cTy _ eq = let (_ ** (Refl, Refl)) = floatConstShape flt c cTy in case eq of Refl impossible
evalAluUnaryTy AUTSplat         c _   _ eq = case c of
  CUnit => absurd eq; CBool _ => absurd eq; CBits _ _ _ => absurd eq; CF64 _ => absurd eq
  CChar _ => absurd eq; CBig _ => absurd eq; CStr _ => absurd eq; CAtom _ _ => absurd eq; CFin _ _ => absurd eq

0 unguardBin : {0 op : AluOp} -> {0 w : Width} -> {0 s : Signedness} -> {0 a, b : Integer} -> {0 res : ConstVal} ->
               evalAluConst op [CBits w s a, CBits w s b] = Just res ->
               evalAluBinBits op w s a b = Just res
unguardBin {w} {s} eq with (w /= w || s /= s)
  _ | True  = absurd eq
  _ | False = eq

0 guardJustElim : {0 x, res : a} -> (cond : Bool) -> guardJust cond x = Just res -> x = res
guardJustElim True  Refl = Refl
guardJustElim False Refl impossible

0 evalBinBitsTy : {0 tenv : TypeEnv} -> {0 op : AluOp} -> {0 w : Width} -> {0 s : Signedness} -> {0 r : Ty} ->
                  (0 tyOk : AluBinTyping op (TInt w s) (TInt w s) r) -> {0 a, b : Integer} ->
                  {0 res : ConstVal} -> evalAluBinBits op w s a b = Just res ->
                  (constTy res = r, constValid tenv res = True)
evalBinBitsTy ABTAdd   Refl = (Refl, Refl)
evalBinBitsTy ABTSub   Refl = (Refl, Refl)
evalBinBitsTy ABTMul   Refl = (Refl, Refl)
evalBinBitsTy ABTAnd   Refl = (Refl, Refl)
evalBinBitsTy ABTOr    Refl = (Refl, Refl)
evalBinBitsTy ABTXor   Refl = (Refl, Refl)
evalBinBitsTy ABTShlS  Refl = (Refl, Refl)
evalBinBitsTy ABTShlU  Refl = (Refl, Refl)
evalBinBitsTy ABTShrS  Refl = (Refl, Refl)
evalBinBitsTy ABTShrU  Refl = (Refl, Refl)
evalBinBitsTy ABTMin   Refl = (Refl, Refl)
evalBinBitsTy ABTMax   Refl = (Refl, Refl)
evalBinBitsTy ABTRotl  Refl = (Refl, Refl)
evalBinBitsTy ABTMulHi Refl = (Refl, Refl)
evalBinBitsTy ABTEqInt Refl = (Refl, Refl)
evalBinBitsTy ABTNeInt Refl = (Refl, Refl)
evalBinBitsTy ABTSLt   Refl = (Refl, Refl)
evalBinBitsTy ABTSLe   Refl = (Refl, Refl)
evalBinBitsTy ABTULt   Refl = (Refl, Refl)
evalBinBitsTy ABTULe   Refl = (Refl, Refl)
evalBinBitsTy ABTLut4  p    = absurd p

0 evalBinIntTy : {0 tenv : TypeEnv} -> {0 op : AluOp} -> {0 w : Width} -> {0 s : Signedness} -> {0 r : Ty} ->
                 (0 tyOk : AluBinTyping op (TInt w s) (TInt w s) r) -> (a, b : Integer) ->
                 (res : ConstVal) -> evalAluConst op [CBits w s a, CBits w s b] = Just res ->
                 (constTy res = r, constValid tenv res = True)
evalBinIntTy tyOk _ _ _ eq = evalBinBitsTy tyOk (unguardBin eq)

0 evalAluBinTy : {0 tenv : TypeEnv} -> {0 op : AluOp} -> {0 a, b, r : Ty} ->
                 (0 tyOk : AluBinTyping op a b r) -> (c1, c2 : ConstVal) ->
                 (0 t1 : constTy c1 = a) -> (0 t2 : constTy c2 = b) ->
                 (res : ConstVal) -> evalAluConst op [c1, c2] = Just res ->
                 (constTy res = r, constValid tenv res = True)
evalAluBinTy ABTAdd      c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalBinIntTy ABTAdd x y res eq
evalAluBinTy ABTSub      c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalBinIntTy ABTSub x y res eq
evalAluBinTy ABTMul      c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalBinIntTy ABTMul x y res eq
evalAluBinTy ABTAnd      c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalBinIntTy ABTAnd x y res eq
evalAluBinTy ABTOr       c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalBinIntTy ABTOr x y res eq
evalAluBinTy ABTXor      c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalBinIntTy ABTXor x y res eq
evalAluBinTy ABTShlS     c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalBinIntTy ABTShlS x y res eq
evalAluBinTy ABTShlU     c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalBinIntTy ABTShlU x y res eq
evalAluBinTy ABTShrS     c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalBinIntTy ABTShrS x y res eq
evalAluBinTy ABTShrU     c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalBinIntTy ABTShrU x y res eq
evalAluBinTy ABTMin      c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalBinIntTy ABTMin x y res eq
evalAluBinTy ABTMax      c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalBinIntTy ABTMax x y res eq
evalAluBinTy ABTRotl     c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalBinIntTy ABTRotl x y res eq
evalAluBinTy ABTMulHi    c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalBinIntTy ABTMulHi x y res eq
evalAluBinTy ABTEqInt    c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalBinIntTy ABTEqInt x y res eq
evalAluBinTy ABTNeInt    c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalBinIntTy ABTNeInt x y res eq
evalAluBinTy ABTSLt      c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalBinIntTy ABTSLt x y res eq
evalAluBinTy ABTSLe      c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalBinIntTy ABTSLe x y res eq
evalAluBinTy ABTULt      c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalBinIntTy ABTULt x y res eq
evalAluBinTy ABTULe      c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalBinIntTy ABTULe x y res eq
evalAluBinTy ABTEqBool   c1 c2 t1 t2 _ eq = let (_ ** Refl) = boolConstShape c1 t1; (_ ** Refl) = boolConstShape c2 t2 in case eq of Refl => (Refl, Refl)
evalAluBinTy ABTNeBool   c1 c2 t1 t2 _ eq = let (_ ** Refl) = boolConstShape c1 t1; (_ ** Refl) = boolConstShape c2 t2 in case eq of Refl => (Refl, Refl)
evalAluBinTy ABTEqChar   c1 c2 t1 t2 _ eq = let (_ ** Refl) = charConstShape c1 t1; (_ ** Refl) = charConstShape c2 t2 in case eq of Refl => (Refl, Refl)
evalAluBinTy ABTNeChar   c1 c2 t1 t2 _ eq = let (_ ** Refl) = charConstShape c1 t1; (_ ** Refl) = charConstShape c2 t2 in case eq of Refl => (Refl, Refl)
evalAluBinTy (ABTEqFin {b}) c1 c2 t1 t2 _ eq =
  let (_ ** Refl) = finConstShape c1 t1; (_ ** Refl) = finConstShape c2 t2
  in rewrite sym (guardJustElim (b == b) eq) in (Refl, Refl)
evalAluBinTy (ABTNeFin {b}) c1 c2 t1 t2 _ eq =
  let (_ ** Refl) = finConstShape c1 t1; (_ ** Refl) = finConstShape c2 t2
  in rewrite sym (guardJustElim (b == b) eq) in (Refl, Refl)
evalAluBinTy (ABTFEq {flt}) c1 c2 t1 t2 _ eq =
  let (_ ** (Refl, Refl)) = floatConstShape flt c1 t1; (_ ** (_, Refl)) = floatConstShape flt c2 t2 in case eq of Refl => (Refl, Refl)
evalAluBinTy (ABTFNe {flt}) c1 c2 t1 t2 _ eq =
  let (_ ** (Refl, Refl)) = floatConstShape flt c1 t1; (_ ** (_, Refl)) = floatConstShape flt c2 t2 in case eq of Refl => (Refl, Refl)
evalAluBinTy (ABTMinFloat {flt}) c1 c2 t1 t2 _ eq =
  let (_ ** (Refl, Refl)) = floatConstShape flt c1 t1; (_ ** (_, Refl)) = floatConstShape flt c2 t2 in absurd eq
evalAluBinTy (ABTMaxFloat {flt}) c1 c2 t1 t2 _ eq =
  let (_ ** (Refl, Refl)) = floatConstShape flt c1 t1; (_ ** (_, Refl)) = floatConstShape flt c2 t2 in absurd eq
evalAluBinTy (ABTFAdd {flt}) c1 c2 t1 t2 _ eq =
  let (_ ** (Refl, Refl)) = floatConstShape flt c1 t1; (_ ** (_, Refl)) = floatConstShape flt c2 t2 in absurd eq
evalAluBinTy (ABTFSub {flt}) c1 c2 t1 t2 _ eq =
  let (_ ** (Refl, Refl)) = floatConstShape flt c1 t1; (_ ** (_, Refl)) = floatConstShape flt c2 t2 in absurd eq
evalAluBinTy (ABTFMul {flt}) c1 c2 t1 t2 _ eq =
  let (_ ** (Refl, Refl)) = floatConstShape flt c1 t1; (_ ** (_, Refl)) = floatConstShape flt c2 t2 in absurd eq
evalAluBinTy (ABTFDiv {flt}) c1 c2 t1 t2 _ eq =
  let (_ ** (Refl, Refl)) = floatConstShape flt c1 t1; (_ ** (_, Refl)) = floatConstShape flt c2 t2 in absurd eq
evalAluBinTy (ABTFPow {flt}) c1 c2 t1 t2 _ eq =
  let (_ ** (Refl, Refl)) = floatConstShape flt c1 t1; (_ ** (_, Refl)) = floatConstShape flt c2 t2 in absurd eq
evalAluBinTy (ABTFLt {flt}) c1 c2 t1 t2 _ eq =
  let (_ ** (Refl, Refl)) = floatConstShape flt c1 t1; (_ ** (_, Refl)) = floatConstShape flt c2 t2 in absurd eq
evalAluBinTy (ABTFLe {flt}) c1 c2 t1 t2 _ eq =
  let (_ ** (Refl, Refl)) = floatConstShape flt c1 t1; (_ ** (_, Refl)) = floatConstShape flt c2 t2 in absurd eq
evalAluBinTy (ABTLut4 {wIdx} {sIdx} {wTbl} {sTbl}) c1 c2 t1 t2 res eq =
  let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2
  in void (lut4Absurd wIdx sIdx wTbl sTbl x y eq)
  where
    0 lut4Absurd : (wa : Width) -> (sa : Signedness) -> (wb : Width) -> (sb : Signedness) ->
                   (x, y : Integer) -> evalAluConst AluLut4 [CBits wa sa x, CBits wb sb y] = Just res -> Void
    lut4Absurd wa sa wb sb _ _ p with (wa /= wb || sa /= sb)
      _ | True  = absurd p
      _ | False = absurd p
evalAluBinTy ABTExtract c1 _ t1 _ _ _ = void (vecConstAbsurd c1 t1)
evalAluBinTy ABTZipLo   c1 _ t1 _ _ _ = void (vecConstAbsurd c1 t1)
evalAluBinTy ABTZipHi   c1 _ t1 _ _ _ = void (vecConstAbsurd c1 t1)

0 evalDivIntTy : {0 tenv : TypeEnv} -> {0 op : AluOp} -> {0 w : Width} -> {0 s : Signedness} ->
                 (0 tyOk : AluDivTyping op (TInt w s)) -> (a, b : Integer) ->
                 (res : ConstVal) -> evalAluConst op [CBits w s a, CBits w s b] = Just res ->
                 (constTy res = TInt w s, constValid tenv res = True)
evalDivIntTy {w} ADTUDiv      _ b _ eq = rewrite sym (guardJustElim (maskBits w b /= 0) (unguardBin eq)) in (Refl, Refl)
evalDivIntTy {w} ADTURem      _ b _ eq = rewrite sym (guardJustElim (maskBits w b /= 0) (unguardBin eq)) in (Refl, Refl)
evalDivIntTy {w} ADTEuclidDiv _ b _ eq = rewrite sym (guardJustElim (maskBits w b /= 0) (unguardBin eq)) in (Refl, Refl)
evalDivIntTy {w} ADTEuclidMod _ b _ eq = rewrite sym (guardJustElim (maskBits w b /= 0) (unguardBin eq)) in (Refl, Refl)

0 evalAluDivTy : {0 tenv : TypeEnv} -> {0 op : AluOp} -> {0 a : Ty} ->
                 (0 tyOk : AluDivTyping op a) -> (c1, c2 : ConstVal) ->
                 (0 t1 : constTy c1 = a) -> (0 t2 : constTy c2 = a) ->
                 (res : ConstVal) -> evalAluConst op [c1, c2] = Just res ->
                 (constTy res = a, constValid tenv res = True)
evalAluDivTy ADTUDiv      c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalDivIntTy ADTUDiv x y res eq
evalAluDivTy ADTURem      c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalDivIntTy ADTURem x y res eq
evalAluDivTy ADTEuclidDiv c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalDivIntTy ADTEuclidDiv x y res eq
evalAluDivTy ADTEuclidMod c1 c2 t1 t2 res eq = let (x ** Refl) = intConstShape c1 t1; (y ** Refl) = intConstShape c2 t2 in evalDivIntTy ADTEuclidMod x y res eq

0 evalAluTernaryTy : {0 tenv : TypeEnv} -> {0 op : AluOp} -> {0 a, b, c, r : Ty} ->
                     (0 tyOk : AluTernaryTyping op a b c r) -> (c1, c2, c3 : ConstVal) ->
                     (0 t1 : constTy c1 = a) -> (0 t2 : constTy c2 = b) -> (0 t3 : constTy c3 = c) ->
                     (res : ConstVal) -> evalAluConst op [c1, c2, c3] = Just res ->
                     (constTy res = r, constValid tenv res = True)
evalAluTernaryTy (ATTFma {flt}) c1 c2 c3 t1 t2 t3 _ eq =
  let (_ ** (Refl, Refl)) = floatConstShape flt c1 t1
      (_ ** (_, Refl)) = floatConstShape flt c2 t2
      (_ ** (_, Refl)) = floatConstShape flt c3 t3
  in absurd eq
evalAluTernaryTy (ATTLop3 {w} {s}) c1 c2 c3 t1 t2 t3 _ eq =
  let (_ ** Refl) = intConstShape c1 t1
      (_ ** Refl) = intConstShape c2 t2
      (_ ** Refl) = intConstShape c3 t3
  in rewrite sym (guardJustElim (w == w && w == w && s == s && s == s) eq) in (Refl, Refl)
evalAluTernaryTy (ATTPrmt {s}) c1 c2 c3 t1 t2 t3 _ eq =
  let (_ ** Refl) = intConstShape c1 t1
      (_ ** Refl) = intConstShape c2 t2
      (_ ** Refl) = intConstShape c3 t3
  in rewrite sym (guardJustElim (s == s && s == s) eq) in (Refl, Refl)
evalAluTernaryTy ATTInsert c1 _ _ t1 _ _ _ _ = void (vecConstAbsurd c1 t1)

0 bigConstShape : (c : ConstVal) -> constTy c = TBig -> (n : Integer ** c = CBig n)
bigConstShape (CBig n)      Refl = (n ** Refl)
bigConstShape CUnit         Refl impossible
bigConstShape (CBool _)     Refl impossible
bigConstShape (CBits _ _ _) Refl impossible
bigConstShape (CF64 _)      Refl impossible
bigConstShape (CChar _)     Refl impossible
bigConstShape (CStr _)      Refl impossible
bigConstShape (CAtom _ _)   Refl impossible
bigConstShape (CFin _ _)    Refl impossible

0 hasConstTy : Ty -> Bool
hasConstTy TUnit      = True
hasConstTy TBool      = True
hasConstTy (TInt _ _) = True
hasConstTy TF64       = True
hasConstTy TChar      = True
hasConstTy TBig       = True
hasConstTy TStr       = True
hasConstTy (TSum _)   = True
hasConstTy (TFin _)   = True
hasConstTy _          = False

0 constAlwaysHasConstTy : (c : ConstVal) -> hasConstTy (constTy c) = True
constAlwaysHasConstTy CUnit         = Refl
constAlwaysHasConstTy (CBool _)     = Refl
constAlwaysHasConstTy (CBits _ _ _) = Refl
constAlwaysHasConstTy (CF64 _)      = Refl
constAlwaysHasConstTy (CChar _)     = Refl
constAlwaysHasConstTy (CBig _)      = Refl
constAlwaysHasConstTy (CStr _)      = Refl
constAlwaysHasConstTy (CAtom _ _)   = Refl
constAlwaysHasConstTy (CFin _ _)    = Refl

0 noConstOf : {0 t : Ty} -> (0 no : hasConstTy t = False) -> (c : ConstVal) -> constTy c = t -> Void
noConstOf no c eq = absurd (trans (sym (constAlwaysHasConstTy c)) (trans (cong hasConstTy eq) no))

0 justCF64Ty : {0 tenv : TypeEnv} -> {0 b : Bits64} -> {0 res : ConstVal} ->
               Just (CF64 b) = Just res -> (constTy res = TF64, constValid tenv res = True)
justCF64Ty Refl = (Refl, Refl)

0 finBitcastHelp : {0 tenv : TypeEnv} -> {0 b, v : Bits64} -> {0 res : ConstVal} ->
                   (w : Width) ->
                   evalCastConst CastBitcast (TInt w Unsigned) (CFin b v) = Just res ->
                   (constTy res = TInt w Unsigned, constValid tenv res = True)
finBitcastHelp W8  eq = rewrite sym (guardJustElim (finBoundWidth b == W8)  eq) in (Refl, Refl)
finBitcastHelp W16 eq = rewrite sym (guardJustElim (finBoundWidth b == W16) eq) in (Refl, Refl)
finBitcastHelp W32 eq = rewrite sym (guardJustElim (finBoundWidth b == W32) eq) in (Refl, Refl)
finBitcastHelp W64 eq = rewrite sym (guardJustElim (finBoundWidth b == W64) eq) in (Refl, Refl)

0 evalBitcastTy : {0 tenv : TypeEnv} -> {0 a, r : Ty} -> (0 cb : CanBitcast a r) ->
                  (c : ConstVal) -> (0 cTy : constTy c = a) -> (res : ConstVal) ->
                  evalCastConst CastBitcast r c = Just res ->
                  (constTy res = r, constValid tenv res = True)
evalBitcastTy (BitcastIntSign {w}) c cTy _ eq =
  let (_ ** Refl) = intConstShape c cTy
  in rewrite sym (guardJustElim (w == w) eq) in (Refl, Refl)
evalBitcastTy BitcastI64F64     c cTy _ eq = let (_ ** Refl) = intConstShape c cTy in justCF64Ty eq
evalBitcastTy BitcastF64I64     c cTy _ eq = let (_ ** (_, Refl)) = floatConstShape AFF64 c cTy in case eq of Refl => (Refl, Refl)
evalBitcastTy BitcastI32F32     c cTy _ eq = let (_ ** Refl) = intConstShape c cTy in absurd eq
evalBitcastTy BitcastF32I32     c cTy _ _  = void (noConstOf Refl c cTy)
evalBitcastTy BitcastI16F16     c cTy _ eq = let (_ ** Refl) = intConstShape c cTy in absurd eq
evalBitcastTy BitcastF16I16     c cTy _ _  = void (noConstOf Refl c cTy)
evalBitcastTy BitcastI16BF16    c cTy _ eq = let (_ ** Refl) = intConstShape c cTy in absurd eq
evalBitcastTy BitcastBF16I16    c cTy _ _  = void (noConstOf Refl c cTy)
evalBitcastTy BitcastI8F8E4M3   c cTy _ eq = let (_ ** Refl) = intConstShape c cTy in absurd eq
evalBitcastTy BitcastF8E4M3I8   c cTy _ _  = void (noConstOf Refl c cTy)
evalBitcastTy BitcastI8F8E5M2   c cTy _ eq = let (_ ** Refl) = intConstShape c cTy in absurd eq
evalBitcastTy BitcastF8E5M2I8   c cTy _ _  = void (noConstOf Refl c cTy)
evalBitcastTy BitcastI8Packed4  c cTy _ eq = let (_ ** Refl) = intConstShape c cTy in absurd eq
evalBitcastTy BitcastPacked4I8  c cTy _ _  = void (noConstOf Refl c cTy)
evalBitcastTy BitcastCharU32    c cTy _ eq = let (_ ** Refl) = charConstShape c cTy in case eq of Refl => (Refl, Refl)
evalBitcastTy (BitcastFinUInt {b}) c cTy _ eq =
  let (_ ** Refl) = finConstShape c cTy
  in finBitcastHelp (finBoundWidth b) eq
evalBitcastTy (BitcastUIntFin {b}) c cTy _ eq =
  let (_ ** Refl) = intConstShape c cTy
  in rewrite sym (guardJustElim (finBoundWidth b == finBoundWidth b) eq) in (Refl, Refl)

public export
0 evalCastTy : {0 tenv : TypeEnv} -> {0 cop : CastOp} -> {0 a, resTy : Ty} ->
               (0 tyOk : CastTyping cop a resTy) -> (c : ConstVal) -> (0 cTy : constTy c = a) ->
               (res : ConstVal) -> evalCastConst cop resTy c = Just res ->
               (constTy res = resTy, constValid tenv res = True)
evalCastTy (CTZExt {w1} {w2})  c cTy _ eq = let (_ ** Refl) = intConstShape c cTy in rewrite sym (guardJustElim (widthBits w1 < widthBits w2) eq) in (Refl, Refl)
evalCastTy (CTSExt {w1} {w2})  c cTy _ eq = let (_ ** Refl) = intConstShape c cTy in rewrite sym (guardJustElim (widthBits w1 < widthBits w2) eq) in (Refl, Refl)
evalCastTy (CTTrunc {w1} {w2}) c cTy _ eq = let (_ ** Refl) = intConstShape c cTy in rewrite sym (guardJustElim (widthBits w2 < widthBits w1) eq) in (Refl, Refl)
evalCastTy CTSIToFP            c cTy _ eq = let (_ ** Refl) = intConstShape c cTy in absurd eq
evalCastTy CTUIToFP            c cTy _ eq = let (_ ** Refl) = intConstShape c cTy in absurd eq
evalCastTy (CTFPToSI {flt} {w}) c cTy _ eq =
  let (b ** (Refl, Refl)) = floatConstShape flt c cTy
      (_ ** (_, eqR)) = mapJustEq (finiteF64ToBits w b) eq
  in rewrite sym eqR in (Refl, Refl)
evalCastTy (CTFPToUI {flt} {w}) c cTy _ eq =
  let (b ** (Refl, Refl)) = floatConstShape flt c cTy
      (_ ** (_, eqR)) = mapJustEq (finiteF64ToBits w b) eq
  in rewrite sym eqR in (Refl, Refl)
evalCastTy (CTBitcast cb)      c cTy res eq = evalBitcastTy cb c cTy res eq
evalCastTy CTNumWiden          c cTy _ eq = let (_ ** Refl) = intConstShape c cTy in case eq of Refl => (Refl, Refl)
evalCastTy CTFinWiden          c cTy _ eq = let (_ ** Refl) = finConstShape c cTy in case eq of Refl => (Refl, Refl)
evalCastTy (CTNumWidenFloat {fltA} {fltB}) c cTy _ eq =
  let (_ ** (Refl, Refl)) = floatConstShape fltA c cTy
  in case fltB of AFF16 => absurd eq; AFBF16 => absurd eq; AFF32 => absurd eq; AFF64 => absurd eq
evalCastTy CTIntChar           c cTy _ eq = let (_ ** Refl) = intConstShape c cTy in case eq of Refl => (Refl, Refl)
evalCastTy CTNumNarrow         c cTy _ eq = let (_ ** Refl) = bigConstShape c cTy in case eq of Refl => (Refl, Refl)
evalCastTy (CTNumNarrowFloat {fltA} {fltB}) c cTy _ eq =
  let (_ ** (Refl, Refl)) = floatConstShape fltA c cTy
  in case fltB of AFF16 => absurd eq; AFBF16 => absurd eq; AFF32 => absurd eq; AFF64 => absurd eq

public export
whereConstVal : ConstVal -> Maybe (KnownEntry tenv t) -> Maybe (KnownEntry tenv t) -> Maybe ConstVal
whereConstVal (CBool True)  mt _  = map (.val) mt
whereConstVal (CBool False) _  mf = map (.val) mf
whereConstVal _             _  _  = Nothing

public export
constFoldVal : KnownConst tenv ctx -> Binding tenv ctx fctx t -> Maybe ConstVal
constFoldVal _ (EConst c) = Just c
constFoldVal kc (EAluUnary op v _) =
  case lookupKnown kc v of
    Nothing => Nothing
    Just e1 => case scalarConst e1.val of
      Nothing => Nothing
      Just s1 => evalAluConst op [s1]
constFoldVal kc (EAluBin op v1 v2 _) =
  case lookupKnown kc v1 of
    Nothing => Nothing
    Just e1 => case lookupKnown kc v2 of
      Nothing => Nothing
      Just e2 => case scalarConst e1.val of
        Nothing => Nothing
        Just s1 => case scalarConst e2.val of
          Nothing => Nothing
          Just s2 => evalAluConst op [s1, s2]
constFoldVal kc (EAluDiv op _ v1 v2) =
  case lookupKnown kc v1 of
    Nothing => Nothing
    Just e1 => case lookupKnown kc v2 of
      Nothing => Nothing
      Just e2 => case scalarConst e1.val of
        Nothing => Nothing
        Just s1 => case scalarConst e2.val of
          Nothing => Nothing
          Just s2 => evalAluConst op [s1, s2]
constFoldVal kc (EAluTernary op v1 v2 v3 _) =
  case lookupKnown kc v1 of
    Nothing => Nothing
    Just e1 => case lookupKnown kc v2 of
      Nothing => Nothing
      Just e2 => case lookupKnown kc v3 of
        Nothing => Nothing
        Just e3 => case scalarConst e1.val of
          Nothing => Nothing
          Just s1 => case scalarConst e2.val of
            Nothing => Nothing
            Just s2 => case scalarConst e3.val of
              Nothing => Nothing
              Just s3 => evalAluConst op [s1, s2, s3]
constFoldVal kc (ECast cop v resTy) =
  case lookupKnown kc v of
    Nothing => Nothing
    Just e1 => case scalarConst e1.val of
      Nothing => Nothing
      Just s1 => if castTypesOk cop (constTy s1) resTy then evalCastConst cop resTy s1 else Nothing
constFoldVal kc (EWhere _ vc vt vf) =
  case lookupKnown kc vc of
    Nothing => Nothing
    Just ec => whereConstVal ec.val (lookupKnown kc vt) (lookupKnown kc vf)
constFoldVal _ _ = Nothing

0 constFoldValTy : (kc : KnownConst tenv ctx) -> (e : Binding tenv ctx fctx t) ->
                   (res : ConstVal) -> constFoldVal kc e = Just res ->
                   (constTy res = t, constValid tenv res = True)
constFoldValTy _ (EConst c {constOk}) _ Refl = (Refl, constOk)
constFoldValTy kc (EAluUnary op v _ {tyOk}) res eq with (lookupKnown kc v)
  _ | Nothing = absurd eq
  _ | Just (MkKnownEntry c1 t1 _) with (scalarConst c1) proof sc1
    _ | Nothing = absurd eq
    _ | Just s1 = evalAluUnaryTy tyOk s1 (trans (scalarConstTy c1 s1 sc1) t1) res eq
constFoldValTy kc (EAluBin op v1 v2 _ {tyOk}) res eq with (lookupKnown kc v1)
  _ | Nothing = absurd eq
  _ | Just (MkKnownEntry c1 t1 _) with (lookupKnown kc v2)
    _ | Nothing = absurd eq
    _ | Just (MkKnownEntry c2 t2 _) with (scalarConst c1) proof sc1
      _ | Nothing = absurd eq
      _ | Just s1 with (scalarConst c2) proof sc2
        _ | Nothing = absurd eq
        _ | Just s2 = evalAluBinTy tyOk s1 s2 (trans (scalarConstTy c1 s1 sc1) t1) (trans (scalarConstTy c2 s2 sc2) t2) res eq
constFoldValTy kc (EAluDiv op _ v1 v2 {tyOk}) res eq with (lookupKnown kc v1)
  _ | Nothing = absurd eq
  _ | Just (MkKnownEntry c1 t1 _) with (lookupKnown kc v2)
    _ | Nothing = absurd eq
    _ | Just (MkKnownEntry c2 t2 _) with (scalarConst c1) proof sc1
      _ | Nothing = absurd eq
      _ | Just s1 with (scalarConst c2) proof sc2
        _ | Nothing = absurd eq
        _ | Just s2 = evalAluDivTy tyOk s1 s2 (trans (scalarConstTy c1 s1 sc1) t1) (trans (scalarConstTy c2 s2 sc2) t2) res eq
constFoldValTy kc (EAluTernary op v1 v2 v3 _ {tyOk}) res eq with (lookupKnown kc v1)
  _ | Nothing = absurd eq
  _ | Just (MkKnownEntry c1 t1 _) with (lookupKnown kc v2)
    _ | Nothing = absurd eq
    _ | Just (MkKnownEntry c2 t2 _) with (lookupKnown kc v3)
      _ | Nothing = absurd eq
      _ | Just (MkKnownEntry c3 t3 _) with (scalarConst c1) proof sc1
        _ | Nothing = absurd eq
        _ | Just s1 with (scalarConst c2) proof sc2
          _ | Nothing = absurd eq
          _ | Just s2 with (scalarConst c3) proof sc3
            _ | Nothing = absurd eq
            _ | Just s3 =
              evalAluTernaryTy tyOk s1 s2 s3
                (trans (scalarConstTy c1 s1 sc1) t1)
                (trans (scalarConstTy c2 s2 sc2) t2)
                (trans (scalarConstTy c3 s3 sc3) t3) res eq
constFoldValTy kc (ECast cop v resTy {tyOk}) res eq with (lookupKnown kc v)
  _ | Nothing = absurd eq
  _ | Just (MkKnownEntry c1 t1 _) with (scalarConst c1) proof sc1
    _ | Nothing = absurd eq
    _ | Just s1 with (castTypesOk cop (constTy s1) resTy)
      _ | False = absurd eq
      _ | True  = evalCastTy tyOk s1 (trans (scalarConstTy c1 s1 sc1) t1) res eq
constFoldValTy kc (EWhere _ vc vt vf) res eq with (lookupKnown kc vc)
  _ | Nothing = absurd eq
  _ | Just (MkKnownEntry cc cTy _) =
    let (b ** bEq) = boolConstShape cc cTy in
    whereTy b cc bEq eq
    where
      0 whereTy : (b : Bool) -> (cc : ConstVal) -> cc = CBool b ->
                  whereConstVal cc (lookupKnown kc vt) (lookupKnown kc vf) = Just res ->
                  (constTy res = t, constValid tenv res = True)
      whereTy True  _ Refl p with (lookupKnown kc vt)
        _ | Nothing = absurd p
        _ | Just (MkKnownEntry v tyOk vOk) = case p of Refl => (tyOk, vOk)
      whereTy False _ Refl p with (lookupKnown kc vf)
        _ | Nothing = absurd p
        _ | Just (MkKnownEntry v tyOk vOk) = case p of Refl => (tyOk, vOk)
constFoldValTy _ (EFieldVal _ _ _ _ _) _ eq = absurd eq
constFoldValTy _ (ETag _) _ eq = absurd eq
constFoldValTy _ (EArrayIndex _ _ _) _ eq = absurd eq
constFoldValTy _ (EArrayView _ _ _ _ _ _) _ eq = absurd eq

||| Fold pure constant expressions directly via `evalAluConst`/`evalCastConst`,
||| carrying erased type and schema proofs without importing `UOp.Eval`.
public export
constFoldExpr : KnownConst tenv ctx -> Binding tenv ctx fctx t -> Maybe (KnownEntry tenv t)
constFoldExpr kc e with (constFoldVal kc e) proof eq
  _ | Nothing  = Nothing
  _ | Just res =
    let 0 ps = constFoldValTy kc e res eq
    in Just (MkKnownEntry res (fst ps) (snd ps))

||| A known constant replaces a binding directly by its erased type proof (zero `decEqTy`).
public export
foldBinding : KnownConst tenv ctx -> Binding tenv ctx fctx t -> Binding tenv ctx fctx t
foldBinding kc e =
  case constFoldExpr kc e of
    Nothing => e
    Just (MkKnownEntry c eq ok) => rewrite sym eq in EConst c {constOk = ok}
