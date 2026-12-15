-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Intrinsically well-scoped, schema-checked, phase-indexed, acyclic-JOIN
||| Scoped-Region IR.
|||
||| Unrepresentable by type:
||| - Cyclic `JOIN` points (`SJoin` never puts itself in scope inside `jBody`).
||| - Code or caller `DROP`s after `TAIL_CALL` (terminators carry no continuation).
||| - Capability forging via `CAST` (`CastTyping` rejects `TReuseTok`/`THolePtr`).
||| - Floating uninitialized TRMC holes (`CHole` does not exist in `ConstVal`).
||| - Ill-typed `ALU`, `CAST`, `SWITCH`, `LOAD`/`STORE`, `CON`, `FIELD`, `CALL`.
||| - Rank mismatches in `ARRAY_BUILD`/`ARRAY_INDEX`/`ARRAY_VIEW` (`Vect rank`).
||| - Outer handle aliasing inside `SArrayUpdate` (isolated `[elemTy]` context).
||| - Phase violations (erased `allowedInPhase` proofs).
module UOp.Typed

import Data.Bits
import Data.List
import Data.List.Elem
import Data.Nat
import Data.Vect
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types

%default total

||| Source location metadata carried on guards and crash sites.
public export
record Loc where
  constructor MkLoc
  file : String
  line : Nat
  col  : Nat

public export
Eq Loc where
  a == b = a.file == b.file && a.line == b.line && a.col == b.col

public export
Show Loc where
  show l = l.file ++ ":" ++ show l.line ++ ":" ++ show l.col

||| Exact literal constant payloads for `OpConst`.
||| Floats are stored as raw IEEE-754 `Bits64` so `-0.0` and `+0.0` never alias
||| under hash-consing and `NaN` equality is reflexive. No `CHole` exists here.
public export
data ConstVal : Type where
  CUnit         : ConstVal
  CBool         : Bool -> ConstVal
  CBits         : Width -> Signedness -> Integer -> ConstVal
  CF64          : Bits64 -> ConstVal
  CChar         : Char -> ConstVal
  CBig          : Integer -> ConstVal
  CStr          : String -> ConstVal
  CAtom         : (sumId : Nat) -> (ctorTag : Nat) -> ConstVal

||| Dispatch observes the represented value, including the sign bit.
public export
switchKey : ConstVal -> Maybe Integer
switchKey (CBits w s raw) = Just (interpBits w s raw)
switchKey (CBool b) = Just (if b then 1 else 0)
switchKey (CChar c) = Just (cast (ord c))
switchKey _ = Nothing

public export
nonZeroLiteral : ConstVal -> Bool
nonZeroLiteral (CBits w _ n) = maskBits w n /= 0
nonZeroLiteral _ = False

public export
constTy : ConstVal -> Ty
constTy CUnit           = TUnit
constTy (CBool _)       = TBool
constTy (CBits w s _)   = TInt w s
constTy (CF64 _)        = TF64
constTy (CChar _)       = TChar
constTy (CBig _)        = TBig
constTy (CStr _)        = TStr
constTy (CAtom sid _)   = TSum sid

public export
eqConstVal : ConstVal -> ConstVal -> Bool
eqConstVal CUnit CUnit = True
eqConstVal (CBool a) (CBool b) = a == b
eqConstVal (CBits w1 s1 a) (CBits w2 s2 b) = w1 == w2 && s1 == s2 && maskBits w1 a == maskBits w2 b
eqConstVal (CF64 a) (CF64 b) = eqF64Bits a b
eqConstVal (CChar a) (CChar b) = a == b
eqConstVal (CBig a) (CBig b) = a == b
eqConstVal (CStr a) (CStr b) = a == b
eqConstVal (CAtom s1 c1) (CAtom s2 c2) = s1 == s2 && c1 == c2
eqConstVal _ _ = False

public export
Eq ConstVal where
  (==) = eqConstVal

public export
canonicalBits : Width -> Signedness -> Integer -> ConstVal
canonicalBits w s raw = CBits w s (interpBits w s raw)

-- Numeric equality differs from literal identity for signed zero and NaNs.
numericF64Eq : Bits64 -> Bits64 -> Bool
numericF64Eq a b =
  let x = a .&. doubleMagMask
      y = b .&. doubleMagMask in
  x <= doubleExpMask && y <= doubleExpMask && (a == b || (x == 0 && y == 0))

||| The evaluator and both folders use the same represented operands.
||| No ALU result can pick its width or signedness from an expected type.
public export
evalAluConst : AluOp -> List ConstVal -> Maybe ConstVal
evalAluConst AluFNeg [CF64 bits] = Just (CF64 (xor bits doubleSignBit))
evalAluConst AluFEq [CF64 a, CF64 b] = Just (CBool (numericF64Eq a b))
evalAluConst AluFNe [CF64 a, CF64 b] = Just (CBool (not (numericF64Eq a b)))
evalAluConst AluNot [CBool b] = Just (CBool (not b))
evalAluConst AluNeg [CBits w s a] = Just (canonicalBits w s (bitNeg w a))
evalAluConst AluBitNot [CBits w s a] = Just (canonicalBits w s (bitNot w a))
evalAluConst AluPopcnt [CBits w s a] = Just (canonicalBits w s (bitPopcnt w a))
evalAluConst AluClz [CBits w s a] = Just (canonicalBits w s (bitClz w a))
evalAluConst AluCtz [CBits w s a] = Just (canonicalBits w s (bitCtz w a))
evalAluConst AluBswap [CBits w s a] = Just (canonicalBits w s (bitBswap w a))
evalAluConst AluEq [CBool a, CBool b] = Just (CBool (a == b))
evalAluConst AluNe [CBool a, CBool b] = Just (CBool (a /= b))
evalAluConst AluEq [CChar a, CChar b] = Just (CBool (a == b))
evalAluConst AluNe [CChar a, CChar b] = Just (CBool (a /= b))
evalAluConst (AluLop3 imm) [CBits w s a, CBits w2 _ b, CBits w3 _ c] =
  if w == w2 && w == w3 then Just (canonicalBits w s (bitLop3 w imm a b c)) else Nothing
evalAluConst AluPrmt [CBits W32 s a, CBits W32 _ b, CBits W32 _ sel] =
  Just (canonicalBits W32 s (bitPrmt a b sel))
evalAluConst aop [CBits w s a, CBits w2 _ b] =
  if w /= w2 then Nothing
  else case aop of
    AluAdd       => Just (canonicalBits w s (bitAdd w a b))
    AluSub       => Just (canonicalBits w s (bitSub w a b))
    AluMul       => Just (canonicalBits w s (bitMul w a b))
    AluAnd       => Just (canonicalBits w s (bitAnd w a b))
    AluOr        => Just (canonicalBits w s (bitOr w a b))
    AluXor       => Just (canonicalBits w s (bitXor w a b))
    AluRotl      => Just (canonicalBits w s (bitRotl w a b))
    AluMulHi     => Just (canonicalBits w s (bitMulHi w s a b))
    AluShlS      => Just (canonicalBits w Signed (bitShl w Signed a b))
    AluShlU      => Just (canonicalBits w Unsigned (bitShl w Unsigned a b))
    AluShrS      => Just (canonicalBits w Signed (bitShr w Signed a b))
    AluShrU      => Just (canonicalBits w Unsigned (bitShr w Unsigned a b))
    AluUDiv      => if maskBits w b == 0 then Nothing else Just (canonicalBits w Unsigned (bitUDiv w a b))
    AluURem      => if maskBits w b == 0 then Nothing else Just (canonicalBits w Unsigned (bitURem w a b))
    AluEuclidDiv => if maskBits w b == 0 then Nothing else Just (canonicalBits w Signed (bitEuclidDiv w a b))
    AluEuclidMod => if maskBits w b == 0 then Nothing else Just (canonicalBits w Signed (bitEuclidMod w a b))
    AluEq        => Just (CBool (bitEq w a b))
    AluNe        => Just (CBool (not (bitEq w a b)))
    AluSLt       => Just (CBool (bitSLt w a b))
    AluSLe       => Just (CBool (bitSLe w a b))
    AluULt       => Just (CBool (bitULt w a b))
    AluULe       => Just (CBool (bitULe w a b))
    AluMin       => Just (canonicalBits w s (bitMin w s a b))
    AluMax       => Just (canonicalBits w s (bitMax w s a b))
    _            => Nothing
evalAluConst _ _ = Nothing

public export
evalCastConst : CastOp -> Ty -> ConstVal -> Maybe ConstVal
evalCastConst CastZExt (TInt w2 s2) (CBits w1 _ a) = Just (canonicalBits w2 s2 (castZExtBits w1 w2 a))
evalCastConst CastSExt (TInt w2 s2) (CBits w1 _ a) = Just (canonicalBits w2 s2 (castSExtBits w1 w2 a))
evalCastConst CastTrunc (TInt w2 s2) (CBits w1 _ a) = Just (canonicalBits w2 s2 (castTruncBits w1 w2 a))
evalCastConst CastBitcast (TInt w2 s2) (CBits w1 _ a) =
  if w1 == w2 then Just (canonicalBits w2 s2 a) else Nothing
evalCastConst CastBitcast TF64 (CBits W64 _ a) = Just (CF64 (cast (maskBits W64 a)))
evalCastConst CastBitcast (TInt W64 s2) (CF64 bits) = Just (canonicalBits W64 s2 (cast bits))
evalCastConst CastNumNarrow TChar (CBits w s a) = Just (CChar (chr (cast (intToCharCode w s a))))
evalCastConst CastBitcast (TInt W32 Unsigned) (CChar c) = Just (canonicalBits W32 Unsigned (cast (ord c)))
evalCastConst CastNumWiden TBig (CBits w s a) = Just (CBig (interpBits w s a))
evalCastConst CastNumNarrow (TInt w s) (CBig n) = Just (canonicalBits w s n)
evalCastConst CastFPToUI (TInt w Unsigned) (CF64 b) = map (canonicalBits w Unsigned) (finiteF64ToBits w b)
evalCastConst CastFPToSI (TInt w Signed) (CF64 b) = map (canonicalBits w Signed) (finiteF64ToBits w b)
evalCastConst _ _ _ = Nothing

||| Well-scoped de Bruijn variable index into a lexical value context.
public export
data Var : List Ty -> Ty -> Type where
  Here  : Var (t :: ts) t
  There : Var ts t -> Var (u :: ts) t

public export
varIdx : Var ctx t -> Nat
varIdx Here      = 0
varIdx (There v) = S (varIdx v)

||| Total length-indexed environment keyed by a context list (eliminates partial lookups).
public export
data Env : List a -> Type -> Type where
  ENil  : Env [] v
  ECons : v -> Env xs v -> Env (x :: xs) v

public export
lookupVar : Env ctx v -> Var ctx t -> v
lookupVar (ECons x _)  Here      = x
lookupVar (ECons _ xs) (There i) = lookupVar xs i

public export
appendEnv : Env xs v -> Env ys v -> Env (xs ++ ys) v
appendEnv ENil         ys = ys
appendEnv (ECons x xs) ys = ECons x (appendEnv xs ys)

||| Well-typed argument list matching a callee, constructor, or region signature.
public export
data AllVars : List Ty -> List Ty -> Type where
  NilV  : AllVars ctx []
  ConsV : Var ctx t -> AllVars ctx ts -> AllVars ctx (t :: ts)

public export
lookupAllVars : Env ctx v -> AllVars ctx ts -> List v
lookupAllVars _   NilV         = []
lookupAllVars env (ConsV x xs) = lookupVar env x :: lookupAllVars env xs

public export
0 lookupCount : (env : Env ctx v) -> (args : AllVars ctx ts) ->
                length ts = length (lookupAllVars env args)
lookupCount _ NilV = Refl
lookupCount env (ConsV _ xs) = cong S (lookupCount env xs)

public export
0 guardOperands : (env : Env ctx v) -> (args : AllVars ctx ts) ->
                  guardTypesOk k cause (t :: ts) t = True ->
                  guardArity k = S (length (lookupAllVars env args))
guardOperands {k} {cause} {t} {ts} env args ok =
  trans (guardWidth (guardTyping k cause (t :: ts) t) ok) (cong S (lookupCount env args))

public export
0 allocOperands : (env : Env ctx v) -> (args : AllVars ctx ts) ->
                  allocationInputs k result = Just ts -> allocArity k = length (lookupAllVars env args)
allocOperands {k} {result} env args valid =
  trans (allocationWidth k result valid) (lookupCount env args)

public export
0 frameOperands : (env : Env ctx v) -> (args : AllVars ctx ts) ->
                  frameSignature kind off ty ts = True -> frameArity kind = length (lookupAllVars env args)
frameOperands {kind} {off} {ty} {ts} env args valid =
  trans (frameArityOf (frameAccess frameAddress kind off ty ts) valid) (lookupCount env args)

||| Only destination slots need a bit in the TRMC mask. Fully initialized
||| fields can extend past it without imposing a constructor arity limit.
public export
data FieldInits : (0 ph : Phase) -> (0 i : Nat) -> List Ty -> List Ty -> Type where
  FINil  : FieldInits ph i ctx []
  FIVal  : Var ctx t -> FieldInits ph (S i) ctx ts -> FieldInits ph i ctx (t :: ts)
  FIHole : {auto 0 ok : allowedInPhase ph OpHole = True} ->
           {auto 0 fits : LT i 64} ->
           (t : Ty) -> FieldInits ph (S i) ctx ts -> FieldInits ph i ctx (t :: ts)

public export
holeMaskOf : FieldInits ph i ctx ts -> Bits64
holeMaskOf FINil         = 0
holeMaskOf (FIVal _ fs)  = shiftL (holeMaskOf fs) 1
holeMaskOf (FIHole _ fs) = shiftL (holeMaskOf fs) 1 .|. 1

public export
lookupFieldInits : Env ctx v -> FieldInits ph i ctx ts -> List v
lookupFieldInits _   FINil         = []
lookupFieldInits env (FIVal x fs)  = lookupVar env x :: lookupFieldInits env fs
lookupFieldInits env (FIHole _ fs) = lookupFieldInits env fs

||| Convert a `Vect` of variables into a list of values from a total `Env`.
public export
lookupVectVars : Env ctx v -> Vect n (Var ctx t) -> List v
lookupVectVars _   []        = []
lookupVectVars env (x :: xs) = lookupVar env x :: lookupVectVars env xs

public export
0 extentCount : (env : Env ctx v) -> (xs : Vect n (Var ctx t)) -> n = length (lookupVectVars env xs)
extentCount _ [] = Refl
extentCount env (_ :: xs) = cong S (extentCount env xs)

public export
0 viewCount : (env : Env ctx v) -> (xs : Vect m (Var ctx t)) -> (ys : Vect n (Var ctx t)) ->
              m + n = length (lookupVectVars env xs ++ lookupVectVars env ys)
viewCount env [] ys = extentCount env ys
viewCount env (_ :: xs) ys = cong S (viewCount env xs ys)

||| Well-scoped index into the stack of dominating acyclic `JOIN` points.
public export
data JoinVar : List (List Ty) -> List Ty -> Type where
  JHere  : JoinVar (ps :: js) ps
  JThere : JoinVar js ps -> JoinVar (q :: js) ps

public export
lookupJoin : Env js v -> JoinVar js ps -> v
lookupJoin (ECons x _)  JHere      = x
lookupJoin (ECons _ xs) (JThere j) = lookupJoin xs j

||| Well-scoped index into the stack of enclosing cyclic `LOOP` headers.
public export
data LoopVar : List (List Ty) -> List Ty -> Type where
  LHere  : LoopVar (ps :: ls) ps
  LThere : LoopVar ls ps -> LoopVar (q :: ls) ps

public export
lookupLoop : Env ls v -> LoopVar ls ps -> v
lookupLoop (ECons x _)  LHere      = x
lookupLoop (ECons _ xs) (LThere l) = lookupLoop xs l

||| Erased context of active dominating runtime guards indexed by De Bruijn
||| position in the current `ctx`. Shifted automatically on every binder
||| extension, reset to `[]` across isolated regions (`SLambda`, `SMemoDelay`,
||| `SArrayUpdate`), and extended with `(g, 0)` solely inside `SGuard`'s body.
public export
GuardCtx : Type
GuardCtx = List (GuardKind, Nat)

||| Shift all active guarded De Bruijn indices up by 1 (extending `ctx` by one binder).
public export
shiftGuards : GuardCtx -> GuardCtx
shiftGuards = map (\(g, i) => (g, S i))

||| Shift all active guarded De Bruijn indices up by `n` (prepending `n` binders to `ctx`).
public export
shiftGuardsBy : Nat -> GuardCtx -> GuardCtx
shiftGuardsBy n = map (\(g, i) => (g, n + i))

||| Unshift erased guard membership across a single unused head binder.
public export
0 unshiftGuardElem : {0 g : GuardKind} -> {0 i : Nat} -> {0 gctx : GuardCtx} ->
                     Elem (g, S i) (shiftGuards gctx) -> Elem (g, i) gctx
unshiftGuardElem {gctx = []}         _         impossible
unshiftGuardElem {gctx = (_, _) :: _} Here      = Here
unshiftGuardElem {gctx = (_, _) :: _} (There e) = There (unshiftGuardElem e)

||| Canonical closure signature bound to a `TClosure cid` family.
public export
record ClosSig where
  constructor MkClosSig
  argParams : List (Ty, OwnershipMode)
  resTy  : Ty

public export
Eq ClosSig where
  a == b = a.argParams == b.argParams && a.resTy == b.resTy

public export
Show ClosSig where
  show s = "(" ++ show s.argParams ++ ") -> " ++ show s.resTy

public export
ClosEnv : Type
ClosEnv = List ClosSig

public export
lookupClosSig : ClosEnv -> Nat -> Maybe ClosSig
lookupClosSig env cid = listNth cid env

-- Under CastTyping, only numeric narrowing into a machine integer
-- reads a BigInt. A conversion producing a BigInt allocates a cell.
public export
scalarCast : CastOp -> Ty -> Bool
scalarCast op t = case t of
  TBig => False
  TInt _ _ => op /= CastNumNarrow
  _ => True

public export
0 floatCast : {t : Ty} -> (op : CastOp) -> IsArithFloat t -> scalarCast op t = True
floatCast _ AFF16 = Refl
floatCast _ AFBF16 = Refl
floatCast _ AFF32 = Refl
floatCast _ AFF64 = Refl

public export
0 CastDomain : CastOp -> Nat -> GuardCtx -> Type
CastDomain op u ctx = if castNeedsFinite op then Elem (GuardFinite, u) ctx else ()

||| A typed binding can establish a computation or refer to a scalar recipe.
||| Indexed by erased `gctx : GuardCtx` so `EAluDiv` requires an active
||| dominating `GuardNonZero` proof that cannot be stripped from `SGuard` or
||| smuggled across isolated binders (`SLambda`, `SMemoDelay`, `SArrayUpdate`).
public export
data Binding : (0 tenv : TypeEnv) -> (ctx : List Ty) -> (0 gctx : GuardCtx) -> (t : Ty) -> Type where
  EConst      : (c : ConstVal) -> Binding tenv ctx gctx (constTy c)
  EAluUnary   : (op : AluOp) -> Var ctx a -> (resTy : Ty) ->
                {auto 0 tyOk : AluUnaryTyping op a resTy} -> Binding tenv ctx gctx resTy
  EAluBin     : (op : AluOp) -> Var ctx a -> Var ctx b -> (resTy : Ty) ->
                {auto 0 tyOk : AluBinTyping op a b resTy} -> Binding tenv ctx gctx resTy
  EAluDiv     : (op : AluOp) -> (a : Ty) -> Var ctx a -> (denom : Var ctx a) ->
                {auto 0 guarded : Elem (GuardNonZero, varIdx denom) gctx} ->
                {auto 0 tyOk : AluDivTyping op a} -> Binding tenv ctx gctx a
  ECast       : {a : Ty} -> (cop : CastOp) -> (v : Var ctx a) -> (resTy : Ty) ->
                {auto 0 domain : CastDomain cop (varIdx v) gctx} ->
                {auto 0 tyOk : CastTyping cop a resTy} -> Binding tenv ctx gctx resTy
  EWhere      : (a : Ty) -> Var ctx TBool -> Var ctx a -> Var ctx a -> Binding tenv ctx gctx a
  EFieldVal   : (sid : Nat) -> (cid : Nat) -> (fidx : Nat) -> (fieldTy : Ty) ->
                {auto 0 ok : lookupFieldTy tenv sid cid fidx = Just fieldTy} ->
                Var ctx (TSum sid) -> Binding tenv ctx gctx fieldTy
  ETag        : Var ctx (TSum sid) -> Binding tenv ctx gctx (TInt W32 Unsigned)
  EArrayIndex : (elemTy : Ty) -> Var ctx (TArray rank elemTy) ->
                {auto 0 slot : slotElementOk MoveSlot elemTy = True} ->
                Vect rank (Var ctx (TInt W64 Signed)) -> Binding tenv ctx gctx elemTy
  EArrayView  : (elemTy : Ty) -> Var ctx (TArray inRank elemTy) -> (outRank : Nat) ->
                {auto 0 slot : slotElementOk MoveSlot elemTy = True} ->
                Var ctx (TInt W64 Signed) ->
                Vect outRank (Var ctx (TInt W64 Signed)) ->
                Vect outRank (Var ctx (TInt W64 Signed)) ->
                Binding tenv ctx gctx (TArray outRank elemTy)

||| Publicly reducible repetition for rank-indexed array body contexts.
public export
repeatTy : Nat -> Ty -> List Ty
repeatTy Z     _ = []
repeatTy (S k) t = t :: repeatTy k t

||| Structured regions indexed by type schema, module signatures, closure
||| family environment, pipeline phase, dominating acyclic join points,
||| enclosing cyclic loops, value context, erased active guard context, and
||| return type.
public export
data Region : (0 tenv : TypeEnv) ->
              (0 sigs : List FnSig) ->
              (0 cenv : ClosEnv) ->
              (ph : Phase) ->
              (joins : List (List Ty)) ->
              (loops : List (List Ty)) ->
              (ctx : List Ty) ->
              (0 gctx : GuardCtx) ->
              (retT : Ty) -> Type where

  SLet : Binding tenv ctx gctx t ->
          Region tenv sigs cenv ph joins loops (t :: ctx) (shiftGuards gctx) retT ->
          Region tenv sigs cenv ph joins loops ctx gctx retT

  SGuard : (g : GuardKind) -> (cause : CrashCause) -> Loc ->
           (valTy : Ty) -> (extraTys : List Ty) ->
           {auto 0 ok : guardTypesOk g cause (valTy :: extraTys) valTy = True} ->
           Var ctx valTy -> AllVars ctx extraTys ->
           Region tenv sigs cenv ph joins loops (valTy :: ctx) ((g, 0) :: shiftGuards gctx) retT ->
           Region tenv sigs cenv ph joins loops ctx gctx retT

  SJoin : (jParams : List (Ty, OwnershipMode)) ->
          (jBody : Region tenv sigs cenv ph joins loops (map Builtin.fst jParams ++ ctx) (shiftGuardsBy (length jParams) gctx) retT) ->
          (cont  : Region tenv sigs cenv ph (map Builtin.fst jParams :: joins) loops ctx gctx retT) ->
          Region tenv sigs cenv ph joins loops ctx gctx retT

  SLoop : (lParams : List (Ty, OwnershipMode)) ->
          (inits : AllVars ctx (map Builtin.fst lParams)) ->
          (body : Region tenv sigs cenv ph joins (map Builtin.fst lParams :: loops) (map Builtin.fst lParams ++ ctx) (shiftGuardsBy (length lParams) gctx) retT) ->
          Region tenv sigs cenv ph joins loops ctx gctx retT

  SCall : {0 sig : FnSig} -> (0 member : FnVar sigs sig) ->
          (fnName : String) -> {auto 0 nmOk : fnName = sig.fnName} ->
          (resTy : Ty) -> {auto 0 retOk : resTy = sig.retTy} ->
          AllVars ctx (map Builtin.fst sig.params) ->
          Region tenv sigs cenv ph joins loops (resTy :: ctx) (shiftGuards gctx) retT ->
          Region tenv sigs cenv ph joins loops ctx gctx retT

  SExtCall : (sym : BuiltinSym) ->
             AllVars ctx (map Builtin.fst (builtinExtSym sym).params) ->
             Region tenv sigs cenv ph joins loops ((builtinExtSym sym).ret :: ctx) (shiftGuards gctx) retT ->
             Region tenv sigs cenv ph joins loops ctx gctx retT

  SCon : (sumId : Nat) -> (ctorId : Nat) -> (fieldTys : List Ty) ->
         {auto 0 ok : lookupCtorFields tenv sumId ctorId = Just fieldTys} ->
         FieldInits ph 0 ctx fieldTys ->
         Region tenv sigs cenv ph joins loops (TSum sumId :: ctx) (shiftGuards gctx) retT ->
         Region tenv sigs cenv ph joins loops ctx gctx retT

  -- Linear TRMC destination hole ops (replacing CHole, FieldHoleAddr, and dummy indices)
  SHoleRoot : {auto 0 ok : allowedInPhase ph OpHole = True} -> (holeTy : Ty) ->
              Region tenv sigs cenv ph joins loops (THolePtr holeTy :: ctx) (shiftGuards gctx) retT ->
              Region tenv sigs cenv ph joins loops ctx gctx retT

  SHoleField : {auto 0 phaseOK : allowedInPhase ph OpHole = True} ->
               (sid : Nat) -> (cid : Nat) -> (fidx : Nat) -> (holeTy : Ty) ->
               {auto 0 ok : lookupFieldTy tenv sid cid fidx = Just holeTy} ->
               Var ctx (TSum sid) ->
               Region tenv sigs cenv ph joins loops (THolePtr holeTy :: ctx) (shiftGuards gctx) retT ->
               Region tenv sigs cenv ph joins loops ctx gctx retT

  SHoleFill : {auto 0 ok : allowedInPhase ph OpHole = True} ->
              Var ctx (THolePtr a) -> Var ctx a ->
              Region tenv sigs cenv ph joins loops ctx gctx retT ->
              Region tenv sigs cenv ph joins loops ctx gctx retT

  SHoleTake : {auto 0 ok : allowedInPhase ph OpHole = True} ->
              (a : Ty) -> Var ctx (THolePtr a) ->
              Region tenv sigs cenv ph joins loops (a :: ctx) (shiftGuards gctx) retT ->
              Region tenv sigs cenv ph joins loops ctx gctx retT

  -- Pre-Defunc closures (bound to a single canonical signature in `cenv`; isolated `gctx = []`)
  SLambda : {auto 0 ok : allowedInPhase ph OpLambda = True} ->
            (closId : Nat) -> (capTys : List Ty) -> (argPs : List (Ty, OwnershipMode)) -> (resTy : Ty) ->
            {auto 0 sigOk : lookupClosSig cenv closId = Just (MkClosSig argPs resTy)} ->
            AllVars ctx capTys ->
            Region tenv sigs cenv ph [] [] (map Builtin.fst (argPs ++ map (\t => (t, Owned)) capTys)) [] resTy ->
            Region tenv sigs cenv ph joins loops (TClosure closId :: ctx) (shiftGuards gctx) retT ->
            Region tenv sigs cenv ph joins loops ctx gctx retT

  SApply : {auto 0 ok : allowedInPhase ph OpApply = True} ->
           Var ctx (TClosure cid) -> (argPs : List (Ty, OwnershipMode)) -> (resTy : Ty) ->
           {auto 0 sigOk : lookupClosSig cenv cid = Just (MkClosSig argPs resTy)} ->
           AllVars ctx (map Builtin.fst argPs) ->
           Region tenv sigs cenv ph joins loops (resTy :: ctx) (shiftGuards gctx) retT ->
           Region tenv sigs cenv ph joins loops ctx gctx retT

  -- Lazy suspensions (isolated `gctx = []`)
  SMemoDelay : {auto 0 ok : allowedInPhase ph OpMemoDelay = True} ->
               (resTy : Ty) -> (isStaticCaf : Bool) -> (capTys : List Ty) ->
               {auto 0 closed : memoCapturesOk isStaticCaf capTys = True} ->
               AllVars ctx capTys ->
               Region tenv sigs cenv ph [] [] capTys [] resTy ->
               Region tenv sigs cenv ph joins loops (TMemo resTy :: ctx) (shiftGuards gctx) retT ->
               Region tenv sigs cenv ph joins loops ctx gctx retT

  SMemoForce : {auto 0 ok : allowedInPhase ph OpMemoForce = True} ->
               (resTy : Ty) -> Var ctx (TMemo resTy) ->
               Region tenv sigs cenv ph joins loops (resTy :: ctx) (shiftGuards gctx) retT ->
               Region tenv sigs cenv ph joins loops ctx gctx retT

  -- Pull-arrays & Rangeify kernels
  SArrayBuild : {rank : Nat} -> {0 elemTy : Ty} -> (result : Ty) ->
                {auto 0 slot : arrayBuildOutput result = Just (rank, elemTy)} ->
                Vect rank (Var ctx (TInt W64 Signed)) ->
                Region tenv sigs cenv ph [] [] (repeatTy rank (TInt W64 Signed) ++ ctx) (shiftGuardsBy rank gctx) elemTy ->
                Region tenv sigs cenv ph joins loops (result :: ctx) (shiftGuards gctx) retT ->
                Region tenv sigs cenv ph joins loops ctx gctx retT

  SRange : AxisKind -> Var ctx (TInt W64 Signed) ->
           Region tenv sigs cenv ph [] [] (TInt W64 Signed :: ctx) (shiftGuards gctx) TUnit ->
           Region tenv sigs cenv ph joins loops ctx gctx retT ->
           Region tenv sigs cenv ph joins loops ctx gctx retT

  SReduce : (step : ScalarStep) -> FpContract ->
            Var ctx (TInt W64 Signed) -> Var ctx step.stateTy ->
            Region tenv sigs cenv ph [] [] (TInt W64 Signed :: ctx) (shiftGuards gctx) step.stateTy ->
            Region tenv sigs cenv ph joins loops (step.stateTy :: ctx) (shiftGuards gctx) retT ->
            Region tenv sigs cenv ph joins loops ctx gctx retT

  SBarrier : MemScope -> Region tenv sigs cenv ph joins loops ctx gctx retT ->
             Region tenv sigs cenv ph joins loops ctx gctx retT

  -- Linear & mutable memory
  SAlloc : {0 operands : List Ty} -> (kind : AllocKind) -> AllVars ctx operands -> (resTy : Ty) ->
           {auto 0 localRef : (kind == AllocCaf) = False} ->
           {auto 0 valid : allocationInputs kind resTy = Just operands} ->
           Region tenv sigs cenv ph joins loops (resTy :: ctx) (shiftGuards gctx) retT ->
           Region tenv sigs cenv ph joins loops ctx gctx retT

  SLoad : {0 ts : List Ty} -> (t : Ty) -> AllVars ctx ts ->
          {auto 0 slot : slotSignature ReadCell t ts = True} ->
          Region tenv sigs cenv ph joins loops (t :: ctx) (shiftGuards gctx) retT ->
          Region tenv sigs cenv ph joins loops ctx gctx retT

  SStore : {0 ts : List Ty} -> AllVars ctx ts ->
           {auto 0 slot : slotSignature (WriteCell ()) TUnit ts = True} ->
           Region tenv sigs cenv ph joins loops ctx gctx retT ->
           Region tenv sigs cenv ph joins loops ctx gctx retT

  SExchange : {0 ts : List Ty} -> (sc : MemScope) -> (ch : CacheHint) -> (t : Ty) -> AllVars ctx ts ->
              {auto 0 slot : slotSignature (ExchangeCell sc ch ()) t ts = True} ->
              Region tenv sigs cenv ph joins loops (t :: ctx) (shiftGuards gctx) retT ->
              Region tenv sigs cenv ph joins loops ctx gctx retT

  SArrayUpdate : (elemTy : Ty) -> Var ctx (TLArray 1 elemTy) -> Var ctx (TInt W64 Signed) ->
                 {auto 0 slot : slotElementOk MoveSlot elemTy = True} ->
                 (upd : Region tenv sigs cenv ph [] [] [elemTy] [] elemTy) ->
                 Region tenv sigs cenv ph joins loops ctx gctx retT ->
                 Region tenv sigs cenv ph joins loops ctx gctx retT

  SShuffle : ShuffleMode -> (valTy : Ty) -> Var ctx valTy -> Var ctx (TInt w s) ->
             Region tenv sigs cenv ph joins loops (valTy :: ctx) (shiftGuards gctx) retT ->
             Region tenv sigs cenv ph joins loops ctx gctx retT

  -- Post-Memory Perceus RC & unforgeable FBIP Reuse
  SDup : {auto 0 ok : allowedInPhase ph OpDup = True} ->
         Var ctx a ->
         Region tenv sigs cenv ph joins loops ctx gctx retT ->
         Region tenv sigs cenv ph joins loops ctx gctx retT

  SDrop : {auto 0 ok : allowedInPhase ph OpDrop = True} ->
          (dk : DropKind) -> Var ctx a -> {auto 0 input : dropInputError dk [a] = Nothing} ->
          Region tenv sigs cenv ph joins loops ctx gctx retT ->
          Region tenv sigs cenv ph joins loops ctx gctx retT

  SIsUnique : {auto 0 ok : allowedInPhase ph OpIsUnique = True} ->
              Var ctx a ->
              Region tenv sigs cenv ph joins loops (TBool :: ctx) (shiftGuards gctx) retT ->
              Region tenv sigs cenv ph joins loops ctx gctx retT

  ||| Sole producer of non-null `TReuseTok` (consumes owned cell, checks `rc == 1`,
  ||| drops dead fields or decrements shared cell and yields `NullToken`).
  SReset : {auto 0 ok : allowedInPhase ph OpReset = True} ->
           Var ctx (TSum sid) ->
           Region tenv sigs cenv ph joins loops (TReuseTok :: ctx) (shiftGuards gctx) retT ->
           Region tenv sigs cenv ph joins loops ctx gctx retT

  SReuse : {auto 0 ok : allowedInPhase ph OpReuse = True} ->
           Var ctx TReuseTok -> (sumId : Nat) -> (ctorId : Nat) ->
           (unchangedMask : Bits64) -> (fieldTys : List Ty) ->
           {auto 0 ctOk : lookupCtorFields tenv sumId ctorId = Just fieldTys} ->
           AllVars ctx fieldTys ->
           Region tenv sigs cenv ph joins loops (TSum sumId :: ctx) (shiftGuards gctx) retT ->
           Region tenv sigs cenv ph joins loops ctx gctx retT

  -- Post-Frames LIFO frame-stack ops
  SFrameOp : {auto 0 ok : allowedInPhase ph OpFrameOp = True} ->
             {0 ts : List Ty} -> (fk : FrameKind) -> (bytesOrOff : Nat) -> (resTy : Ty) ->
             AllVars ctx ts -> {auto 0 valid : frameSignature fk bytesOrOff resTy ts = True} ->
             Region tenv sigs cenv ph joins loops (resTy :: ctx) (shiftGuards gctx) retT ->
             Region tenv sigs cenv ph joins loops ctx gctx retT

  -- Terminators (no continuation: code or caller DROPs after TAIL_CALL are unrepresentable)
  TReturn : Var ctx retT -> Region tenv sigs cenv ph joins loops ctx gctx retT

  TJumpJoin : JoinVar joins jParams -> AllVars ctx jParams ->
              Region tenv sigs cenv ph joins loops ctx gctx retT

  TJumpLoop : LoopVar loops lParams -> AllVars ctx lParams ->
              Region tenv sigs cenv ph joins loops ctx gctx retT

  TSwitch : {auto 0 scrutOk : IsScrutTy scrutTy} ->
            Var ctx scrutTy ->
            (arms : List (Integer, Region tenv sigs cenv ph joins loops ctx gctx retT)) ->
            (defArm : Region tenv sigs cenv ph joins loops ctx gctx retT) ->
            Region tenv sigs cenv ph joins loops ctx gctx retT

  TTailCall : {0 sig : FnSig} -> (0 member : FnVar sigs sig) ->
              (fnName : String) -> {auto 0 nmOk : fnName = sig.fnName} ->
              {auto 0 retOk : sig.retTy = retT} ->
              AllVars ctx (map Builtin.fst sig.params) ->
              Region tenv sigs cenv ph joins loops ctx gctx retT

  TCrash : (cause : CrashCause) -> Loc -> AllVars ctx ts ->
           {auto 0 ok : crashTypesOk cause ts = True} ->
           Region tenv sigs cenv ph joins loops ctx gctx retT

||| Complete typed function bound to a module's `TypeEnv`, `FnSig` table, and `ClosEnv`.
public export
record TypedFn (0 tenv : TypeEnv) (0 sigs : List FnSig) (0 cenv : ClosEnv) (ph : Phase) where
  constructor MkTypedFn
  fnName : String
  params : List (Ty, OwnershipMode)
  retTy  : Ty
  body   : Region tenv sigs cenv ph [] [] (map Builtin.fst params) [] retTy
