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
import public UOp.Module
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
  CFin          : (bound : Bits64) -> (val : Bits64) -> ConstVal

||| Dispatch observes the represented value, including the sign bit.
public export
switchKey : ConstVal -> Maybe Integer
switchKey (CBits w s raw) = Just (interpBits w s raw)
switchKey (CBool b) = Just (if b then 1 else 0)
switchKey (CChar c) = Just (cast (ord c))
switchKey (CFin _ v) = Just (cast v)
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
constTy (CFin b _)      = TFin b

public export
constValid : TypeEnv -> ConstVal -> Bool
constValid tenv (CAtom sid cid) = lookupCtorFields tenv sid cid == Just []
constValid _    _               = True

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
eqConstVal (CFin b1 v1) (CFin b2 v2) = b1 == b2 && v1 == v2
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

public export
guardJust : Bool -> a -> Maybe a
guardJust True  x = Just x
guardJust False _ = Nothing

public export
evalAluBinBits : AluOp -> Width -> Signedness -> Integer -> Integer -> Maybe ConstVal
evalAluBinBits AluAdd       w s a b = Just (canonicalBits w s (bitAdd w a b))
evalAluBinBits AluSub       w s a b = Just (canonicalBits w s (bitSub w a b))
evalAluBinBits AluMul       w s a b = Just (canonicalBits w s (bitMul w a b))
evalAluBinBits AluAnd       w s a b = Just (canonicalBits w s (bitAnd w a b))
evalAluBinBits AluOr        w s a b = Just (canonicalBits w s (bitOr w a b))
evalAluBinBits AluXor       w s a b = Just (canonicalBits w s (bitXor w a b))
evalAluBinBits AluRotl      w s a b = Just (canonicalBits w s (bitRotl w a b))
evalAluBinBits AluMulHi     w s a b = Just (canonicalBits w s (bitMulHi w s a b))
evalAluBinBits AluShlS      w Signed   a b = Just (canonicalBits w Signed   (bitShl w Signed a b))
evalAluBinBits AluShlU      w Unsigned a b = Just (canonicalBits w Unsigned (bitShl w Unsigned a b))
evalAluBinBits AluShrS      w Signed   a b = Just (canonicalBits w Signed   (bitShr w Signed a b))
evalAluBinBits AluShrU      w Unsigned a b = Just (canonicalBits w Unsigned (bitShr w Unsigned a b))
evalAluBinBits AluUDiv      w Unsigned a b = guardJust (maskBits w b /= 0) (canonicalBits w Unsigned (bitUDiv w a b))
evalAluBinBits AluURem      w Unsigned a b = guardJust (maskBits w b /= 0) (canonicalBits w Unsigned (bitURem w a b))
evalAluBinBits AluEuclidDiv w Signed   a b = guardJust (maskBits w b /= 0) (canonicalBits w Signed (bitEuclidDiv w a b))
evalAluBinBits AluEuclidMod w Signed   a b = guardJust (maskBits w b /= 0) (canonicalBits w Signed (bitEuclidMod w a b))
evalAluBinBits AluEq        w _        a b = Just (CBool (bitEq w a b))
evalAluBinBits AluNe        w _        a b = Just (CBool (not (bitEq w a b)))
evalAluBinBits AluSLt       w Signed   a b = Just (CBool (bitSLt w a b))
evalAluBinBits AluSLe       w Signed   a b = Just (CBool (bitSLe w a b))
evalAluBinBits AluULt       w Unsigned a b = Just (CBool (bitULt w a b))
evalAluBinBits AluULe       w Unsigned a b = Just (CBool (bitULe w a b))
evalAluBinBits AluMin       w s        a b = Just (canonicalBits w s (bitMin w s a b))
evalAluBinBits AluMax       w s        a b = Just (canonicalBits w s (bitMax w s a b))
evalAluBinBits _            _ _        _ _ = Nothing

||| The evaluator and both folders use the same represented operands.
||| No ALU result can pick its width or signedness from an expected type.
public export
evalAluConst : AluOp -> List ConstVal -> Maybe ConstVal
evalAluConst aop [CBits w s a, CBits w2 s2 b] =
  if w /= w2 || s /= s2 then Nothing else evalAluBinBits aop w s a b
evalAluConst (AluLop3 imm) [CBits w s a, CBits w2 s2 b, CBits w3 s3 c] =
  guardJust (w == w2 && w == w3 && s == s2 && s == s3) (canonicalBits w s (bitLop3 w imm a b c))
evalAluConst AluPrmt [CBits W32 s a, CBits W32 s2 b, CBits W32 s3 sel] =
  guardJust (s == s2 && s == s3) (canonicalBits W32 s (bitPrmt a b sel))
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
evalAluConst AluEq [CFin b1 a, CFin b2 b] = guardJust (b1 == b2) (CBool (a == b))
evalAluConst AluNe [CFin b1 a, CFin b2 b] = guardJust (b1 == b2) (CBool (a /= b))
evalAluConst _ _ = Nothing

public export
evalCastConst : CastOp -> Ty -> ConstVal -> Maybe ConstVal
evalCastConst CastZExt (TInt w2 s2) (CBits w1 _ a) =
  guardJust (widthBits w1 < widthBits w2) (canonicalBits w2 s2 (castZExtBits w1 w2 a))
evalCastConst CastSExt (TInt w2 s2) (CBits w1 _ a) =
  guardJust (widthBits w1 < widthBits w2) (canonicalBits w2 s2 (castSExtBits w1 w2 a))
evalCastConst CastTrunc (TInt w2 s2) (CBits w1 _ a) =
  guardJust (widthBits w2 < widthBits w1) (canonicalBits w2 s2 (castTruncBits w1 w2 a))
evalCastConst CastBitcast (TInt w2 s2) (CBits w1 _ a) =
  guardJust (w1 == w2) (canonicalBits w2 s2 a)
evalCastConst CastBitcast TF64 (CBits W64 _ a) = Just (CF64 (cast (maskBits W64 a)))
evalCastConst CastBitcast (TInt W64 s2) (CF64 bits) = Just (canonicalBits W64 s2 (cast bits))
evalCastConst CastNumNarrow TChar (CBits w s a) = Just (CChar (chr (cast (intToCharCode w s a))))
evalCastConst CastBitcast (TInt W32 Unsigned) (CChar c) = Just (canonicalBits W32 Unsigned (cast (ord c)))
evalCastConst CastBitcast (TInt w Unsigned) (CFin b v) =
  guardJust (finBoundWidth b == w) (canonicalBits w Unsigned (cast v))
evalCastConst CastBitcast (TFin b) (CBits w Unsigned a) =
  guardJust (finBoundWidth b == w) (CFin b (cast (maskBits w a)))
evalCastConst CastNumWiden TBig (CBits w s a) = Just (CBig (interpBits w s a))
evalCastConst CastNumWiden TBig (CFin _ v) = Just (CBig (cast v))
evalCastConst CastNumNarrow (TInt w s) (CBig n) = Just (canonicalBits w s n)
evalCastConst CastFPToUI (TInt w Unsigned) (CF64 b) = map (canonicalBits w Unsigned) (finiteF64ToBits w b)
evalCastConst CastFPToSI (TInt w Signed) (CF64 b) = map (canonicalBits w Signed) (finiteF64ToBits w b)
evalCastConst _ _ _ = Nothing

||| Well-scoped de Bruijn variable index into a lexical value context.
public export
data Var : List Ty -> Ty -> Type where
  Here  : Var (t :: ts) t
  There : Var ts t -> Var (u :: ts) t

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
                  GuardTyping k cause (t :: ts) t ->
                  guardArity k = S (length (lookupAllVars env args))
guardOperands env args ok =
  trans (guardTypingArity ok) (cong S (lookupCount env args))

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
holeMaskFrom : FieldInits ph i ctx ts -> Bits64
holeMaskFrom FINil         = 0
holeMaskFrom (FIVal _ fs)  = shiftL (holeMaskFrom fs) 1
holeMaskFrom (FIHole _ fs) = shiftL (holeMaskFrom fs) 1 .|. 1

public export
holeMaskOf : FieldInits ph 0 ctx ts -> Bits64
holeMaskOf = holeMaskFrom

public export
lookupFieldInits : Env ctx v -> FieldInits ph i ctx ts -> List v
lookupFieldInits _   FINil         = []
lookupFieldInits env (FIVal x fs)  = lookupVar env x :: lookupFieldInits env fs
lookupFieldInits env (FIHole _ fs) = lookupFieldInits env fs

||| Per-field initialization for `SReuse`, bounding every unchanged-field bit
||| strictly below 64 so out-of-bounds reuse masks are unrepresentable.
public export
data ReuseInits : (0 i : Nat) -> List Ty -> List Ty -> Type where
  RINil       : ReuseInits i ctx []
  RIWrite     : Var ctx t -> ReuseInits (S i) ctx ts -> ReuseInits i ctx (t :: ts)
  RIUnchanged : {auto 0 fits : LT i 64} ->
                Var ctx t -> ReuseInits (S i) ctx ts -> ReuseInits i ctx (t :: ts)

public export
reuseMaskFrom : ReuseInits i ctx ts -> Bits64
reuseMaskFrom RINil              = 0
reuseMaskFrom (RIWrite _ fs)     = shiftL (reuseMaskFrom fs) 1
reuseMaskFrom (RIUnchanged _ fs) = shiftL (reuseMaskFrom fs) 1 .|. 1

public export
reuseMaskOf : ReuseInits 0 ctx ts -> Bits64
reuseMaskOf = reuseMaskFrom

public export
lookupReuseInits : Env ctx v -> ReuseInits i ctx ts -> List v
lookupReuseInits _   RINil              = []
lookupReuseInits env (RIWrite x fs)     = lookupVar env x :: lookupReuseInits env fs
lookupReuseInits env (RIUnchanged x fs) = lookupVar env x :: lookupReuseInits env fs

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

||| Erased relational facts established by dominating guards, constructors, and
||| hole writes. Every subject is a well-typed `Var ctx _` (zero raw `Nat` indices).
public export
data Fact : List Ty -> Type where
  FNonZero    : Var ctx (TInt w s) -> Fact ctx
  FFinite     : {auto 0 flt : IsArithFloat t} -> Var ctx t -> Fact ctx
  FNonEmpty   : Var ctx TStr -> Fact ctx
  FFitsByte   : Var ctx (TInt W64 Signed) -> Fact ctx
  FInBounds   : Var ctx (TInt W64 Signed) -> Var ctx (TInt W64 Signed) -> Fact ctx
  FInRange    : Var ctx (TInt W64 Signed) -> Var ctx (TInt W64 Signed) -> Var ctx (TInt W64 Signed) -> Fact ctx
  FGuardTag   : Var ctx (TInt W32 Unsigned) -> Var ctx (TInt W32 Unsigned) -> Fact ctx
  FTag        : Var ctx (TSum sid) -> (cid : Nat) -> Fact ctx
  FHoleFilled : (a : Ty) -> Fact ctx

public export
FactCtx : List Ty -> Type
FactCtx ctx = List (Fact ctx)

public export
weakenFact : Fact ctx -> Fact (u :: ctx)
weakenFact (FNonZero v)      = FNonZero (There v)
weakenFact (FFinite {flt} v) = FFinite {flt} (There v)
weakenFact (FNonEmpty v)     = FNonEmpty (There v)
weakenFact (FFitsByte v)     = FFitsByte (There v)
weakenFact (FInBounds i n)   = FInBounds (There i) (There n)
weakenFact (FInRange i o n)  = FInRange (There i) (There o) (There n)
weakenFact (FGuardTag t e)   = FGuardTag (There t) (There e)
weakenFact (FTag v cid)      = FTag (There v) cid
weakenFact (FHoleFilled a)   = FHoleFilled a

public export
shiftFacts : FactCtx ctx -> FactCtx (u :: ctx)
shiftFacts = map weakenFact

public export
shiftFactsBy : (ps : List Ty) -> FactCtx ctx -> FactCtx (ps ++ ctx)
shiftFactsBy []       fs = fs
shiftFactsBy (_ :: p) fs = shiftFacts (shiftFactsBy p fs)

0 weakenFactInj : {0 u : Ty} -> {0 ctx : List Ty} -> {0 f1, f2 : Fact ctx} ->
                  weakenFact {u} f1 = weakenFact {u} f2 -> f1 = f2
weakenFactInj {f1 = FNonZero _}     {f2 = FNonZero _}     Refl = Refl
weakenFactInj {f1 = FFinite _}      {f2 = FFinite _}      Refl = Refl
weakenFactInj {f1 = FNonEmpty _}    {f2 = FNonEmpty _}    Refl = Refl
weakenFactInj {f1 = FFitsByte _}    {f2 = FFitsByte _}    Refl = Refl
weakenFactInj {f1 = FInBounds _ _}  {f2 = FInBounds _ _}  Refl = Refl
weakenFactInj {f1 = FInRange _ _ _} {f2 = FInRange _ _ _} Refl = Refl
weakenFactInj {f1 = FGuardTag _ _}  {f2 = FGuardTag _ _}  Refl = Refl
weakenFactInj {f1 = FTag _ _}       {f2 = FTag _ _}       Refl = Refl
weakenFactInj {f1 = FHoleFilled _}  {f2 = FHoleFilled _}  Refl = Refl

0 unshiftFactElemEq : {0 u : Ty} -> {0 ctx : List Ty} -> {0 f : Fact ctx} ->
                      {0 fs : FactCtx ctx} -> {0 target : Fact (u :: ctx)} ->
                      target = weakenFact {u} f -> Elem target (shiftFacts {u} fs) -> Elem f fs
unshiftFactElemEq {fs = []}     _  _         impossible
unshiftFactElemEq {fs = g :: _} eq Here      =
  rewrite sym (weakenFactInj {u} {ctx} {f1 = g} {f2 = f} eq) in Here
unshiftFactElemEq {fs = _ :: _} eq (There e) = There (unshiftFactElemEq eq e)

||| Unshift erased fact membership across a single unused head binder.
public export
0 unshiftFactElem : {0 u : Ty} -> {0 ctx : List Ty} -> {0 f : Fact ctx} -> {0 fs : FactCtx ctx} ->
                    Elem (weakenFact {u} f) (shiftFacts {u} fs) -> Elem f fs
unshiftFactElem = unshiftFactElemEq Refl

public export
0 guardFacts : {0 g : GuardKind} -> {0 cause : CrashCause} -> {0 valTy : Ty} -> {0 extraTys : List Ty} ->
               (0 ok : GuardTyping g cause (valTy :: extraTys) valTy) ->
               (0 extras : AllVars ctx extraTys) -> FactCtx (valTy :: ctx)
guardFacts GTNonZero        NilV                         = [FNonZero Here]
guardFacts GTNonZeroBig     NilV                         = []
guardFacts GTInBounds       (ConsV len NilV)             = [FInBounds Here (There len)]
guardFacts GTInRange        (ConsV off (ConsV len NilV)) = [FInRange Here (There off) (There len)]
guardFacts GTNonEmpty       NilV                         = [FNonEmpty Here]
guardFacts (GTFinite {flt}) NilV                         = [FFinite {flt} Here]
guardFacts GTFitsByte       NilV                         = [FFitsByte Here]
guardFacts GTTag            (ConsV expected NilV)        = [FGuardTag Here (There expected)]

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
0 DivGuard : (op : AluOp) -> (a : Ty) -> Var ctx a -> FactCtx ctx -> Type
DivGuard _ (TInt _ _) v fctx = Elem (FNonZero v) fctx
DivGuard _ _          _ _    = Void

public export
0 CastDomain : (cop : CastOp) -> {a : Ty} -> Var ctx a -> (0 tyOk : CastTyping cop a resTy) -> FactCtx ctx -> Type
CastDomain CastFPToSI v (CTFPToSI {flt}) fctx = Elem (FFinite {flt} v) fctx
CastDomain CastFPToUI v (CTFPToUI {flt}) fctx = Elem (FFinite {flt} v) fctx
CastDomain _          _ _                _    = ()

||| Scalar types eligible for warp/SIMD lane shuffle (`SShuffle`).
public export
data IsShuffleScalar : Ty -> Type where
  SSInt   : IsShuffleScalar (TInt w s)
  SSFloat : IsArithFloat t -> IsShuffleScalar t

||| A typed binding can establish a computation or refer to a scalar recipe.
||| Indexed by erased `fctx : FactCtx ctx` so `EAluDiv` and `ECast` require
||| active dominating typed relational facts that cannot be forged or smuggled
||| across isolated binders (`SLambda`, `SMemoDelay`, `SArrayUpdate`).
public export
data Binding : (0 tenv : TypeEnv) -> (ctx : List Ty) -> (0 fctx : FactCtx ctx) -> (t : Ty) -> Type where
  EConst      : (c : ConstVal) -> {auto 0 constOk : constValid tenv c = True} ->
                Binding tenv ctx fctx (constTy c)
  EAluUnary   : (op : AluOp) -> Var ctx a -> (resTy : Ty) ->
                {auto 0 tyOk : AluUnaryTyping op a resTy} -> Binding tenv ctx fctx resTy
  EAluBin     : (op : AluOp) -> Var ctx a -> Var ctx b -> (resTy : Ty) ->
                {auto 0 tyOk : AluBinTyping op a b resTy} -> Binding tenv ctx fctx resTy
  EAluDiv     : (op : AluOp) -> (a : Ty) -> Var ctx a -> (denom : Var ctx a) ->
                {auto 0 tyOk : AluDivTyping op a} ->
                {auto 0 guarded : DivGuard op a denom fctx} -> Binding tenv ctx fctx a
  EAluTernary : (op : AluOp) -> Var ctx a -> Var ctx b -> Var ctx c -> (resTy : Ty) ->
                {auto 0 tyOk : AluTernaryTyping op a b c resTy} -> Binding tenv ctx fctx resTy
  ECast       : {a : Ty} -> (cop : CastOp) -> (v : Var ctx a) -> (resTy : Ty) ->
                {auto 0 tyOk : CastTyping cop a resTy} ->
                {auto 0 domain : CastDomain cop v tyOk fctx} -> Binding tenv ctx fctx resTy
  EWhere      : (a : Ty) -> {auto 0 nonLin : isStrictlyLinearTy a = False} ->
                Var ctx TBool -> Var ctx a -> Var ctx a -> Binding tenv ctx fctx a
  EFieldVal   : (sid : Nat) -> (cid : Nat) -> (fidx : Nat) -> (fieldTy : Ty) ->
                {auto 0 ok : lookupFieldTy tenv sid cid fidx = Just fieldTy} ->
                Var ctx (TSum sid) -> Binding tenv ctx fctx fieldTy
  ETag        : Var ctx (TSum sid) -> Binding tenv ctx fctx (TInt W32 Unsigned)
  EArrayIndex : (elemTy : Ty) -> Var ctx (TArray rank elemTy) ->
                {auto 0 slot : slotElementOk MoveSlot elemTy = True} ->
                Vect rank (Var ctx (TInt W64 Signed)) -> Binding tenv ctx fctx elemTy
  EArrayView  : (elemTy : Ty) -> Var ctx (TArray inRank elemTy) -> (outRank : Nat) ->
                {auto 0 slot : slotElementOk MoveSlot elemTy = True} ->
                Var ctx (TInt W64 Signed) ->
                Vect outRank (Var ctx (TInt W64 Signed)) ->
                Vect outRank (Var ctx (TInt W64 Signed)) ->
                Binding tenv ctx fctx (TArray outRank elemTy)

||| Publicly reducible repetition for rank-indexed array body contexts.
public export
repeatTy : Nat -> Ty -> List Ty
repeatTy Z     _ = []
repeatTy (S k) t = t :: repeatTy k t

||| Structured regions indexed by type schema, module signatures, closure
||| family environment, pipeline phase, dominating acyclic join points,
||| enclosing cyclic loops, value context, erased active fact context, and
||| return type.
public export
data Region : (0 tenv : TypeEnv) ->
              (0 sigs : List FnSig) ->
              (0 cenv : ClosEnv) ->
              (ph : Phase) ->
              (joins : List (List Ty)) ->
              (loops : List (List Ty)) ->
              (ctx : List Ty) ->
              (0 fctx : FactCtx ctx) ->
              (retT : Ty) -> Type where

  SLet : Binding tenv ctx fctx t ->
          Region tenv sigs cenv ph joins loops (t :: ctx) (shiftFacts fctx) retT ->
          Region tenv sigs cenv ph joins loops ctx fctx retT

  SGuard : (g : GuardKind) -> (cause : CrashCause) -> Loc ->
           (valTy : Ty) -> (extraTys : List Ty) ->
           {auto 0 ok : GuardTyping g cause (valTy :: extraTys) valTy} ->
           Var ctx valTy -> (extras : AllVars ctx extraTys) ->
           Region tenv sigs cenv ph joins loops (valTy :: ctx) (guardFacts ok extras ++ shiftFacts fctx) retT ->
           Region tenv sigs cenv ph joins loops ctx fctx retT

  SJoin : (jParams : List (Ty, OwnershipMode)) ->
          (jBody : Region tenv sigs cenv ph joins loops (map Builtin.fst jParams ++ ctx) (shiftFactsBy (map Builtin.fst jParams) fctx) retT) ->
          (cont  : Region tenv sigs cenv ph (map Builtin.fst jParams :: joins) loops ctx fctx retT) ->
          Region tenv sigs cenv ph joins loops ctx fctx retT

  SLoop : (lParams : List (Ty, OwnershipMode)) ->
          (inits : AllVars ctx (map Builtin.fst lParams)) ->
          (body : Region tenv sigs cenv ph joins (map Builtin.fst lParams :: loops) (map Builtin.fst lParams ++ ctx) (shiftFactsBy (map Builtin.fst lParams) fctx) retT) ->
          Region tenv sigs cenv ph joins loops ctx fctx retT

  SCall : {sig : FnSig} -> (callee : FnVar sigs sig) ->
          AllVars ctx (map Builtin.fst sig.params) ->
          Region tenv sigs cenv ph joins loops (sig.retTy :: ctx) (shiftFacts fctx) retT ->
          Region tenv sigs cenv ph joins loops ctx fctx retT

  SExtCall : (sym : BuiltinSym) ->
             AllVars ctx (map Builtin.fst (builtinExtSym sym).params) ->
             Region tenv sigs cenv ph joins loops ((builtinExtSym sym).ret :: ctx) (shiftFacts fctx) retT ->
             Region tenv sigs cenv ph joins loops ctx fctx retT

  SCon : (sumId : Nat) -> (ctorId : Nat) -> (fieldTys : List Ty) ->
         {auto 0 ok : lookupCtorFields tenv sumId ctorId = Just fieldTys} ->
         FieldInits ph 0 ctx fieldTys ->
         Region tenv sigs cenv ph joins loops (TSum sumId :: ctx) (FTag Here ctorId :: shiftFacts fctx) retT ->
         Region tenv sigs cenv ph joins loops ctx fctx retT

  -- Linear TRMC destination hole ops (slotElementOk + FHoleFilled prevent capability/uninit forging)
  SHoleRoot : {auto 0 ok : allowedInPhase ph OpHole = True} -> (holeTy : Ty) ->
              {auto 0 slotOk : slotElementOk MoveSlot holeTy = True} ->
              Region tenv sigs cenv ph joins loops (THolePtr holeTy :: ctx) (shiftFacts fctx) retT ->
              Region tenv sigs cenv ph joins loops ctx fctx retT

  SHoleField : {auto 0 phaseOK : allowedInPhase ph OpHole = True} ->
               (sid : Nat) -> (cid : Nat) -> (fidx : Nat) -> (holeTy : Ty) ->
               {auto 0 fits : LT fidx 64} ->
               {auto 0 slotOk : slotElementOk MoveSlot holeTy = True} ->
               {auto 0 ok : lookupFieldTy tenv sid cid fidx = Just holeTy} ->
               Var ctx (TSum sid) ->
               Region tenv sigs cenv ph joins loops (THolePtr holeTy :: ctx) (shiftFacts fctx) retT ->
               Region tenv sigs cenv ph joins loops ctx fctx retT

  SHoleFill : {auto 0 ok : allowedInPhase ph OpHole = True} ->
              {a : Ty} -> Var ctx (THolePtr a) -> Var ctx a ->
              Region tenv sigs cenv ph joins loops ctx (FHoleFilled a :: fctx) retT ->
              Region tenv sigs cenv ph joins loops ctx fctx retT

  SHoleTake : {auto 0 ok : allowedInPhase ph OpHole = True} ->
              (a : Ty) -> {auto 0 slotOk : slotElementOk MoveSlot a = True} ->
              {auto 0 filled : Elem (FHoleFilled a) fctx} ->
              Var ctx (THolePtr a) ->
              Region tenv sigs cenv ph joins loops (a :: ctx) (shiftFacts fctx) retT ->
              Region tenv sigs cenv ph joins loops ctx fctx retT

  -- Pre-Defunc closures (bound to a single canonical signature in `cenv`; isolated `fctx = []`)
  SLambda : {auto 0 ok : allowedInPhase ph OpLambda = True} ->
            (closId : Nat) -> (capTys : List Ty) -> (argPs : List (Ty, OwnershipMode)) -> (resTy : Ty) ->
            {auto 0 sigOk : lookupClosSig cenv closId = Just (MkClosSig argPs resTy)} ->
            AllVars ctx capTys ->
            Region tenv sigs cenv ph [] [] (map Builtin.fst (argPs ++ map (\t => (t, Owned)) capTys)) [] resTy ->
            Region tenv sigs cenv ph joins loops (TClosure closId :: ctx) (shiftFacts fctx) retT ->
            Region tenv sigs cenv ph joins loops ctx fctx retT

  SApply : {auto 0 ok : allowedInPhase ph OpApply = True} ->
           Var ctx (TClosure cid) -> (argPs : List (Ty, OwnershipMode)) -> (resTy : Ty) ->
           {auto 0 sigOk : lookupClosSig cenv cid = Just (MkClosSig argPs resTy)} ->
           AllVars ctx (map Builtin.fst argPs) ->
           Region tenv sigs cenv ph joins loops (resTy :: ctx) (shiftFacts fctx) retT ->
           Region tenv sigs cenv ph joins loops ctx fctx retT

  -- Lazy suspensions (isolated `fctx = []`)
  SMemoDelay : {auto 0 ok : allowedInPhase ph OpMemoDelay = True} ->
               (resTy : Ty) -> (isStaticCaf : Bool) -> (capTys : List Ty) ->
               {auto 0 closed : memoCapturesOk isStaticCaf capTys = True} ->
               AllVars ctx capTys ->
               Region tenv sigs cenv ph [] [] capTys [] resTy ->
               Region tenv sigs cenv ph joins loops (TMemo resTy :: ctx) (shiftFacts fctx) retT ->
               Region tenv sigs cenv ph joins loops ctx fctx retT

  SMemoForce : {auto 0 ok : allowedInPhase ph OpMemoForce = True} ->
               Loc -> (resTy : Ty) -> Var ctx (TMemo resTy) ->
               Region tenv sigs cenv ph joins loops (resTy :: ctx) (shiftFacts fctx) retT ->
               Region tenv sigs cenv ph joins loops ctx fctx retT

  -- Pull-arrays & Rangeify kernels
  SArrayBuild : {rank : Nat} -> {0 elemTy : Ty} -> (result : Ty) ->
                {auto 0 slot : arrayBuildOutput result = Just (rank, elemTy)} ->
                Vect rank (Var ctx (TInt W64 Signed)) ->
                Region tenv sigs cenv ph [] [] (repeatTy rank (TInt W64 Signed) ++ ctx) (shiftFactsBy (repeatTy rank (TInt W64 Signed)) fctx) elemTy ->
                Region tenv sigs cenv ph joins loops (result :: ctx) (shiftFacts fctx) retT ->
                Region tenv sigs cenv ph joins loops ctx fctx retT

  SRange : AxisKind -> Var ctx (TInt W64 Signed) ->
           Region tenv sigs cenv ph [] [] (TInt W64 Signed :: ctx) (shiftFacts fctx) TUnit ->
           Region tenv sigs cenv ph joins loops ctx fctx retT ->
           Region tenv sigs cenv ph joins loops ctx fctx retT

  SReduce : (step : ScalarStep) -> FpContract ->
            Var ctx (TInt W64 Signed) -> Var ctx step.stateTy ->
            Region tenv sigs cenv ph [] [] (TInt W64 Signed :: ctx) (shiftFacts fctx) step.stateTy ->
            Region tenv sigs cenv ph joins loops (step.stateTy :: ctx) (shiftFacts fctx) retT ->
            Region tenv sigs cenv ph joins loops ctx fctx retT

  SSync : Sync -> Region tenv sigs cenv ph joins loops ctx fctx retT ->
             Region tenv sigs cenv ph joins loops ctx fctx retT

  -- Linear & mutable memory
  SAlloc : {0 operands : List Ty} -> (kind : AllocKind) -> AllVars ctx operands -> (resTy : Ty) ->
           {auto 0 localRef : (kind == AllocCaf) = False} ->
           {auto 0 valid : allocationInputs kind resTy = Just operands} ->
           Region tenv sigs cenv ph joins loops (resTy :: ctx) (shiftFacts fctx) retT ->
           Region tenv sigs cenv ph joins loops ctx fctx retT

  SLoad : {0 ts : List Ty} -> (t : Ty) -> AllVars ctx ts ->
          {auto 0 slot : slotSignature ReadCell t ts = True} ->
          Region tenv sigs cenv ph joins loops (t :: ctx) (shiftFacts fctx) retT ->
          Region tenv sigs cenv ph joins loops ctx fctx retT

  SStore : {0 ts : List Ty} -> AllVars ctx ts ->
           {auto 0 slot : slotSignature (WriteCell ()) TUnit ts = True} ->
           Region tenv sigs cenv ph joins loops ctx fctx retT ->
           Region tenv sigs cenv ph joins loops ctx fctx retT

  SExchange : {0 ts : List Ty} -> (sc : MemScope) -> (ch : CacheHint) -> (t : Ty) -> AllVars ctx ts ->
              {auto 0 slot : slotSignature (ExchangeCell sc ch ()) t ts = True} ->
              Region tenv sigs cenv ph joins loops (t :: ctx) (shiftFacts fctx) retT ->
              Region tenv sigs cenv ph joins loops ctx fctx retT

  SArrayUpdate : (elemTy : Ty) -> Var ctx (TLArray 1 elemTy) -> Var ctx (TInt W64 Signed) ->
                 {auto 0 slot : slotElementOk MoveSlot elemTy = True} ->
                 (upd : Region tenv sigs cenv ph [] [] [elemTy] [] elemTy) ->
                 Region tenv sigs cenv ph joins loops ctx fctx retT ->
                 Region tenv sigs cenv ph joins loops ctx fctx retT

  SShuffle : ShuffleMode -> (valTy : Ty) -> {auto 0 valOk : IsShuffleScalar valTy} ->
             Var ctx valTy -> Var ctx (TInt W32 s) ->
             Region tenv sigs cenv ph joins loops (valTy :: ctx) (shiftFacts fctx) retT ->
             Region tenv sigs cenv ph joins loops ctx fctx retT

  -- Post-Memory Perceus RC & unforgeable FBIP Reuse
  SDup : {auto 0 ok : allowedInPhase ph OpDup = True} ->
         {auto 0 dupOk : (not (isStrictlyLinearTy a) && isManagedTy a) = True} ->
         Var ctx a ->
         Region tenv sigs cenv ph joins loops ctx fctx retT ->
         Region tenv sigs cenv ph joins loops ctx fctx retT

  SDrop : {auto 0 ok : allowedInPhase ph OpDrop = True} ->
          (dk : DropKind) -> Var ctx a -> {auto 0 input : DropTyping dk [a]} ->
          Region tenv sigs cenv ph joins loops ctx fctx retT ->
          Region tenv sigs cenv ph joins loops ctx fctx retT

  SIsUnique : {auto 0 ok : allowedInPhase ph OpIsUnique = True} ->
              {auto 0 uniqOk : (isManagedTy a && not (isStrictlyLinearTy a)) = True} ->
              Var ctx a ->
              Region tenv sigs cenv ph joins loops (TBool :: ctx) (shiftFacts fctx) retT ->
              Region tenv sigs cenv ph joins loops ctx fctx retT

  ||| Sole producer of non-null `TReuseTok` (consumes owned cell, checks `rc == 1`,
  ||| drops dead fields or decrements shared cell and yields `NullToken`).
  SReset : {auto 0 ok : allowedInPhase ph OpReset = True} ->
           {auto 0 sumOk : isJust (lookupSum sid tenv.sums) = True} ->
           Var ctx (TSum sid) ->
           Region tenv sigs cenv ph joins loops (TReuseTok :: ctx) (shiftFacts fctx) retT ->
           Region tenv sigs cenv ph joins loops ctx fctx retT

  SReuse : {auto 0 ok : allowedInPhase ph OpReuse = True} ->
           Var ctx TReuseTok -> (sumId : Nat) -> (ctorId : Nat) ->
           (fieldTys : List Ty) ->
           {auto 0 ctOk : lookupCtorFields tenv sumId ctorId = Just fieldTys} ->
           ReuseInits 0 ctx fieldTys ->
           Region tenv sigs cenv ph joins loops (TSum sumId :: ctx) (FTag Here ctorId :: shiftFacts fctx) retT ->
           Region tenv sigs cenv ph joins loops ctx fctx retT

  -- Post-Frames LIFO frame-stack ops (forbids forging TReuseTok/THolePtr/TBuilder)
  SFrameOp : {auto 0 ok : allowedInPhase ph OpFrameOp = True} ->
             {0 ts : List Ty} -> (fk : FrameKind) -> (bytesOrOff : Nat) -> (resTy : Ty) ->
             {auto 0 slotOk : slotElementOk RetainSlot resTy = True} ->
             AllVars ctx ts -> {auto 0 valid : frameSignature fk bytesOrOff resTy ts = True} ->
             Region tenv sigs cenv ph joins loops (resTy :: ctx) (shiftFacts fctx) retT ->
             Region tenv sigs cenv ph joins loops ctx fctx retT

  -- Terminators (no continuation: code or caller DROPs after TAIL_CALL are unrepresentable)
  TReturn : Var ctx retT -> Region tenv sigs cenv ph joins loops ctx fctx retT

  TJumpJoin : JoinVar joins jParams -> AllVars ctx jParams ->
              Region tenv sigs cenv ph joins loops ctx fctx retT

  TJumpLoop : LoopVar loops lParams -> AllVars ctx lParams ->
              Region tenv sigs cenv ph joins loops ctx fctx retT

  TSwitch : {auto 0 scrutOk : IsScrutTy scrutTy} ->
            Var ctx scrutTy ->
            (arms : List (Integer, Region tenv sigs cenv ph joins loops ctx fctx retT)) ->
            (defArm : Region tenv sigs cenv ph joins loops ctx fctx retT) ->
            Region tenv sigs cenv ph joins loops ctx fctx retT

  TTailCall : {sig : FnSig} -> (callee : FnVar sigs sig) ->
              {auto 0 retOk : sig.retTy = retT} ->
              AllVars ctx (map Builtin.fst sig.params) ->
              Region tenv sigs cenv ph joins loops ctx fctx retT

  TCrash : (cause : CrashCause) -> Loc -> AllVars ctx ts ->
           {auto 0 ok : crashTypesOk cause ts = True} ->
           Region tenv sigs cenv ph joins loops ctx fctx retT

||| Complete typed function bound to a module's `TypeEnv`, `FnSig` table, and `ClosEnv`.
public export
record TypedFn (0 tenv : TypeEnv) (0 sigs : List FnSig) (0 cenv : ClosEnv) (ph : Phase) where
  constructor MkTypedFn
  fnName : String
  params : List (Ty, OwnershipMode)
  retTy  : Ty
  body   : Region tenv sigs cenv ph [] [] (map Builtin.fst params) [] retTy

public export
TypedFnBody : TypeEnv -> List FnSig -> ClosEnv -> Phase -> FnSig -> Type
TypedFnBody tenv sigs cenv ph sig =
  Region tenv sigs cenv ph [] [] (map Builtin.fst sig.params) [] sig.retTy

public export
TypedProgram : Phase -> Type
TypedProgram ph = TypedModule ph TypedFnBody
