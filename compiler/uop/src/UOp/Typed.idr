-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Intrinsically well-scoped, schema-checked, phase-indexed, acyclic-JOIN
||| Scoped-Region IR.
|||
||| Unrepresentable by type:
||| - Cyclic `JOIN` points (`SJoin` never puts itself in scope inside `jBody`).
||| - Code or caller `DROP`s after `TAIL_CALL` (terminators carry no continuation).
||| - Untrusted `UNREACHABLE` (`TUnreachable` requires `TrustedTotal`).
||| - Capability forging via `CAST` (`CastTyping` rejects `TReuseTok`/`THolePtr`).
||| - Floating uninitialized TRMC holes (`CHole` does not exist in `ConstVal`).
||| - Ill-typed `ALU`, `CAST`, `SWITCH`, `LOAD`/`STORE`, `CON`, `FIELD`, `CALL`.
||| - Rank mismatches in `ARRAY_BUILD`/`ARRAY_INDEX`/`ARRAY_VIEW` (`Vect rank`).
||| - Outer handle aliasing inside `SArrayUpdate` (isolated `[elemTy]` context).
||| - Phase violations (erased `allowedInPhase` proofs).
module UOp.Typed

import Data.Bits
import Data.List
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

||| Trust status of an erased quantity-0 premise from the checker.
public export
data PremiseTrust = Untrusted | TrustedTotal

public export
Eq PremiseTrust where
  Untrusted    == Untrusted    = True
  TrustedTotal == TrustedTotal = True
  _            == _            = False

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
  CEmptyBuilder : ConstVal
  CNullToken    : ConstVal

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
constTy CEmptyBuilder   = TBuilder
constTy CNullToken      = TReuseTok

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
eqConstVal CEmptyBuilder CEmptyBuilder = True
eqConstVal CNullToken CNullToken = True
eqConstVal _ _ = False

public export
Eq ConstVal where
  (==) = eqConstVal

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

||| Field initializers for `SCon`: each field is either a typed value or an
||| explicit TRMC hole slot (making floating `CHole` values unrepresentable).
public export
data FieldInits : List Ty -> List Ty -> Type where
  FINil  : FieldInits ctx []
  FIVal  : Var ctx t -> FieldInits ctx ts -> FieldInits ctx (t :: ts)
  FIHole : (t : Ty) -> FieldInits ctx ts -> FieldInits ctx (t :: ts)

public export
holeMaskOf : Nat -> FieldInits ctx ts -> Bits64
holeMaskOf _   FINil         = 0
holeMaskOf idx (FIVal _ fs)  = holeMaskOf (S idx) fs
holeMaskOf idx (FIHole _ fs) =
  let bit : Bits64 = cast (pow2Nat idx)
  in bit .|. holeMaskOf (S idx) fs
  where
    pow2Nat : Nat -> Integer
    pow2Nat Z     = 1
    pow2Nat (S k) = 2 * pow2Nat k

public export
lookupFieldInits : Env ctx v -> FieldInits ctx ts -> List v
lookupFieldInits _   FINil         = []
lookupFieldInits env (FIVal x fs)  = lookupVar env x :: lookupFieldInits env fs
lookupFieldInits env (FIHole _ fs) = lookupFieldInits env fs

||| Convert a `Vect` of variables into a list of values from a total `Env`.
public export
lookupVectVars : Env ctx v -> Vect n (Var ctx t) -> List v
lookupVectVars _   []        = []
lookupVectVars env (x :: xs) = lookupVar env x :: lookupVectVars env xs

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

||| Proof-carrying witness that a value satisfied a dominating runtime guard.
public export
data Witness : GuardKind -> List Ty -> Ty -> Type where
  MkWitness : (v : Var ctx t) -> Witness g ctx t

public export
weakenVar : Var ctx t -> Var (u :: ctx) t
weakenVar = There

public export
weakenWitness : Witness g ctx t -> Witness g (u :: ctx) t
weakenWitness (MkWitness v) = MkWitness (There v)

||| Strictly typed mutable storage targets for `SLoad` / `SStore`.
||| Eliminates fake `idx = 0` on `IORef` and forbids passing `THolePtr` or scalars.
public export
data BufTarget : List Ty -> Ty -> Type where
  BufLArray  : Var ctx (TLArray 1 a) -> Var ctx (TInt W64 Signed) -> BufTarget ctx a
  BufIOArray : Var ctx (TIOArray a) -> Var ctx (TInt W64 Signed) -> BufTarget ctx a
  BufIORef   : Var ctx (TIORef a) -> BufTarget ctx a
  BufBytes   : Var ctx TBuffer -> Var ctx (TInt W64 Signed) -> BufTarget ctx (TInt W8 Unsigned)

||| Strictly typed pure, total, non-allocating, non-mutable-reading expressions.
||| Every `PureExpr` is unconditionally eligible for scoped hash-consing.
public export
data PureExpr : (0 tenv : TypeEnv) -> (ctx : List Ty) -> (t : Ty) -> Type where
  EConst      : (c : ConstVal) -> PureExpr tenv ctx (constTy c)
  EAluUnary   : (op : AluOp) -> Var ctx a -> (resTy : Ty) ->
                {auto 0 tyOk : AluUnaryTyping op a resTy} -> PureExpr tenv ctx resTy
  EAluBin     : (op : AluOp) -> Var ctx a -> Var ctx b -> (resTy : Ty) ->
                {auto 0 tyOk : AluBinTyping op a b resTy} -> PureExpr tenv ctx resTy
  EAluDiv     : (op : AluOp) -> (a : Ty) -> Var ctx a -> Witness GuardNonZero ctx a ->
                {auto 0 tyOk : AluDivTyping op a} -> PureExpr tenv ctx a
  ECast       : (cop : CastOp) -> Var ctx a -> (resTy : Ty) ->
                {auto 0 tyOk : CastTyping cop a resTy} -> PureExpr tenv ctx resTy
  EWhere      : (a : Ty) -> Var ctx TBool -> Var ctx a -> Var ctx a -> PureExpr tenv ctx a
  EFieldVal   : (sid : Nat) -> (cid : Nat) -> (fidx : Nat) -> (fieldTy : Ty) ->
                {auto 0 ok : lookupFieldTy tenv sid cid fidx = Just fieldTy} ->
                Var ctx (TSum sid) -> PureExpr tenv ctx fieldTy
  ETag        : Var ctx (TSum sid) -> PureExpr tenv ctx (TInt W32 Unsigned)
  EArrayIndex : (elemTy : Ty) -> Var ctx (TArray rank elemTy) ->
                Vect rank (Var ctx (TInt W64 Signed)) -> PureExpr tenv ctx elemTy
  EArrayView  : (elemTy : Ty) -> Var ctx (TArray inRank elemTy) -> (outRank : Nat) ->
                Var ctx (TInt W64 Signed) ->
                Vect outRank (Var ctx (TInt W64 Signed)) ->
                Vect outRank (Var ctx (TInt W64 Signed)) ->
                PureExpr tenv ctx (TArray outRank elemTy)
  EExtPure    : (sym : ExtSym) -> {auto 0 ok : extCanHashCons sym = True} ->
                AllVars ctx (map Builtin.fst sym.params) -> PureExpr tenv ctx sym.ret

||| Publicly reducible repetition for rank-indexed array body contexts.
public export
repeatTy : Nat -> Ty -> List Ty
repeatTy Z     _ = []
repeatTy (S k) t = t :: repeatTy k t

||| Structured regions indexed by type schema, module signatures, pipeline phase,
||| dominating acyclic join points, enclosing cyclic loops, value context, and
||| return type.
public export
data Region : (0 tenv : TypeEnv) ->
              (0 sigs : List FnSig) ->
              (ph : Phase) ->
              (joins : List (List Ty)) ->
              (loops : List (List Ty)) ->
              (ctx : List Ty) ->
              (retT : Ty) -> Type where

  SPure : PureExpr tenv ctx t ->
          Region tenv sigs ph joins loops (t :: ctx) retT ->
          Region tenv sigs ph joins loops ctx retT

  SGuard : (g : GuardKind) -> CrashCause -> Loc ->
           (valTy : Ty) -> (extraTys : List Ty) ->
           {auto 0 ok : guardTypesOk g (valTy :: extraTys) valTy = True} ->
           Var ctx valTy -> AllVars ctx extraTys ->
           (Witness g (valTy :: ctx) valTy -> Region tenv sigs ph joins loops (valTy :: ctx) retT) ->
           Region tenv sigs ph joins loops ctx retT

  SJoin : (jParams : List (Ty, OwnershipMode)) ->
          (jBody : Region tenv sigs ph joins loops (map Builtin.fst jParams ++ ctx) retT) ->
          (cont  : Region tenv sigs ph (map Builtin.fst jParams :: joins) loops ctx retT) ->
          Region tenv sigs ph joins loops ctx retT

  SLoop : (lParams : List (Ty, OwnershipMode)) ->
          (inits : AllVars ctx (map Builtin.fst lParams)) ->
          (body : Region tenv sigs ph joins (map Builtin.fst lParams :: loops) (map Builtin.fst lParams ++ ctx) retT) ->
          Region tenv sigs ph joins loops ctx retT

  SCall : {0 sig : FnSig} -> FnVar sigs sig ->
          (fnName : String) -> {auto 0 nmOk : fnName = sig.fnName} ->
          (resTy : Ty) -> {auto 0 retOk : resTy = sig.retTy} ->
          AllVars ctx (map Builtin.fst sig.params) ->
          Region tenv sigs ph joins loops (resTy :: ctx) retT ->
          Region tenv sigs ph joins loops ctx retT

  SExtCall : (sym : ExtSym) ->
             AllVars ctx (map Builtin.fst sym.params) ->
             Region tenv sigs ph joins loops (sym.ret :: ctx) retT ->
             Region tenv sigs ph joins loops ctx retT

  SCon : (sumId : Nat) -> (ctorId : Nat) -> (fieldTys : List Ty) ->
         {auto 0 ok : lookupCtorFields tenv sumId ctorId = Just fieldTys} ->
         FieldInits ctx fieldTys ->
         Region tenv sigs ph joins loops (TSum sumId :: ctx) retT ->
         Region tenv sigs ph joins loops ctx retT

  -- Linear TRMC destination hole ops (replacing CHole, FieldHoleAddr, and dummy indices)
  SHoleRoot : (holeTy : Ty) ->
              Region tenv sigs ph joins loops (THolePtr holeTy :: ctx) retT ->
              Region tenv sigs ph joins loops ctx retT

  SHoleField : (sid : Nat) -> (cid : Nat) -> (fidx : Nat) -> (holeTy : Ty) ->
               {auto 0 ok : lookupFieldTy tenv sid cid fidx = Just holeTy} ->
               Var ctx (TSum sid) ->
               Region tenv sigs ph joins loops (THolePtr holeTy :: ctx) retT ->
               Region tenv sigs ph joins loops ctx retT

  SHoleFill : Var ctx (THolePtr a) -> Var ctx a ->
              Region tenv sigs ph joins loops ctx retT ->
              Region tenv sigs ph joins loops ctx retT

  SHoleTake : (a : Ty) -> Var ctx (THolePtr a) ->
              Region tenv sigs ph joins loops (a :: ctx) retT ->
              Region tenv sigs ph joins loops ctx retT

  -- Pre-Defunc closures
  SLambda : {auto 0 ok : allowedInPhase ph OpLambda = True} ->
            (closId : Nat) -> (capTys : List Ty) -> (argTys : List Ty) -> (resTy : Ty) ->
            AllVars ctx capTys ->
            Region tenv sigs ph [] [] (argTys ++ capTys) resTy ->
            Region tenv sigs ph joins loops (TClosure closId :: ctx) retT ->
            Region tenv sigs ph joins loops ctx retT

  SApply : {auto 0 ok : allowedInPhase ph OpApply = True} ->
           Var ctx (TClosure cid) -> (argTys : List Ty) -> (resTy : Ty) ->
           AllVars ctx argTys ->
           Region tenv sigs ph joins loops (resTy :: ctx) retT ->
           Region tenv sigs ph joins loops ctx retT

  -- Lazy suspensions
  SMemoDelay : (resTy : Ty) -> (isStaticCaf : Bool) -> (capTys : List Ty) ->
               AllVars ctx capTys ->
               Region tenv sigs ph [] [] capTys resTy ->
               Region tenv sigs ph joins loops (TMemo resTy :: ctx) retT ->
               Region tenv sigs ph joins loops ctx retT

  SMemoForce : MemoMode -> (resTy : Ty) -> Var ctx (TMemo resTy) ->
               Region tenv sigs ph joins loops (resTy :: ctx) retT ->
               Region tenv sigs ph joins loops ctx retT

  -- Pull-arrays & Rangeify kernels
  SArrayBuild : {auto 0 ok : allowedInPhase ph OpArrayBuild = True} ->
                (rank : Nat) -> (elemTy : Ty) ->
                Vect rank (Var ctx (TInt W64 Signed)) ->
                Region tenv sigs ph [] [] (repeatTy rank (TInt W64 Signed) ++ ctx) elemTy ->
                Region tenv sigs ph joins loops (TArray rank elemTy :: ctx) retT ->
                Region tenv sigs ph joins loops ctx retT

  SRange : AxisKind -> Var ctx (TInt W64 Signed) ->
           Region tenv sigs ph [] [] (TInt W64 Signed :: ctx) TUnit ->
           Region tenv sigs ph joins loops ctx retT ->
           Region tenv sigs ph joins loops ctx retT

  SReduce : AcOp -> (accTy : Ty) -> Var ctx (TInt W64 Signed) -> Var ctx accTy ->
            Region tenv sigs ph [] [] (TInt W64 Signed :: ctx) accTy ->
            Region tenv sigs ph joins loops (accTy :: ctx) retT ->
            Region tenv sigs ph joins loops ctx retT

  SBarrier : MemScope -> Region tenv sigs ph joins loops ctx retT ->
             Region tenv sigs ph joins loops ctx retT

  -- Linear & mutable memory
  SAlloc : AllocKind -> Var ctx (TInt W64 Signed) -> (resTy : Ty) ->
           Region tenv sigs ph joins loops (resTy :: ctx) retT ->
           Region tenv sigs ph joins loops ctx retT

  SLoad : LoadMode -> (elemTy : Ty) -> BufTarget ctx elemTy ->
          Region tenv sigs ph joins loops (elemTy :: ctx) retT ->
          Region tenv sigs ph joins loops ctx retT

  SStore : StoreMode -> BufTarget ctx valTy -> Var ctx valTy ->
           Region tenv sigs ph joins loops ctx retT ->
           Region tenv sigs ph joins loops ctx retT

  SExchange : MemScope -> CacheHint -> (elemTy : Ty) -> Var ctx (TLArray 1 elemTy) -> Var ctx (TInt W64 Signed) -> Var ctx elemTy ->
              Region tenv sigs ph joins loops (elemTy :: ctx) retT ->
              Region tenv sigs ph joins loops ctx retT

  SArrayUpdate : (elemTy : Ty) -> Var ctx (TLArray 1 elemTy) -> Var ctx (TInt W64 Signed) ->
                 (upd : Region tenv sigs ph [] [] [elemTy] elemTy) ->
                 Region tenv sigs ph joins loops ctx retT ->
                 Region tenv sigs ph joins loops ctx retT

  -- Hardware-aligned Tensor Core MMA, warp shuffle, and asynchronous DMA copy
  SMma : MmaShape -> MmaDType -> (accTy : Ty) -> Var ctx a -> Var ctx b -> Var ctx accTy ->
         Region tenv sigs ph joins loops (accTy :: ctx) retT ->
         Region tenv sigs ph joins loops ctx retT

  SShuffle : ShuffleMode -> (valTy : Ty) -> Var ctx valTy -> Var ctx (TInt w s) ->
             Region tenv sigs ph joins loops (valTy :: ctx) retT ->
             Region tenv sigs ph joins loops ctx retT

  SAsyncCopy : AsyncCopyKind -> Var ctx dst -> Var ctx src -> Var ctx (TInt W64 Signed) ->
               Region tenv sigs ph joins loops (THandle :: ctx) retT ->
               Region tenv sigs ph joins loops ctx retT

  -- Post-Memory Perceus RC & unforgeable FBIP Reuse
  SDup : {auto 0 ok : allowedInPhase ph OpDup = True} ->
         Var ctx a ->
         Region tenv sigs ph joins loops ctx retT ->
         Region tenv sigs ph joins loops ctx retT

  SDrop : {auto 0 ok : allowedInPhase ph OpDrop = True} ->
          DropKind -> Var ctx a ->
          Region tenv sigs ph joins loops ctx retT ->
          Region tenv sigs ph joins loops ctx retT

  SIsUnique : {auto 0 ok : allowedInPhase ph OpIsUnique = True} ->
              Var ctx a ->
              Region tenv sigs ph joins loops (TBool :: ctx) retT ->
              Region tenv sigs ph joins loops ctx retT

  ||| Sole producer of non-null `TReuseTok` (consumes owned cell, checks `rc == 1`,
  ||| drops dead fields or decrements shared cell and yields `NullToken`).
  SReset : {auto 0 ok : allowedInPhase ph OpReset = True} ->
           Var ctx (TSum sid) ->
           Region tenv sigs ph joins loops (TReuseTok :: ctx) retT ->
           Region tenv sigs ph joins loops ctx retT

  SReuse : {auto 0 ok : allowedInPhase ph OpReuse = True} ->
           Var ctx TReuseTok -> (sumId : Nat) -> (ctorId : Nat) ->
           (unchangedMask : Bits64) -> (fieldTys : List Ty) ->
           {auto 0 ctOk : lookupCtorFields tenv sumId ctorId = Just fieldTys} ->
           AllVars ctx fieldTys ->
           Region tenv sigs ph joins loops (TSum sumId :: ctx) retT ->
           Region tenv sigs ph joins loops ctx retT

  -- Post-Frames LIFO frame-stack ops
  SFrameOp : {auto 0 ok : allowedInPhase ph OpFrameOp = True} ->
             FrameKind -> (bytesOrOff : Nat) -> (argTys : List Ty) -> (resTy : Ty) ->
             AllVars ctx argTys ->
             Region tenv sigs ph joins loops (resTy :: ctx) retT ->
             Region tenv sigs ph joins loops ctx retT

  -- Terminators (no continuation: code or caller DROPs after TAIL_CALL are unrepresentable)
  TReturn : Var ctx retT -> Region tenv sigs ph joins loops ctx retT

  TJumpJoin : JoinVar joins jParams -> AllVars ctx jParams ->
              Region tenv sigs ph joins loops ctx retT

  TJumpLoop : LoopVar loops lParams -> AllVars ctx lParams ->
              Region tenv sigs ph joins loops ctx retT

  TSwitch : {auto 0 scrutOk : IsScrutTy scrutTy} ->
            Var ctx scrutTy ->
            (arms : List (Integer, Region tenv sigs ph joins loops ctx retT)) ->
            (defArm : Region tenv sigs ph joins loops ctx retT) ->
            Region tenv sigs ph joins loops ctx retT

  TTailCall : {0 sig : FnSig} -> FnVar sigs sig ->
              (fnName : String) -> {auto 0 nmOk : fnName = sig.fnName} ->
              {auto 0 retOk : sig.retTy = retT} ->
              AllVars ctx (map Builtin.fst sig.params) ->
              Region tenv sigs ph joins loops ctx retT

  TCrash : CrashCause -> Loc -> Maybe (Var ctx (TInt W64 Signed)) ->
           Region tenv sigs ph joins loops ctx retT

  TUnreachable : (0 trust : PremiseTrust) -> {auto 0 ok : trust = TrustedTotal} ->
                 Region tenv sigs ph joins loops ctx retT

  TWait : (valTy : Ty) -> Var ctx THandle ->
          (resumeRgn : Region tenv sigs ph joins loops (valTy :: ctx) retT) ->
          (cancelRgn : Region tenv sigs ph joins loops ctx retT) ->
          Region tenv sigs ph joins loops ctx retT

||| Sound emission for an Idris `Impossible` branch: `UNREACHABLE` is produced
||| iff the erased premise passed the transitive totality gate.
public export
emitImpossible : (trust : PremiseTrust) -> Loc -> Region tenv sigs ph joins loops ctx retT
emitImpossible TrustedTotal _   = TUnreachable TrustedTotal
emitImpossible Untrusted    loc = TCrash CrashPremiseFalse loc Nothing

||| Complete typed function bound to a module's `TypeEnv` and `FnSig` table.
public export
record TypedFn (0 tenv : TypeEnv) (0 sigs : List FnSig) (ph : Phase) where
  constructor MkTypedFn
  fnName : String
  params : List (Ty, OwnershipMode)
  retTy  : Ty
  body   : Region tenv sigs ph [] [] (map Builtin.fst params) retTy
