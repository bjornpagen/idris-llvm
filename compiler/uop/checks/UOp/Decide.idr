-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Finite-domain exhaustive reflection (`UOp.Decide`):
||| one closed, well-typed `DecideExpr` AST with a total Idris CPU oracle
||| (`evalDecide`, `checkRangeCpu`) and lawful lowering (`lowerDecideGraph`)
||| into checked `UOp.Arena.Graph.FnGraph` reductions consumed by the ordinary
||| Metal and PTX backends. Target identity is always an explicit
||| `UOp.TargetProofs.ConcreteTarget`.
module UOp.Decide

import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.So
import Data.String
import Data.Vect
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

-- 1. Closed Typed AST (Out-of-Bounds & Type Errors Unrepresentable)

public export data DecideTy  = DU32 | DU64 | DBool
public export data BinU32Op  = U32Add | U32Sub | U32Mul | U32MulHi | U32Div | U32Rem
                             | U32And | U32Or  | U32Xor | U32Shl   | U32Shr
public export data CmpU32Op  = CmpEq | CmpNe | CmpLt | CmpLe | CmpGt | CmpGe
public export data BinBoolOp = BAnd | BOr | BXor

public export DecideVal : DecideTy -> Type
DecideVal DU32 = Bits32; DecideVal DU64 = Bits64; DecideVal DBool = Bool

public export
data DecideExpr : (vars : Nat) -> DecideTy -> Type where
  Var     : Fin vars -> DecideExpr vars DU32
  LitU32  : Bits32 -> DecideExpr vars DU32
  LitU64  : Bits64 -> DecideExpr vars DU64
  LitBool : Bool   -> DecideExpr vars DBool
  NotB    : DecideExpr vars DBool -> DecideExpr vars DBool
  BinB    : BinBoolOp -> DecideExpr vars DBool -> DecideExpr vars DBool -> DecideExpr vars DBool
  BinU32  : BinU32Op  -> DecideExpr vars DU32  -> DecideExpr vars DU32  -> DecideExpr vars DU32
  CmpU32  : CmpU32Op  -> DecideExpr vars DU32  -> DecideExpr vars DU32  -> DecideExpr vars DBool
  MulU64  : DecideExpr vars DU64 -> DecideExpr vars DU64 -> DecideExpr vars DU64
  ShrU64  : DecideExpr vars DU64 -> Fin 64 -> DecideExpr vars DU64
  ZExt64  : DecideExpr vars DU32 -> DecideExpr vars DU64
  Trunc32 : DecideExpr vars DU64 -> DecideExpr vars DU32
  BoolU32 : DecideExpr vars DBool -> DecideExpr vars DU32
  Select  : DecideExpr vars DBool -> DecideExpr vars t -> DecideExpr vars t -> DecideExpr vars t
  LutU32  : {k : Nat} -> Vect (S k) Bits32 -> DecideExpr vars DU32 -> DecideExpr vars DU32
  Let     : DecideExpr vars DU32 -> DecideExpr (S vars) t -> DecideExpr vars t
  ForAll  : (bound : Nat) -> DecideExpr (S vars) DBool -> DecideExpr vars DBool

-- 2. Total Pure-Idris Reference Evaluator (Bit-Exact Semantic Oracle)

public export evalBinU32 : BinU32Op -> Bits32 -> Bits32 -> Bits32
evalBinU32 U32Add a b = a + b; evalBinU32 U32Sub a b = a - b; evalBinU32 U32Mul a b = a * b
evalBinU32 U32MulHi a b = cast ((cast {to = Bits64} a * cast {to = Bits64} b) `shiftR` 32)
evalBinU32 U32Div a b = if b == 0 then 0 else div a b; evalBinU32 U32Rem a b = if b == 0 then 0 else mod a b
evalBinU32 U32And a b = a .&. b; evalBinU32 U32Or a b = a .|. b; evalBinU32 U32Xor a b = xor a b
evalBinU32 U32Shl a b = shiftL a (restrict 31 (cast b)); evalBinU32 U32Shr a b = shiftR a (restrict 31 (cast b))
public export evalCmpU32 : CmpU32Op -> Bits32 -> Bits32 -> Bool
evalCmpU32 CmpEq a b = a == b; evalCmpU32 CmpNe a b = a /= b; evalCmpU32 CmpLt a b = a < b
evalCmpU32 CmpLe a b = a <= b; evalCmpU32 CmpGt a b = a > b;  evalCmpU32 CmpGe a b = a >= b
public export nthWrap : {k : Nat} -> Vect (S k) a -> Nat -> a
nthWrap (x :: _) Z = x; nthWrap (x :: []) (S _) = x; nthWrap (_ :: y :: ys) (S r) = nthWrap (y :: ys) r
public export allRange : Nat -> Bits32 -> (Bits32 -> Bool) -> Bool
allRange Z _ _ = True; allRange (S r) i f = f i && allRange r (i + 1) f
public export evalDecide : Vect vars Bits32 -> DecideExpr vars t -> DecideVal t
evalDecide env (Var i)           = index i env; evalDecide _ (LitU32 n) = n; evalDecide _ (LitU64 n) = n; evalDecide _ (LitBool b) = b
evalDecide env (NotB e)          = not (evalDecide env e)
evalDecide env (BinB BAnd a b)   = evalDecide env a && evalDecide env b; evalDecide env (BinB BOr a b) = evalDecide env a || evalDecide env b
evalDecide env (BinB BXor a b)   = evalDecide env a /= evalDecide env b; evalDecide env (BinU32 op a b) = evalBinU32 op (evalDecide env a) (evalDecide env b)
evalDecide env (CmpU32 op a b)   = evalCmpU32 op (evalDecide env a) (evalDecide env b); evalDecide env (MulU64 a b) = evalDecide env a * evalDecide env b
evalDecide env (ShrU64 a s)      = shiftR (evalDecide env a) s; evalDecide env (ZExt64 a) = cast (evalDecide env a); evalDecide env (Trunc32 a) = cast (evalDecide env a)
evalDecide env (BoolU32 b)       = if evalDecide env b then 1 else 0; evalDecide env (Select c t f) = if evalDecide env c then evalDecide env t else evalDecide env f
evalDecide env (LutU32 {k} tb i) = nthWrap tb (mod (cast {to = Nat} (evalDecide env i)) (S k))
evalDecide env (Let e body)      = evalDecide (evalDecide env e :: env) body; evalDecide env (ForAll n body) = allRange n 0 (\i => evalDecide (i :: env) body)
public export evalPred : DecideExpr 1 DBool -> Bits32 -> Bool; evalPred p x = evalDecide [x] p
public export checkRangeCpu : DecideExpr 1 DBool -> (start : Bits32) -> (count : Nat) -> Maybe Bits32
checkRangeCpu _ _ Z = Nothing; checkRangeCpu p x (S r) = if evalPred p x then checkRangeCpu p (x + 1) r else Just x

-- 3. Finite Domain, Theorem, Outcome Decoder & Explicit-Target Certificate

public export noFailSentinel : Bits32; noFailSentinel = 0xFFFFFFFF
public export
data DomainSpec : Type where
  Pow2Dom  : (exp : Fin 32) -> DomainSpec
  RangeDom : (n : Bits32) -> (0 ok : So (n > 0 && n < 0xFFFFFFFF)) -> DomainSpec
public export domainSize : DomainSpec -> Bits32
domainSize (Pow2Dom e) = shiftL 1 (restrict 31 (cast (finToNat e))); domainSize (RangeDom n _) = n

public export
record DecideTheorem where
  constructor MkDecideTheorem
  name         : String
  domain       : DomainSpec
  pred         : DecideExpr 1 DBool
  expectedFail : Maybe Bits32

public export
record DecideCertificate where
  constructor MkDecideCertificate
  theoremName, kernelFingerprint : String
  target                         : ConcreteTarget
  domainSize                     : Bits32
  firstCounterexample            : Maybe Bits32
  execMicros                     : Bits64

-- The one corrupt outcome is a counterexample outside the domain. It is returned as the device gave it.
public export decodeOutcome : (domainN : Bits32) -> (rawWord : Bits32) -> Either Bits32 (Maybe Bits32)
decodeOutcome domainN raw =
  if raw == noFailSentinel then Right Nothing
  else if raw < domainN then Right (Just raw)
  else Left raw

public export kernelFingerprint : String -> String
kernelFingerprint src = "fnv1a64:" ++ pack (hex 16 (foldl (\a, c => xor a (cast (ord c)) * 0x100000001b3) 0xcbf29ce484222325 (unpack src)) [])
  where
    hd : Bits64 -> Char
    hd d = case d .&. 15 of
      0 => '0'; 1 => '1'; 2 => '2'; 3 => '3'; 4 => '4'; 5 => '5'; 6 => '6'; 7 => '7'
      8 => '8'; 9 => '9'; 10 => 'a'; 11 => 'b'; 12 => 'c'; 13 => 'd'; 14 => 'e'; _ => 'f'
    hex : Nat -> Bits64 -> List Char -> List Char
    hex Z _ acc = acc; hex (S k) w acc = hex k (shiftR w 4) (hd w :: acc)

public export mkDecideCertificate : DecideTheorem -> ConcreteTarget -> String -> Bits32 -> Bits64 -> Either Bits32 DecideCertificate
mkDecideCertificate th tgt src raw us =
  map (\ce => MkDecideCertificate th.name (kernelFingerprint src) tgt (domainSize th.domain) ce us)
      (decodeOutcome (domainSize th.domain) raw)

-- 4. Lawful Lowering to Checked `UOp.Arena.Graph.FnGraph` (Single-Authority Reduction)

public export maxForAllUnroll : Nat; maxForAllUnroll = 16

||| Closed refusal enum for constructs unsupported inside a single-region GPU `AcMin` reduction.
public export
data DecideLowerError = ErrDynamicDiv | ErrDynamicRem | ErrForAllUnrollBound Nat Nat | ErrLutTooLarge Nat

public export
Eq DecideLowerError where
  ErrDynamicDiv == ErrDynamicDiv = True; ErrDynamicRem == ErrDynamicRem = True
  ErrForAllUnrollBound a b == ErrForAllUnrollBound c d = a == c && b == d
  ErrLutTooLarge a == ErrLutTooLarge b = a == b; _ == _ = False

public export
Show DecideLowerError where
  show ErrDynamicDiv = "dynamic u32_div divisor cannot be proved nonzero inside a GPU reduction body"
  show ErrDynamicRem = "dynamic u32_rem divisor cannot be proved nonzero inside a GPU reduction body"
  show (ErrForAllUnrollBound n lim) = "ForAll bound " ++ show n ++ " exceeds single-region unroll limit " ++ show lim
  show (ErrLutTooLarge n) = "LUT size " ++ show n ++ " exceeds u32 range"

u32Ty, u64Ty, i64Ty : Ty
u32Ty = TInt W32 Unsigned; u64Ty = TInt W64 Unsigned; i64Ty = TInt W64 Signed

decideTyToUOp : DecideTy -> Ty
decideTyToUOp DU32 = u32Ty; decideTyToUOp DU64 = u64Ty; decideTyToUOp DBool = TBool

0 decideTyUnmanaged : (t : DecideTy) -> isManagedTy (decideTyToUOp t) = False
decideTyUnmanaged DU32 = Refl; decideTyUnmanaged DU64 = Refl; decideTyUnmanaged DBool = Refl

LowerSt : Type; LowerSt = (Bound Definitions, List UOpNode)

emitN : (UOpId -> UOpNode) -> LowerSt -> (UOpId, LowerSt)
emitN f (end, ns) = let (u, next) = allot end in (u, (next, f u :: ns))

emitK : RegionId -> PureKey -> LowerSt -> (UOpId, LowerSt)
emitK r k = emitN (\u => recipeNode u r k)

emitU32 : RegionId -> Bits32 -> LowerSt -> (UOpId, LowerSt)
emitU32 r x = emitK r (PKConst (CBits W32 Unsigned (cast x)))

emitAlu2 : RegionId -> (op : AluOp) -> {auto 0 sz : aluArity op = 2} -> Ty -> UOpId -> UOpId -> LowerSt -> (UOpId, LowerSt)
emitAlu2 r op {sz} ty a b = emitK r (PKAlu op ty [a, b] {size = sz})

emitSel : RegionId -> (ty : Ty) -> {auto 0 scalar : isManagedTy ty = False} -> UOpId -> UOpId -> UOpId -> LowerSt -> (UOpId, LowerSt)
emitSel r ty {scalar} c t f = emitK r (PKWhere ty c t f {scalar})

lowerLut : RegionId -> Nat -> List Bits32 -> UOpId -> UOpId -> LowerSt -> (UOpId, LowerSt)
lowerLut _ _ [] _ acc s = (acc, s)
lowerLut r i (v :: vs) idxU acc s0 =
  let (ci, s1) = emitU32 r (cast i) s0; (eq, s2) = emitAlu2 r AluEq TBool idxU ci s1
      (cv, s3) = emitU32 r v s2;        (nx, s4) = emitSel r u32Ty eq cv acc s3
  in lowerLut r (S i) vs idxU nx s4

lowerBinU32 : RegionId -> BinU32Op -> UOpId -> UOpId -> LowerSt -> Either DecideLowerError (UOpId, LowerSt)
lowerBinU32 r U32Add   a b s = Right (emitAlu2 r AluAdd   u32Ty a b s)
lowerBinU32 r U32Sub   a b s = Right (emitAlu2 r AluSub   u32Ty a b s)
lowerBinU32 r U32Mul   a b s = Right (emitAlu2 r AluMul   u32Ty a b s)
lowerBinU32 r U32MulHi a b s = Right (emitAlu2 r AluMulHi u32Ty a b s)
lowerBinU32 r U32And   a b s = Right (emitAlu2 r AluAnd   u32Ty a b s)
lowerBinU32 r U32Or    a b s = Right (emitAlu2 r AluOr    u32Ty a b s)
lowerBinU32 r U32Xor   a b s = Right (emitAlu2 r AluXor   u32Ty a b s)
lowerBinU32 r U32Shl   a b s = let (c, s1) = emitU32 r 31 s; (m, s2) = emitAlu2 r AluAnd u32Ty b c s1 in Right (emitAlu2 r AluShlU u32Ty a m s2)
lowerBinU32 r U32Shr   a b s = let (c, s1) = emitU32 r 31 s; (m, s2) = emitAlu2 r AluAnd u32Ty b c s1 in Right (emitAlu2 r AluShrU u32Ty a m s2)
lowerBinU32 _ U32Div   _ _ _ = Left ErrDynamicDiv
lowerBinU32 _ U32Rem   _ _ _ = Left ErrDynamicRem

lowerExpr : {t : DecideTy} -> RegionId -> Vect v UOpId -> DecideExpr v t -> LowerSt -> Either DecideLowerError (UOpId, LowerSt)
lowerExpr _ env (Var i) s = Right (index i env, s)
lowerExpr r _ (LitU32 x) s = Right (emitU32 r x s)
lowerExpr r _ (LitU64 x) s = Right (emitK r (PKConst (CBits W64 Unsigned (cast x))) s)
lowerExpr r _ (LitBool b) s = Right (emitK r (PKConst (CBool b)) s)
lowerExpr r env (NotB e) s0 = map (\(a, s1) => emitK r (PKAlu AluNot TBool [a]) s1) (lowerExpr r env e s0)
lowerExpr r env (BinB op a b) s0 = do
  (ea, s1) <- lowerExpr r env a s0; (eb, s2) <- lowerExpr r env b s1
  Right $ case op of
    BAnd => let (cf, s3) = emitK r (PKConst (CBool False)) s2 in emitSel r TBool ea eb cf s3
    BOr  => let (ct, s3) = emitK r (PKConst (CBool True))  s2 in emitSel r TBool ea ct eb s3
    BXor => emitAlu2 r AluNe TBool ea eb s2
lowerExpr r _ (BinU32 U32Div _ (LitU32 0)) s0 = Right (emitU32 r 0 s0)
lowerExpr r _ (BinU32 U32Rem _ (LitU32 0)) s0 = Right (emitU32 r 0 s0)
lowerExpr r env (BinU32 U32Div a (LitU32 d)) s0 = map (\(ea, s1) => let (ed, s2) = emitU32 r d s1 in emitAlu2 r AluUDiv u32Ty ea ed s2) (lowerExpr r env a s0)
lowerExpr r env (BinU32 U32Rem a (LitU32 d)) s0 = map (\(ea, s1) => let (ed, s2) = emitU32 r d s1 in emitAlu2 r AluURem u32Ty ea ed s2) (lowerExpr r env a s0)
lowerExpr r env (BinU32 op a b) s0 = do (ea, s1) <- lowerExpr r env a s0; (eb, s2) <- lowerExpr r env b s1; lowerBinU32 r op ea eb s2
lowerExpr r env (CmpU32 op a b) s0 = do
  (ea, s1) <- lowerExpr r env a s0; (eb, s2) <- lowerExpr r env b s1
  Right $ case op of
    CmpEq => emitAlu2 r AluEq TBool ea eb s2;  CmpNe => emitAlu2 r AluNe TBool ea eb s2
    CmpLt => emitAlu2 r AluULt TBool ea eb s2; CmpLe => emitAlu2 r AluULe TBool ea eb s2
    CmpGt => emitAlu2 r AluULt TBool eb ea s2; CmpGe => emitAlu2 r AluULe TBool eb ea s2
lowerExpr r env (MulU64 a b) s0 = do (ea, s1) <- lowerExpr r env a s0; (eb, s2) <- lowerExpr r env b s1; Right (emitAlu2 r AluMul u64Ty ea eb s2)
lowerExpr r env (ShrU64 a sh) s0 = do
  (ea, s1) <- lowerExpr r env a s0
  let (cs, s2) = emitK r (PKConst (CBits W64 Unsigned (cast (finToNat sh)))) s1
  Right (emitAlu2 r AluShrU u64Ty ea cs s2)
lowerExpr r env (ZExt64 a) s0 = map (\(ea, s1) => emitK r (PKCast CastZExt u64Ty ea) s1) (lowerExpr r env a s0)
lowerExpr r env (Trunc32 a) s0 = map (\(ea, s1) => emitK r (PKCast CastTrunc u32Ty ea) s1) (lowerExpr r env a s0)
lowerExpr r env (BoolU32 b) s0 = do
  (eb, s1) <- lowerExpr r env b s0
  let (c1, s2) = emitU32 r 1 s1; (c0, s3) = emitU32 r 0 s2
  Right (emitSel r u32Ty eb c1 c0 s3)
lowerExpr {t} r env (Select c a b) s0 = do
  (ec, s1) <- lowerExpr r env c s0; (ea, s2) <- lowerExpr r env a s1; (eb, s3) <- lowerExpr r env b s2
  Right (emitSel r (decideTyToUOp t) {scalar = decideTyUnmanaged t} ec ea eb s3)
lowerExpr r _ (LutU32 {k = Z} (v0 :: _) _) s0 = Right (emitU32 r v0 s0)
lowerExpr r env (LutU32 {k = S k'} tb i) s0 =
  let lenNat : Nat = S (S k')
  in if cast {to = Integer} lenNat >= 4294967296 then Left (ErrLutTooLarge lenNat)
     else do
       (ei, s1) <- lowerExpr r env i s0
       let (cl, s2) = emitU32 r (cast lenNat) s1; (mi, s3) = emitAlu2 r AluURem u32Ty ei cl s2
           (v0, s4) = emitU32 r (head tb) s3
       Right (lowerLut r 1 (toList (tail tb)) mi v0 s4)
lowerExpr r env (Let e body) s0 = do (ee, s1) <- lowerExpr r env e s0; lowerExpr r (ee :: env) body s1
lowerExpr r env (ForAll bd body) s0 =
  if bd > maxForAllUnroll then Left (ErrForAllUnrollBound bd maxForAllUnroll)
  else case bd of
    Z    => Right (emitK r (PKConst (CBool True)) s0)
    S k' => let (c0, s1) = emitU32 r 0 s0 in lowerExpr r (c0 :: env) body s1 >>= \(a0, s2) => unroll k' 1 a0 s2
  where
    unroll : Nat -> Bits32 -> UOpId -> LowerSt -> Either DecideLowerError (UOpId, LowerSt)
    unroll Z _ acc s = Right (acc, s)
    unroll (S rem) idx acc s =
      let (ci, s1) = emitU32 r idx s
      in do
        (eb, s2) <- lowerExpr r (ci :: env) body s1
        let (cf, s3) = emitK r (PKConst (CBool False)) s2
        let (nx, s4) = emitSel r TBool acc eb cf s3
        unroll rem (idx + 1) nx s4

||| Lower a finite-domain theorem to a single checked `AcMin` reduction `FnGraph`:
||| `min_{x in [0, domainSize)} (if pred(x) then 0xFFFFFFFFu else x)`.
public export
lowerDecideGraph : DecideTheorem -> Either DecideLowerError FnGraph
lowerDecideGraph th =
  let bodyId = fst (allot (widen emptyBound rootId))
      (extId,  s1) = emitK rootId (PKConst (CBits W64 Signed (cast (domainSize th.domain)))) (emptyBound, [])
      (seedId, s2) = emitU32 rootId noFailSentinel s1
      (ivId,   end) = allot (fst s2)
      (xId,    s4) = emitK bodyId (PKCast CastTrunc u32Ty ivId) (end, snd s2)
  in do
    (okId, s5) <- lowerExpr bodyId [xId] th.pred s4
    let (sentId, s6) = emitU32 bodyId noFailSentinel s5
        (elemId, s7) = emitSel bodyId u32Ty okId sentId xId s6
        (bRetId, s8) = emitN (\u => (mkTermNode u bodyId [elemId] InstReturn).node) s7
        (redId,  s9) = emitN (\u => mkReduction u fpContractStrict AcMin u32Ty rootId extId seedId bodyId) s8
        (rRetId, sA) = emitN (\u => (mkTermNode u rootId [redId] InstReturn).node) s9
        rootR = MkRegionNode rootId Nothing RgnFnBody [] [] [redId] rRetId
        bodyR = MkRegionNode bodyId (Just rootId) RgnReduceBody [MkBlockArg ivId i64Ty Borrow] [] [] bRetId
    Right (loneGraph ("decide_" ++ th.name) u32Ty rootId (reverse (snd sA)) [rootR, bodyR])

-- 5. Five Hardware-Agnostic Theorems (Zero Backend Names!)

public export swiz343 : DecideExpr v DU32 -> DecideExpr v DU32
swiz343 a = BinU32 U32Xor a (BinU32 U32Shr (BinU32 U32And a (LitU32 0x380)) (LitU32 3))
public export swizzle343Theorem : DecideTheorem
swizzle343Theorem = MkDecideTheorem "swizzle343_bijection_16bit" (Pow2Dom 16)
  (Let (swiz343 (Var 0)) $ Let (swiz343 (Var 0)) $
    BinB BAnd (CmpU32 CmpEq (Var 0) (Var 2)) (CmpU32 CmpEq (BinU32 U32And (Var 1) (LitU32 15)) (BinU32 U32And (Var 2) (LitU32 15)))) Nothing
public export mxfp4MicroscaleTheorem : DecideTheorem
mxfp4MicroscaleTheorem = MkDecideTheorem "mxfp4_int8_microscale_16bit" (Pow2Dom 16) pred Nothing
  where
    magLut : Vect 8 Bits32; magLut = [0, 1, 2, 3, 4, 6, 8, 12]
    pred : DecideExpr 1 DBool
    pred = ForAll 4 $
      Let (BinU32 U32And (BinU32 U32Shr (Var 1) (BinU32 U32Shl (Var 0) (LitU32 2))) (LitU32 15)) $
      Let (Select (CmpU32 CmpLt (BinU32 U32And (Var 0) (LitU32 7)) (LitU32 4)) (LitU32 0x3E3C3800) (LitU32 0x46444240)) $
      Let (BinU32 U32Shl (BinU32 U32Or (BinU32 U32And (BinU32 U32Shr (Var 0) (BinU32 U32Shl (BinU32 U32And (Var 1) (LitU32 3)) (LitU32 3))) (LitU32 255))
                                       (BinU32 U32Shl (BinU32 U32And (Var 1) (LitU32 8)) (LitU32 4))) (LitU32 8)) $
      Let (Let (BinU32 U32And (BinU32 U32Shr (Var 2) (LitU32 1)) (LitU32 3)) $ Let (BinU32 U32And (Var 3) (LitU32 1)) $
             Select (CmpU32 CmpEq (Var 1) (LitU32 0)) (Var 0) (BinU32 U32Shl (BinU32 U32Add (LitU32 2) (Var 0)) (BinU32 U32Sub (Var 1) (LitU32 1)))) $
      Let (BinU32 U32And (BinU32 U32Shr (Var 1) (LitU32 10)) (LitU32 31)) $ Let (BinU32 U32And (Var 2) (LitU32 1023)) $
        let lbzOk   = CmpU32 CmpEq (BinU32 U32And (Var 3) (LitU32 255)) (LitU32 0)
            lutOk   = CmpU32 CmpEq (Var 2) (LutU32 magLut (BinU32 U32And (Var 5) (LitU32 7)))
            signOk  = CmpU32 CmpEq (BinU32 U32And (BinU32 U32Shr (Var 3) (LitU32 15)) (LitU32 1)) (BinU32 U32And (BinU32 U32Shr (Var 5) (LitU32 3)) (LitU32 1))
            fpMag   = Select (CmpU32 CmpEq (Var 1) (LitU32 0)) (Var 0) (BinU32 U32Shl (BinU32 U32Add (LitU32 1024) (Var 0)) (BinU32 U32Sub (Var 1) (LitU32 1)))
            fpOk    = BinB BAnd (CmpU32 CmpLt (Var 1) (LitU32 31)) (CmpU32 CmpEq fpMag (BinU32 U32Shl (Var 2) (LitU32 23)))
            scaleOk = ForAll 4 $ Let (BinU32 U32Shl (Var 3) (Var 0)) $ BinB BAnd (CmpU32 CmpLe (Var 0) (LitU32 96)) (CmpU32 CmpLt (Var 0) (LitU32 127))
        in BinB BAnd lbzOk (BinB BAnd lutOk (BinB BAnd signOk (BinB BAnd fpOk scaleOk)))
public export warrenDiv7Theorem : DecideTheorem
warrenDiv7Theorem = MkDecideTheorem "warren_div7_exact_20bit" (Pow2Dom 20)
  (Let (BinU32 U32Shr (BinU32 U32MulHi (Var 0) (LitU32 0x92492493)) (LitU32 2)) $
   Let (Trunc32 (ShrU64 (MulU64 (ZExt64 (Var 1)) (ZExt64 (LitU32 0x92492493))) 34)) $
   Let (BinU32 U32Sub (Var 2) (BinU32 U32Mul (Var 1) (LitU32 7))) $
     BinB BAnd (CmpU32 CmpEq (Var 2) (BinU32 U32Div (Var 3) (LitU32 7))) (BinB BAnd (CmpU32 CmpEq (Var 2) (Var 1))
    (BinB BAnd (CmpU32 CmpEq (Var 0) (BinU32 U32Rem (Var 3) (LitU32 7))) (BinB BAnd (CmpU32 CmpLt (Var 0) (LitU32 7))
               (CmpU32 CmpEq (BinU32 U32Add (BinU32 U32Mul (Var 2) (LitU32 7)) (Var 0)) (Var 3)))))) Nothing
public export utf8BL : DecideExpr v DU32 -> DecideExpr v DU32
utf8BL x = BinU32 U32Add (LitU32 1) (BinU32 U32Add (BoolU32 (CmpU32 CmpGe x (LitU32 0x80)))
           (BinU32 U32Add (BoolU32 (CmpU32 CmpGe x (LitU32 0x800))) (BoolU32 (CmpU32 CmpGe x (LitU32 0x10000)))))
public export utf8Spec : DecideExpr v DU32 -> DecideExpr v DU32
utf8Spec x = Select (CmpU32 CmpLt x (LitU32 0x80)) (LitU32 1) (Select (CmpU32 CmpLt x (LitU32 0x800)) (LitU32 2)
             (Select (CmpU32 CmpLt x (LitU32 0x10000)) (LitU32 3) (LitU32 4)))
public export utf8BranchlessTheorem : DecideTheorem
utf8BranchlessTheorem = MkDecideTheorem "utf8_branchless_24bit" (Pow2Dom 24)
  (Let (utf8BL (Var FZ)) $ Let (utf8Spec (Var (FS FZ))) $
    BinB BAnd (CmpU32 CmpEq (Var (FS FZ)) (Var FZ)) (BinB BAnd (CmpU32 CmpGe (Var FZ) (LitU32 1)) (CmpU32 CmpLe (Var FZ) (LitU32 4)))) Nothing
public export bugInject24Theorem : DecideTheorem
bugInject24Theorem = MkDecideTheorem "bug_inject_24bit" (Pow2Dom 24)
  (Let (BinU32 U32Add (utf8BL (Var FZ)) (BoolU32 (CmpU32 CmpEq (Var FZ) (LitU32 13371337)))) $
   Let (utf8Spec (Var (FS FZ))) $ CmpU32 CmpEq (Var (FS FZ)) (Var FZ)) (Just 13371337)
public export allDecideTheorems : List DecideTheorem
allDecideTheorems = [swizzle343Theorem, mxfp4MicroscaleTheorem, warrenDiv7Theorem, utf8BranchlessTheorem, bugInject24Theorem]
