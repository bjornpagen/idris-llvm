-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Hardware-agnostic finite-domain exhaustive reflection (`UOp.Decide`):
||| one closed, well-typed `DecideExpr` AST lowers to a total Idris CPU oracle
||| (`evalDecide`), Apple Metal 3.2 (`emitDecideMetal`), and NVIDIA PTX ISA 8.0+
||| (`emitDecidePtx` for `sm_86`/`sm_100a`/`sm_120a`), dispatched automatically
||| by `chooseDecideBackend` from host hardware capabilities and domain size.
module UOp.Decide

import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.So
import Data.String
import Data.Vect
import UOp.TargetProofs

%default total

-- 1. Hardware-Agnostic Backend Selection & Dynamic Cost-Model Dispatch

public export
data DecideBackend = DecideCpuBytecode | DecideCpuSimd | DecideMetal | DecidePtx String | DecideTpu String

public export
Eq DecideBackend where
  DecideCpuBytecode == DecideCpuBytecode = True; DecideCpuSimd == DecideCpuSimd = True
  DecideMetal == DecideMetal = True; DecidePtx a == DecidePtx b = a == b; DecideTpu a == DecideTpu b = a == b
  _ == _ = False

public export
Show DecideBackend where
  show DecideCpuBytecode = "cpu-bytecode"; show DecideCpuSimd = "cpu-simd"
  show DecideMetal = "metal"; show (DecidePtx a) = "ptx(" ++ a ++ ")"; show (DecideTpu g) = "tpu(" ++ g ++ ")"

public export
record DecideHardwareCap where
  constructor MkDecideHardwareCap
  hasMetal : Bool
  ptxTarget, tpuTarget : Maybe String
  cpuSimdBits, pCores  : Nat

public export capAppleM2Max, capNvidiaRtx3090, capNvidiaBlackwell, capGoogleTpuV7, capCpuOnly : DecideHardwareCap
capAppleM2Max      = MkDecideHardwareCap True  Nothing          Nothing         128 8
capNvidiaRtx3090   = MkDecideHardwareCap False (Just "sm_86")   Nothing         256 8
capNvidiaBlackwell = MkDecideHardwareCap False (Just "sm_120a") Nothing         256 16
capGoogleTpuV7     = MkDecideHardwareCap False Nothing          (Just "tpu-v7") 256 16
capCpuOnly         = MkDecideHardwareCap False Nothing          Nothing         256 8
public export probeHostHardware : Bool -> Maybe String -> Maybe String -> Nat -> Nat -> DecideHardwareCap
probeHostHardware = MkDecideHardwareCap

||| Cost-model dispatch: `N <= 64` stays on CPU/NbE (0 launch overhead),
||| `<= 16384` uses CPU SIMD, and `> 16384` dispatches Metal -> PTX -> TPU -> CPU.
public export chooseDecideBackend : DecideHardwareCap -> (domainN : Bits32) -> DecideBackend
chooseDecideBackend cap n =
  if n <= 64 then DecideCpuBytecode
  else if n <= 16384 then (if cap.cpuSimdBits >= 128 then DecideCpuSimd else DecideCpuBytecode)
  else if cap.hasMetal then DecideMetal
  else case cap.ptxTarget of
         Just arch => DecidePtx arch
         Nothing   => case cap.tpuTarget of
                        Just gen => DecideTpu gen
                        Nothing  => if cap.cpuSimdBits >= 128 then DecideCpuSimd else DecideCpuBytecode

-- 2. Closed Typed Backend-Neutral AST (Out-of-Bounds & Type Errors Unrepresentable)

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

-- 3. Total Pure-Idris Reference Evaluator (Bit-Exact Semantic Oracle)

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

-- 4. Finite Domain, Hardware-Agnostic Theorem, Fingerprint & Certificate

public export noFailSentinel : Bits32; noFailSentinel = 0xFFFFFFFF
public export
data DomainSpec : Type where
  Pow2Dom  : (exp : Fin 32) -> DomainSpec
  RangeDom : (n : Bits32) -> (0 ok : So (n > 0 && n < 0xFFFFFFFF)) -> DomainSpec
public export domainSize : DomainSpec -> Bits32
domainSize (Pow2Dom e) = shiftL 1 (restrict 31 (cast (finToNat e))); domainSize (RangeDom n _) = n
public export ptsPerThreadFor : Bits32 -> Nat
ptsPerThreadFor n = if n <= 65536 then 8 else if n <= 1048576 then 16 else 32
public export decideTgSize : Nat; decideTgSize = 8 * (metalCaps MetalM6).warpWidth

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
  theoremName, kernelFingerprint, tcbBoundary : String
  backend             : DecideBackend
  domainSize          : Bits32
  firstCounterexample : Maybe Bits32
  execMicros          : Bits64

public export decodeOutcome : (domainN : Bits32) -> (rawWord : Bits32) -> Either String (Maybe Bits32)
decodeOutcome domainN raw =
  if raw == noFailSentinel then Right Nothing
  else if raw < domainN then Right (Just raw)
  else Left ("corrupt counterexample " ++ show raw ++ " >= domain " ++ show domainN)
public export kernelFingerprint : String -> String
kernelFingerprint src = "fnv1a64:" ++ pack (hex 16 (foldl (\a, c => xor a (cast (ord c)) * 0x100000001b3) 0xcbf29ce484222325 (unpack src)) [])
  where
    hd : Bits64 -> Char
    hd d = case d .&. 15 of
      0 => '0'; 1 => '1'; 2 => '2'; 3 => '3'; 4 => '4'; 5 => '5'; 6 => '6'; 7 => '7'
      8 => '8'; 9 => '9'; 10 => 'a'; 11 => 'b'; 12 => 'c'; 13 => 'd'; 14 => 'e'; _ => 'f'
    hex : Nat -> Bits64 -> List Char -> List Char
    hex Z _ acc = acc; hex (S k) w acc = hex k (shiftR w 4) (hd w :: acc)
public export tcbForBackend : DecideBackend -> String
tcbForBackend DecideCpuBytecode = "UOp.Decide(evalDecide)"
tcbForBackend DecideCpuSimd     = "UOp.Decide(evalDecide/SIMD)"
tcbForBackend DecideMetal       = "UOp.Decide->MSL3.2 -> Metal.framework -> MTLStorageModeShared(atomic_fetch_min)"
tcbForBackend (DecidePtx arch)  = "UOp.Decide->PTX(" ++ arch ++ ") -> ptxas/CUDA -> atom.global.min.u32"
tcbForBackend (DecideTpu gen)   = "UOp.Decide->StableHLO(" ++ gen ++ ") -> PJRT -> reduce_min"
public export mkDecideCertificate : DecideTheorem -> DecideBackend -> String -> Bits32 -> Bits64 -> Either String DecideCertificate
mkDecideCertificate th bk src raw us =
  map (\ce => MkDecideCertificate th.name (kernelFingerprint src) (tcbForBackend bk) bk (domainSize th.domain) ce us)
      (decodeOutcome (domainSize th.domain) raw)

-- 5. Single-Pass Apple Metal 3.2 Compute Kernel Emitter (`emitDecideMetal`)

ind : Nat -> String; ind Z = ""; ind (S k) = "  " ++ ind k
mslCmp : CmpU32Op -> String
mslCmp CmpEq = "=="; mslCmp CmpNe = "!="; mslCmp CmpLt = "<"; mslCmp CmpLe = "<="; mslCmp CmpGt = ">"; mslCmp CmpGe = ">="

mslBinU32 : BinU32Op -> String -> String -> String
mslBinU32 U32Add a b = "(" ++ a ++ " + " ++ b ++ ")";  mslBinU32 U32Sub a b = "(" ++ a ++ " - " ++ b ++ ")"
mslBinU32 U32Mul a b = "(" ++ a ++ " * " ++ b ++ ")";  mslBinU32 U32MulHi a b = "mulhi(" ++ a ++ ", " ++ b ++ ")"
mslBinU32 U32Div a b = "((" ++ b ++ " == 0u) ? 0u : (" ++ a ++ " / " ++ b ++ "))"
mslBinU32 U32Rem a b = "((" ++ b ++ " == 0u) ? 0u : (" ++ a ++ " % " ++ b ++ "))"
mslBinU32 U32And a b = "(" ++ a ++ " & " ++ b ++ ")";  mslBinU32 U32Or  a b = "(" ++ a ++ " | " ++ b ++ ")"; mslBinU32 U32Xor a b = "(" ++ a ++ " ^ " ++ b ++ ")"
mslBinU32 U32Shl a b = "(" ++ a ++ " << (" ++ b ++ " & 31u))"; mslBinU32 U32Shr a b = "(" ++ a ++ " >> (" ++ b ++ " & 31u))"

emitMslE : Nat -> Vect v String -> DecideExpr v t -> (Nat, List String) -> (String, Nat, List String)
emitMslE _ env (Var i) (n, ls) = (index i env, n, ls); emitMslE _ _ (LitU32 x) (n, ls) = (show x ++ "u", n, ls)
emitMslE _ _ (LitU64 x) (n, ls) = (show x ++ "ul", n, ls); emitMslE _ _ (LitBool b) (n, ls) = (if b then "true" else "false", n, ls)
emitMslE d env (NotB e) s0 = let (a, n1, l1) = emitMslE d env e s0 in ("(!" ++ a ++ ")", n1, l1)
emitMslE d env (BinB op a b) s0 = let (ea, n1, l1) = emitMslE d env a s0; (eb, n2, l2) = emitMslE d env b (n1, l1) in ("(" ++ ea ++ (case op of BAnd => " && "; BOr => " || "; BXor => " != ") ++ eb ++ ")", n2, l2)
emitMslE d env (BinU32 op a b) s0 = let (ea, n1, l1) = emitMslE d env a s0; (eb, n2, l2) = emitMslE d env b (n1, l1) in (mslBinU32 op ea eb, n2, l2)
emitMslE d env (CmpU32 op a b) s0 = let (ea, n1, l1) = emitMslE d env a s0; (eb, n2, l2) = emitMslE d env b (n1, l1) in ("(" ++ ea ++ " " ++ mslCmp op ++ " " ++ eb ++ ")", n2, l2)
emitMslE d env (MulU64 a b) s0 = let (ea, n1, l1) = emitMslE d env a s0; (eb, n2, l2) = emitMslE d env b (n1, l1) in ("(" ++ ea ++ " * " ++ eb ++ ")", n2, l2)
emitMslE d env (ShrU64 a sh) s0 = let (ea, n1, l1) = emitMslE d env a s0 in ("(" ++ ea ++ " >> " ++ show (finToNat sh) ++ "ul)", n1, l1)
emitMslE d env (ZExt64 a) s0 = let (ea, n1, l1) = emitMslE d env a s0 in ("ulong(" ++ ea ++ ")", n1, l1)
emitMslE d env (Trunc32 a) s0 = let (ea, n1, l1) = emitMslE d env a s0 in ("uint(" ++ ea ++ ")", n1, l1)
emitMslE d env (BoolU32 b) s0 = let (eb, n1, l1) = emitMslE d env b s0 in ("uint(" ++ eb ++ ")", n1, l1)
emitMslE d env (Select c t f) s0 = let (ec, n1, l1) = emitMslE d env c s0; (et, n2, l2) = emitMslE d env t (n1, l1); (ef, n3, l3) = emitMslE d env f (n2, l2) in ("(" ++ ec ++ " ? " ++ et ++ " : " ++ ef ++ ")", n3, l3)
emitMslE d env (LutU32 {k} tb i) s0 =
  let (ei, n1, l1) = emitMslE d env i s0; lnm = "lut_" ++ show n1; vn = "v" ++ show n1
      lits = fastConcat (intersperse ", " (map (\w => show w ++ "u") (toList tb)))
  in (vn, S n1, (ind d ++ "const uint " ++ vn ++ " = " ++ lnm ++ "[" ++ ei ++ " % " ++ show (S k) ++ "u];") :: (ind d ++ "const uint " ++ lnm ++ "[" ++ show (S k) ++ "] = {" ++ lits ++ "};") :: l1)
emitMslE d env (Let e body) s0 = let (ee, n1, l1) = emitMslE d env e s0; vn = "v" ++ show n1 in emitMslE d (vn :: env) body (S n1, (ind d ++ "const uint " ++ vn ++ " = " ++ ee ++ ";") :: l1)
emitMslE d env (ForAll bd body) (n0, l0) =
  let acc = "v" ++ show n0; iv = "i" ++ show n0
      (eb, n2, l2) = emitMslE (S d) (iv :: env) body (S n0, (ind d ++ "for (uint " ++ iv ++ " = 0u; " ++ iv ++ " < " ++ show bd ++ "u; ++" ++ iv ++ ") {") :: (ind d ++ "bool " ++ acc ++ " = true;") :: l0)
  in (acc, n2, (ind d ++ "}") :: (ind (S d) ++ "if (!" ++ eb ++ ") { " ++ acc ++ " = false; break; }") :: l2)

public export emitDecideMetal : DecideTheorem -> String
emitDecideMetal th =
  let domN = domainSize th.domain; kPts = ptsPerThreadFor domN
      guard = if mod (cast {to = Nat} domN) kPts == 0 then [] else ["      if (x >= DOMAIN_N) { break; }"]
      (res, _, bodyRev) = emitMslE 1 ["x"] th.pred (0, [])
  in fastUnlines $
       [ "// Generated by idris-llvm UOp.Decide -> Metal 3.2 (warp=" ++ show (metalCaps MetalM6).warpWidth ++ ", tg=" ++ show decideTgSize ++ ")"
       , "// Theorem: " ++ th.name ++ "  Domain: [0, " ++ show domN ++ ")", "#include <metal_stdlib>", "using namespace metal;"
       , "static inline bool decide_pred_" ++ th.name ++ "(const uint x) {" ] ++ reverse bodyRev ++
       [ "  return " ++ res ++ ";", "}"
       , "kernel void decide_" ++ th.name ++ "(device atomic_uint* first_fail [[buffer(0)]], uint gid [[thread_position_in_grid]], uint grid_size [[threads_per_grid]]) {"
       , "  constexpr uint DOMAIN_N = " ++ show domN ++ "u; constexpr uint PTS_PER_THREAD = " ++ show kPts ++ "u;"
       , "  const ulong step = ulong(grid_size) * ulong(PTS_PER_THREAD);"
       , "  for (ulong base = ulong(gid) * ulong(PTS_PER_THREAD); base < ulong(DOMAIN_N); base += step) {"
       , "    for (uint k = 0u; k < PTS_PER_THREAD; ++k) { const uint x = uint(base) + k;" ] ++ guard ++
       [ "      if (!decide_pred_" ++ th.name ++ "(x)) { atomic_fetch_min_explicit(first_fail, x, memory_order_relaxed); return; }"
       , "    }", "  }", "}" ]

-- 6. Single-Pass NVIDIA PTX ISA 8.0+ Kernel Emitter (`emitDecidePtx`, 0 `.local` Spills)

record PtxSt where
  constructor MkPtxSt
  nR, nRd, nP, nLbl : Nat
  insRev            : List String

mkR  : PtxSt -> (String, PtxSt); mkR  s = ("%r"  ++ show s.nR,  { nR  := S s.nR } s)
mkRd : PtxSt -> (String, PtxSt); mkRd s = ("%rd" ++ show s.nRd, { nRd := S s.nRd } s)
mkP  : PtxSt -> (String, PtxSt); mkP  s = ("%p"  ++ show s.nP,  { nP  := S s.nP } s)
emitP : String -> PtxSt -> PtxSt; emitP line s = { insRev := ("  " ++ line) :: s.insRev } s
ptxCmp : CmpU32Op -> String
ptxCmp CmpEq = "eq"; ptxCmp CmpNe = "ne"; ptxCmp CmpLt = "lt"; ptxCmp CmpLe = "le"; ptxCmp CmpGt = "gt"; ptxCmp CmpGe = "ge"

emitPtxDivRem : String -> String -> String -> PtxSt -> (String, PtxSt)
emitPtxDivRem op ea eb s0 =
  let (r, s1) = mkR s0; (pz, s2) = mkP s1; (d, s3) = mkR s2; (q, s4) = mkR s3
  in (r, emitP ("selp.u32 " ++ r ++ ", 0, " ++ q ++ ", " ++ pz ++ ";") (emitP (op ++ " " ++ q ++ ", " ++ ea ++ ", " ++ d ++ ";")
        (emitP ("selp.u32 " ++ d ++ ", 1, " ++ eb ++ ", " ++ pz ++ ";") (emitP ("setp.eq.u32 " ++ pz ++ ", " ++ eb ++ ", 0;") s4))))

emitPtxLut : Nat -> List Bits32 -> String -> String -> PtxSt -> (String, PtxSt)
emitPtxLut _ [] _ acc s = (acc, s)
emitPtxLut i (v::xs) idxR acc s0 =
  let (p, s1) = mkP s0; (r, s2) = mkR s1
  in emitPtxLut (S i) xs idxR r (emitP ("selp.u32 " ++ r ++ ", " ++ show v ++ ", " ++ acc ++ ", " ++ p ++ ";") (emitP ("setp.eq.u32 " ++ p ++ ", " ++ idxR ++ ", " ++ show i ++ ";") s2))

emitPtxE : {t : DecideTy} -> Vect v String -> DecideExpr v t -> PtxSt -> (String, PtxSt)
emitPtxE env (Var i) s0 = (index i env, s0)
emitPtxE _ (LitU32 x) s0 = let (r, s1) = mkR s0 in (r, emitP ("mov.u32 " ++ r ++ ", " ++ show x ++ ";") s1)
emitPtxE _ (LitU64 x) s0 = let (r, s1) = mkRd s0 in (r, emitP ("mov.u64 " ++ r ++ ", " ++ show x ++ ";") s1)
emitPtxE _ (LitBool b) s0 = let (p, s1) = mkP s0 in (p, emitP ("setp.eq.u32 " ++ p ++ ", " ++ (if b then "1, 1;" else "0, 1;")) s1)
emitPtxE env (NotB e) s0 = let (a, s1) = emitPtxE env e s0; (p, s2) = mkP s1 in (p, emitP ("not.pred " ++ p ++ ", " ++ a ++ ";") s2)
emitPtxE env (BinB op a b) s0 = let (ea, s1) = emitPtxE env a s0; (eb, s2) = emitPtxE env b s1; (p, s3) = mkP s2 in (p, emitP ((case op of BAnd => "and.pred "; BOr => "or.pred "; BXor => "xor.pred ") ++ p ++ ", " ++ ea ++ ", " ++ eb ++ ";") s3)
emitPtxE env (CmpU32 op a b) s0 = let (ea, s1) = emitPtxE env a s0; (eb, s2) = emitPtxE env b s1; (p, s3) = mkP s2 in (p, emitP ("setp." ++ ptxCmp op ++ ".u32 " ++ p ++ ", " ++ ea ++ ", " ++ eb ++ ";") s3)
emitPtxE env (BinU32 op a b) s0 =
  let (ea, s1) = emitPtxE env a s0; (eb, s2) = emitPtxE env b s1
  in case op of
       U32Div => emitPtxDivRem "div.u32" ea eb s2; U32Rem => emitPtxDivRem "rem.u32" ea eb s2
       U32Shl => let (r, s3) = mkR s2; (m, s4) = mkR s3 in (r, emitP ("shl.b32 " ++ r ++ ", " ++ ea ++ ", " ++ m ++ ";") (emitP ("and.b32 " ++ m ++ ", " ++ eb ++ ", 31;") s4))
       U32Shr => let (r, s3) = mkR s2; (m, s4) = mkR s3 in (r, emitP ("shr.u32 " ++ r ++ ", " ++ ea ++ ", " ++ m ++ ";") (emitP ("and.b32 " ++ m ++ ", " ++ eb ++ ", 31;") s4))
       _      => let (r, s3) = mkR s2
                     mn = case op of U32Add => "add.u32 "; U32Sub => "sub.u32 "; U32Mul => "mul.lo.u32 "; U32MulHi => "mul.hi.u32 "; U32And => "and.b32 "; U32Or => "or.b32 "; _ => "xor.b32 "
                 in (r, emitP (mn ++ r ++ ", " ++ ea ++ ", " ++ eb ++ ";") s3)
emitPtxE env (MulU64 a b) s0 = let (ea, s1) = emitPtxE env a s0; (eb, s2) = emitPtxE env b s1; (r, s3) = mkRd s2 in (r, emitP ("mul.lo.u64 " ++ r ++ ", " ++ ea ++ ", " ++ eb ++ ";") s3)
emitPtxE env (ShrU64 a sh) s0 = let (ea, s1) = emitPtxE env a s0; (r, s2) = mkRd s1 in (r, emitP ("shr.u64 " ++ r ++ ", " ++ ea ++ ", " ++ show (finToNat sh) ++ ";") s2)
emitPtxE env (ZExt64 a) s0 = let (ea, s1) = emitPtxE env a s0; (r, s2) = mkRd s1 in (r, emitP ("cvt.u64.u32 " ++ r ++ ", " ++ ea ++ ";") s2)
emitPtxE env (Trunc32 a) s0 = let (ea, s1) = emitPtxE env a s0; (r, s2) = mkR s1 in (r, emitP ("cvt.u32.u64 " ++ r ++ ", " ++ ea ++ ";") s2)
emitPtxE env (BoolU32 b) s0 = let (eb, s1) = emitPtxE env b s0; (r, s2) = mkR s1 in (r, emitP ("selp.u32 " ++ r ++ ", 1, 0, " ++ eb ++ ";") s2)
emitPtxE {t} env (Select c a b) s0 =
  let (ec, s1) = emitPtxE env c s0; (ea, s2) = emitPtxE env a s1; (eb, s3) = emitPtxE env b s2
  in case t of
       DU32  => let (r, s4) = mkR  s3 in (r, emitP ("selp.u32 " ++ r ++ ", " ++ ea ++ ", " ++ eb ++ ", " ++ ec ++ ";") s4)
       DU64  => let (r, s4) = mkRd s3 in (r, emitP ("selp.u64 " ++ r ++ ", " ++ ea ++ ", " ++ eb ++ ", " ++ ec ++ ";") s4)
       DBool => let (p1, s4) = mkP s3; (p2, s5) = mkP s4; (nc, s6) = mkP s5; (r, s7) = mkP s6
                in (r, emitP ("or.pred " ++ r ++ ", " ++ p1 ++ ", " ++ p2 ++ ";") (emitP ("and.pred " ++ p2 ++ ", " ++ nc ++ ", " ++ eb ++ ";")
                      (emitP ("not.pred " ++ nc ++ ", " ++ ec ++ ";") (emitP ("and.pred " ++ p1 ++ ", " ++ ec ++ ", " ++ ea ++ ";") s7))))
emitPtxE env (LutU32 {k} tb i) s0 =
  let (ei, s1) = emitPtxE env i s0; (mi, s2) = mkR s1; (r0, s3) = mkR s2
  in emitPtxLut 1 (toList (tail tb)) mi r0 (emitP ("mov.u32 " ++ r0 ++ ", " ++ show (head tb) ++ ";") (emitP ("rem.u32 " ++ mi ++ ", " ++ ei ++ ", " ++ show (S k) ++ ";") s3))
emitPtxE env (Let e body) s0 = let (ee, s1) = emitPtxE env e s0 in emitPtxE (ee :: env) body s1
emitPtxE env (ForAll bd body) s0 =
  let lbl = show s0.nLbl; (acc, s1) = mkP ({ nLbl := S s0.nLbl } s0); (iv, s2) = mkR s1; (pd, s3) = mkP s2
      (eb, s5) = emitPtxE (iv :: env) body (emitP ("@" ++ pd ++ " bra L_FA_END_" ++ lbl ++ ";") (emitP ("setp.ge.u32 " ++ pd ++ ", " ++ iv ++ ", " ++ show bd ++ ";")
                 (emitP ("L_FA_HDR_" ++ lbl ++ ":") (emitP ("mov.u32 " ++ iv ++ ", 0;") (emitP ("setp.eq.u32 " ++ acc ++ ", 1, 1;") s3)))))
  in (acc, emitP ("L_FA_END_" ++ lbl ++ ":") (emitP ("bra L_FA_HDR_" ++ lbl ++ ";") (emitP ("add.u32 " ++ iv ++ ", " ++ iv ++ ", 1;")
          (emitP ("@!" ++ acc ++ " bra L_FA_END_" ++ lbl ++ ";") (emitP ("and.pred " ++ acc ++ ", " ++ acc ++ ", " ++ eb ++ ";") s5)))))

public export emitDecidePtx : (arch : String) -> DecideTheorem -> String
emitDecidePtx arch th =
  let domN = domainSize th.domain; kPts = ptsPerThreadFor domN; isaV = if isPrefixOf "sm_1" arch then "8.5" else "8.0"
      (okP, st1) = emitPtxE ["%r6"] th.pred (MkPtxSt 8 6 4 0 [])
  in fastUnlines $
       [ "// Generated by idris-llvm UOp.Decide -> PTX (" ++ arch ++ ", register-only)"
       , ".version " ++ isaV, ".target " ++ arch, ".address_size 64", ".visible .entry decide_" ++ th.name ++ "(.param .u64 p_first_fail) {"
       , "  .reg .pred %p<" ++ show st1.nP ++ ">; .reg .u32 %r<" ++ show st1.nR ++ ">; .reg .u64 %rd<" ++ show st1.nRd ++ ">;"
       , "  ld.param.u64 %rd0, [p_first_fail]; mov.u32 %r0, %ctaid.x; mov.u32 %r1, %ntid.x; mov.u32 %r2, %tid.x; mov.u32 %r3, %nctaid.x;"
       , "  mad.lo.u32 %r4, %r0, %r1, %r2; mul.lo.u32 %r5, %r3, %r1;"
       , "  cvt.u64.u32 %rd1, %r4; mul.lo.u64 %rd1, %rd1, " ++ show kPts ++ "; cvt.u64.u32 %rd2, %r5; mul.lo.u64 %rd2, %rd2, " ++ show kPts ++ ";"
       , "L_OUTER: setp.ge.u64 %p0, %rd1, " ++ show domN ++ "; @%p0 bra L_DONE; mov.u32 %r7, 0;"
       , "L_INNER: setp.ge.u32 %p1, %r7, " ++ show kPts ++ "; @%p1 bra L_NEXT_OUTER;"
       , "  cvt.u32.u64 %r6, %rd1; add.u32 %r6, %r6, %r7; setp.ge.u32 %p2, %r6, " ++ show domN ++ "; @%p2 bra L_DONE;" ] ++ reverse st1.insRev ++
       [ "  @" ++ okP ++ " bra L_CONT; atom.global.min.u32 %r0, [%rd0], %r6; ret;"
       , "L_CONT: add.u32 %r7, %r7, 1; bra L_INNER;", "L_NEXT_OUTER: add.u64 %rd1, %rd1, %rd2; bra L_OUTER;", "L_DONE: ret;", "}" ]

-- 7. Five Hardware-Agnostic Theorems (Zero Backend Names!)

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
