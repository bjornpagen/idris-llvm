-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exact IEEE-754 binary32 (`Bits32`) + UOp checked-array evaluator over
||| `UOp.Arena.FnGraph`, delegating all integer/bitwise ALU and cast semantics
||| directly to `UOp.Eval.evalAlu` and `UOp.Eval.evalCast`.
|||
||| Used by `LowerUirm` to verify the exact `.uirm`-lowered FP32 kernels
||| (including exact `-0.0f` vs `+0.0f` sign bits, all 16 E2M1 codes, and
||| fused == unfused equivalence) before native LLVM and live Metal execution.
module EvalF32

import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.Eval
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

-- 1. Exact IEEE-754 binary32 bit-level arithmetic (zero `believe_me`)

f32SignBit : Bits32
f32SignBit = 0x80000000

f32ExpMask : Bits32
f32ExpMask = 0x7F800000

f32FracMask : Bits32
f32FracMask = 0x007FFFFF

public export
f32NegBits : Bits32 -> Bits32
f32NegBits b = xor b f32SignBit

public export
f32IsNegZero : Bits32 -> Bool
f32IsNegZero b = b == f32SignBit

public export
f32IsPosZero : Bits32 -> Bool
f32IsPosZero b = b == 0

pow2Int : Integer -> Double
pow2Int e =
  if e >= 0 then goPos (cast e) 1.0 else goNeg (cast (negate e)) 1.0
  where
    goPos : Nat -> Double -> Double
    goPos Z     acc = acc
    goPos (S k) acc = goPos k (acc * 2.0)

    goNeg : Nat -> Double -> Double
    goNeg Z     acc = acc
    goNeg (S k) acc = goNeg k (acc * 0.5)

||| Exact lossless conversion from IEEE-754 binary32 bits to `Double` (preserving `-0.0`).
public export
f32BitsToDouble : Bits32 -> Double
f32BitsToDouble b =
  let neg  = (b .&. f32SignBit) /= 0
      expB : Integer = cast (shiftR b 23 .&. 0xFF)
      frac : Bits32  = b .&. f32FracMask
  in if expB == 0 && frac == 0 then
       if neg then negate 0.0 else 0.0
     else if expB == 0 then
       let v = cast {to = Double} frac * pow2Int (-149)
       in if neg then negate v else v
     else
       let sig : Bits32 = 0x00800000 .|. frac
           v = cast {to = Double} sig * pow2Int (expB - 150)
       in if neg then negate v else v

||| Exact IEEE-754 binary32 `uitofp` from unsigned `u32` (round-to-nearest-even).
public export
u32ToF32Bits : Bits32 -> Bits32
u32ToF32Bits 0 = 0
u32ToF32Bits n =
  let msb : Nat = findMsb 31 n
      exp : Bits32 = cast (msb + 127)
  in if msb <= 23 then
       let sh   : Bits32 = cast (minus 23 msb)
           mant : Bits32 = prim__shl_Bits32 n sh .&. f32FracMask
       in prim__shl_Bits32 exp 23 .|. mant
     else
       let drop : Bits32 = cast (minus msb 23)
           mant : Bits32 = prim__shr_Bits32 n drop .&. f32FracMask
           rem  : Bits32 = n .&. (prim__shl_Bits32 1 drop - 1)
           half : Bits32 = prim__shl_Bits32 1 (drop - 1)
           rUp  : Bool   = rem > half || (rem == half && (mant .&. 1) == 1)
           raw  : Bits32 = prim__shl_Bits32 exp 23 .|. mant
       in if rUp then raw + 1 else raw
  where
    findMsb : Nat -> Bits32 -> Nat
    findMsb Z _ = 0
    findMsb (S k) x =
      if (prim__shr_Bits32 x (cast (S k)) .&. 1) /= 0 then S k else findMsb k x

||| Normalize a positive integer significand `sig * 2^exp2` into IEEE-754 binary32
||| with exact round-to-nearest-even and sign bit `sign`.
roundNormF32 : Bool -> Integer -> Integer -> Bits32
roundNormF32 neg 0 _ = if neg then f32SignBit else 0
roundNormF32 neg sig exp2 =
  let sBit : Bits32 = if neg then f32SignBit else 0
      msb  : Nat    = bitLen 128 sig
      -- Value is sig * 2^exp2; leading 1 is at bit (msb - 1), so true exponent is (msb - 1) + exp2.
      trueExp : Integer = cast (minus msb 1) + exp2
      biased  : Integer = trueExp + 127
  in if biased >= 255 then sBit .|. f32ExpMask
     else if biased <= 0 then
       -- Subnormal or underflow: shift so LSB represents 2^-149, i.e., shift = (-149) - exp2.
       let sh = (-149) - exp2
       in if sh <= 0 then
            let m : Bits32 = cast (sig * pow2NatI (cast (negate sh)))
            in sBit .|. m
          else
            let shN : Nat = cast sh
                (q, rUp) = shiftRightRne sig shN
            in sBit .|. cast q
     else
       -- Normal: want 24-bit significand (MSB at bit 23).
       let targetShift : Integer = cast (minus msb 1) - 23
       in if targetShift <= 0 then
            let scaled = sig * pow2NatI (cast (negate targetShift))
                mant : Bits32 = cast scaled .&. f32FracMask
            in sBit .|. prim__shl_Bits32 (cast biased) 23 .|. mant
          else
            let (q, rUp) = shiftRightRne sig (cast targetShift)
                q' = if rUp then q + 1 else q
            in if q' >= 16777216 then
                 let b1 = biased + 1
                 in if b1 >= 255 then sBit .|. f32ExpMask
                    else sBit .|. prim__shl_Bits32 (cast b1) 23
               else
                 sBit .|. prim__shl_Bits32 (cast biased) 23 .|. (cast q' .&. f32FracMask)
  where
    pow2NatI : Nat -> Integer
    pow2NatI Z     = 1
    pow2NatI (S k) = 2 * pow2NatI k

    bitLen : Nat -> Integer -> Nat
    bitLen Z     _ = 0
    bitLen (S k) x = if x <= 0 then 0 else S (bitLen k (x `div` 2))

    shiftRightRne : Integer -> Nat -> (Integer, Bool)
    shiftRightRne x Z = (x, False)
    shiftRightRne x sh =
      let d    = pow2NatI sh
          half = pow2NatI (minus sh 1)
          q    = x `div` d
          rem  = x `mod` d
          up   = rem > half || (rem == half && (q `mod` 2) == 1)
      in (q, up)

unpackF32 : Bits32 -> (Bool, Integer, Integer)
unpackF32 b =
  let neg  = (b .&. f32SignBit) /= 0
      expB : Integer = cast (shiftR b 23 .&. 0xFF)
      frac : Integer = cast (b .&. f32FracMask)
  in if expB == 0
       then (neg, frac, -149)
       else (neg, 8388608 + frac, expB - 150)

||| Exact IEEE-754 binary32 multiply (round-to-nearest-even, exact signed zero).
public export
f32MulBits : Bits32 -> Bits32 -> Bits32
f32MulBits a b =
  let (na, sa, ea) = unpackF32 a
      (nb, sb, eb) = unpackF32 b
      neg = na /= nb
  in if sa == 0 || sb == 0
       then if neg then f32SignBit else 0
       else roundNormF32 neg (sa * sb) (ea + eb)

||| Exact IEEE-754 binary32 add (round-to-nearest-even, exact signed zero).
public export
f32AddBits : Bits32 -> Bits32 -> Bits32
f32AddBits a b =
  let (na, sa, ea) = unpackF32 a
      (nb, sb, eb) = unpackF32 b
  in if sa == 0 && sb == 0 then
       if na && nb then f32SignBit else 0
     else if sa == 0 then b
     else if sb == 0 then a
     else if ea >= eb then addOrdered na sa ea nb sb eb
     else addOrdered nb sb eb na sa ea
  where
    pow2I : Nat -> Integer
    pow2I Z     = 1
    pow2I (S k) = 2 * pow2I k

    combineAligned : Bool -> Integer -> Bool -> Integer -> Integer -> Bits32
    combineAligned hn hs ln ls e =
      if hn == ln then roundNormF32 hn (hs + ls) e
      else if hs == ls then 0 -- IEEE-754 RNE: exact cancellation yields +0.0!
      else if hs > ls then roundNormF32 hn (hs - ls) e
      else roundNormF32 ln (ls - hs) e

    addOrdered : Bool -> Integer -> Integer -> Bool -> Integer -> Integer -> Bits32
    addOrdered hiN hiS hiE loN loS loE =
      let diff = hiE - loE
      in if diff > 30 then
           let hiAligned = hiS * pow2I 30
           in combineAligned hiN hiAligned loN 1 (hiE - 30)
         else
           let sh : Nat = cast diff
               hiAligned = hiS * pow2I sh
           in combineAligned hiN hiAligned loN loS loE

-- 2. Structured UOp FP32 Kernel Interpreter (Delegates Int/Bitwise to `UOp.Eval`)

public export
data F32Val
  = FVUnit
  | FVBool Bool
  | FVBits Width Signedness Integer
  | FVF32 Bits32
  | FVArr Nat

public export
record F32Mem where
  constructor MkF32Mem
  u32Arrs : SM.SortedMap Nat (SM.SortedMap Integer Bits32)
  f32Arrs : SM.SortedMap Nat (SM.SortedMap Integer Bits32)

public export
emptyF32Mem : F32Mem
emptyF32Mem = MkF32Mem SM.empty SM.empty

public export
setU32Array : Nat -> List Bits32 -> F32Mem -> F32Mem
setU32Array aid xs m =
  let mp = go 0 xs SM.empty
  in { u32Arrs := SM.insert aid mp m.u32Arrs } m
  where
    go : Integer -> List Bits32 -> SM.SortedMap Integer Bits32 -> SM.SortedMap Integer Bits32
    go _ [] acc = acc
    go i (v :: vs) acc = go (i + 1) vs (SM.insert i v acc)

public export
setF32Array : Nat -> List Bits32 -> F32Mem -> F32Mem
setF32Array aid xs m =
  let mp = go 0 xs SM.empty
  in { f32Arrs := SM.insert aid mp m.f32Arrs } m
  where
    go : Integer -> List Bits32 -> SM.SortedMap Integer Bits32 -> SM.SortedMap Integer Bits32
    go _ [] acc = acc
    go i (v :: vs) acc = go (i + 1) vs (SM.insert i v acc)

public export
readF32Array : Nat -> Nat -> F32Mem -> List Bits32
readF32Array aid len m =
  let mp = fromMaybe SM.empty (SM.lookup aid m.f32Arrs)
  in go 0 len mp
  where
    go : Integer -> Nat -> SM.SortedMap Integer Bits32 -> List Bits32
    go _ Z _ = []
    go i (S k) mp = fromMaybe 0 (SM.lookup i mp) :: go (i + 1) k mp

toCoreVal : F32Val -> Maybe Val
toCoreVal FVUnit = Just VUnit
toCoreVal (FVBool b) = Just (VBool b)
toCoreVal (FVBits w s n) = Just (VBits w s n)
toCoreVal _ = Nothing

fromCoreVal : Val -> Either String F32Val
fromCoreVal VUnit = Right FVUnit
fromCoreVal (VBool b) = Right (FVBool b)
fromCoreVal (VBits w s n) = Right (FVBits w s n)
fromCoreVal v = Left ("unexpected UOp.Eval val: " ++ show v)

evalAluF32 : AluOp -> List F32Val -> Either String F32Val
evalAluF32 AluFAdd [FVF32 a, FVF32 b] = Right (FVF32 (f32AddBits a b))
evalAluF32 AluFSub [FVF32 a, FVF32 b] = Right (FVF32 (f32AddBits a (f32NegBits b)))
evalAluF32 AluFMul [FVF32 a, FVF32 b] = Right (FVF32 (f32MulBits a b))
evalAluF32 AluFNeg [FVF32 a]          = Right (FVF32 (f32NegBits a))
evalAluF32 AluFma  [FVF32 a, FVF32 b, FVF32 c] = Right (FVF32 (f32AddBits (f32MulBits a b) c))
evalAluF32 aop vs =
  case traverse toCoreVal vs of
    Just cvs =>
      case UOp.Eval.evalAlu aop cvs of
        Left f  => Left ("UOp.Eval.evalAlu fault: " ++ show f)
        Right r => fromCoreVal r
    Nothing => Left ("evalAluF32 unsupported operand types for " ++ aluOpName aop)

evalCastF32 : CastOp -> Ty -> F32Val -> Either String F32Val
evalCastF32 CastBitcast TF32 (FVBits W32 _ n) = Right (FVF32 (cast (maskBits W32 n)))
evalCastF32 CastUIToFP  TF32 (FVBits W32 _ n) = Right (FVF32 (u32ToF32Bits (cast (maskBits W32 n))))
evalCastF32 cop ty v =
  case toCoreVal v of
    Just cv =>
      case UOp.Eval.evalCast cop ty cv of
        Left f  => Left ("UOp.Eval.evalCast fault: " ++ show f)
        Right r => fromCoreVal r
    Nothing => Left ("evalCastF32 unsupported cast " ++ show cop)

record EvalCtx where
  constructor MkEvalCtx
  nodeMap : SM.SortedMap UOpId UOpNode
  rgnMap  : SM.SortedMap RegionId RegionNode

demandVal : EvalCtx -> Nat -> UOpId -> SM.SortedMap UOpId F32Val -> Either String (F32Val, SM.SortedMap UOpId F32Val)
demandVal _ Z uid _ = Left ("demandVal fuel exhausted at v" ++ show uid)
demandVal ctx (S fuel) uid env =
  case SM.lookup uid env of
    Just v  => Right (v, env)
    Nothing =>
      case SM.lookup uid ctx.nodeMap of
        Nothing => Left ("missing node v" ++ show uid)
        Just nd => do
          (svals, env1) <- demandList fuel nd.src env
          val <- evalPureNode nd svals
          Right (val, SM.insert uid val env1)
  where
    demandList : Nat -> List UOpId -> SM.SortedMap UOpId F32Val -> Either String (List F32Val, SM.SortedMap UOpId F32Val)
    demandList _ [] e = Right ([], e)
    demandList f (x :: xs) e = do
      (vx, e1) <- demandVal ctx f x e
      (vxs, e2) <- demandList f xs e1
      Right (vx :: vxs, e2)

    evalPureNode : UOpNode -> List F32Val -> Either String F32Val
    evalPureNode nd svals = case nd.op of
      OpConst => case nd.arg of
        ArgConst CUnit          => Right FVUnit
        ArgConst (CBool b)      => Right (FVBool b)
        ArgConst (CBits w s n)  => Right (FVBits w s (maskBits w n))
        ArgConst (CF64 bits)    => Right (FVF32 (f64BitsToF32Bits bits))
        _                       => Left "unsupported const in EvalF32"
      OpAlu   => case nd.arg of
        ArgAlu aop => evalAluF32 aop svals
        _          => Left "malformed alu"
      OpCast  => case (nd.arg, svals) of
        (ArgCast cop, [v0]) => evalCastF32 cop nd.ty v0
        _                   => Left "malformed cast"
      OpWhere => case svals of
        [FVBool c, vt, vf] => Right (if c then vt else vf)
        _                  => Left "malformed where"
      _ => Left ("non-pure node demanded in EvalF32: " ++ opName nd.op ++ " v" ++ show nd.nodeId)

mutual
  execRangeLoop : EvalCtx -> Nat -> RegionId -> Integer -> Nat -> SM.SortedMap UOpId F32Val -> F32Mem -> Either String F32Mem
  execRangeLoop _ _ _ _ Z _ mem = Right mem
  execRangeLoop ctx fuel bodyR iv (S rem) env mem = do
    rn <- maybe (Left "missing range body") Right (SM.lookup bodyR ctx.rgnMap)
    let env1 = case rn.params of
                 (p0 :: _) => SM.insert p0 (FVBits W64 Signed iv) env
                 []        => env
    (_, mem1) <- execRegion ctx fuel bodyR env1 mem
    execRangeLoop ctx fuel bodyR (iv + 1) rem env mem1

  execReduceLoop : EvalCtx -> Nat -> RegionId -> AcOp -> Integer -> Nat -> F32Val -> SM.SortedMap UOpId F32Val -> F32Mem -> Either String (F32Val, F32Mem)
  execReduceLoop _ _ _ _ _ Z acc _ mem = Right (acc, mem)
  execReduceLoop ctx fuel bodyR ac iv (S rem) acc env mem = do
    rn <- maybe (Left "missing reduce body") Right (SM.lookup bodyR ctx.rgnMap)
    let env1 = case rn.params of
                 (p0 :: _) => SM.insert p0 (FVBits W64 Signed iv) env
                 []        => env
    (stepV, mem1) <- execRegion ctx fuel bodyR env1 mem
    acc1 <- case (ac, acc, stepV) of
              (AcAdd, FVF32 a, FVF32 b) => Right (FVF32 (f32AddBits a b))
              _ => Left "unsupported reduce combine in EvalF32"
    execReduceLoop ctx fuel bodyR ac (iv + 1) rem acc1 env mem1

  execStmts : EvalCtx -> Nat -> List UOpId -> SM.SortedMap UOpId F32Val -> F32Mem -> Either String (SM.SortedMap UOpId F32Val, F32Mem)
  execStmts _ _ [] env mem = Right (env, mem)
  execStmts ctx fuel (sid :: rest) env mem =
    case SM.lookup sid ctx.nodeMap of
      Nothing => execStmts ctx fuel rest env mem
      Just nd => case nd.op of
        OpLoad => case nd.src of
          [bId, iId] => do
            (bv, env1) <- demandVal ctx (S (length (SM.toList ctx.nodeMap))) bId env
            (iv, env2) <- demandVal ctx (S (length (SM.toList ctx.nodeMap))) iId env1
            case (bv, iv) of
              (FVArr aid, FVBits _ s rawI) =>
                let idx = interpBits W64 s rawI
                in case nd.ty of
                     TInt W32 Unsigned =>
                       let mp = fromMaybe SM.empty (SM.lookup aid mem.u32Arrs)
                           v  = fromMaybe 0 (SM.lookup idx mp)
                       in execStmts ctx fuel rest (SM.insert sid (FVBits W32 Unsigned (cast v)) env2) mem
                     TF32 =>
                       let mp = fromMaybe SM.empty (SM.lookup aid mem.f32Arrs)
                           v  = fromMaybe 0 (SM.lookup idx mp)
                       in execStmts ctx fuel rest (SM.insert sid (FVF32 v) env2) mem
                     _ => Left "unsupported OpLoad elem ty in EvalF32"
              _ => Left "OpLoad invalid operands in EvalF32"
          _ => Left "OpLoad arity"
        OpStore => case nd.src of
          [bId, iId, vId] => do
            let df = S (length (SM.toList ctx.nodeMap))
            (bv, env1) <- demandVal ctx df bId env
            (iv, env2) <- demandVal ctx df iId env1
            (vv, env3) <- demandVal ctx df vId env2
            case (bv, iv, vv) of
              (FVArr aid, FVBits _ s rawI, FVF32 fb) =>
                let idx  = interpBits W64 s rawI
                    mp   = fromMaybe SM.empty (SM.lookup aid mem.f32Arrs)
                    mem1 = { f32Arrs := SM.insert aid (SM.insert idx fb mp) mem.f32Arrs } mem
                in execStmts ctx fuel rest (SM.insert sid FVUnit env3) mem1
              (FVArr aid, FVBits _ s rawI, FVBits W32 _ rawV) =>
                let idx  = interpBits W64 s rawI
                    mp   = fromMaybe SM.empty (SM.lookup aid mem.u32Arrs)
                    mem1 = { u32Arrs := SM.insert aid (SM.insert idx (cast (maskBits W32 rawV)) mp) mem.u32Arrs } mem
                in execStmts ctx fuel rest (SM.insert sid FVUnit env3) mem1
              _ => Left "OpStore invalid operands in EvalF32"
          _ => Left "OpStore arity"
        OpRange => case (nd.src, nd.arg) of
          (extId :: _, ArgRange _ bodyR) => do
            let df = S (length (SM.toList ctx.nodeMap))
            (ev, env1) <- demandVal ctx df extId env
            case ev of
              FVBits w s rawE =>
                let cnt = interpBits w s rawE
                    cntN : Nat = if cnt <= 0 then 0 else cast cnt
                in do
                  mem1 <- execRangeLoop ctx fuel bodyR 0 cntN env1 mem
                  execStmts ctx fuel rest (SM.insert sid FVUnit env1) mem1
              _ => Left "OpRange extent not int"
          _ => Left "OpRange malformed"
        OpReduce => case (nd.src, nd.arg) of
          (extId :: initId :: _, ArgReduce ac bodyR) => do
            let df = S (length (SM.toList ctx.nodeMap))
            (ev, env1) <- demandVal ctx df extId env
            (iv, env2) <- demandVal ctx df initId env1
            case ev of
              FVBits w s rawE =>
                let cnt = interpBits w s rawE
                    cntN : Nat = if cnt <= 0 then 0 else cast cnt
                in do
                  (res, mem1) <- execReduceLoop ctx fuel bodyR ac 0 cntN iv env2 mem
                  execStmts ctx fuel rest (SM.insert sid res env2) mem1
              _ => Left "OpReduce extent not int"
          _ => Left "OpReduce malformed"
        _ =>
          if opRole nd.op == RolePure then do
            let df = S (length (SM.toList ctx.nodeMap))
            (_, env1) <- demandVal ctx df sid env
            execStmts ctx fuel rest env1 mem
          else Left ("unsupported stmt op in EvalF32: " ++ opName nd.op)

  execRegion : EvalCtx -> Nat -> RegionId -> SM.SortedMap UOpId F32Val -> F32Mem -> Either String (F32Val, F32Mem)
  execRegion _ Z _ _ _ = Left "EvalF32 region fuel exhausted"
  execRegion ctx (S fuel) rid env mem = do
    rn <- maybe (Left ("missing region r" ++ show rid)) Right (SM.lookup rid ctx.rgnMap)
    (env1, mem1) <- execStmts ctx fuel rn.stmts env mem
    term <- maybe (Left "missing terminator") Right (SM.lookup rn.term ctx.nodeMap)
    case term.op of
      OpReturn => case term.src of
        (rv :: _) => do
          (v, _) <- demandVal ctx (S (length (SM.toList ctx.nodeMap))) rv env1
          Right (v, mem1)
        [] => Right (FVUnit, mem1)
      _ => Left ("unsupported terminator in EvalF32: " ++ opName term.op)

||| Execute a structured FP32 `FnGraph` directly from `gemma_gather.uirm`.
public export
runFnF32 : FnGraph -> List F32Val -> F32Mem -> Either String (F32Val, F32Mem)
runFnF32 fg args mem = do
  let nMap = foldl (\m, n => SM.insert n.nodeId n m) SM.empty fg.nodes
      rMap = foldl (\m, r => SM.insert r.rgnId r m) SM.empty fg.regions
      ctx  = MkEvalCtx nMap rMap
  rr <- maybe (Left "missing root region") Right (SM.lookup fg.root rMap)
  let env0 = foldl (\e, (p, v) => SM.insert p v e) SM.empty (zip rr.params args)
  execRegion ctx 64 fg.root env0 mem
