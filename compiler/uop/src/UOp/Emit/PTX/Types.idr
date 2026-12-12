-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| NVIDIA PTX ISA 8.0 (`sm_86`, RTX 3090) register bank (zero `.local` spills),
||| closed parsed scalar/parameter/launch types, canonical sub-word and f16/bf16
||| invariants, checked memory addressing, and 32-lane warp butterfly helpers.
module UOp.Emit.PTX.Types

import Data.Bits
import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.Op
import UOp.Schedule.Spec
import UOp.Types

%default total

-- 1. PTX Register Classes and Closed Parsed Type Descriptors

public export
data PtxRegClass = RC_Pred | RC_S32 | RC_S64 | RC_F32 | RC_F64 | RC_B32 | RC_B16

public export
Eq PtxRegClass where
  RC_Pred == RC_Pred = True
  RC_S32  == RC_S32  = True
  RC_S64  == RC_S64  = True
  RC_F32  == RC_F32  = True
  RC_F64  == RC_F64  = True
  RC_B32  == RC_B32  = True
  RC_B16  == RC_B16  = True
  _       == _       = False

||| Floating-point scalar formats supported directly by PTX ISA 8.0 on `sm_86`.
||| `PF16` and `PBF16` live in `RC_F32` registers rounded to exact f16/bf16 values
||| and convert to/from `.b16` at memory/bitcast boundaries.
public export
data PtxFloatTy = PF16 | PBF16 | PF32 | PF64

public export
Eq PtxFloatTy where
  PF16  == PF16  = True
  PBF16 == PBF16 = True
  PF32  == PF32  = True
  PF64  == PF64  = True
  _     == _     = False

public export
ptxFloatRank : PtxFloatTy -> Nat
ptxFloatRank PF16  = 1
ptxFloatRank PBF16 = 1
ptxFloatRank PF32  = 2
ptxFloatRank PF64  = 3

public export
Show PtxFloatTy where
  show PF16  = "f16"
  show PBF16 = "bf16"
  show PF32  = "f32"
  show PF64  = "f64"

||| Closed set of scalar value types representable in scalar PTX registers.
||| Sub-32-bit integers (`W8`, `W16`) live in 32-bit `.b32` registers canonically
||| sign-extended (`Signed`) or zero-extended (`Unsigned`).
public export
data PtxScalarTy
  = PSBool
  | PSInt Width Signedness
  | PSFloat PtxFloatTy

public export
Eq PtxScalarTy where
  PSBool      == PSBool      = True
  PSInt w1 s1 == PSInt w2 s2 = w1 == w2 && s1 == s2
  PSFloat f1  == PSFloat f2  = f1 == f2
  _           == _           = False

public export
ptxScalarDtypeName : PtxScalarTy -> String
ptxScalarDtypeName PSBool                = "bool"
ptxScalarDtypeName (PSInt W8  Signed)    = "i8"
ptxScalarDtypeName (PSInt W8  Unsigned)  = "u8"
ptxScalarDtypeName (PSInt W16 Signed)    = "i16"
ptxScalarDtypeName (PSInt W16 Unsigned)  = "u16"
ptxScalarDtypeName (PSInt W32 Signed)    = "i32"
ptxScalarDtypeName (PSInt W32 Unsigned)  = "u32"
ptxScalarDtypeName (PSInt W64 Signed)    = "i64"
ptxScalarDtypeName (PSInt W64 Unsigned)  = "u64"
ptxScalarDtypeName (PSFloat ft)          = show ft

public export
Show PtxScalarTy where
  show = ptxScalarDtypeName

||| Closed set of kernel entry parameter types (scalar or 64-bit device pointer).
public export
data PtxParamTy
  = PParamScalar PtxScalarTy
  | PParamPtr PtxScalarTy

public export
Eq PtxParamTy where
  PParamScalar a == PParamScalar b = a == b
  PParamPtr a    == PParamPtr b    = a == b
  _              == _              = False

public export
parsePtxScalarTy : Ty -> Either String PtxScalarTy
parsePtxScalarTy TBool      = Right PSBool
parsePtxScalarTy (TInt w s) = Right (PSInt w s)
parsePtxScalarTy TF16       = Right (PSFloat PF16)
parsePtxScalarTy TBF16      = Right (PSFloat PBF16)
parsePtxScalarTy TF32       = Right (PSFloat PF32)
parsePtxScalarTy TF64       = Right (PSFloat PF64)
parsePtxScalarTy t          = Left ("unsupported PTX scalar type: " ++ show t)

public export
parsePtxParamTy : Ty -> Either String PtxParamTy
parsePtxParamTy (TArray _ el)  = map PParamPtr (parsePtxScalarTy el)
parsePtxParamTy (TLArray _ el) = map PParamPtr (parsePtxScalarTy el)
parsePtxParamTy t              = map PParamScalar (parsePtxScalarTy t)

public export
ptxScalarRegClass : PtxScalarTy -> PtxRegClass
ptxScalarRegClass PSBool          = RC_Pred
ptxScalarRegClass (PSInt W64 _)   = RC_S64
ptxScalarRegClass (PSInt _ _)     = RC_S32
ptxScalarRegClass (PSFloat PF64)  = RC_F64
ptxScalarRegClass (PSFloat _)     = RC_F32

public export
ptxScalarMemTy : PtxScalarTy -> String
ptxScalarMemTy PSBool                 = ".u8"
ptxScalarMemTy (PSInt W8  Unsigned)   = ".u8"
ptxScalarMemTy (PSInt W8  Signed)     = ".s8"
ptxScalarMemTy (PSInt W16 Unsigned)   = ".u16"
ptxScalarMemTy (PSInt W16 Signed)     = ".s16"
ptxScalarMemTy (PSInt W32 Unsigned)   = ".u32"
ptxScalarMemTy (PSInt W32 Signed)     = ".s32"
ptxScalarMemTy (PSInt W64 Unsigned)   = ".u64"
ptxScalarMemTy (PSInt W64 Signed)     = ".s64"
ptxScalarMemTy (PSFloat PF16)         = ".b16"
ptxScalarMemTy (PSFloat PBF16)        = ".b16"
ptxScalarMemTy (PSFloat PF32)         = ".f32"
ptxScalarMemTy (PSFloat PF64)         = ".f64"

public export
ptxIntSuffix : Width -> Signedness -> String
ptxIntSuffix W64 Signed   = ".s64"
ptxIntSuffix W64 Unsigned = ".u64"
ptxIntSuffix _   Signed   = ".s32"
ptxIntSuffix _   Unsigned = ".u32"

public export
ptxBitSuffix : Width -> String
ptxBitSuffix W64 = ".b64"
ptxBitSuffix _   = ".b32"

public export
ptxScalarArithTy : PtxScalarTy -> String
ptxScalarArithTy PSBool         = ".pred"
ptxScalarArithTy (PSInt w s)    = ptxIntSuffix w s
ptxScalarArithTy (PSFloat PF64) = ".f64"
ptxScalarArithTy (PSFloat _)    = ".f32"

public export
ptxScalarMoveTy : PtxScalarTy -> String
ptxScalarMoveTy PSBool         = ".pred"
ptxScalarMoveTy (PSInt W64 _)  = ".b64"
ptxScalarMoveTy (PSInt _ _)    = ".b32"
ptxScalarMoveTy (PSFloat PF64) = ".f64"
ptxScalarMoveTy (PSFloat _)    = ".f32"

public export
ptxScalarShift : PtxScalarTy -> Nat
ptxScalarShift PSBool          = 0
ptxScalarShift (PSInt W8  _)   = 0
ptxScalarShift (PSInt W16 _)   = 1
ptxScalarShift (PSInt W32 _)   = 2
ptxScalarShift (PSInt W64 _)   = 3
ptxScalarShift (PSFloat PF16)  = 1
ptxScalarShift (PSFloat PBF16) = 1
ptxScalarShift (PSFloat PF32)  = 2
ptxScalarShift (PSFloat PF64)  = 3

public export
ptxScalarBytes : PtxScalarTy -> Nat
ptxScalarBytes PSBool          = 1
ptxScalarBytes (PSInt W8  _)   = 1
ptxScalarBytes (PSInt W16 _)   = 2
ptxScalarBytes (PSInt W32 _)   = 4
ptxScalarBytes (PSInt W64 _)   = 8
ptxScalarBytes (PSFloat PF16)  = 2
ptxScalarBytes (PSFloat PBF16) = 2
ptxScalarBytes (PSFloat PF32)  = 4
ptxScalarBytes (PSFloat PF64)  = 8

public export
ptxParamMemTy : PtxParamTy -> String
ptxParamMemTy (PParamScalar s) = ptxScalarMemTy s
ptxParamMemTy (PParamPtr _)    = ".u64"

||| Format an integer constant in canonical range for PTX, using hex for
||| `INT64_MIN` so `ptxas` never sees an unsigned-overflow decimal literal.
public export
ptxIntLit : Width -> Signedness -> Integer -> String
ptxIntLit w s raw =
  let v = interpBits w s raw
  in if w == W64 && s == Signed && v == (-9223372036854775808)
       then "0x8000000000000000"
       else show v

public export
ptxIntMoveOpc : Width -> Signedness -> Integer -> String
ptxIntMoveOpc W64 Signed raw =
  if interpBits W64 Signed raw == (-9223372036854775808) then "mov.b64" else "mov.s64"
ptxIntMoveOpc w s _ = "mov" ++ ptxIntSuffix w s

public export
ptxIntEqOpc : Width -> Signedness -> Integer -> String
ptxIntEqOpc W64 Signed raw =
  if interpBits W64 Signed raw == (-9223372036854775808) then "setp.eq.b64" else "setp.eq.s64"
ptxIntEqOpc w s _ = "setp.eq" ++ ptxIntSuffix w s

||| Algebraic reduction identity literal for `ac` and `sc`.
||| For floating-point `AcAdd`, `-0.0` is the true IEEE-754 RN identity
||| (`(-0.0) + (-0.0) = -0.0` and `(+0.0) + (-0.0) = +0.0`), so empty or
||| identity-padded lanes never corrupt signed zero.
||| For 32/64-bit integer bit-typed moves (`.b32`/`.b64`), hex encodings avoid
||| `ptxas` signed-decimal boundary ambiguities.
public export
ptxIdentityLit : AcOp -> PtxScalarTy -> String
ptxIdentityLit ac (PSFloat ft) =
  let bits : Bits64 = case ac of
                        AcMul => 0x3FF0000000000000
                        AcMin => f64PosInfBits
                        AcMax => f64NegInfBits
                        _     => f64NegZeroBits
  in if ft == PF64 then hexF64Bits bits else hexF32FromF64Bits bits
ptxIdentityLit ac (PSInt w s) =
  case ac of
    AcMul => "1"
    AcAnd => case (w, s) of
               (W64, _)        => "0xffffffffffffffff"
               (W32, _)        => "0xffffffff"
               (_,   Signed)   => "0xffffffff"
               (_,   Unsigned) => show (widthMod w - 1)
    AcMin => case (w, s) of
               (W64, Unsigned) => "0xffffffffffffffff"
               (W32, Unsigned) => "0xffffffff"
               (_,   Signed)   => show (widthSignBit w - 1)
               (_,   Unsigned) => show (widthMod w - 1)
    AcMax => case (w, s) of
               (W64, Signed)   => "0x8000000000000000"
               (W32, Signed)   => "0x80000000"
               (_,   Signed)   => ptxIntLit w Signed (negate (widthSignBit w))
               (_,   Unsigned) => "0"
    _     => "0"
ptxIdentityLit AcAnd PSBool = "1"
ptxIdentityLit _     PSBool = "0"

-- 2. Pure Virtual Register Bank (Zero `.local` Declarations)

public export
record PtxRegBank where
  constructor MkPtxRegBank
  nPred : Nat
  nS32  : Nat
  nS64  : Nat
  nF32  : Nat
  nF64  : Nat
  nB32  : Nat
  nB16  : Nat

public export
emptyRegBank : PtxRegBank
emptyRegBank = MkPtxRegBank 0 0 0 0 0 0 0

public export
allocReg : PtxRegClass -> PtxRegBank -> (String, PtxRegBank)
allocReg RC_Pred b = ("%p"  ++ show b.nPred, { nPred := S b.nPred } b)
allocReg RC_S32  b = ("%r"  ++ show b.nS32,  { nS32  := S b.nS32  } b)
allocReg RC_S64  b = ("%rd" ++ show b.nS64,  { nS64  := S b.nS64  } b)
allocReg RC_F32  b = ("%f"  ++ show b.nF32,  { nF32  := S b.nF32  } b)
allocReg RC_F64  b = ("%fd" ++ show b.nF64,  { nF64  := S b.nF64  } b)
allocReg RC_B32  b = ("%b"  ++ show b.nB32,  { nB32  := S b.nB32  } b)
allocReg RC_B16  b = ("%h"  ++ show b.nB16,  { nB16  := S b.nB16  } b)

||| Emit PTX `.reg` declarations. General 32/64-bit integer/address banks use
||| `.b32`/`.b64` so they satisfy PTX ISA 8.0 relaxed type-checking across
||| signed, unsigned, bit-size, and bitcast instructions without mismatches.
public export
regBankDecls : PtxRegBank -> String
regBankDecls b =
  fastConcat $ mapMaybe fmt
    [ (b.nPred, "  .reg .pred %p<")
    , (b.nS32,  "  .reg .b32  %r<")
    , (b.nS64,  "  .reg .b64  %rd<")
    , (b.nF32,  "  .reg .f32  %f<")
    , (b.nF64,  "  .reg .f64  %fd<")
    , (b.nB32,  "  .reg .b32  %b<")
    , (b.nB16,  "  .reg .b16  %h<")
    ]
  where
    fmt : (Nat, String) -> Maybe String
    fmt (Z, _)   = Nothing
    fmt (n, pfx) = Just (pfx ++ show n ++ ">;\n")

-- 3. Authoritative `sm_86` Ampere Hardware Limits, FP Contracts, & Checked Launch/Binding Types

||| Explicit hardware resource ceilings for NVIDIA Ampere `sm_86`
||| (Compute Capability 8.6 / RTX 3090, per NVIDIA Ampere Tuning Guide).
public export
record Sm86Limits where
  constructor MkSm86Limits
  archName              : String
  ptxVersion            : String
  warpSize              : Nat
  maxGridX              : Nat
  maxGridYZ             : Nat
  maxBlockXY            : Nat
  maxBlockZ             : Nat
  maxThreadsPerBlock    : Nat
  maxThreadsPerSm       : Nat
  maxWarpsPerSm         : Nat
  regsPerSm             : Nat
  maxRegsPerThread      : Nat
  maxStaticSharedBytes  : Nat
  maxDynamicSharedBytes : Nat
  sharedAlignBytes      : Nat

public export
sm86Limits : Sm86Limits
sm86Limits = MkSm86Limits
  "sm_86"
  "8.0"
  32          -- warp size
  2147483647  -- max grid.x (2^31 - 1)
  65535       -- max grid.y / grid.z
  1024        -- max block.x / block.y
  64          -- max block.z
  1024        -- max threads per block
  1536        -- max resident threads per SM on GA102 sm_86
  48          -- max resident warps per SM (48 * 32 = 1536)
  65536       -- 32-bit registers per SM
  255         -- max 32-bit registers per thread
  49152       -- 48 KiB static `.shared` limit without dynamic opt-in
  101376      -- 99 KiB max per-block shared memory with dynamic opt-in
  16          -- 16-byte shared-memory alignment (vec4 / cp.async.cg)

||| Erased compile-time consistency proof over `sm86Limits` (zero runtime cost).
public export
0 sm86LimitsConsistent :
  ( UOp.Emit.PTX.Types.sm86Limits.maxWarpsPerSm * UOp.Emit.PTX.Types.sm86Limits.warpSize
      = UOp.Emit.PTX.Types.sm86Limits.maxThreadsPerSm
  , (UOp.Emit.PTX.Types.sm86Limits.maxThreadsPerBlock <= UOp.Emit.PTX.Types.sm86Limits.maxThreadsPerSm) = True
  , (UOp.Emit.PTX.Types.sm86Limits.maxStaticSharedBytes <= UOp.Emit.PTX.Types.sm86Limits.maxDynamicSharedBytes) = True
  , (UOp.Emit.PTX.Types.sm86Limits.maxRegsPerThread * UOp.Emit.PTX.Types.sm86Limits.warpSize
      <= UOp.Emit.PTX.Types.sm86Limits.regsPerSm) = True
  )
sm86LimitsConsistent = (Refl, Refl, Refl, Refl)

||| Explicit node flag (`UOp.Schedule.Spec.nfApproxMathFlag`, orthogonal to
||| `nfFpContractFlag`, `nfReduceReassocFlag`, `nfScaleFactorFlag`, and
||| `nfAllowAccWidenFlag`) authorizing hardware SFU `.approx` transcendental
||| instructions (`ex2.approx.ftz.f32`, `lg2.approx.f32`, `rsqrt.approx.f32`,
||| `sin.approx.f32`, `cos.approx.f32`).
public export
nfApproxMath : Bits16
nfApproxMath = nfApproxMathFlag

||| True iff an `OpAlu` node explicitly authorizes PTX SFU `.approx` lowering.
||| Neither `nfFpContract` nor `nfReduceReassoc` ever implies `nfApproxMath`.
public export
aluAllowsApprox : UOpNode -> Bool
aluAllowsApprox nd = nd.op == OpAlu && (nd.flags .&. nfApproxMath) /= 0

public export
data PtxRoundingMode = PtxRoundNearestEven

public export
Eq PtxRoundingMode where
  PtxRoundNearestEven == PtxRoundNearestEven = True

public export
Show PtxRoundingMode where
  show PtxRoundNearestEven = "ieee_rn"

public export
data PtxContractPolicy = PtxContractForbidden | PtxContractExplicit

public export
Eq PtxContractPolicy where
  PtxContractForbidden == PtxContractForbidden = True
  PtxContractExplicit  == PtxContractExplicit  = True
  _                    == _                    = False

public export
Show PtxContractPolicy where
  show PtxContractForbidden = "no_fma_contract"
  show PtxContractExplicit  = "explicit_fma_contract"

public export
data PtxReassocPolicy = PtxReassocStrictOrder | PtxReassocExplicit

public export
Eq PtxReassocPolicy where
  PtxReassocStrictOrder == PtxReassocStrictOrder = True
  PtxReassocExplicit    == PtxReassocExplicit    = True
  _                     == _                     = False

public export
Show PtxReassocPolicy where
  show PtxReassocStrictOrder = "strict_reduce_order"
  show PtxReassocExplicit    = "explicit_reduce_reassoc"

public export
data PtxTranscendentalPolicy = PtxTranscendentalStrictIeee | PtxTranscendentalApproxSfu

public export
Eq PtxTranscendentalPolicy where
  PtxTranscendentalStrictIeee == PtxTranscendentalStrictIeee = True
  PtxTranscendentalApproxSfu  == PtxTranscendentalApproxSfu  = True
  _                           == _                           = False

public export
Show PtxTranscendentalPolicy where
  show PtxTranscendentalStrictIeee = "strict_ieee_no_sfu_approx"
  show PtxTranscendentalApproxSfu  = "explicit_sfu_approx"

||| Closed floating-point arithmetic contract for an emitted PTX kernel.
||| Separates FMA contraction (`nfFpContract`), reduction reassociation
||| (`nfReduceReassoc`), and SFU transcendental approximation (`nfApproxMath`).
public export
record PtxArithContract where
  constructor MkPtxArithContract
  rounding       : PtxRoundingMode
  fmaContract    : PtxContractPolicy
  reduceReassoc  : PtxReassocPolicy
  transcendental : PtxTranscendentalPolicy

public export
Eq PtxArithContract where
  a == b = a.rounding == b.rounding
        && a.fmaContract == b.fmaContract
        && a.reduceReassoc == b.reduceReassoc
        && a.transcendental == b.transcendental

public export
Show PtxArithContract where
  show c = show c.rounding ++ "," ++ show c.fmaContract ++ ","
        ++ show c.reduceReassoc ++ "," ++ show c.transcendental

||| Derive the kernel's exact `PtxArithContract` once from its UOp graph nodes.
public export
derivePtxArithContract : FnGraph -> PtxArithContract
derivePtxArithContract fg =
  let hasContract = any (\n => (n.op == OpReduce || n.op == OpAlu)
                            && (n.flags .&. nfFpContractFlag) /= 0) fg.nodes
      hasReassoc  = any (\n => n.op == OpReduce && isFloatTy n.ty && reduceAllowsReassoc n) fg.nodes
      hasApprox   = any aluAllowsApprox fg.nodes
  in MkPtxArithContract
       PtxRoundNearestEven
       (if hasContract then PtxContractExplicit else PtxContractForbidden)
       (if hasReassoc  then PtxReassocExplicit  else PtxReassocStrictOrder)
       (if hasApprox   then PtxTranscendentalApproxSfu else PtxTranscendentalStrictIeee)

||| Honest execution-rung status for a PTX artifact.
||| The pure-Idris PTX emitter emits `RungEmitted` ONLY; `RungAssembled`,
||| `RungLaunched`, `RungCompleted`, and `RungTimed` require external `ptxas`
||| and real RTX 3090 hardware runs.
public export
data PtxExecRung
  = RungEmitted
  | RungAssembled
  | RungLaunched
  | RungCompleted
  | RungTimed

public export
Eq PtxExecRung where
  RungEmitted   == RungEmitted   = True
  RungAssembled == RungAssembled = True
  RungLaunched  == RungLaunched  = True
  RungCompleted == RungCompleted = True
  RungTimed     == RungTimed     = True
  _             == _             = False

public export
Show PtxExecRung where
  show RungEmitted   = "emitted"
  show RungAssembled = "assembled"
  show RungLaunched  = "launched"
  show RungCompleted = "completed"
  show RungTimed     = "timed"

public export
data PtxDim = DimX | DimY | DimZ

public export
Eq PtxDim where
  DimX == DimX = True
  DimY == DimY = True
  DimZ == DimZ = True
  _    == _    = False

public export
dimSuffix : PtxDim -> String
dimSuffix DimX = ".x"
dimSuffix DimY = ".y"
dimSuffix DimZ = ".z"

public export
data PtxRangeBinding
  = BindGlobal PtxDim
  | BindLocal PtxDim
  | BindWarp
  | BindSeqLoop

public export
data PtxLaunchDirective = DirReqNtid | DirMaxNtid

public export
Eq PtxLaunchDirective where
  DirReqNtid == DirReqNtid = True
  DirMaxNtid == DirMaxNtid = True
  _          == _          = False

public export
Show PtxLaunchDirective where
  show DirReqNtid = ".reqntid"
  show DirMaxNtid = ".maxntid"

public export
data PtxRemainderMode
  = RemNone
  | RemExtentBounds
  | RemWarpLockstepMask
  | RemCtaWarpMask Nat
  | RemMmaCpAsyncZeroFill Nat Nat

public export
Eq PtxRemainderMode where
  RemNone                     == RemNone                     = True
  RemExtentBounds             == RemExtentBounds             = True
  RemWarpLockstepMask         == RemWarpLockstepMask         = True
  RemCtaWarpMask a            == RemCtaWarpMask b            = a == b
  RemMmaCpAsyncZeroFill n1 k1 == RemMmaCpAsyncZeroFill n2 k2 = n1 == n2 && k1 == k2
  _                           == _                           = False

public export
Show PtxRemainderMode where
  show RemNone                        = "none"
  show RemExtentBounds                = "extent_bounds"
  show RemWarpLockstepMask            = "warp_lockstep_0xffffffff"
  show (RemCtaWarpMask nw)            = "cta_warp_mask(warps=" ++ show nw ++ ")"
  show (RemMmaCpAsyncZeroFill tn tk)  = "mma_cp_async_zero_fill(tileN=" ++ show tn ++ ",tileK=" ++ show tk ++ ")"

public export
data PtxParamRole
  = RoleInputBuffer
  | RoleOutputBuffer
  | RoleImplicitOut
  | RoleScalarArg

public export
Eq PtxParamRole where
  RoleInputBuffer  == RoleInputBuffer  = True
  RoleOutputBuffer == RoleOutputBuffer = True
  RoleImplicitOut  == RoleImplicitOut  = True
  RoleScalarArg    == RoleScalarArg    = True
  _                == _                = False

public export
Show PtxParamRole where
  show RoleInputBuffer  = "input_buffer"
  show RoleOutputBuffer = "output_buffer"
  show RoleImplicitOut  = "implicit_output_buffer"
  show RoleScalarArg    = "scalar_arg"

public export
record PtxParamBinding where
  constructor MkPtxParamBinding
  slot        : Nat
  name        : String
  role        : PtxParamRole
  ptxParamTy  : String
  elemDtype   : PtxScalarTy
  scalarBytes : Nat
  alignBytes  : Nat

public export
Eq PtxParamBinding where
  a == b = a.slot == b.slot
        && a.name == b.name
        && a.role == b.role
        && a.ptxParamTy == b.ptxParamTy
        && a.elemDtype == b.elemDtype
        && a.scalarBytes == b.scalarBytes
        && a.alignBytes == b.alignBytes

public export
Show PtxParamBinding where
  show b = "param[" ++ show b.slot ++ "] " ++ b.name
        ++ " role=" ++ show b.role
        ++ " ptx=" ++ b.ptxParamTy
        ++ " dtype=" ++ show b.elemDtype
        ++ " width=" ++ show b.scalarBytes ++ "B"
        ++ " align=" ++ show b.alignBytes ++ "B"

public export
record PtxKernelParam where
  constructor MkPtxKernelParam
  slot : Nat
  name : String
  ty   : PtxParamTy

public export
record PtxImplicitOut where
  constructor MkPtxImplicitOut
  retTy             : PtxScalarTy
  needsThread0Guard : Bool

public export
record PtxSharedAlloc where
  constructor MkPtxSharedAlloc
  nodeId : UOpId
  sym    : String
  bytes  : Nat

public export
record PtxKernelHeader where
  constructor MkPtxKernelHeader
  kernelName  : String
  gridX       : GridAxisRule
  gridY       : GridAxisRule
  gridZ       : GridAxisRule
  blockX      : Nat
  blockY      : Nat
  blockZ      : Nat
  params      : List PtxKernelParam
  implicitOut : Maybe PtxImplicitOut

export
gridDimOf : PtxKernelHeader -> PtxDim -> GridAxisRule
gridDimOf h DimX = h.gridX
gridDimOf h DimY = h.gridY
gridDimOf h DimZ = h.gridZ

export
blockDimOf : PtxKernelHeader -> PtxDim -> Nat
blockDimOf h DimX = h.blockX
blockDimOf h DimY = h.blockY
blockDimOf h DimZ = h.blockZ

||| Single checked launch plan from which `.reqntid`/`.maxntid`, shared memory
||| declarations, remainder masking, vector alignment, and `PtxBindingPlan` all derive.
public export
record PtxLaunchPlan where
  constructor MkPtxLaunchPlan
  header             : PtxKernelHeader
  directive          : PtxLaunchDirective
  sharedAllocs       : List PtxSharedAlloc
  staticSharedBytes  : Nat
  dynamicSharedBytes : Nat
  vectorAlignBytes   : Nat
  remainderMode      : PtxRemainderMode
  estRegsPerThread   : Nat
  rangeMap           : SM.SortedMap UOpId PtxRangeBinding

||| Inspectable structured binding plan emitted alongside PTX text.
||| Always reports `execStatus = RungEmitted` from the compiler emitter.
public export
record PtxBindingPlan where
  constructor MkPtxBindingPlan
  entryName          : String
  arch               : String
  ptxVersion         : String
  params             : List PtxParamBinding
  blockDim           : (Nat, Nat, Nat)
  gridRule           : (GridAxisRule, GridAxisRule, GridAxisRule)
  launchDirective    : PtxLaunchDirective
  maxntid            : (Nat, Nat, Nat)
  staticSharedBytes  : Nat
  dynamicSharedBytes : Nat
  vectorAlignBytes   : Nat
  remainderMode      : PtxRemainderMode
  maxRegsPerThread   : Nat
  arithContract      : PtxArithContract
  execStatus         : PtxExecRung

public export
Eq PtxBindingPlan where
  a == b = a.entryName == b.entryName
        && a.arch == b.arch
        && a.ptxVersion == b.ptxVersion
        && a.params == b.params
        && a.blockDim == b.blockDim
        && a.gridRule == b.gridRule
        && a.launchDirective == b.launchDirective
        && a.maxntid == b.maxntid
        && a.staticSharedBytes == b.staticSharedBytes
        && a.dynamicSharedBytes == b.dynamicSharedBytes
        && a.vectorAlignBytes == b.vectorAlignBytes
        && a.remainderMode == b.remainderMode
        && a.maxRegsPerThread == b.maxRegsPerThread
        && a.arithContract == b.arithContract
        && a.execStatus == b.execStatus

public export
formatPtxBindingPlan : PtxBindingPlan -> String
formatPtxBindingPlan bp =
  let (bx, by, bz) = bp.blockDim
      (mx, my, mz) = bp.maxntid
      (gx, gy, gz) = bp.gridRule
      fmadHint = if bp.arithContract.fmaContract == PtxContractForbidden
                   then " --fmad=false" else ""
      dirTag   = case bp.launchDirective of
                   DirReqNtid => "reqntid"
                   DirMaxNtid => "maxntid"
      hdrLine = "// @idris-ptx-binding entry=" ++ bp.entryName
                ++ " arch=" ++ bp.arch
                ++ " ptx=" ++ bp.ptxVersion
                ++ " status=" ++ show bp.execStatus
                ++ " dir=" ++ dirTag
                ++ " block=" ++ show bx ++ "x" ++ show by ++ "x" ++ show bz
                ++ " maxntid=" ++ show mx ++ "x" ++ show my ++ "x" ++ show mz
                ++ " grid=(" ++ show gx ++ "," ++ show gy ++ "," ++ show gz ++ ")"
                ++ " smem_static=" ++ show bp.staticSharedBytes ++ "B"
                ++ " smem_dynamic=" ++ show bp.dynamicSharedBytes ++ "B"
                ++ " vec_align=" ++ show bp.vectorAlignBytes ++ "B"
                ++ " rem=" ++ show bp.remainderMode
                ++ " reg_cap=" ++ show bp.maxRegsPerThread
                ++ " arith=(" ++ show bp.arithContract ++ ")"
                ++ (if fmadHint == "" then "" else " ptxas_req=" ++ trim fmadHint)
      pLines = map (\p => "// @idris-ptx-param " ++ show p) bp.params
  in fastUnlines (hdrLine :: pLines)

public export
Show PtxBindingPlan where
  show = formatPtxBindingPlan

-- 4. Pure PTX Kernel Emitter State & Instruction Combinators

public export
record PtxState where
  constructor MkPtxState
  regs           : PtxRegBank
  lblIdx         : Nat
  sharedDeclsRev : List String
  bodyRev        : List String
  outBufReg      : String
  varMap         : SM.SortedMap UOpId String
  emitted        : SS.SortedSet UOpId
  views          : SM.SortedMap UOpId ArrayViewInfo
  sharedBufs     : SS.SortedSet UOpId
  pendingJoins   : List RegionId

public export
initPtxState : PtxState
initPtxState = MkPtxState emptyRegBank 0 [] [] "" SM.empty SS.empty SM.empty SS.empty []

public export
insn : String -> PtxState -> PtxState
insn t st = { bodyRev := ("  " ++ t ++ "\n") :: st.bodyRev } st

public export
label : String -> PtxState -> PtxState
label nm st = { bodyRev := (nm ++ ":\n") :: st.bodyRev } st

public export
addSharedDecl : String -> PtxState -> PtxState
addSharedDecl d st = { sharedDeclsRev := (d ++ "\n") :: st.sharedDeclsRev } st

public export
freshLbl : String -> PtxState -> (String, PtxState)
freshLbl pfx st = ("L_" ++ pfx ++ "_" ++ show st.lblIdx, { lblIdx := S st.lblIdx } st)

public export
allocS : PtxRegClass -> PtxState -> (String, PtxState)
allocS c st = let (r, b1) = allocReg c st.regs in (r, { regs := b1 } st)

public export
rP : PtxState -> (String, PtxState)
rP = allocS RC_Pred

public export
r32 : PtxState -> (String, PtxState)
r32 = allocS RC_S32

public export
r64 : PtxState -> (String, PtxState)
r64 = allocS RC_S64

public export
rF32 : PtxState -> (String, PtxState)
rF32 = allocS RC_F32

public export
rB32 : PtxState -> (String, PtxState)
rB32 = allocS RC_B32

public export
bindP : UOpId -> String -> PtxState -> PtxState
bindP u r st = { varMap := SM.insert u r st.varMap, emitted := SS.insert u st.emitted } st

public export
markUnitEmittedP : UOpId -> PtxState -> PtxState
markUnitEmittedP u st = { emitted := SS.insert u st.emitted } st

public export
lookupRegP : PtxState -> UOpId -> Either String String
lookupRegP st u =
  case SM.lookup u st.varMap of
    Just r  => Right r
    Nothing => Left ("PTX missing register binding for v" ++ show u)

public export
isEmittedP : PtxState -> UOpId -> Bool
isEmittedP st u = SS.contains u st.emitted

public export
op2 : String -> String -> String -> PtxState -> PtxState
op2 opc a b = insn (opc ++ " " ++ a ++ ", " ++ b ++ ";")

public export
op3 : String -> String -> String -> String -> PtxState -> PtxState
op3 opc a b c = insn (opc ++ " " ++ a ++ ", " ++ b ++ ", " ++ c ++ ";")

public export
mov : String -> String -> String -> PtxState -> PtxState
mov ty dst src = op2 ("mov" ++ ty) dst src

public export
cvt64 : String -> PtxState -> (String, PtxState)
cvt64 s32 st =
  let (r, st1) = r64 st
  in (r, op2 "cvt.s64.s32" r s32 st1)

public export
cvtU64 : String -> PtxState -> (String, PtxState)
cvtU64 u32 st =
  let (r, st1) = r64 st
  in (r, op2 "cvt.u64.u32" r u32 st1)

public export
brUnless : String -> String -> String -> String -> PtxState -> PtxState
brUnless cmp a b lbl st =
  let (p, st1) = rP st
  in insn ("@!" ++ p ++ " bra " ++ lbl ++ ";") (op3 ("setp." ++ cmp) p a b st1)

public export
emitOffAddr32 : String -> String -> Nat -> PtxState -> (String, PtxState)
emitOffAddr32 base idx32 sh st0 =
  let (off, st1)  = cvtU64 idx32 st0
      (addr, st2) = r64 st1
      st3         = op3 "add.u64" addr base off (op3 "shl.b64" off off (show sh) st2)
  in (addr, st3)

-- 5. Sub-Word / FP16 / BF16 Canonicalization and Checked Copy Helpers

||| Re-establish the canonical register invariant for `PSInt w s`:
||| `W8`/`W16` signed are sign-extended to 32 bits; unsigned are zero-extended.
public export
canonIntP : Width -> Signedness -> String -> PtxState -> PtxState
canonIntP W8  Signed   r = op2 "cvt.s32.s8"  r r
canonIntP W8  Unsigned r = op2 "cvt.u32.u8"  r r
canonIntP W16 Signed   r = op2 "cvt.s32.s16" r r
canonIntP W16 Unsigned r = op2 "cvt.u32.u16" r r
canonIntP _   _        _ = id

||| Re-establish the canonical register invariant for `PSFloat ft`:
||| `PF16`/`PBF16` values held in `RC_F32` are rounded back to exact f16/bf16.
public export
canonFloatP : PtxFloatTy -> String -> PtxState -> PtxState
canonFloatP PF16 r st0 =
  let (h, s1) = allocS RC_B16 st0
  in op2 "cvt.f32.f16" r h (op2 "cvt.rn.f16.f32" h r s1)
canonFloatP PBF16 r st0 =
  let (h, s1) = allocS RC_B16 st0
  in op2 "cvt.f32.bf16" r h (op2 "cvt.rn.bf16.f32" h r s1)
canonFloatP _ _ st0 = st0

||| Ensure low `widthBits w` bits of a sub-32-bit value are zero-extended in a
||| 32-bit register (no-op for unsigned values or `W32`/`W64`).
public export
maskSubWordP : Width -> Signedness -> String -> PtxState -> (String, PtxState)
maskSubWordP W8 Signed r st0 =
  let (t, s1) = r32 st0
  in (t, op3 "and.b32" t r "0xff" s1)
maskSubWordP W16 Signed r st0 =
  let (t, s1) = r32 st0
  in (t, op3 "and.b32" t r "0xffff" s1)
maskSubWordP _ _ r st0 = (r, st0)

||| Ensure low `widthBits w` bits of a sub-32-bit value are sign-extended in a
||| 32-bit register (no-op for signed values or `W32`/`W64`).
public export
signExtSubWordP : Width -> Signedness -> String -> PtxState -> (String, PtxState)
signExtSubWordP W8 Unsigned r st0 =
  let (t, s1) = r32 st0
  in (t, op2 "cvt.s32.s8" t r s1)
signExtSubWordP W16 Unsigned r st0 =
  let (t, s1) = r32 st0
  in (t, op2 "cvt.s32.s16" t r s1)
signExtSubWordP _ _ r st0 = (r, st0)

public export
emitCopyScalarP : PtxScalarTy -> String -> String -> PtxState -> PtxState
emitCopyScalarP sc dst src = mov (ptxScalarMoveTy sc) dst src

public export
emitCopyParamP : PtxParamTy -> String -> String -> PtxState -> PtxState
emitCopyParamP (PParamScalar sc) dst src = emitCopyScalarP sc dst src
emitCopyParamP (PParamPtr _)     dst src = mov ".b64" dst src

-- 6. Memory Load/Store, Checked Indexed Addressing, Params, Shared, Combine, Warp Butterfly

public export
emitLoadIntoScalarP : PtxScalarTy -> String -> String -> String -> PtxState -> PtxState
emitLoadIntoScalarP sc dst addr space st0 =
  let mem = "[" ++ addr ++ "]"
  in case sc of
       PSBool =>
         let (t, st1) = r32 st0
         in op3 "setp.ne.u32" dst t "0" (op2 ("ld" ++ space ++ ".u8") t mem st1)
       PSFloat PF16 =>
         let (t, st1) = allocS RC_B16 st0
         in op2 "cvt.f32.f16" dst t (op2 ("ld" ++ space ++ ".b16") t mem st1)
       PSFloat PBF16 =>
         let (t, st1) = allocS RC_B16 st0
         in op2 "cvt.f32.bf16" dst t (op2 ("ld" ++ space ++ ".b16") t mem st1)
       _ => op2 ("ld" ++ space ++ ptxScalarMemTy sc) dst mem st0

public export
emitLoadScalarP : PtxScalarTy -> String -> String -> PtxState -> (String, PtxState)
emitLoadScalarP sc addr space st0 =
  let (dst, st1) = allocS (ptxScalarRegClass sc) st0
  in (dst, emitLoadIntoScalarP sc dst addr space st1)

public export
emitStoreScalarP : PtxScalarTy -> String -> String -> Bool -> PtxState -> PtxState
emitStoreScalarP sc addr val shared st0 =
  let sp  = if shared then ".shared" else ".global"
      mem = "[" ++ addr ++ "]"
  in case sc of
       PSBool =>
         let (t, st1) = r32 st0
         in op2 ("st" ++ sp ++ ".u8") mem t (insn ("selp.u32 " ++ t ++ ", 1, 0, " ++ val ++ ";") st1)
       PSFloat PF16 =>
         let (t, st1) = allocS RC_B16 st0
         in op2 ("st" ++ sp ++ ".b16") mem t (op2 "cvt.rn.f16.f32" t val st1)
       PSFloat PBF16 =>
         let (t, st1) = allocS RC_B16 st0
         in op2 ("st" ++ sp ++ ".b16") mem t (op2 "cvt.rn.bf16.f32" t val st1)
       _ => op2 ("st" ++ sp ++ ptxScalarMemTy sc) mem val st0

||| Convert an integer SSA operand to a 64-bit index register, honoring its
||| exact width and signedness. Rejects non-integer or unbound indices.
public export
toIdx64P : IndexedGraph -> UOpId -> PtxState -> Either String (String, PtxState)
toIdx64P ig uid st0 = do
  nd <- maybe (Left ("PTX missing index node v" ++ show uid)) Right (findNodeM ig uid)
  sc <- parsePtxScalarTy nd.ty
  r  <- lookupRegP st0 uid
  case sc of
    PSInt W64 _        => Right (r, st0)
    PSInt _   Signed   => Right (cvt64 r st0)
    PSInt _   Unsigned => Right (cvtU64 r st0)
    _ => Left ("PTX array index v" ++ show uid ++ " must be an integer, got " ++ show nd.ty)

scaleAndAddAddrP : String -> String -> PtxScalarTy -> PtxState -> (String, PtxState)
scaleAndAddAddrP baseReg idx64 sc st0 =
  let (addr, st1) = r64 st0
      sh = ptxScalarShift sc
  in if sh == 0 then
       (addr, op3 "add.u64" addr baseReg idx64 st1)
     else
       let (off, st2) = r64 st1
       in (addr, op3 "add.u64" addr baseReg off (op3 "shl.b64" off idx64 (show sh) st2))

||| Unified element address computation for `OpArrayIndex`, `OpLoad`, and
||| `OpStore`. Linearizes `OpArrayView` offsets and strides, rejects unstrided
||| multi-dimensional accesses, and converts index operands to 64-bit safely.
public export
emitIndexedAddrP : IndexedGraph -> UOpId -> List UOpId -> PtxScalarTy -> PtxState ->
                   Either String (String, Bool, PtxState)
emitIndexedAddrP ig bufId ixIds elSc st0 =
  case SM.lookup bufId st0.views of
    Just vi =>
      if length ixIds /= length vi.strides then
        Left ("PTX index count (" ++ show (length ixIds) ++ ") does not match OpArrayView rank ("
              ++ show (length vi.strides) ++ ") at v" ++ show bufId)
      else do
        (off64, st1) <- toIdx64P ig vi.offset st0
        let (accR, st2) = r64 st1
            st3 = mov ".b64" accR off64 st2
        st4 <- accumTerms accR (zip ixIds vi.strides) st3
        baseReg <- lookupRegP st4 vi.base
        let isSh = SS.contains vi.base st4.sharedBufs
            (addr, st5) = scaleAndAddAddrP baseReg accR elSc st4
        Right (addr, isSh, st5)
    Nothing =>
      case ixIds of
        [ix0] => do
          (idx64, st1) <- toIdx64P ig ix0 st0
          baseReg <- lookupRegP st1 bufId
          let isSh = SS.contains bufId st1.sharedBufs
              (addr, st2) = scaleAndAddAddrP baseReg idx64 elSc st1
          Right (addr, isSh, st2)
        [] => Left ("PTX missing index operand for buffer v" ++ show bufId)
        _  => Left ("multi-dimensional indexing without OpArrayView is unsupported in PTX at v" ++ show bufId)
  where
    accumTerms : String -> List (UOpId, UOpId) -> PtxState -> Either String PtxState
    accumTerms _ [] st = Right st
    accumTerms accR ((ix, str) :: rest) st = do
      (ix64,  s1) <- toIdx64P ig ix st
      (str64, s2) <- toIdx64P ig str s1
      let (pr, s3) = r64 s2
          s4 = op3 "add.s64" accR accR pr (op3 "mul.lo.s64" pr ix64 str64 s3)
      accumTerms accR rest s4

public export
loadValidatedParamsP : PtxKernelHeader -> IndexedGraph -> RegionId -> PtxState -> Either String PtxState
loadValidatedParamsP hdr ig rootR st0 = do
  rr <- maybe (Left "missing root region in PTX") Right (findRgnM ig rootR)
  st1 <- loadList rr.params st0
  case hdr.implicitOut of
    Just _ =>
      let (ob, st2) = r64 st1
      in Right ({ outBufReg := ob } (op2 "ld.param.u64" ob "[out_result]" st2))
    Nothing => Right st1
  where
    loadOne : UOpId -> PtxState -> Either String PtxState
    loadOne pid st = do
      pn <- maybe (Left ("missing root param node v" ++ show pid)) Right (findNodeM ig pid)
      case pn.instr of
        InstParam sl _ =>
          case listNth sl hdr.params of
            Nothing => Left ("root param slot " ++ show sl ++ " out of range in PTX")
            Just p =>
              case p.ty of
                PParamPtr _ =>
                  let (r, st1) = r64 st
                  in Right (bindP pid r (op2 "ld.param.u64" r ("[" ++ p.name ++ "]") st1))
                PParamScalar sc =>
                  let (r, st1) = emitLoadScalarP sc p.name ".param" st
                  in Right (bindP pid r st1)
        _ => Left ("root param v" ++ show pid ++ " is not OpParam")

    loadList : List UOpId -> PtxState -> Either String PtxState
    loadList [] st = Right st
    loadList (pid :: rest) st = do
      st1 <- loadOne pid st
      loadList rest st1

public export
declareValidatedSharedAllocsP : List PtxSharedAlloc -> PtxState -> PtxState
declareValidatedSharedAllocsP allocs st0 = foldl step st0 allocs
  where
    step : PtxState -> PtxSharedAlloc -> PtxState
    step st a =
      let (ptr, st1) = r64 st
          st2 = addSharedDecl ("  .shared .align 16 .b8 " ++ a.sym ++ "[" ++ show a.bytes ++ "];") st1
          st3 = mov ".u64" ptr a.sym st2
      in bindP a.nodeId ptr ({ sharedBufs := SS.insert a.nodeId st3.sharedBufs } st3)

||| Initialize register `dst` to the exact reduction identity for `(ac, sc)`.
||| Uses `setp.ne.u32` for `PSBool` so illegal `mov.pred dst, imm` is unrepresentable.
public export
emitInitIdentityP : AcOp -> PtxScalarTy -> String -> PtxState -> PtxState
emitInitIdentityP ac PSBool dst st =
  let imm = ptxIdentityLit ac PSBool
  in op3 "setp.ne.u32" dst imm "0" st
emitInitIdentityP ac sc dst st =
  mov (ptxScalarMoveTy sc) dst (ptxIdentityLit ac sc) st

public export
ptxCombineSupported : AcOp -> PtxScalarTy -> Bool
ptxCombineSupported AcAnd PSBool      = True
ptxCombineSupported AcOr  PSBool      = True
ptxCombineSupported AcXor PSBool      = True
ptxCombineSupported _     PSBool      = False
ptxCombineSupported AcAdd (PSFloat _) = True
ptxCombineSupported AcMul (PSFloat _) = True
ptxCombineSupported AcMin (PSFloat _) = True
ptxCombineSupported AcMax (PSFloat _) = True
ptxCombineSupported _     (PSFloat _) = False
ptxCombineSupported _     (PSInt _ _) = True

public export
emitCombineScalarP : AcOp -> PtxScalarTy -> String -> String -> String -> PtxState -> Either String PtxState
emitCombineScalarP ac PSBool dst a b st =
  case ac of
    AcAnd => Right (op3 "and.pred" dst a b st)
    AcOr  => Right (op3 "or.pred"  dst a b st)
    AcXor => Right (op3 "xor.pred" dst a b st)
    _     => Left ("unsupported bool reduction op in PTX: " ++ acOpName ac)
emitCombineScalarP ac (PSFloat ft) dst a b st =
  let sfx = if ft == PF64 then ".f64" else ".f32"
  in case ac of
       AcAdd => Right (canonFloatP ft dst (op3 ("add.rn" ++ sfx) dst a b st))
       AcMul => Right (canonFloatP ft dst (op3 ("mul.rn" ++ sfx) dst a b st))
       AcMin => Right (op3 ("min" ++ sfx) dst a b st)
       AcMax => Right (op3 ("max" ++ sfx) dst a b st)
       _     => Left ("bitwise reduction op '" ++ acOpName ac ++ "' unsupported on float in PTX")
emitCombineScalarP ac (PSInt w s) dst a b st =
  let isfx = ptxIntSuffix w s
      bsfx = ptxBitSuffix w
  in case ac of
       AcAdd => Right (canonIntP w s dst (op3 ("add" ++ isfx) dst a b st))
       AcMul => Right (canonIntP w s dst (op3 ("mul.lo" ++ isfx) dst a b st))
       AcMin => Right (op3 ("min" ++ isfx) dst a b st)
       AcMax => Right (op3 ("max" ++ isfx) dst a b st)
       AcAnd => Right (op3 ("and" ++ bsfx) dst a b st)
       AcOr  => Right (op3 ("or"  ++ bsfx) dst a b st)
       AcXor => Right (op3 ("xor" ++ bsfx) dst a b st)

||| Complete 32-lane warp butterfly reduction (`offsets = 16, 8, 4, 2, 1`) over
||| every closed `PtxScalarTy` without wildcards:
||| - `PSInt W64 _`, `PSFloat PF64`: `mov.b64` split + dual `shfl.sync.bfly.b32` + `mov.b64` reassembly.
||| - `PSFloat PF16`, `PSFloat PBF16`: canonical `.f32` shuffle + `canonFloatP` rounding combine.
||| - `PSFloat PF32`, `PSInt W32/W16/W8 _`: `.b32` shuffle + typed combine.
||| - `PSBool`: `selp.u32` + `shfl.sync.bfly.b32` + `setp.ne.u32`.
||| Refuses unsupported `(ac, sc)` pairs with `Left` before emitting any instruction.
public export
emitWarpButterflyP : AcOp -> PtxScalarTy -> String -> PtxState -> Either String PtxState
emitWarpButterflyP ac sc acc st0 =
  if not (ptxCombineSupported ac sc) then
    Left ("unsupported PTX warp-butterfly combine '" ++ acOpName ac ++ "' for type " ++ show sc)
  else go [16, 8, 4, 2, 1] st0
  where
    shfl : String -> String -> String -> PtxState -> PtxState
    shfl d s os = insn ("shfl.sync.bfly.b32 " ++ d ++ ", " ++ s ++ ", " ++ os ++ ", 0x1f, 0xffffffff;")

    shfl32 : String -> String -> PtxState -> PtxState
    shfl32 peer os st1 =
      let (bs, s2) = rB32 st1; (bp, s3) = rB32 s2
      in mov ".b32" peer bp (shfl bp bs os (mov ".b32" bs acc s3))

    shfl64 : String -> String -> PtxState -> PtxState
    shfl64 peer os st1 =
      let (l0, s2) = rB32 st1; (h0, s3) = rB32 s2; (l1, s4) = rB32 s3; (h1, s5) = rB32 s4
          s6 = op2 "mov.b64" ("{" ++ l0 ++ ", " ++ h0 ++ "}") acc s5
          s7 = shfl h1 h0 os (shfl l1 l0 os s6)
      in op2 "mov.b64" peer ("{" ++ l1 ++ ", " ++ h1 ++ "}") s7

    step : Nat -> PtxState -> Either String PtxState
    step off st =
      let os = show off
          (peer, st1) = allocS (ptxScalarRegClass sc) st
          sPeer = case sc of
                    PSBool =>
                      let (bs, s2) = rB32 st1; (bp, s3) = rB32 s2
                          s4 = insn ("selp.u32 " ++ bs ++ ", 1, 0, " ++ acc ++ ";") s3
                      in op3 "setp.ne.u32" peer bp "0" (shfl bp bs os s4)
                    PSInt W64 _      => shfl64 peer os st1
                    PSFloat PF64     => shfl64 peer os st1
                    PSInt W32 _      => shfl32 peer os st1
                    PSInt W16 _      => shfl32 peer os st1
                    PSInt W8  _      => shfl32 peer os st1
                    PSFloat PF32     => shfl32 peer os st1
                    PSFloat PF16     => shfl32 peer os st1
                    PSFloat PBF16    => shfl32 peer os st1
      in emitCombineScalarP ac sc acc acc peer sPeer

    go : List Nat -> PtxState -> Either String PtxState
    go []          st = Right st
    go (o :: rest) st = step o st >>= go rest

-- 7. Checked `sm_86` Launch Plan Validation, Post-Emit Audit, & Binding Plan Construction

parseNatAscii : List Char -> Maybe Nat
parseNatAscii [] = Nothing
parseNatAscii cs = go cs 0
  where
    go : List Char -> Nat -> Maybe Nat
    go [] acc = Just acc
    go (c :: rs) acc =
      if isDigit c then go rs (acc * 10 + cast (ord c - ord '0')) else Nothing

isPowerOfTwoAlign : Nat -> Bool
isPowerOfTwoAlign 1  = True
isPowerOfTwoAlign 2  = True
isPowerOfTwoAlign 4  = True
isPowerOfTwoAlign 8  = True
isPowerOfTwoAlign 16 = True
isPowerOfTwoAlign _  = False

||| Parse one emitted `.shared` declaration line (ignoring comment/blank lines)
||| and return its 16-byte-aligned static shared byte footprint.
parseEmittedSharedLine : String -> Either String Nat
parseEmittedSharedLine raw =
  let t = trim raw
  in if t == "" || isPrefixOf "//" t then Right 0
     else
       let clean = case reverse (unpack t) of
                     (';' :: rs) => trim (pack (reverse rs))
                     _           => t
           ws = words clean
       in case ws of
            (".shared" :: ".align" :: alTok :: rest) =>
              case parseNatAscii (unpack alTok) of
                Just al =>
                  if al < sm86Limits.sharedAlignBytes || natMod al sm86Limits.sharedAlignBytes /= 0 then
                    Left ("PTX .shared declaration alignment " ++ show al
                          ++ "B violates sm_86 16B alignment: " ++ t)
                  else case last' rest of
                    Nothing => Left ("malformed PTX .shared declaration: " ++ t)
                    Just arrTok =>
                      case span (\c => c /= '[') (unpack arrTok) of
                        (_, '[' :: r1) =>
                          let (nCs, r2) = span isDigit r1
                          in case (r2, parseNatAscii nCs) of
                               (']' :: _, Just cnt) =>
                                 let elemB : Nat =
                                       if elem ".b8" rest || elem ".u8" rest || elem ".s8" rest then 1
                                       else if elem ".b16" rest || elem ".u16" rest || elem ".s16" rest then 2
                                       else if elem ".b64" rest || elem ".u64" rest || elem ".s64" rest || elem ".f64" rest then 8
                                       else 4
                                 in Right (alignUpNat (cnt * elemB) sm86Limits.sharedAlignBytes)
                               _ => Left ("malformed PTX .shared array bound: " ++ t)
                        _ => Left ("malformed PTX .shared array declaration: " ++ t)
                Nothing => Left ("malformed PTX .shared .align value: " ++ t)
            _ => Left ("PTX .shared declaration missing required .align 16: " ++ t)

sumEmittedSharedBytes : List String -> Either String Nat
sumEmittedSharedBytes [] = Right 0
sumEmittedSharedBytes (l :: ls) = do
  b  <- parseEmittedSharedLine l
  bs <- sumEmittedSharedBytes ls
  Right (b + bs)

||| Validate a `PtxLaunchPlan` against every NVIDIA Ampere `sm_86` hardware
||| ceiling and internal consistency invariant before kernel emission succeeds.
public export
validatePtxLaunchPlan : PtxLaunchPlan -> Either String PtxLaunchPlan
validatePtxLaunchPlan plan = do
  let hdr = plan.header
  checkGridAxis DimX hdr.gridX sm86Limits.maxGridX
  checkGridAxis DimY hdr.gridY sm86Limits.maxGridYZ
  checkGridAxis DimZ hdr.gridZ sm86Limits.maxGridYZ
  let blockThreads = hdr.blockX * hdr.blockY * hdr.blockZ
      warpsPerBlk  = natCeilDiv blockThreads sm86Limits.warpSize
  req (hdr.blockX >= 1 && hdr.blockX <= sm86Limits.maxBlockXY
       && hdr.blockY >= 1 && hdr.blockY <= sm86Limits.maxBlockXY
       && hdr.blockZ >= 1 && hdr.blockZ <= sm86Limits.maxBlockZ
       && blockThreads >= 1 && blockThreads <= sm86Limits.maxThreadsPerBlock
       && blockThreads <= sm86Limits.maxThreadsPerSm
       && warpsPerBlk <= sm86Limits.maxWarpsPerSm)
      ("PTX sm_86 block dims (" ++ show hdr.blockX ++ ", " ++ show hdr.blockY ++ ", " ++ show hdr.blockZ
       ++ ") exceed Ampere limits (maxThreadsPerBlock=" ++ show sm86Limits.maxThreadsPerBlock
       ++ ", maxWarpsPerSm=" ++ show sm86Limits.maxWarpsPerSm ++ ")")
  req (isPowerOfTwoAlign plan.vectorAlignBytes)
      ("PTX invalid vector alignment " ++ show plan.vectorAlignBytes ++ "B for kernel '" ++ hdr.kernelName ++ "'")
  req (plan.staticSharedBytes <= sm86Limits.maxStaticSharedBytes)
      ("PTX kernel '" ++ hdr.kernelName ++ "' static .shared (" ++ show plan.staticSharedBytes
       ++ " B) exceeds sm_86 48 KiB (" ++ show sm86Limits.maxStaticSharedBytes ++ " B) limit")
  req (plan.staticSharedBytes + plan.dynamicSharedBytes <= sm86Limits.maxDynamicSharedBytes)
      ("PTX kernel '" ++ hdr.kernelName ++ "' total shared memory ("
       ++ show (plan.staticSharedBytes + plan.dynamicSharedBytes)
       ++ " B) exceeds sm_86 99 KiB (" ++ show sm86Limits.maxDynamicSharedBytes ++ " B) opt-in limit")
  let allocSum = foldl (\acc, a => acc + alignUpNat a.bytes sm86Limits.sharedAlignBytes) 0 plan.sharedAllocs
  req (allocSum <= plan.staticSharedBytes)
      ("PTX kernel '" ++ hdr.kernelName ++ "' sharedAllocs (" ++ show allocSum
       ++ " B) exceed planned staticSharedBytes (" ++ show plan.staticSharedBytes ++ " B)")
  when (plan.estRegsPerThread > 0) $ do
    req (plan.estRegsPerThread <= sm86Limits.maxRegsPerThread)
        ("PTX kernel '" ++ hdr.kernelName ++ "' register estimate (" ++ show plan.estRegsPerThread
         ++ ") exceeds sm_86 maxRegsPerThread (" ++ show sm86Limits.maxRegsPerThread ++ ")")
    req (plan.estRegsPerThread * warpsPerBlk * sm86Limits.warpSize <= sm86Limits.regsPerSm)
        ("PTX kernel '" ++ hdr.kernelName ++ "' CTA register footprint ("
         ++ show (plan.estRegsPerThread * warpsPerBlk * sm86Limits.warpSize)
         ++ ") exceeds sm_86 regsPerSm (" ++ show sm86Limits.regsPerSm ++ ")")
  checkRemainder blockThreads
  Right plan
  where
    req : Bool -> String -> Either String ()
    req True  _   = Right ()
    req False msg = Left msg

    -- A whole warp covers one row, whereas a scalar launch covers one
    -- element per lane. Validate the divisor against the chosen mask.
    checkGridAxis : PtxDim -> GridAxisRule -> Nat -> Either String ()
    checkGridAxis ax (AxisConst n) maxD =
      req (n >= 1 && n <= maxD)
          ("PTX sm_86 static grid" ++ dimSuffix ax ++ " out of bounds: " ++ show n)
    checkGridAxis ax (AxisParamDiv sl d) _ = do
      let matches = case plan.remainderMode of
            RemExtentBounds => d == blockDimOf plan.header ax
            RemWarpLockstepMask => ax == DimX && d * sm86Limits.warpSize == plan.header.blockX
            _ => False
      req (d >= 1 && plan.directive == DirReqNtid && matches)
          ("PTX sm_86 parametric grid" ++ dimSuffix ax ++ " divisor does not match fixed block and mask")
      case listNth sl plan.header.params of
        Just p => case p.ty of
          PParamScalar (PSInt _ _) => Right ()
          _ => Left ("PTX grid" ++ dimSuffix ax ++ " param slot " ++ show sl ++ " is not an integer scalar")
        Nothing => Left ("PTX grid" ++ dimSuffix ax ++ " param slot " ++ show sl ++ " out of bounds")
    checkGridAxis ax AxisUnresolved _ = Left ("unresolved PTX sm_86 grid" ++ dimSuffix ax)

    checkRemainder : Nat -> Either String ()
    checkRemainder bt =
      case plan.remainderMode of
        RemNone =>
          req (bt == 1)
              ("PTX RemNone requires 1x1x1 block, got " ++ show bt ++ " threads")
        RemExtentBounds => Right ()
        RemWarpLockstepMask =>
          req (plan.directive == DirReqNtid
               && plan.header.gridY == AxisConst 1 && plan.header.gridZ == AxisConst 1
               && plan.header.blockY == 1 && plan.header.blockZ == 1
               && natMod bt sm86Limits.warpSize == 0)
              ("PTX RemWarpLockstepMask requires 1D warp-aligned .reqntid block, got " ++ show bt)
        RemCtaWarpMask nw =>
          req (plan.directive == DirReqNtid
               && plan.header.blockY == 1 && plan.header.blockZ == 1
               && nw >= 2 && nw <= 32
               && nw * sm86Limits.warpSize == bt
               && plan.header.gridX == AxisConst 1)
              ("PTX RemCtaWarpMask(" ++ show nw ++ ") inconsistent with block/grid launch")
        RemMmaCpAsyncZeroFill tn tk =>
          req (plan.directive == DirReqNtid
               && natMod bt sm86Limits.warpSize == 0
               && plan.vectorAlignBytes == 16
               && tn > 0 && tk > 0
               && natMod tn 8 == 0 && natMod tk 8 == 0)
              ("PTX RemMmaCpAsyncZeroFill inconsistent with .reqntid / 16B alignment / tile dims")

||| Post-emit soundness check verifying that the actual emitted `PtxState` obeys
||| `plan` (`sm_86` static `.shared` exact match, `.align 16`, zero `.local`).
public export
validatePostEmitPtxState : PtxLaunchPlan -> PtxState -> Either String ()
validatePostEmitPtxState plan st = do
  actualSh <- sumEmittedSharedBytes (reverse st.sharedDeclsRev)
  if actualSh /= plan.staticSharedBytes
    then Left ("PTX emitted static .shared (" ++ show actualSh
               ++ " B) disagrees with checked PtxLaunchPlan (" ++ show plan.staticSharedBytes
               ++ " B) in kernel '" ++ plan.header.kernelName ++ "'")
    else if actualSh > sm86Limits.maxStaticSharedBytes
      then Left ("PTX emitted static .shared (" ++ show actualSh
                 ++ " B) exceeds sm_86 48 KiB limit in kernel '" ++ plan.header.kernelName ++ "'")
      else if any (isInfixOf ".local") st.sharedDeclsRev || any (isInfixOf ".local") st.bodyRev
        then Left ("PTX kernel '" ++ plan.header.kernelName ++ "' emitted forbidden .local spill declaration")
        else Right ()

||| Construct the structured `PtxBindingPlan` directly from the one checked
||| `PtxLaunchPlan`, kernel parameter access metadata, and derived `PtxArithContract`.
public export
buildPtxBindingPlan : PtxLaunchPlan -> List GpuKernelParam -> PtxArithContract -> PtxBindingPlan
buildPtxBindingPlan plan specParams arith =
  let hdr          = plan.header
      blockThreads = hdr.blockX * hdr.blockY * hdr.blockZ
      warpsPerBlk  = max 1 (natCeilDiv blockThreads sm86Limits.warpSize)
      regCap       = min sm86Limits.maxRegsPerThread
                         (natDiv sm86Limits.regsPerSm (warpsPerBlk * sm86Limits.warpSize))
      baseBindings = map mkOne (zip hdr.params specParams)
      allBindings  = case hdr.implicitOut of
                       Nothing => baseBindings
                       Just imp =>
                         baseBindings ++
                           [ MkPtxParamBinding (length baseBindings) "out_result" RoleImplicitOut
                               ".u64" imp.retTy (ptxScalarBytes imp.retTy) (ptxScalarBytes imp.retTy) ]
  in MkPtxBindingPlan
       hdr.kernelName
       sm86Limits.archName
       sm86Limits.ptxVersion
       allBindings
       (hdr.blockX, hdr.blockY, hdr.blockZ)
       (hdr.gridX, hdr.gridY, hdr.gridZ)
       plan.directive
       (hdr.blockX, hdr.blockY, hdr.blockZ)
       plan.staticSharedBytes
       plan.dynamicSharedBytes
       plan.vectorAlignBytes
       plan.remainderMode
       regCap
       arith
       RungEmitted
  where
    mkOne : (PtxKernelParam, GpuKernelParam) -> PtxParamBinding
    mkOne (kp, gp) =
      case kp.ty of
        PParamScalar sc =>
          MkPtxParamBinding kp.slot kp.name RoleScalarArg (ptxScalarMemTy sc)
            sc (ptxScalarBytes sc) (ptxScalarBytes sc)
        PParamPtr elSc =>
          let role  = if gp.access == ParamReadWrite then RoleOutputBuffer else RoleInputBuffer
              align = case (plan.remainderMode, role) of
                        (RemMmaCpAsyncZeroFill _ _, RoleInputBuffer) => max plan.vectorAlignBytes (ptxScalarBytes elSc)
                        _ => ptxScalarBytes elSc
          in MkPtxParamBinding kp.slot kp.name role ".u64" elSc (ptxScalarBytes elSc) align

public export
wrapValidatedPtxKernel : PtxKernelHeader -> PtxLaunchDirective -> PtxState -> String
wrapValidatedPtxKernel hdr dir st =
  let ps0    = map (\p => "  .param " ++ ptxParamMemTy p.ty ++ " " ++ p.name) hdr.params
      ps     = case hdr.implicitOut of
                 Just _  => ps0 ++ ["  .param .u64 out_result"]
                 Nothing => ps0
      pStr   = fmtParams ps
      launch = case dir of
                 DirReqNtid => ".reqntid "
                 DirMaxNtid => ".maxntid "
  in ".visible .entry " ++ hdr.kernelName ++ "(\n" ++ pStr ++ ")\n"
     ++ launch ++ show hdr.blockX ++ ", " ++ show hdr.blockY ++ ", " ++ show hdr.blockZ ++ "\n"
     ++ "{\n"
     ++ regBankDecls st.regs
     ++ fastConcat (reverse st.sharedDeclsRev)
     ++ fastConcat (reverse st.bodyRev)
     ++ "}\n"
  where
    fmtParams : List String -> String
    fmtParams []        = ""
    fmtParams [p]       = p ++ "\n"
    fmtParams (p :: ps) = p ++ ",\n" ++ fmtParams ps

||| Validate `plan` against `sm_86` limits and `st` post-emit invariants, then
||| wrap the kernel using `plan`'s single-source launch directive and header.
public export
wrapPtxLaunchPlan : PtxLaunchPlan -> PtxState -> Either String String
wrapPtxLaunchPlan plan st = do
  checked <- validatePtxLaunchPlan plan
  validatePostEmitPtxState checked st
  Right (wrapValidatedPtxKernel checked.header checked.directive st)
