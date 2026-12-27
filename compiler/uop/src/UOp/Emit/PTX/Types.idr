-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| PTX ABI layout, instruction state and storage accounting.
||| Profile capabilities and resource limits come from the checked scheduler.
module UOp.Emit.PTX.Types

import Data.Bits
import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.String
import Data.Vect
import Decidable.Equality
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.Op
import UOp.Schedule.Spec
import UOp.Schedule.Legality
import UOp.Schedule.Search
import UOp.TargetProofs
import UOp.Types

%default total

-- 1. PTX Register Classes and Closed Parsed Type Descriptors

public export
data PtxRegClass = RC_Pred | RC_S32 | RC_S64 | RC_F32 | RC_F64 | RC_B32 | RC_B16

public export
Eq PtxRegClass where
  a == b = tag a == tag b
    where
      tag : PtxRegClass -> Nat
      tag RC_Pred = 0; tag RC_S32 = 1; tag RC_S64 = 2; tag RC_F32 = 3
      tag RC_F64 = 4; tag RC_B32 = 5; tag RC_B16 = 6

public export
data PtxFloatTy = PF16 | PBF16 | PF32 | PF64

public export
Eq PtxFloatTy where
  a == b = tag a == tag b
    where
      tag : PtxFloatTy -> Nat
      tag PF16 = 0; tag PBF16 = 1; tag PF32 = 2; tag PF64 = 3

public export
Show PtxFloatTy where
  show PF16  = "f16"
  show PBF16 = "bf16"
  show PF32  = "f32"
  show PF64  = "f64"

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
record PtxScalarInfo where
  constructor MkPtxScalarInfo
  dtypeName : String
  memTy     : String
  shift     : Nat
  byteWidth : Nat
  regClass  : PtxRegClass

||| Single authoritative table for PTX scalar ABI metadata (one fact, one place).
public export
ptxScalarInfo : PtxScalarTy -> PtxScalarInfo
ptxScalarInfo PSBool                = MkPtxScalarInfo "bool" ".u8"  0 1 RC_Pred
ptxScalarInfo (PSInt W8  Signed)    = MkPtxScalarInfo "i8"   ".s8"  0 1 RC_S32
ptxScalarInfo (PSInt W8  Unsigned)  = MkPtxScalarInfo "u8"   ".u8"  0 1 RC_S32
ptxScalarInfo (PSInt W16 Signed)    = MkPtxScalarInfo "i16"  ".s16" 1 2 RC_S32
ptxScalarInfo (PSInt W16 Unsigned)  = MkPtxScalarInfo "u16"  ".u16" 1 2 RC_S32
ptxScalarInfo (PSInt W32 Signed)    = MkPtxScalarInfo "i32"  ".s32" 2 4 RC_S32
ptxScalarInfo (PSInt W32 Unsigned)  = MkPtxScalarInfo "u32"  ".u32" 2 4 RC_S32
ptxScalarInfo (PSInt W64 Signed)    = MkPtxScalarInfo "i64"  ".s64" 3 8 RC_S64
ptxScalarInfo (PSInt W64 Unsigned)  = MkPtxScalarInfo "u64"  ".u64" 3 8 RC_S64
ptxScalarInfo (PSFloat PF16)        = MkPtxScalarInfo "f16"  ".b16" 1 2 RC_F32
ptxScalarInfo (PSFloat PBF16)       = MkPtxScalarInfo "bf16" ".b16" 1 2 RC_F32
ptxScalarInfo (PSFloat PF32)        = MkPtxScalarInfo "f32"  ".f32" 2 4 RC_F32
ptxScalarInfo (PSFloat PF64)        = MkPtxScalarInfo "f64"  ".f64" 3 8 RC_F64

public export
Show PtxScalarTy where
  show = dtypeName . ptxScalarInfo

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
data PtxFault
  = PtxDevice DeviceFault
  | PtxScalar Ty | PtxRegister UOpId | PtxIndex UOpId Ty
  | PtxCombine AcOp PtxScalarTy | PtxPadding FoldIdentity PtxScalarTy
  | PtxConst UOpId Ty | PtxConstWidth UOpId Width Width | PtxFloatConst UOpId Ty
  | PtxBadAlu UOpId AluOp | PtxBadCast UOpId CastOp Ty Ty | PtxCast CastOp
  | PtxFloatLiteral UOpId | PtxNonfinite UOpId
  | PtxTypeMismatch UOpId Op | PtxLane UOpId Ty | PtxSwitch UOpId
  | PtxReturnType String | PtxMissingResult String | PtxReductionResult UOpId
  | PtxRegionJump UOpId | PtxLoopLabel RegionId | PtxScratchSpace UOpId
  | PtxParamCount Nat Nat | PtxSmLimits
  | PtxCta Nat | PtxShared Nat Nat Nat | PtxTmemTile Nat Nat | PtxTmem Nat
  | PtxGrid GridDim Nat | PtxDivisor GridDim Nat | PtxGridType Nat
  | PtxStrides (RhsStorage Nat)
  | PtxWarpShape Nat Nat (Nat, RhsStorage Nat, Nat)
  | PtxTcShape Nat Nat Nat TcGen05Packing
  | PtxEpilogue CheckedContractionKind

public export
Show PtxFault where
  show (PtxDevice why) = show why
  show (PtxScalar t) = "unsupported PTX scalar type: " ++ show t
  show (PtxRegister u) = "PTX missing register binding for v" ++ show u
  show (PtxIndex u ty) = "PTX array index v" ++ show u ++ " must be an integer, got " ++ show ty
  show (PtxCombine ac sc) = "unsupported PTX reduction op " ++ acOpName ac ++ " for " ++ show sc
  show (PtxPadding _ sc) = "unsupported PTX reduction padding for " ++ show sc
  show (PtxConst u ty) = "unsupported OpConst in PTX kernel at v" ++ show u ++ " (" ++ show ty ++ ")"
  show (PtxConstWidth u a b) = "OpConst width mismatch at v" ++ show u ++ ": " ++ show a ++ " vs " ++ show b
  show (PtxFloatConst u ty) = "OpConst CF64 has non-float type " ++ show ty ++ " at v" ++ show u
  show (PtxBadAlu u op) = "malformed/ill-typed ALU op '" ++ aluOpName op ++ "' at v" ++ show u
  show (PtxBadCast u op src dst) = "ill-typed cast '" ++ castOpName op ++ "' from " ++ show src ++ " to " ++ show dst ++ " at v" ++ show u
  show (PtxCast op) = "unsupported cast '" ++ castOpName op ++ "' in PTX"
  show (PtxFloatLiteral u) = "PTX integer conversion requires a finite binary64 literal at v" ++ show u
  show (PtxNonfinite u) = "nonfinite integer conversion in PTX at v" ++ show u
  show (PtxTypeMismatch u op) = opName op ++ " type mismatch at v" ++ show u
  show (PtxLane u ty) = "shuffle lane/mask operand must be an integer, got " ++ show ty ++ " at v" ++ show u
  show (PtxSwitch u) = "switch scrutinee cannot be floating-point in PTX at v" ++ show u
  show (PtxReturnType k) = "return value type mismatch in PTX kernel '" ++ k ++ "'"
  show (PtxMissingResult k) = "PTX kernel '" ++ k ++ "' return missing value for implicit output"
  show (PtxReductionResult u) = "reduce body return type mismatch in PTX at v" ++ show u
  show (PtxRegionJump u) = "passing shared buffer or array view v" ++ show u ++ " through jump is unsupported in PTX"
  show (PtxLoopLabel r) = "missing PTX loop label r" ++ show r
  show (PtxScratchSpace u) = "Metal scratch layout in PTX at v" ++ show u
  show (PtxParamCount a b) = "root parameter count mismatch in PTX, unmatched " ++ show (a,b)
  show PtxSmLimits = "PTX requires SM limits"
  show (PtxCta n) = "PTX requires single-CTA scheduling and nonempty scratch objects, blocks=" ++ show n
  show (PtxShared n s d) = "PTX declarations disagree with the admitted shared layout (bytes,static,dynamic)=" ++ show (n,s,d)
  show (PtxTmemTile bt n) = "tcgen05 requires a 128-thread team and enough TMEM for its tile (threads,columns)=" ++ show (bt,n)
  show (PtxTmem n) = "unexpected TMEM reservation of " ++ show n ++ " columns"
  show (PtxGrid ax n) = "PTX grid outside bounds " ++ dimSuffix ax ++ "=" ++ show n
  show (PtxDivisor ax d) = "PTX dynamic grid divisor mismatch " ++ dimSuffix ax ++ "=" ++ show d
  show (PtxGridType sl) = "non-integer PTX grid parameter " ++ show sl
  show (PtxStrides rhs) = "PTX MMA requires strided inputs, got " ++ show rhs
  show (PtxWarpShape k n strides) = "warp MMA requires tight strides and complete eight-halfword packets, got " ++ show (k,n,strides)
  show (PtxTcShape k n ld plan) = "tcgen05 requires complete K16 panels and a 128x64 CTA with 64 columns, (K,N,ld)=" ++
    show (k,n,ld) ++ " TMEM=" ++ show plan.tmemCols ++ " (A,B,steps)=" ++ show (plan.stageBA,plan.stageBB,plan.kSteps)
  show (PtxEpilogue kind) = "PTX MMA requires a dense product without an epilogue, got " ++ show kind

export
ptxArity : UOpNode -> Either PtxFault a
ptxArity n = Left (PtxDevice (BadArity n.nodeId n.op (length n.src)))

export
ptxValueTy : IndexedGraph -> UOpId -> Either PtxFault Ty
ptxValueTy ig = mapFst PtxDevice . valueTyM ig

public export
parsePtxScalarTy : Ty -> Either PtxFault PtxScalarTy
parsePtxScalarTy TBool      = Right PSBool
parsePtxScalarTy (TInt w s) = Right (PSInt w s)
parsePtxScalarTy TF16       = Right (PSFloat PF16)
parsePtxScalarTy TBF16      = Right (PSFloat PBF16)
parsePtxScalarTy TF32       = Right (PSFloat PF32)
parsePtxScalarTy TF64       = Right (PSFloat PF64)
parsePtxScalarTy t          = Left (PtxScalar t)

public export
parsePtxParamTy : Ty -> Either PtxFault PtxParamTy
parsePtxParamTy (TArray _ el)  = map PParamPtr (parsePtxScalarTy el)
parsePtxParamTy (TLArray _ el) = map PParamPtr (parsePtxScalarTy el)
parsePtxParamTy t              = map PParamScalar (parsePtxScalarTy t)

public export
ptxScalarRegClass : PtxScalarTy -> PtxRegClass
ptxScalarRegClass = regClass . ptxScalarInfo

public export
ptxScalarMemTy : PtxScalarTy -> String
ptxScalarMemTy = memTy . ptxScalarInfo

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
isHalfFloat : PtxFloatTy -> Bool
isHalfFloat PF16  = True
isHalfFloat PBF16 = True
isHalfFloat _     = False

public export
ptxFloatSuffix : PtxFloatTy -> String
ptxFloatSuffix PF64 = ".f64"
ptxFloatSuffix _    = ".f32"

public export
ptxScalarArithTy : PtxScalarTy -> String
ptxScalarArithTy PSBool       = ".pred"
ptxScalarArithTy (PSInt w s)  = ptxIntSuffix w s
ptxScalarArithTy (PSFloat ft) = ptxFloatSuffix ft

public export
ptxScalarMoveTy : PtxScalarTy -> String
ptxScalarMoveTy PSBool        = ".pred"
ptxScalarMoveTy (PSInt W64 _) = ".b64"
ptxScalarMoveTy (PSInt _ _)   = ".b32"
ptxScalarMoveTy (PSFloat ft)  = ptxFloatSuffix ft

public export
ptxScalarShift : PtxScalarTy -> Nat
ptxScalarShift = shift . ptxScalarInfo

public export
ptxScalarBytes : PtxScalarTy -> Nat
ptxScalarBytes = byteWidth . ptxScalarInfo

isI64Min : Width -> Signedness -> Integer -> Bool
isI64Min W64 Signed raw = interpBits W64 Signed raw == (-9223372036854775808)
isI64Min _   _      _   = False

public export
ptxIntLit : Width -> Signedness -> Integer -> String
ptxIntLit w s raw =
  if isI64Min w s raw then "0x8000000000000000" else show (interpBits w s raw)

ptxIntImmSuffix : Width -> Signedness -> Integer -> String
ptxIntImmSuffix w s raw = if isI64Min w s raw then ".b64" else ptxIntSuffix w s

public export
ptxIntMoveOpc : Width -> Signedness -> Integer -> String
ptxIntMoveOpc w s raw = "mov" ++ ptxIntImmSuffix w s raw

public export
ptxIntEqOpc : Width -> Signedness -> Integer -> String
ptxIntEqOpc w s raw = "setp.eq" ++ ptxIntImmSuffix w s raw

export
ptxIdentityLit : FoldIdentity -> PtxScalarTy -> Either PtxFault String
ptxIdentityLit pad sc@(PSFloat ft) = do
  bits <- case pad of
    MulOne       => Right (the Bits64 0x3FF0000000000000)
    NegativeZero => Right f64NegZeroBits
    _            => Left (PtxPadding pad sc)
  pure (if ft == PF64 then hexF64Bits bits else hexF32FromF64Bits bits)
ptxIdentityLit pad sc@(PSInt w s) =
  let ones = case w of
               W8  => "0xff"
               W16 => "0xffff"
               W32 => "0xffffffff"
               W64 => "0xffffffffffffffff"
  in case pad of
    AddZero      => Right "0"
    NoBits       => Right "0"
    MulOne       => Right "1"
    AllBits      => Right ones
    DomainMax    => Right (if s == Signed then show (widthSignBit w - 1) else ones)
    DomainMin    => Right (if s == Signed then ptxIntLit w Signed (negate (widthSignBit w)) else "0")
    NegativeZero => Left (PtxPadding pad sc)
ptxIdentityLit pad PSBool = Left (PtxPadding pad PSBool)

-- 2. Pure Virtual Register Bank (Zero `.local` Declarations)

public export
record PtxRegBank where
  constructor MkPtxRegBank
  nPred, nS32, nS64, nF32, nF64, nB32, nB16 : Nat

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

public export
regBankDecls : PtxRegBank -> String
regBankDecls b =
  fastConcat $ map fmt
    [ (b.nPred, "  .reg .pred %p<")
    , (b.nS32,  "  .reg .b32  %r<")
    , (b.nS64,  "  .reg .b64  %rd<")
    , (b.nF32,  "  .reg .f32  %f<")
    , (b.nF64,  "  .reg .f64  %fd<")
    , (b.nB32,  "  .reg .b32  %b<")
    , (b.nB16,  "  .reg .b16  %h<")
    ]
  where
    fmt : (Nat, String) -> String
    fmt (Z, _)   = ""
    fmt (n, pfx) = pfx ++ show n ++ ">;\n"

-- 3. Unified Tier-Indexed Launch Plan, Shared Declarations, & Binding Plan

public export
data PtxRemainderMode
  = RemNone
  | RemExtentBounds
  | RemWarpLockstepMask
  | RemCtaWarpMask Nat
  | RemMmaCpAsyncZeroFill Nat Nat
  | RemTcGen05Tile Nat Nat

public export
Eq PtxRemainderMode where
  RemNone                     == RemNone                     = True
  RemExtentBounds             == RemExtentBounds             = True
  RemWarpLockstepMask         == RemWarpLockstepMask         = True
  RemCtaWarpMask a            == RemCtaWarpMask b            = a == b
  RemMmaCpAsyncZeroFill n1 k1 == RemMmaCpAsyncZeroFill n2 k2 = n1 == n2 && k1 == k2
  RemTcGen05Tile n1 k1        == RemTcGen05Tile n2 k2        = n1 == n2 && k1 == k2
  _                           == _                           = False

public export
Show PtxRemainderMode where
  show RemNone                       = "none"
  show RemExtentBounds               = "extent_bounds"
  show RemWarpLockstepMask           = "warp_lockstep_0xffffffff"
  show (RemCtaWarpMask nw)           = "cta_warp_mask(warps=" ++ show nw ++ ")"
  show (RemMmaCpAsyncZeroFill tn tk) = "mma_cp_async_zero_fill(tileN=" ++ show tn ++ ",tileK=" ++ show tk ++ ")"
  show (RemTcGen05Tile tn tk)        = "tcgen05_cta1_tile(tileN=" ++ show tn ++ ",tileK=" ++ show tk ++ ")"

public export
remModeRequiresNoFmad : PtxRemainderMode -> Bool
remModeRequiresNoFmad (RemMmaCpAsyncZeroFill _ _) = False
remModeRequiresNoFmad (RemTcGen05Tile _ _)        = False
remModeRequiresNoFmad _                           = True

public export
data PtxParamRole = RoleInputBuffer | RoleOutputBuffer | RoleImplicitOut | RoleScalarArg

public export
Eq PtxParamRole where
  a == b = tag a == tag b
    where
      tag : PtxParamRole -> Nat
      tag RoleInputBuffer = 0; tag RoleOutputBuffer = 1
      tag RoleImplicitOut = 2; tag RoleScalarArg = 3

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
  elemDtype   : PtxScalarTy
  alignBytes  : Nat

public export
(.ptxParamTy) : PtxParamBinding -> String
(.ptxParamTy) b = if b.role == RoleScalarArg then ptxScalarMemTy b.elemDtype else ".u64"

public export
(.scalarBytes) : PtxParamBinding -> Nat
(.scalarBytes) b = ptxScalarBytes b.elemDtype

public export
Eq PtxParamBinding where
  a == b = a.slot == b.slot && a.name == b.name && a.role == b.role
        && a.elemDtype == b.elemDtype && a.alignBytes == b.alignBytes

public export
Show PtxParamBinding where
  show b = "param[" ++ show b.slot ++ "] " ++ b.name
        ++ " role=" ++ show b.role ++ " ptx=" ++ b.ptxParamTy
        ++ " dtype=" ++ show b.elemDtype
        ++ " width=" ++ show b.scalarBytes ++ "B align=" ++ show b.alignBytes ++ "B"

public export
data SharedObject = LocalBuffer UOpId | WarpSums | LeftStages | RightStages | MbarMma | TmemSlot

public export
sharedName : SharedObject -> String
sharedName (LocalBuffer i) = "smem_n" ++ show i
sharedName WarpSums        = "smem"
sharedName LeftStages      = "smem_a"
sharedName RightStages     = "smem_b"
sharedName MbarMma         = "mbar_mma"
sharedName TmemSlot        = "tmem_slot"

public export
record PtxSharedAlloc where
  constructor Reserve
  object : SharedObject
  bytes  : Nat

slotsFor : GpuKernelSpec p -> Either PtxFault (List PtxParamBinding)
slotsFor spec = parseSlots (length spec.params) 0 (launchParams spec)
  where
    parseSlots : Nat -> Nat -> List (KernelParam, Nat) -> Either PtxFault (List PtxParamBinding)
    parseSlots _ _ [] = Right []
    parseSlots count i ((p, align) :: ps) = do
      ty <- parsePtxParamTy p.ty
      let (role, sc) = case ty of
            PParamScalar t => (RoleScalarArg, t)
            PParamPtr t => (if i == count then RoleImplicitOut else
                            if isOutputParam p then RoleOutputBuffer else RoleInputBuffer, t)
      (MkPtxParamBinding i p.name role sc align ::) <$> parseSlots count (S i) ps

export
data PtxParams : {0 p : GpuProfileId} -> (0 a : GpuArtifact p) -> Type where
  Parsed : {0 a : GpuArtifact p} -> (slots : List PtxParamBinding) ->
           (0 exact : slotsFor (artifactSpec a) = Right slots) -> PtxParams a

export
bindings : {0 a : GpuArtifact p} -> PtxParams a -> List PtxParamBinding
bindings (Parsed ps _) = ps

export
ptxParams : (a : GpuArtifact (ProfPtx tier)) -> Either PtxFault (PtxParams a)
ptxParams a with (slotsFor (artifactSpec a)) proof exact
  _ | Left err = Left err
  _ | Right ps = Right (Parsed ps exact)

public export
record PtxBindingPlan where
  constructor MkPtxBindingPlan
  tier                    : PtxTier
  entryName               : String
  params                  : List PtxParamBinding
  blockDim                : (Nat, Nat, Nat)
  gridRule                : (GridAxisRule, GridAxisRule, GridAxisRule)
  staticSharedBytes       : Nat
  optInDynamicSharedBytes : Nat
  optInDynamicSmem        : Bool
  tmemCols                : Nat
  vectorAlignBytes        : Nat
  remainderMode           : PtxRemainderMode
  maxRegsPerThread        : Nat
  requiresNoFmad          : Bool

public export
Eq PtxBindingPlan where
  a == b = a.tier == b.tier && a.entryName == b.entryName && a.params == b.params
        && a.blockDim == b.blockDim && a.gridRule == b.gridRule
        && a.staticSharedBytes == b.staticSharedBytes
        && a.optInDynamicSharedBytes == b.optInDynamicSharedBytes
        && a.optInDynamicSmem == b.optInDynamicSmem
        && a.tmemCols == b.tmemCols && a.vectorAlignBytes == b.vectorAlignBytes
        && a.remainderMode == b.remainderMode
        && a.maxRegsPerThread == b.maxRegsPerThread
        && a.requiresNoFmad == b.requiresNoFmad

formatPtxArithmetic : PtxRemainderMode -> String
formatPtxArithmetic (RemMmaCpAsyncZeroFill _ _) =
  "arith=(mma_inputs_exact,f32_accum,rounding_unspecified,subnormals_unspecified,explicit_fma_contract,explicit_reduce_reassoc,no_sfu_approx)"
formatPtxArithmetic (RemTcGen05Tile _ _) =
  "arith=(tcgen05_cta1_inputs_exact,tmem_f32_accum,explicit_fma_contract,explicit_reduce_reassoc,no_sfu_approx)"
formatPtxArithmetic mode =
  let order = case mode of
                RemWarpLockstepMask => "warp_tree"
                RemCtaWarpMask _    => "cta_tree"
                _                   => "strict_reduce_order"
  in "arith=(scalar_add_mul_rn,no_fma_contract," ++ order ++ ",no_sfu_approx) ptxas_req=--fmad=false"

public export
formatPtxBindingPlan : PtxBindingPlan -> String
formatPtxBindingPlan bp =
  let (bx, by, bz) = bp.blockDim
      (gx, gy, gz) = bp.gridRule
      hdrLine = "// @idris-ptx-binding entry=" ++ bp.entryName
                ++ " arch=" ++ ptxArch bp.tier
                ++ " ptx=" ++ ptxIsa bp.tier
                ++ " profile=" ++ show (ProfPtx bp.tier)
                ++ " status=emitted dir=reqntid"
                ++ " block=" ++ show bx ++ "x" ++ show by ++ "x" ++ show bz
                ++ " grid=(" ++ show gx ++ "," ++ show gy ++ "," ++ show gz ++ ")"
                ++ " smem_static=" ++ show bp.staticSharedBytes ++ "B"
                ++ " smem_dyn=" ++ show bp.optInDynamicSharedBytes ++ "B"
                ++ " smem_opt_in=" ++ (if bp.optInDynamicSmem then "true" else "false")
                ++ " tmem_cols=" ++ show bp.tmemCols
                ++ " vec_align=" ++ show bp.vectorAlignBytes ++ "B"
                ++ " rem=" ++ show bp.remainderMode
                ++ " reg_cap=" ++ show bp.maxRegsPerThread
                ++ " " ++ formatPtxArithmetic bp.remainderMode
      pLines = map (\p => "// @idris-ptx-param " ++ show p) bp.params
  in fastUnlines (hdrLine :: pLines)

public export
Show PtxBindingPlan where
  show = formatPtxBindingPlan

-- 4. Pure PTX Kernel Emitter State & Instruction Combinators

public export
data PtxValue = BoundReg String | BoundUnit

public export
record PtxState where
  constructor MkPtxState
  regs           : PtxRegBank
  lblIdx         : Nat
  bodyRev        : List String
  outBufReg      : String
  varMap         : SM.SortedMap UOpId PtxValue
  sharedBufs     : SS.SortedSet UOpId
  pendingJoins   : List (PendingJoin PtxValue)

-- A fragment has no entry point. Only the kernel emitter joins it to
-- the parameter bindings and resource limits of the same admitted spec.
public export
record PtxBody (0 p : GpuProfileId) (0 a : GpuArtifact p) where
  constructor Body
  sharedAllocs : List PtxSharedAlloc
  vectorAlignBytes : Nat
  remainderMode : PtxRemainderMode
  code : PtxState

public export
initPtxState : PtxState
initPtxState = MkPtxState emptyRegBank 0 [] "" SM.empty SS.empty []

public export
insn : String -> PtxState -> PtxState
insn t st = { bodyRev := ("  " ++ t ++ "\n") :: st.bodyRev } st

public export
label : String -> PtxState -> PtxState
label nm st = { bodyRev := (nm ++ ":\n") :: st.bodyRev } st

public export
freshLbl : String -> PtxState -> (String, PtxState)
freshLbl pfx st = ("L_" ++ pfx ++ "_" ++ show st.lblIdx, { lblIdx := S st.lblIdx } st)

public export
allocS : PtxRegClass -> PtxState -> (String, PtxState)
allocS c st = let (r, b1) = allocReg c st.regs in (r, { regs := b1 } st)

public export
allocN : (n : Nat) -> PtxRegClass -> PtxState -> (Vect n String, PtxState)
allocN Z     _ st = ([], st)
allocN (S k) c st = let (r, s1) = allocS c st; (rs, s2) = allocN k c s1 in (r :: rs, s2)

public export rP   : PtxState -> (String, PtxState); rP   = allocS RC_Pred
public export r32  : PtxState -> (String, PtxState); r32  = allocS RC_S32
public export r64  : PtxState -> (String, PtxState); r64  = allocS RC_S64
public export rF32 : PtxState -> (String, PtxState); rF32 = allocS RC_F32
public export rB32 : PtxState -> (String, PtxState); rB32 = allocS RC_B32
public export rB16 : PtxState -> (String, PtxState); rB16 = allocS RC_B16

public export
hex32 : Bits32 -> String
hex32 w = "0x" ++ hexPad 8 (cast w)

public export
bindP : UOpId -> String -> PtxState -> PtxState
bindP u r st = { varMap := SM.insert u (BoundReg r) st.varMap } st

public export
markUnitEmittedP : UOpId -> PtxState -> PtxState
markUnitEmittedP u st = { varMap := SM.insert u BoundUnit st.varMap } st

public export
lookupRegP : PtxState -> UOpId -> Either PtxFault String
lookupRegP st u = case SM.lookup u st.varMap of
  Just (BoundReg r) => Right r
  _ => Left (PtxRegister u)

public export
isEmittedP : PtxState -> UOpId -> Bool
isEmittedP st u = isJust (SM.lookup u st.varMap)

public export
op2 : String -> String -> String -> PtxState -> PtxState
op2 opc a b = insn (opc ++ " " ++ a ++ ", " ++ b ++ ";")

public export
op3 : String -> String -> String -> String -> PtxState -> PtxState
op3 opc a b c = insn (opc ++ " " ++ a ++ ", " ++ b ++ ", " ++ c ++ ";")

public export
selp : String -> String -> String -> String -> String -> PtxState -> PtxState
selp ty dst tVal fVal pred = insn ("selp" ++ ty ++ " " ++ dst ++ ", " ++ tVal ++ ", " ++ fVal ++ ", " ++ pred ++ ";")

public export
mov : String -> String -> String -> PtxState -> PtxState
mov ty dst src = op2 ("mov" ++ ty) dst src

public export
cvt64 : String -> PtxState -> (String, PtxState)
cvt64 s32 st = let (r, st1) = r64 st in (r, op2 "cvt.s64.s32" r s32 st1)

public export
cvtU64 : String -> PtxState -> (String, PtxState)
cvtU64 u32 st = let (r, st1) = r64 st in (r, op2 "cvt.u64.u32" r u32 st1)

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

public export
canonIntP : Width -> Signedness -> String -> PtxState -> PtxState
canonIntP W8  Signed   r = op2 "cvt.s32.s8"  r r
canonIntP W8  Unsigned r = op2 "cvt.u32.u8"  r r
canonIntP W16 Signed   r = op2 "cvt.s32.s16" r r
canonIntP W16 Unsigned r = op2 "cvt.u32.u16" r r
canonIntP _   _        _ = id

public export
canonFloatP : PtxFloatTy -> String -> PtxState -> PtxState
canonFloatP ft r st0 =
  if isHalfFloat ft
    then let (h, s1) = rB16 st0; nm = show ft
         in op2 ("cvt.f32." ++ nm) r h (op2 ("cvt.rn." ++ nm ++ ".f32") h r s1)
    else st0

public export
maskSubWordP : Width -> Signedness -> String -> PtxState -> (String, PtxState)
maskSubWordP W8  Signed r st0 = let (t, s1) = r32 st0 in (t, op3 "and.b32" t r "0xff" s1)
maskSubWordP W16 Signed r st0 = let (t, s1) = r32 st0 in (t, op3 "and.b32" t r "0xffff" s1)
maskSubWordP _   _      r st0 = (r, st0)

public export
emitCopyScalarP : PtxScalarTy -> String -> String -> PtxState -> PtxState
emitCopyScalarP sc dst src = mov (ptxScalarMoveTy sc) dst src

public export
emitCopyParamP : PtxParamTy -> String -> String -> PtxState -> PtxState
emitCopyParamP (PParamScalar sc) dst src = emitCopyScalarP sc dst src
emitCopyParamP (PParamPtr _)     dst src = mov ".b64" dst src

-- 6. Memory Load/Store, Zero-Cost View Addressing, Params, Shared, Combine, Warp Butterfly

public export
emitLoadIntoScalarP : PtxScalarTy -> String -> String -> String -> PtxState -> PtxState
emitLoadIntoScalarP sc dst addr space st0 =
  let mem = "[" ++ addr ++ "]"
  in case sc of
       PSBool => let (t, st1) = r32 st0
                 in op3 "setp.ne.u32" dst t "0" (op2 ("ld" ++ space ++ ".u8") t mem st1)
       PSFloat ft =>
         if isHalfFloat ft
           then let (t, st1) = rB16 st0
                in op2 ("cvt.f32." ++ show ft) dst t (op2 ("ld" ++ space ++ ".b16") t mem st1)
           else op2 ("ld" ++ space ++ ptxScalarMemTy sc) dst mem st0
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
       PSBool => let (t, st1) = r32 st0
                 in op2 ("st" ++ sp ++ ".u8") mem t (selp ".u32" t "1" "0" val st1)
       PSFloat ft =>
         if isHalfFloat ft
           then let (t, st1) = rB16 st0
                in op2 ("st" ++ sp ++ ".b16") mem t (op2 ("cvt.rn." ++ show ft ++ ".f32") t val st1)
           else op2 ("st" ++ sp ++ ptxScalarMemTy sc) mem val st0
       _ => op2 ("st" ++ sp ++ ptxScalarMemTy sc) mem val st0

public export
toIdx64P : IndexedGraph -> UOpId -> PtxState -> Either PtxFault (String, PtxState)
toIdx64P ig uid st0 = do
  ty <- ptxValueTy ig uid
  sc <- parsePtxScalarTy ty
  r  <- lookupRegP st0 uid
  case sc of
    PSInt W64 _        => Right (r, st0)
    PSInt _   Signed   => Right (cvt64 r st0)
    PSInt _   Unsigned => Right (cvtU64 r st0)
    _ => Left (PtxIndex uid ty)

scaleAndAddAddrP : String -> String -> PtxScalarTy -> PtxState -> (String, PtxState)
scaleAndAddAddrP baseReg idx64 sc st0 =
  let (addr, st1) = r64 st0
      sh = ptxScalarShift sc
  in if sh == 0 then (addr, op3 "add.u64" addr baseReg idx64 st1)
     else let (off, st2) = r64 st1
          in (addr, op3 "add.u64" addr baseReg off (op3 "shl.b64" off idx64 (show sh) st2))

||| Unified zero-cost element address computation for `OpArrayIndex`, `OpLoad`,
||| and `OpStore`. Folds constant `0` origins and constant `0`/`1` strides so
||| transposed `InstArrayView` achieves exact inner-loop PTX parity.
public export
emitIndexedAddrP : IndexedGraph -> UOpId -> List UOpId -> PtxScalarTy -> PtxState ->
                   Either PtxFault (String, Bool, PtxState)
emitIndexedAddrP ig bufId ixIds elSc st0 = do
  Address base starts terms <- mapFst (PtxDevice . DeviceAddress) (indexAddress (SM.lookup bufId ig.views) bufId ixIds)
  let nzStarts = filter (\u => constI64InMap ig.nodeMap u /= Just 0) starts
      nzTerms  = filter (\(_, str) => constI64InMap ig.nodeMap str /= Just 0) terms
  let shared = SS.contains base st0.sharedBufs
  case nzStarts of
    u :: us => offset base shared !(toIdx64P ig u st0) us nzTerms
    [] => case nzTerms of
      t :: ts => offset base shared !(emitTerm t st0) [] ts
      [] => pure (!(lookupRegP st0 base), shared, st0)
  where
    emitTerm : (UOpId, UOpId) -> PtxState -> Either PtxFault (String, PtxState)
    emitTerm (ix, str) st = do
      (ix64, s1) <- toIdx64P ig ix st
      case constI64InMap ig.nodeMap str of
        Just 1 => Right (ix64, s1)
        _ => do
          (str64, s2) <- toIdx64P ig str s1
          let (pr, s3) = r64 s2
          Right (pr, op3 "mul.lo.s64" pr ix64 str64 s3)

    addTo : String -> PtxState -> (String, PtxState) -> PtxState
    addTo acc _ (v, s1) = op3 "add.s64" acc acc v s1

    offset : UOpId -> Bool -> (String, PtxState) -> List UOpId -> List (UOpId, UOpId) ->
             Either PtxFault (String, Bool, PtxState)
    offset base shared (firstR, s1) us ts = do
      (idx, st) <- if null us && null ts then pure (firstR, s1) else do
        let (acc, s2) = r64 s1
        s3 <- foldlM (\s, u => addTo acc s <$> toIdx64P ig u s) (mov ".b64" acc firstR s2) us
        pure (acc, !(foldlM (\s, pair => addTo acc s <$> emitTerm pair s) s3 ts))
      baseReg <- lookupRegP st base
      let (addr, out) = scaleAndAddAddrP baseReg idx elSc st
      pure (addr, shared, out)

export
loadValidatedParamsP : (a : GpuArtifact p) -> PtxParams a -> Either PtxFault PtxState
loadValidatedParamsP a ps = do
  let spec = artifactSpec a
      root = spec.body.root
  rr <- maybe (Left (PtxDevice (MissingRegion root))) Right (findRgnM (indexKernel spec) root)
  loadList rr.args (bindings ps) initPtxState
  where
    pointer : PtxParamBinding -> PtxState -> (String, PtxState)
    pointer p st = let (r, s) = r64 st in (r, op2 "ld.param.u64" r ("[" ++ p.name ++ "]") s)

    loadList : List BlockArg -> List PtxParamBinding -> PtxState -> Either PtxFault PtxState
    loadList [] [] st = Right st
    loadList [] [p] st = do
      unless (p.role == RoleImplicitOut) (Left (PtxParamCount 0 1))
      let (ob, next) = pointer p st
      Right ({ outBufReg := ob } next)
    loadList (a :: rest) (p :: ps) st = do
      when (p.role == RoleImplicitOut) (Left (PtxParamCount (S (length rest)) 0))
      let (reg, next) = if p.role == RoleScalarArg then emitLoadScalarP p.elemDtype p.name ".param" st else pointer p st
      loadList rest ps (bindP a.argId reg next)
    loadList xs ys _ = Left (PtxParamCount (length xs) (length ys))

export
bindSharedBuffers : List PtxSharedAlloc -> PtxState -> PtxState
bindSharedBuffers allocs st0 = foldl step st0 allocs
  where
    step : PtxState -> PtxSharedAlloc -> PtxState
    step st (Reserve slot@(LocalBuffer uid) _) =
      let (ptr, st1) = r64 st
          st2 = mov ".u64" ptr (sharedName slot) st1
      in bindP uid ptr ({ sharedBufs := SS.insert uid st2.sharedBufs } st2)
    step st _ = st

public export
emitCombineScalarP : AcOp -> PtxScalarTy -> String -> String -> String -> PtxState -> Either PtxFault PtxState
emitCombineScalarP ac PSBool dst a b st =
  case ac of
    AcAnd => Right (op3 "and.pred" dst a b st)
    AcOr  => Right (op3 "or.pred"  dst a b st)
    AcXor => Right (op3 "xor.pred" dst a b st)
    _     => Left (PtxCombine ac PSBool)
emitCombineScalarP ac (PSFloat ft) dst a b st =
  let sfx = ptxFloatSuffix ft
  in case ac of
       AcAdd => Right (canonFloatP ft dst (op3 ("add.rn" ++ sfx) dst a b st))
       AcMul => Right (canonFloatP ft dst (op3 ("mul.rn" ++ sfx) dst a b st))
       AcMin => Right (op3 ("min" ++ sfx) dst a b st)
       AcMax => Right (op3 ("max" ++ sfx) dst a b st)
       _     => Left (PtxCombine ac (PSFloat ft))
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

public export
splitB64 : String -> PtxState -> (String, String, PtxState)
splitB64 v st =
  let (lo, s1) = rB32 st; (hi, s2) = rB32 s1
  in (lo, hi, op2 "mov.b64" ("{" ++ lo ++ ", " ++ hi ++ "}") v s2)

public export
joinB64 : String -> String -> String -> PtxState -> PtxState
joinB64 dst lo hi = op2 "mov.b64" dst ("{" ++ lo ++ ", " ++ hi ++ "}")

||| Shared warp shuffle supporting pred, 32-bit int/float, and 64-bit split values.
public export
emitShflSyncP : String -> String -> String -> PtxScalarTy -> String -> String -> String ->
                PtxState -> PtxState
emitShflSyncP mode clamp lane32 sc dst src mask st0 =
  let shfl1 : String -> String -> PtxState -> PtxState
      shfl1 d a = insn ("shfl.sync." ++ mode ++ ".b32 " ++ d ++ ", " ++ a ++ ", "
                        ++ lane32 ++ ", " ++ clamp ++ ", " ++ mask ++ ";")
  in case sc of
       PSBool =>
         let (b0, s1) = rB32 st0; (b1, s2) = rB32 s1
         in op3 "setp.ne.u32" dst b1 "0"
            $ shfl1 b1 b0 $ selp ".u32" b0 "1" "0" src s2
       PSInt W64 _ => shfl64 shfl1 st0
       PSFloat PF64 => shfl64 shfl1 st0
       PSFloat _ => shflB32 shfl1 st0
       _ => shfl1 dst src st0
  where
    shflB32 : (String -> String -> PtxState -> PtxState) -> PtxState -> PtxState
    shflB32 shfl1 s =
      let (b0, s1) = rB32 s; (b1, s2) = rB32 s1
      in mov ".b32" dst b1 (shfl1 b1 b0 (mov ".b32" b0 src s2))

    shfl64 : (String -> String -> PtxState -> PtxState) -> PtxState -> PtxState
    shfl64 shfl1 s =
      let (l0, h0, s1) = splitB64 src s
          (l1, s2) = rB32 s1; (h1, s3) = rB32 s2
      in joinB64 dst l1 h1 (shfl1 h1 h0 (shfl1 l1 l0 s3))

public export
emitWarpButterflyP : AcOp -> PtxScalarTy -> String -> PtxState -> Either PtxFault PtxState
emitWarpButterflyP ac sc acc st0 = foldlM step st0 (the (List Nat) [16, 8, 4, 2, 1])
  where
    step : PtxState -> Nat -> Either PtxFault PtxState
    step st off =
      let (peer, st1) = allocS (ptxScalarRegClass sc) st
          sPeer = emitShflSyncP "bfly" "0x1f" (show off) sc peer acc "0xffffffff" st1
      in emitCombineScalarP ac sc acc acc peer sPeer

-- Charge each shared declaration once. The plan owns allocation sizes;
-- emission cannot silently choose a different budget or opt into a larger CTA.
export
validatePtxBody : {p : GpuProfileId} -> (a : GpuArtifact p) -> PtxParams a -> PtxBody p a -> Either PtxFault Nat
validatePtxBody {p} a params plan = do
  let spec = artifactSpec a
      bill = boundBill (artifactLaunch a)
      lim = gpuLimits p
      width = lim.group.subgroupWidth
      bt = bill.blockX * bill.blockY * bill.blockZ
      (gx,gy,gz) = launchGridRules spec.launch
      slab = foldl (\acc, a => acc + alignUpNat a.bytes 16) 0 plan.sharedAllocs
  let Just sm = lim.sm | Nothing => Left PtxSmLimits
  unless (bill.clusterBlocks == 1 && all (\a => a.bytes > 0) plan.sharedAllocs)
     (Left (PtxCta bill.clusterBlocks))
  unless ((slab == bill.staticSharedBytes && bill.dynamicSharedBytes == 0)
       || (slab == bill.dynamicSharedBytes && bill.staticSharedBytes == 0 && slab > 0))
     (Left (PtxShared slab bill.staticSharedBytes bill.dynamicSharedBytes))
  checkGrid DimX gx bill.blockX
  checkGrid DimY gy bill.blockY
  checkGrid DimZ gz bill.blockZ
  case plan.remainderMode of
    RemTcGen05Tile n k =>
      unless (bt == 128 && bill.blockX == bt && bill.tmemCols >= n && natMod k 16 == 0)
         (Left (PtxTmemTile bt bill.tmemCols))
    _ => unless (bill.tmemCols == 0) (Left (PtxTmem bill.tmemCols))
  pure (ptxMaxRegsForWarps sm (natCeilDiv bt width))
  where
    checkGrid : GridDim -> GridAxisRule -> Nat -> Either PtxFault ()
    checkGrid ax (AxisConst n) width =
      unless (n <= maxGroups p ax width) (Left (PtxGrid ax n))
    checkGrid ax (AxisParamDiv sl d _) width = do
      let matches = case plan.remainderMode of
            RemExtentBounds     => d == width
            RemWarpLockstepMask => ax == DimX && d * (gpuLimits p).group.subgroupWidth == width
            _                   => False
      unless (d >= 1 && matches) (Left (PtxDivisor ax d))
      let Just par = listNth sl (bindings params) | Nothing => Left (PtxDevice (MissingParam (artifactSpec a).name sl))
      let (RoleScalarArg, PSInt _ _) = (par.role, par.elemDtype) | _ => Left (PtxGridType sl)
      Right ()
