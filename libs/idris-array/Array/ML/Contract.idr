-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Explicit numerical, placement, packing, target, and refusal contracts
||| for array-backed ML operations.
|||
||| Hardware targets and arithmetic policies are strictly orthogonal: choosing
||| a device never relaxes accumulation order, contraction, or precision.
module Array.ML.Contract

import Data.List
import Data.String

%default total

------------------------------------------------------------------------------
-- Element data types and staged precision contract
------------------------------------------------------------------------------

||| Scalar element representation for storage, decode, multiply, accumulation,
||| and output stages.
public export
data DType
  = F32
  | F16
  | BF16
  | F64
  | I64
  | I32

public export
Eq DType where
  F32  == F32  = True
  F16  == F16  = True
  BF16 == BF16 = True
  F64  == F64  = True
  I64  == I64  = True
  I32  == I32  = True
  _    == _    = False

||| Stable lowercase identifier used in plans and diagnostics.
public export
dtypeTag : DType -> String
dtypeTag F32  = "f32"
dtypeTag F16  = "f16"
dtypeTag BF16 = "bf16"
dtypeTag F64  = "f64"
dtypeTag I64  = "i64"
dtypeTag I32  = "i32"

public export
Show DType where
  show = dtypeTag

||| Storage size of one scalar element in bytes.
public export
dtypeBytes : DType -> Nat
dtypeBytes F32  = 4
dtypeBytes F16  = 2
dtypeBytes BF16 = 2
dtypeBytes F64  = 8
dtypeBytes I64  = 8
dtypeBytes I32  = 4

||| True for IEEE/brain floating-point scalar types.
public export
isFloatDType : DType -> Bool
isFloatDType F32  = True
isFloatDType F16  = True
isFloatDType BF16 = True
isFloatDType F64  = True
isFloatDType I64  = False
isFloatDType I32  = False

||| Explicit precision at every stage of a contraction or reduction so mixed-
||| precision storage, dequantization, multiplication, accumulation, and output
||| are never conflated or guessed from a device name.
public export
record PrecisionSpec where
  constructor MkPrecisionSpec
  storageDType : DType
  decodeDType  : DType
  mulDType     : DType
  accumDType   : DType
  outputDType  : DType

public export
Eq PrecisionSpec where
  a == b =
    a.storageDType == b.storageDType &&
    a.decodeDType  == b.decodeDType  &&
    a.mulDType     == b.mulDType     &&
    a.accumDType   == b.accumDType   &&
    a.outputDType  == b.outputDType

public export
Show PrecisionSpec where
  show p =
    "storage=" ++ dtypeTag p.storageDType ++
    ",decode=" ++ dtypeTag p.decodeDType  ++
    ",mul="    ++ dtypeTag p.mulDType     ++
    ",accum="  ++ dtypeTag p.accumDType   ++
    ",output=" ++ dtypeTag p.outputDType

||| Precision specification where every stage uses the same scalar type.
public export
uniformPrecision : DType -> PrecisionSpec
uniformPrecision dt = MkPrecisionSpec dt dt dt dt dt

public export
f32Precision : PrecisionSpec
f32Precision = uniformPrecision F32

public export
f64Precision : PrecisionSpec
f64Precision = uniformPrecision F64

||| Half-precision storage and product with explicit F32 accumulation.
public export
f16AccumF32Precision : PrecisionSpec
f16AccumF32Precision = MkPrecisionSpec F16 F16 F16 F32 F16

||| Brain-float storage and product with explicit F32 accumulation.
public export
bf16AccumF32Precision : PrecisionSpec
bf16AccumF32Precision = MkPrecisionSpec BF16 BF16 BF16 F32 BF16

||| Half-precision storage decoded to F32 before multiplication and output.
public export
f16DecodeF32Precision : PrecisionSpec
f16DecodeF32Precision = MkPrecisionSpec F16 F32 F32 F32 F32

||| Brain-float storage decoded to F32 before multiplication and output.
public export
bf16DecodeF32Precision : PrecisionSpec
bf16DecodeF32Precision = MkPrecisionSpec BF16 F32 F32 F32 F32

------------------------------------------------------------------------------
-- Arithmetic policy
------------------------------------------------------------------------------

||| Explicit opt-in relaxations permitted only under `RelaxedMma`.
||| Keeping these flags attached solely to `RelaxedMma` makes contradictory
||| policies such as strict ordering with approximate math unrepresentable.
public export
record RelaxedFlags where
  constructor MkRelaxedFlags
  allowApproxMath     : Bool
  allowScaleFactoring : Bool
  allowAccumWidening  : Bool

public export
Eq RelaxedFlags where
  a == b =
    a.allowApproxMath     == b.allowApproxMath     &&
    a.allowScaleFactoring == b.allowScaleFactoring &&
    a.allowAccumWidening  == b.allowAccumWidening

public export
Show RelaxedFlags where
  show f =
    "approx=" ++ show f.allowApproxMath ++
    ",scaleFactoring=" ++ show f.allowScaleFactoring ++
    ",accumWidening=" ++ show f.allowAccumWidening

||| Default relaxed tile flags: FMA and reduction reassociation only, with
||| approximate math, scale factoring, and implicit accumulator widening off.
public export
defaultRelaxedFlags : RelaxedFlags
defaultRelaxedFlags = MkRelaxedFlags False False False

||| User-visible floating-point transformation contract.
||| - `StrictOrder`: no FMA contraction, no reassociation, no approx math,
|||   no scale factoring, no implicit accumulator widening.
||| - `ContractOnly`: FMA contraction only; strict index reduction order.
||| - `ReassocOnly`: associative reduction reordering only; no FMA, approx,
|||   scale factoring, or implicit widening.
||| - `RelaxedMma`: explicit opt-in FMA + reduction reassociation for matrix
|||   tiles, plus explicit opt-in flags for approx math, scale factoring, and
|||   implicit accumulator widening.
public export
data ArithPolicy
  = StrictOrder
  | ContractOnly
  | ReassocOnly
  | RelaxedMma RelaxedFlags

public export
Eq ArithPolicy where
  StrictOrder    == StrictOrder    = True
  ContractOnly   == ContractOnly   = True
  ReassocOnly    == ReassocOnly    = True
  RelaxedMma a   == RelaxedMma b   = a == b
  _              == _              = False

||| Relaxed matrix-tile policy with extra relaxations disabled.
public export
relaxedMma : ArithPolicy
relaxedMma = RelaxedMma defaultRelaxedFlags

||| Relaxed matrix-tile policy with explicit per-relaxation opt-ins.
public export
relaxedMmaWith : (allowApproxMath, allowScaleFactoring, allowAccumWidening : Bool) -> ArithPolicy
relaxedMmaWith approx scale widen =
  RelaxedMma (MkRelaxedFlags approx scale widen)

public export
allowsFmaContraction : ArithPolicy -> Bool
allowsFmaContraction StrictOrder    = False
allowsFmaContraction ContractOnly   = True
allowsFmaContraction ReassocOnly    = False
allowsFmaContraction (RelaxedMma _) = True

public export
allowsReductionReassoc : ArithPolicy -> Bool
allowsReductionReassoc StrictOrder    = False
allowsReductionReassoc ContractOnly   = False
allowsReductionReassoc ReassocOnly    = True
allowsReductionReassoc (RelaxedMma _) = True

public export
allowsApproxMath : ArithPolicy -> Bool
allowsApproxMath (RelaxedMma f) = f.allowApproxMath
allowsApproxMath _              = False

public export
allowsScaleFactoring : ArithPolicy -> Bool
allowsScaleFactoring (RelaxedMma f) = f.allowScaleFactoring
allowsScaleFactoring _              = False

public export
allowsAccumWidening : ArithPolicy -> Bool
allowsAccumWidening (RelaxedMma f) = f.allowAccumWidening
allowsAccumWidening _              = False

public export
arithPolicyTag : ArithPolicy -> String
arithPolicyTag StrictOrder    = "strict_order"
arithPolicyTag ContractOnly   = "contract_only"
arithPolicyTag ReassocOnly    = "reassoc_only"
arithPolicyTag (RelaxedMma _) = "relaxed_mma"

public export
Show ArithPolicy where
  show StrictOrder    = "StrictOrder"
  show ContractOnly   = "ContractOnly"
  show ReassocOnly    = "ReassocOnly"
  show (RelaxedMma f) = "RelaxedMma(" ++ show f ++ ")"

------------------------------------------------------------------------------
-- Execution device target (strictly orthogonal to ArithPolicy)
------------------------------------------------------------------------------

||| Explicit target backend requested by the caller.
public export
data DeviceTarget
  = TargetCpuNative
  | TargetMetalApple
  | TargetMetalM5Ultra
  | TargetNvidiaSm86
  | TargetNvidiaSm100a
  | TargetNvidiaSm120a

public export
Eq DeviceTarget where
  TargetCpuNative    == TargetCpuNative    = True
  TargetMetalApple   == TargetMetalApple   = True
  TargetNvidiaSm86   == TargetNvidiaSm86   = True
  TargetMetalM5Ultra == TargetMetalM5Ultra = True
  TargetNvidiaSm100a == TargetNvidiaSm100a = True
  TargetNvidiaSm120a == TargetNvidiaSm120a = True
  _                  == _                  = False

public export
deviceTargetTag : DeviceTarget -> String
deviceTargetTag TargetCpuNative    = "cpu"
deviceTargetTag TargetMetalApple   = "metal-m2-max"
deviceTargetTag TargetMetalM5Ultra = "metal-m5-ultra"
deviceTargetTag TargetNvidiaSm86   = "sm_86"
deviceTargetTag TargetNvidiaSm100a = "sm_100a"
deviceTargetTag TargetNvidiaSm120a = "sm_120a"

public export
Show DeviceTarget where
  show = deviceTargetTag

------------------------------------------------------------------------------
-- Structured 4-field refusal
------------------------------------------------------------------------------

||| Closed taxonomy of why an ML contract, view, or dispatch was refused.
public export
data RefusalReason
  = UnsupportedShape
  | UnsupportedArithContract
  | UnsupportedTarget
  | CompileError
  | InvalidBounds

public export
Eq RefusalReason where
  UnsupportedShape         == UnsupportedShape         = True
  UnsupportedArithContract == UnsupportedArithContract = True
  UnsupportedTarget        == UnsupportedTarget        = True
  CompileError             == CompileError             = True
  InvalidBounds            == InvalidBounds            = True
  _                        == _                        = False

public export
refusalReasonTag : RefusalReason -> String
refusalReasonTag UnsupportedShape         = "unsupported_shape"
refusalReasonTag UnsupportedArithContract = "unsupported_arith_contract"
refusalReasonTag UnsupportedTarget        = "unsupported_target"
refusalReasonTag CompileError             = "compile_error"
refusalReasonTag InvalidBounds            = "invalid_bounds"

public export
Show RefusalReason where
  show = refusalReasonTag

||| Structured 4-field refusal: what failed, where, why (closed reason enum),
||| and concrete guidance for the caller.
public export
record Refusal where
  constructor MkRefusal
  what     : String
  whereLoc : String
  why      : RefusalReason
  guidance : String

public export
Eq Refusal where
  a == b =
    a.what     == b.what     &&
    a.whereLoc == b.whereLoc &&
    a.why      == b.why      &&
    a.guidance == b.guidance

public export
formatRefusal : Refusal -> String
formatRefusal r =
  "REFUSAL" ++
  " | why=" ++ refusalReasonTag r.why ++
  " | where=" ++ r.whereLoc ++
  " | what=" ++ r.what ++
  " | guidance=" ++ r.guidance

public export
Show Refusal where
  show = formatRefusal

||| Parse a CLI target string once at the boundary into a typed `DeviceTarget`.
public export
parseDeviceTarget : String -> Either Refusal DeviceTarget
parseDeviceTarget "cpu"   = Right TargetCpuNative
parseDeviceTarget "metal-m2-max" = Right TargetMetalApple
parseDeviceTarget "metal-m5-ultra" = Right TargetMetalM5Ultra
parseDeviceTarget "sm_86" = Right TargetNvidiaSm86
parseDeviceTarget "sm_100a" = Right TargetNvidiaSm100a
parseDeviceTarget "sm_120a" = Right TargetNvidiaSm120a
parseDeviceTarget other   =
  Left (MkRefusal
    ("unknown device target '" ++ other ++ "'")
    "Array.ML.Contract.parseDeviceTarget"
    UnsupportedTarget
    "Pass one of: cpu, metal-m2-max, metal-m5-ultra, sm_86, sm_100a, sm_120a.")

------------------------------------------------------------------------------
-- Memory placement and explicit packing policy
------------------------------------------------------------------------------

||| Lifetime and ownership role of a tensor buffer.
public export
data Placement
  = ResidentReadOnly
  | MutableState
  | CallerInput
  | CallerOutput
  | ScratchWorkspace

public export
Eq Placement where
  ResidentReadOnly == ResidentReadOnly = True
  MutableState     == MutableState     = True
  CallerInput      == CallerInput      = True
  CallerOutput     == CallerOutput     = True
  ScratchWorkspace == ScratchWorkspace = True
  _                == _                = False

public export
placementTag : Placement -> String
placementTag ResidentReadOnly = "resident_read_only"
placementTag MutableState     = "mutable_state"
placementTag CallerInput      = "caller_input"
placementTag CallerOutput     = "caller_output"
placementTag ScratchWorkspace = "scratch_workspace"

public export
Show Placement where
  show = placementTag

||| Explicit layout packing contract. Any prepacking must name its layout and
||| declare its exact extra byte cost rather than allocating hidden copies.
public export
data PackingPolicy
  = KeepStrided
  | ExplicitPrepack String Nat

public export
Eq PackingPolicy where
  KeepStrided           == KeepStrided           = True
  ExplicitPrepack a b   == ExplicitPrepack c d   = a == c && b == d
  _                     == _                     = False

public export
packingExtraBytes : PackingPolicy -> Nat
packingExtraBytes KeepStrided             = 0
packingExtraBytes (ExplicitPrepack _ ex)  = ex

public export
packingTag : PackingPolicy -> String
packingTag KeepStrided             = "keep_strided"
packingTag (ExplicitPrepack nm ex) = "explicit_prepack:" ++ nm ++ ":" ++ show ex

public export
Show PackingPolicy where
  show = packingTag
