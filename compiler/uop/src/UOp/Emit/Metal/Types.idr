-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Apple Metal Shading Language (MSL 3.2 / 4.0) type descriptors, reduction
||| identities, literal formatting, emitter configuration (`GpuMetalM2` vs
||| `GpuMetalM6` + `ModeMetal4CoopTensor`), and pure `MetalState` builder.
module UOp.Emit.Metal.Types

import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.ExtSym
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

-- 1. Metal Scalar Type Info, Identities, and SIMDgroup Combinators

public export
record MslTyInfo where
  constructor MkMslTyInfo
  name                  : String
  zeroLit               : String
  bitWidth              : Nat
  isFloat               : Bool
  isInt                 : Bool
  isSigned              : Bool
  supportsSimdIntrinsic : Bool

public export
record MslScalarLayout where
  constructor MkMslScalarLayout
  name     : String
  zeroLit  : String
  bitWidth : Nat
  isFloat  : Bool
  isInt    : Bool
  isSigned : Bool

public export
mslScalarLayout : Ty -> MslScalarLayout
mslScalarLayout TBool               = MkMslScalarLayout "bool"   "false"        8  False False False
mslScalarLayout TF8E4M3             = MkMslScalarLayout "uchar"  "uchar(0)"     8  False True  False
mslScalarLayout TF8E5M2             = MkMslScalarLayout "uchar"  "uchar(0)"     8  False True  False
mslScalarLayout (TPacked4 _)        = MkMslScalarLayout "uchar"  "uchar(0)"     8  False True  False
mslScalarLayout (TVec n el)         =
  let ei = mslScalarLayout el
      nm = if n == 2 || n == 3 || n == 4 then ei.name ++ show n else "array<" ++ ei.name ++ ", " ++ show n ++ ">"
  in MkMslScalarLayout nm (nm ++ "(0)") (n * ei.bitWidth) ei.isFloat ei.isInt ei.isSigned
mslScalarLayout TF16                = MkMslScalarLayout "half"   "half(0.0h)"   16 True  False True
mslScalarLayout TBF16               = MkMslScalarLayout "bfloat" "bfloat(0.0f)" 16 True  False True
mslScalarLayout TF32                = MkMslScalarLayout "float"  "0.0f"         32 True  False True
mslScalarLayout (TInt W8  Unsigned) = MkMslScalarLayout "uchar"  "uchar(0)"     8  False True  False
mslScalarLayout (TInt W8  Signed)   = MkMslScalarLayout "char"   "char(0)"      8  False True  True
mslScalarLayout (TInt W16 Unsigned) = MkMslScalarLayout "ushort" "ushort(0)"    16 False True  False
mslScalarLayout (TInt W16 Signed)   = MkMslScalarLayout "short"  "short(0)"     16 False True  True
mslScalarLayout (TInt W32 Unsigned) = MkMslScalarLayout "uint"   "0u"           32 False True  False
mslScalarLayout (TInt W32 Signed)   = MkMslScalarLayout "int"    "0"            32 False True  True
mslScalarLayout (TInt W64 Unsigned) = MkMslScalarLayout "ulong"  "0ul"          64 False True  False
mslScalarLayout (TInt W64 Signed)   = MkMslScalarLayout "long"   "0l"           64 False True  True
mslScalarLayout (TArray _ el)       = mslScalarLayout el
mslScalarLayout (TLArray _ el)      = mslScalarLayout el
mslScalarLayout _                   = MkMslScalarLayout "uint"   "0u"           32 False True  False

||| Metal type descriptor whose `supportsSimdIntrinsic` delegates directly to
||| `UOp.Emit.GpuCommon.tySupportsWarpSimdCombine BackendMetal` so SIMD
||| capability has one authority and can never drift across `Ty` constructors.
public export
mslTyInfo : Ty -> MslTyInfo
mslTyInfo ty =
  let s = mslScalarLayout ty
  in MkMslTyInfo s.name s.zeroLit s.bitWidth s.isFloat s.isInt s.isSigned
                 (tySupportsWarpSimdCombine BackendMetal ty)

||| Erased compile-time witness that `(mslTyInfo ty).supportsSimdIntrinsic`
||| agrees with `tySupportsWarpSimdCombine BackendMetal ty` on every `Ty`.
public export
0 mslTyInfoSimdMatchesAuthority : (ty : Ty) ->
  (mslTyInfo ty).supportsSimdIntrinsic = tySupportsWarpSimdCombine BackendMetal ty
mslTyInfoSimdMatchesAuthority _ = Refl

public export
mslIdentity : AcOp -> Ty -> String
mslIdentity ac t =
  let i = mslTyInfo t
      nm = i.name
  in case ac of
       -- Adding +0 would change the sign of an all-negative-zero row.
       AcAdd => if i.isFloat then nm ++ "(-0.0f)" else i.zeroLit
       AcMul => nm ++ (if i.isFloat then "(1.0f)" else "(1)")
       AcAnd => if t == TBool then "true" else "~" ++ nm ++ "(0)"
       AcMin =>
         if i.isFloat then nm ++ "(INFINITY)"
         else if not i.isSigned then "~" ++ nm ++ "(0)"
         else case i.bitWidth of
                8  => "char(127)"
                16 => "short(32767)"
                32 => "2147483647"
                _  => "9223372036854775807l"
       AcMax =>
         if i.isFloat then nm ++ "(-INFINITY)"
         else if not i.isSigned then i.zeroLit
         else case i.bitWidth of
                8  => "char(-128)"
                16 => "short(-32768)"
                32 => "(-2147483647 - 1)"
                _  => "(-9223372036854775807l - 1l)"
       _ => i.zeroLit

public export
mslCombine : AcOp -> String -> String -> String
mslCombine AcAdd a b = "(" ++ a ++ " + " ++ b ++ ")"
mslCombine AcMul a b = "(" ++ a ++ " * " ++ b ++ ")"
mslCombine AcMin a b = "min(" ++ a ++ ", " ++ b ++ ")"
mslCombine AcMax a b = "max(" ++ a ++ ", " ++ b ++ ")"
mslCombine AcAnd a b = "(" ++ a ++ " & " ++ b ++ ")"
mslCombine AcOr  a b = "(" ++ a ++ " | " ++ b ++ ")"
mslCombine AcXor a b = "(" ++ a ++ " ^ " ++ b ++ ")"

public export
mslSimdFn : AcOp -> String
mslSimdFn AcAdd = "simd_sum"
mslSimdFn AcMul = "simd_product"
mslSimdFn AcMin = "simd_min"
mslSimdFn AcMax = "simd_max"
mslSimdFn AcAnd = "simd_and"
mslSimdFn AcOr  = "simd_or"
mslSimdFn AcXor = "simd_xor"

public export
formatConstLit : ConstVal -> Ty -> String
formatConstLit (CBool True)  _  = "true"
formatConstLit (CBool False) _  = "false"
formatConstLit (CF64 bits)   _  = "as_type<float>(0x" ++ hexPad 8 (cast (f64BitsToF32Bits bits)) ++ "u)"
formatConstLit (CBits w s raw) ty =
  let i = mslTyInfo ty
  in if i.isSigned then
       let v = interpBits w Signed raw
       in case i.bitWidth of
            64 => if v == (-9223372036854775808) then "(-9223372036854775807l - 1l)" else show v ++ "l"
            32 => if v == (-2147483648) then "(-2147483647 - 1)" else show v
            _  => i.name ++ "(" ++ show v ++ ")"
     else
       let uv = interpBits w Unsigned raw
       in case i.bitWidth of
            64 => show uv ++ "ul"
            32 => show uv ++ "u"
            _  => i.name ++ "(" ++ show uv ++ "u)"
formatConstLit _ _ = "0u"

-- Metal has no FP64 arithmetic or storage. A constant may cross this
-- boundary only through an explicit narrowing. For smaller destinations
-- require the first cast through F32 to be exact, avoiding double rounding.
export
metalPrecision : IndexedGraph -> FnGraph -> Either String ()
metalPrecision ig fg =
  case find invalid fg.nodes of
    Just n => Left ("Metal cannot preserve the precision of v" ++ show n.nodeId
                    ++ " (" ++ show n.ty ++ ") in " ++ fg.fnName)
    Nothing => Right ()
  where
    representable : Ty -> Bool
    representable TF64 = False
    representable TF8E4M3 = False
    representable TF8E5M2 = False
    representable (TVec _ el) = representable el
    representable (TArray _ el) = representable el
    representable (TLArray _ el) = representable el
    representable _ = True

    invalid : UOpNode -> Bool
    invalid n = case n.instr of
      InstConst (CF64 _) => False
      _ => not (representable n.ty) || any (badSource n) n.src
      where
        badSource : UOpNode -> UOpId -> Bool
        badSource user u = case findNodeM ig u of
          Nothing => True
          Just source => case source.instr of
            InstConst (CF64 bits) =>
              let exp = (bits `shiftR` 52) .&. 0x7FF
                  exact = (bits .&. 0x7FFFFFFFFFFFFFFF) == 0 ||
                          (exp >= 897 && exp <= 1150 && (bits .&. 0x1FFFFFFF) == 0)
              in user.instr /= InstCast CastNumNarrow ||
                 not (user.ty == TF32 || ((user.ty == TF16 || user.ty == TBF16) && exact))
            _ => False

-- 2. Metal Emitter Configuration & Pure State

||| Closed 2D threadgroup tile rasterization order for SLC/L2 cache locality.
||| - `RasterLinear`: identity `(tgid2.y, tgid2.x)` letting Apple Silicon's
|||   hardware 2D rasterizer schedule tiles directly.
||| - `RasterSerpentineM bandMinus1`: serpentine row-band swizzle of strictly
|||   positive height `S bandMinus1` (zero band height unrepresentable by type),
|||   activating when `num_m > bandHeight` to keep each `A` row-band resident
|||   in SLC while reversing `B` column sweep direction at band boundaries.
public export
data TileRasterOrder
  = RasterLinear
  | RasterSerpentineM Nat

public export
Eq TileRasterOrder where
  RasterLinear        == RasterLinear        = True
  RasterSerpentineM a == RasterSerpentineM b = a == b
  _                   == _                   = False

||| Closed MMA lowering plan pairing each backend mode strictly with the
||| parameters meaningful to it.
public export
data MetalMmaPlan
  = PlanSimdgroup TileRasterOrder
  | PlanMetal4Coop TileRasterOrder

public export
Eq MetalMmaPlan where
  PlanSimdgroup r1  == PlanSimdgroup r2  = r1 == r2
  PlanMetal4Coop r1 == PlanMetal4Coop r2 = r1 == r2
  _                 == _                 = False

public export
mmaModeOf : MetalMmaPlan -> MetalMmaMode
mmaModeOf (PlanSimdgroup _)  = ModeSimdgroupMatrix
mmaModeOf (PlanMetal4Coop _) = ModeMetal4CoopTensor

public export
record MetalEmitConfig where
  constructor MkMetalEmitConfig
  tier          : MetalTier
  mmaPlan       : MetalMmaPlan
  emitResidency : Bool

public export
defaultMetalM2Config : MetalEmitConfig
defaultMetalM2Config =
  MkMetalEmitConfig GpuMetalM2 (PlanSimdgroup RasterLinear) False

public export
defaultMetalM6Config : MetalEmitConfig
defaultMetalM6Config =
  MkMetalEmitConfig GpuMetalM6 (PlanSimdgroup (RasterSerpentineM 31)) True

public export
metal4CoopTensorConfig : MetalEmitConfig
metal4CoopTensorConfig =
  MkMetalEmitConfig GpuMetalM6 (PlanMetal4Coop RasterLinear) True

public export
record MetalState where
  constructor MkMetalState
  linesRev      : List String
  varMap        : SM.SortedMap UOpId String
  emitted       : SS.SortedSet UOpId
  views         : SM.SortedMap UOpId ArrayViewInfo
  pendingJoins  : List RegionId

public export
initMetalState : MetalState
initMetalState = MkMetalState [] SM.empty SS.empty SM.empty []

public export
indentStr : Nat -> String
indentStr Z     = ""
indentStr (S k) = "  " ++ indentStr k

public export
emitLine : Nat -> String -> MetalState -> MetalState
emitLine ind txt st = { linesRev := (indentStr ind ++ txt) :: st.linesRev } st

public export
emitLines : Nat -> List String -> MetalState -> MetalState
emitLines ind ls st = foldl (\s, l => emitLine ind l s) st ls

public export
bindVar : UOpId -> String -> MetalState -> MetalState
bindVar u nm st =
  { varMap  := SM.insert u nm st.varMap
  , emitted := SS.insert u st.emitted } st

public export
paramAt : GpuKernelSpec -> Nat -> Either String GpuKernelParam
paramAt spec idx = case listNth idx spec.params of
  Just param => Right param
  Nothing    => Left ("missing parameter " ++ show idx ++ " in Metal kernel " ++ spec.name)

public export
nameOf : MetalState -> UOpId -> String
nameOf st u = fromMaybe ("v" ++ show u) (SM.lookup u st.varMap)

public export
isEmitted : MetalState -> UOpId -> Bool
isEmitted st u = SS.contains u st.emitted

public export
finishMetalLines : MetalState -> String
finishMetalLines st = fastUnlines (reverse st.linesRev)

-- 3. Kernel Signature, Hoisted Threadgroup Allocations, and Parameter Binding

formatCommaArgs : List String -> List String
formatCommaArgs []        = []
formatCommaArgs [a]       = ["    " ++ a ++ ") {"]
formatCommaArgs (a :: as) = ("    " ++ a ++ ",") :: formatCommaArgs as

public export
emitSignature : GpuKernelSpec -> IndexedGraph -> Bool -> MetalState -> MetalState
emitSignature spec ig includeGridSize st0 =
  let st2 = emitLine 0 ("kernel void " ++ spec.name ++ "(") st0
      (pArgs, nextSlot) = mkParamArgs 0 spec.params
      impArgs = if ig.hasImplicitOut
                  then ["device " ++ (mslTyInfo spec.body.retTy).name
                        ++ "* out_result [[buffer(" ++ show nextSlot ++ ")]]"]
                  else []
      sfx = if ig.use2D then "2" else ""
      baseCoords : List (String, String) =
        [ ("gid", "thread_position_in_grid")
        , ("lid", "thread_position_in_threadgroup")
        , ("tgid", "threadgroup_position_in_grid")
        , ("tg_size", "threads_per_threadgroup")
        ]
      coords = if includeGridSize
                 then baseCoords ++ [("grid_size", "threads_per_grid")]
                 else baseCoords
      cArgs = map (\(nm, attr) => "uint" ++ sfx ++ " " ++ nm ++ sfx ++ " [[" ++ attr ++ "]]") coords
      sgArgs = [ "uint simd_lane [[thread_index_in_simdgroup]]"
               , "uint simd_id [[simdgroup_index_in_threadgroup]]" ]
      allArgs = pArgs ++ impArgs ++ cArgs ++ sgArgs
  in emitLines 0 (formatCommaArgs allArgs) st2
  where
    mkParamArgs : Nat -> List GpuKernelParam -> (List String, Nat)
    mkParamArgs idx [] = ([], idx)
    mkParamArgs idx (p :: ps) =
      let isBuf = isArrayTy p.ty
          qual  = if isBuf then (if p.access == ParamReadWrite then "device " else "device const ") else "constant "
          ptrS  = if isBuf then "* " else "& "
          arg   = qual ++ (mslTyInfo p.ty).name ++ ptrS ++ p.name ++ " [[buffer(" ++ show idx ++ ")]]"
          (rest, endI) = mkParamArgs (S idx) ps
      in (arg :: rest, endI)

public export
emitHoistedLocalAllocs : List SharedBuffer -> MetalState -> MetalState
emitHoistedLocalAllocs bs st0 = foldl step st0 bs
  where
    step : MetalState -> SharedBuffer -> MetalState
    step st b =
      let sn = "s" ++ show b.node
          decl = "threadgroup " ++ (mslTyInfo b.ty).name ++ " " ++ sn ++ "[" ++ show b.count ++ "];"
      in bindVar b.node sn (emitLine 1 decl st)

public export
bindRootParams : GpuKernelSpec -> IndexedGraph -> MetalState -> MetalState
bindRootParams spec ig st0 =
  case findRgnM ig spec.body.root of
    Nothing => st0
    Just rr => foldl step st0 rr.params
  where
    step : MetalState -> UOpId -> MetalState
    step st pid =
      case findNodeM ig pid of
        Just pn => case pn.arg of
          ArgParamSlot sl _ =>
            case listNth sl spec.params of
              Just p  => bindVar pid p.name st
              Nothing => st
          _ => st
        Nothing => st
