-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Apple Metal Shading Language (MSL 3.2 / 4.0) type descriptors, reduction
||| identities, literal formatting, emitter configuration (`GpuMetalM2` vs
||| `GpuMetalM6` + `PlanMetal4Coop`), and pure `MetalState` builder.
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
mslIdentity : FoldIdentity -> Ty -> String
mslIdentity pad t =
  let i = mslTyInfo t
      nm = i.name
      ones = nm ++ "(~" ++ nm ++ "(0))"
  in case pad of
       AddZero => i.zeroLit
       NoBits => i.zeroLit
       NegativeZero => nm ++ "(-0.0f)"
       MulOne => nm ++ "(1)"
       AllBits => if t == TBool then "true" else ones
       DomainMax =>
         if not i.isSigned then ones
         else case i.bitWidth of
                8  => "char(127)"
                16 => "short(32767)"
                32 => "2147483647"
                _  => "9223372036854775807l"
       DomainMin =>
         if not i.isSigned then i.zeroLit
         else case i.bitWidth of
                8  => "char(-128)"
                16 => "short(-32768)"
                32 => "(-2147483647 - 1)"
                _  => "(-9223372036854775807l - 1l)"

-- Integer operations wrap at their declared width. Use unsigned arithmetic
-- at least as wide as uint so narrow operands cannot promote to signed int.
export
mslWrap : Ty -> ((String -> String) -> String) -> String
mslWrap ty@(TInt w s) expr =
  let word = if w == W64 then "ulong" else "uint"
      raw = expr (\a => word ++ "(" ++ a ++ ")")
      bits = case w of
        W8 => "uchar(" ++ raw ++ ")"
        W16 => "ushort(" ++ raw ++ ")"
        _ => raw
  in if s == Signed then "as_type<" ++ (mslTyInfo ty).name ++ ">(" ++ bits ++ ")" else bits
mslWrap _ expr = expr id

export
mslArithmetic : Ty -> String -> String -> String -> String
mslArithmetic ty op a b =
  mslWrap ty $ \word => "(" ++ word a ++ " " ++ op ++ " " ++ word b ++ ")"

export
mslCombine : ScalarStep -> String -> String -> String
mslCombine step a b = case step.operation of
  AcAdd => mslArithmetic step.stateTy "+" a b
  AcMul => mslArithmetic step.stateTy "*" a b
  AcMin => "min(" ++ a ++ ", " ++ b ++ ")"
  AcMax => "max(" ++ a ++ ", " ++ b ++ ")"
  AcAnd => "(" ++ a ++ " & " ++ b ++ ")"
  AcOr  => "(" ++ a ++ " | " ++ b ++ ")"
  AcXor => "(" ++ a ++ " ^ " ++ b ++ ")"

export
mslSimd : ScalarStep -> String -> String
mslSimd step a = case step.operation of
  AcAdd => mslWrap step.stateTy $ \word => "simd_sum(" ++ word a ++ ")"
  AcMul => mslWrap step.stateTy $ \word => "simd_product(" ++ word a ++ ")"
  AcMin => "simd_min(" ++ a ++ ")"
  AcMax => "simd_max(" ++ a ++ ")"
  AcAnd => "simd_and(" ++ a ++ ")"
  AcOr  => "simd_or(" ++ a ++ ")"
  AcXor => "simd_xor(" ++ a ++ ")"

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
    Nothing => traverse_ (traverse_ checkArg . (.args)) fg.regions
  where
    representable : Ty -> Bool
    representable TF64 = False
    representable TF8E4M3 = False
    representable TF8E5M2 = False
    representable (TVec _ el) = representable el
    representable (TArray _ el) = representable el
    representable (TLArray _ el) = representable el
    representable _ = True

    checkArg : BlockArg -> Either String ()
    checkArg arg = if representable arg.argTy then Right ()
                   else Left ("Metal cannot preserve the precision of argument v" ++ show arg.argId)

    invalid : UOpNode -> Bool
    invalid n = case n.instr of
      InstConst (CF64 _) => False
      _ => not (representable n.ty) || any (badSource n) n.src
      where
        badSource : UOpNode -> UOpId -> Bool
        badSource user u = case findNodeM ig u of
          Nothing => isNothing (findValueTyM ig u)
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

||| A cooperative tensor always targets the newer Metal profile. Its
||| source headers and the instruction selector consume this same choice.
public export
data MetalMmaPlan
  = PlanSimdgroup MetalCodegenTier TileRasterOrder
  | PlanMetal4Coop TileRasterOrder

public export
Eq MetalMmaPlan where
  PlanSimdgroup a r1 == PlanSimdgroup b r2 = a == b && r1 == r2
  PlanMetal4Coop r1 == PlanMetal4Coop r2 = r1 == r2
  _                 == _                 = False

public export
record MetalEmitConfig where
  constructor MkMetalEmitConfig
  mmaPlan       : MetalMmaPlan
  emitResidency : Bool

public export
defaultMetalM2Config : MetalEmitConfig
defaultMetalM2Config =
  MkMetalEmitConfig (PlanSimdgroup GpuMetalM2 RasterLinear) False

public export
defaultMetalM6Config : MetalEmitConfig
defaultMetalM6Config =
  MkMetalEmitConfig (PlanSimdgroup GpuMetalM6 (RasterSerpentineM 31)) True

public export
metal4CoopTensorConfig : MetalEmitConfig
metal4CoopTensorConfig =
  MkMetalEmitConfig (PlanMetal4Coop RasterLinear) True

public export
record MetalState where
  constructor MkMetalState
  linesRev      : List String
  varMap        : SM.SortedMap UOpId String
  emitted       : SS.SortedSet UOpId
  pendingJoins  : List PendingJoin

public export
initMetalState : MetalState
initMetalState = MkMetalState [] SM.empty SS.empty []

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
paramAt : GpuKernelSpec -> Nat -> Either String KernelParam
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

export
usesGrid2 : GpuKernelSpec -> Bool
usesGrid2 spec = case spec.launch of
  MapTiledMma {} => True
  MapElement2D {} => True
  _ => False

public export
emitSignature : GpuKernelSpec -> IndexedGraph -> Bool -> MetalState -> MetalState
emitSignature spec ig includeGridSize st0 =
  let st2 = emitLine 0 ("kernel void " ++ spec.name ++ "(") st0
      (pArgs, nextSlot) = mkParamArgs 0 spec.params
      impArgs = if ig.hasImplicitOut
                  then ["device " ++ (mslTyInfo spec.body.retTy).name
                        ++ "* out_result [[buffer(" ++ show nextSlot ++ ")]]"]
                  else []
      sfx = if usesGrid2 spec then "2" else ""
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
    mkParamArgs : Nat -> List KernelParam -> (List String, Nat)
    mkParamArgs idx [] = ([], idx)
    mkParamArgs idx (p :: ps) =
      let isBuf = isArrayTy p.ty
          qual  = if isBuf then (if p.access == ParamReadWrite then "device " else "device const ") else "constant "
          ptrS  = if isBuf then "* " else "& "
          arg   = qual ++ (mslTyInfo p.ty).name ++ ptrS ++ p.name ++ " [[buffer(" ++ show idx ++ ")]]"
          (rest, endI) = mkParamArgs (S idx) ps
      in (arg :: rest, endI)

-- Per-lane arrays are initialized at the lexical allocation site.
-- Published tiles have a checked writer for every visible cell.
export
allocateScratch : SharedBuffer -> Nat -> MetalState -> Either String MetalState
allocateScratch b indent st = do
  let sn = "s" ++ show b.node
      arr = (mslTyInfo b.ty).name ++ " " ++ sn ++ "[" ++ show b.count ++ "]"
  decl <- case b.space of
    LanePrivate => Right ("thread " ++ arr ++ " = {};")
    BlockTile => Right ("threadgroup " ++ arr ++ ";")
    LaneSlices _ => Left "PTX scratch layout in Metal"
  pure (bindVar b.node sn (emitLine indent decl st))

public export
bindRootParams : GpuKernelSpec -> IndexedGraph -> MetalState -> MetalState
bindRootParams spec ig st0 =
  case findRgnM ig spec.body.root of
    Nothing => st0
    Just rr => foldl (\s, (a, p) => bindVar a.argId p.name s) st0 (zip rr.args spec.params)
