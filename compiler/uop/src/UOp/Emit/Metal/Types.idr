-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Metal type descriptors, reduction identities and source builder.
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
  name     : String
  zeroLit  : String
  bitWidth : Nat
  isSigned : Bool

public export
mslTyInfo : Ty -> MslTyInfo
mslTyInfo TBool               = MkMslTyInfo "bool"   "false"        8  False
mslTyInfo TF8E4M3             = MkMslTyInfo "uchar"  "uchar(0)"     8  False
mslTyInfo TF8E5M2             = MkMslTyInfo "uchar"  "uchar(0)"     8  False
mslTyInfo (TPacked4 _)        = MkMslTyInfo "uchar"  "uchar(0)"     8  False
mslTyInfo (TVec n el) =
  let ei = mslTyInfo el
      nm = if n == 2 || n == 3 || n == 4 then ei.name ++ show n else "array<" ++ ei.name ++ ", " ++ show n ++ ">"
  in MkMslTyInfo nm (nm ++ "(0)") (n * ei.bitWidth) ei.isSigned
mslTyInfo TF16                = MkMslTyInfo "half"   "half(0.0h)"   16 True
mslTyInfo TBF16               = MkMslTyInfo "bfloat" "bfloat(0.0f)" 16 True
mslTyInfo TF32                = MkMslTyInfo "float"  "0.0f"         32 True
mslTyInfo (TInt W8  Unsigned) = MkMslTyInfo "uchar"  "uchar(0)"     8  False
mslTyInfo (TInt W8  Signed)   = MkMslTyInfo "char"   "char(0)"      8  True
mslTyInfo (TInt W16 Unsigned) = MkMslTyInfo "ushort" "ushort(0)"    16 False
mslTyInfo (TInt W16 Signed)   = MkMslTyInfo "short"  "short(0)"     16 True
mslTyInfo (TInt W32 Unsigned) = MkMslTyInfo "uint"   "0u"           32 False
mslTyInfo (TInt W32 Signed)   = MkMslTyInfo "int"    "0"            32 True
mslTyInfo (TInt W64 Unsigned) = MkMslTyInfo "ulong"  "0ul"          64 False
mslTyInfo (TInt W64 Signed)   = MkMslTyInfo "long"   "0l"           64 True
mslTyInfo (TArray _ el)       = mslTyInfo el
mslTyInfo (TLArray _ el)      = mslTyInfo el
mslTyInfo _                   = MkMslTyInfo "uint"   "0u"           32 False

public export
mslIdentity : FoldIdentity -> Ty -> String
mslIdentity pad t =
  let i = mslTyInfo t
      nm = i.name
      ones = nm ++ "(~" ++ nm ++ "(0))"
      signedBound = \upper => case i.bitWidth of
        8  => if upper then "char(127)" else "char(-128)"
        16 => if upper then "short(32767)" else "short(-32768)"
        32 => if upper then "2147483647" else "(-2147483647 - 1)"
        _  => if upper then "9223372036854775807l" else "(-9223372036854775807l - 1l)"
  in case pad of
       AddZero => i.zeroLit
       NoBits => i.zeroLit
       NegativeZero => nm ++ "(-0.0f)"
       MulOne => nm ++ "(1)"
       AllBits => if t == TBool then "true" else ones
       DomainMax => if i.isSigned then signedBound True else ones
       DomainMin => if i.isSigned then signedBound False else i.zeroLit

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
  AcAdd => if step.stateTy == TF32 then "::idris_add(" ++ a ++ ", " ++ b ++ ")" else mslArithmetic step.stateTy "+" a b
  AcMul => if step.stateTy == TF32 then "::idris_mul(" ++ a ++ ", " ++ b ++ ")" else mslArithmetic step.stateTy "*" a b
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
paramAt : GpuKernelSpec p -> Nat -> Either String KernelParam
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
usesGrid2 : GpuKernelSpec p -> Bool
usesGrid2 spec = case spec.launch of
  MapTiledMma {} => True
  MapElement2D {} => True
  _ => False

public export
emitSignature : GpuKernelSpec p -> IndexedGraph -> Bool -> MetalState -> MetalState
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
bindRootParams : GpuKernelSpec p -> IndexedGraph -> MetalState -> MetalState
bindRootParams spec ig st0 =
  case findRgnM ig spec.body.root of
    Nothing => st0
    Just rr => foldl (\s, (a, p) => bindVar a.argId p.name s) st0 (zip rr.args spec.params)
