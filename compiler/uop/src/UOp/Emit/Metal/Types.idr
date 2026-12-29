-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Metal type spelling, reduction identities and source builder.
module UOp.Emit.Metal.Types

import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.ExtSym
import UOp.Op
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

public export
data MetalFault
  = MetalDevice DeviceFault
  | MetalPrecision UOpId Ty String
  | MetalArgPrecision UOpId Ty
  | MetalBufferArg UOpId Ty
  | MetalIntegerOperand UOpId Ty
  | MetalFence UOpId Sync
  | MetalKernelResult UOpId Nat
  | MetalReduceResult UOpId Nat
  | MetalBf16Fma UOpId
  | MetalScratchLayout UOpId Nat
  | MetalMmaInputs Ty Ty Ty

public export
Show MetalFault where
  show (MetalDevice e) = show e
  show (MetalPrecision u ty fn) = "Metal cannot preserve the precision of v" ++ show u ++ " (" ++ show ty ++ ") in " ++ fn
  show (MetalArgPrecision u ty) = "Metal cannot preserve the precision of argument v" ++ show u ++ " (" ++ show ty ++ ")"
  show (MetalBufferArg u ty) = "Metal cannot transfer buffer " ++ show ty ++ " through block argument v" ++ show u
  show (MetalIntegerOperand u ty) = "expected an integer operand at v" ++ show u ++ ", got " ++ show ty
  show (MetalFence u scope) = "Metal cannot represent " ++ show scope ++ " at v" ++ show u
  show (MetalKernelResult u n) = "Metal kernel expects one result at v" ++ show u ++ ", got " ++ show n
  show (MetalReduceResult u n) = "Metal reduction expects one result at v" ++ show u ++ ", got " ++ show n
  show (MetalBf16Fma u) = "unsupported Metal BF16 FMA: no single-rounding overload at v" ++ show u
  show (MetalScratchLayout u n) = "PTX scratch layout in Metal at v" ++ show u ++ " with " ++ show n ++ " lanes"
  show (MetalMmaInputs ty a b) = "Metal MMA expects " ++ show ty ++ " inputs, got " ++ show a ++ " and " ++ show b

export
metalArity : UOpNode -> MetalFault
metalArity n = MetalDevice (BadArity n.nodeId n.op (length n.src))

export
mslType : Ty -> String
mslType TBool = "bool"
mslType TF8E4M3 = "uchar"
mslType TF8E5M2 = "uchar"
mslType (TPacked4 _) = "uchar"
mslType (TVec n el) =
  let t = mslType el
  in if n == 2 || n == 3 || n == 4 then t ++ show n else "array<" ++ t ++ ", " ++ show n ++ ">"
mslType TF16 = "half"
mslType TBF16 = "bfloat"
mslType TF32 = "float"
mslType (TInt w s) = (if s == Unsigned then "u" else "") ++ case w of
  W8 => "char"
  W16 => "short"
  W32 => "int"
  W64 => "long"
mslType (TArray _ el) = mslType el
mslType (TLArray _ el) = mslType el
mslType _ = "uint"

public export
mslIdentity : FoldIdentity -> Ty -> String
mslIdentity pad t =
  let nm = mslType t
      zero = nm ++ "(0)"
      ones = nm ++ "(~" ++ zero ++ ")"
      bound = \upper => case t of
        TInt W8 Signed => if upper then "char(127)" else "char(-128)"
        TInt W16 Signed => if upper then "short(32767)" else "short(-32768)"
        TInt W32 Signed => if upper then "2147483647" else "(-2147483647 - 1)"
        TInt W64 Signed => if upper then "9223372036854775807l" else "(-9223372036854775807l - 1l)"
        _ => if upper then ones else zero
  in case pad of
       AddZero => zero
       NoBits => zero
       NegativeZero => nm ++ "(-0.0f)"
       MulOne => nm ++ "(1)"
       AllBits => if t == TBool then "true" else ones
       DomainMax => bound True
       DomainMin => bound False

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
  in if s == Signed then "as_type<" ++ mslType ty ++ ">(" ++ bits ++ ")" else bits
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
  AcMin => if isFloatTy step.stateTy then "::idris_limit(" ++ a ++ ", " ++ b ++ ", true)" else "min(" ++ a ++ ", " ++ b ++ ")"
  AcMax => if isFloatTy step.stateTy then "::idris_limit(" ++ a ++ ", " ++ b ++ ", false)" else "max(" ++ a ++ ", " ++ b ++ ")"
  AcAnd => "(" ++ a ++ " & " ++ b ++ ")"
  AcOr  => "(" ++ a ++ " | " ++ b ++ ")"
  AcXor => "(" ++ a ++ " ^ " ++ b ++ ")"

export
mslSimd : ScalarStep -> String -> String
mslSimd step a = case step.operation of
  AcAdd => mslWrap step.stateTy $ \word => "simd_sum(" ++ word a ++ ")"
  AcMul => mslWrap step.stateTy $ \word => "simd_product(" ++ word a ++ ")"
  AcMin => if step.stateTy == TF32 then "::idris_group(" ++ a ++ ", true)" else "simd_min(" ++ a ++ ")"
  AcMax => if step.stateTy == TF32 then "::idris_group(" ++ a ++ ", false)" else "simd_max(" ++ a ++ ")"
  AcAnd => "simd_and(" ++ a ++ ")"
  AcOr  => "simd_or(" ++ a ++ ")"
  AcXor => "simd_xor(" ++ a ++ ")"

export
formatConstLit : ConstVal -> String
formatConstLit (CBool b) = if b then "true" else "false"
formatConstLit (CF64 bits) = "as_type<float>(0x" ++ hexPad 8 (cast (f64BitsToF32Bits bits)) ++ "u)"
formatConstLit (CBits w s raw) =
  let v = interpBits w s raw
      lit = show v ++ (if s == Signed then "" else "u")
  in case w of
       W64 => if v == (-9223372036854775808) then mslIdentity DomainMin (TInt w s) else lit ++ "l"
       W32 => if v == (-2147483648) then mslIdentity DomainMin (TInt w s) else lit
       _ => mslType (TInt w s) ++ "(" ++ lit ++ ")"
formatConstLit _ = "0u"

-- Metal has no FP64 arithmetic or storage. A constant may cross this
-- boundary only through an explicit narrowing. For smaller destinations
-- require the first cast through F32 to be exact, avoiding double rounding.
metalPrecision : GpuKernelSpec p -> Either MetalFault ()
metalPrecision spec =
  case find invalid spec.body.nodes of
    Just n => Left (MetalPrecision n.nodeId n.ty spec.body.fnName)
    Nothing => traverse_ (traverse_ checkArg . (.args)) spec.body.regions
  where
    representable : Ty -> Bool
    representable TUnit          = True
    representable TBool          = True
    representable (TInt _ _)     = True
    representable TF16           = True
    representable TBF16          = True
    representable TF32           = True
    representable (TVec _ el)    = representable el
    representable (TArray _ el)  = representable el
    representable (TLArray _ el) = representable el
    representable _              = False

    checkArg : BlockArg -> Either MetalFault ()
    checkArg arg = if representable arg.argTy then Right ()
                   else Left (MetalArgPrecision arg.argId arg.argTy)

    invalid : UOpNode -> Bool
    invalid n = case n.instr of
      InstConst (CF64 _) => False
      _ => not (representable n.ty) || any (badSource n) n.src
      where
        badSource : UOpNode -> UOpId -> Bool
        badSource user u = case findNodeM (indexKernel spec) u of
          Nothing => isNothing (findValueTyM (indexKernel spec) u)
          Just source => case source.instr of
            InstConst (CF64 bits) =>
              let exp = (bits `shiftR` 52) .&. 0x7FF
                  -- Exact binary32 representation: zero, inf/nan, normals (exp 897..1150)
                  -- with low 29 mantissa bits zero, and subnormals (exp 874..896) with
                  -- low `29 + (897 - exp)` mantissa bits zero (covers all exact TBF16
                  -- subnormals exp 890..896).
                  subMask = if exp >= 874 && exp <= 896
                              then cast {to = Bits64} (bitShl W64 Unsigned 1 (926 - cast exp) - 1)
                              else 0x1FFFFFFF
                  exact = (bits .&. 0x7FFFFFFFFFFFFFFF) == 0 || exp == 2047 ||
                          (exp >= 897 && exp <= 1150 && (bits .&. 0x1FFFFFFF) == 0) ||
                          (exp >= 874 && exp <= 896 && (bits .&. subMask) == 0)
              in user.instr /= InstCast CastNumNarrow ||
                 not (user.ty == TF32 || ((user.ty == TF16 || user.ty == TBF16) && exact))
            _ => False


public export
record MetalState where
  constructor MkMetalState
  linesRev      : List String
  varMap        : SM.SortedMap UOpId String
  pendingJoins  : List (PendingJoin String)
  callsDot      : Bool

public export
initMetalState : MetalState
initMetalState = MkMetalState [] SM.empty [] False

public export
indentStr : Nat -> String
indentStr k = fastConcat (replicate k "  ")

public export
emitLine : Nat -> String -> MetalState -> MetalState
emitLine ind txt st = { linesRev := (indentStr ind ++ txt) :: st.linesRev } st

public export
emitLines : Nat -> List String -> MetalState -> MetalState
emitLines ind ls st = foldl (\s, l => emitLine ind l s) st ls

public export
bindVar : UOpId -> String -> MetalState -> MetalState
bindVar u nm st = { varMap := SM.insert u nm st.varMap } st

public export
paramAt : GpuKernelSpec p -> Nat -> Either MetalFault KernelParam
paramAt spec idx = case listNth idx spec.params of
  Just param => Right param
  Nothing    => Left (MetalDevice (MissingParam spec.name idx))

public export
lookupVarM : MetalState -> UOpId -> Either MetalFault String
lookupVarM st u = maybe (Left (MetalDevice (MissingValue u))) Right (SM.lookup u st.varMap)

public export
isEmitted : MetalState -> UOpId -> Bool
isEmitted st u = isJust (SM.lookup u st.varMap)

export
usesGrid2 : GpuKernelSpec p -> Bool
usesGrid2 spec = case spec.launch of
  MapTiledMma {} => True
  MapElement2D {} => True
  _ => False

export
beginMetal : {auto 0 apple : gpuBackend p = BackendMetal} -> GpuArtifact p -> Either MetalFault MetalState
beginMetal artifact = do
  let spec = artifactSpec artifact
  metalPrecision spec
  let ig = indexKernel spec
      nextSlot = length spec.params
      pArgs = zipWith param [0..nextSlot] spec.params
      impArgs = if ig.hasImplicitOut
                  then ["device " ++ mslType spec.body.retTy
                        ++ "* out_result [[buffer(" ++ show nextSlot ++ ")]]"]
                  else []
      sfx = if usesGrid2 spec then "2" else ""
      coords = [ ("gid", "thread_position_in_grid")
        , ("lid", "thread_position_in_threadgroup")
        , ("tgid", "threadgroup_position_in_grid")
        , ("tg_size", "threads_per_threadgroup") ]
      cArgs = map (\(nm, attr) => "uint" ++ sfx ++ " " ++ nm ++ sfx ++ " [[" ++ attr ++ "]]") coords
      sgArgs = [ "uint simd_lane [[thread_index_in_simdgroup]]"
               , "uint simd_id [[simdgroup_index_in_threadgroup]]" ]
      args = joinBy ",\n    " (pArgs ++ impArgs ++ cArgs ++ sgArgs)
      st = emitLine 0 ("kernel void " ++ spec.name ++ "(\n    " ++ args ++ ") {") initMetalState
  let Just rr = findRgnM ig spec.body.root | Nothing => Left (MetalDevice (MissingRegion spec.body.root))
  Right (foldl (\s, (a, p) => bindVar a.argId p.name s) st (zip rr.args spec.params))
  where
    param : Nat -> KernelParam -> String
    param idx p =
      let isBuf = isArrayTy p.ty
          qual  = if isBuf then (if isOutputParam p then "device " else "device const ") else "constant "
          ptrS  = if isBuf then "* " else "& "
      in qual ++ mslType p.ty ++ ptrS ++ p.name ++ " [[buffer(" ++ show idx ++ ")]]"

-- Per-lane arrays are initialized at the lexical allocation site.
-- Published tiles have a checked writer for every visible cell.
export
allocateScratch : SharedBuffer -> Nat -> MetalState -> Either MetalFault MetalState
allocateScratch b indent st = do
  let sn = "s" ++ show b.node
      arr = mslType b.ty ++ " " ++ sn ++ "[" ++ show b.count ++ "]"
  decl <- case b.space of
    LanePrivate => Right ("thread " ++ arr ++ " = {};")
    BlockTile => Right ("threadgroup " ++ arr ++ ";")
    LaneSlices threads => Left (MetalScratchLayout b.node threads)
  pure (bindVar b.node sn (emitLine indent decl st))
