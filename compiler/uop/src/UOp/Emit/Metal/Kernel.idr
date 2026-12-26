-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Lower the admitted placement directly to one Metal 4 translation unit.
module UOp.Emit.Metal.Kernel

import Data.List
import Data.SortedSet as SS
import Data.Maybe
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.Emit.Metal.Expr
import UOp.Emit.Metal.Mma
import UOp.Emit.Metal.Reduce
import UOp.Emit.Metal.Types
import UOp.Op
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types

%default total

-- 1. Structured Region & Statement Lowering (Strictly Decreasing on Region Depth)

rangeHeader : GpuKernelSpec p -> RangeBinding -> String -> String -> List String
rangeHeader spec binding iv extent =
  let dim = \case ElementX => if usesGrid2 spec then "2.x" else ""
                  ElementY => "2.y"
      parallel = \coord => ["const long " ++ iv ++ " = long(" ++ coord ++ "); if (" ++ iv ++ " < " ++ extent ++ ") {"]
      serial = "for (long " ++ iv ++ " = 0l; " ++ iv ++ " < " ++ extent ++ "; ++" ++ iv ++ ") {"
  in case binding of
    PerThread (BindGlobal d) => parallel ("gid" ++ dim d)
    PerThread (BindLocal d) => parallel ("lid" ++ dim d)
    PerThread BindWarp => parallel "simd_lane"
    BindSeqLoop unroll => if unroll then ["#pragma unroll", serial] else [serial]

-- A switch, join or loop returns to the enclosing computation. It does
-- not create a new return destination.
data MetalExit = KernelExit | RangeExit RegionId | ReduceExit Reduction String

record MetalControl where
  constructor Control
  exitTo : MetalExit
  loops : List RegionId

declareM : RegionNode -> Nat -> MetalState -> Either String MetalState
declareM r indent st = do
  s <- foldlM alloc st r.args
  -- The join's parameters live across both scopes. The statements
  -- following its declaration are private to the first scope.
  pure (if r.kind == RgnJoin then emitLine indent "{" ({pendingJoins := (r.rgnId,s.emitted) :: s.pendingJoins} s) else s)
  where
    alloc : MetalState -> BlockArg -> Either String MetalState
    alloc s (MkBlockArg u TUnit _) = Right (bindVar u "0u" s)
    alloc s a = do
      -- A scalar local cannot carry a buffer's address space or strides.
      when (isArrayTy a.argTy) (Left "Metal cannot transfer buffers through block arguments")
      let v = "v" ++ show a.argId
      pure (bindVar a.argId v (emitLine indent (mslType a.argTy ++ " " ++ v ++ ";") s))

copyJumpArgsM : Nat -> List (BlockArg, UOpId) -> MetalState -> Either String MetalState
copyJumpArgsM _ [] s = Right s
copyJumpArgsM indent ((MkBlockArg _ TUnit _, _) :: rest) s = copyJumpArgsM indent rest s
copyJumpArgsM indent ((a, v) :: rest) s = do
  unless (isEmitted s a.argId && isEmitted s v) (Left "unbound Metal jump operand")
  let tmp = "next_v" ++ show a.argId
      save = "const " ++ mslType a.argTy ++ " " ++ tmp ++ " = " ++ nameOf s v ++ ";"
  next <- copyJumpArgsM indent rest (emitLine indent save s)
  pure (emitLine indent (nameOf s a.argId ++ " = " ++ tmp ++ ";") next)

mutual
  emitStmtsListM : GpuKernelSpec p -> IndexedGraph -> Nat -> List GpuSite -> Nat ->
                   MetalState -> Either String MetalState
  emitStmtsListM _ _ _ [] _ st = Right st
  emitStmtsListM spec ig depth (site :: rest) indent st = do
    st1 <- case site of
      BindLabel child => declareM child indent st
      EmitBinding n => emitStmtM spec ig depth n indent st
    emitStmtsListM spec ig depth rest indent st1

  -- A range or reduction introduces its own jump scope.
  emitBodyM : GpuKernelSpec p -> IndexedGraph -> Nat -> RegionId -> Nat -> MetalExit ->
              MetalState -> Either String MetalState
  emitBodyM spec ig depth rid indent out st = do
    s <- emitRegionM spec ig depth rid indent (Control out []) ({pendingJoins := []} st)
    pure ({pendingJoins := st.pendingJoins} s)

  emitReduceStepM : GpuKernelSpec p -> IndexedGraph -> Nat -> Reduction -> Nat ->
                    String -> MetalState -> Either String MetalState
  emitReduceStepM spec ig depth red indent acc =
    emitBodyM spec ig depth red.bodyId indent (ReduceExit red acc)

  emitStmtM : GpuKernelSpec p -> IndexedGraph -> Nat -> UOpNode -> Nat -> MetalState -> Either String MetalState
  emitStmtM _ _ Z _ _ _ = Left "region nesting exceeded graph region count"
  emitStmtM spec ig (S depth) nd indent st0 = do
    ready <- demandM spec.body ig indent nd.src st0
    let st = if nd.ty == TUnit then bindVar nd.nodeId "0u" ready else ready
    if gpuExpression nd then emitExpressionM ig indent nd st else case nd.instr of
      InstAlloc _ => do b <- scratchAt spec nd.nodeId; allocateScratch b indent st
      InstSync FenceThread => Right st
      InstSync FenceDevice => Left "Metal cannot represent a device ordering fence"
      InstSync FenceSystem => Left "Metal cannot represent a system ordering fence"
      InstSync ArriveWarp => Right (emitLine indent "simdgroup_barrier(mem_flags::mem_threadgroup);" st)
      InstSync ArriveCta => Right (emitLine indent "threadgroup_barrier(mem_flags::mem_threadgroup);" st)
      InstShuffle sm =>
        case nd.src of
          [valId, laneId] =>
            let vn = "v" ++ show nd.nodeId
                k = "uint(" ++ nameOf st laneId ++ ")"
                -- PTX returns the calling lane for a shift beyond the group.
                src = case sm of
                  ShflXor  => "simd_lane ^ " ++ k
                  ShflDown => "simd_lane + " ++ k ++ " < 32u ? simd_lane + " ++ k ++ " : simd_lane"
                  ShflUp   => "simd_lane >= " ++ k ++ " ? simd_lane - " ++ k ++ " : simd_lane"
                  _ => k
                rhs = "simd_shuffle(" ++ nameOf st valId ++ ", ushort(" ++ src ++ "))"
            in Right (bindVar nd.nodeId vn
                 (emitLine indent ("const " ++ mslType nd.ty ++ " " ++ vn ++ " = " ++ rhs ++ ";") st))
          _ => Left "shuffle expects (val, laneOrMask)"
      InstLoad =>
        case nd.src of
          [buf, ix] =>
            let vn = "v" ++ show nd.nodeId
            in Right (bindVar nd.nodeId vn
                        (emitLine indent ("const " ++ mslType nd.ty ++ " " ++ vn ++ " = "
                                          ++ nameOf st buf ++ "[" ++ nameOf st ix ++ "];") st))
          _ => Left "load expects (buf, idx)"
      InstStore =>
        case nd.src of
          [buf, ix, val] =>
            Right (emitLine indent (nameOf st buf ++ "[" ++ nameOf st ix ++ "] = " ++ nameOf st val ++ ";") st)
          _ => Left "store expects (buf, idx, val)"
      InstRange {} => do
        (binding, ext, body, p0) <- plannedRange spec nd
        let iv = "v" ++ show p0
            header = rangeHeader spec binding iv (nameOf st ext)
            st1 = emitLines indent header (bindVar p0 iv st)
        st2 <- emitBodyM spec ig depth body (S indent) (RangeExit body) st1
        Right (emitLine indent "}" st2)
      InstReduce {} => do
        (red, p0) <- plannedReduction spec nd
        let av = "v" ++ show nd.nodeId
            iv = "v" ++ show p0
            init = mslType red.accTy ++ " " ++ av ++ " = " ++ nameOf st red.seed ++ ";"
            header = rangeHeader spec (BindSeqLoop False) iv (nameOf st red.extent)
            st1 = emitLines indent (init :: header) (bindVar p0 iv st)
        st2 <- emitReduceStepM spec ig depth red (S indent) av st1
        Right (bindVar nd.nodeId av (emitLine indent "}" st2))
      _         => Left ("unsupported statement op in Metal kernel: " ++ opName nd.op)

  emitSwitchArmsM : GpuKernelSpec p -> IndexedGraph -> Nat -> Nat -> MetalControl ->
                    List (RegionId, List Integer) -> MetalState -> Either String MetalState
  emitSwitchArmsM _ _ _ _ _ [] st = Right st
  emitSwitchArmsM spec ig depth indent control ((tgt, keys) :: rest) st0 = do
    let st1 = emitLine indent "{" (emitLines indent (map (\key => "case " ++ show key ++ ":") keys) st0)
    st2 <- emitRegionM spec ig depth tgt (S indent) control st1
    let st3 = emitLine indent "} break;" st2
    emitSwitchArmsM spec ig depth indent control rest st3

  flushPendingJoinsM : GpuKernelSpec p -> IndexedGraph -> Nat -> Nat -> Nat -> MetalControl ->
                       MetalState -> Either String MetalState
  flushPendingJoinsM _ _ Z mark _ _ st =
    if length st.pendingJoins <= mark then Right st else Left "unemitted Metal join"
  flushPendingJoinsM spec ig (S d') joinMark indent control st0 =
    if length st0.pendingJoins <= joinMark then Right st0
    else case st0.pendingJoins of
      [] => Right st0
      ((jid, scope) :: rest) => do
        let st1 = emitLine indent ("} if (dest_r == " ++ show jid ++ "ul) {") ({ pendingJoins := rest, emitted := scope } st0)
        st2 <- emitRegionM spec ig d' jid (S indent) control st1
        let st3 = emitLine indent "}" st2
        flushPendingJoinsM spec ig d' joinMark indent control st3

  emitRegionM : GpuKernelSpec p -> IndexedGraph -> Nat -> RegionId -> Nat -> MetalControl ->
                MetalState -> Either String MetalState
  emitRegionM _ _ Z _ _ _ _ = Left "region nesting exceeded graph region count"
  emitRegionM spec ig (S depth) rgnId indent control st0 =
    case findRgnM ig rgnId of
      Nothing => Left "missing region"
      Just rn => do
        let joinMark = length st0.pendingJoins
        sites <- gpuSpine ig rn
        st1 <- emitStmtsListM spec ig depth sites indent st0
        case findNodeM ig rn.term of
          Nothing => Left "missing terminator"
          Just term => do
            ready <- demandM spec.body ig indent term.src st1
            st2 <- emitTermM spec ig depth rn term indent control ready
            end <- flushPendingJoinsM spec ig depth joinMark indent control st2
            pure ({emitted := st0.emitted} end)

  emitTermM : GpuKernelSpec p -> IndexedGraph -> Nat -> RegionNode -> UOpNode -> Nat -> MetalControl ->
              MetalState -> Either String MetalState
  emitTermM spec ig depth rn term indent control st =
    case term.instr of
      InstReturn =>
        case control.exitTo of
          KernelExit => case (ig.hasImplicitOut, term.src) of
            (False, _) => Right (emitLine indent "return;" st)
            (True, [rv]) =>
              let cond = if usesGrid2 spec then "(gid2.x == 0u && gid2.y == 0u)" else "(gid == 0u)"
              in Right (emitLines indent ["if " ++ cond ++ " { out_result[0] = " ++ nameOf st rv ++ "; }", "return;"] st)
            _ => Left "missing Metal kernel result"
          RangeExit rid => Right (finish rid st)
          ReduceExit red acc => do
            let [v] = term.src | _ => Left "missing Metal reduction result"
            let combine = acc ++ " = " ++ mslCombine red.step acc (nameOf st v) ++ ";"
            pure (finish red.bodyId (emitLine indent combine st))
      InstSwitch arms defR =>
        case term.src of
          [sc] => do
            let st1 = emitLine indent ("switch (" ++ nameOf st sc ++ ") {") st
            st2 <- emitSwitchArmsM spec ig depth indent control (gpuArms arms defR) st1
            let st3 = emitLine indent "default: {" st2
            st4 <- emitRegionM spec ig depth defR (S indent) control st3
            Right (emitLines indent ["} break;", "}"] st4)
          _ => Left "switch missing scrutinee or arms"
      InstJump dest => do
        edge <- gpuJump ig rn control.loops st.pendingJoins dest term.src
        copied <- copyJumpArgsM indent edge.moves st
        -- Metal has no goto. A transfer to an ancestor exits every
        -- intervening loop and skips joins until the destination matches.
        case edge.transfer of
          EnterLoop => do
            let opened = emitLine indent "do {" copied
            s <- emitRegionM spec ig depth dest (S indent) ({loops := dest :: control.loops} control) opened
            pure (emitLine indent ("} while (dest_r == " ++ show dest ++ "ul);") s)
          _ => Right (route dest copied)
      _ => Left ("unsupported terminator in Metal kernel: " ++ opName term.op)
    where
      route : RegionId -> MetalState -> MetalState
      route rid = emitLine indent ("dest_r = " ++ show rid ++ "ul;")

      finish : RegionId -> MetalState -> MetalState
      finish rid s = if null control.loops && null s.pendingJoins then s else route rid s

-- 2. Single-Kernel & Module Entrypoints

emitGeneralMetalKernel : GpuKernelSpec p -> IndexedGraph -> MetalState -> Either String MetalState
emitGeneralMetalKernel spec ig st0 =
  let fg    = spec.body
      depth = S (S (length fg.regions) * 3)
      st1   = emitSignature spec ig False st0
  in do
    let st = if any (not . null . (.decls)) fg.regions then emitLine 1 "ulong dest_r;" st1 else st1
    st2 <- emitRegionM spec ig depth fg.root 1 (Control KernelExit []) st
    Right (emitLine 0 "}" st2)

emitMetalKernel : GpuKernelSpec p -> Either String String
emitMetalKernel spec = do
  let ig = indexKernel spec
  metalPrecision ig spec.body
  let depth    = S (S (length spec.body.regions) * 3)
      stmtFn   = \nd, ind, s => emitStmtM spec ig depth nd ind s
      redStep  = emitReduceStepM spec ig depth
      st0      = emitLine 0 ("// " ++ spec.name ++ " " ++ formatLaunchDescriptor spec.launch) initMetalState
      resSt    : Either String MetalState
      resSt    = case spec.launch of
                   MapTiledMma _ => emitTensorMmaKernel spec st0
                   MapSingleGroup _ plan => emitMetalGroup spec ig plan Nothing stmtFn redStep st0
                   MapGroupPerRow _ _ rp rows plan => emitMetalGroup spec ig plan (Just (rp, rows)) stmtFn redStep st0
                   MapWarpPerRow _ _ rp rows wm => emitMetalWarp spec ig wm (Right (rp, rows)) stmtFn redStep st0
                   MapGlobalReduce _ out wm => emitMetalWarp spec ig wm (Left out) stmtFn redStep st0
                   _ => emitGeneralMetalKernel spec ig st0
  map finishMetalLines resSt

usesMPP : GpuKernelSpec p -> Bool
usesMPP spec = case spec.launch of
  MapTiledMma m => case m.engine of
    Metal4CoopMatrix => True
    _ => False
  _ => False

-- Metal can flush inputs and results. At biased exponent 26 even half
-- the gap below a power of two exceeds every subnormal. Unsigned offset
-- keeps zero pairs native. Smaller nonzero operands add in units of 2^-149.
-- Two normals with exponent sum >= 128 cannot underflow. Otherwise round
-- the doubled significand product once, at the coarser of 24 bits and 2^-149.
scalarMath : String
scalarMath = """
  inline float idris_lift(float a) {
      uint x = as_type<uint>(a), m = x & 0x7fffffffu;
      return as_type<float>(m < 0x800000u ? (x & 0x80000000u) | as_type<uint>(float(m)) : x + (149u << 23));
  }
  inline float idris_add(float a, float b) {
      if (max(as_type<uint>(a) << 1, as_type<uint>(b) << 1) - 1u >= (26u << 24) - 1u) return a + b;
      float r = idris_lift(a) + idris_lift(b);
      uint t = as_type<uint>(r);
      return as_type<float>((t << 1) < (150u << 24) ? (t & 0x80000000u) | uint(abs(r)) : t - (149u << 23));
  }
  inline float idris_mul(float a, float b) {
      uint x = as_type<uint>(a) & 0x7fffffffu, y = as_type<uint>(b) & 0x7fffffffu;
      uint e = x >> 23, f = y >> 23;
      if ((min(e, f) && e + f >= 128u) || max(x, y) > 0x7f800000u) return a * b;
      uint sign = (as_type<uint>(a) ^ as_type<uint>(b)) & 0x80000000u;
      if (!min(x, y)) return max(x, y) == 0x7f800000u ? a * b : as_type<float>(sign);
      if (max(x, y) == 0x7f800000u) return as_type<float>(sign | 0x7f800000u);
      ulong p = 2ul * ((x & 0x7fffffu) | (e ? 0x800000u : 0u)) * ((y & 0x7fffffu) | (f ? 0x800000u : 0u));
      int t = 152 - int(max(e, 1u) + max(f, 1u));
      int s = min(50, max(40 - int(clz(p)), t));
      uint q = uint((p + ((1ul << (s - 1)) - 1ul) + ((p >> s) & 1ul)) >> s);
      return as_type<float>(sign | (q + (uint(max(0, s - t)) << 23)));
  }
  // The involution orders signed zeros and subnormals. The group step
  // sees only numbers because each lane starts at the admitted infinite seed.
  inline int idris_order(int x) { return x < 0 ? x ^ 0x7fffffff : x; }
  template<class T> T idris_limit(T a, T b, bool low) {
      int x = as_type<int>(float(a)), y = as_type<int>(float(b));
      return (uint(x) << 1) > 0xff000000u ? b :
             (uint(y) << 1) > 0xff000000u || (idris_order(x) < idris_order(y)) == low ? a : b;
  }
  inline float idris_group(float a, bool low) {
      int i = idris_order(as_type<int>(a));
      return as_type<float>(idris_order(low ? simd_min(i) : simd_max(i)));
  }
  // Scale by an even power so sqrt can return a normal at the declared
  // width before any reciprocal. Floor and ceil only need the side of zero.
  template<class T> T idris_sqrt(T a) {
      float x = float(a);
      return T((as_type<uint>(x) << 1) < 0x1000000u ? sqrt(idris_lift(x) * 0.5f) * 0x1p-74f : sqrt(x));
  }
  inline float idris_integral(float x) {
      uint u = as_type<uint>(x);
      return as_type<float>((u << 1) - 1u < 0xffffffu ? u | 0x800000u : u);
  }
  // Over the bfloat domain every exp within four float ulps of a bfloat
  // midpoint is above it. Round the upper endpoint. Square in the low tail
  // to keep the exp input and output normal, with ample midpoint clearance.
  inline bfloat idris_exp(bfloat a) {
      float x = float(a), y = exp(x < -87.0f ? 0.5f * x : x);
      uint u = as_type<uint>(x < -87.0f ? idris_mul(y, y) : y);
      return isnan(x) ? a : as_type<bfloat>(ushort((u + 0x8004u) >> 16));
  }
  """

-- A single M5 module can contain both cooperative and SIMD-group products.
export
emitMetal : {p : GpuProfileId} -> {auto 0 apple : gpuBackend p = BackendMetal} ->
            List (GpuKernelSpec p) -> Either String String
emitMetal {p} kernels = do
  sources <- emitKernelBatch emitMetalKernel kernels
  let mpp = any usesMPP kernels
  Right $ "// " ++ show p ++ "\n#include <metal_stdlib>\n#include <metal_simdgroup>\n"
    ++ (if any (.usesTensorMma) kernels then "#include <metal_simdgroup_matrix>\n" else "")
    ++ (if mpp then "#include <metal_tensor>\n#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>\n" else "")
    ++ "#pragma clang fp contract(off)\nusing namespace metal;\n"
    ++ (if mpp then "using namespace mpp::tensor_ops;\n" else "")
    ++ (if any (\k => any (\n => isFloatTy n.ty) k.body.nodes) kernels then scalarMath ++ "\n" else "")
    ++ fastConcat sources
