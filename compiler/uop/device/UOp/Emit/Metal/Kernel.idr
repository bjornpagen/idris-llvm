-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Lower the admitted placement directly to one Metal 4 translation unit.
module UOp.Emit.Metal.Kernel

import Data.List
import Data.SortedMap as SM
import Data.String
import Data.Vect
import UOp.Arena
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

declareM : RegionNode -> Nat -> MetalState -> Either MetalFault MetalState
declareM r indent st = do
  s <- foldlM alloc st r.args
  -- The join's parameters live across both scopes. The statements
  -- following its declaration are private to the first scope.
  pure (if r.kind == RgnJoin then emitLine indent "{" ({pendingJoins := (r,s.varMap) :: s.pendingJoins} s) else s)
  where
    alloc : MetalState -> BlockArg -> Either MetalFault MetalState
    alloc s (MkBlockArg u TUnit _) = Right (bindVar u "0u" s)
    alloc s a = do
      -- A scalar local cannot carry a buffer's address space or strides.
      when (isArrayTy a.argTy) (Left (MetalBufferArg a.argId a.argTy))
      let v = "v" ++ show a.argId
      pure (bindVar a.argId v (emitLine indent (mslType a.argTy ++ " " ++ v ++ ";") s))

copyJumpArgsM : Nat -> List (BlockArg, UOpId) -> MetalState -> Either MetalFault MetalState
copyJumpArgsM _ [] s = Right s
copyJumpArgsM indent ((MkBlockArg _ TUnit _, _) :: rest) s = copyJumpArgsM indent rest s
copyJumpArgsM indent ((a, v) :: rest) s = do
  aNm <- lookupVarM s a.argId
  vNm <- lookupVarM s v
  let tmp = "next_v" ++ show a.argId
      save = "const " ++ mslType a.argTy ++ " " ++ tmp ++ " = " ++ vNm ++ ";"
  next <- copyJumpArgsM indent rest (emitLine indent save s)
  pure (emitLine indent (aNm ++ " = " ++ tmp ++ ";") next)

-- Batch only direct pairs of reads. No other statement, branch or
-- intermediate conversion can cross the ordered multiply and add.
dotLoads : IndexedGraph -> Reduction -> Maybe (UOpNode, UOpNode)
dotLoads ig red = do
  (TF32, AcAdd) <- pure (red.accTy, red.step.operation) | _ => Nothing
  r <- findRgnM ig red.bodyId
  Right [EmitBinding x, EmitBinding y] <- pure (gpuSpine ig r) | _ => Nothing
  ret <- findNodeM ig r.term
  (InstLoad, InstLoad, InstReturn, [v]) <- pure (x.instr, y.instr, ret.instr, ret.src) | _ => Nothing
  prod <- findNodeM ig v
  guard (prod.instr == InstAlu AluFMul && prod.src == [x.nodeId, y.nodeId]) $> (x,y)

emitLoadM : GpuArtifact p -> UOpNode -> Nat -> MetalState -> Either MetalFault MetalState
emitLoadM kernel nd indent st0 = do
  ready <- demandM kernel indent nd.src st0
  let [buf, ix] = nd.src | _ => Left (metalArity nd)
      v = "v" ++ show nd.nodeId
  bNm <- lookupVarM ready buf
  iNm <- lookupVarM ready ix
  Right (bindVar nd.nodeId v (emitLine indent ("const " ++ mslType nd.ty ++ " " ++ v ++ " = " ++ bNm ++ "[" ++ iNm ++ "];") ready))

metalCodegenOps : GpuArtifact p -> GpuCodegenOps MetalFault MetalState (Nat, MetalControl) String
metalCodegenOps kernel =
  let spec = artifactSpec kernel
      ig = indexKernel spec
      route : Nat -> RegionId -> MetalState -> MetalState
      route ind rid = emitLine ind ("dest_r = " ++ show rid ++ "ul;")
      finish : Nat -> MetalControl -> RegionId -> MetalState -> MetalState
      finish ind ctrl rid s = if null ctrl.loops && null s.pendingJoins then s else route ind rid s
  in MkGpuCodegenOps MetalDevice (\(_, ctrl) => ctrl.loops) (.pendingJoins)
       (\u => bindVar u "0u")
       (\nd, (ind, _) => emitExpressionM kernel ind nd)
       (\b, (ind, _) => allocateScratch b ind)
       (\uid, scope, (ind, _), st => case scope of
          ArriveWarp => Right (emitLine ind "simdgroup_barrier(mem_flags::mem_threadgroup);" st)
          ArriveCta  => Right (emitLine ind "threadgroup_barrier(mem_flags::mem_threadgroup);" st)
          _          => Left (MetalFence uid scope))
       (\nd, sm, valId, laneId, (ind, _), st => do
          lNm <- lookupVarM st laneId
          vNm <- lookupVarM st valId
          let k = "uint(" ++ lNm ++ ")"
              src = case sm of
                ShflXor  => "simd_lane ^ " ++ k
                ShflDown => "simd_lane + " ++ k ++ " < 32u ? simd_lane + " ++ k ++ " : simd_lane"
                ShflUp   => "simd_lane >= " ++ k ++ " ? simd_lane - " ++ k ++ " : simd_lane"
                _        => k
              v = "v" ++ show nd.nodeId
          Right (bindVar nd.nodeId v (emitLine ind ("const " ++ mslType nd.ty ++ " " ++ v ++ " = simd_shuffle(" ++ vNm ++ ", ushort(" ++ src ++ "));") st)))
       (\nd, _, _, (ind, _) => emitLoadM kernel nd ind)
       (\_, buf, ix, val, (ind, _), st => do
          bNm <- lookupVarM st buf; iNm <- lookupVarM st ix; vNm <- lookupVarM st val
          Right (emitLine ind (bNm ++ "[" ++ iNm ++ "] = " ++ vNm ++ ";") st))
       (\_, binding, ext, body, p0, (ind, _), st => do
          eNm <- lookupVarM st ext
          let iv = "v" ++ show p0
              st1 = emitLines ind (rangeHeader spec binding iv eNm) (bindVar p0 iv st)
          Right (StmtBody st1 body (S ind, Control (RangeExit body) []) (emitLine ind "}")))
       (\nd, red, p0, (ind, _), st => do
          seed <- lookupVarM st red.seed
          n <- lookupVarM st red.extent
          let av = "v" ++ show nd.nodeId
              iv = "v" ++ show p0
              decl = mslType red.accTy ++ " " ++ av ++ " = "
              start = bindVar p0 iv st
          case dotLoads ig red of
            Just (x, y) => do
              let hdr = decl ++ "::idris_dot(" ++ seed ++ ", " ++ n ++ ", [&](long " ++ iv ++ ") {"
              a <- emitLoadM kernel x (S ind) (emitLine ind hdr start)
              b <- emitLoadM kernel y (S ind) a
              xNm <- lookupVarM b x.nodeId; yNm <- lookupVarM b y.nodeId
              let res = emitLine ind "});" (emitLine (S ind) ("return float2(" ++ xNm ++ ", " ++ yNm ++ ");") ({callsDot := True} b))
              Right (StmtDone (bindVar nd.nodeId av ({varMap := st.varMap} res)))
            Nothing => do
              let hdr = (decl ++ seed ++ ";") :: rangeHeader spec (BindSeqLoop False) iv n
              Right (StmtBody (emitLines ind hdr start) red.bodyId (S ind, Control (ReduceExit red av) [])
                (\body => bindVar nd.nodeId av ({varMap := st.varMap} (emitLine ind "}" body)))))
       (\_, term, (ind, ctrl), st => case ctrl.exitTo of
          KernelExit => case (ig.hasImplicitOut, term.src) of
            (False, _) => Right (TermDone (emitLine ind "return;" st))
            (True, [rv]) => do
              rvNm <- lookupVarM st rv
              let cond = if usesGrid2 spec then "(gid2.x == 0u && gid2.y == 0u)" else "(gid == 0u)"
              Right (TermDone (emitLines ind ["if " ++ cond ++ " { out_result[0] = " ++ rvNm ++ "; }", "return;"] st))
            _ => Left (MetalKernelResult term.nodeId (length term.src))
          RangeExit rid => Right (TermDone (finish ind ctrl rid st))
          ReduceExit red rAcc => do
            let [v] = term.src | _ => Left (MetalReduceResult term.nodeId (length term.src))
            vNm <- lookupVarM st v
            Right (TermDone (finish ind ctrl red.bodyId (emitLine ind (rAcc ++ " = " ++ mslCombine red.step rAcc vNm ++ ";") st))))
       (\_, sc, grouped, defR, (ind, ctrl), st => do
          scNm <- lookupVarM st sc
          let opened = emitLine ind ("switch (" ++ scNm ++ ") {") st
              armB = \(tgt, keys) =>
                (emitLine ind "{" . emitLines ind (map (\key => "case " ++ show key ++ ":") keys),
                 tgt, (S ind, ctrl), emitLine ind "} break;")
              defB = (emitLine ind "default: {", defR, (S ind, ctrl), emitLines ind ["} break;", "}"])
          Right (TermBranch opened (map armB grouped ++ [defB]) id))
       (\dest, edge, (ind, ctrl), st => do
          copied <- copyJumpArgsM ind edge.moves st
          case edge.transfer of
            EnterLoop =>
              Right (TermBranch (emitLine ind "do {" copied)
                [(id, dest, (S ind, {loops := dest :: ctrl.loops} ctrl),
                  emitLine ind ("} while (dest_r == " ++ show dest ++ "ul);"))] id)
            _ => Right (TermDone (route ind dest copied)))

metalRegionOps : GpuArtifact p -> GpuRegionOps MetalFault MetalState (Nat, MetalControl) String
metalRegionOps kernel =
  let cg = metalCodegenOps kernel
  in MkGpuRegionOps
       MetalDevice (.varMap) (\m, s => { varMap := m } s) (.pendingJoins) (\js, s => { pendingJoins := js } s)
       (\ids, (ind, _) => demandM kernel ind ids)
       (\r, (ind, _) => declareM r ind)
       (lowerGpuStmt cg kernel) (lowerGpuTerm cg kernel)
       (\(ind, ctrl) => (S ind, ctrl))
       (\jid, (ind, _) => emitLine ind ("} if (dest_r == " ++ show jid ++ "ul) {"))
       (\(ind, _) => emitLine ind "}")

record MetalUnit where
  constructor Rendered
  source : String
  matrix, mpp, scalar, dot, division : Bool

emitMetalKernel : {auto 0 apple : gpuBackend p = BackendMetal} -> GpuArtifact p -> Either MetalFault MetalUnit
emitMetalKernel artifact = dispatch (artifactSpec artifact).launch Refl
  where
    spec : GpuKernelSpec p
    spec = artifactSpec artifact

    text : MetalState -> String
    text st = fastUnlines (("// " ++ spec.name ++ " " ++ formatLaunchDescriptor spec.launch) :: reverse ("}" :: st.linesRev))

    ops : GpuRegionOps MetalFault MetalState (Nat, MetalControl) String
    ops = metalRegionOps artifact

    redStep : Reduction -> Nat -> String -> MetalState -> Either MetalFault MetalState
    redStep red ind acc = runGpuBody ops artifact red.bodyId (ind, Control (ReduceExit red acc) [])

    stmtStep : UOpNode -> Nat -> MetalState -> Either MetalFault MetalState
    stmtStep n i = runGpuSites ops artifact [EmitBinding n] (i, Control KernelExit [])

    enclosed : (MetalState -> Either MetalFault MetalState) -> Either MetalFault MetalUnit
    enclosed body = do
      st <- beginMetal artifact >>= body
      let divides = \n => n.ty /= TF16 && (n.instr == InstAlu AluFDiv || n.instr == InstAlu AluRecip)
          fp = any (isFloatTy . (.ty)) spec.body.nodes || any (any (isFloatTy . (.argTy)) . (.args)) spec.body.regions
      Right (Rendered (text st) False False fp st.callsDot (any divides spec.body.nodes))

    direct : MetalState -> Either MetalFault MetalState
    direct st0 =
      let st = if any (not . null . (.decls)) spec.body.regions then emitLine 1 "ulong dest_r;" st0 else st0
      in runGpuRegion ops artifact spec.body.root (1, Control KernelExit []) st

    dispatch : (lm : LaunchMapping p) -> (0 picked : (artifactSpec artifact).launch = lm) -> Either MetalFault MetalUnit
    dispatch (MapTiledMma m) picked = do
      st <- emitMetalMma artifact m picked
      let coop = case m.engine of Metal4CoopMatrix {} => True; _ => False
      Right (Rendered (text st) True coop False False False)
    dispatch (MapSingleGroup _ plan) picked =
      enclosed (emitMetalGroup artifact plan Nothing (rewrite picked in Refl) stmtStep redStep)
    dispatch (MapGroupPerRow _ _ rp rows plan) picked =
      enclosed (emitMetalGroup artifact plan (Just (rp, rows)) (rewrite picked in Refl) stmtStep redStep)
    dispatch (MapWarpPerRow _ _ rp rows wm) picked =
      enclosed (emitMetalWarp artifact wm (Right (rp, rows)) (rewrite picked in Refl) stmtStep redStep)
    dispatch (MapGlobalReduce _ out wm) picked =
      enclosed (emitMetalWarp artifact wm (Left out) (rewrite picked in Refl) stmtStep redStep)
    dispatch MapScalar _ = enclosed direct
    dispatch (MapElement1D _) _ = enclosed direct
    dispatch (MapElement2D _ _) _ = enclosed direct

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
  template<class T> int idris_key(T a) {
      using U = conditional_t<sizeof(T) == 4, uint, ushort>;
      return idris_order(as_type<int>(uint(as_type<U>(a)) << (32 - 8 * sizeof(T))));
  }
  // Predicates equate both zeros. Unordered satisfies only != among
  // the four predicates emitted here. No FP comparison can flush an input.
  template<class T> int idris_cmp(T a, T b) {
      int x = idris_key(a), y = idris_key(b), inf = idris_key(T(INFINITY));
      if (min(x, y) < ~inf || max(x, y) > inf) return 2;
      x += int(x < 0);
      y += int(y < 0);
      return int(x > y) - int(x < y);
  }
  template<class T> T idris_limit(T a, T b, bool low) {
      int x = idris_key(a), y = idris_key(b), inf = idris_key(T(INFINITY));
      if (x < ~inf || x > inf) return b;
      return y < ~inf || y > inf || (x < y) == low ? a : b;
  }
  inline float idris_group(float a, bool low) {
      int x = idris_key(a), inf = idris_key(float(INFINITY));
      bool bad = x < ~inf || x > inf;
      int k = bad ? (low ? inf : ~inf) : x;
      int r = low ? simd_min(k) : simd_max(k);
      return simd_all(bad) ? a : as_type<float>(idris_order(r));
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

dotMath : String
dotMath = """
  // Nonzero factors >= 2^-51 give rounded products on the 2^-126
  // lattice, as is any seed of magnitude >= 2^-103. Each rounded sum
  // stays on it. Unsigned decrement admits either sign of exact zero.
  template<class Get> float idris_dot(float a, long n, Get get) {
      long i = 0;
      for (; n - i >= 32; i += 32) {
          float2 xy[32];
          uint low = ~0u;
          #pragma unroll
          for (int j = 0; j < 32; ++j) {
              xy[j] = get(i + j);
              uint2 m = (as_type<uint2>(xy[j]) << 1) - 1u;
              low = min(low, min(m.x, m.y));
          }
          if (low >= 0x4bffffffu && (as_type<uint>(a) << 1) - 1u >= 0x17ffffffu) {
              #pragma unroll
              for (int j = 0; j < 32; ++j) a += xy[j].x * xy[j].y;
          } else for (int j = 0; j < 32; ++j) a = idris_add(a, idris_mul(xy[j].x, xy[j].y));
      }
      for (; i < n; ++i) { float2 p = get(i); a = idris_add(a, idris_mul(p.x, p.y)); }
      return a;
  }
  """

divisionMath : String
divisionMath = """
  // Divide in units of the last result bit. The 24-bit significand shifted
  // by at most 24 is exact in float. The signed remainder resolves ties
  // and corrects truncation even if the quotient rounded up to an integer.
  template<class T> T idris_div(T a, T b) {
      using U = conditional_t<sizeof(T) == 4, uint, ushort>;
      constexpr int p = sizeof(T) == 4 ? 23 : 7;
      uint u = uint(as_type<U>(a)) << (23 - p), v = uint(as_type<U>(b)) << (23 - p);
      uint x = u & 0x7fffffffu, y = v & 0x7fffffffu, sign = (u ^ v) & 0x80000000u;
      int e = int(x >> 23), f = int(y >> 23);
      T z = a / b;
      if (isnormal(float(z))) return z;
      if (!min(x, y) || max(x, y) >= 0x7f800000u) return T(idris_integral(as_type<float>(u)) / idris_integral(as_type<float>(v)));
      int l = e ? 0 : int(clz(x)) - 8, r = f ? 0 : int(clz(y)) - 8;
      x = ((x << l) & 0x7fffffu) | 0x800000u;
      y = ((y << r) & 0x7fffffu) | 0x800000u;
      int d = max(e, 1) - max(f, 1) - l + r, k = max(-126, d - int(x < y)), n = p + d - k;
      if (k > 127) return T(as_type<float>(sign | 0x7f800000u));
      ulong num = ulong(x) << max(n, 0);
      uint q = uint(float(num) / float(y));
      int twice = 2 * as_type<int>(uint(num) - q * y);
      q = n < 0 ? uint(n == -1 && x > y) : q + uint(twice > int(y) || (twice == int(y) && (q & 1u)));
      return as_type<T>(U((sign >> (23 - p)) | ((uint(k + 126) << p) + q)));
  }
  """

-- A family module can contain both cooperative and SIMD-group products.
renderMetal : (p : GpuProfileId) -> (0 apple : gpuBackend p = BackendMetal) ->
              List (GpuArtifact p) -> Either MetalFault String
renderMetal p apple kernels = do
  units <- emitKernelBatch MetalDevice (emitMetalKernel {apple}) kernels
  let coop = any (.mpp) units
  Right $ "// " ++ show p ++ "\n#include <metal_stdlib>\n#include <metal_simdgroup>\n"
    ++ (if any (.matrix) units then "#include <metal_simdgroup_matrix>\n" else "")
    ++ (if coop then "#include <metal_tensor>\n#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>\n" else "")
    ++ "#pragma clang fp contract(off)\nusing namespace metal;\n"
    ++ (if coop then "using namespace mpp::tensor_ops;\n" else "")
    ++ (if any (.scalar) units then scalarMath ++ "\n" else "")
    ++ (if any (.dot) units then dotMath ++ "\n" else "")
    ++ (if any (.division) units then divisionMath ++ "\n" else "")
    ++ fastConcat (toList (map (.source) units))

export
data MetalSource : (0 p : GpuProfileId) -> (0 ks : List (GpuArtifact p)) -> Type where
  Assembled : {0 apple : gpuBackend p = BackendMetal} -> (src : String) ->
              (0 exact : renderMetal p apple ks = Right src) -> MetalSource p ks

export (.metalSource) : MetalSource p ks -> String
(.metalSource) (Assembled src _) = src

export
emitMetal : {p : GpuProfileId} -> {auto 0 apple : gpuBackend p = BackendMetal} ->
            (ks : List (GpuArtifact p)) -> Either MetalFault (MetalSource p ks)
emitMetal {p} {apple} ks with (renderMetal p apple ks) proof exact
  _ | Left err = Left err
  _ | Right src = Right (Assembled {apple} src exact)
