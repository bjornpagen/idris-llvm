-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| General Apple Metal Shading Language (MSL 3.2 / 4.0) structured region &
||| statement lowering, kernel dispatcher (`MMA -> cooperative reductions -> General`),
||| and `emitMetal` / `emitMetalM6` / `emitMetal4CoopTensor` entrypoints.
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

rangeHeader : GpuKernelSpec -> RangeBinding -> String -> String -> List String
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
      pure (bindVar a.argId v (emitLine indent ((mslTyInfo a.argTy).name ++ " " ++ v ++ ";") s))

copyJumpArgsM : Nat -> List (BlockArg, UOpId) -> MetalState -> Either String MetalState
copyJumpArgsM _ [] s = Right s
copyJumpArgsM indent ((MkBlockArg _ TUnit _, _) :: rest) s = copyJumpArgsM indent rest s
copyJumpArgsM indent ((a, v) :: rest) s = do
  unless (isEmitted s a.argId && isEmitted s v) (Left "unbound Metal jump operand")
  let tmp = "next_v" ++ show a.argId
      save = "const " ++ (mslTyInfo a.argTy).name ++ " " ++ tmp ++ " = " ++ nameOf s v ++ ";"
  next <- copyJumpArgsM indent rest (emitLine indent save s)
  pure (emitLine indent (nameOf s a.argId ++ " = " ++ tmp ++ ";") next)

mutual
  emitStmtsListM : GpuKernelSpec -> IndexedGraph -> Nat -> List GpuSite -> Nat ->
                   MetalState -> Either String MetalState
  emitStmtsListM _ _ _ [] _ st = Right st
  emitStmtsListM spec ig depth (site :: rest) indent st = do
    st1 <- case site of
      BindLabel child => declareM child indent st
      EmitBinding n => emitStmtM spec ig depth n indent st
    emitStmtsListM spec ig depth rest indent st1

  -- A range or reduction introduces its own jump scope.
  emitBodyM : GpuKernelSpec -> IndexedGraph -> Nat -> RegionId -> Nat -> MetalExit ->
              MetalState -> Either String MetalState
  emitBodyM spec ig depth rid indent out st = do
    s <- emitRegionM spec ig depth rid indent (Control out []) ({pendingJoins := []} st)
    pure ({pendingJoins := st.pendingJoins} s)

  emitReduceStepM : GpuKernelSpec -> IndexedGraph -> Nat -> Reduction -> Nat ->
                    String -> MetalState -> Either String MetalState
  emitReduceStepM spec ig depth red indent acc =
    emitBodyM spec ig depth red.bodyId indent (ReduceExit red acc)

  emitStmtM : GpuKernelSpec -> IndexedGraph -> Nat -> UOpNode -> Nat -> MetalState -> Either String MetalState
  emitStmtM _ _ Z _ _ _ = Left "region nesting exceeded graph region count"
  emitStmtM spec ig (S depth) nd indent st0 = do
    ready <- demandM spec.body ig indent nd.src st0
    let st = if nd.ty == TUnit then bindVar nd.nodeId "0u" ready else ready
    if gpuExpression nd then emitExpressionM ig indent nd st else case nd.instr of
      InstAlloc _ => do b <- scratchAt spec nd.nodeId; allocateScratch b indent st
      InstBarrier ScopeThread => Right st
      InstBarrier scope =>
        let barStmt = case scope of
              ScopeWarp   => "simdgroup_barrier(mem_flags::mem_threadgroup);"
              ScopeDevice => "threadgroup_barrier(mem_flags::mem_device);"
              ScopeSystem => "threadgroup_barrier(mem_flags::mem_device);"
              _           => "threadgroup_barrier(mem_flags::mem_threadgroup);"
        in Right (emitLine indent barStmt st)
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
                 (emitLine indent ("const " ++ (mslTyInfo nd.ty).name ++ " " ++ vn ++ " = " ++ rhs ++ ";") st))
          _ => Left "shuffle expects (val, laneOrMask)"
      InstLoad =>
        case nd.src of
          [buf, ix] =>
            let vn = "v" ++ show nd.nodeId
            in Right (bindVar nd.nodeId vn
                        (emitLine indent ("const " ++ (mslTyInfo nd.ty).name ++ " " ++ vn ++ " = "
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
            init = (mslTyInfo red.accTy).name ++ " " ++ av ++ " = " ++ nameOf st red.seed ++ ";"
            header = rangeHeader spec (BindSeqLoop False) iv (nameOf st red.extent)
            st1 = emitLines indent (init :: header) (bindVar p0 iv st)
        st2 <- emitReduceStepM spec ig depth red (S indent) av st1
        Right (bindVar nd.nodeId av (emitLine indent "}" st2))
      _         => Left ("unsupported statement op in Metal kernel: " ++ opName nd.op)

  emitSwitchArmsM : GpuKernelSpec -> IndexedGraph -> Nat -> Nat -> MetalControl ->
                    List (RegionId, List Integer) -> MetalState -> Either String MetalState
  emitSwitchArmsM _ _ _ _ _ [] st = Right st
  emitSwitchArmsM spec ig depth indent control ((tgt, keys) :: rest) st0 = do
    let st1 = emitLine indent "{" (emitLines indent (map (\key => "case " ++ show key ++ ":") keys) st0)
    st2 <- emitRegionM spec ig depth tgt (S indent) control st1
    let st3 = emitLine indent "} break;" st2
    emitSwitchArmsM spec ig depth indent control rest st3

  flushPendingJoinsM : GpuKernelSpec -> IndexedGraph -> Nat -> Nat -> Nat -> MetalControl ->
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

  emitRegionM : GpuKernelSpec -> IndexedGraph -> Nat -> RegionId -> Nat -> MetalControl ->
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

  emitTermM : GpuKernelSpec -> IndexedGraph -> Nat -> RegionNode -> UOpNode -> Nat -> MetalControl ->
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

emitGeneralMetalKernel : GpuKernelSpec -> IndexedGraph -> MetalState -> Either String MetalState
emitGeneralMetalKernel spec ig st0 =
  let fg    = spec.body
      depth = S (S (length fg.regions) * 3)
      st1   = bindRootParams spec ig (emitSignature spec ig False st0)
  in do
    let st = if any (not . null . (.decls)) fg.regions then emitLine 1 "ulong dest_r;" st1 else st1
    st2 <- emitRegionM spec ig depth fg.root 1 (Control KernelExit []) st
    Right (emitLine 0 "}" st2)

metalProfile : MetalMmaPlan -> HwId
metalProfile (PlanSimdgroup GpuMetalM2 _) = HwMetalM2Max
metalProfile (PlanSimdgroup GpuMetalM6 _) = HwMetalM6
metalProfile (PlanMetal4Coop _) = HwMetalM6

public export
emitMetalKernel : MetalEmitConfig -> GpuKernelSpec -> Either String String
emitMetalKernel cfg spec =
  if spec.profile /= metalProfile cfg.mmaPlan then
    Left ("kernel '" ++ spec.name ++ "' was scheduled for " ++ show spec.profile
           ++ ", requested " ++ show (metalProfile cfg.mmaPlan))
  else do
    metalPrecision (indexKernel spec) spec.body
    let ig       = indexKernel spec
        depth    = S (S (length spec.body.regions) * 3)
        stmtFn   = \nd, ind, s => emitStmtM spec ig depth nd ind s
        redStep  = emitReduceStepM spec ig depth
        header   = emitLine 0 ("// " ++ spec.name ++ " " ++ formatLaunchDescriptor spec.launch) initMetalState
        st0      = if cfg.emitResidency
                     then emitLine 0 (formatResidencyMetadata (residencySpecFor spec ig.hasImplicitOut)) header
                     else header
        resSt    : Either String MetalState
        resSt    = case spec.launch of
                     MapTiledMma _ => emitTensorMmaKernel cfg spec st0
                     MapSingleGroup _ plan => emitMetalGroup spec ig plan Nothing stmtFn redStep st0
                     MapGroupPerRow _ _ rp rows plan => emitMetalGroup spec ig plan (Just (rp, rows)) stmtFn redStep st0
                     MapWarpPerRow _ _ rp rows wm => emitMetalWarp spec ig wm (Right (rp, rows)) stmtFn redStep st0
                     MapGlobalReduce _ out wm => emitMetalWarp spec ig wm (Left out) stmtFn redStep st0
                     _ => emitGeneralMetalKernel spec ig st0
    map finishMetalLines resSt

-- A module can mix scalar, cooperative and matrix kernels. Only a
-- selected matrix launch needs the corresponding matrix library.
metalHeader : HwTarget -> Maybe MetalMmaPlan -> String
metalHeader target mma =
  let (includes, namespaceMma) = case mma of
        Nothing => ("", "")
        Just (PlanSimdgroup _ _) => ("#include <metal_simdgroup_matrix>\n", "")
        Just (PlanMetal4Coop _) =>
          ("#include <metal_tensor>\n#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>\n",
           "using namespace mpp::tensor_ops;\n")
  in "// Generated by idris-llvm Metal backend (" ++ targetName (hwTargetId target)
     ++ ", warp=" ++ show (fromMaybe 32 (hwWarpWidth target)) ++ ")\n"
     ++ "#include <metal_stdlib>\n#include <metal_simdgroup>\n" ++ includes
     ++ "#pragma clang fp contract(off)\nusing namespace metal;\n" ++ namespaceMma ++ "\n"

public export
emitMetalWithConfig : MetalEmitConfig -> List GpuKernelSpec -> Either String String
emitMetalWithConfig cfg kernels = do
  sources <- emitKernelBatch (emitMetalKernel cfg) kernels
  let target = hwTargetOf (metalProfile cfg.mmaPlan)
      mma = if any (.usesTensorMma) kernels then Just cfg.mmaPlan else Nothing
  Right (metalHeader target mma ++ fastConcat sources)

||| Standard MSL 3.2 emission targeting live Apple M2 Max execution.
public export
emitMetal : List GpuKernelSpec -> Either String String
emitMetal = emitMetalWithConfig defaultMetalM2Config

||| Bleeding-edge `metal-m6` emission (`bfloat`/`simdgroup_bfloat8x8`,
||| dynamic-caching `64x128` 4x4 WMMA tiles, explicit `MTLResidencySet` metadata).
public export
emitMetalM6 : List GpuKernelSpec -> Either String String
emitMetalM6 = emitMetalWithConfig defaultMetalM6Config

||| Metal 4.0 cooperative tensor (`mpp::tensor_ops::matmul2d`) emission mode.
public export
emitMetal4CoopTensor : List GpuKernelSpec -> Either String String
emitMetal4CoopTensor = emitMetalWithConfig metal4CoopTensorConfig
