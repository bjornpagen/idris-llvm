-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| General Apple Metal Shading Language (MSL 3.2 / 4.0) structured region &
||| statement lowering, kernel dispatcher (`MMA -> OnlineNorm/Vocab/WarpReduce -> General`),
||| and `emitMetal` / `emitMetalM6` / `emitMetal4CoopTensor` entrypoints.
module UOp.Emit.Metal.Kernel

import Data.List
import Data.Maybe
import Data.SortedSet as SS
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
import UOp.Wire

%default total

public export
record MetalEmitResult where
  constructor MkMetalEmitResult
  mslSource     : String
  kernelNames   : List String
  residencySets : List MetalResidencySpec
  tier          : MetalTier
  mmaMode       : MetalMmaMode

-- 1. Structured Region & Statement Lowering (Strictly Decreasing on Region Depth)

flushPureM : FnGraph -> IndexedGraph -> RegionId -> Nat -> MetalState -> Either String MetalState
flushPureM fg ig rid indent = flushReadyPure fg.nodes rid ig (emitPureNode ig indent) (.emitted)

emitJoinOrLoop : IndexedGraph -> Bool -> UOpNode -> Nat -> MetalState -> Either String MetalState
emitJoinOrLoop ig isJoin nd indent st0 =
  case nd.arg of
    ArgRegion srId =>
      case findRgnM ig srId of
        Nothing => Left "join/loop missing region"
        Just sr =>
          let st1 = declParams 0 sr.params st0
          in Right (if isJoin then { pendingJoins := sr.rgnId :: st1.pendingJoins } st1 else st1)
    _ => Left "join/loop missing ArgRegion"
  where
    declParams : Nat -> List UOpId -> MetalState -> MetalState
    declParams _ [] s = s
    declParams i (pid :: ps) s =
      case findNodeM ig pid of
        Nothing => declParams (S i) ps s
        Just pn =>
          let pi  = mslTyInfo pn.ty
              pnm = "v" ++ show pid
              rhs = if not isJoin then maybe pi.zeroLit (nameOf s) (listNth i nd.src) else pi.zeroLit
              s1  = bindVar pid pnm (emitLine indent (pi.name ++ " " ++ pnm ++ " = " ++ rhs ++ ";") s)
          in declParams (S i) ps s1

mutual
  emitStmtsListM : FnGraph -> IndexedGraph -> Nat -> RegionId -> List UOpId -> Nat ->
                   MetalState -> Either String MetalState
  emitStmtsListM _ _ _ _ [] _ st = Right st
  emitStmtsListM fg ig depth rgnId (sid :: rest) indent st =
    case findNodeM ig sid of
      Nothing => emitStmtsListM fg ig depth rgnId rest indent st
      Just sn => do
        st1 <- emitStmtM fg ig depth sn indent st
        st2 <- flushPureM fg ig rgnId indent st1
        emitStmtsListM fg ig depth rgnId rest indent st2

  emitSpanM : FnGraph -> IndexedGraph -> Nat -> RegionId -> List UOpId -> Nat ->
              MetalState -> Either String MetalState
  emitSpanM fg ig depth rgnId stmts indent st0 = do
    st1 <- flushPureM fg ig rgnId indent st0
    emitStmtsListM fg ig depth rgnId stmts indent st1

  emitReduceStepM : FnGraph -> IndexedGraph -> Nat -> RegionId -> Nat ->
                    String -> AcOp -> MetalState -> Either String MetalState
  emitReduceStepM _ _ Z _ _ _ _ _ = Left "region nesting exceeded graph region count"
  emitReduceStepM fg ig (S depth) bodyRgn indent accVar ac st0 =
    case findRgnM ig bodyRgn of
      Nothing => Left "missing reduce body region"
      Just rn => do
        st1 <- emitSpanM fg ig depth bodyRgn rn.stmts indent st0
        case findNodeM ig rn.term of
          Just term =>
            case (term.op, term.src) of
              (OpReturn, r0 :: _) =>
                Right (emitLine indent (accVar ++ " = " ++ mslCombine ac accVar (nameOf st1 r0) ++ ";") st1)
              _ => Left "reduce body must terminate with return value"
          Nothing => Left "missing reduce body terminator"

  emitStmtM : FnGraph -> IndexedGraph -> Nat -> UOpNode -> Nat -> MetalState -> Either String MetalState
  emitStmtM _ _ Z _ _ _ = Left "region nesting exceeded graph region count"
  emitStmtM fg ig (S depth) nd indent st =
    if opRole nd.op == RolePure then emitPureNode ig indent nd st
    else case nd.op of
      OpAlloc   => Right st
      OpBarrier =>
        let barStmt = case nd.arg of
              ArgBarrier ScopeWarp   => "simdgroup_barrier(mem_flags::mem_threadgroup);"
              ArgBarrier ScopeDevice => "threadgroup_barrier(mem_flags::mem_device);"
              ArgBarrier ScopeSystem => "threadgroup_barrier(mem_flags::mem_device);"
              _                      => "threadgroup_barrier(mem_flags::mem_threadgroup);"
        in Right (emitLine indent barStmt st)
      OpShuffle =>
        case (nd.arg, nd.src) of
          (ArgShuffle sm, [valId, laneId]) =>
            let vn = "v" ++ show nd.nodeId
                fn = case sm of
                       ShflXor       => "simd_shuffle_xor"
                       ShflDown      => "simd_shuffle_down"
                       ShflUp        => "simd_shuffle_up"
                       ShflIdx       => "simd_shuffle"
                       ShflBroadcast => "simd_broadcast"
            in Right (bindVar nd.nodeId vn
                        (emitLine indent ("const " ++ (mslTyInfo nd.ty).name ++ " " ++ vn ++ " = "
                                          ++ fn ++ "(" ++ nameOf st valId ++ ", ushort(" ++ nameOf st laneId ++ "));") st))
          _ => Left "shuffle expects ArgShuffle + (val, laneOrMask)"
      OpMma =>
        case nd.src of
          (aId :: bId :: accId :: _) =>
            let vn = "v" ++ show nd.nodeId
            in Right (bindVar nd.nodeId vn
                        (emitLine indent ("auto " ++ vn ++ " = " ++ nameOf st accId ++ "; simdgroup_multiply_accumulate("
                                          ++ vn ++ ", " ++ nameOf st aId ++ ", " ++ nameOf st bId ++ ", " ++ vn ++ ");") st))
          _ => Left "mma expects [a, b, acc, ...]"
      OpAsyncCopy => Left "Metal OpAsyncCopy needs a threadgroup copy and completion event"
      OpLoad    =>
        case nd.src of
          (buf :: ix :: _) =>
            let vn = "v" ++ show nd.nodeId
            in Right (bindVar nd.nodeId vn
                        (emitLine indent ("const " ++ (mslTyInfo nd.ty).name ++ " " ++ vn ++ " = "
                                          ++ nameOf st buf ++ "[" ++ nameOf st ix ++ "];") st))
          _ => Left "load expects (buf, idx)"
      OpStore   =>
        case nd.src of
          (buf :: ix :: val :: _) =>
            Right (emitLine indent (nameOf st buf ++ "[" ++ nameOf st ix ++ "] = " ++ nameOf st val ++ ";") st)
          _ => Left "store expects (buf, idx, val)"
      OpRange   =>
        case (nd.src, nd.arg) of
          (ext :: _, ArgRange ax bodyId) =>
            case findRgnM ig bodyId of
              Nothing => Left "malformed range: missing body region"
              Just body =>
                case body.params of
                  [] => Left "malformed range: missing index param"
                  (p0 :: _) =>
                    let iv   = "v" ++ show p0
                        extS = nameOf st ext
                        st1  = bindVar p0 iv st
                    in case ax of
                         AxisGlobal =>
                           let (coord, st2) =
                                 if ig.use2D then
                                   if st1.globalAxisIdx == 0
                                     then ("long(gid2.y)", { globalAxisIdx := S st1.globalAxisIdx } st1)
                                     else ("long(gid2.x)", { globalAxisIdx := S st1.globalAxisIdx } st1)
                                 else ("long(gid)", st1)
                               st3 = emitLine indent ("const long " ++ iv ++ " = " ++ coord ++ "; if (" ++ iv ++ " < " ++ extS ++ ") {") st2
                           in do
                             st4 <- emitRegionM fg ig depth body.rgnId (S indent) Nothing st3
                             Right (emitLine indent "}" st4)
                         AxisLocal =>
                           let (coord, st2) =
                                 if ig.use2D then
                                   if st1.localAxisIdx == 0
                                     then ("long(lid2.y)", { localAxisIdx := S st1.localAxisIdx } st1)
                                     else ("long(lid2.x)", { localAxisIdx := S st1.localAxisIdx } st1)
                                 else ("long(lid)", st1)
                               st3 = emitLine indent ("const long " ++ iv ++ " = " ++ coord ++ "; if (" ++ iv ++ " < " ++ extS ++ ") {") st2
                           in do
                             st4 <- emitRegionM fg ig depth body.rgnId (S indent) Nothing st3
                             Right (emitLine indent "}" st4)
                         AxisWarp =>
                           let st2 = emitLine indent ("const long " ++ iv ++ " = long(simd_lane); if (" ++ iv ++ " < " ++ extS ++ ") {") st1
                           in do
                             st3 <- emitRegionM fg ig depth body.rgnId (S indent) Nothing st2
                             Right (emitLine indent "}" st3)
                         _ =>
                           let st2 = if ax == AxisUnroll then emitLine indent "#pragma unroll" st1 else st1
                               st3 = emitLine indent ("for (long " ++ iv ++ " = 0l; " ++ iv ++ " < " ++ extS ++ "; ++" ++ iv ++ ") {") st2
                           in do
                             st4 <- emitRegionM fg ig depth body.rgnId (S indent) Nothing st3
                             Right (emitLine indent "}" st4)
          _ => Left "malformed range node"
      OpReduce  =>
        case (nd.src, nd.arg) of
          (ext :: initV :: _, ArgReduce ac bodyId) =>
            case findRgnM ig bodyId of
              Nothing => Left "malformed reduce: missing body region"
              Just body =>
                case body.params of
                  [] => Left "malformed reduce: missing index param"
                  (p0 :: _) =>
                    let av  = "v" ++ show nd.nodeId
                        iv  = "v" ++ show p0
                        st1 = bindVar p0 iv st
                        st2 = emitLine indent ((mslTyInfo nd.ty).name ++ " " ++ av ++ " = " ++ nameOf st1 initV
                                               ++ "; for (long " ++ iv ++ " = 0l; " ++ iv ++ " < " ++ nameOf st1 ext
                                               ++ "; ++" ++ iv ++ ") {") st1
                    in do
                      st3 <- emitReduceStepM fg ig depth body.rgnId (S indent) av ac st2
                      Right (bindVar nd.nodeId av (emitLine indent "}" st3))
          _ => Left "malformed reduce node"
      OpJoin    => emitJoinOrLoop ig True nd indent st
      OpLoop    => emitJoinOrLoop ig False nd indent st
      _         => Left ("unsupported statement op in Metal kernel: " ++ opName nd.op)

  emitSwitchArmsM : FnGraph -> IndexedGraph -> Nat -> Nat -> Maybe RegionId ->
                    List (Integer, RegionId) -> MetalState -> Either String MetalState
  emitSwitchArmsM _ _ _ _ _ [] st = Right st
  emitSwitchArmsM fg ig depth indent activeLoop ((key, tgt) :: rest) st0 = do
    let st1 = emitLine indent ("case " ++ show key ++ ": {") st0
    st2 <- emitRegionM fg ig depth tgt (S indent) activeLoop st1
    let st3 = emitLine indent "} break;" st2
    emitSwitchArmsM fg ig depth indent activeLoop rest st3

  flushPendingJoinsM : FnGraph -> IndexedGraph -> Nat -> Nat -> Nat -> Maybe RegionId ->
                       MetalState -> Either String MetalState
  flushPendingJoinsM _ _ Z _ _ _ st0 = Right st0
  flushPendingJoinsM fg ig (S d') joinMark indent activeLoop st0 =
    if length st0.pendingJoins <= joinMark then Right st0
    else case st0.pendingJoins of
      [] => Right st0
      (jid :: rest) => do
        let st1 = emitLine indent ("join_r" ++ show jid ++ ": {") ({ pendingJoins := rest } st0)
        st2 <- emitRegionM fg ig d' jid (S indent) activeLoop st1
        let st3 = emitLine indent "}" st2
        flushPendingJoinsM fg ig d' joinMark indent activeLoop st3

  emitRegionM : FnGraph -> IndexedGraph -> Nat -> RegionId -> Nat -> Maybe RegionId ->
                MetalState -> Either String MetalState
  emitRegionM _ _ Z _ _ _ _ = Left "region nesting exceeded graph region count"
  emitRegionM fg ig (S depth) rgnId indent activeLoop st0 =
    case findRgnM ig rgnId of
      Nothing => Left "missing region"
      Just rn => do
        let joinMark = length st0.pendingJoins
        st1 <- emitSpanM fg ig depth rgnId rn.stmts indent st0
        case findNodeM ig rn.term of
          Nothing => Left "missing terminator"
          Just term => do
            st2 <- emitTermM fg ig depth rn term indent activeLoop st1
            flushPendingJoinsM fg ig depth joinMark indent activeLoop st2

  emitTermM : FnGraph -> IndexedGraph -> Nat -> RegionNode -> UOpNode -> Nat -> Maybe RegionId ->
              MetalState -> Either String MetalState
  emitTermM fg ig depth rn term indent activeLoop st =
    case term.op of
      OpReturn =>
        if rn.kind == RgnFnBody then
          let st1 = if ig.hasImplicitOut then
                      case term.src of
                        (rv :: _) =>
                          let cond = if ig.use2D then "(gid2.x == 0u && gid2.y == 0u)" else "(gid == 0u)"
                          in emitLine indent ("if " ++ cond ++ " { out_result[0] = " ++ nameOf st rv ++ "; }") st
                        [] => st
                    else st
          in Right (emitLine indent "return;" st1)
        else Right st
      OpUnreachable => Right (emitLine indent "return;" st)
      OpSwitch =>
        case (term.src, term.arg) of
          (sc :: _, ArgSwitch arms defR) => do
            let st1 = emitLine indent ("switch (" ++ nameOf st sc ++ ") {") st
            st2 <- emitSwitchArmsM fg ig depth indent activeLoop arms st1
            let st3 = emitLine indent "default: {" st2
            st4 <- emitRegionM fg ig depth defR (S indent) activeLoop st3
            Right (emitLines indent ["} break;", "}"] st4)
          _ => Left "switch missing scrutinee or arms"
      OpJump =>
        case term.arg of
          ArgJump targetR =>
            case findRgnM ig targetR of
              Nothing => Left "jump to missing region"
              Just tr =>
                case tr.kind of
                  RgnLoop =>
                    if activeLoop == Just targetR then
                      let pairs = zip tr.params term.src
                          st1 = emitLoopTmps ig indent 0 pairs st
                          st2 = emitLoopAssigns indent 0 pairs st1
                      in Right (emitLine indent "continue;" st2)
                    else do
                      let st1 = emitLine indent "for (;;) {" st
                      st2 <- emitRegionM fg ig depth targetR (S indent) (Just targetR) st1
                      Right (emitLines indent ["break;", "}"] st2)
                  RgnJoin =>
                    let pairs = zip tr.params term.src
                        st1 = foldl (\s, (p, v) => emitLine indent (nameOf s p ++ " = " ++ nameOf s v ++ ";") s) st pairs
                    in Right (emitLine indent ("goto join_r" ++ show targetR ++ ";") st1)
                  _ => Left "invalid jump target region kind"
          _ => Left "jump missing ArgJump"
      _ => Left ("unsupported terminator in Metal kernel: " ++ opName term.op)
    where
      emitLoopTmps : IndexedGraph -> Nat -> Nat -> List (UOpId, UOpId) -> MetalState -> MetalState
      emitLoopTmps _ _ _ [] s = s
      emitLoopTmps ig' ind i ((p, v) :: rest) s =
        let ty = maybe (TInt W64 Signed) (.ty) (findNodeM ig' p)
            s1 = emitLine ind ("const " ++ (mslTyInfo ty).name ++ " _n" ++ show i ++ " = " ++ nameOf s v ++ ";") s
        in emitLoopTmps ig' ind (S i) rest s1

      emitLoopAssigns : Nat -> Nat -> List (UOpId, UOpId) -> MetalState -> MetalState
      emitLoopAssigns _ _ [] s = s
      emitLoopAssigns ind i ((p, _) :: rest) s =
        emitLoopAssigns ind (S i) rest (emitLine ind (nameOf s p ++ " = _n" ++ show i ++ ";") s)

-- 2. Single-Kernel & Module Entrypoints

emitGeneralMetalKernel : GpuKernelSpec -> IndexedGraph -> MetalState -> Either String MetalState
emitGeneralMetalKernel spec ig st0 =
  let fg    = spec.body
      depth = S (S (length fg.regions) * 3)
      st1   = bindRootParams spec ig (emitHoistedLocalAllocs spec.buffers (emitSignature spec ig False st0))
  in do
    st2 <- emitRegionM fg ig depth fg.root 1 Nothing st1
    Right (emitLine 0 "}" st2)

profileForTier : MetalTier -> HwId
profileForTier GpuMetalM2 = HwMetalM2Max
profileForTier GpuMetalM6 = HwMetalM6

public export
emitMetalKernel : MetalEmitConfig -> GpuKernelSpec -> Either String (String, MetalResidencySpec)
emitMetalKernel cfg spec =
  if spec.profile /= profileForTier cfg.tier then
    Left ("kernel '" ++ spec.name ++ "' was scheduled for " ++ show spec.profile ++ ", requested " ++ show cfg.tier)
  else do
    metalPrecision (indexKernel spec) spec.body
    let ig       = indexKernel spec
        resSpec  = residencySpecFor spec ig.hasImplicitOut
        depth    = S (S (length spec.body.regions) * 3)
        stmtFn   = \nd, ind, s => emitStmtM spec.body ig depth nd ind s
        redStep  = \br, ind, av, ac, s => emitReduceStepM spec.body ig depth br ind av ac s
        st0      = if cfg.emitResidency
                     then emitLine 0 (formatResidencyMetadata resSpec) initMetalState
                     else initMetalState
        resSt    : Either String MetalState
        resSt    = case spec.launch of
                     MapTiledMma m => emitTensorMmaKernel cfg spec ig m st0
                     MapSingleGroup _ nm => emitMetalGroup spec ig (Normalize nm) stmtFn st0
                     MapGroupPerRow _ _ plan => emitMetalGroup spec ig plan stmtFn st0
                     MapWarpPerRow _ _ rp rows wm => emitMetalWarp spec ig wm (Right (rp, rows)) stmtFn redStep st0
                     MapGlobalReduce _ out wm => emitMetalWarp spec ig wm (Left out) stmtFn redStep st0
                     _ => emitGeneralMetalKernel spec ig st0
    map (\st => (finishMetalLines st, resSpec)) resSt

metalHeader : MetalEmitConfig -> HwTarget -> String
metalHeader cfg target =
  let tierStr = show cfg.tier
      mode    = mmaModeOf cfg.mmaPlan
      modeStr = show mode
      baseHdr = "// Generated by idris-llvm Metal backend (" ++ target.name
                ++ ", tier=" ++ tierStr ++ ", mode=" ++ modeStr
                ++ ", warp=" ++ show target.warpWidth ++ ")\n"
                ++ "#include <metal_stdlib>\n"
                ++ "#include <metal_simdgroup>\n"
                ++ "#include <metal_simdgroup_matrix>\n"
                ++ "#pragma clang fp contract(off)\n"
  in case mode of
       ModeMetal4CoopTensor =>
         baseHdr
         ++ "#include <metal_tensor>\n"
         ++ "#include <MetalPerformancePrimitives/MetalPerformancePrimitives.h>\n"
         ++ "using namespace metal;\n"
         ++ "using namespace mpp::tensor_ops;\n\n"
       ModeSimdgroupMatrix =>
         baseHdr ++ "using namespace metal;\n\n"

public export
emitMetalWithConfig : MetalEmitConfig -> UIRModule -> List GpuKernelSpec -> HwTarget -> Either String MetalEmitResult
emitMetalWithConfig cfg _ kernels target = do
  if target.backend == BackendMetal && target.name == (hwTargetOf (profileForTier cfg.tier)).name
    then Right () else Left ("Metal tier " ++ show cfg.tier ++ " cannot target " ++ target.name)
  (srcsRev, namesRev, resRev) <- go kernels SS.empty [] [] []
  let fullSrc = metalHeader cfg target ++ fastConcat (reverse srcsRev)
  Right (MkMetalEmitResult fullSrc (reverse namesRev) (reverse resRev) cfg.tier (mmaModeOf cfg.mmaPlan))
  where
    go : List GpuKernelSpec -> SS.SortedSet String -> List String -> List String -> List MetalResidencySpec ->
         Either String (List String, List String, List MetalResidencySpec)
    go [] _ ss ns rs = Right (ss, ns, rs)
    go (k :: ks) seen ss ns rs = do
      if SS.contains k.name seen then Left ("duplicate Metal kernel name " ++ k.name) else Right ()
      (kSrc, rSpec) <- emitMetalKernel cfg k
      go ks (SS.insert k.name seen) ((kSrc ++ "\n") :: ss) (k.name :: ns) (rSpec :: rs)

||| Standard MSL 3.2 emission targeting live Apple M2 Max execution.
public export
emitMetal : UIRModule -> List GpuKernelSpec -> HwTarget -> Either String MetalEmitResult
emitMetal = emitMetalWithConfig defaultMetalM2Config

||| Bleeding-edge `metal-m6` emission (`bfloat`/`simdgroup_bfloat8x8`,
||| dynamic-caching `64x128` 4x4 WMMA tiles, explicit `MTLResidencySet` metadata).
public export
emitMetalM6 : UIRModule -> List GpuKernelSpec -> HwTarget -> Either String MetalEmitResult
emitMetalM6 = emitMetalWithConfig defaultMetalM6Config

||| Metal 4.0 cooperative tensor (`mpp::tensor_ops::matmul2d`) emission mode.
public export
emitMetal4CoopTensor : UIRModule -> List GpuKernelSpec -> HwTarget -> Either String MetalEmitResult
emitMetal4CoopTensor = emitMetalWithConfig metal4CoopTensorConfig
