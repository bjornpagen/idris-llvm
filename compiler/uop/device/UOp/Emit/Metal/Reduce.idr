-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Cooperative Metal reductions with scalar or striped stores.
module UOp.Emit.Metal.Reduce

import Data.List
import UOp.Arena
import UOp.Emit.GpuCommon
import UOp.Emit.Metal.Expr
import UOp.Emit.Metal.Types
import UOp.Op
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

-- Shared-memory reductions without an intrinsic use a power-of-two
-- ceiling stride so every active thread contributes exactly once.
emitGlobalCombine : Reduction -> Nat -> String -> String -> String -> MetalState -> MetalState
emitGlobalCombine red cap ident rv acc st =
  let tnm = mslType red.accTy
      simd = mslSimd red.step
      incoming = "(simd_lane < ((tg_size + 31u) >> 5u)) ? _smem[simd_lane] : " ++ ident
  in if tySupportsWarpSimdCombine BackendMetal red.accTy then emitLines 1
    [ acc ++ " = " ++ simd acc ++ "; threadgroup " ++ tnm ++ " _smem[32]; if (simd_lane == 0u) _smem[simd_id] = " ++ acc ++ "; threadgroup_barrier(mem_flags::mem_threadgroup);"
    , tnm ++ " " ++ rv ++ " = " ++ ident ++ "; if (simd_id == 0u) { " ++ rv ++ " = " ++ simd incoming ++ "; }" ] st
  else emitLines 1
    [ "threadgroup " ++ tnm ++ " _smem[" ++ show (max 1 cap) ++ "]; _smem[lid] = " ++ acc ++ "; threadgroup_barrier(mem_flags::mem_threadgroup);"
    , "uint _s = 1u; while ((_s << 1u) < tg_size) _s <<= 1u;"
    , "for (; _s > 0u; _s >>= 1u) { if (lid < _s && lid + _s < tg_size) _smem[lid] = " ++ mslCombine red.step "_smem[lid]" "_smem[lid + _s]" ++ "; threadgroup_barrier(mem_flags::mem_threadgroup); }"
    , tnm ++ " " ++ rv ++ " = _smem[0];" ] st

-- SIMD lanes stripe the original loop. Only a repeatable seed can fill
-- empty lanes. Every other seed is combined once after the merge.
-- An unsigned cursor can advance past the largest signed extent. Only
-- in-range values are converted back to the source's signed index.
stripe : Nat -> String -> UOpId -> String -> String -> String -> MetalState -> MetalState
stripe ind decl iv extent lane stride st =
  let suffix = show iv
      cursor = "i" ++ suffix
      v = "v" ++ suffix
      hdr = decl ++ "for (ulong " ++ cursor ++ " = ulong(" ++ lane ++ "); " ++ cursor
         ++ " < ulong(max(0l, " ++ extent ++ ")); " ++ cursor ++ " += " ++ stride
         ++ ") { const long " ++ v ++ " = long(" ++ cursor ++ ");"
  in emitLine ind hdr (bindVar iv v st)

emitFold : GpuArtifact p -> Nat -> FoldMerge -> CooperativeFold ->
           (Reduction -> Nat -> String -> MetalState -> Either MetalFault MetalState) ->
           MetalState -> Either MetalFault MetalState
emitFold a ind merge f step =
  let (lane, stride) = case merge of RowWarp => ("simd_lane", "32ul"); _ => ("lid", "tg_size")
      ops : GpuFoldOps MetalFault MetalState
      ops = MkGpuFoldOps
        (demandM a ind)
        lookupVarM
        (\i, t => Right (mslIdentity i t))
        (\_, cf, ext, pad, ready => do
           let acc = "acc" ++ show cf.redId
               decl = mslType cf.red.accTy ++ " " ++ acc ++ " = " ++ pad ++ "; "
           body <- step cf.red (S ind) acc (stripe ind decl cf.ivId ext lane stride ready)
           Right (acc, emitLine ind "}" ({varMap := ready.varMap} body)))
        (\m, cf, ext, seed, pad, acc, local =>
           let ty = mslType cf.red.accTy
               rv = "v" ++ show cf.redId
               simd = mslSimd cf.red.step
               seeded = \v => ext ++ " > 0l ? " ++ mslCombine cf.red.step seed v ++ " : " ++ seed
               leader = \s => emitLine ind ("if (" ++ lane ++ " == 0u) { " ++ rv ++ " = " ++ seeded rv ++ ";") s
               merged = case m of
                 GlobalBlock => leader (emitGlobalCombine cf.red (artifactSpec a).blockX pad rv acc local)
                 RowWarp     => leader (emitLine ind (ty ++ " " ++ rv ++ " = " ++ simd acc ++ ";") local)
                 SharedPartials =>
                   let incoming = "simd_lane < ((tg_size + 31u) >> 5u) ? as_type<" ++ ty ++ ">(partials[simd_lane]) : " ++ pad
                   in emitLines ind
                     [ acc ++ " = " ++ simd acc ++ ";"
                     , "if (simd_lane == 0u) partials[simd_id] = as_type<uint>(" ++ acc ++ ");"
                     , "threadgroup_barrier(mem_flags::mem_threadgroup);"
                     , acc ++ " = " ++ simd incoming ++ ";"
                     , "const " ++ ty ++ " " ++ rv ++ " = " ++ seeded acc ++ ";" ] local
           in Right (rv, merged))
        bindVar
  in runGpuFold ops merge f

openRow : GpuArtifact p -> String -> (UOpId, UOpId) -> MetalState -> Either MetalFault MetalState
openRow a index (rp, rows) st = do
  root <- demandM a 1 [rows] st
  rName <- lookupVarM root rows
  let row = "v" ++ show rp
  pure (emitLines 1 ["const long " ++ row ++ " = " ++ index ++ ";",
                     "if (" ++ row ++ " < " ++ rName ++ ") {"] (bindVar rp row root))

public export
0 groupOf : LaunchMapping p -> Maybe (RowFoldPlan, Maybe (UOpId, UOpId))
groupOf (MapSingleGroup _ plan) = Just (plan, Nothing)
groupOf (MapGroupPerRow _ _ rp rows plan) = Just (plan, Just (rp, rows))
groupOf _ = Nothing

export
emitMetalGroup : (a : GpuArtifact p) -> (plan : RowFoldPlan) -> (domain : Maybe (UOpId, UOpId)) ->
                 (0 chosen : groupOf (artifactSpec a).launch = Just (plan, domain)) ->
                 (UOpNode -> Nat -> MetalState -> Either MetalFault MetalState) ->
                 (Reduction -> Nat -> String -> MetalState -> Either MetalFault MetalState) ->
                 MetalState -> Either MetalFault MetalState
emitMetalGroup a plan domain _ stmt step st = do
  let parts = show (rowPartialCount (artifactSpec a).blockX)
      init = emitLine 1 ("threadgroup uint partials[" ++ parts ++ "];") st
  start <- maybe (Right (emitLine 1 "{" init)) (\row => openRow a "long(tgid)" row init) domain
  results <- loops plan.folds start
  done <- case plan.output of
    LeaderStores post => emitStmtsSpanM a post 3 stmt
                           (emitLine 2 "if (lid == 0u) {" results)
    ColumnLoop body col width => do
      ready <- demandM a 2 [width] results
      wName <- lookupVarM ready width
      emitStmtsSpanM a body.stmts 3 stmt (stripe 2 "" col wName "lid" "tg_size" ready)
  Right (emitLines 0 ["    }", "  }"] done)
  where
    loops : List CooperativeFold -> MetalState -> Either MetalFault MetalState
    loops [] s = Right s
    loops (f :: rest) s = do
      reduced <- emitFold a 2 SharedPartials f step s
      -- All groups must finish reading before any writer reuses the array.
      loops rest (if isNil rest then reduced else emitLine 2 "threadgroup_barrier(mem_flags::mem_threadgroup);" reduced)

public export
0 warpOf : LaunchMapping p -> Maybe (WarpReduceMatch, Either (Maybe UOpId) (UOpId, UOpId))
warpOf (MapWarpPerRow _ _ rp rows plan) = Just (plan, Right (rp, rows))
warpOf (MapGlobalReduce _ out plan) = Just (plan, Left out)
warpOf _ = Nothing

export
emitMetalWarp : {auto 0 apple : gpuBackend p = BackendMetal} -> (a : GpuArtifact p) ->
                (plan : WarpReduceMatch) -> (dest : Either (Maybe UOpId) (UOpId, UOpId)) ->
                (0 chosen : warpOf (artifactSpec a).launch = Just (plan, dest)) ->
                (UOpNode -> Nat -> MetalState -> Either MetalFault MetalState) ->
                (Reduction -> Nat -> String -> MetalState -> Either MetalFault MetalState) ->
                MetalState -> Either MetalFault MetalState
emitMetalWarp a plan dest _ stmt step st = do
  (ind, merge, start) <- the (Either MetalFault (Nat, FoldMerge, MetalState)) $ case dest of
    Left _ => Right (1, GlobalBlock, st)
    Right row => pure (2, RowWarp, !(openRow a "long(tgid) * long(tg_size >> 5u) + long(simd_id)" row st))
  pre <- emitStmtsSpanM a plan.preS ind stmt start
  reduced <- emitFold a ind merge plan.reduction step pre
  post <- emitStmtsSpanM a plan.postS (S ind) stmt reduced
  done <- case dest of
    Left (Just v) => do
      ready <- demandM a 2 [v] post
      vName <- lookupVarM ready v
      pure (emitLine 2 ("out_result[0] = " ++ vName ++ ";") ready)
    _ => pure post
  pure (emitLines 0 (map (\i => indentStr i ++ "}") (reverse [1..ind])) done)
