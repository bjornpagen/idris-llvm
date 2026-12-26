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
stripe : UOpId -> UOpId -> String -> String -> MetalState -> String
stripe iv ext lane stride st =
  let cursor = "i" ++ show iv in
  "for (ulong " ++ cursor ++ " = ulong(" ++ lane ++ "); " ++ cursor
    ++ " < ulong(max(0l, " ++ nameOf st ext ++ ")); " ++ cursor ++ " += " ++ stride
    ++ ") { const long v" ++ show iv ++ " = long(" ++ cursor ++ ");"

paddingValue : CooperativeFold -> MetalState -> String
paddingValue f st = case f.padding of
  ByIdentity pad => mslIdentity pad f.red.accTy
  BySeed => nameOf st f.red.seed

stripedLoop : CooperativeFold -> Nat -> String -> String ->
              (Reduction -> Nat -> String -> MetalState -> Either MetalFault MetalState) ->
              MetalState -> Either MetalFault MetalState
stripedLoop f ind lane stride step st = do
  let iv = "v" ++ show f.ivId
      acc = "acc" ++ show f.redId
      hdr = mslType f.red.accTy ++ " " ++ acc ++ " = " ++ paddingValue f st
            ++ "; " ++ stripe f.ivId f.red.extent lane stride st
  body <- step f.red (S ind) acc (emitLine ind hdr (bindVar f.ivId iv st))
  Right (emitLine ind "}" body)

seeded : CooperativeFold -> MetalState -> String -> String
seeded f st value =
  let seed = nameOf st f.red.seed
  in nameOf st f.red.extent ++ " > 0l ? " ++ mslCombine f.red.step seed value ++ " : " ++ seed

openRow : GpuKernelSpec p -> String -> (UOpId, UOpId) -> MetalState -> Either MetalFault MetalState
openRow spec index (rp, rows) st = do
  root <- demandM spec.body (indexKernel spec) 1 [rows] st
  let row = "v" ++ show rp
  pure (emitLines 1 ["const long " ++ row ++ " = " ++ index ++ ";",
                     "if (" ++ row ++ " < " ++ nameOf root rows ++ ") {"] (bindVar rp row root))

export
emitMetalGroup : GpuKernelSpec p -> IndexedGraph -> RowFoldPlan -> Maybe (UOpId, UOpId) ->
                 (UOpNode -> Nat -> MetalState -> Either MetalFault MetalState) ->
                 (Reduction -> Nat -> String -> MetalState -> Either MetalFault MetalState) ->
                 MetalState -> Either MetalFault MetalState
emitMetalGroup spec ig plan domain stmt step st = do
  let parts = show (rowPartialCount spec.blockX)
      init = emitLine 1 ("threadgroup uint partials[" ++ parts ++ "];") st
  start <- maybe (Right (emitLine 1 "{" init)) (\row => openRow spec "long(tgid)" row init) domain
  results <- loops plan.folds start
  done <- case plan.output of
    LeaderStores post => emitStmtsSpanM ig post 3 stmt
                           (emitLine 2 "if (lid == 0u) {" results)
    ColumnLoop body col width => do
      ready <- demandM spec.body ig 2 [width] results
      let hdr = stripe col width "lid" "tg_size" ready
      emitStmtsSpanM ig body.stmts 3 stmt
        (emitLine 2 hdr (bindVar col ("v" ++ show col) ready))
  Right (emitLines 0 ["    }", "  }", "}"] done)
  where
    loops : List CooperativeFold -> MetalState -> Either MetalFault MetalState
    loops [] s = Right s
    loops (f :: rest) s = do
      ready <- demandM spec.body ig 2 [f.red.extent, f.red.seed] s
      local <- stripedLoop f 2 "lid" "tg_size" step ready
      let ty = mslType f.red.accTy
          rv = "v" ++ show f.redId
          acc = "acc" ++ show f.redId
          simd = mslSimd f.red.step
          incoming = "simd_lane < ((tg_size + 31u) >> 5u) ? as_type<" ++ ty
                    ++ ">(partials[simd_lane]) : " ++ paddingValue f local
          -- All SIMD groups read the same partials. No writer can reuse
          -- the array until every group has finished its read.
          reduced = emitLines 2
            [ acc ++ " = " ++ simd acc ++ ";"
            , "if (simd_lane == 0u) partials[simd_id] = as_type<uint>(" ++ acc ++ ");"
            , "threadgroup_barrier(mem_flags::mem_threadgroup);"
            , acc ++ " = " ++ simd incoming ++ ";"
            , "const " ++ ty ++ " " ++ rv ++ " = " ++ seeded f local acc ++ ";" ] local
          next = if isNil rest then reduced else emitLine 2 "threadgroup_barrier(mem_flags::mem_threadgroup);" reduced
      loops rest (bindVar f.redId rv next)

export
emitMetalWarp : GpuKernelSpec p -> IndexedGraph -> WarpReduceMatch ->
                Either (Maybe UOpId) (UOpId, UOpId) ->
                (UOpNode -> Nat -> MetalState -> Either MetalFault MetalState) ->
                (Reduction -> Nat -> String -> MetalState -> Either MetalFault MetalState) ->
                MetalState -> Either MetalFault MetalState
emitMetalWarp spec ig plan dest stmt step st = do
  let wm = plan.reduction
      rv = "v" ++ show wm.redId
  (ind, lane, stride, st2) <- case dest of
    Left _ => Right (1, "lid", "tg_size", st)
    Right row => pure (2, "simd_lane", "32ul", !(openRow spec "long(tgid) * long(tg_size >> 5u) + long(simd_id)" row st))
  pre <- emitStmtsSpanM ig plan.preS ind stmt st2
  st3 <- demandM spec.body ig ind [wm.red.extent, wm.red.seed] pre
  st4 <- stripedLoop wm ind lane stride step st3
  let acc = "acc" ++ show wm.redId
      st6 = case dest of
        Left _ => emitGlobalCombine wm.red spec.blockX (paddingValue wm st3) rv acc st4
        Right _ => emitLine ind (mslType wm.red.accTy ++ " " ++ rv ++ " = " ++ mslSimd wm.red.step acc ++ ";") st4
      finish = "if (" ++ lane ++ " == 0u) { " ++ rv ++ " = " ++ seeded wm st6 rv ++ ";"
  st7 <- emitStmtsSpanM ig plan.postS (S ind) stmt
                            (emitLine ind finish (bindVar wm.redId rv st6))
  done <- case dest of
    Left (Just v) => do
      ready <- demandM spec.body ig 2 [v] st7
      pure (emitLine 2 ("out_result[0] = " ++ nameOf ready v ++ ";") ready)
    _ => pure st7
  pure (emitLines 0 (map (\i => indentStr i ++ "}") (reverse [0..ind])) done)
