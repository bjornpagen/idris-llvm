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

||| Closed threadgroup reduction combine strategy for `MapGlobalReduce`:
||| - `GlobalSimd sfn`: 2-stage SIMDgroup intrinsic + 32-slot scratch combine.
||| - `GlobalSmem cap`: general tree reduction over `threadgroup T _smem[cap]`
|||   with power-of-2 ceiling stride so every `tg_size` (including non-pow2)
|||   combines all active threads within the shared-memory budget.
data GlobalCombinePlan
  = GlobalSimd String
  | GlobalSmem Nat

globalCombinePlanFor : AcOp -> Ty -> Nat -> GlobalCombinePlan
globalCombinePlanFor ac ty blockX =
  if tySupportsWarpSimdCombine BackendMetal ty
    then GlobalSimd (mslSimdFn ac)
    else GlobalSmem (max 1 blockX)

emitGlobalCombine : AcOp -> String -> String -> String -> String -> GlobalCombinePlan -> MetalState -> MetalState
emitGlobalCombine _ tnm ident rv acc (GlobalSimd sfn) st =
  emitLines 1
    [ acc ++ " = " ++ sfn ++ "(" ++ acc ++ "); threadgroup " ++ tnm ++ " _smem[32]; if (simd_lane == 0u) _smem[simd_id] = " ++ acc ++ "; threadgroup_barrier(mem_flags::mem_threadgroup);"
    , tnm ++ " " ++ rv ++ " = " ++ ident ++ "; if (simd_id == 0u) { " ++ rv ++ " = " ++ sfn ++ "((simd_lane < ((tg_size + 31u) >> 5u)) ? _smem[simd_lane] : " ++ ident ++ "); }" ] st
emitGlobalCombine ac tnm _ rv acc (GlobalSmem smemCap) st =
  emitLines 1
    [ "threadgroup " ++ tnm ++ " _smem[" ++ show smemCap ++ "]; _smem[lid] = " ++ acc ++ "; threadgroup_barrier(mem_flags::mem_threadgroup);"
    , "uint _s = 1u; while ((_s << 1u) < tg_size) _s <<= 1u;"
    , "for (; _s > 0u; _s >>= 1u) { if (lid < _s && lid + _s < tg_size) _smem[lid] = " ++ mslCombine ac "_smem[lid]" "_smem[lid + _s]" ++ "; threadgroup_barrier(mem_flags::mem_threadgroup); }"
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
              (RegionId -> Nat -> String -> AcOp -> MetalState -> Either String MetalState) ->
              MetalState -> Either String MetalState
stripedLoop f ind lane stride step st = do
  let iv = "v" ++ show f.ivId
      acc = "acc" ++ show f.redId
      hdr = (mslTyInfo f.red.accTy).name ++ " " ++ acc ++ " = " ++ paddingValue f st
            ++ "; " ++ stripe f.ivId f.red.extent lane stride st
  body <- step f.red.bodyId (S ind) acc f.red.combiner (emitLine ind hdr (bindVar f.ivId iv st))
  Right (emitLine ind "}" body)

seeded : CooperativeFold -> MetalState -> String -> String
seeded f st value =
  let seed = nameOf st f.red.seed
  in nameOf st f.red.extent ++ " > 0l ? " ++ mslCombine f.red.combiner seed value ++ " : " ++ seed

export
emitMetalGroup : GpuKernelSpec -> IndexedGraph -> RowFoldPlan -> Maybe (UOpId, UOpId) ->
                 (UOpNode -> Nat -> MetalState -> Either String MetalState) ->
                 (RegionId -> Nat -> String -> AcOp -> MetalState -> Either String MetalState) ->
                 MetalState -> Either String MetalState
emitMetalGroup spec ig plan domain stmt step st = do
  let fg = spec.body
      parts = show (rowPartialCount spec.blockX)
      st1 = bindRootParams spec ig (emitSignature spec ig False st)
      init = emitLine 1 ("threadgroup uint partials[" ++ parts ++ "];") st1
  start <- case domain of
    Nothing => Right (emitLine 1 "{" init)
    Just (rp, rows) => do
      root <- demandM fg ig 1 [rows] init
      let row = "v" ++ show rp
      Right (emitLines 1
        [ "const long " ++ row ++ " = long(tgid);"
        , "if (" ++ row ++ " < " ++ nameOf root rows ++ ") {" ] (bindVar rp row root))
  results <- loops plan.folds start
  done <- case plan.output of
    LeaderStores post => emitStmtsSpanM ig post 3 stmt
                           (emitLine 2 "if (lid == 0u) {" results)
    ColumnLoop body col width => do
      ready <- demandM fg ig 2 [width] results
      let hdr = stripe col width "lid" "tg_size" ready
      emitStmtsSpanM ig body.stmts 3 stmt
        (emitLine 2 hdr (bindVar col ("v" ++ show col) ready))
  Right (emitLines 0 ["    }", "  }", "}"] done)
  where
    loops : List CooperativeFold -> MetalState -> Either String MetalState
    loops [] s = Right s
    loops (f :: rest) s = do
      ready <- demandM spec.body ig 2 [f.red.extent, f.red.seed] s
      local <- stripedLoop f 2 "lid" "tg_size" step ready
      let ty = (mslTyInfo f.red.accTy).name
          rv = "v" ++ show f.redId
          acc = "acc" ++ show f.redId
          simd = mslSimdFn f.red.combiner
          -- All SIMD groups read the same partials. No writer can reuse
          -- the array until every group has finished its read.
          reduced = emitLines 2
            [ acc ++ " = " ++ simd ++ "(" ++ acc ++ ");"
            , "if (simd_lane == 0u) partials[simd_id] = as_type<uint>(" ++ acc ++ ");"
            , "threadgroup_barrier(mem_flags::mem_threadgroup);"
            , acc ++ " = " ++ simd ++ "(simd_lane < ((tg_size + 31u) >> 5u) ? as_type<" ++ ty
              ++ ">(partials[simd_lane]) : " ++ paddingValue f local ++ ");"
            , "const " ++ ty ++ " " ++ rv ++ " = " ++ seeded f local acc ++ ";" ] local
          next = if isNil rest then reduced else emitLine 2 "threadgroup_barrier(mem_flags::mem_threadgroup);" reduced
      loops rest (bindVar f.redId rv next)

export
emitMetalWarp : GpuKernelSpec -> IndexedGraph -> WarpReduceMatch ->
                Either (Maybe UOpId) (UOpId, UOpId) ->
                (UOpNode -> Nat -> MetalState -> Either String MetalState) ->
                (RegionId -> Nat -> String -> AcOp -> MetalState -> Either String MetalState) ->
                MetalState -> Either String MetalState
emitMetalWarp spec ig plan dest stmt step st0 = do
  let wm = plan.reduction
  let fg = spec.body
      tnm = (mslTyInfo wm.red.accTy).name
      rv = "v" ++ show wm.redId
      st1 = bindRootParams spec ig (emitSignature spec ig True st0)
  (ind, lane, stride, st2) <- case dest of
    Left _ => Right (1, "lid", "tg_size", st1)
    Right (rp, rows) => do
      root <- demandM fg ig 1 [rows] st1
      let row = "v" ++ show rp
          header = "const long " ++ row ++ " = long(tgid) * long(tg_size >> 5u) + long(simd_id); if ("
                   ++ row ++ " < " ++ nameOf root rows ++ ") {"
      Right (2, "simd_lane", "32ul", emitLine 1 header (bindVar rp row root))
  pre <- emitStmtsSpanM ig plan.preS ind stmt st2
  st3 <- demandM fg ig ind [wm.red.extent, wm.red.seed] pre
  st4 <- stripedLoop wm ind lane stride step st3
  let acc = "acc" ++ show wm.redId
      st6 = case dest of
        Left _ => emitGlobalCombine wm.red.combiner tnm (paddingValue wm st3) rv acc (globalCombinePlanFor wm.red.combiner wm.red.accTy spec.blockX) st4
        Right _ => emitLine ind (tnm ++ " " ++ rv ++ " = " ++ mslSimdFn wm.red.combiner ++ "(" ++ acc ++ ");") st4
      finish = "if (" ++ lane ++ " == 0u) { " ++ rv ++ " = " ++ seeded wm st6 rv ++ ";"
  st7 <- emitStmtsSpanM ig plan.postS (S ind) stmt
                            (emitLine ind finish (bindVar wm.redId rv st6))
  case dest of
    Left out => do
      st8 <- case out of
        Nothing => Right st7
        Just v => do
          ready <- demandM fg ig 2 [v] st7
          pure (emitLine 2 ("out_result[0] = " ++ nameOf ready v ++ ";") ready)
      pure (emitLines 0 ["  }", "}"] st8)
    Right _ => pure (emitLines 0 ["    }", "  }", "}"] st7)
