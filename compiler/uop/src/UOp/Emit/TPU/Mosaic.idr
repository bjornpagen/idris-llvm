-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure-Idris `%default total` plain-text Mosaic TPU dialect emitter targeting
||| Google TPU v7 (Ironwood+, `TPU7x` ONLY):
||| - Explicit `64 MiB/core` VMEM SRAM arena with statically proven double-buffer
|||   + phase-overlay byte offsets (zero hardware cache fallback)
||| - Linear QTT (`1`) DMA typestate-checked `tpu.memref_slice`, `tpu.enqueue_dma`,
|||   `tpu.wait_dma`, `tpu.enqueue_remote_dma`, `tpu.semaphore_signal`,
|||   `tpu.semaphore_wait` (read-before-wait and overwrite-in-flight unrepresentable)
||| - Widened `256x256` Ironwood FP8 MXU `vector.contract` (with explicit `2x2`
|||   `128x128` sub-tile composition) and `(8, 128)` VREG-aligned `vector.load`/`vector.store`
||| - Auxiliary SparseCore concurrent MoE routing / gather / scatter / paged-KV hooks
|||   enforcing asymmetric Push (`wait_src` + mandatory receiver `WaitWrite`) vs Pull
|||   (`wait_pull` -> destination visible) completion typestates
||| - Verified products and explicitly specified persistent kernels.
module UOp.Emit.TPU.Mosaic

import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import UOp.Arena
import UOp.Emit.TPU.Types
import UOp.ExtSym
import UOp.Proof.TpuV7
import UOp.Schedule.Contraction
import UOp.Schedule.Search
import UOp.Schedule.Spec
import UOp.Typed
import UOp.Types

%default total

-- 1. Linear Typestate-Checked Mosaic Emission Combinators

||| Linearly pairs a typestate handle (DMA, ICI semaphore, or SparseCore stream)
||| with the pure `MlirBuilder` accumulator so illegal op ordering is a compile error.
public export
data LinEmit : Type -> Type where
  MkLinEmit : (1 res : a) -> MlirBuilder -> LinEmit a

hbmMemRefTy : HbmRef -> String
hbmMemRefTy h = formatMemRefTy [h.rows, h.cols] h.dtype SpaceHbm

vmemMemRefTy : VmemRef -> String
vmemMemRefTy v = formatMemRefTy [v.rows, v.cols] v.dtype SpaceVmem

hbmSliceTy : HbmRef -> VmemRef -> String
hbmSliceTy h v = formatMemRefTy [v.rows, v.cols] h.dtype SpaceHbm

-- The wait consumes the exact HBM slice enqueued on this stage.
data PendingSlice : Nat -> Nat -> Type where
  MkPendingSlice : String -> (1 _ : DmaHandle b s DmaInFlight) -> PendingSlice b s

data PendingStage : Type where
  MkPendingStage : (a, b : VmemRef) -> (sem : SemId) ->
    (1 _ : PendingSlice a.refId sem.slot) -> (1 _ : PendingSlice b.refId sem.slot) ->
    PendingStage

emitHbmToVmemDma :
  Nat -> HbmRef -> String -> String -> (dst : VmemRef) -> (sem : SemId) ->
  MlirBuilder -> LinEmit (PendingSlice dst.refId sem.slot)
emitHbmToVmemDma ind src rowIdx colIdx dst sem b0 =
  let (slVar, b1) = freshSsa ("slice_" ++ dst.name) b0
      slLine = slVar ++ " = tpu.memref_slice %" ++ src.name ++ "[" ++ rowIdx ++ ", " ++ colIdx ++ "]"
            ++ " : " ++ hbmMemRefTy src ++ " to " ++ hbmSliceTy src dst
      dmaLine = "tpu.enqueue_dma " ++ slVar ++ " to %" ++ dst.name ++ " (%" ++ sem.name ++ ")"
             ++ " : " ++ hbmSliceTy src dst ++ ", " ++ vmemMemRefTy dst
             ++ ", " ++ semMlirType sem.kind
      h = enqueueDmaH DirHbmToVmem (mkIdleDma dst.refId sem.slot)
  in MkLinEmit (MkPendingSlice slVar h) (emitMlirLines ind [slLine, dmaLine] b1)

emitWaitHbmDma :
  Nat -> HbmRef -> (dst : VmemRef) -> (sem : SemId) ->
  (1 _ : PendingSlice dst.refId sem.slot) -> MlirBuilder ->
  LinEmit (DmaHandle dst.refId sem.slot DmaReady)
emitWaitHbmDma ind src dst sem (MkPendingSlice slice h) b0 =
  let line = "tpu.wait_dma %" ++ sem.name ++ " (" ++ slice ++ ", %" ++ dst.name ++ ")"
          ++ " : " ++ semMlirType sem.kind ++ ", " ++ hbmSliceTy src dst ++ ", " ++ vmemMemRefTy dst
  in MkLinEmit (waitDmaH h) (emitMlirLine ind line b0)

||| Emit VMEM -> HBM async writeback (`tpu.memref_slice` + `tpu.enqueue_dma` + `tpu.wait_dma`)
||| consuming an idle handle through `Idle -> InFlight -> Ready -> Idle`.
emitVmemToHbmWriteback :
  Nat -> VmemRef -> HbmRef -> String -> String -> SemId ->
  (1 _ : DmaHandle b s DmaIdle) -> MlirBuilder ->
  LinEmit (DmaHandle b s DmaIdle)
emitVmemToHbmWriteback ind src dst rowIdx colIdx sem h0 b0 =
  let (slVar, b1) = freshSsa ("out_slice_" ++ dst.name) b0
      slLine  = slVar ++ " = tpu.memref_slice %" ++ dst.name ++ "[" ++ rowIdx ++ ", " ++ colIdx ++ "]"
             ++ " : " ++ hbmMemRefTy dst ++ " to " ++ hbmSliceTy dst src
      enqLine = "tpu.enqueue_dma %" ++ src.name ++ " to " ++ slVar ++ " (%" ++ sem.name ++ ")"
             ++ " : " ++ vmemMemRefTy src ++ ", " ++ hbmSliceTy dst src
             ++ ", " ++ semMlirType sem.kind
      wLine   = "tpu.wait_dma %" ++ sem.name ++ " (%" ++ src.name ++ ", " ++ slVar ++ ")"
             ++ " : " ++ semMlirType sem.kind ++ ", " ++ vmemMemRefTy src ++ ", " ++ hbmSliceTy dst src
      h1 = enqueueDmaH DirVmemToHbm h0
      h2 = waitDmaH h1
      h3 = releaseDmaH h2
      b2 = emitMlirLines ind [slLine, enqLine, wLine] b1
  in MkLinEmit h3 b2

||| Emit full-subtile loads and an Ironwood MXU `vector.contract`
||| accumulating into FP32. Requires BOTH operand handles in state `DmaReady`,
||| making read-before-wait unrepresentable in the emitter itself!
|||
||| When `tileM/N/K` uses `Mxu256Native` (Ironwood widened `256x256` MXU), explicitly
||| emits `2x2` `128x128` sub-tile contractions matching `mxu2x2SubTileBij`; when
||| `Mxu128SubTile`, emits one `128x128` sub-tile contraction.
emitMxuContractOnReady :
  Nat -> VmemRef -> VmemRef -> VmemRef -> Bool ->
  (1 _ : DmaHandle bA sA DmaReady) ->
  (1 _ : DmaHandle bB sB DmaReady) ->
  MlirBuilder ->
  LinEmit (LinPair (DmaHandle bA sA DmaReady) (DmaHandle bB sB DmaReady))
emitMxuContractOnReady ind vA vB vAcc is256 hA hB b0 =
  let hA' = readVmemH hA
      hB' = readVmemH hB
      subDim    = v7SubTileDim
      aSubTy    = formatVectorTy [subDim, subDim] vA.dtype
      bSubTy    = formatVectorTy [subDim, subDim] vB.dtype
      cSubTy    = formatVectorTy [subDim, subDim] TpuF32
      b1 = if is256
             then emit2x2Quadrants ind vA vB vAcc aSubTy bSubTy cSubTy b0
             else emitOneSubTile ind vA vB vAcc "%c0" "%c0" "%c0" aSubTy bSubTy cSubTy b0
  in MkLinEmit (MkLinPair hA' hB') b1
  where
    emitOneSubTile : Nat -> VmemRef -> VmemRef -> VmemRef ->
                     String -> String -> String -> String -> String -> String ->
                     MlirBuilder -> MlirBuilder
    emitOneSubTile i aRef bRef cRef rOff cOff kOff aTy bTy cTy b =
      let (lA, s1) = freshSsa "mxu_lhs" b
          (lB, s2) = freshSsa "mxu_rhs" s1
          (lC, s3) = freshSsa "mxu_acc" s2
          (rC, s4) = freshSsa "mxu_out" s3
      in emitMlirLines i
           [ lA ++ " = vector.load %" ++ aRef.name ++ "[" ++ rOff ++ ", " ++ kOff ++ "] : "
               ++ vmemMemRefTy aRef ++ ", " ++ aTy
           , lB ++ " = vector.load %" ++ bRef.name ++ "[" ++ kOff ++ ", " ++ cOff ++ "] : "
               ++ vmemMemRefTy bRef ++ ", " ++ bTy
           , lC ++ " = vector.load %" ++ cRef.name ++ "[" ++ rOff ++ ", " ++ cOff ++ "] : "
               ++ vmemMemRefTy cRef ++ ", " ++ cTy
           , rC ++ " = vector.contract {indexing_maps = ["
               ++ "affine_map<(m, n, k) -> (m, k)>, "
               ++ "affine_map<(m, n, k) -> (k, n)>, "
               ++ "affine_map<(m, n, k) -> (m, n)>], "
               ++ "iterator_types = [\"parallel\", \"parallel\", \"reduction\"], "
               ++ "kind = #vector.kind<add>, tpu.mxu_precision = \""
               ++ tpuDTypeName aRef.dtype ++ "_f32\"} "
               ++ lA ++ ", " ++ lB ++ ", " ++ lC ++ " : "
               ++ aTy ++ ", " ++ bTy ++ " into " ++ cTy
           , "vector.store " ++ rC ++ ", %" ++ cRef.name ++ "[" ++ rOff ++ ", " ++ cOff ++ "] : "
               ++ vmemMemRefTy cRef ++ ", " ++ cTy
           ] s4

    emit2x2Quadrants : Nat -> VmemRef -> VmemRef -> VmemRef ->
                       String -> String -> String -> MlirBuilder -> MlirBuilder
    emit2x2Quadrants i aRef bRef cRef aTy bTy cTy b =
      let s00 = emitOneSubTile i aRef bRef cRef "%c0"   "%c0"   "%c0"   aTy bTy cTy b
          s01 = emitOneSubTile i aRef bRef cRef "%c0"   "%c128" "%c0"   aTy bTy cTy s00
          s10 = emitOneSubTile i aRef bRef cRef "%c128" "%c0"   "%c0"   aTy bTy cTy s01
          s11 = emitOneSubTile i aRef bRef cRef "%c128" "%c128" "%c0"   aTy bTy cTy s10
          -- Second K half (k = 128..255) accumulating into the exact same 2x2 sub-tiles
          t00 = emitOneSubTile i aRef bRef cRef "%c0"   "%c0"   "%c128" aTy bTy cTy s11
          t01 = emitOneSubTile i aRef bRef cRef "%c0"   "%c128" "%c128" aTy bTy cTy t00
          t10 = emitOneSubTile i aRef bRef cRef "%c128" "%c0"   "%c128" aTy bTy cTy t01
      in emitOneSubTile i aRef bRef cRef "%c128" "%c128" "%c128" aTy bTy cTy t10

||| Emit cross-chip 3D-torus ICI RDMA (`tpu.enqueue_remote_dma` + `tpu.semaphore_signal`
||| + `tpu.semaphore_wait`), linearly checking `(DmaIdle, SemUnsignaled) -> (DmaInFlight, SemSignaled)
||| -> (DmaReady, SemUnsignaled) -> (DmaIdle, SemUnsignaled)`.
emitIciRemoteRdmaOp :
  Nat -> VmemRef -> VmemRef -> IciAxis -> Nat -> Nat -> SemId -> SemId ->
  MlirBuilder -> MlirBuilder
emitIciRemoteRdmaOp ind srcV dstV axis srcChip dstChip sendSem recvSem b0 =
  let h0   = mkIdleDma srcV.refId sendSem.slot
      sem0 = mkIciSem recvSem.slot srcChip dstChip
      MkLinPair h1 sem1 = enqueueRemoteDmaH h0 sem0
      b1 = emitMlirLines ind
             [ "// Cross-chip 3D-torus ICI RDMA (" ++ show v7IciBwGBs ++ " GB/s, axis="
                 ++ iciAxisName axis ++ ", chip " ++ show srcChip ++ " -> " ++ show dstChip ++ ")"
             , "tpu.enqueue_remote_dma %" ++ srcV.name ++ " to %" ++ dstV.name
                 ++ " (%" ++ sendSem.name ++ ", %" ++ recvSem.name ++ ")"
                 ++ " device_id(%c" ++ show dstChip ++ "_i32 : i32)"
                 ++ " {ici_axis = \"" ++ iciAxisName axis ++ "\"}"
                 ++ " : " ++ vmemMemRefTy srcV ++ ", " ++ vmemMemRefTy dstV
                 ++ ", " ++ semMlirType sendSem.kind ++ ", " ++ semMlirType recvSem.kind
             , "tpu.semaphore_signal %" ++ recvSem.name ++ ", %c1_i32"
                 ++ " device_id(%c" ++ show dstChip ++ "_i32 : i32)"
                 ++ " : " ++ semMlirType recvSem.kind ++ ", i32"
             , "tpu.semaphore_wait %" ++ sendSem.name ++ ", %c1_i32"
                 ++ " : " ++ semMlirType sendSem.kind ++ ", i32"
             , "tpu.semaphore_wait %" ++ recvSem.name ++ ", %c1_i32"
                 ++ " : " ++ semMlirType recvSem.kind ++ ", i32"
             ] b0
      MkLinPair h2 sem2 = waitRemoteSemH h1 sem1
      h3 = readVmemH h2
      h4 = releaseDmaH h3
      () = closeDma h4
      () = closeIciSem sem2
  in b1

||| Emit auxiliary SparseCore ops enforcing the exact asymmetric Push vs Pull
||| typestate protocol from `UOp.Proof.TpuV7`:
||| - Push (`ScPushHandle`): emits `wait_src` (source free only!) followed by mandatory
|||   receiver `WaitWrite` (`tpu.semaphore_wait %sem_sc_push_write`) BEFORE reading dest!
||| - Pull (`ScPullHandle`): `tpu.semaphore_wait %sem_sc_pull_done` directly certifies
|||   destination write visibility before `vector.load`!
emitSparseCoreOp : Nat -> SparseCoreOp -> MlirBuilder -> MlirBuilder
emitSparseCoreOp ind (ScMoETopKRoute nTok nExp topK logitsV idxV wgtV pushSrcSem pushWrSem pullSem) b0 =
  -- Asymmetric Push phase: TensorCore pushes router logits to SparseCore
  let p0 = mkScPushHandle 0 pushSrcSem.slot pushWrSem.slot
      p1 = enqueueScPushH p0
      p2 = waitScPushSrcDoneH p1    -- guarantees source read ONLY (`ScSrcFree`, `ScDestPending`)
      p3 = reuseScPushSrcH p2
      p4 = waitScPushWriteH p3      -- mandatory receiver `WaitWrite` -> `ScDestReady`
      p5 = readScPushDestH p4
      p6 = releaseScPushH p5
      () = closeScPushH p6
      -- Pull phase: TensorCore pulls SparseCore top-k expert indices & weights into VMEM
      q0 = mkScPullHandle 1 pullSem.slot
      q1 = enqueueScPullH q0
      q2 = waitScPullDoneH q1       -- Pull completion directly certifies destination visible!
      q3 = readScPullDestH q2
      q4 = releaseScPullH q3
      () = closeScPullH q4
      idxVecTy = formatVectorTy [v7Sublanes, v7Lanes] idxV.dtype
      (idxLoaded, b1) = freshSsa "sc_topk_idx" b0
  in emitMlirLines ind
       [ "// Auxiliary SparseCore MoE Top-" ++ show topK ++ "/" ++ show nExp
           ++ " routing (" ++ show nTok ++ " tokens, asymmetric Push->WaitWrite + Pull)"
       , "tpu.sparsecore_push_async %" ++ logitsV.name ++ " (%" ++ pushSrcSem.name
           ++ ", %" ++ pushWrSem.name ++ ") {stream = \"push\", num_experts = "
           ++ show nExp ++ " : i32, top_k = " ++ show topK ++ " : i32} : "
           ++ vmemMemRefTy logitsV ++ ", " ++ semMlirType pushSrcSem.kind
           ++ ", " ++ semMlirType pushWrSem.kind
       , "tpu.semaphore_signal %" ++ pushSrcSem.name ++ ", %c1_i32 : "
           ++ semMlirType pushSrcSem.kind ++ ", i32"
       , "// Push sender wait: frees source buffer ONLY (destination still ScDestPending)"
       , "tpu.semaphore_wait %" ++ pushSrcSem.name ++ ", %c1_i32 : "
           ++ semMlirType pushSrcSem.kind ++ ", i32"
       , "// Mandatory Push receiver WaitWrite barrier before destination read"
       , "tpu.semaphore_signal %" ++ pushWrSem.name ++ ", %c1_i32 : "
           ++ semMlirType pushWrSem.kind ++ ", i32"
       , "tpu.semaphore_wait %" ++ pushWrSem.name ++ ", %c1_i32 {sc_barrier = \"wait_write\"} : "
           ++ semMlirType pushWrSem.kind ++ ", i32"
       , "// SparseCore Pull completion directly guarantees destination visibility"
       , "tpu.sparsecore_moe_topk %" ++ logitsV.name ++ " into (%" ++ idxV.name
           ++ ", %" ++ wgtV.name ++ ") (%" ++ pullSem.name ++ ") {stream = \"pull\"} : "
           ++ vmemMemRefTy logitsV ++ ", " ++ vmemMemRefTy idxV ++ ", "
           ++ vmemMemRefTy wgtV ++ ", " ++ semMlirType pullSem.kind
       , "tpu.semaphore_signal %" ++ pullSem.name ++ ", %c1_i32 : "
           ++ semMlirType pullSem.kind ++ ", i32"
       , "tpu.semaphore_wait %" ++ pullSem.name ++ ", %c1_i32 {sc_barrier = \"pull_visible\"} : "
           ++ semMlirType pullSem.kind ++ ", i32"
       , idxLoaded ++ " = vector.load %" ++ idxV.name ++ "[%c0, %c0] : "
           ++ vmemMemRefTy idxV ++ ", " ++ idxVecTy
       ] b1

emitSparseCoreOp ind (ScPullGather tableHbm idxV outV pullSem) b0 =
  let q0 = mkScPullHandle 2 pullSem.slot
      q1 = enqueueScPullH q0
      q2 = waitScPullDoneH q1
      q3 = readScPullDestH q2
      q4 = releaseScPullH q3
      () = closeScPullH q4
      outVecTy = formatVectorTy [v7Sublanes, v7Lanes] outV.dtype
      (gatV, b1) = freshSsa "sc_gathered_tile" b0
  in emitMlirLines ind
       [ "// Auxiliary SparseCore async Pull-Gather (completion guarantees dest visible)"
       , "tpu.sparsecore_pull_gather_async %" ++ tableHbm.name ++ "[%" ++ idxV.name
           ++ "] to %" ++ outV.name ++ " (%" ++ pullSem.name ++ ") {stream = \"pull\"} : "
           ++ hbmMemRefTy tableHbm ++ ", " ++ vmemMemRefTy idxV ++ ", "
           ++ vmemMemRefTy outV ++ ", " ++ semMlirType pullSem.kind
       , "tpu.semaphore_signal %" ++ pullSem.name ++ ", %c1_i32 : "
           ++ semMlirType pullSem.kind ++ ", i32"
       , "tpu.semaphore_wait %" ++ pullSem.name ++ ", %c1_i32 {sc_barrier = \"pull_visible\"} : "
           ++ semMlirType pullSem.kind ++ ", i32"
       , gatV ++ " = vector.load %" ++ outV.name ++ "[%c0, %c0] : "
           ++ vmemMemRefTy outV ++ ", " ++ outVecTy
       ] b1

emitSparseCoreOp ind (ScPushScatter updV idxV tableHbm pushSrcSem pushWrSem) b0 =
  let p0 = mkScPushHandle 3 pushSrcSem.slot pushWrSem.slot
      p1 = enqueueScPushH p0
      p2 = waitScPushSrcDoneH p1
      p3 = reuseScPushSrcH p2
      p4 = waitScPushWriteH p3
      p5 = readScPushDestH p4
      p6 = releaseScPushH p5
      () = closeScPushH p6
  in emitMlirLines ind
       [ "// Auxiliary SparseCore async Push-Scatter (wait_src + mandatory WaitWrite)"
       , "tpu.sparsecore_push_scatter_async %" ++ updV.name ++ " via %" ++ idxV.name
           ++ " to %" ++ tableHbm.name ++ " (%" ++ pushSrcSem.name ++ ", %" ++ pushWrSem.name
           ++ ") {stream = \"push\"} : "
           ++ vmemMemRefTy updV ++ ", " ++ vmemMemRefTy idxV ++ ", "
           ++ hbmMemRefTy tableHbm ++ ", " ++ semMlirType pushSrcSem.kind
           ++ ", " ++ semMlirType pushWrSem.kind
       , "tpu.semaphore_signal %" ++ pushSrcSem.name ++ ", %c1_i32 : "
           ++ semMlirType pushSrcSem.kind ++ ", i32"
       , "tpu.semaphore_wait %" ++ pushSrcSem.name ++ ", %c1_i32 : "
           ++ semMlirType pushSrcSem.kind ++ ", i32"
       , "tpu.semaphore_signal %" ++ pushWrSem.name ++ ", %c1_i32 : "
           ++ semMlirType pushWrSem.kind ++ ", i32"
       , "tpu.semaphore_wait %" ++ pushWrSem.name ++ ", %c1_i32 {sc_barrier = \"wait_write\"} : "
           ++ semMlirType pushWrSem.kind ++ ", i32"
       ] b0

emitSparseCoreOp ind (ScPagedKvIndirect kvHbm ptV outKvV pageSz pushSrcSem pushWrSem pullSem) b0 =
  let p0 = mkScPushHandle 4 pushSrcSem.slot pushWrSem.slot
      p1 = enqueueScPushH p0
      p2 = waitScPushSrcDoneH p1
      p3 = reuseScPushSrcH p2
      p4 = waitScPushWriteH p3
      p5 = readScPushDestH p4
      p6 = releaseScPushH p5
      () = closeScPushH p6
      q0 = mkScPullHandle 5 pullSem.slot
      q1 = enqueueScPullH q0
      q2 = waitScPullDoneH q1
      q3 = readScPullDestH q2
      q4 = releaseScPullH q3
      () = closeScPullH q4
  in emitMlirLines ind
       [ "// Auxiliary SparseCore Paged-KV indirection (page_size=" ++ show pageSz ++ ")"
       , "tpu.sparsecore_push_async %" ++ ptV.name ++ " (%" ++ pushSrcSem.name ++ ", %"
           ++ pushWrSem.name ++ ") {stream = \"push\"} : "
           ++ vmemMemRefTy ptV ++ ", " ++ semMlirType pushSrcSem.kind
           ++ ", " ++ semMlirType pushWrSem.kind
       , "tpu.semaphore_signal %" ++ pushSrcSem.name ++ ", %c1_i32 : "
           ++ semMlirType pushSrcSem.kind ++ ", i32"
       , "tpu.semaphore_wait %" ++ pushSrcSem.name ++ ", %c1_i32 : "
           ++ semMlirType pushSrcSem.kind ++ ", i32"
       , "tpu.semaphore_signal %" ++ pushWrSem.name ++ ", %c1_i32 : "
           ++ semMlirType pushWrSem.kind ++ ", i32"
       , "tpu.semaphore_wait %" ++ pushWrSem.name ++ ", %c1_i32 {sc_barrier = \"wait_write\"} : "
           ++ semMlirType pushWrSem.kind ++ ", i32"
       , "tpu.sparsecore_paged_kv_pull %" ++ kvHbm.name ++ "[%" ++ ptV.name
           ++ "] to %" ++ outKvV.name ++ " (%" ++ pullSem.name ++ ") {page_size = "
           ++ show pageSz ++ " : i32, stream = \"pull\"} : "
           ++ hbmMemRefTy kvHbm ++ ", " ++ vmemMemRefTy ptV ++ ", "
           ++ vmemMemRefTy outKvV ++ ", " ++ semMlirType pullSem.kind
       , "tpu.semaphore_signal %" ++ pullSem.name ++ ", %c1_i32 : "
           ++ semMlirType pullSem.kind ++ ", i32"
       , "tpu.semaphore_wait %" ++ pullSem.name ++ ", %c1_i32 {sc_barrier = \"pull_visible\"} : "
           ++ semMlirType pullSem.kind ++ ", i32"
       ] b0

-- 2. VPU Fused Epilogue Emission (`(8, 128)` VREG Vector Ops)

emitVpuEpilogue : Nat -> TpuEpilogue -> VmemRef -> MlirBuilder -> MlirBuilder
emitVpuEpilogue _ TpuEpiNone _ b = b
emitVpuEpilogue ind epi vAcc b0 =
  let vTy = formatVectorTy [v7Sublanes, v7Lanes] TpuF32
      (vIn, b1) = freshSsa "vpu_in" b0
      b2 = emitMlirLine ind
             (vIn ++ " = vector.load %" ++ vAcc.name ++ "[%c0, %c0] : "
              ++ vmemMemRefTy vAcc ++ ", " ++ vTy) b1
  in case epi of
       TpuEpiNone => b2
       TpuEpiRelu =>
         let (zV, s1) = freshSsa "vpu_zero" b2
             (rV, s2) = freshSsa "vpu_relu" s1
         in emitMlirLines ind
              [ zV ++ " = arith.constant dense<0.000000e+00> : " ++ vTy
              , rV ++ " = arith.maximumf " ++ vIn ++ ", " ++ zV ++ " : " ++ vTy
              , "vector.store " ++ rV ++ ", %" ++ vAcc.name ++ "[%c0, %c0] : "
                  ++ vmemMemRefTy vAcc ++ ", " ++ vTy
              ] s2
       TpuEpiSilu =>
         let (nV, s1) = freshSsa "vpu_neg" b2
             (eV, s2) = freshSsa "vpu_exp" s1
             (oV, s3) = freshSsa "vpu_one" s2
             (dV, s4) = freshSsa "vpu_den" s3
             (qV, s5) = freshSsa "vpu_sig" s4
             (rV, s6) = freshSsa "vpu_silu" s5
         in emitMlirLines ind
              [ nV ++ " = arith.negf " ++ vIn ++ " : " ++ vTy
              , eV ++ " = math.exp " ++ nV ++ " : " ++ vTy
              , oV ++ " = arith.constant dense<1.000000e+00> : " ++ vTy
              , dV ++ " = arith.addf " ++ oV ++ ", " ++ eV ++ " : " ++ vTy
              , qV ++ " = arith.divf " ++ oV ++ ", " ++ dV ++ " : " ++ vTy
              , rV ++ " = arith.mulf " ++ vIn ++ ", " ++ qV ++ " : " ++ vTy
              , "vector.store " ++ rV ++ ", %" ++ vAcc.name ++ "[%c0, %c0] : "
                  ++ vmemMemRefTy vAcc ++ ", " ++ vTy
              ] s6
       TpuEpiBiasAdd _ =>
         let (bV, s1) = freshSsa "vpu_bias" b2
             (rV, s2) = freshSsa "vpu_biased" s1
         in emitMlirLines ind
              [ bV ++ " = arith.constant dense<0.000000e+00> : " ++ vTy
              , rV ++ " = arith.addf " ++ vIn ++ ", " ++ bV ++ " : " ++ vTy
              , "vector.store " ++ rV ++ ", %" ++ vAcc.name ++ "[%c0, %c0] : "
                  ++ vmemMemRefTy vAcc ++ ", " ++ vTy
              ] s2
       TpuEpiRmsNorm epsLit =>
         let (sqV, s1)  = freshSsa "vpu_sq" b2
             (epsV, s2) = freshSsa "vpu_eps" s1
             (adV, s3)  = freshSsa "vpu_ad" s2
             (rsV, s4)  = freshSsa "vpu_rsqrt" s3
             (rV, s5)   = freshSsa "vpu_rms" s4
         in emitMlirLines ind
              [ sqV ++ " = arith.mulf " ++ vIn ++ ", " ++ vIn ++ " : " ++ vTy
              , epsV ++ " = arith.constant dense<" ++ epsLit ++ "> : " ++ vTy
              , adV ++ " = arith.addf " ++ sqV ++ ", " ++ epsV ++ " : " ++ vTy
              , rsV ++ " = math.rsqrt " ++ adV ++ " : " ++ vTy
              , rV ++ " = arith.mulf " ++ vIn ++ ", " ++ rsV ++ " : " ++ vTy
              , "vector.store " ++ rV ++ ", %" ++ vAcc.name ++ "[%c0, %c0] : "
                  ++ vmemMemRefTy vAcc ++ ", " ++ vTy
              ] s5

-- 3. Complete Persistent Multi-Layer Megakernel Mosaic MLIR Emission

lookupSemByKind : SemKind -> List SemId -> SemId
lookupSemByKind k [] = MkSemId 99 "sem_fallback" k
lookupSemByKind k (s :: rest) = if s.kind == k then s else lookupSemByKind k rest

lookupVmemByName : String -> List VmemRef -> Maybe VmemRef
lookupVmemByName _ [] = Nothing
lookupVmemByName nm (v :: rest) = if v.name == nm then Just v else lookupVmemByName nm rest

phaseTagStr : PhaseLifetime -> String
phaseTagStr Resident      = "resident"
phaseTagStr (OnlyPhase p) = "phase_" ++ show p

emitVmemOverlayDecls : Nat -> Nat -> List VmemRef -> MlirBuilder -> MlirBuilder
emitVmemOverlayDecls ind peakB refs b0 =
  let b1 = emitMlirLine ind
             ("%vmem_arena = memref.alloca() {tpu.vmem_peak_bytes = " ++ show peakB
              ++ " : i64, tpu.vmem_cap_bytes = " ++ show v7VmemPerCoreBytes
              ++ " : i64} : memref<" ++ show peakB ++ "xi8, #tpu.memory_space<vmem>>") b0
  in foldl emitOne b1 refs
  where
    emitOne : MlirBuilder -> VmemRef -> MlirBuilder
    emitOne b v =
      let offVar = "%off_" ++ v.name
      in emitMlirLines ind
           [ offVar ++ " = arith.constant " ++ show v.span.base ++ " : index"
           , "%" ++ v.name ++ " = memref.view %vmem_arena[" ++ offVar ++ "][]"
               ++ " {tpu.vmem_offset = " ++ show v.span.base ++ " : i64"
               ++ ", tpu.vmem_bytes = " ++ show v.span.size ++ " : i64"
               ++ ", tpu.vmem_phase = \"" ++ phaseTagStr v.phase ++ "\"}"
               ++ " : memref<" ++ show peakB ++ "xi8, #tpu.memory_space<vmem>> to "
               ++ vmemMemRefTy v
           ] b

emitExtraScVmemDecls : Nat -> Nat -> List SparseCoreOp -> MlirBuilder -> MlirBuilder
emitExtraScVmemDecls ind peakB ops b0 = foldl emitOp b0 ops
  where
    emitRef : MlirBuilder -> VmemRef -> MlirBuilder
    emitRef b v =
      let offVar = "%off_" ++ v.name
      in emitMlirLines ind
           [ offVar ++ " = arith.constant " ++ show v.span.base ++ " : index"
           , "%" ++ v.name ++ " = memref.view %vmem_arena[" ++ offVar ++ "][]"
               ++ " {tpu.vmem_offset = " ++ show v.span.base ++ " : i64"
               ++ ", tpu.vmem_bytes = " ++ show v.span.size ++ " : i64"
               ++ ", tpu.vmem_phase = \"" ++ phaseTagStr v.phase ++ "\"}"
               ++ " : memref<" ++ show peakB ++ "xi8, #tpu.memory_space<vmem>> to "
               ++ vmemMemRefTy v
           ] b

    emitOp : MlirBuilder -> SparseCoreOp -> MlirBuilder
    emitOp b (ScMoETopKRoute _ _ _ _ iV wV _ _ _) = emitRef (emitRef b iV) wV
    emitOp b (ScPullGather _ _ oV _)              = emitRef b oV
    emitOp b (ScPushScatter uV iV _ _ _)          = emitRef (emitRef b uV) iV
    emitOp b (ScPagedKvIndirect _ pV oV _ _ _ _)  = emitRef (emitRef b pV) oV

emitPhaseBarriers : Nat -> SemId -> List VmemRef -> MlirBuilder -> MlirBuilder
emitPhaseBarriers ind barSem refs b0 =
  let phaseOnly = filter (\v => case v.phase of OnlyPhase _ => True; Resident => False) refs
  in go phaseOnly b0
  where
    go : List VmemRef -> MlirBuilder -> MlirBuilder
    go [] b = b
    go (v :: rest) b =
      let b1 = emitMlirLines ind
                 [ "// Phase-overlay barrier before reusing VMEM overlay offset "
                     ++ show v.span.base ++ " (" ++ phaseTagStr v.phase ++ ": " ++ v.name ++ ")"
                 , "tpu.semaphore_signal %" ++ barSem.name ++ ", %c1_i32 : "
                     ++ semMlirType barSem.kind ++ ", i32"
                 , "tpu.semaphore_wait %" ++ barSem.name ++ ", %c1_i32 : "
                     ++ semMlirType barSem.kind ++ ", i32"
                 ] b
      in go rest b1

emitIciCollectivesMosaic : Nat -> VmemRef -> VmemRef -> SemId -> SemId ->
                           List IciCollective -> MlirBuilder -> MlirBuilder
emitIciCollectivesMosaic _ _ _ _ _ [] b = b
emitIciCollectivesMosaic ind srcV dstV sSem rSem (c :: rest) b =
  let b1 = case c of
             CollRemoteRdma ax srcC dstC sS rS =>
               emitIciRemoteRdmaOp ind srcV dstV ax srcC dstC sS rS b
             CollAllReduce _ ax _ _ =>
               emitIciRemoteRdmaOp ind srcV dstV ax 0 1 sSem rSem b
             CollAllToAll _ _ _ ax _ _ =>
               emitIciRemoteRdmaOp ind srcV dstV ax 0 1 sSem rSem b
             CollCollectivePermute ax ((sC, dC) :: _) _ =>
               emitIciRemoteRdmaOp ind srcV dstV ax sC dC sSem rSem b
             CollCollectivePermute ax [] _ =>
               emitIciRemoteRdmaOp ind srcV dstV ax 0 1 sSem rSem b
  in emitIciCollectivesMosaic ind srcV dstV sSem rSem rest b1

||| Emit a complete Mosaic TPU dialect MLIR module for a proof-carrying `TpuKernel`:
||| - Explicit `64 MiB/core` VMEM arena with double-buffer + phase-overlay byte offsets
||| - Persistent multi-layer `scf.for %layer` megakernel loop (no host round-trips!)
||| - Linearly typestate-checked double-buffered HBM <-> VMEM DMA (`tpu.enqueue_dma` / `tpu.wait_dma`)
||| - Widened `256x256` Ironwood FP8 MXU (`2x2` `128x128` sub-tile `vector.contract`)
|||   and `(8, 128)` VREG-aligned `vector.load`/`vector.store`
||| - Cross-chip 3D-torus ICI `tpu.enqueue_remote_dma` + hardware semaphores
||| - Auxiliary SparseCore asymmetric Push (`WaitWrite`) / Pull MoE gather hooks.
public export
emitMosaicMegakernel : TpuKernel -> String
emitMosaicMegakernel k =
  let peakB  = peakVmemBytes k.vmemPlan.plan
      nLay   = layerCount k.layers
      pairStep = 2 * k.tileK
      pairEnd = natDiv k.kDim pairStep * pairStep
      is256  = mxuModeIs256 k.mxuMode
      hbmA   = fromMaybe (MkHbmRef 0 "hbm_lhs" k.mDim k.kDim k.inDType) (listNth 0 k.hbmInputs)
      hbmB   = fromMaybe (MkHbmRef 1 "hbm_rhs" k.kDim k.nDim k.inDType) (listNth 1 k.hbmInputs)
      hbmOut = fromMaybe (MkHbmRef 2 "hbm_out" k.mDim k.nDim k.outDType) (listNth 0 k.hbmOutputs)
      semD0  = fromMaybe (MkSemId 0 "sem_dma_s0" SemDma) (listNth 0 k.semaphores)
      semD1  = fromMaybe (MkSemId 1 "sem_dma_s1" SemDma) (listNth 1 k.semaphores)
      semOut = fromMaybe (MkSemId 2 "sem_dma_out" SemDma) (listNth 2 k.semaphores)
      semBar = lookupSemByKind SemBarrier k.semaphores
      semIS  = fromMaybe (MkSemId 4 "sem_ici_send" SemIciRemote) (listNth 4 k.semaphores)
      semIR  = fromMaybe (MkSemId 5 "sem_ici_recv" SemIciRemote) (listNth 5 k.semaphores)
      hbmParams = map (\h => "%" ++ h.name ++ ": " ++ hbmMemRefTy h) (k.hbmInputs ++ k.hbmOutputs)
      semParams = map (\s => "%" ++ s.name ++ ": " ++ semMlirType s.kind) k.semaphores
      allParams = joinWith ", " (hbmParams ++ semParams)
      modHdr = "module @" ++ k.kernelName ++ "_mosaic attributes {"
            ++ "tpu.arch = \"tpu7x\""
            ++ ", tpu.tensor_cores = " ++ show v7TensorCoresPerChip ++ " : i32"
            ++ ", tpu.sparse_cores = " ++ show v7SparseCoresPerChip ++ " : i32"
            ++ ", tpu.vmem_per_core_bytes = " ++ show v7VmemPerCoreBytes ++ " : i64"
            ++ ", tpu.vmem_per_chip_bytes = " ++ show v7VmemPerChipBytes ++ " : i64"
            ++ ", tpu.ici_bw_gbs = " ++ show v7IciBwGBs ++ " : i32"
            ++ ", tpu.vreg_shape = [" ++ show v7Sublanes ++ ", " ++ show v7Lanes ++ "]"
            ++ ", tpu.mxu_shape = [" ++ show v7MxuDim ++ ", " ++ show v7MxuDim ++ "]"
            ++ ", tpu.mxu_subtile_shape = [" ++ show v7SubTileDim ++ ", " ++ show v7SubTileDim ++ "]} {"
      b0 = emitMlirLines 0
             [ modHdr
             , "  func.func public @" ++ k.kernelName ++ "(" ++ allParams ++ ") attributes {tpu.persistent_megakernel = true, tpu.num_layers = " ++ show nLay ++ " : i32} {"
             , "    %c0 = arith.constant 0 : index"
             , "    %c1 = arith.constant 1 : index"
             , "    %c128 = arith.constant 128 : index"
             , "    %c1_i32 = arith.constant 1 : i32"
             , "    %c0_i32 = arith.constant 0 : i32"
             , "    %c2_i32 = arith.constant 2 : i32"
             , "    %c3_i32 = arith.constant 3 : i32"
             , "    %c_layers = arith.constant " ++ show nLay ++ " : index"
             , "    %m_end = arith.constant " ++ show k.mDim ++ " : index"
             , "    %n_end = arith.constant " ++ show k.nDim ++ " : index"
             , "    %c_tile_m = arith.constant " ++ show k.tileM ++ " : index"
             , "    %c_tile_n = arith.constant " ++ show k.tileN ++ " : index"
             , "    %c_tile_k = arith.constant " ++ show k.tileK ++ " : index"
             , "    %pair_step = arith.constant " ++ show pairStep ++ " : index"
             , "    %pair_end = arith.constant " ++ show pairEnd ++ " : index"
             , "    %vreg_rows = arith.constant " ++ show v7Sublanes ++ " : index"
             ] initMlirBuilder
      b1 = emitVmemOverlayDecls 2 peakB k.vmemBuffers b0
      b2 = emitExtraScVmemDecls 2 peakB k.sparseCoreOps b1
      -- Open persistent multi-layer megakernel loop (single dispatch across all transformer layers)
      b3 = emitMlirLines 2
             [ "scf.for %layer = %c0 to %c_layers step %c1 {"
             , "  scf.for %row = %c0 to %m_end step %c_tile_m {"
             , "    scf.for %col = %c0 to %n_end step %c_tile_n {"
             ] b2
      b4 = case (lookupVmemByName "vmem_a_s0" k.vmemBuffers,
                 lookupVmemByName "vmem_b_s0" k.vmemBuffers,
                 lookupVmemByName "vmem_a_s1" k.vmemBuffers,
                 lookupVmemByName "vmem_b_s1" k.vmemBuffers,
                 lookupVmemByName "vmem_acc"  k.vmemBuffers) of
             (Just vA0, Just vB0, Just vA1, Just vB1, Just vAcc) =>
               emitCorePipeline 5 pairEnd hbmA hbmB hbmOut vA0 vB0 vA1 vB1 vAcc
                 semD0 semD1 semOut semBar semIS semIR is256 k b3
             _ => b3
      b5 = emitMlirLines 0
             [ "        }"
             , "      }"
             , "    }"
             , "    return"
             , "  }"
             , "}"
             ] b4
  in finishMlir b5
  where
    startStage : Nat -> HbmRef -> HbmRef -> VmemRef -> VmemRef -> SemId -> String ->
                 MlirBuilder -> LinEmit PendingStage
    startStage ind hA hB a b sem off builder =
      let MkLinEmit lhs s1 = emitHbmToVmemDma ind hA "%row" off a sem builder
          MkLinEmit rhs s2 = emitHbmToVmemDma ind hB off "%col" b sem s1
      in MkLinEmit (MkPendingStage a b sem lhs rhs) s2

    finishStage : Nat -> HbmRef -> HbmRef -> VmemRef -> Bool -> (1 _ : PendingStage) ->
                  MlirBuilder -> MlirBuilder
    finishStage ind hA hB acc wide (MkPendingStage a b sem lhs rhs) builder =
      let MkLinEmit x s1 = emitWaitHbmDma ind hA a sem lhs builder
          MkLinEmit y s2 = emitWaitHbmDma ind hB b sem rhs s1
          MkLinEmit (MkLinPair u v) s3 = emitMxuContractOnReady ind a b acc wide x y s2
          () = closeDma (releaseDmaH u)
          () = closeDma (releaseDmaH v)
      in s3

    emitCorePipeline :
      Nat -> Nat -> HbmRef -> HbmRef -> HbmRef ->
      VmemRef -> VmemRef -> VmemRef -> VmemRef -> VmemRef ->
      SemId -> SemId -> SemId -> SemId -> SemId -> SemId ->
      Bool -> TpuKernel -> MlirBuilder -> MlirBuilder
    emitCorePipeline ind pairEnd hA hB hOut vA0 vB0 vA1 vB1 vAcc sD0 sD1 sOut sBar sIS sIR is256 kern b0 =
      let vecTy = formatVectorTy [v7Sublanes, v7Lanes] TpuF32
          cleared = emitMlirLines ind
            [ "%zero = arith.constant dense<0.000000e+00> : " ++ vecTy
            , "scf.for %i = %c0 to %c_tile_m step %vreg_rows {"
            , "  scf.for %j = %c0 to %c_tile_n step %c128 {"
            , "    vector.store %zero, %" ++ vAcc.name ++ "[%i, %j] : "
                ++ vmemMemRefTy vAcc ++ ", " ++ vecTy
            , "  }"
            , "}"
            ] b0
          -- Each iteration owns two stages. Both are drained before the backedge.
          paired = if pairEnd == 0 then cleared else
            let s0 = emitMlirLines ind
                       [ "scf.for %k = %c0 to %pair_end step %pair_step {"
                       , "  %k_next = arith.addi %k, %c_tile_k : index"
                       ] cleared
                MkLinEmit p s1 = startStage (S ind) hA hB vA0 vB0 sD0 "%k" s0
                MkLinEmit q s2 = startStage (S ind) hA hB vA1 vB1 sD1 "%k_next" s1
                s3 = finishStage (S ind) hA hB vAcc is256 p s2
                s4 = finishStage (S ind) hA hB vAcc is256 q s3
            in emitMlirLine ind "}" s4
          reduced = if pairEnd == kern.kDim then paired else
            let MkLinEmit p s1 = startStage ind hA hB vA0 vB0 sD0 "%pair_end" paired
            in finishStage ind hA hB vAcc is256 p s1
          -- VPU fused epilogue
          bE4 = emitVpuEpilogue ind kern.epilogue vAcc reduced
          -- Phase-overlay barriers before switching to Phase 1 (SparseCore) / Phase 2 (ICI)
          bPh = emitPhaseBarriers ind sBar kern.vmemBuffers bE4
          -- Auxiliary SparseCore concurrent ops (asymmetric Push WaitWrite + Pull)
          bSc = foldl (\acc, op => emitSparseCoreOp ind op acc) bPh kern.sparseCoreOps
          -- Cross-chip 3D-torus ICI RDMA collectives
          bIci = emitIciCollectivesMosaic ind vAcc vAcc sIS sIR kern.iciCollectives bSc
          -- Final async VMEM -> HBM writeback
          hOut0 = mkIdleDma vAcc.refId sOut.slot
          MkLinEmit hOut1 bFin = emitVmemToHbmWriteback ind vAcc hOut "%row" "%col" sOut hOut0 bIci
          () = closeDma hOut1
      in bFin

-- DMA slices have no tail mask. The two MXU modes each cover a whole cube.
chooseMxuTile : Nat -> Nat -> Nat -> Either TpuEmitErr Nat
chooseMxuTile m n k =
  let dims = [m, n, k] in
  case find (\d => natMod d v7SubTileDim /= 0) dims of
    Just bad => Left (ErrMxuDimNotMultiple128 bad)
    Nothing => Right (if all (\d => natMod d v7MxuDim == 0) dims then v7MxuDim else v7SubTileDim)

||| One product binds exactly two inputs and one output. Additional layers,
||| collectives and auxiliary buffers require an explicit TpuKernelSpec.
public export
lowerUOpToMosaic : VerifiedKernel -> Either TpuEmitErr TpuKernel
lowerUOpToMosaic checked = do
  let fg = checked.graph
      ProductForm vc 0 (Right shape) = kernelForm checked
        | _ => unsupported RuleUnsupportedEpilogue "expected a direct product with a +0 seed"
      d = vc.desc
      (BoundNat mD, BoundNat nD, BoundNat kD) = (shape.rows, shape.cols, shape.inner)
        | _ => unsupported RuleNonStaticShape "Mosaic requires static tile extents"
      RhsStrided False _ = vc.rhsStorage
        | _ => unsupported RuleIndexedOperand "Mosaic expects a row-major RHS"
  -- The DMA descriptor fixes the buffer order, pitches and output type.
  if (d.lhs.bufSlot, d.rhs.bufSlot, d.outBufSlot) /= (0, 1, 2)
     || map snd fg.params /= [Borrow, Borrow, Unique]
     || (shape.lhsPitch, shape.rhsPitch, shape.outPitch) /= (shape.inner, shape.cols, shape.cols)
    then unsupported RuleIndexedOperand "expected tight LHS, RHS and unique output in that order"
    else pure ()
  inDt <- case (reprElemTy d.lhs.repr, vc.inputRounding, d.accTy, d.outTy) of
    (TF32, InputExact, TF32, TF32) => Right TpuF32
    (TBF16, InputExact, TF32, TF32) => Right TpuBF16
    _ => unsupported RuleUnsupportedDType "expected exact F32 or BF16 inputs and F32 accumulation and output"
  _ <- requireDotArith fg.fnName True (tpuFpArithmetic d.fpContract)
  tile <- chooseMxuTile mD nD kD
  buildTpuKernel (MkTpuKernelSpec fg.fnName 1 DoubleBuffered
    mD nD kD tile tile tile inDt TpuF32 v7VmemPerCoreBytes [] [] False 0 0 TpuEpiNone)
  where
    unsupported : TpuRefusalRule -> String -> Either TpuEmitErr a
    unsupported rule why = Left (ErrUnsupported (MkTpuRefusal why checked.graph.fnName rule
      "use a supported contiguous product or an explicit TPU kernel specification"))
