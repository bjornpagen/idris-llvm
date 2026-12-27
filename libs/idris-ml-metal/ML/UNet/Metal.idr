-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Compile a declared U-Net and an explicit Metal schedule to a device DAG.
module ML.UNet.Metal

import Data.Vect
import Array.Device
import Array.Device.Graph
import Array.Device.TensorOps as TO
import Data.List
import Data.Nat
import Data.String
import ML.UNet
import UOp.Arena
import UOp.TargetProofs

%default total

------------------------------------------------------------------------------
-- Pure DAG Builder State
------------------------------------------------------------------------------

f32Bytes : Nat -> Nat
f32Bytes elems = elems * 4

defaultAlign : Nat
defaultAlign = 16

record PlanState where
  constructor MkPlanState
  fixedAllocsRev   : List DagAlloc
  scratchAllocsRev : List DagAlloc
  viewsRev         : List DagView
  kernelsRev       : List Series

addKernel : Dispatch DagKernel -> PlanState -> PlanState
addKernel k st = { kernelsRev $= (Begin k [] ::) } st

data LayerStorage = Workspace | Weight String String

||| Each layer allocation determines its sole contiguous view.
allocate : String -> Nat -> Nat -> LayerStorage -> PlanState -> (String, PlanState)
allocate aid rows cols storage st =
  let vid = "v_" ++ aid
      v = contiguousView vid aid F32 rows cols
      alloc = \role => MkDagAlloc aid role (f32Bytes (rows * cols)) defaultAlign
      next = { viewsRev $= (v ::) } st
  in (vid, case storage of
       Workspace => { scratchAllocsRev $= (alloc ScratchWorkspace BackZero ::) } next
       Weight path key => { fixedAllocsRev $= (alloc ResidentReadOnly (BackSafetensors path key) ::) } next)

||| Pixel shuffle expands the weight columns while the bias stays per channel.
weights : String -> String -> Nat -> Nat -> Nat -> PlanState -> (String, String, PlanState)
weights path name rows cols channels st =
  let (w,a) = allocate ("w_" ++ name ++ "_k") rows cols (Weight path (kernelTensorName name)) st
      (b,z) = allocate ("w_" ++ name ++ "_b") 1 channels (Weight path (biasTensorName name)) a
  in (w,b,z)

||| First-fit decreasing scratch pooling breaks equal-size ties by id.
sortScratchDesc : List DagAlloc -> List DagAlloc
sortScratchDesc = sortBy (\a,b => if a.bytes == b.bytes then compare a.id b.id else compare b.bytes a.bytes)

------------------------------------------------------------------------------
-- Primitive Stage Emitters (Conv3x3+ReLU, MaxPool2x2, UpConv2x2+Concat, Head)
------------------------------------------------------------------------------

||| Active feature map handle threading through the U-Net graph.
record TensorRef where
  constructor MkTensorRef
  viewId     : String
  producerId : Maybe String
  height     : Nat
  width      : Nat
  channels   : Nat

optDeps : Maybe String -> List String
optDeps Nothing  = []
optDeps (Just k) = [k]

||| Packed n uses n+1 equal row strips. Only the projection uses the
||| caller's arithmetic policy. Packing and activation remain ordered.
public export
data ConvRoute = Spatial | Packed Nat ArithPolicy

||| Expanding the channels selects a layout. The caller chooses the sum order.
public export
data UpRoute = Gather | Expand ArithPolicy

public export
record Schedule where
  constructor MkSchedule
  convs : Vect 22 ConvRoute
  ups : Vect 5 UpRoute
  patchBytes : Nat

-- Every stage reads its inputs in parameter order and owns one final output.
dispatch : String -> KernelSource -> ArithPolicy -> List String -> List String -> String -> Dispatch DagKernel
dispatch name kernel policy deps inputs out =
  let args : List DagBinding
      args = foldr (\src, rest => BindBuf src AccRead :: rest) [BindBuf out AccWrite] inputs
  in Run name deps (MkDagKernel kernel policy args)

ordered : String -> FnGraph -> List String -> List String -> String -> Dispatch DagKernel
ordered name fg deps inputs out = dispatch name (generalKernel fg) StrictOrder deps inputs out

projection : ArithPolicy -> String -> Nat -> Nat -> Nat -> List String -> String -> String -> String -> Dispatch DagKernel
projection policy name m n k deps x w y =
  let op = denseProduct name (FixedRows m) n k PrecF32 RhsNormal (arithmetic policy) 0
  in dispatch name op policy deps [x,w] y

emitConv3x3Relu : Nat -> ConvRoute -> (safetensorsPath, name : String) -> (cout : Nat) ->
                  TensorRef -> PlanState -> Either String (TensorRef, PlanState)
emitConv3x3Relu budget route stPath name cout inp st0 =
  let h        = inp.height
      w        = inp.width
      cin      = inp.channels
      rows     = h * w
      kCols    = 9 * cin
      outAid   = "s_out_" ++ name
      (wVid,bVid,st2) = weights stPath name kCols cout cout st0
  in case route of
       Spatial =>
         let convId = "conv_" ++ name
             (outVid,st3) = allocate outAid rows cout Workspace st2
             kConv = ordered convId
               (TO.directConv2dBiasActGraph convId h w cin cout 3 3 1 1 1 1 TO.ActRelu)
               (optDeps inp.producerId) [inp.viewId,wVid,bVid] outVid
             st4 = addKernel kConv st3
         in Right (MkTensorRef outVid (Just convId) h w cout, st4)
       Packed k policy => do
         unless (modNatNZ h (S k) ItIsSucc == 0) (Left "unequal im2col strips")
         let sh = divNatNZ h (S k) ItIsSucc
             sRows  = sh * w
         -- The grant covers each im2col allocation, not total session memory.
         unless (f32Bytes (sRows * kCols) <= budget) (Left "im2col strip exceeds grant")
         let (imVid,st3) = allocate ("s_im2col_" ++ name) sRows kCols Workspace st2
             (preVid,st4) = allocate ("s_pre_" ++ name) sRows cout Workspace st3
             (outVid,st5) = allocate outAid rows cout Workspace st4
             tag : String -> Nat -> String
             tag stem i = stem ++ name ++ (if k == 0 then "" else "_s" ++ show i)
             im = tag "im2col_"
             gm = tag "gemm_"
             ac = tag "act_"
             packRows : Nat -> List String -> Dispatch DagKernel
             packRows i deps = ordered (im i)
               (TO.im2col2dSliceGraph (im i) h w cin 3 3 1 1 1 1 (i * sh) sh)
               deps [inp.viewId] imVid
             activate : Nat -> List String -> Dispatch Later
             activate i prev = local (ordered (ac i) (TO.biasActSliceGraph (ac i) sRows cout (i * sRows) TO.ActRelu)
               (gm i :: prev) [preVid,bVid] outVid)
             -- Only the packing and activation kernels carry strip offsets.
             strips : Nat -> List (Dispatch Later) -> List (Dispatch Later)
             strips Z tail = tail
             strips (S i) tail = let prior = ac i in strips i
               (local (packRows (S i) [gm i]) :: Run (gm (S i)) [im (S i), prior] RepeatFirst ::
                activate (S i) [prior] :: tail)
             gemm = projection policy (gm 0) sRows cout kCols [im 0] imVid wVid preVid
             batch = Begin gemm (activate 0 [] :: strips k [])
             st6 = addKernel (packRows 0 (optDeps inp.producerId)) st5
         Right (MkTensorRef outVid (Just (ac k)) h w cout, { kernelsRev $= (batch ::) } st6)
  where
    local : Dispatch DagKernel -> Dispatch Later
    local (Run key deps op) = Run key deps (Local op)

||| Emit one 2x2 stride-2 MaxPool2D stage (`pool_<i>`):
||| `[h, w, c] -> [h/2, w/2, c]` (`strict_order`).
emitMaxPool2x2 : (idx : Nat) -> TensorRef -> PlanState -> (TensorRef, PlanState)
emitMaxPool2x2 idx inp st0 =
  let h      = inp.height
      w      = inp.width
      c      = inp.channels
      outH   = divNatNZ h 2 ItIsSucc
      outW   = divNatNZ w 2 ItIsSucc
      ouRows = outH * outW
      poolId = "pool_" ++ show idx
      (outVid,st1) = allocate ("s_pool_" ++ show idx) ouRows c Workspace st0
      kPool = ordered poolId (TO.pool2dGraph poolId TO.PoolMax h w c 2 2 2 2)
        (optDeps inp.producerId) [inp.viewId] outVid
      st2 = addKernel kPool st1
  in (MkTensorRef outVid (Just poolId) outH outW c, st2)

emitUpConcat2x2 : UpRoute -> String -> (safetensorsPath : String) -> (idx, cout : Nat) ->
                  (inp, skip : TensorRef) -> PlanState -> (TensorRef, PlanState)
emitUpConcat2x2 route layerNm stPath idx cout inp skip st0 =
  let h       = inp.height
      w       = inp.width
      cin     = inp.channels
      cskip   = skip.channels
      outH    = 2 * h
      outW    = 2 * w
      inRows  = h * w
      outRows = outH * outW
      cols4   = 4 * cout
      cTotal  = cout + cskip
      upId    = "upcat_" ++ show idx
      outAid  = "s_upcat_" ++ show idx
      (wVid,bVid,st2) = weights stPath layerNm cin cols4 cout st0
  in case route of
       Gather =>
         let (outVid,st3) = allocate outAid outRows cTotal Workspace st2
             upDeps = optDeps inp.producerId ++ optDeps skip.producerId
             kUpcat = ordered upId
               (TO.directConvTranspose2dBiasConcatGraph upId h w 2 2 cin cout cskip)
               upDeps [inp.viewId,wVid,bVid,skip.viewId] outVid
             st4 = addKernel kUpcat st3
         in (MkTensorRef outVid (Just upId) outH outW cTotal, st4)
       Expand policy =>
         let gemmId  = "gemm_t" ++ show idx
             (preVid,st3) = allocate ("s_pre_t" ++ show idx) inRows cols4 Workspace st2
             (outVid,st4) = allocate outAid outRows cTotal Workspace st3
             kGemm = projection policy gemmId inRows cols4 cin (optDeps inp.producerId) inp.viewId wVid preVid
             upDeps = gemmId :: optDeps skip.producerId
             kUpcat = ordered upId
               (TO.pixelShuffleBiasConcatGraph upId h w 2 2 cout cskip)
               upDeps [preVid,bVid,skip.viewId] outVid
             st5 = addKernel kUpcat (addKernel kGemm st4)
         in (MkTensorRef outVid (Just upId) outH outW cTotal, st5)

||| Emit the final fused 1x1 projection (`conv2d_23`) + crop + bias + ReLU +
||| clamp `[0,1]` head (`head_crop`) as ONE kernel computing only the cropped
||| `[outH, outW, 1]` interior pixels directly into caller output `v_y_out`.
emitHeadCrop : String -> (safetensorsPath : String) -> (crop : Nat) ->
               (outViewId : String) -> TensorRef -> PlanState -> PlanState
emitHeadCrop layerNm stPath crop outViewId inp st0 =
  let h       = inp.height
      w       = inp.width
      cin     = inp.channels
      headId  = "head_crop"
      (wVid,bVid,st2) = weights stPath layerNm cin 1 1 st0
      kHead = ordered headId
        (TO.directConv2dCropBiasActGraph headId h w cin 1 1 1 0 0 1 1 crop crop crop crop TO.ActReluClamp01)
        (optDeps inp.producerId) [inp.viewId,wVid,bVid] outViewId
  in addKernel kHead st2

record Cursor where
  constructor Walk
  conv : List ConvRoute
  up : List UpRoute
  poolIndex : Nat
  upIndex : Nat
  saved : List (String, TensorRef)

fits : TensorRef -> Nat -> Nat -> Nat -> Bool
fits x h w c = x.height == h && x.width == w && x.channels == c

lower : String -> Nat -> List LayerSpec -> Cursor -> TensorRef -> PlanState -> Either String PlanState
lower path budget [] _ _ _ = Left "missing output layer"
lower path budget (l :: rest) cur x st = do
  unless (fits x l.inH l.inW l.inC) (Left ("invalid input to " ++ l.name))
  case l.op of
    Conv3x3Same cin cout ActRelu => do
      route :: routes <- pure cur.conv | [] => Left "missing convolution route"
      unless (cin == x.channels) (Left "wrong convolution width")
      (y, next) <- emitConv3x3Relu budget route path l.name cout x st
      let stack = case l.saveSkipAs of
                    Nothing => cur.saved
                    Just label => (label, y) :: cur.saved
      unless (fits y l.outH l.outW l.outC) (Left "invalid convolution shape")
      lower path budget rest ({conv := routes, saved := stack} cur) y next
    MaxPool2x2 c => do
      let (y, next) = emitMaxPool2x2 cur.poolIndex x st
      unless (x.channels == c && fits y l.outH l.outW l.outC) (Left "invalid pooling shape")
      lower path budget rest ({poolIndex $= S} cur) y next
    ConvTranspose2x2 cin cout ActLinear => do
      case rest of
        [] => Left "missing skip operation"
        cat :: tail => do
          ConcatSkip u c key <- pure cat.op | _ => Left "expected skip operation"
          (label, skip) :: stack <- pure cur.saved | [] => Left "missing skip source"
          route :: routes <- pure cur.up | [] => Left "missing upsample route"
          unless (label == key && cin == x.channels && cout == u && l.outC == u &&
                  cat.inC == u && cat.inH == l.outH && cat.inW == l.outW &&
                  fits skip l.outH l.outW c) (Left "invalid skip binding")
          let (y, next) = emitUpConcat2x2 route l.name path cur.upIndex cout x skip st
          unless (fits y cat.outH cat.outW cat.outC) (Left "invalid skip shape")
          lower path budget tail ({up := routes, saved := stack, upIndex $= S} cur) y next
    Conv1x1 cin 1 ActRelu => do
      [last] <- pure rest | _ => Left "expected final crop"
      CropClamp01 crop <- pure last.op | _ => Left "missing clamp"
      unless (null cur.conv && null cur.up && null cur.saved && cin == x.channels &&
              last.inH == x.height && last.inW == x.width && last.inC == 1 &&
              last.outH + 2 * crop == x.height && last.outW + 2 * crop == x.width &&
              last.outC == 1) (Left "unconsumed schedule, skip or inconsistent output")
      pure (emitHeadCrop l.name path crop "v_y_out" x st)
    _ => Left ("unsupported stage " ++ l.name)

buildUNetPlan : MetalTier -> Schedule -> (planName, safetensorsPath : String) ->
                 (h, w, crop : Nat) -> Either String (List DagAlloc, List DagView, List Series)
buildUNetPlan _ schedule planName safetensorsPath h w crop = do
  when (planName == "") (Left "unetPlan: empty plan name")
  when (safetensorsPath == "") (Left "unetPlan: empty safetensors path")
  cfg <- validateTileDims h w crop
  let inRows  = cfg.height * cfg.width
      outRows = cfg.outH * cfg.outW
      xInAlloc = MkDagAlloc "x_in"  CallerInput  (f32Bytes inRows)  defaultAlign BackCaller
      yOuAlloc = MkDagAlloc "y_out" CallerOutput (f32Bytes outRows) defaultAlign BackZero
      xInView  = contiguousView "v_x_in"  "x_in"  F32 inRows  1
      yOuView  = contiguousView "v_y_out" "y_out" F32 outRows 1
      st0 = MkPlanState [yOuAlloc,xInAlloc] [] [yOuView,xInView] []
      x0  = MkTensorRef "v_x_in" Nothing cfg.height cfg.width 1
      cursor = Walk (toList schedule.convs) (toList schedule.ups) 1 1 []
  done <- lower safetensorsPath schedule.patchBytes (unetSpecFromBase cfg.baseH cfg.baseW crop) cursor x0 st0
  pure (reverse done.fixedAllocsRev ++ sortScratchDesc (reverse done.scratchAllocsRev),
        reverse done.viewsRev,
        reverse done.kernelsRev)

export
unetPlan : MetalTier -> Schedule -> (planName, safetensorsPath : String) ->
           (h, w, crop : Nat) -> Either String DagPlan
unetPlan tier schedule planName safetensorsPath h w crop = do
  (allocs, views, kernels) <- buildUNetPlan tier schedule planName safetensorsPath h w crop
  pure (MkDagPlan (ProfMetal tier) planName allocs views kernels)

export
emitUNet : (tier : MetalTier) -> GpuSources (ProfMetal tier) -> Schedule -> (h, w, crop : Nat) ->
           WeightSet -> List WeightSet -> IO (Either String (Nat, Nat))
emitUNet tier sources schedule h w crop first others =
  case buildUNetPlan tier schedule first.planName first.safetensorsPath h w crop of
    Left err => pure (Left err)
    Right (allocs, views, kernels) =>
      emitWeightSets (MkDagPlan (ProfMetal tier) first.planName allocs views kernels) sources first others
