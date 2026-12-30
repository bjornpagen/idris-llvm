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

f32Bytes : Nat -> Nat; f32Bytes elems = elems * 4
defaultAlign : Nat; defaultAlign = 16

record PlanState where
  constructor MkPlanState
  fixedAllocsRev, scratchAllocsRev : List DagAlloc
  viewsRev : List DagView
  kernelsRev : List Series

addKernel : Dispatch DagKernel -> PlanState -> PlanState
addKernel k st = { kernelsRev $= (Begin k [] ::) } st

data LayerStorage = Workspace | Weight String String

allocate : String -> Nat -> Nat -> LayerStorage -> PlanState -> (String, PlanState)
allocate aid rows cols storage st =
  let vid = "v_" ++ aid
      alloc = \role => MkDagAlloc aid role (f32Bytes (rows * cols)) defaultAlign
      next = { viewsRev $= (contiguousView vid aid F32 rows cols ::) } st
  in (vid, case storage of
       Workspace      => { scratchAllocsRev $= (alloc ScratchWorkspace BackZero ::) } next
       Weight path k  => { fixedAllocsRev $= (alloc ResidentReadOnly (BackSafetensors path k) ::) } next)

weights : String -> String -> Nat -> Nat -> Nat -> PlanState -> (String, String, PlanState)
weights path name rows cols channels st =
  let (w, a) = allocate ("w_" ++ name ++ "_k") rows cols (Weight path (kernelTensorName name)) st
      (b, z) = allocate ("w_" ++ name ++ "_b") 1 channels (Weight path (biasTensorName name)) a
  in (w, b, z)

record TensorRef where
  constructor MkTensorRef
  viewId : String
  producerId : Maybe String
  height, width, channels : Nat
optDeps : Maybe String -> List String; optDeps = maybe [] (\k => [k])

public export
data ConvRoute = Spatial | Packed Nat ArithPolicy
public export
data UpRoute = Gather | Expand ArithPolicy
public export
record Schedule where
  constructor MkSchedule
  convs : Vect 22 ConvRoute
  ups : Vect 5 UpRoute
  patchBytes : Nat

dispatch : String -> KernelSource -> ArithPolicy -> List String -> List String -> String -> Dispatch DagKernel
dispatch name kernel policy deps inputs out =
  Run name deps (MkDagKernel kernel policy (foldr (\src, rest => BindBuf src AccRead :: rest) [BindBuf out AccWrite] inputs))

ordered : String -> FnGraph -> List String -> List String -> String -> Dispatch DagKernel
ordered name fg = dispatch name (generalKernel fg) StrictOrder

projection : ArithPolicy -> String -> Nat -> Nat -> Nat -> List String -> String -> String -> String -> Dispatch DagKernel
projection policy name m n k deps x w y = dispatch name (denseProduct name (FixedRows m) n k PrecF32 RhsNormal (arithmetic policy) 0) policy deps [x, w] y

emitConv3x3Relu : Nat -> ConvRoute -> (safetensorsPath, name : String) -> Nat -> TensorRef -> PlanState -> Either String (TensorRef, PlanState)
emitConv3x3Relu budget route stPath name cout inp st0 =
  let (h, w, cin) = (inp.height, inp.width, inp.channels); rows = h * w; kCols = 9 * cin; outAid = "s_out_" ++ name
      (wVid, bVid, st2) = weights stPath name kCols cout cout st0
  in case route of
       Spatial =>
         let convId = "conv_" ++ name; (outVid, st3) = allocate outAid rows cout Workspace st2
         in Right (MkTensorRef outVid (Just convId) h w cout,
              addKernel (ordered convId (TO.directConv2dBiasActGraph convId h w cin cout 3 3 1 1 1 1 TO.ActRelu) (optDeps inp.producerId) [inp.viewId, wVid, bVid] outVid) st3)
       Packed k policy => do
         unless (modNatNZ h (S k) ItIsSucc == 0) (Left "unequal im2col strips")
         let sh = divNatNZ h (S k) ItIsSucc; sRows = sh * w
         unless (f32Bytes (sRows * kCols) <= budget) (Left "im2col strip exceeds grant")
         let (imVid, st3) = allocate ("s_im2col_" ++ name) sRows kCols Workspace st2
             (preVid, st4) = allocate ("s_pre_" ++ name) sRows cout Workspace st3
             (outVid, st5) = allocate outAid rows cout Workspace st4
             tag : String -> Nat -> String
             tag stem i = stem ++ name ++ (if k == 0 then "" else "_s" ++ show i)
             im : Nat -> String
             im = tag "im2col_"
             gm : Nat -> String
             gm = tag "gemm_"
             ac : Nat -> String
             ac = tag "act_"
             packRows : Nat -> List String -> Dispatch DagKernel
             packRows i deps = ordered (im i) (TO.im2col2dSliceGraph (im i) h w cin 3 3 1 1 1 1 (i * sh) sh) deps [inp.viewId] imVid
             activate : Nat -> List String -> Dispatch Later
             activate i prev = let Run ky dp op = ordered (ac i) (TO.biasActSliceGraph (ac i) sRows cout (i * sRows) TO.ActRelu) (gm i :: prev) [preVid, bVid] outVid in Run ky dp (Local op)
             strips : Nat -> List (Dispatch Later) -> List (Dispatch Later)
             strips Z tail = tail
             strips (S i) tail = let Run ky dp op = packRows (S i) [gm i]; prior = ac i in
               strips i (Run ky dp (Local op) :: Run (gm (S i)) [im (S i), prior] RepeatFirst :: activate (S i) (the (List String) [prior]) :: tail)
             batch = Begin (projection policy (gm 0) sRows cout kCols [im 0] imVid wVid preVid) (activate 0 [] :: strips k [])
         Right (MkTensorRef outVid (Just (ac k)) h w cout, { kernelsRev $= (batch ::) } (addKernel (packRows 0 (optDeps inp.producerId)) st5))

emitMaxPool2x2 : Nat -> TensorRef -> PlanState -> (TensorRef, PlanState)
emitMaxPool2x2 idx inp st0 =
  let outH = divNatNZ inp.height 2 ItIsSucc; outW = divNatNZ inp.width 2 ItIsSucc; poolId = "pool_" ++ show idx
      (outVid, st1) = allocate ("s_pool_" ++ show idx) (outH * outW) inp.channels Workspace st0
  in (MkTensorRef outVid (Just poolId) outH outW inp.channels,
      addKernel (ordered poolId (TO.pool2dGraph poolId TO.PoolMax inp.height inp.width inp.channels 2 2 2 2) (optDeps inp.producerId) [inp.viewId] outVid) st1)

emitUpConcat2x2 : UpRoute -> String -> String -> Nat -> Nat -> TensorRef -> TensorRef -> PlanState -> (TensorRef, PlanState)
emitUpConcat2x2 route layerNm stPath idx cout inp skip st0 =
  let (h, w, cin, cskip) = (inp.height, inp.width, inp.channels, skip.channels)
      outH = 2 * h; outW = 2 * w; cols4 = 4 * cout; cTotal = cout + cskip; upId = "upcat_" ++ show idx; outAid = "s_upcat_" ++ show idx
      (wVid, bVid, st2) = weights stPath layerNm cin cols4 cout st0
  in case route of
       Gather =>
         let (outVid, st3) = allocate outAid (outH * outW) cTotal Workspace st2
         in (MkTensorRef outVid (Just upId) outH outW cTotal,
             addKernel (ordered upId (TO.directConvTranspose2dBiasConcatGraph upId h w 2 2 cin cout cskip)
               (optDeps inp.producerId ++ optDeps skip.producerId) [inp.viewId, wVid, bVid, skip.viewId] outVid) st3)
       Expand policy =>
         let gemmId = "gemm_t" ++ show idx; (preVid, st3) = allocate ("s_pre_t" ++ show idx) (h * w) cols4 Workspace st2
             (outVid, st4) = allocate outAid (outH * outW) cTotal Workspace st3
             kGemm = projection policy gemmId (h * w) cols4 cin (optDeps inp.producerId) inp.viewId wVid preVid
             kUpcat = ordered upId (TO.pixelShuffleBiasConcatGraph upId h w 2 2 cout cskip) (gemmId :: optDeps skip.producerId) [preVid, bVid, skip.viewId] outVid
         in (MkTensorRef outVid (Just upId) outH outW cTotal, addKernel kUpcat (addKernel kGemm st4))

record Cursor where
  constructor Walk
  conv : List ConvRoute
  up : List UpRoute
  poolIndex, upIndex : Nat
  saved : List (String, TensorRef)
fits : TensorRef -> Nat -> Nat -> Nat -> Bool; fits x h w c = x.height == h && x.width == w && x.channels == c

lower : String -> Nat -> List LayerSpec -> Cursor -> TensorRef -> PlanState -> Either String PlanState
lower _ _ [] _ _ _ = Left "missing output layer"
lower path budget (l :: rest) cur x st = do
  unless (fits x l.inH l.inW l.inC) (Left ("invalid input to " ++ l.name))
  case l.op of
    Conv3x3Same cin cout ActRelu => do
      route :: routes <- pure cur.conv | [] => Left "missing convolution route"
      unless (cin == x.channels) (Left "wrong convolution width")
      (y, next) <- emitConv3x3Relu budget route path l.name cout x st
      unless (fits y l.outH l.outW l.outC) (Left "invalid convolution shape")
      lower path budget rest ({conv := routes, saved := maybe cur.saved (\lb => (lb, y) :: cur.saved) l.saveSkipAs} cur) y next
    MaxPool2x2 c => do
      let (y, next) = emitMaxPool2x2 cur.poolIndex x st
      unless (x.channels == c && fits y l.outH l.outW l.outC) (Left "invalid pooling shape")
      lower path budget rest ({poolIndex $= S} cur) y next
    ConvTranspose2x2 cin cout ActLinear => case rest of
      [] => Left "missing skip operation"
      cat :: tail => do
        ConcatSkip u c key <- pure cat.op | _ => Left "expected skip operation"
        (label, skip) :: stack <- pure cur.saved | [] => Left "missing skip source"
        route :: routes <- pure cur.up | [] => Left "missing upsample route"
        unless (label == key && cin == x.channels && cout == u && l.outC == u && cat.inC == u && cat.inH == l.outH && cat.inW == l.outW && fits skip l.outH l.outW c)
          (Left "invalid skip binding")
        let (y, next) = emitUpConcat2x2 route l.name path cur.upIndex cout x skip st
        unless (fits y cat.outH cat.outW cat.outC) (Left "invalid skip shape")
        lower path budget tail ({up := routes, saved := stack, upIndex $= S} cur) y next
    Conv1x1 cin 1 ActRelu => do
      [last] <- pure rest | _ => Left "expected final crop"
      CropClamp01 crop <- pure last.op | _ => Left "missing clamp"
      unless (null cur.conv && null cur.up && null cur.saved && cin == x.channels && last.inH == x.height && last.inW == x.width
              && last.inC == 1 && last.outH + 2 * crop == x.height && last.outW + 2 * crop == x.width && last.outC == 1)
        (Left "unconsumed schedule, skip or inconsistent output")
      let (wVid, bVid, st2) = weights path l.name cin 1 1 st
      pure $ addKernel (ordered "head_crop" (TO.directConv2dCropBiasActGraph "head_crop" x.height x.width cin 1 1 1 0 0 1 1 crop crop crop crop TO.ActReluClamp01)
             (optDeps x.producerId) [x.viewId, wVid, bVid] "v_y_out") st2
    _ => Left ("unsupported stage " ++ l.name)

buildUNetPlan : MetalTier -> Schedule -> (planName, safetensorsPath : String) -> (h, w, crop : Nat) -> Either String (List DagAlloc, List DagView, List Series)
buildUNetPlan _ schedule planName safetensorsPath h w crop = do
  when (planName == "") (Left "unetPlan: empty plan name")
  when (safetensorsPath == "") (Left "unetPlan: empty safetensors path")
  cfg <- validateTileDims h w crop
  let inRows = cfg.height * cfg.width; outRows = cfg.outH * cfg.outW
      st0 = MkPlanState [MkDagAlloc "y_out" CallerOutput (f32Bytes outRows) defaultAlign BackZero, MkDagAlloc "x_in" CallerInput (f32Bytes inRows) defaultAlign BackCaller]
                        [] [contiguousView "v_y_out" "y_out" F32 outRows 1, contiguousView "v_x_in" "x_in" F32 inRows 1] []
  done <- lower safetensorsPath schedule.patchBytes (unetSpecFromBase cfg.baseH cfg.baseW crop)
            (Walk (toList schedule.convs) (toList schedule.ups) 1 1 []) (MkTensorRef "v_x_in" Nothing cfg.height cfg.width 1) st0
  pure (reverse done.fixedAllocsRev ++ sortBy (\a, b => if a.bytes == b.bytes then compare a.id b.id else compare b.bytes a.bytes) (reverse done.scratchAllocsRev),
        reverse done.viewsRev, reverse done.kernelsRev)

export unetPlan : MetalTier -> Schedule -> (planName, safetensorsPath : String) -> (h, w, crop : Nat) -> Either String DagPlan
unetPlan tier schedule planName safetensorsPath h w crop =
  (\(allocs, views, kernels) => MkDagPlan (ProfMetal tier) planName allocs views kernels) <$> buildUNetPlan tier schedule planName safetensorsPath h w crop

export emitUNet : (tier : MetalTier) -> GpuSources (ProfMetal tier) -> Schedule -> (h, w, crop : Nat) -> WeightSet -> List WeightSet -> IO (Either String (Nat, Nat))
emitUNet tier sources schedule h w crop first others = either (pure . Left)
  (\(allocs, views, kernels) => preparePlan (MkDagPlan (ProfMetal tier) first.planName allocs views kernels) sources first others)
  (buildUNetPlan tier schedule first.planName first.safetensorsPath h w crop)
