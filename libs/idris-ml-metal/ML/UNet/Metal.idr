-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Compile a declared U-Net and an explicit Metal schedule to a device DAG.
module ML.UNet.Metal

import Data.Vect
import Array.Device.DagPlan
import Array.Device.Graph
import Array.Device.TensorOps as TO
import Data.List
import Data.Nat
import Data.String
import ML.UNet
import UOp.Schedule.Physical
import UOp.Types
import UOp.TargetProofs

%default total

------------------------------------------------------------------------------
-- Pure DAG Builder State
------------------------------------------------------------------------------

f32BufTy : Ty
f32BufTy = TLArray 1 TF32

f32Bytes : Nat -> Nat
f32Bytes elems = elems * 4

defaultAlign : Nat
defaultAlign = 16

record PlanState where
  constructor MkPlanState
  fixedAllocsRev   : List DagAlloc
  scratchAllocsRev : List DagAlloc
  viewsRev         : List DagView
  kernelsRev       : List DagKernel

emptyState : PlanState
emptyState = MkPlanState [] [] [] []

addFixedAlloc : DagAlloc -> PlanState -> PlanState
addFixedAlloc a st = { fixedAllocsRev $= (a ::) } st

addScratchAlloc : DagAlloc -> PlanState -> PlanState
addScratchAlloc a st = { scratchAllocsRev $= (a ::) } st

addView : DagView -> PlanState -> PlanState
addView v st = { viewsRev $= (v ::) } st

addKernel : DagKernel -> PlanState -> PlanState
addKernel k st = { kernelsRev $= (k ::) } st

||| Register a scratch allocation and its contiguous 2D FP32 view.
allocScratch2D : (allocId, viewId : String) -> (rows, cols : Nat) ->
                 PlanState -> PlanState
allocScratch2D aid vid rows cols st =
  let a = MkDagAlloc aid RoleScratch (f32Bytes (rows * cols)) defaultAlign BackZero
      v = contiguousView vid aid "f32" rows cols
  in addView v (addScratchAlloc a st)

||| Register a read-only safetensors weight allocation and its contiguous 2D view.
allocWeight2D : (safetensorsPath, tensorName, allocId, viewId : String) ->
                (rows, cols : Nat) -> PlanState -> PlanState
allocWeight2D stPath tensorName aid vid rows cols st =
  let a = MkDagAlloc aid RoleWeight (f32Bytes (rows * cols)) defaultAlign
                     (BackSafetensors stPath tensorName)
      v = contiguousView vid aid "f32" rows cols
  in addView v (addFixedAlloc a st)

||| Insertion sort descending by `bytes` (tie-break by `id`) for First-Fit-
||| Decreasing scratch buffer pooling in `ValidatedPlan`.
sortScratchDesc : List DagAlloc -> List DagAlloc
sortScratchDesc [] = []
sortScratchDesc (x :: xs) = insertDesc x (sortScratchDesc xs)
  where
    comesBefore : DagAlloc -> DagAlloc -> Bool
    comesBefore a b =
      if a.bytes /= b.bytes
        then a.bytes > b.bytes
        else a.id < b.id

    insertDesc : DagAlloc -> List DagAlloc -> List DagAlloc
    insertDesc item [] = [item]
    insertDesc item (y :: ys) =
      if comesBefore item y
        then item :: y :: ys
        else y :: insertDesc item ys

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

||| Packed n uses n+1 equal row strips. No implicit fallback on a bad split.
public export
data ConvRoute = Spatial | Packed Nat

public export
data UpRoute = Gather | Expand

public export
record Schedule where
  constructor MkSchedule
  convs : Vect 22 ConvRoute
  ups : Vect 5 UpRoute
  patchBytes : Nat

emitConv3x3Relu : ConvRoute -> (safetensorsPath, name : String) -> (cout : Nat) ->
                  TensorRef -> PlanState -> (TensorRef, PlanState)
emitConv3x3Relu route stPath name cout inp st0 =
  let h        = inp.height
      w        = inp.width
      cin      = inp.channels
      rows     = h * w
      kCols    = 9 * cin
      wAid     = "w_" ++ name ++ "_k"
      wVid     = "v_" ++ wAid
      bAid     = "w_" ++ name ++ "_b"
      bVid     = "v_" ++ bAid
      outAid   = "s_out_" ++ name
      outVid   = "v_" ++ outAid
      st1 = allocWeight2D stPath (kernelTensorName name) wAid wVid kCols cout st0
      st2 = allocWeight2D stPath (biasTensorName name)   bAid bVid 1 cout st1
  in case route of
       Spatial =>
         let convId = "conv_" ++ name
             st3 = allocScratch2D outAid outVid rows cout st2
             kConv = MkDagKernel
               convId
               (TO.directConv2dBiasActGraph convId h w cin cout 3 3 1 1 1 1 TO.ActRelu)
               [ BufferArg 0 ParamReadOnly  f32BufTy (f32Bytes (rows * cin))
               , BufferArg 1 ParamReadOnly  f32BufTy (f32Bytes (kCols * cout))
               , BufferArg 2 ParamReadOnly  f32BufTy (f32Bytes cout)
               , BufferArg 3 ParamReadWrite f32BufTy (f32Bytes (rows * cout))
               ]
               StrictOrder
               (optDeps inp.producerId)
               [ BindBuf 0 inp.viewId AccRead
               , BindBuf 1 wVid       AccRead
               , BindBuf 2 bVid       AccRead
               , BindBuf 3 outVid     AccWrite
               ]
             st4 = addKernel kConv st3
         in (MkTensorRef outVid (Just convId) h w cout, st4)
       Packed k =>
         let strips = S k
             sh = divNatNZ h (S k) ItIsSucc
             sRows  = sh * w
             imAid  = "s_im2col_" ++ name
             imVid  = "v_" ++ imAid
             preAid = "s_pre_" ++ name
             preVid = "v_" ++ preAid
             st3 = allocScratch2D imAid  imVid  sRows kCols st2
             st4 = allocScratch2D preAid preVid sRows cout  st3
             st5 = allocScratch2D outAid outVid rows  cout  st4
             (lastProd, st6) = emitStrips h w cin rows kCols wVid bVid outVid strips 0 sh sRows imVid preVid Nothing st5
         in (MkTensorRef outVid lastProd h w cout, st6)
  where
    emitStrips : (h, w, cin, rows, kCols : Nat) -> (wVid, bVid, outVid : String) ->
                 (rem, sIdx, sh, sRows : Nat) -> (imVid, preVid : String) ->
                 Maybe (String, String) -> PlanState -> (Maybe String, PlanState)
    emitStrips _ _ _ _ _ _ _ _ Z _ _ _ _ _ prev st = (map snd prev, st)
    emitStrips h w cin rows kCols wVid bVid outVid (S k) sIdx sh sRows imVid preVid prev st =
      let sfx         = if sIdx == 0 && k == 0 then "" else "_s" ++ show sIdx
          oyStart     = sIdx * sh
          outRowStart = oyStart * w
          im2colId    = "im2col_" ++ name ++ sfx
          gemmId      = "gemm_" ++ name ++ sfx
          actId       = "act_" ++ name ++ sfx
          imDeps      = case prev of
                          Nothing           => optDeps inp.producerId
                          Just (prevGm, _)  => [prevGm]
          gmDeps      = case prev of
                          Nothing           => [im2colId]
                          Just (_, prevAct) => [im2colId, prevAct]
          acDeps      = case prev of
                          Nothing           => [gemmId]
                          Just (_, prevAct) => [gemmId, prevAct]
          kIm2col = MkDagKernel
            im2colId
            (TO.im2col2dSliceGraph im2colId h w cin 3 3 1 1 1 1 oyStart sh)
            [ BufferArg 0 ParamReadOnly  f32BufTy (f32Bytes (rows * cin))
            , BufferArg 1 ParamReadWrite f32BufTy (f32Bytes (sRows * kCols))
            ]
            StrictOrder
            imDeps
            [ BindBuf 0 inp.viewId AccRead
            , BindBuf 1 imVid      AccWrite
            ]
          kGemm = MkDagKernel
            gemmId
            (denseGraph gemmId (FixedRows sRows) cout kCols PrecF32 RhsNormal TO.fpContractRelaxedMma 0)
            [ BufferArg 0 ParamReadOnly  f32BufTy (f32Bytes (sRows * kCols))
            , BufferArg 1 ParamReadOnly  f32BufTy (f32Bytes (kCols * cout))
            , BufferArg 2 ParamReadWrite f32BufTy (f32Bytes (sRows * cout))
            ]
            relaxedMma
            gmDeps
            [ BindBuf 0 imVid  AccRead
            , BindBuf 1 wVid   AccRead
            , BindBuf 2 preVid AccWrite
            ]
          kAct = MkDagKernel
            actId
            (TO.biasActSliceGraph actId sRows cout outRowStart TO.ActRelu)
            [ BufferArg 0 ParamReadOnly  f32BufTy (f32Bytes (sRows * cout))
            , BufferArg 1 ParamReadOnly  f32BufTy (f32Bytes cout)
            , BufferArg 2 ParamReadWrite f32BufTy (f32Bytes (rows * cout))
            ]
            StrictOrder
            acDeps
            [ BindBuf 0 preVid AccRead
            , BindBuf 1 bVid   AccRead
            , BindBuf 2 outVid AccWrite
            ]
          st' = addKernel kAct (addKernel kGemm (addKernel kIm2col st))
      in emitStrips h w cin rows kCols wVid bVid outVid k (S sIdx) sh sRows imVid preVid (Just (gemmId, actId)) st'

||| Emit one 2x2 stride-2 MaxPool2D stage (`pool_<i>`):
||| `[h, w, c] -> [h/2, w/2, c]` (`strict_order`).
emitMaxPool2x2 : (idx : Nat) -> TensorRef -> PlanState -> (TensorRef, PlanState)
emitMaxPool2x2 idx inp st0 =
  let h      = inp.height
      w      = inp.width
      c      = inp.channels
      outH   = divNatNZ h 2 ItIsSucc
      outW   = divNatNZ w 2 ItIsSucc
      inRows = h * w
      ouRows = outH * outW
      poolId = "pool_" ++ show idx
      outAid = "s_pool_" ++ show idx
      outVid = "v_" ++ outAid
      st1 = allocScratch2D outAid outVid ouRows c st0
      kPool = MkDagKernel
        poolId
        (TO.pool2dGraph poolId TO.PoolMax h w c 2 2 2 2)
        [ BufferArg 0 ParamReadOnly  f32BufTy (f32Bytes (inRows * c))
        , BufferArg 1 ParamReadWrite f32BufTy (f32Bytes (ouRows * c))
        ]
        StrictOrder
        (optDeps inp.producerId)
        [ BindBuf 0 inp.viewId AccRead
        , BindBuf 1 outVid     AccWrite
        ]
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
      wAid    = "w_" ++ layerNm ++ "_k"
      wVid    = "v_" ++ wAid
      bAid    = "w_" ++ layerNm ++ "_b"
      bVid    = "v_" ++ bAid
      outAid  = "s_upcat_" ++ show idx
      outVid  = "v_" ++ outAid
      st1 = allocWeight2D stPath (kernelTensorName layerNm) wAid wVid cin cols4 st0
      st2 = allocWeight2D stPath (biasTensorName layerNm)   bAid bVid 1 cout    st1
  in case route of
       Gather =>
         let st3 = allocScratch2D outAid outVid outRows cTotal st2
             upDeps = optDeps inp.producerId ++ optDeps skip.producerId
             kUpcat = MkDagKernel
               upId
               (TO.directConvTranspose2dBiasConcatGraph upId h w 2 2 cin cout cskip)
               [ BufferArg 0 ParamReadOnly  f32BufTy (f32Bytes (inRows * cin))
               , BufferArg 1 ParamReadOnly  f32BufTy (f32Bytes (cin * cols4))
               , BufferArg 2 ParamReadOnly  f32BufTy (f32Bytes cout)
               , BufferArg 3 ParamReadOnly  f32BufTy (f32Bytes (outRows * cskip))
               , BufferArg 4 ParamReadWrite f32BufTy (f32Bytes (outRows * cTotal))
               ]
               StrictOrder
               upDeps
               [ BindBuf 0 inp.viewId  AccRead
               , BindBuf 1 wVid        AccRead
               , BindBuf 2 bVid        AccRead
               , BindBuf 3 skip.viewId AccRead
               , BindBuf 4 outVid      AccWrite
               ]
             st4 = addKernel kUpcat st3
         in (MkTensorRef outVid (Just upId) outH outW cTotal, st4)
       Expand =>
         let gemmId  = "gemm_t" ++ show idx
             preAid  = "s_pre_t" ++ show idx
             preVid  = "v_" ++ preAid
             st3 = allocScratch2D preAid preVid inRows  cols4  st2
             st4 = allocScratch2D outAid outVid outRows cTotal st3
             kGemm = MkDagKernel
               gemmId
               (denseGraph gemmId (FixedRows inRows) cols4 cin PrecF32 RhsNormal TO.fpContractRelaxedMma 0)
               [ BufferArg 0 ParamReadOnly  f32BufTy (f32Bytes (inRows * cin))
               , BufferArg 1 ParamReadOnly  f32BufTy (f32Bytes (cin * cols4))
               , BufferArg 2 ParamReadWrite f32BufTy (f32Bytes (inRows * cols4))
               ]
               relaxedMma
               (optDeps inp.producerId)
               [ BindBuf 0 inp.viewId AccRead
               , BindBuf 1 wVid       AccRead
               , BindBuf 2 preVid     AccWrite
               ]
             upDeps = gemmId :: optDeps skip.producerId
             kUpcat = MkDagKernel
               upId
               (TO.pixelShuffleBiasConcatGraph upId h w 2 2 cout cskip)
               [ BufferArg 0 ParamReadOnly  f32BufTy (f32Bytes (inRows * cols4))
               , BufferArg 1 ParamReadOnly  f32BufTy (f32Bytes cout)
               , BufferArg 2 ParamReadOnly  f32BufTy (f32Bytes (outRows * cskip))
               , BufferArg 3 ParamReadWrite f32BufTy (f32Bytes (outRows * cTotal))
               ]
               StrictOrder
               upDeps
               [ BindBuf 0 preVid      AccRead
               , BindBuf 1 bVid        AccRead
               , BindBuf 2 skip.viewId AccRead
               , BindBuf 3 outVid      AccWrite
               ]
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
      inRows  = h * w
      outH    = minus h (2 * crop)
      outW    = minus w (2 * crop)
      outRows = outH * outW
      headId  = "head_crop"
      wAid    = "w_" ++ layerNm ++ "_k"
      wVid    = "v_" ++ wAid
      bAid    = "w_" ++ layerNm ++ "_b"
      bVid    = "v_" ++ bAid
      st1 = allocWeight2D stPath (kernelTensorName layerNm) wAid wVid cin 1 st0
      st2 = allocWeight2D stPath (biasTensorName layerNm)   bAid bVid 1   1 st1
      kHead = MkDagKernel
        headId
        (TO.directConv2dCropBiasActGraph headId h w cin 1 1 1 0 0 1 1 crop crop crop crop TO.ActReluClamp01)
        [ BufferArg 0 ParamReadOnly  f32BufTy (f32Bytes (inRows * cin))
        , BufferArg 1 ParamReadOnly  f32BufTy (f32Bytes cin)
        , BufferArg 2 ParamReadOnly  f32BufTy (f32Bytes 1)
        , BufferArg 3 ParamReadWrite f32BufTy (f32Bytes outRows)
        ]
        StrictOrder
        (optDeps inp.producerId)
        [ BindBuf 0 inp.viewId AccRead
        , BindBuf 1 wVid       AccRead
        , BindBuf 2 bVid       AccRead
        , BindBuf 3 outViewId  AccWrite
        ]
  in addKernel kHead st2

||| The patch limit applies to each im2col allocation, not total session memory.
checkPatch : Nat -> ConvRoute -> TensorRef -> Either String ()
checkPatch _ Spatial _ = Right ()
checkPatch budget (Packed k) x = do
  unless (modNatNZ x.height (S k) ItIsSucc == 0) (Left "unequal im2col strips")
  let rows = divNatNZ x.height (S k) ItIsSucc
  unless (rows * x.width * 9 * x.channels * 4 <= budget) (Left "im2col strip exceeds grant")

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
      checkPatch budget route x
      let (y, next) = emitConv3x3Relu route path l.name cout x st
          stack = case l.saveSkipAs of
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

export
unetPlan : Schedule -> (planName, safetensorsPath : String) ->
           (h, w, crop : Nat) -> Either String DagPlan
unetPlan schedule planName safetensorsPath h w crop = do
  when (planName == "") (Left "unetPlan: empty plan name")
  when (safetensorsPath == "") (Left "unetPlan: empty safetensors path")
  cfg <- validateTileDims h w crop
  let inRows  = cfg.height * cfg.width
      outRows = cfg.outH * cfg.outW
      xInAlloc = MkDagAlloc "x_in"  RoleInput  (f32Bytes inRows)  defaultAlign BackCaller
      yOuAlloc = MkDagAlloc "y_out" RoleOutput (f32Bytes outRows) defaultAlign BackZero
      xInView  = contiguousView "v_x_in"  "x_in"  "f32" inRows  1
      yOuView  = contiguousView "v_y_out" "y_out" "f32" outRows 1
      st0 = addView yOuView (addView xInView (addFixedAlloc yOuAlloc (addFixedAlloc xInAlloc emptyState)))
      x0  = MkTensorRef "v_x_in" Nothing cfg.height cfg.width 1
      cursor = Walk (toList schedule.convs) (toList schedule.ups) 1 1 []
  done <- lower safetensorsPath schedule.patchBytes (unetSpecFromBase cfg.baseH cfg.baseW crop) cursor x0 st0
  pure (MkDagPlan MetalM2 planName (reverse done.fixedAllocsRev ++ sortScratchDesc (reverse done.scratchAllocsRev))
                           (reverse done.viewsRev) (reverse done.kernelsRev))

export
emitUNet : Schedule -> (h, w, crop : Nat) -> WeightSet -> List WeightSet -> IO (Either String (Nat, Nat))
emitUNet schedule h w crop first others =
  case unetPlan schedule first.planName first.safetensorsPath h w crop of
    Left err => pure (Left err)
    Right plan => emitWeightSets plan first others
