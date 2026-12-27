-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Five-level U-Net with a single input and a cropped scalar output.
||| Model architecture by Farmakis-Serebryakova, Heitzler and Hurni (2024).
module ML.UNet

import Data.List
import Data.Nat

%default total

||| The expected digest travels from the producer independently of the plan.
export
streamArgs : (runner, plan, digest : String) -> Nat -> (input, output : String) -> List String
streamArgs runner plan digest count input output =
  [runner, "--plan", plan, "--expect-plan", digest, "--prepare", "--count", show count,
   "--stream-in", "x_in=" ++ input, "--stream-out", "y_out=" ++ output]

||| Validated spatial geometry for a U-Net forward pass.
||| `baseH` and `baseW` are the bottleneck spatial dimensions (`h = 32 * baseH`,
||| `w = 32 * baseW`).
public export
record TileConfig where
  constructor MkTileConfig
  baseH  : Nat
  baseW  : Nat
  height : Nat
  width  : Nat
  crop   : Nat
  outH   : Nat
  outW   : Nat

||| Production ETH Zurich tile geometry: `640 x 640`, crop `100` -> `440 x 440`.
export
validateTileDims : (h, w, crop : Nat) -> Either String TileConfig
validateTileDims h w crop =
  let bh = divNatNZ h 32 ItIsSucc
      bw = divNatNZ w 32 ItIsSucc
      rh = modNatNZ h 32 ItIsSucc
      rw = modNatNZ w 32 ItIsSucc
  in if h == 0 || w == 0
       then Left ("U-Net input dimensions must be positive, got " ++ show h ++ "x" ++ show w)
       else if rh /= 0 || rw /= 0
         then Left ("U-Net input dimensions must be multiples of 32, got " ++ show h ++ "x" ++ show w)
         else if 2 * crop >= h || 2 * crop >= w
           then Left ("U-Net crop " ++ show crop ++ " leaves empty output for " ++ show h ++ "x" ++ show w)
           else Right (MkTileConfig bh bw h w crop (minus h (2 * crop)) (minus w (2 * crop)))

------------------------------------------------------------------------------
-- Declarative layer graph and tensor contract
------------------------------------------------------------------------------

||| Activation function fused into a convolution or transposed convolution.
public export
data Activation = ActLinear | ActRelu

public export
Eq Activation where
  ActLinear == ActLinear = True
  ActRelu   == ActRelu   = True
  _         == _         = False

public export
Show Activation where
  show ActLinear = "linear"
  show ActRelu   = "relu"

||| Primitive inference operations in the Swiss U-Net graph.
||| (Training-only Dropout layers are identities at inference and omitted from
||| the runtime op graph; the full Keras HDF5 architecture has 51 layers:
||| 1 Input + 23 Conv2D + 5 MaxPooling2D + 5 Conv2DTranspose + 5 Concatenate +
||| 11 Dropout + 1 Cropping2D = 51.)
public export
data LayerOp
  = Conv3x3Same Nat Nat Activation
  | Conv1x1 Nat Nat Activation
  | MaxPool2x2 Nat
  | ConvTranspose2x2 Nat Nat Activation
  | ConcatSkip Nat Nat String
  | CropClamp01 Nat

public export
Eq LayerOp where
  Conv3x3Same ci1 co1 a1      == Conv3x3Same ci2 co2 a2      = ci1 == ci2 && co1 == co2 && a1 == a2
  Conv1x1 ci1 co1 a1          == Conv1x1 ci2 co2 a2          = ci1 == ci2 && co1 == co2 && a1 == a2
  MaxPool2x2 c1               == MaxPool2x2 c2               = c1 == c2
  ConvTranspose2x2 ci1 co1 a1 == ConvTranspose2x2 ci2 co2 a2 = ci1 == ci2 && co1 == co2 && a1 == a2
  ConcatSkip u1 s1 n1         == ConcatSkip u2 s2 n2         = u1 == u2 && s1 == s2 && n1 == n2
  CropClamp01 c1              == CropClamp01 c2              = c1 == c2
  _                           == _                           = False

||| One node in the ordered U-Net inference specification.
public export
record LayerSpec where
  constructor MkLayerSpec
  name       : String
  stage      : String
  op         : LayerOp
  inH        : Nat
  inW        : Nat
  inC        : Nat
  outH       : Nat
  outW       : Nat
  outC       : Nat
  saveSkipAs : Maybe String

||| Expected `.safetensors` tensor name, shape, and FP32 element count.
public export
record WeightTensorSpec where
  constructor MkWeightTensorSpec
  tensorName : String
  shape      : List Nat
  elemCount  : Nat

||| Canonical kernel tensor name `<layer>.kernel_gemm`.
public export
kernelTensorName : String -> String
kernelTensorName layer = layer ++ ".kernel_gemm"

||| Canonical bias tensor name `<layer>.bias`.
public export
biasTensorName : String -> String
biasTensorName layer = layer ++ ".bias"

||| A transpose kernel stores four columns per output channel but only one bias.
public export
data WeightLayout : Type where
  NoLayerWeights : WeightLayout
  KernelAndBias : (rows, cols, biases : Nat) -> WeightLayout

public export
weightLayout : LayerOp -> WeightLayout
weightLayout (Conv3x3Same cin cout _)      = KernelAndBias (9 * cin) cout cout
weightLayout (Conv1x1 cin cout _)          = KernelAndBias cin cout cout
weightLayout (ConvTranspose2x2 cin cout _) = KernelAndBias cin (4 * cout) cout
weightLayout (MaxPool2x2 _)                = NoLayerWeights
weightLayout (ConcatSkip _ _ _)            = NoLayerWeights
weightLayout (CropClamp01 _)               = NoLayerWeights

||| Exact FP32 parameter count (kernel + bias) for one layer op.
public export
layerParamCount : LayerOp -> Nat
layerParamCount op = case weightLayout op of
  NoLayerWeights => 0
  KernelAndBias rows cols biases => rows * cols + biases

public export
prependLayerWeights : LayerSpec -> List WeightTensorSpec -> List WeightTensorSpec
prependLayerWeights l rest = case weightLayout l.op of
  NoLayerWeights => rest
  KernelAndBias rows cols biases =>
    MkWeightTensorSpec (kernelTensorName l.name) [rows, cols] (rows * cols) ::
    MkWeightTensorSpec (biasTensorName l.name) [biases] biases :: rest

||| Weight tensors required by a single layer in `.safetensors` contract order.
public export
layerWeightSpecs : LayerSpec -> List WeightTensorSpec
layerWeightSpecs l = prependLayerWeights l []

||| Total FP32 parameters across a list of layers.
public export
totalParamCount : List LayerSpec -> Nat
totalParamCount [] = 0
totalParamCount (l :: ls) = layerParamCount l.op + totalParamCount ls

||| Exact declarative layer sequence built directly from bottleneck extents
||| `(baseH, baseW)` (`h = 32 * baseH`, `w = 32 * baseW`) and `crop`.
public export
unetSpecFromBase : (baseH, baseW, crop : Nat) -> List LayerSpec
unetSpecFromBase h32 w32 crop =
  let s32 = (h32, w32)
      s16 = twice s32
      s8  = twice s16
      s4  = twice s8
      s2  = twice s4
      (h, w) = twice s2
      border = 2 * crop
      -- Each skip fixes the channel count and both sides of the scale change.
      e1 = ("skip1", the Nat 16,  (h, w), s2)
      e2 = ("skip2", the Nat 32,  s2, s4)
      e3 = ("skip3", the Nat 64,  s4, s8)
      e4 = ("skip4", the Nat 128, s8, s16)
      e5 = ("skip5", the Nat 128, s16, s32)
  in encode "enc1" e1 1   "conv2d_1" "conv2d_2"  "max_pooling2d_1" $
     encode "enc2" e2 16  "conv2d_3" "conv2d_4"  "max_pooling2d_2" $
     encode "enc3" e3 32  "conv2d_5" "conv2d_6"  "max_pooling2d_3" $
     encode "enc4" e4 64  "conv2d_7" "conv2d_8"  "max_pooling2d_4" $
     encode "enc5" e5 128 "conv2d_9" "conv2d_10" "max_pooling2d_5" $
     convPair "bottleneck" s32 128 256 "conv2d_11" "conv2d_12" Nothing $
     decode "dec5" e5 256 128 "conv2d_transpose_1" "concatenate_1" "conv2d_13" "conv2d_14" $
     decode "dec4" e4 128 64  "conv2d_transpose_2" "concatenate_2" "conv2d_15" "conv2d_16" $
     decode "dec3" e3 64  32  "conv2d_transpose_3" "concatenate_3" "conv2d_17" "conv2d_18" $
     decode "dec2" e2 32  16  "conv2d_transpose_4" "concatenate_4" "conv2d_19" "conv2d_20" $
     decode "dec1" e1 16  16  "conv2d_transpose_5" "concatenate_5" "conv2d_21" "conv2d_22" $
     [ MkLayerSpec "conv2d_23" "head" (Conv1x1 16 1 ActRelu) h w 16 h w 1 Nothing
     , MkLayerSpec "cropping2d_1" "head" (CropClamp01 crop) h w 1 (minus h border) (minus w border) 1 Nothing ]
  where
    twice : (Nat, Nat) -> (Nat, Nat)
    twice (y, x) = (2 * y, 2 * x)

    convPair : String -> (Nat, Nat) -> Nat -> Nat -> String -> String -> Maybe String -> List LayerSpec -> List LayerSpec
    convPair stage (y, x) cin cout first second save rest =
      MkLayerSpec first stage (Conv3x3Same cin cout ActRelu) y x cin y x cout Nothing ::
      MkLayerSpec second stage (Conv3x3Same cout cout ActRelu) y x cout y x cout save :: rest

    encode : String -> (String, Nat, (Nat, Nat), (Nat, Nat)) -> Nat ->
             String -> String -> String -> List LayerSpec -> List LayerSpec
    encode stage (skip, c, (y, x), (dy, dx)) cin first second pool rest =
      convPair stage (y, x) cin c first second (Just skip) $
        MkLayerSpec pool stage (MaxPool2x2 c) y x c dy dx c Nothing :: rest

    decode : String -> (String, Nat, (Nat, Nat), (Nat, Nat)) -> Nat -> Nat ->
             String -> String -> String -> String -> List LayerSpec -> List LayerSpec
    decode stage (skip, c, (y, x), (dy, dx)) cin cout up cat first second rest =
      let merged = c + c in
      MkLayerSpec up stage (ConvTranspose2x2 cin c ActLinear) dy dx cin y x c Nothing ::
      MkLayerSpec cat stage (ConcatSkip c c skip) y x c y x merged Nothing ::
      convPair stage (y, x) merged cout first second Nothing rest

||| Default production Swiss U-Net spec (`640 x 640`, crop `100` -> `440 x 440`).
public export
unetDefault : List LayerSpec
unetDefault = unetSpecFromBase 20 20 100

||| Collect all required weight tensor specs across a layer list.
public export
weightSpecsOf : List LayerSpec -> List WeightTensorSpec
weightSpecsOf [] = []
weightSpecsOf (l :: ls) = prependLayerWeights l (weightSpecsOf ls)

||| All 56 required `.safetensors` weight tensors (28 parameterized layers x 2).
public export
allWeightSpecs : List WeightTensorSpec
allWeightSpecs = weightSpecsOf unetDefault

||| Total FP32 weights in the ETH Zurich Swiss U-Net (`model_25k_12m_100.hdf5`).
public export
expectedTotalParams : Nat
expectedTotalParams = 2383857

||| Total Keras layers in the original HDF5 graph (1 input + 23 Conv2D +
||| 5 MaxPool + 5 Conv2DTranspose + 5 Concatenate + 11 Dropout + 1 Cropping2D).
public export
kerasTotalLayerCount : Nat
kerasTotalLayerCount = 51

||| Total parameterized layers (23 Conv2D + 5 Conv2DTranspose = 28).
public export
parameterizedLayerCount : Nat
parameterizedLayerCount = 28

||| Total weight tensors in `.safetensors` (28 kernels + 28 biases = 56).
public export
expectedWeightTensorCount : Nat
expectedWeightTensorCount = 56

------------------------------------------------------------------------------
-- Compile-time parameter & tensor count proofs
------------------------------------------------------------------------------

||| Exact FP32 parameter count of one layer op as `Integer`.
public export
layerParamCountInt : LayerOp -> Integer
layerParamCountInt op = case weightLayout op of
  NoLayerWeights => 0
  KernelAndBias rows cols biases => natToInteger rows * natToInteger cols + natToInteger biases

||| Exact FP32 parameter count as `Integer` (reduces instantaneously during
||| elaboration without unary Peano expansion of millions).
public export
totalParamCountInt : List LayerSpec -> Integer
totalParamCountInt [] = 0
totalParamCountInt (l :: ls) = layerParamCountInt l.op + totalParamCountInt ls

||| Compile-time proof that the declarative U-Net specification has exactly
||| 2,383,857 FP32 parameters.
export
0 unetParamCountProof : totalParamCountInt (unetSpecFromBase 20 20 100) = 2383857
unetParamCountProof = Refl

||| Compile-time proof that the `.safetensors` contract specifies exactly 56
||| weight tensors (28 `kernel_gemm` + 28 `bias`).
export
0 unetTensorCountProof : List.length (weightSpecsOf (unetSpecFromBase 20 20 100)) = 56
unetTensorCountProof = Refl

||| Compile-time proof that the inference graph contains 39 active op nodes
||| (23 Conv2D + 5 MaxPool + 5 Conv2DTranspose + 5 Concatenate + 1 Cropping2D;
||| adding 1 Input + 11 inference-identity Dropout layers gives 51 Keras layers).
export
0 unetActiveOpCountProof : List.length (unetSpecFromBase 20 20 100) = 39
unetActiveOpCountProof = Refl
