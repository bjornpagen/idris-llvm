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

||| Exact FP32 parameter count (kernel + bias) for one layer op.
public export
layerParamCount : LayerOp -> Nat
layerParamCount (Conv3x3Same cin cout _)      = 9 * cin * cout + cout
layerParamCount (Conv1x1 cin cout _)          = cin * cout + cout
layerParamCount (MaxPool2x2 _)                = 0
layerParamCount (ConvTranspose2x2 cin cout _) = 4 * cin * cout + cout
layerParamCount (ConcatSkip _ _ _)            = 0
layerParamCount (CropClamp01 _)               = 0

||| Weight tensors required by a single layer in `.safetensors` contract order.
public export
layerWeightSpecs : LayerSpec -> List WeightTensorSpec
layerWeightSpecs l = case l.op of
  Conv3x3Same cin cout _ =>
    [ MkWeightTensorSpec (kernelTensorName l.name) [9 * cin, cout] (9 * cin * cout)
    , MkWeightTensorSpec (biasTensorName l.name)   [cout]          cout
    ]
  Conv1x1 cin cout _ =>
    [ MkWeightTensorSpec (kernelTensorName l.name) [cin, cout] (cin * cout)
    , MkWeightTensorSpec (biasTensorName l.name)   [cout]      cout
    ]
  ConvTranspose2x2 cin cout _ =>
    [ MkWeightTensorSpec (kernelTensorName l.name) [cin, 4 * cout] (cin * (4 * cout))
    , MkWeightTensorSpec (biasTensorName l.name)   [cout]          cout
    ]
  _ => []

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
  let h16 = 2 * h32;  w16 = 2 * w32
      h8  = 2 * h16;  w8  = 2 * w16
      h4  = 2 * h8;   w4  = 2 * w8
      h2  = 2 * h4;   w2  = 2 * w4
      h   = 2 * h2;   w   = 2 * w2
      oh  = minus h (2 * crop)
      ow  = minus w (2 * crop)
  in
    [ -- Enc1 (h, w)
      MkLayerSpec "conv2d_1"           "enc1"       (Conv3x3Same 1 16 ActRelu)         h   w   1   h   w   16  Nothing
    , MkLayerSpec "conv2d_2"           "enc1"       (Conv3x3Same 16 16 ActRelu)        h   w   16  h   w   16  (Just "skip1")
    , MkLayerSpec "max_pooling2d_1"    "enc1"       (MaxPool2x2 16)                    h   w   16  h2  w2  16  Nothing
      -- Enc2 (h/2, w/2)
    , MkLayerSpec "conv2d_3"           "enc2"       (Conv3x3Same 16 32 ActRelu)        h2  w2  16  h2  w2  32  Nothing
    , MkLayerSpec "conv2d_4"           "enc2"       (Conv3x3Same 32 32 ActRelu)        h2  w2  32  h2  w2  32  (Just "skip2")
    , MkLayerSpec "max_pooling2d_2"    "enc2"       (MaxPool2x2 32)                    h2  w2  32  h4  w4  32  Nothing
      -- Enc3 (h/4, w/4)
    , MkLayerSpec "conv2d_5"           "enc3"       (Conv3x3Same 32 64 ActRelu)        h4  w4  32  h4  w4  64  Nothing
    , MkLayerSpec "conv2d_6"           "enc3"       (Conv3x3Same 64 64 ActRelu)        h4  w4  64  h4  w4  64  (Just "skip3")
    , MkLayerSpec "max_pooling2d_3"    "enc3"       (MaxPool2x2 64)                    h4  w4  64  h8  w8  64  Nothing
      -- Enc4 (h/8, w/8)
    , MkLayerSpec "conv2d_7"           "enc4"       (Conv3x3Same 64 128 ActRelu)       h8  w8  64  h8  w8  128 Nothing
    , MkLayerSpec "conv2d_8"           "enc4"       (Conv3x3Same 128 128 ActRelu)      h8  w8  128 h8  w8  128 (Just "skip4")
    , MkLayerSpec "max_pooling2d_4"    "enc4"       (MaxPool2x2 128)                   h8  w8  128 h16 w16 128 Nothing
      -- Enc5 (h/16, w/16)
    , MkLayerSpec "conv2d_9"           "enc5"       (Conv3x3Same 128 128 ActRelu)      h16 w16 128 h16 w16 128 Nothing
    , MkLayerSpec "conv2d_10"          "enc5"       (Conv3x3Same 128 128 ActRelu)      h16 w16 128 h16 w16 128 (Just "skip5")
    , MkLayerSpec "max_pooling2d_5"    "enc5"       (MaxPool2x2 128)                   h16 w16 128 h32 w32 128 Nothing
      -- Bottleneck (h/32, w/32)
    , MkLayerSpec "conv2d_11"          "bottleneck" (Conv3x3Same 128 256 ActRelu)      h32 w32 128 h32 w32 256 Nothing
    , MkLayerSpec "conv2d_12"          "bottleneck" (Conv3x3Same 256 256 ActRelu)      h32 w32 256 h32 w32 256 Nothing
      -- Dec5 (h/16, w/16)
    , MkLayerSpec "conv2d_transpose_1" "dec5"       (ConvTranspose2x2 256 128 ActLinear) h32 w32 256 h16 w16 128 Nothing
    , MkLayerSpec "concatenate_1"      "dec5"       (ConcatSkip 128 128 "skip5")       h16 w16 128 h16 w16 256 Nothing
    , MkLayerSpec "conv2d_13"          "dec5"       (Conv3x3Same 256 128 ActRelu)      h16 w16 256 h16 w16 128 Nothing
    , MkLayerSpec "conv2d_14"          "dec5"       (Conv3x3Same 128 128 ActRelu)      h16 w16 128 h16 w16 128 Nothing
      -- Dec4 (h/8, w/8)
    , MkLayerSpec "conv2d_transpose_2" "dec4"       (ConvTranspose2x2 128 128 ActLinear) h16 w16 128 h8  w8  128 Nothing
    , MkLayerSpec "concatenate_2"      "dec4"       (ConcatSkip 128 128 "skip4")       h8  w8  128 h8  w8  256 Nothing
    , MkLayerSpec "conv2d_15"          "dec4"       (Conv3x3Same 256 64 ActRelu)       h8  w8  256 h8  w8  64  Nothing
    , MkLayerSpec "conv2d_16"          "dec4"       (Conv3x3Same 64 64 ActRelu)        h8  w8  64  h8  w8  64  Nothing
      -- Dec3 (h/4, w/4)
    , MkLayerSpec "conv2d_transpose_3" "dec3"       (ConvTranspose2x2 64 64 ActLinear) h8  w8  64  h4  w4  64  Nothing
    , MkLayerSpec "concatenate_3"      "dec3"       (ConcatSkip 64 64 "skip3")         h4  w4  64  h4  w4  128 Nothing
    , MkLayerSpec "conv2d_17"          "dec3"       (Conv3x3Same 128 32 ActRelu)       h4  w4  128 h4  w4  32  Nothing
    , MkLayerSpec "conv2d_18"          "dec3"       (Conv3x3Same 32 32 ActRelu)        h4  w4  32  h4  w4  32  Nothing
      -- Dec2 (h/2, w/2)
    , MkLayerSpec "conv2d_transpose_4" "dec2"       (ConvTranspose2x2 32 32 ActLinear) h4  w4  32  h2  w2  32  Nothing
    , MkLayerSpec "concatenate_4"      "dec2"       (ConcatSkip 32 32 "skip2")         h2  w2  32  h2  w2  64  Nothing
    , MkLayerSpec "conv2d_19"          "dec2"       (Conv3x3Same 64 16 ActRelu)        h2  w2  64  h2  w2  16  Nothing
    , MkLayerSpec "conv2d_20"          "dec2"       (Conv3x3Same 16 16 ActRelu)        h2  w2  16  h2  w2  16  Nothing
      -- Dec1 (h, w)
    , MkLayerSpec "conv2d_transpose_5" "dec1"       (ConvTranspose2x2 16 16 ActLinear) h2  w2  16  h   w   16  Nothing
    , MkLayerSpec "concatenate_5"      "dec1"       (ConcatSkip 16 16 "skip1")         h   w   16  h   w   32  Nothing
    , MkLayerSpec "conv2d_21"          "dec1"       (Conv3x3Same 32 16 ActRelu)        h   w   32  h   w   16  Nothing
    , MkLayerSpec "conv2d_22"          "dec1"       (Conv3x3Same 16 16 ActRelu)        h   w   16  h   w   16  Nothing
      -- Head (h - 2*crop, w - 2*crop)
    , MkLayerSpec "conv2d_23"          "head"       (Conv1x1 16 1 ActRelu)             h   w   16  h   w   1   Nothing
    , MkLayerSpec "cropping2d_1"       "head"       (CropClamp01 crop)                 h   w   1   oh  ow  1   Nothing
    ]

||| Default production Swiss U-Net spec (`640 x 640`, crop `100` -> `440 x 440`).
public export
unetDefault : List LayerSpec
unetDefault = unetSpecFromBase 20 20 100

||| Collect all required weight tensor specs across a layer list.
public export
weightSpecsOf : List LayerSpec -> List WeightTensorSpec
weightSpecsOf [] = []
weightSpecsOf (l :: ls) = layerWeightSpecs l ++ weightSpecsOf ls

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
layerParamCountInt (Conv3x3Same cin cout _)      = 9 * natToInteger cin * natToInteger cout + natToInteger cout
layerParamCountInt (Conv1x1 cin cout _)          = natToInteger cin * natToInteger cout + natToInteger cout
layerParamCountInt (ConvTranspose2x2 cin cout _) = 4 * natToInteger cin * natToInteger cout + natToInteger cout
layerParamCountInt _                             = 0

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
