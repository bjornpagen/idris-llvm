-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Five-level U-Net with a single input and a cropped scalar output.
||| Model architecture by Farmakis-Serebryakova, Heitzler and Hurni (2024).
module ML.UNet

import Data.List
import Data.Nat

%default total

export
streamArgs : (runner, plan, digest : String) -> Nat -> (input, output : String) -> List String
streamArgs runner plan digest count input output =
  [runner, "--plan", plan, "--expect-plan", digest, "--prepare", "--count", show count,
   "--stream-in", "x_in=" ++ input, "--stream-out", "y_out=" ++ output]

public export
record TileConfig where
  constructor MkTileConfig
  baseH, baseW, height, width, crop, outH, outW : Nat

export
validateTileDims : (h, w, crop : Nat) -> Either String TileConfig
validateTileDims h w crop =
  let bh = divNatNZ h 32 ItIsSucc; bw = divNatNZ w 32 ItIsSucc in
  if h == 0 || w == 0 then Left ("U-Net input dimensions must be positive, got " ++ show h ++ "x" ++ show w)
  else if modNatNZ h 32 ItIsSucc /= 0 || modNatNZ w 32 ItIsSucc /= 0 then Left ("U-Net input dimensions must be multiples of 32, got " ++ show h ++ "x" ++ show w)
  else if 2 * crop >= h || 2 * crop >= w then Left ("U-Net crop " ++ show crop ++ " leaves empty output for " ++ show h ++ "x" ++ show w)
  else Right (MkTileConfig bh bw h w crop (minus h (2 * crop)) (minus w (2 * crop)))

public export data Activation = ActLinear | ActRelu
public export
Eq Activation where ActLinear == ActLinear = True; ActRelu == ActRelu = True; _ == _ = False
public export
Show Activation where show ActLinear = "linear"; show ActRelu = "relu"

public export
data LayerOp
  = Conv3x3Same Nat Nat Activation | Conv1x1 Nat Nat Activation | MaxPool2x2 Nat
  | ConvTranspose2x2 Nat Nat Activation | ConcatSkip Nat Nat String | CropClamp01 Nat

public export
Eq LayerOp where
  Conv3x3Same ci1 co1 a1 == Conv3x3Same ci2 co2 a2 = ci1 == ci2 && co1 == co2 && a1 == a2
  Conv1x1 ci1 co1 a1 == Conv1x1 ci2 co2 a2 = ci1 == ci2 && co1 == co2 && a1 == a2
  MaxPool2x2 c1 == MaxPool2x2 c2 = c1 == c2
  ConvTranspose2x2 ci1 co1 a1 == ConvTranspose2x2 ci2 co2 a2 = ci1 == ci2 && co1 == co2 && a1 == a2
  ConcatSkip u1 s1 n1 == ConcatSkip u2 s2 n2 = u1 == u2 && s1 == s2 && n1 == n2
  CropClamp01 c1 == CropClamp01 c2 = c1 == c2
  _ == _ = False

public export
record LayerSpec where
  constructor MkLayerSpec
  name, stage : String
  op : LayerOp
  inH, inW, inC, outH, outW, outC : Nat
  saveSkipAs : Maybe String

public export
record WeightTensorSpec where
  constructor MkWeightTensorSpec
  tensorName : String
  shape : List Nat
  elemCount : Nat

public export kernelTensorName : String -> String; kernelTensorName layer = layer ++ ".kernel_gemm"
public export biasTensorName : String -> String; biasTensorName layer = layer ++ ".bias"

public export data WeightLayout = NoLayerWeights | KernelAndBias Nat Nat Nat

public export weightLayout : LayerOp -> WeightLayout
weightLayout (Conv3x3Same cin cout _)      = KernelAndBias (9 * cin) cout cout
weightLayout (Conv1x1 cin cout _)          = KernelAndBias cin cout cout
weightLayout (ConvTranspose2x2 cin cout _) = KernelAndBias cin (4 * cout) cout
weightLayout _                             = NoLayerWeights

public export layerParamCount : LayerOp -> Nat
layerParamCount op = case weightLayout op of NoLayerWeights => 0; KernelAndBias r c b => r * c + b

public export prependLayerWeights : LayerSpec -> List WeightTensorSpec -> List WeightTensorSpec
prependLayerWeights l rest = case weightLayout l.op of
  NoLayerWeights => rest
  KernelAndBias r c b =>
    MkWeightTensorSpec (kernelTensorName l.name) [r, c] (r * c) ::
    MkWeightTensorSpec (biasTensorName l.name) [b] b :: rest

public export layerWeightSpecs : LayerSpec -> List WeightTensorSpec; layerWeightSpecs l = prependLayerWeights l []
public export totalParamCount : List LayerSpec -> Nat; totalParamCount = foldr (\l, acc => layerParamCount l.op + acc) 0

public export
unetSpecFromBase : (baseH, baseW, crop : Nat) -> List LayerSpec
unetSpecFromBase h32 w32 crop =
  let s32 = (h32, w32); s16 = twice s32; s8 = twice s16; s4 = twice s8; s2 = twice s4; (h, w) = twice s2; border = 2 * crop
      e1 = ("skip1", the Nat 16,  (h, w), s2); e2 = ("skip2", the Nat 32,  s2, s4)
      e3 = ("skip3", the Nat 64,  s4, s8); e4 = ("skip4", the Nat 128, s8, s16); e5 = ("skip5", the Nat 128, s16, s32)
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
    twice : (Nat, Nat) -> (Nat, Nat); twice (y, x) = (2 * y, 2 * x)
    convPair : String -> (Nat, Nat) -> Nat -> Nat -> String -> String -> Maybe String -> List LayerSpec -> List LayerSpec
    convPair st (y, x) cin cout a b sv rest =
      MkLayerSpec a st (Conv3x3Same cin cout ActRelu) y x cin y x cout Nothing ::
      MkLayerSpec b st (Conv3x3Same cout cout ActRelu) y x cout y x cout sv :: rest
    encode : String -> (String, Nat, (Nat, Nat), (Nat, Nat)) -> Nat -> String -> String -> String -> List LayerSpec -> List LayerSpec
    encode st (sk, c, (y, x), (dy, dx)) cin a b pl rest =
      convPair st (y, x) cin c a b (Just sk) (MkLayerSpec pl st (MaxPool2x2 c) y x c dy dx c Nothing :: rest)
    decode : String -> (String, Nat, (Nat, Nat), (Nat, Nat)) -> Nat -> Nat -> String -> String -> String -> String -> List LayerSpec -> List LayerSpec
    decode st (sk, c, (y, x), (dy, dx)) cin cout up cat a b rest =
      let merged = c + c in
      MkLayerSpec up st (ConvTranspose2x2 cin c ActLinear) dy dx cin y x c Nothing ::
      MkLayerSpec cat st (ConcatSkip c c sk) y x c y x merged Nothing ::
      convPair st (y, x) merged cout a b Nothing rest

public export unetDefault : List LayerSpec; unetDefault = unetSpecFromBase 20 20 100
public export weightSpecsOf : List LayerSpec -> List WeightTensorSpec; weightSpecsOf = foldr prependLayerWeights []
public export allWeightSpecs : List WeightTensorSpec; allWeightSpecs = weightSpecsOf unetDefault
public export expectedTotalParams : Nat; expectedTotalParams = 2383857
public export kerasTotalLayerCount : Nat; kerasTotalLayerCount = 51
public export parameterizedLayerCount : Nat; parameterizedLayerCount = 28
public export expectedWeightTensorCount : Nat; expectedWeightTensorCount = 56

public export layerParamCountInt : LayerOp -> Integer
layerParamCountInt op = case weightLayout op of NoLayerWeights => 0; KernelAndBias r c b => natToInteger r * natToInteger c + natToInteger b

public export totalParamCountInt : List LayerSpec -> Integer
totalParamCountInt = foldr (\l, acc => layerParamCountInt l.op + acc) 0

export 0 unetParamCountProof : totalParamCountInt (unetSpecFromBase 20 20 100) = 2383857
unetParamCountProof = Refl

export 0 unetTensorCountProof : List.length (weightSpecsOf (unetSpecFromBase 20 20 100)) = 56
unetTensorCountProof = Refl

export 0 unetActiveOpCountProof : List.length (unetSpecFromBase 20 20 100) = 39
unetActiveOpCountProof = Refl
