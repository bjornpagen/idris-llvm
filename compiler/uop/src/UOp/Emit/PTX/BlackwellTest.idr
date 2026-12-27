-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Closed-profile emission and independent dequantization and router oracles.
module UOp.Emit.PTX.BlackwellTest

import Array.Device
import Data.Bits
import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Data.Vect
import System
import UOp.Arena
import UOp.Check
import UOp.Decide
import UOp.Emit.GpuCommon
import UOp.Emit.PTX.Kernel
import UOp.Emit.PTX.Types
import UOp.Op
import UOp.Proof.Quant
import UOp.Schedule.Apply
import UOp.Schedule.Contraction
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Proofs.TargetProofs
import UOp.Types

%default total

fin8List : List (Fin 8)
fin8List = [0, 1, 2, 3, 4, 5, 6, 7]

||| Exact 19-comparator Batcher odd-even network sorting 8 keys descending.
localSort8Net : List (Fin 8, Fin 8)
localSort8Net =
  [ (0, 1), (2, 3), (0, 2), (1, 3), (1, 2), (4, 5), (6, 7), (4, 6), (5, 7), (5, 6)
  , (0, 4), (2, 6), (2, 4), (1, 5), (3, 7), (3, 5), (1, 2), (3, 4), (5, 6) ]

||| Exact 12-comparator 3-stage bitonic merge restoring descending order on 8 keys.
bitonicMerge8Net : List (Fin 8, Fin 8)
bitonicMerge8Net =
  [ (0, 4), (1, 5), (2, 6), (3, 7), (0, 2), (1, 3), (4, 6), (5, 7), (0, 1), (2, 3), (4, 5), (6, 7) ]

warpBflyStages : List Nat
warpBflyStages = [1, 2, 4, 8, 16]

0 routerNetworkExactCounts :
  ( length UOp.Emit.PTX.BlackwellTest.localSort8Net = 19
  , length UOp.Emit.PTX.BlackwellTest.bitonicMerge8Net = 12
  , length UOp.Emit.PTX.BlackwellTest.warpBflyStages = 5
  , length UOp.Emit.PTX.BlackwellTest.warpBflyStages * 8 = 40
  , length UOp.Emit.PTX.BlackwellTest.localSort8Net
      + length UOp.Emit.PTX.BlackwellTest.warpBflyStages * length UOp.Emit.PTX.BlackwellTest.bitonicMerge8Net = 79
  )
routerNetworkExactCounts = (Refl, Refl, Refl, Refl, Refl)
emitCmpDesc : String -> Vect 8 String -> (Fin 8, Fin 8) -> PtxState -> PtxState
emitCmpDesc tmp ks (i, j) =
  let ki = index i ks; kj = index j ks
  in op3 "min.u32" kj tmp kj . op3 "max.u32" ki tmp kj . mov ".b32" tmp ki

||| 0-SMEM / 0-HBM register-only Top-8/256 MoE router across 32 warp lanes
||| (`40` `shfl.sync.bfly.b32` + `79` compare-exchange `min/max` pairs, `0 B` SMEM).
emitBitonicTop8Router : Vect 8 String -> PtxState -> (Vect 8 String, PtxState)
emitBitonicTop8Router ks st0 =
  let (tmp, s1) = rB32 st0; (peers, s2) = allocN 8 RC_B32 s1
      s3 = foldl (\s, p => emitCmpDesc tmp ks p s) s2 localSort8Net
      s4 = foldl (emitStage tmp peers) s3 warpBflyStages
  in (ks, s4)
  where
    revIdx : Fin 8 -> Fin 8
    revIdx 0 = 7; revIdx 1 = 6; revIdx 2 = 5; revIdx 3 = 4
    revIdx 4 = 3; revIdx 5 = 2; revIdx 6 = 1; revIdx 7 = 0

    emitStage : String -> Vect 8 String -> PtxState -> Nat -> PtxState
    emitStage tmp peers st mask =
      let ms = show mask
          sShfl = foldl (\s, i => insn ("shfl.sync.bfly.b32 " ++ index i peers ++ ", "
                                        ++ index (revIdx i) ks ++ ", " ++ ms ++ ", 0x1f, 0xffffffff;") s)
                        st fin8List
          sMax  = foldl (\s, i => op3 "max.u32" (index i ks) (index i ks) (index i peers) s) sShfl fin8List
      in foldl (\s, p => emitCmpDesc tmp ks p s) sMax bitonicMerge8Net

0 blackwellProofBundle :
  ( ptxIsa PtxSm86 = "8.0",   targetCpuFlag (TgtGpu (ProfPtx PtxSm86)) = "sm_86"
  , ptxIsa (PtxBlackwell Sm103a) = "8.8", targetCpuFlag (TgtGpu (ProfPtx (PtxBlackwell Sm103a))) = "sm_103a"
  , ptxIsa (PtxBlackwell Sm100a) = "8.7", targetCpuFlag (TgtGpu (ProfPtx (PtxBlackwell Sm100a))) = "sm_100a"
  , (gpuLimits (ProfPtx PtxSm86)).tmem = Nothing
  , (a : BlackwellArch) -> (gpuLimits (ProfPtx (PtxBlackwell a))).tmem = Just (MkTmemLimits 262144 512 32)
  , (a : BlackwellArch) -> (gpuLimits (ProfPtx (PtxBlackwell a))).mma = MmaTcgen05Dense ptxBlackwellEmittedDense 16 Refl
  , Not (Tcgen05DenseM 16)
  , Not (UOp.TargetProofs.tcgen05DenseK = UOp.TargetProofs.tcgen05SparseK) )
blackwellProofBundle =
  (Refl, Refl, Refl, Refl, Refl, Refl, Refl, \_ => Refl, \_ => Refl, tcgen05DenseRejects16x16x16, tcgen05DenseKNotSparseK)

-- 2. Contract & Helper Utilities (Zero List/Vect Overload Ambiguity)

allList : (a -> Bool) -> List a -> Bool
allList _ []        = True
allList p (x :: xs) = p x && allList p xs

natRange : Nat -> List Nat
natRange Z     = []
natRange (S k) = natRange k ++ [k]

countInfix : String -> String -> Nat
countInfix needle hay = length (filter (isInfixOf needle) (lines hay))

balancedBraces : String -> Bool
balancedBraces s = go (unpack s) 0
  where
    go : List Char -> Integer -> Bool
    go [] d = d == 0; go ('{' :: cs) d = go cs (d + 1)
    go ('}' :: cs) d = d > 0 && go cs (d - 1); go (_ :: cs) d = go cs d

assertHas : String -> String -> String -> Tested String
assertHas lbl needle hay = assertEq (lbl ++ " has `" ++ needle ++ "`") True (isInfixOf needle hay)

assertLacks : String -> String -> String -> Tested String
assertLacks lbl needle hay = assertEq (lbl ++ " lacks `" ++ needle ++ "`") False (isInfixOf needle hay)

shr32 : Bits32 -> Nat -> Bits32
shr32 x n = shiftR x (fromMaybe FZ (natToFin n 32))

-- 3. Bit-Exact PTX ALU, IEEE FP16 (NO FTZ), MXFP4 E2M1, Marlin INT4 & FP8 Simulators

getByte8 : Bits32 -> Bits32 -> Bits32 -> Bits32
getByte8 a b sel =
  let idx = sel .&. 7
      byt = shr32 (if idx < 4 then a else b) (cast ((idx .&. 3) * 8)) .&. 0xFF
  in if (sel .&. 8) /= 0 && (byt .&. 0x80) /= 0 then 0xFF else byt

simPrmtB32 : Bits32 -> Bits32 -> Bits32 -> Bits32
simPrmtB32 a b sel =
  getByte8 a b (sel .&. 0xF) .|. shiftL (getByte8 a b (shiftR sel 4 .&. 0xF)) 8
  .|. shiftL (getByte8 a b (shiftR sel 8 .&. 0xF)) 16 .|. shiftL (getByte8 a b (shiftR sel 12 .&. 0xF)) 24

simLop3EA : Bits32 -> Bits32 -> Bits32 -> Bits32
simLop3EA a b c = (a .&. b) .|. c

||| Exact IEEE-754 binary16 multiply by `2^k` (NO FTZ, preserves `-0.0` & normalizes subnormals).
simFp16MulPow2 : Bits16 -> Nat -> Bits16
simFp16MulPow2 x k =
  let sgn = x .&. 0x8000; exp : Nat = cast (shiftR x 10 .&. 0x1F); mant = x .&. 0x03FF
  in if exp == 0 then
       if mant == 0 then sgn
       else let (sh, mNorm) = normSub 10 0 mant
            in sgn .|. shiftL (cast {to=Bits16} (minus (S k) sh)) 10 .|. (mNorm .&. 0x03FF)
     else sgn .|. shiftL (cast {to=Bits16} (exp + k)) 10 .|. mant
  where
    normSub : Nat -> Nat -> Bits16 -> (Nat, Bits16)
    normSub Z     s m = (s, m)
    normSub (S d) s m = if (m .&. 0x0400) /= 0 then (s, m) else normSub d (S s) (shiftL m 1)

simMulF16x2Pow2 : Bits32 -> Nat -> Bits32
simMulF16x2Pow2 p k =
  cast {to=Bits32} (simFp16MulPow2 (cast (p .&. 0xFFFF)) k)
  .|. shiftL (cast {to=Bits32} (simFp16MulPow2 (cast (shiftR p 16)) k)) 16

||| Independent OCP MX v1.0 IEEE FP16 ground truth across all 16 E2M1 codes (`0..15`).
e2m1SpecFp16 : Bits8 -> Bits16
e2m1SpecFp16 b =
  (if (b .&. 8) /= 0 then 0x8000 else 0x0000) .|. (case b .&. 7 of
    0 => 0x0000; 1 => 0x3800; 2 => 0x3C00; 3 => 0x3E00
    4 => 0x4000; 5 => 0x4200; 6 => 0x4400; _ => 0x4600)

simE2M1ShiftOne : Bits8 -> Bits16
simE2M1ShiftOne b =
  let b16 : Bits16 = cast b
  in simFp16MulPow2 (shiftL (b16 .&. 8) 12 .|. shiftL (b16 .&. 7) 9) 14

simMxf4ShiftWord : Bits32 -> Vect 4 Bits32
simMxf4ShiftWord q =
  [ simMulF16x2Pow2 (simLop3EA (shiftL q 12) 0x80008000 (shiftL q 9 .&. 0x0E000E00)) 14
  , simMulF16x2Pow2 (simLop3EA (shiftL q 8)  0x80008000 (shiftL q 5 .&. 0x0E000E00)) 14
  , simMulF16x2Pow2 (simLop3EA (shiftL q 4)  0x80008000 (shiftL q 1 .&. 0x0E000E00)) 14
  , simMulF16x2Pow2 (simLop3EA q             0x80008000 (shiftR q 3 .&. 0x0E000E00)) 14 ]

marlinMaskLo, marlinMaskHi, marlinC6400 : Bits32
marlinMaskLo = 0x000F000F
marlinMaskHi = 0x00F000F0
marlinC6400  = 0x64006400

simMxf4PrmtLutWord : Bits32 -> Vect 4 Bits32
simMxf4PrmtLutWord q =
  let mag = q .&. 0x77777777
      hi0 = simPrmtB32 e2m1Fp16Lut0 e2m1Fp16Lut1 mag
      hi1 = simPrmtB32 e2m1Fp16Lut0 e2m1Fp16Lut1 (shiftR mag 16)
  in [ simLop3EA (shiftL q 12) 0x80008000 (simPrmtB32 hi0 hi1 0x4000 .&. 0x7F007F00)
     , simLop3EA (shiftL q 8)  0x80008000 (simPrmtB32 hi0 hi1 0x5010 .&. 0x7F007F00)
     , simLop3EA (shiftL q 4)  0x80008000 (simPrmtB32 hi0 hi1 0x6020 .&. 0x7F007F00)
     , simLop3EA q             0x80008000 (simPrmtB32 hi0 hi1 0x7030 .&. 0x7F007F00) ]

specMxf4Word : Bits32 -> Vect 4 Bits32
specMxf4Word q =
  let pair : Nat -> Nat -> Bits32
      pair i j = cast (e2m1SpecFp16 (cast (shr32 q (i * 4) .&. 0xF)))
                 .|. shiftL (cast {to=Bits32} (e2m1SpecFp16 (cast (shr32 q (j * 4) .&. 0xF)))) 16
  in [pair 0 4, pair 1 5, pair 2 6, pair 3 7]

e4m3SpecFp16 : Bits8 -> Bits16
e4m3SpecFp16 b =
  let sgn : Bits16 = if (b .&. 0x80) /= 0 then 0x8000 else 0x0000
      e : Nat = cast (shiftR b 3 .&. 0x0F); m : Bits16 = cast (b .&. 0x07)
  in if e == 0 then
       if m == 0 then sgn else if m == 1 then sgn .|. shiftL 6 10
       else if m < 4 then sgn .|. shiftL 7 10 .|. shiftL (m .&. 1) 9
       else sgn .|. shiftL 8 10 .|. shiftL (m .&. 3) 8
     else sgn .|. shiftL (cast (e + 8)) 10 .|. shiftL m 7

simE4M3Word : Bits32 -> Vect 2 Bits32
simE4M3Word w =
  let step = \sel => let t = simPrmtB32 w 0 sel
                     in simMulF16x2Pow2 (simLop3EA t 0x80008000 (shiftR (t .&. 0x7F007F00) 1)) 8
  in [step 0x1404, step 0x3424]

export
runDequantSimSuite : Tested (List String)
runDequantSimSuite =
  let all16 : List Bits8 = map cast (natRange 16)
      all256 : List Bits8 = map cast (natRange 256)
      finiteE4 : List Bits8 = filter (\b => b /= 0x7F && b /= 0xFF) all256
      words : List Bits32 = [0x76543210, 0xFEDCBA98, 0x89018901, 0x08192A3B, 0x4C5D6E7F, 0xFFFFFFFF, 0x00000000]
  in traverse id
       [ assertEq "ALL 16 E2M1 codes bit-exact via ((b&8)<<12)|((b&7)<<9) * 2^14 (incl. -0.0, +-0.5)" True
           (allList (\b => simE2M1ShiftOne b == e2m1SpecFp16 b) all16)
       , assertEq "ALL 16 E2M1 FP16 encodings obey low-byte-zero identity" True
           (allList (\b => (e2m1SpecFp16 b .&. 0xFF) == 0) all16)
       , assertEq "MXFP4 shift+scale 8-nibble packed simulation bit-exact across 7 stress words" True
           (allList (\w => simMxf4ShiftWord w == specMxf4Word w) words)
       , assertEq "MXFP4 prmt.b32 LUT (0x3E3C3800/0x46444240) simulation bit-exact across 7 stress words" True
           (allList (\w => simMxf4PrmtLutWord w == specMxf4Word w) words)
       , assertEq "Marlin INT4 lop3 0xEA mantissa fabrication exact across all 16 codes (0..15)" True
           (allList (\b => let w : Bits32 = cast b in
             (simLop3EA w marlinMaskLo marlinC6400 .&. 0xFFFF) == (0x6400 + w)
             && (simLop3EA (shiftL w 4) marlinMaskHi marlinC6400 .&. 0xFFFF) == (0x6400 + w * 16)) all16)
       , assertEq "FP8 E5M2 2x prmt.b32 bit-exact across ALL 256 encodings" True
           (allList (\b => let w : Bits32 = cast b in (simPrmtB32 w 0 0x1404 .&. 0xFFFF) == shiftL w 8) all256)
       , assertEq "FP8 E4M3FN 8-int + 2x 0x5C00 mul bit-exact across ALL 254 finite encodings" True
           (allList (\b => let [h0, _] = simE4M3Word (cast b) in (h0 .&. 0xFFFF) == cast (e4m3SpecFp16 b)) finiteE4)
       ]

-- 4. Pure Idris 0-SMEM Warp Bitonic Top-8 / 256 Router Simulator & Reference Oracle

packRouterKey : Bits32 -> Bits8 -> Bits32
packRouterKey scoreBits eid =
  let mask : Bits32 = if (scoreBits .&. 0x80000000) /= 0 then 0xFFFFFFFF else 0x80000000
  in (xor scoreBits mask .&. 0xFFFFFF00) .|. cast (minus 255 (cast {to=Nat} eid))

simNet8 : List (Fin 8, Fin 8) -> Vect 8 Bits32 -> Vect 8 Bits32
simNet8 net v0 = foldl (\v, (i, j) => let a = index i v; b = index j v in
  replaceAt j (if a >= b then b else a) (replaceAt i (if a >= b then a else b) v)) v0 net

isSortedDesc : List Bits32 -> Bool
isSortedDesc (x :: y :: r) = x >= y && isSortedDesc (y :: r)
isSortedDesc _             = True

simWarpBitonicTop8 : Vect 32 (Vect 8 Bits32) -> Vect 32 (Vect 8 Bits32)
simWarpBitonicTop8 lanes0 = foldl runStage (map (simNet8 localSort8Net) lanes0) warpBflyStages
  where
    allLanes : Vect 32 (Fin 32)
    allLanes = Data.Vect.Fin.tabulate id

    xorLane : Fin 32 -> Nat -> Fin 32
    xorLane l m = fromMaybe l (natToFin (cast (xor (cast {to=Bits32} (finToNat l)) (cast m) .&. 31)) 32)

    runStage : Vect 32 (Vect 8 Bits32) -> Nat -> Vect 32 (Vect 8 Bits32)
    runStage cur mask = map (\l => simNet8 bitonicMerge8Net
      (zipWith (\a, b => if a >= b then a else b) (index l cur) (reverse (index (xorLane l mask) cur)))) allLanes

oracleTop8 : List Bits32 -> List Bits32
oracleTop8 xs = take 8 (foldl insertDesc [] xs)
  where
    insertDesc : List Bits32 -> Bits32 -> List Bits32
    insertDesc [] v        = [v]
    insertDesc (y :: ys) v = if v >= y then v :: y :: ys else y :: insertDesc ys v

mkLanes256 : (Nat -> Bits32) -> Vect 32 (Vect 8 Bits32)
mkLanes256 scoreAt = Data.Vect.Fin.tabulate (\l => Data.Vect.Fin.tabulate (\i =>
  let eid = finToNat l * 8 + finToNat i in packRouterKey (scoreAt eid) (cast eid)))

checkRouterCase : (Nat -> Bits32) -> Bool
checkRouterCase scoreAt =
  let inp = mkLanes256 scoreAt; out = simWarpBitonicTop8 inp
      want = oracleTop8 (concatMap toList (toList inp))
  in allList (\lane => toList lane == want) (toList out)

lcg32 : Bits32 -> Bits32
lcg32 x = x * 1664525 + 1013904223

export
runRouterSimSuite : Tested (List String)
runRouterSimSuite =
  let zeroOneOk = allList (\mask =>
                    isSortedDesc (toList (simNet8 localSort8Net
                      (Data.Vect.Fin.tabulate (\i => shr32 (cast mask) (finToNat i) .&. 1))))) (natRange 256)
      tiedIds   = map (\k => minus 255 (cast {to=Nat} (k .&. 0xFF)))
                      (toList (index 0 (simWarpBitonicTop8 (mkLanes256 (\_ => 0x3F800000)))))
      mixedOk   = checkRouterCase (\i => if i < 20 then 0xBF800000 else if i < 40 then 0x40000000
                                         else if i == 255 then 0x40400000 else 0x80000000)
      monoOk    = checkRouterCase (\i => 0xC0000000 + cast (i * 0x1000))
                  && checkRouterCase (\i => 0x3F800000 + cast (i * 0x2000))
      randOk    = allList (\seed => checkRouterCase (\i =>
                    let h = lcg32 (cast seed * 977 + cast i * 31337 + 1)
                    in if (cast {to=Bits32} seed .&. 3) == 0 then 0x3F800000 .|. (h .&. 0x000F0000)
                       else (h .&. 0x80000000) .|. shiftL (120 + (shiftR h 24 .&. 15)) 23 .|. (h .&. 0x007FFF00)))
                    (natRange 16)
  in traverse id
       [ assertEq "localSort8Net Zero-One Principle exhaustive check (all 256 binary 8-vectors)" True zeroOneOk
       , assertEq "Top-8/256 router all-256-tied deterministic tie-break == [0..7]" [0,1,2,3,4,5,6,7] tiedIds
       , assertEq "Top-8/256 router 20-way boundary tie & mixed-sign floats match oracle" True mixedOk
       , assertEq "Top-8/256 router all-negative & monotonic distributions match oracle" True monoOk
       , assertEq "Top-8/256 router 16 randomized/clustered-tie sweeps match oracle across all 32 lanes" True randOk
       ]

-- Exercise the ordinary checker, planner, and emitter through `IncomingSources`.
checkProfile : IncomingSources -> PtxTier -> List LaunchArg -> IO (Tested String)
checkProfile origins tier args = do
  let p = ProfPtx tier
      tgt = TgtGpu p
      label = targetCpuFlag tgt
      order = Grid p ReqWarpReduce fpContractStrict
  Right fg <- pure (lowerDecideGraph warrenDiv7Theorem)
    | Left err => pure (Left (Refused "lower division" err))
  Right (Element src rights) <- origins order fg
    | Left err => pure (Left (Broken (label ++ " origin: " ++ err)))
  pure $ do
    Element vk issued <- assertOk ("verify " ++ label) (verifySource order (generalKernel fg) src (fst rights) (snd rights))
    Element spec _ <- assertOk ("plan " ++ label) (planGpuKernel p ReqWarpReduce vk fpContractStrict (snd issued))
    bound <- assertOk ("bind " ++ label) (bindLaunch spec args)
    Element image _ <- assertOk ("authorize " ++ label) (authorizeLaunch bound)
    result <- assertOk ("emit " ++ label) (emitPTX tier [image])
    let [binding] = result.bindingPlans | _ => Left (Broken "expected one PTX entry")
        srcText = result.ptxSource
    expect label True (binding.tier == tier && binding.entryName == spec.name &&
          binding.blockDim == launchBlockDims spec.launch &&
          binding.gridRule == launchGridRules spec.launch &&
          binding.staticSharedBytes == spec.sharedMemBytes && binding.tmemCols == 0 &&
          binding.requiresNoFmad && balancedBraces srcText)
    _ <- assertHas label (".target " ++ label ++ "\n") srcText
    _ <- assertHas label (".version " ++ ptxIsa tier ++ "\n") srcText
    _ <- assertHas label (".visible .entry " ++ spec.name ++ "(") srcText
    _ <- assertHas label "mul.hi.u32" srcText
    _ <- traverse (\s => assertLacks label s srcText)
         (the (List String) [".local", ".ftz", "tcgen05", "multimem.", "nanosleep", "st.release.sys", "ld.acquire.sys", "st.global.wt"])
    let Left (PtxDevice (DuplicateKernel name)) = emitPTX tier [image, image] | _ => Left (Broken "expected duplicate entry")
    assertEq (label ++ " admitted once with matching launch and no ungranted operation") spec.name name

checkFaults : Tested String
checkFaults = do
  let Left (PtxScalar TF8E4M3) = parsePtxScalarTy TF8E4M3 | _ => Left (Broken "expected unsupported FP8 scalar")
  let Left (PtxPadding AddZero (PSFloat PF32)) = ptxIdentityLit AddZero (PSFloat PF32)
        | _ => Left (Broken "expected unsafe float identity refusal")
  let Left (PtxCombine AcAdd PSBool) = emitWarpButterflyP AcAdd PSBool "%p0" initPtxState
        | _ => Left (Broken "expected invalid predicate reduction refusal")
  assertEq "typed scalar, padding and butterfly failures" "0f80000000" !(assertOk "negative zero" (ptxIdentityLit NegativeZero (PSFloat PF32)))

public export
runPtxContractSuite : Tested (List String)
runPtxContractSuite =
  let src = initPtxState
      (_, stRouter) = emitBitonicTop8Router ["%k0","%k1","%k2","%k3","%k4","%k5","%k6","%k7"] src
      rBody = fastConcat (reverse stRouter.bodyRev)
  in traverse id
       [ checkFaults
       , assertHas "E2M1 LUT low" "0x3E3C3800" (hex32 e2m1Fp16Lut0)
       , assertHas "E2M1 LUT high" "0x46444240" (hex32 e2m1Fp16Lut1)
       , assertEq "Top-8/256 router exact counts: 40 shfl.sync.bfly.b32, 79 min.u32, 119 max.u32, 0 SMEM" (40,79,119,False)
           (countInfix "shfl.sync.bfly.b32" rBody, countInfix "min.u32" rBody,
            countInfix "max.u32" rBody, isInfixOf ".shared" rBody)
       ]

export
checkProfiles : IncomingSources -> List LaunchArg -> IO (Tested (List String))
checkProfiles origins args = do
  results <- traverse (\t => checkProfile origins t args) [PtxSm86, PtxBlackwell Sm100a, PtxBlackwell Sm103a]
  pure (sequence results)

main : IO ()
main = do
  putStrLn "=== idris-llvm NVIDIA 3-Tier (sm_86 / sm_100a / sm_103a) PTX Verification ==="
  case (do ds <- runDequantSimSuite; rs <- runRouterSimSuite; ps <- runPtxContractSuite; Right (ds, rs, ps)) of
    Left err => do printLn err; putStrLn "FAILED"; exitWith (ExitFailure 1)
    Right (ds, rs, ps) => do
      putStrLn "--- Bit-Exact Dequantization Simulations (MXFP4 E2M1, Marlin INT4, FP8) ---"
      traverse_ putStrLn ds
      putStrLn "--- 0-SMEM Warp Bitonic Top-8 / 256 MoE Router Verification ---"
      traverse_ putStrLn rs
      putStrLn "--- Checked PTX profiles and arithmetic contracts ---"
      traverse_ putStrLn ps
      putStrLn "\nALL BLACKWELL / AMPERE PTX PROOFS, SIMULATIONS, AND CONTRACTS PASSED."
