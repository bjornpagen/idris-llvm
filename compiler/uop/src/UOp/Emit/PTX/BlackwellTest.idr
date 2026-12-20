-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Contract, proof-witness, bit-exact dequantization simulation, and randomized
||| warp-router verification suite for `UOp.Emit.PTX.Blackwell` across all 3
||| locked NVIDIA tiers (`sm_86`, `sm_120a`, `sm_100a`).
module UOp.Emit.PTX.BlackwellTest

import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Data.Vect
import System
import UOp.Emit.PTX.Blackwell
import UOp.Emit.PTX.Types

%default total

-- 1. Compile-Time Erased Proof Bundle

public export
0 blackwellProofBundle :
  ( (nvArchSpec NvSm86).ptxVersion = "8.0"
  , (nvArchSpec NvSm86).targetName = "sm_86"
  , (nvArchSpec NvSm120a).ptxVersion = "8.7"
  , (nvArchSpec NvSm120a).targetName = "sm_120a"
  , (nvArchSpec NvSm100a).ptxVersion = "8.7"
  , (nvArchSpec NvSm100a).targetName = "sm_100a"
  , (nvArchSpec NvSm100a).tmemBytes = 262144
  , Not (HasTma NvSm86), Not (HasTcGen05 NvSm86), Not (HasTcGen05 NvSm120a)
  , Not (HasWarpMxf4 NvSm86), Not (HasWarpMxf4 NvSm100a)
  , length UOp.Emit.PTX.Blackwell.localSort8Net = 19
  , length UOp.Emit.PTX.Blackwell.bitonicMerge8Net = 12
  , length UOp.Emit.PTX.Blackwell.warpBflyStages * 8 = 40
  , length UOp.Emit.PTX.Blackwell.localSort8Net
      + length UOp.Emit.PTX.Blackwell.warpBflyStages * length UOp.Emit.PTX.Blackwell.bitonicMerge8Net = 79
  )
blackwellProofBundle =
  let (c1, c2, _, c4, c5) = routerNetworkExactCounts
  in (Refl, Refl, Refl, Refl, Refl, Refl, Refl, sm86NoTma, sm86NoTcGen05, sm120aNoTcGen05,
      sm86NoWarpMxf4, sm100aNoWarpMxf4, c1, c2, c4, c5)

-- 2. Contract & Helper Utilities (Zero List/Vect Overload Ambiguity)

allList : (a -> Bool) -> List a -> Bool
allList _ []        = True
allList p (x :: xs) = p x && allList p xs

natRange : Nat -> List Nat
natRange Z     = []
natRange (S k) = natRange k ++ [k]

lineOf : String -> String -> Maybe Nat
lineOf needle hay = go 0 (lines hay)
  where
    go : Nat -> List String -> Maybe Nat
    go _ []        = Nothing
    go i (l :: ls) = if isInfixOf needle l then Just i else go (S i) ls

hasMbarInitCount : Nat -> String -> Bool
hasMbarInitCount n hay =
  any (\l => isInfixOf "mbarrier.init.shared::cta.b64" l && isInfixOf ("], " ++ show n ++ ";") l) (lines hay)

countInfix : String -> String -> Nat
countInfix needle hay = length (filter (isInfixOf needle) (lines hay))

balancedBraces : String -> Bool
balancedBraces s = go (unpack s) 0
  where
    go : List Char -> Integer -> Bool
    go [] d = d == 0; go ('{' :: cs) d = go cs (d + 1)
    go ('}' :: cs) d = d > 0 && go cs (d - 1); go (_ :: cs) d = go cs d

assertTrue : String -> Bool -> Either String String
assertTrue lbl True = Right ("PASS: " ++ lbl); assertTrue lbl False = Left ("FAIL: " ++ lbl)

assertHas : String -> String -> String -> Either String String
assertHas lbl needle hay = assertTrue (lbl ++ " has `" ++ needle ++ "`") (isInfixOf needle hay)

assertLacks : String -> String -> String -> Either String String
assertLacks lbl needle hay = assertTrue (lbl ++ " lacks `" ++ needle ++ "`") (not (isInfixOf needle hay))

runChecks : List (Either String String) -> Either String (List String)
runChecks [] = Right []; runChecks (Left e :: _) = Left e
runChecks (Right m :: rs) = map (m ::) (runChecks rs)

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

simMxf4PrmtLutWord : Bits32 -> Vect 4 Bits32
simMxf4PrmtLutWord q =
  let mag = q .&. 0x77777777
      hi0 = simPrmtB32 e2m1Lut0 e2m1Lut1 mag
      hi1 = simPrmtB32 e2m1Lut0 e2m1Lut1 (shiftR mag 16)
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
runDequantSimSuite : Either String (List String)
runDequantSimSuite =
  let all16 : List Bits8 = map cast (natRange 16)
      all256 : List Bits8 = map cast (natRange 256)
      finiteE4 : List Bits8 = filter (\b => b /= 0x7F && b /= 0xFF) all256
      words : List Bits32 = [0x76543210, 0xFEDCBA98, 0x89018901, 0x08192A3B, 0x4C5D6E7F, 0xFFFFFFFF, 0x00000000]
  in runChecks
       [ assertTrue "ALL 16 E2M1 codes bit-exact via ((b&8)<<12)|((b&7)<<9) * 2^14 (incl. -0.0, +-0.5)"
           (allList (\b => simE2M1ShiftOne b == e2m1SpecFp16 b) all16)
       , assertTrue "ALL 16 E2M1 FP16 encodings obey low-byte-zero identity"
           (allList (\b => (e2m1SpecFp16 b .&. 0xFF) == 0) all16)
       , assertTrue "MXFP4 shift+scale 8-nibble packed simulation bit-exact across 7 stress words"
           (allList (\w => simMxf4ShiftWord w == specMxf4Word w) words)
       , assertTrue "MXFP4 prmt.b32 LUT (0x3E3C3800/0x46444240) simulation bit-exact across 7 stress words"
           (allList (\w => simMxf4PrmtLutWord w == specMxf4Word w) words)
       , assertTrue "Marlin INT4 lop3 0xEA mantissa fabrication exact across all 16 codes (0..15)"
           (allList (\b => let w : Bits32 = cast b in
             (simLop3EA w marlinMaskLo marlinC6400 .&. 0xFFFF) == (0x6400 + w)
             && (simLop3EA (shiftL w 4) marlinMaskHi marlinC6400 .&. 0xFFFF) == (0x6400 + w * 16)) all16)
       , assertTrue "FP8 E5M2 2x prmt.b32 bit-exact across ALL 256 encodings"
           (allList (\b => let w : Bits32 = cast b in (simPrmtB32 w 0 0x1404 .&. 0xFFFF) == shiftL w 8) all256)
       , assertTrue "FP8 E4M3FN 8-int + 2x 0x5C00 mul bit-exact across ALL 254 finite encodings"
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
runRouterSimSuite : Either String (List String)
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
  in runChecks
       [ assertTrue "localSort8Net Zero-One Principle exhaustive check (all 256 binary 8-vectors)" zeroOneOk
       , assertTrue "Top-8/256 router all-256-tied deterministic tie-break == [0..7]" (tiedIds == [0,1,2,3,4,5,6,7])
       , assertTrue "Top-8/256 router 20-way boundary tie & mixed-sign floats match oracle" mixedOk
       , assertTrue "Top-8/256 router all-negative & monotonic distributions match oracle" monoOk
       , assertTrue "Top-8/256 router 16 randomized/clustered-tie sweeps match oracle across all 32 lanes" randOk
       ]

-- 5. 3-Tier PTX Directive, Exact Instruction Budget & Zero-Spill Contract Suite

export
runPtxContractSuite : Either String (List String)
runPtxContractSuite =
  let k86Shift = emitTierMxf4GemmKernel NvSm86   "gemm_mxf4_sm86_shift" Mxf4ShiftFusedScale
      k86Lut   = emitTierMxf4GemmKernel NvSm86   "gemm_mxf4_sm86_lut"   Mxf4PrmtLutFtzSafe
      k120a    = emitTierMxf4GemmKernel NvSm120a "gemm_mxf4_sm120a"     Mxf4ShiftFusedScale
      k100a    = emitTierMxf4GemmKernel NvSm100a "gemm_mxf4_sm100a"     Mxf4ShiftFusedScale
      kDequant = emitSm86DequantKernel "dequant_all_sm86"
      kR86     = emitTop8RouterKernel NvSm86   "moe_top8_sm86"
      kR120    = emitTop8RouterKernel NvSm120a "moe_top8_sm120a"
      kR100    = emitTop8RouterKernel NvSm100a "moe_top8_sm100a"
      allK : List String = [k86Shift, k86Lut, k120a, k100a, kDequant, kR86, kR120, kR100]
      (_, stMarlin) = emitMarlinInt4Core (MkMarlinConsts "%c0" "%c1" "%c2" "%c3") "%q" initPtxState
      (_, stShift)  = emitMxf4ShiftToF16x2 "%q" "%sc" initPtxState
      (_, stLut)    = emitMxf4PrmtLutCore ("%l0", "%l1") "%q" initPtxState
      (_, stE5)     = emitFp8ToF16x2 Fp8E5M2 "%w" initPtxState
      (_, stE4)     = emitFp8E4M3Core "%c5c" "%w" initPtxState
      (_, stRouter) = emitBitonicTop8Router ["%k0","%k1","%k2","%k3","%k4","%k5","%k6","%k7"] initPtxState
      rBody = fastConcat (reverse stRouter.bodyRev)
  in runChecks
       [ assertHas   "sm_86 version 8.0" ".version 8.0" k86Shift
       , assertHas   "sm_86 target" ".target sm_86" k86Shift
       , assertHas   "sm_86 NVLink st.global.wt.v4.b32" "st.global.wt.v4.b32" k86Shift
       , assertHas   "sm_86 NVLink st.release.sys" "st.release.sys.global.u32" k86Shift
       , assertHas   "sm_86 NVLink ld.acquire.sys" "ld.acquire.sys.global.u32" k86Shift
       , assertHas   "sm_86 NVLink nanosleep 64" "nanosleep.u32 64" k86Shift
       , assertHas   "sm_86 MXFP4 prmt LUT0" "0x3E3C3800" k86Lut
       , assertHas   "sm_86 MXFP4 prmt LUT1" "0x46444240" k86Lut
       , assertLacks "sm_86 dequantizer NO .ftz" ".ftz" kDequant
       , assertHas   "sm_120a version 8.7" ".version 8.7" k120a
       , assertHas   "sm_120a target" ".target sm_120a" k120a
       , assertHas   "sm_120a TMA 2D" "cp.async.bulk.tensor.2d.shared::cta.global.mbarrier::complete_tx::bytes" k120a
       , assertTrue  "sm_120a mbarrier.init matches 2 TMA loads" (hasMbarInitCount 2 k120a)
       , assertHas   "sm_120a mbarrier.arrive.expect_tx" "mbarrier.arrive.expect_tx" k120a
       , assertHas   "sm_120a native kind::mxf4 MMA"
           "mma.sync.aligned.m16n8k64.row.col.kind::mxf4.block_scale.scale_vec::2X.f32.e2m1.e2m1.f32.ue8m0" k120a
       , assertLacks "sm_120a has ZERO tcgen05" "tcgen05" k120a
       , assertHas   "sm_100a version 8.7" ".version 8.7" k100a
       , assertHas   "sm_100a target" ".target sm_100a" k100a
       , assertTrue  "sm_100a mbarrier.init matches 2 TMA loads" (hasMbarInitCount 2 k100a)
       , assertTrue  "sm_100a smem_a init precedes cvt.u64.u32 descriptor"
           (maybe False id (do i <- lineOf "smem_a;" k100a; j <- lineOf "cvt.u64.u32" k100a; Just (i < j)))
       , assertHas   "sm_100a tcgen05.alloc" "tcgen05.alloc.cta_group::1.sync.aligned" k100a
       , assertHas   "sm_100a tcgen05.mma kind::mxf4" "tcgen05.mma.cta_group::1.kind::mxf4" k100a
       , assertHas   "sm_100a tcgen05.ld" "tcgen05.ld" k100a
       , assertHas   "sm_100a NVLink 5 multimem.ld_reduce" "multimem.ld_reduce.relaxed.sys.global.add.v4.f32" k100a
       , assertTrue  "Exact insn budgets: Marlin=9, Shift=19, LUT=19, E5M2=2, E4M3=10"
           (length stMarlin.bodyRev == 9 && length stShift.bodyRev == 19
            && length stLut.bodyRev == 19 && length stE5.bodyRev == 2 && length stE4.bodyRev == 10)
       , assertTrue  "Top-8/256 router exact counts: 40 shfl.sync.bfly.b32, 79 min.u32, 119 max.u32, 0 SMEM"
           (countInfix "shfl.sync.bfly.b32" rBody == 40 && countInfix "min.u32" rBody == 79
            && countInfix "max.u32" rBody == 119 && not (isInfixOf ".shared" kR86))
       , assertLacks "ZERO .local spills across all 8 generated kernels" ".local" (fastConcat allK)
       , assertTrue  "All 8 generated PTX kernels have balanced braces" (allList balancedBraces allK)
       ]

public export
main : IO ()
main = do
  putStrLn "=== idris-llvm NVIDIA 3-Tier (sm_86 / sm_120a / sm_100a) PTX Verification ==="
  case (do ds <- runDequantSimSuite; rs <- runRouterSimSuite; ps <- runPtxContractSuite; Right (ds, rs, ps)) of
    Left err => do putStrLn err; putStrLn "FAILED"; exitWith (ExitFailure 1)
    Right (ds, rs, ps) => do
      putStrLn "--- Bit-Exact Dequantization Simulations (MXFP4 E2M1, Marlin INT4, FP8) ---"
      traverse_ putStrLn ds
      putStrLn "--- 0-SMEM Warp Bitonic Top-8 / 256 MoE Router Verification ---"
      traverse_ putStrLn rs
      putStrLn "--- 3-Tier PTX Directives, Budgets & Zero-Spill Contracts ---"
      traverse_ putStrLn ps
      putStrLn "\nALL BLACKWELL / AMPERE PTX PROOFS, SIMULATIONS, AND CONTRACTS PASSED."
