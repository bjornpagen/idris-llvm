-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Check emitted PTX across the three admitted profiles, shared-memory
||| swizzles, and exact quantization arithmetic independently of hardware.
module PropCrossTarget

import Array.Device.Graph
import Data.Bits
import Data.Either
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Data.Vect
import Test.Search
import UOp.Arena
import UOp.Emit.PTX
import UOp.Emit.GpuCommon
import UOp.ExtSym
import UOp.Op
import UOp.Proof.Quant
import UOp.Schedule.Apply
import UOp.Schedule.Contraction
import UOp.Schedule.Legality
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types

%default total

data CrossFeat = CfSm86 | CfSm103a | CfSm100a | CfStrict | CfWarp | CfTensor
               | CfTransposed | CfBF16 | CfQuantMxfp4E8m0 | CfQuantFp8E4m3
               | CfQuantInt8Micro | CfSwizzleBankFree

Finite CrossFeat where
  count = 12
  toFin CfSm86 = 0
  toFin CfSm103a = 1
  toFin CfSm100a = 2
  toFin CfStrict = 3
  toFin CfWarp = 4
  toFin CfTensor = 5
  toFin CfTransposed = 6
  toFin CfBF16 = 7
  toFin CfQuantMxfp4E8m0 = 8
  toFin CfQuantFp8E4m3 = 9
  toFin CfQuantInt8Micro = 10
  toFin CfSwizzleBankFree = 11
  fromFin 0 = CfSm86
  fromFin 1 = CfSm103a
  fromFin 2 = CfSm100a
  fromFin 3 = CfStrict
  fromFin 4 = CfWarp
  fromFin 5 = CfTensor
  fromFin 6 = CfTransposed
  fromFin 7 = CfBF16
  fromFin 8 = CfQuantMxfp4E8m0
  fromFin 9 = CfQuantFp8E4m3
  fromFin 10 = CfQuantInt8Micro
  fromFin 11 = CfSwizzleBankFree
  toFrom CfSm86 = Refl
  toFrom CfSm103a = Refl
  toFrom CfSm100a = Refl
  toFrom CfStrict = Refl
  toFrom CfWarp = Refl
  toFrom CfTensor = Refl
  toFrom CfTransposed = Refl
  toFrom CfBF16 = Refl
  toFrom CfQuantMxfp4E8m0 = Refl
  toFrom CfQuantFp8E4m3 = Refl
  toFrom CfQuantInt8Micro = Refl
  toFrom CfSwizzleBankFree = Refl
  fromTo 0  = Refl; fromTo 1  = Refl; fromTo 2  = Refl; fromTo 3  = Refl
  fromTo 4  = Refl; fromTo 5  = Refl; fromTo 6  = Refl; fromTo 7  = Refl
  fromTo 8  = Refl; fromTo 9  = Refl; fromTo 10 = Refl; fromTo 11 = Refl

Eq CrossFeat where (==) = finiteEq

Show CrossFeat where
  show CfSm86 = "sm86"
  show CfSm103a = "sm103a"
  show CfSm100a = "sm100a"
  show CfStrict = "strict"
  show CfWarp = "warp-mma"
  show CfTensor = "tensor-memory"
  show CfTransposed = "transposed"
  show CfBF16 = "bf16"
  show CfQuantMxfp4E8m0 = "mxfp4-e8m0"
  show CfQuantFp8E4m3 = "fp8-e4m3"
  show CfQuantInt8Micro = "int8-micro"
  show CfSwizzleBankFree = "swizzle"

record Product where
  constructor ProductOf
  tier : PtxTier
  matrix, transposed, bf16 : Bool
  m, n, k : Nat

Show Product where
  show c = targetCpuFlag (TgtGpu (ProfPtx c.tier)) ++ (if c.matrix then " matrix" else " strict")
          ++ (if c.transposed then " NT" else " NN") ++ (if c.bf16 then " bf16 " else " f16 ")
          ++ show c.m ++ "x" ++ show c.n ++ "x" ++ show c.k

public export
record SwizzleCase where
  constructor MkSwizzleCase
  bitsB : Nat     -- 1..3
  mBase : Nat     -- 4..5
  shiftS : Nat    -- >= bitsB, <= 5
  rowStride : Nat -- 64 or 128
  sampleAddr : Bits32

public export
Show SwizzleCase where
  show s = "Swizzle<" ++ show s.bitsB ++ "," ++ show s.mBase ++ "," ++ show s.shiftS
           ++ ">(rowB=" ++ show s.rowStride ++ ", addr=" ++ show s.sampleAddr ++ ")"

public export
record QuantCase where
  constructor MkQuantCase
  packedWord : Bits32
  e8m0Scale  : Bits8
  microShift : Fin 4
  fp8Word    : Bits32

public export
Show QuantCase where
  show q = "Quant(w=" ++ hex32 q.packedWord ++ ", e8m0=" ++ show q.e8m0Scale
           ++ ", sh=" ++ show (finToNat q.microShift) ++ ", fp8=" ++ hex32 q.fp8Word ++ ")"

public export
record CrossTargetCase where
  constructor MkCrossTargetCase
  productCase : Product
  swiz    : SwizzleCase
  quant   : QuantCase

public export
Show CrossTargetCase where
  show c = "CrossCase(" ++ show c.productCase
           ++ " | " ++ show c.swiz ++ " | " ++ show c.quant ++ ")"

------------------------------------------------------------------------------
-- 3. Structural, Quantization, and Zero-Bank-Conflict Oracles
------------------------------------------------------------------------------

balancedBracesC : String -> Bool
balancedBracesC s = go (unpack s) 0
  where
    go : List Char -> Integer -> Bool
    go [] d = d == 0
    go ('{' :: cs) d = go cs (d + 1)
    go ('}' :: cs) d = d > 0 && go cs (d - 1)
    go (_ :: cs) d = go cs d

checkPtxStructural :
  ((o : KernelOrder) -> (c : KernelConstruction) -> ConstructedKernel c ->
   Either String (Subset (SourceGraph (kernelHardware o) UOp.ExtSym.noImports)
     (\src => ((src.input.mod = kernelModule (sourceGraph (constructKernel c)) [], src.intent.artifact = EmitKernel (constructKernel c) o), Permission src)))) ->
  Product -> (String -> String) -> Either String ()
checkPtxStructural issue c mutate = do
  let p = ProfPtx c.tier
      dt = if c.bf16 then PrecBF16F32 else PrecF16F32
      layout = if c.transposed then RhsTransposed else RhsNormal
      fp = if c.matrix then MkFpContract True True False False False else fpContractStrict
      specC = ConstructDenseProduct "fuzz_product" (FixedRows c.m) c.n c.k dt layout fp 0
      fg = constructKernel specC
      order = Grid p (if c.matrix then ReqMatrixAuto else ReqElement) fp
      ty = if c.bf16 then TBF16 else TF16
      inp = \slot,size => BufferArg slot ParamReadOnly (TLArray 1 ty) (2 * size)
      args : List LaunchArg
      args = [inp 1 (c.m*c.k), inp 2 (c.k*c.n), BufferArg 3 ParamReadWrite (TLArray 1 TF32) (4*c.m*c.n)]
  Right ck <- pure (constructClaimed specC) | Left e => Left (show e)
  Element src (bound, permit) <- issue order specC ck
  Element vk issued <- mapFst show (verifySource order fg src bound permit)
  for_ (filter (/= c.tier) allPtxTiers) $ \other => case planGpuKernel (ProfPtx other) ReqElement vk fp (snd issued) of
    Left (PlanProfileError _) => Right ()
    _ => Left "verified kernel accepted by a different profile"
  Element spec _ <- mapFst show (planGpuKernel (ProfPtx c.tier) (if c.matrix then ReqMatrixAuto else ReqElement) vk fp (snd issued))
  boundL <- mapFst show (bindLaunch spec args)
  Element image _ <- mapFst show (authorizeLaunch boundL)
  emitted <- mapFst show (emitPTX c.tier [image])
  let [binding] = emitted.bindingPlans | _ => Left "missing or extra binding"
  let src = mutate emitted.ptxSource
      dc = c.tier /= PtxSm86
      tc = c.matrix && dc
      version = case c.tier of PtxSm86 => "8.0"; PtxBlackwell Sm100a => "8.7"; PtxBlackwell Sm103a => "8.8"
      entry = ".version " ++ version ++ "\n.target " ++ targetCpuFlag (TgtGpu (ProfPtx c.tier)) ++ "\n.address_size 64\n"
      body = filter (not . isPrefixOf "//") (map trim (lines src))
      has = flip isInfixOf (fastUnlines body)
      present : List String -> Bool
      present = all has
      banned : List String -> Bool
      banned = any has
  unless (isPrefixOf entry src && has ".visible .entry fuzz_product(" && balancedBracesC src)
    (Left "invalid PTX identity, entry or braces")
  unless (binding.tier == c.tier && binding.blockDim == launchBlockDims spec.launch &&
          binding.staticSharedBytes == spec.staticBill.staticSharedBytes &&
          binding.optInDynamicSharedBytes == spec.staticBill.dynamicSharedBytes &&
          binding.tmemCols == (if tc then 64 else 0)) (Left "binding changed the admitted product")
  when (banned [".local", ".ftz", "multimem.", "cp.async.bulk.tensor"])
    (Left "unlicensed local storage, arithmetic or transfer")
  unless (tc == has "tcgen05." && tc == has "mbarrier.") (Left "profile-incompatible tensor memory")
  case (tc, c.matrix) of
    (True, _) => unless (length (filter (== "bar.sync 0;") body) >= 3 &&
             present ["mbarrier.init.", "tcgen05.alloc.", "tcgen05.relinquish_alloc_permit.",
                      "tcgen05.mma.", "tcgen05.commit.", "mbarrier.try_wait.parity.",
                      "tcgen05.ld.", "tcgen05.wait::ld.", "mbarrier.inval.", "tcgen05.dealloc."] &&
             not (has "mma.sync.")) (Left "incomplete shared tensor lifetime")
    (_, True) => unless (present ["bar.sync 0;", "cp.async.cg.", "cp.async.commit_group;", "cp.async.wait_group ",
                     "ldmatrix.sync.aligned.m8n8.x2" ++ (if c.transposed then "" else ".trans") ++ ".shared.b16",
                     "mma.sync.aligned.m16n8k16.row.col.f32." ++ (if c.bf16 then "bf16" else "f16")])
           (Left "missing warp matrix operation or copy synchronization")
    _ => unless (present ["mul.rn.f32", "add.rn.f32"] && not (banned ["mma.sync.", "fma.", "cp.async."]))
              (Left "strict arithmetic was contracted")

applyCuteSwizzle : (bBits, mBase, shiftS : Nat) -> (shiftDelta : Nat) -> Bits32 -> Bits32
applyCuteSwizzle bBits mBase shiftS shiftDelta addr =
  let effS = minus shiftS shiftDelta
      mask : Bits32 = shiftL (shiftL (the Bits32 1) (restrict 31 (cast bBits)) - 1)
                             (restrict 31 (cast (mBase + shiftS)))
  in xor addr (shiftR (addr .&. mask) (restrict 31 (cast effS)))

hasDupNat : List Nat -> Bool
hasDupNat []        = False
hasDupNat (x :: xs) = elem x xs || hasDupNat xs

-- Verify 0 bank conflicts across 32 shared-memory banks (4B per bank -> bank = (addr >> 2) & 31).
checkSwizzleOracle : (shiftDelta : Nat) -> SwizzleCase -> Either String ()
checkSwizzleOracle shiftDelta sw =
  let a = sw.sampleAddr .&. 0x3FF
      f1 = applyCuteSwizzle sw.bitsB sw.mBase sw.shiftS shiftDelta a
      f2 = applyCuteSwizzle sw.bitsB sw.mBase sw.shiftS shiftDelta f1
  in if f2 /= a then
       Left ("Swizzle involution broken for " ++ show sw ++ ": f(f(" ++ show a ++ ")) = " ++ show f2)
     else if (f1 .&. 15) /= (a .&. 15) then
       Left ("Swizzle broke 16B alignment for " ++ show sw)
     else
       -- Check 32-bank zero-conflict on Swizzle<3,4,3> (128B rows) and Swizzle<2,4,3> (64B rows)
       -- across EVERY 8-row x 16B ldmatrix column AND every 128B row / row-pair!
       let nats4 : List Nat
           nats4 = [0, 1, 2, 3]
           nats8 : List Nat
           nats8 = [0, 1, 2, 3, 4, 5, 6, 7]
           colBanks343 : Nat -> List Nat
           colBanks343 chunk =
             concatMap (\r => map (\w =>
               let raw : Bits32 = cast (r * 128 + chunk * 16 + w * 4)
                   swz = applyCuteSwizzle 3 4 3 shiftDelta raw
               in cast ((swz `shiftR` 2) .&. 31)) nats4) nats8
           colBanks243 : Nat -> List Nat
           colBanks243 chunk =
             concatMap (\r => map (\w =>
               let raw : Bits32 = cast (r * 64 + chunk * 16 + w * 4)
                   swz = applyCuteSwizzle 2 4 3 shiftDelta raw
               in cast ((swz `shiftR` 2) .&. 31)) nats4) nats8
           c343Bad = any (\c => hasDupNat (colBanks343 c)) nats8
           c243Bad = any (\c => hasDupNat (colBanks243 c)) nats4
       in if c343Bad then Left "Swizzle<3,4,3> suffered shared-memory 32-bank conflict!"
          else if c243Bad then Left "Swizzle<2,4,3> suffered shared-memory 32-bank conflict!"
          else Right ()

-- Independent bit-exact PTX ALU & IEEE FP16 (NO FTZ) dequantization reference simulators.

shr32C : Bits32 -> Nat -> Bits32
shr32C x n = shiftR x (fromMaybe FZ (natToFin n 32))

getByte8C : Bits32 -> Bits32 -> Bits32 -> Bits32
getByte8C a b sel =
  let idx = sel .&. 7
      byt = shr32C (if idx < 4 then a else b) (cast ((idx .&. 3) * 8)) .&. 0xFF
  in if (sel .&. 8) /= 0 && (byt .&. 0x80) /= 0 then 0xFF else byt

simPrmtB32C : Bits32 -> Bits32 -> Bits32 -> Bits32
simPrmtB32C a b sel =
  getByte8C a b (sel .&. 0xF) .|. shiftL (getByte8C a b (shiftR sel 4 .&. 0xF)) 8
  .|. shiftL (getByte8C a b (shiftR sel 8 .&. 0xF)) 16 .|. shiftL (getByte8C a b (shiftR sel 12 .&. 0xF)) 24

simLop3EAC : Bits32 -> Bits32 -> Bits32 -> Bits32
simLop3EAC a b c = (a .&. b) .|. c

simFp16MulPow2C : Bits16 -> Nat -> Bits16
simFp16MulPow2C x k =
  let sgn = x .&. 0x8000; exp : Nat = cast (shiftR x 10 .&. 0x1F); mant = x .&. 0x03FF
  in if exp == 0 then
       if mant == 0 then sgn
       else let (sh, mNorm) = normSub 10 0 mant
            in sgn .|. shiftL (cast {to = Bits16} (minus (S k) sh)) 10 .|. (mNorm .&. 0x03FF)
     else sgn .|. shiftL (cast {to = Bits16} (exp + k)) 10 .|. mant
  where
    normSub : Nat -> Nat -> Bits16 -> (Nat, Bits16)
    normSub Z     s m = (s, m)
    normSub (S d) s m = if (m .&. 0x0400) /= 0 then (s, m) else normSub d (S s) (shiftL m 1)

simMulF16x2Pow2C : Bits32 -> Nat -> Bits32
simMulF16x2Pow2C p k =
  cast {to = Bits32} (simFp16MulPow2C (cast (p .&. 0xFFFF)) k)
  .|. shiftL (cast {to = Bits32} (simFp16MulPow2C (cast (shiftR p 16)) k)) 16

e2m1SpecFp16C : Bits8 -> Bits16
e2m1SpecFp16C b =
  (if (b .&. 8) /= 0 then 0x8000 else 0x0000) .|. (case b .&. 7 of
    0 => 0x0000; 1 => 0x3800; 2 => 0x3C00; 3 => 0x3E00
    4 => 0x4000; 5 => 0x4200; 6 => 0x4400; _ => 0x4600)

simMxf4ShiftWordC : Bits32 -> Vect 4 Bits32
simMxf4ShiftWordC q =
  [ simMulF16x2Pow2C (simLop3EAC (shiftL q 12) 0x80008000 (shiftL q 9 .&. 0x0E000E00)) 14
  , simMulF16x2Pow2C (simLop3EAC (shiftL q 8)  0x80008000 (shiftL q 5 .&. 0x0E000E00)) 14
  , simMulF16x2Pow2C (simLop3EAC (shiftL q 4)  0x80008000 (shiftL q 1 .&. 0x0E000E00)) 14
  , simMulF16x2Pow2C (simLop3EAC q             0x80008000 (shiftR q 3 .&. 0x0E000E00)) 14 ]

simMxf4PrmtLutWordC : Bits32 -> Vect 4 Bits32
simMxf4PrmtLutWordC q =
  let mag = q .&. 0x77777777
      hi0 = simPrmtB32C e2m1Fp16Lut0 e2m1Fp16Lut1 mag
      hi1 = simPrmtB32C e2m1Fp16Lut0 e2m1Fp16Lut1 (shiftR mag 16)
  in [ simLop3EAC (shiftL q 12) 0x80008000 (simPrmtB32C hi0 hi1 0x4000 .&. 0x7F007F00)
     , simLop3EAC (shiftL q 8)  0x80008000 (simPrmtB32C hi0 hi1 0x5010 .&. 0x7F007F00)
     , simLop3EAC (shiftL q 4)  0x80008000 (simPrmtB32C hi0 hi1 0x6020 .&. 0x7F007F00)
     , simLop3EAC q             0x80008000 (simPrmtB32C hi0 hi1 0x7030 .&. 0x7F007F00) ]

specMxf4WordC : Bits32 -> Vect 4 Bits32
specMxf4WordC q =
  let pair : Nat -> Nat -> Bits32
      pair i j = cast (e2m1SpecFp16C (cast (shr32C q (i * 4) .&. 0xF)))
                 .|. shiftL (cast {to = Bits32} (e2m1SpecFp16C (cast (shr32C q (j * 4) .&. 0xF)))) 16
  in [pair 0 4, pair 1 5, pair 2 6, pair 3 7]

e4m3SpecFp16C : Bits8 -> Bits16
e4m3SpecFp16C b =
  let sgn : Bits16 = if (b .&. 0x80) /= 0 then 0x8000 else 0x0000
      e : Nat = cast (shiftR b 3 .&. 0x0F); m : Bits16 = cast (b .&. 0x07)
  in if e == 0 then
       if m == 0 then sgn else if m == 1 then sgn .|. shiftL 6 10
       else if m < 4 then sgn .|. shiftL 7 10 .|. shiftL (m .&. 1) 9
       else sgn .|. shiftL 8 10 .|. shiftL (m .&. 3) 8
     else sgn .|. shiftL (cast (e + 8)) 10 .|. shiftL m 7

simE4M3WordC : Bits32 -> Vect 2 Bits32
simE4M3WordC w =
  let step = \sel => let t = simPrmtB32C w 0 sel
                     in simMulF16x2Pow2C (simLop3EAC t 0x80008000 (shiftR (t .&. 0x7F007F00) 1)) 8
  in [step 0x1404, step 0x3424]

-- E2M1 packing into E4M3FN applies a 2^-6 bias. Recover each signed
-- value through the independent FP16 decoder at its adjusted scale.
unpackScaled : Bits32 -> (Bits32,Bits32)
unpackScaled w =
  (shiftL (w .&. 0x08080808) 4 .|. shiftL (w .&. 0x07070707) 2,
   (w .&. 0x80808080) .|. shiftR (w .&. 0x70707070) 2)

checkQuantOracle : (scaleDrift : Nat) -> QuantCase -> Either String ()
checkQuantOracle scaleDrift q =
  let w = q.packedWord
      shOut  = simMxf4ShiftWordC w
      lutOut = simMxf4PrmtLutWordC w
      spOut  = specMxf4WordC w
      (evW, odW) = unpackScaled w
      all8Ok = all (nibOk w evW odW) (the (List Nat) [0, 1, 2, 3, 4, 5, 6, 7])
      fp8Safe : Bits32
      fp8Safe =
        let b0 = if (q.fp8Word .&. 0x7F) == 0x7F then 0x7E else (q.fp8Word .&. 0xFF)
            b1 = if ((shiftR q.fp8Word 8) .&. 0x7F) == 0x7F then 0x7E else ((shiftR q.fp8Word 8) .&. 0xFF)
            b2 = if ((shiftR q.fp8Word 16) .&. 0x7F) == 0x7F then 0x7E else ((shiftR q.fp8Word 16) .&. 0xFF)
            b3 = if ((shiftR q.fp8Word 24) .&. 0x7F) == 0x7F then 0x7E else ((shiftR q.fp8Word 24) .&. 0xFF)
        in b0 .|. shiftL b1 8 .|. shiftL b2 16 .|. shiftL b3 24
      e4Vec = simE4M3WordC fp8Safe
      e4Lo  = index 0 e4Vec
      e4Hi  = index 1 e4Vec
      e4Ok = (e4Lo .&. 0xFFFF) == cast (e4m3SpecFp16C (cast (fp8Safe .&. 0xFF)))
          && (shiftR e4Lo 16)  == cast (e4m3SpecFp16C (cast ((shiftR fp8Safe 8) .&. 0xFF)))
          && (e4Hi .&. 0xFFFF) == cast (e4m3SpecFp16C (cast ((shiftR fp8Safe 16) .&. 0xFF)))
          && (shiftR e4Hi 16)  == cast (e4m3SpecFp16C (cast ((shiftR fp8Safe 24) .&. 0xFF)))
  in case agree exactShow (MkSides ("ptx-mxf4-shift", shOut) ("ptx-mxf4-lut", lutOut) [("ocp-e2m1-spec", spOut)]) of
       Left dis => Left ("MXFP4 unpack disagreement: " ++ show dis)
       Right () =>
         if not all8Ok then Left ("E2M1->E4M3FN / E8M0 scale / Int8 microscale mismatch for " ++ show q)
         else if not e4Ok then Left ("FP8 E4M3FN dequant mismatch for " ++ hex32 fp8Safe)
         else Right ()
  where
    nibOk : Bits32 -> Bits32 -> Bits32 -> Nat -> Bool
    nibOk w evW odW idx =
      let nib4 : Bits8 = cast ((shiftR w (restrict 31 (cast (idx * 4)))) .&. 0xF)
          isOdd = mod idx 2 == 1
          byteSlot = div idx 2
          reduced : Bits8 = cast (shr32C (if isOdd then odW else evW) (byteSlot * 8) .&. 0xFF)
          adjusted : Nat = cast q.e8m0Scale + minus 6 scaleDrift
          multiplier : Integer = cast (shiftL (the Bits32 1) (restrict 31 (cast (minus adjusted (cast q.e8m0Scale)))))
      in case natToFin (cast nib4) 16 of
           Nothing => False
           Just fn =>
             let fp16Lut = unpackE2M1ViaLutFP16 fn
                 expected = e2m1ValX2p24 fn
                 micro = e2m1TwiceMag fn * shiftPow2 q.microShift
                 decoded = case decodeFP16x2p24 (e4m3SpecFp16C reduced) of
                   Nothing => False
                   Just sm => sm.neg == expected.neg && sm.mag * multiplier == expected.mag
             in adjusted < 255 && decoded && fp16Lut == e2m1SpecFp16C nib4 && micro <= 96 && micro < 127

situationsOf : CrossTargetCase -> List (Situation CrossFeat)
situationsOf c =
  let q = c.productCase
      arch = case q.tier of PtxSm86 => CfSm86; PtxBlackwell Sm100a => CfSm100a; PtxBlackwell Sm103a => CfSm103a
      engine = if q.matrix then (if q.tier /= PtxSm86 then CfTensor else CfWarp) else CfStrict
      base = [arch,engine,CfQuantMxfp4E8m0,CfQuantFp8E4m3,CfQuantInt8Micro,CfSwizzleBankFree] ++
             (if q.transposed then [CfTransposed] else []) ++ (if q.bf16 then [CfBF16] else [])
  in map Single base ++ [Pair arch engine, Pair arch CfSwizzleBankFree]

public export
ConstructedIssuer : Type
ConstructedIssuer = (o : KernelOrder) -> (c : KernelConstruction) -> ConstructedKernel c ->
  Either String (Subset (SourceGraph (kernelHardware o) UOp.ExtSym.noImports)
    (\src => ((src.input.mod = kernelModule (sourceGraph (constructKernel c)) [], src.intent.artifact = EmitKernel (constructKernel c) o), Permission src)))

checkCrossCase :
  ConstructedIssuer -> (String -> String) -> (shiftDelta : Nat) -> (scaleDrift : Nat) ->
  CrossTargetCase -> Either String (List (Situation CrossFeat))
checkCrossCase issue mutPtx shiftDelta scaleDrift c = do
  checkPtxStructural issue c.productCase mutPtx
  checkSwizzleOracle shiftDelta c.swiz
  checkQuantOracle scaleDrift c.quant
  Right (situationsOf c)

------------------------------------------------------------------------------
-- 4. Swarm Generator & Planted Kill Mutators
------------------------------------------------------------------------------

pickVc : {k : Nat} -> Vect (S k) a -> Gen a
pickVc xs = map (\i => index i xs) (genFin (S k))

genCrossCase : Gen CrossTargetCase
genCrossCase = do
  sw <- genSwarm {f = CrossFeat}
  arch <- swarmChoice sw [CfSm86,CfSm103a,CfSm100a]
  let tier = case arch of CfSm86 => PtxSm86; CfSm103a => PtxBlackwell Sm103a; _ => PtxBlackwell Sm100a
  matrix <- genBool
  tr <- genBool
  bf <- genBool
  m <- pickVc [64,65,128,129]
  n <- pickVc [64,72,128]
  k <- pickVc [32,48,64]
  let product = ProductOf tier matrix tr bf m n k
  (bBits, mBase, shiftS) <- pickVc (the (Vect 10 (Nat, Nat, Nat))
    [ (1, 4, 1), (1, 4, 2), (1, 4, 3), (2, 4, 2), (2, 4, 3)
    , (2, 4, 4), (2, 5, 3), (3, 4, 3), (3, 4, 4), (3, 5, 3) ])
  rowB   <- pickVc (the (Vect 2 Nat) [64, 128])
  addr   <- map cast (chooseRange (mkRange 0 1023))
  pw     <- map cast pickBits64
  sc     <- map cast (chooseRange (mkRange 0 248))
  msh    <- genFin 4
  fw     <- map cast pickBits64
  pure (MkCrossTargetCase product (MkSwizzleCase bBits mBase shiftS rowB addr) (MkQuantCase pw sc msh fw))

replaceFirstP : String -> String -> String -> String
replaceFirstP needle repl hay = pack (go (unpack needle) (unpack hay))
  where
    starts : List Char -> List Char -> Maybe (List Char)
    starts [] ys = Just ys
    starts _  [] = Nothing
    starts (a :: as) (b :: bs) = if a == b then starts as bs else Nothing

    go : List Char -> List Char -> List Char
    go _ [] = []
    go n (c :: cs) = case starts n (c :: cs) of
      Just rest => unpack repl ++ rest
      Nothing   => c :: go n cs

mutPtxSpill : String -> String
mutPtxSpill = replaceFirstP "{\n" "{\n  .local .align 4 .b8 __spill[16];\n"

mutPtxDropBarrier : String -> String
mutPtxDropBarrier = replaceFirstP "bar.sync 0;" ""

mutPtxProfile : String -> String
mutPtxProfile = replaceFirstP ".target sm_" ".target sm_9"

mutPtxDialect : String -> String
mutPtxDialect = replaceFirstP ".version 8.7" ".version 8.8"

mutPtxRelease : String -> String
mutPtxRelease = replaceFirstP "tcgen05.dealloc." "tcgen05.alloc."

export
crossTargetProperty : ConstructedIssuer -> NamedProperty
crossTargetProperty issue =
  let kills : List (Kill CrossTargetCase)
      kills =
        [ MkKill "wrong-xor-swizzle-shift"
            "off-by-1 XOR shift breaks CuTe Swizzle involution and causes 32-bank conflicts"
            (\c => map (\_ => ()) (checkCrossCase issue id 1 0 c))
        , MkKill "ptx-local-stack-spill"
            "injected .local declaration violates the storage contract"
            (\c => map (\_ => ()) (checkCrossCase issue mutPtxSpill 0 0 c))
        , MkKill "missed-ptx-barrier"
            "dropped CTA barrier breaks PTX synchronization contract"
            (\c => map (\_ => ()) (checkCrossCase issue mutPtxDropBarrier 0 0 c))
        , MkKill "wrong-target" "emitted target disagrees with the selected plan"
            (\c => map (\_ => ()) (checkCrossCase issue mutPtxProfile 0 0 c))
        , MkKill "wrong-dialect" "one Blackwell target emitted in the dialect of the other"
            (\c => map (\_ => ()) (checkCrossCase issue mutPtxDialect 0 0 c))
        , MkKill "unreleased-tmem" "completed MMA failed to release its columns"
            (\c => map (\_ => ()) (checkCrossCase issue mutPtxRelease 0 0 c))
        , MkKill "quant-e8m0-scale-drift"
            "off-by-1 E8M0 scale fold violates exact E2M1->E4M3FN roundtrip"
            (\c => map (\_ => ()) (checkCrossCase issue id 0 1 c))
        ]
  in named "gpu-ptx-quant-swizzle" $ explore (MkExploreSpec
       (Plain genCrossCase)
       (map Single (allFiniteList CrossFeat))
       (checkCrossCase issue id 0 0)
       show
       []
       kills
       (MkBudget 80 60 Nothing (Bounded 200)))
