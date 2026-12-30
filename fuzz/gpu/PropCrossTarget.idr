-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Check emitted PTX across sm_86, sm_100a, sm_103a, shared-memory swizzles,
||| and exact quantization arithmetic independently of hardware.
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
import TensorGraphs
import Test.Search
import UOp.Arena
import UOp.Emit.PTX
import UOp.Emit.GpuCommon
import UOp.ExtSym
import UOp.Op
import UOp.Schedule.Apply
import UOp.Schedule.Contraction
import UOp.Schedule.Legality
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types

%default total

data CrossTag : Type where

CrossFeat : Type
CrossFeat = Tag CrossTag 12

Show (Tag CrossTag 12) where
  show (MkTag i) = index i
    [ "sm86", "sm103a", "sm100a", "strict", "warp-mma", "tensor-memory"
    , "transposed", "bf16", "mxfp4-e8m0", "fp8-e4m3", "int8-micro", "swizzle" ]

cfSm86, cfSm103a, cfSm100a, cfStrict, cfWarp, cfTensor,
  cfTransposed, cfBF16, cfQuantMxfp4, cfQuantFp8, cfQuantInt8, cfSwizzle : CrossFeat
cfSm86 = MkTag 0; cfSm103a = MkTag 1; cfSm100a = MkTag 2; cfStrict = MkTag 3
cfWarp = MkTag 4; cfTensor = MkTag 5; cfTransposed = MkTag 6; cfBF16 = MkTag 7
cfQuantMxfp4 = MkTag 8; cfQuantFp8 = MkTag 9; cfQuantInt8 = MkTag 10; cfSwizzle = MkTag 11

record Product where
  constructor ProductOf
  tier : PtxTier
  matrix, transposed, bf16 : Bool
  m, n, k : Nat

Show Product where
  show c = targetCpuFlag (TgtGpu (ProfPtx c.tier)) ++ (if c.matrix then " matrix" else " strict")
        ++ (if c.transposed then " NT" else " NN") ++ (if c.bf16 then " bf16 " else " f16 ")
        ++ show c.m ++ "x" ++ show c.n ++ "x" ++ show c.k

public export record SwizzleCase where constructor MkSwizzleCase; bitsB, mBase, shiftS, rowStride : Nat; sampleAddr : Bits32
public export Show SwizzleCase where
  show s = "Swizzle<" ++ show s.bitsB ++ "," ++ show s.mBase ++ "," ++ show s.shiftS ++ ">(rowB=" ++ show s.rowStride ++ ", addr=" ++ show s.sampleAddr ++ ")"

public export record QuantCase where constructor MkQuantCase; packedWord : Bits32; e8m0Scale : Bits8; microShift : Fin 4; fp8Word : Bits32
public export Show QuantCase where
  show q = "Quant(w=" ++ hex32 q.packedWord ++ ", e8m0=" ++ show q.e8m0Scale ++ ", sh=" ++ show (finToNat q.microShift) ++ ", fp8=" ++ hex32 q.fp8Word ++ ")"

public export record CrossTargetCase where constructor MkCrossTargetCase; productCase : Product; swiz : SwizzleCase; quant : QuantCase
public export Show CrossTargetCase where
  show c = "CrossCase(" ++ show c.productCase ++ " | " ++ show c.swiz ++ " | " ++ show c.quant ++ ")"

balancedBracesC : String -> Bool
balancedBracesC s = go (unpack s) 0
  where
    go : List Char -> Integer -> Bool
    go [] d = d == 0
    go ('{' :: cs) d = go cs (d + 1)
    go ('}' :: cs) d = d > 0 && go cs (d - 1)
    go (_ :: cs) d = go cs d

checkPtxStructural : ConstructedIssuer -> Product -> (String -> String) -> Either String ()
checkPtxStructural issue c mutate = do
  let p = ProfPtx c.tier
      dt = if c.bf16 then PrecBF16F32 else PrecF16F32
      layout = if c.transposed then RhsTransposed else RhsNormal
      fp = if c.matrix then MkFpContract True True False False False else fpContractStrict
      specC = ConstructDenseProduct "fuzz_product" (FixedRows c.m) c.n c.k dt layout fp 0
      fg = constructKernel specC
      ty = if c.bf16 then TBF16 else TF16
      inp = \slot, size => BufferArg slot ParamReadOnly (TLArray 1 ty) (2 * size)
      args = [inp 1 (c.m * c.k), inp 2 (c.k * c.n), BufferArg 3 ParamReadWrite (TLArray 1 TF32) (4 * c.m * c.n)]
  req <- if c.matrix then do
           Just (Right (d, _, _, _)) <- pure (productClaim fg) | _ => Left "missing matrix descriptor"
           let tile = case c.tier of
                 PtxSm86 => MkContractionSchedule 64 64 32 2 2 128 1 True True 0 2 True False 0 1 1 TileAmpereMma 0
                 PtxBlackwell _ => MkContractionSchedule 128 64 16 2 2 128 1 True True 0 1 False False 64 1 1 TileBlackwellTcgen05 0
           Right (ReqMatrixFixed (withExactSharedBytes p d tile))
         else Right ReqElement
  let order = Grid p req fp
  Right ck <- pure (constructClaimed specC) | Left e => Left (show e)
  Element src (bound, permit) <- issue order specC ck
  Element vk issued <- mapFst show (verifySource order fg src bound permit)
  for_ (filter (/= c.tier) allPtxTiers) $ \other =>
    when (gpuProfileTarget p == gpuProfileTarget (ProfPtx other)) (Left "aliased PTX profile target")
  Element spec _ <- mapFst show (planGpuKernel (ProfPtx c.tier) req vk fp (snd issued))
  boundL <- mapFst show (bindLaunch spec args)
  Element image _ <- mapFst show (authorizeLaunch boundL)
  emitted <- mapFst show (emitPTX c.tier [image])
  let [binding] = emitted.bindingPlans | _ => Left "missing or extra binding"
      src = mutate emitted.ptxSource
      tc = c.matrix && c.tier /= PtxSm86
      version = case c.tier of PtxSm86 => "8.0"; PtxBlackwell Sm100a => "8.7"; PtxBlackwell Sm103a => "8.8"
      entry = ".version " ++ version ++ "\n.target " ++ targetCpuFlag (TgtGpu (ProfPtx c.tier)) ++ "\n.address_size 64\n"
      body = filter (not . isPrefixOf "//") (map trim (lines src))
      has = flip isInfixOf (fastUnlines body)
  unless (isPrefixOf entry src && has ".visible .entry fuzz_product(" && balancedBracesC src)
    (Left "invalid PTX identity, entry or braces")
  unless (binding.tier == c.tier && binding.blockDim == launchBlockDims spec.launch &&
          binding.staticSharedBytes == spec.staticBill.staticSharedBytes &&
          binding.optInDynamicSharedBytes == spec.staticBill.dynamicSharedBytes &&
          binding.tmemCols == (if tc then 64 else 0)) (Left "binding changed the admitted product")
  when (any has [".local", ".ftz", "multimem.", "cp.async.bulk.tensor"])
    (Left "unlicensed local storage, arithmetic or transfer")
  unless (tc == has "tcgen05." && tc == has "mbarrier.") (Left "profile-incompatible tensor memory")
  case (tc, c.matrix) of
    (True, _) => unless (length (filter (== "bar.sync 0;") body) >= 3 &&
             all has ["mbarrier.init.", "tcgen05.alloc.", "tcgen05.relinquish_alloc_permit.",
                      "tcgen05.mma.", "tcgen05.commit.", "mbarrier.try_wait.parity.",
                      "tcgen05.ld.", "tcgen05.wait::ld.", "mbarrier.inval.", "tcgen05.dealloc."] &&
             not (has "mma.sync.")) (Left "incomplete shared tensor lifetime")
    (_, True) => unless (all has ["bar.sync 0;", "cp.async.cg.", "cp.async.commit_group;", "cp.async.wait_group ",
                     "ldmatrix.sync.aligned.m8n8.x2" ++ (if c.transposed then "" else ".trans") ++ ".shared.b16",
                     "mma.sync.aligned.m16n8k16.row.col.f32." ++ (if c.bf16 then "bf16" else "f16")])
           (Left "missing warp matrix operation or copy synchronization")
    _ => unless (all has ["mul.rn.f32", "add.rn.f32"] && not (any has ["mma.sync.", "fma.", "cp.async."]))
              (Left "strict arithmetic was contracted")

applyCuteSwizzle : (bBits, mBase, shiftS, shiftDelta : Nat) -> Bits32 -> Bits32
applyCuteSwizzle bBits mBase shiftS shiftDelta addr =
  let effS = minus shiftS shiftDelta
      mask : Bits32 = shiftL (shiftL 1 (restrict 31 (cast bBits)) - 1) (restrict 31 (cast (mBase + shiftS)))
  in xor addr (shiftR (addr .&. mask) (restrict 31 (cast effS)))

hasDupNat : List Nat -> Bool
hasDupNat [] = False
hasDupNat (x :: xs) = elem x xs || hasDupNat xs

checkSwizzleOracle : Nat -> SwizzleCase -> Either String ()
checkSwizzleOracle shiftDelta sw =
  let a = sw.sampleAddr .&. 0x3FF
      f1 = applyCuteSwizzle sw.bitsB sw.mBase sw.shiftS shiftDelta a
      f2 = applyCuteSwizzle sw.bitsB sw.mBase sw.shiftS shiftDelta f1
      colBanks : Nat -> Nat -> Nat -> Nat -> List Nat
      colBanks b m s rowB chunk =
        concatMap (\r => map (\w =>
          cast ((applyCuteSwizzle b m s shiftDelta (cast (r * rowB + chunk * 16 + w * 4)) `shiftR` 2) .&. 31))
          [0, 1, 2, 3]) [0 .. 7]
  in if f2 /= a then Left ("Swizzle involution broken for " ++ show sw)
     else if (f1 .&. 15) /= (a .&. 15) then Left ("Swizzle broke 16B alignment for " ++ show sw)
     else if any (hasDupNat . colBanks 3 4 3 128) [0 .. 7] then Left "Swizzle<3,4,3> bank conflict"
     else if any (hasDupNat . colBanks 2 4 3 64) [0 .. 3] then Left "Swizzle<2,4,3> bank conflict"
     else Right ()

-- Inlined minimal OCP MXFP4 / FP16 helpers (formerly from retired UOp.Proof.Quant).
e2m1Fp16Lut0, e2m1Fp16Lut1 : Bits32
e2m1Fp16Lut0 = 0x3E3C3800
e2m1Fp16Lut1 = 0x46444240

record SignedMag where
  constructor MkSignedMag
  neg : Bool
  mag : Integer

e2m1TwiceMag : Fin 16 -> Nat
e2m1TwiceMag n = index n [0, 1, 2, 3, 4, 6, 8, 12, 0, 1, 2, 3, 4, 6, 8, 12]

shiftPow2 : Fin 4 -> Nat
shiftPow2 s = index s [1, 2, 4, 8]

unpackE2M1ViaLutFP16 : Fin 16 -> Bits16
unpackE2M1ViaLutFP16 n =
  let b : Bits8 = cast (finToNat n)
      word = if (b .&. 7) < 4 then e2m1Fp16Lut0 else e2m1Fp16Lut1
      sh : Fin 32 = case b .&. 3 of 0 => 0; 1 => 8; 2 => 16; _ => 24
      hiByte : Bits8 = cast ((word `shiftR` sh) .&. 0xFF) .|. ((b .&. 8) `shiftL` 4)
  in cast {to = Bits16} hiByte `shiftL` 8

e2m1ValX2p24 : Fin 16 -> SignedMag
e2m1ValX2p24 n = MkSignedMag (finToNat n >= 8) (cast (e2m1TwiceMag n) * 8388608)

decodeFP16x2p24 : Bits16 -> Maybe SignedMag
decodeFP16x2p24 h =
  let s = (h .&. 0x8000) /= 0
      e : Nat = cast ((h `shiftR` 10) .&. 0x1F)
      m : Integer = cast (h .&. 0x03FF)
  in if e == 31 then Nothing
     else Just (MkSignedMag s (case e of Z => m; S e' => (1024 + m) * cast (shiftL (the Bits64 1) (restrict 63 (cast e')))))

shr32C : Bits32 -> Nat -> Bits32
shr32C x n = shiftR x (fromMaybe FZ (natToFin n 32))

simPrmtB32C : Bits32 -> Bits32 -> Bits32 -> Bits32
simPrmtB32C a b sel =
  let byte : Bits32 -> Bits32
      byte s = let idx = s .&. 7
                   byt = shr32C (if idx < 4 then a else b) (cast ((idx .&. 3) * 8)) .&. 0xFF
               in if (s .&. 8) /= 0 && (byt .&. 0x80) /= 0 then 0xFF else byt
  in byte (sel .&. 0xF) .|. shiftL (byte (shiftR sel 4 .&. 0xF)) 8
     .|. shiftL (byte (shiftR sel 8 .&. 0xF)) 16 .|. shiftL (byte (shiftR sel 12 .&. 0xF)) 24

simMulF16x2Pow2C : Bits32 -> Nat -> Bits32
simMulF16x2Pow2C p k =
  let mul16 : Bits16 -> Bits16
      mul16 x =
        let sgn = x .&. 0x8000; exp : Nat = cast (shiftR x 10 .&. 0x1F); mant = x .&. 0x03FF
        in if exp == 0 then
             if mant == 0 then sgn
             else let (sh, mNorm) = normSub 10 0 mant
                  in sgn .|. shiftL (cast {to = Bits16} (minus (S k) sh)) 10 .|. (mNorm .&. 0x03FF)
           else sgn .|. shiftL (cast {to = Bits16} (exp + k)) 10 .|. mant
  in cast {to = Bits32} (mul16 (cast (p .&. 0xFFFF))) .|. shiftL (cast {to = Bits32} (mul16 (cast (shiftR p 16)))) 16
  where
    normSub : Nat -> Nat -> Bits16 -> (Nat, Bits16)
    normSub Z     s m = (s, m)
    normSub (S d) s m = if (m .&. 0x0400) /= 0 then (s, m) else normSub d (S s) (shiftL m 1)

e2m1SpecFp16C : Bits8 -> Bits16
e2m1SpecFp16C b =
  (if (b .&. 8) /= 0 then 0x8000 else 0x0000) .|. (case b .&. 7 of
    0 => 0x0000; 1 => 0x3800; 2 => 0x3C00; 3 => 0x3E00
    4 => 0x4000; 5 => 0x4200; 6 => 0x4400; _ => 0x4600)

e4m3SpecFp16C : Bits8 -> Bits16
e4m3SpecFp16C b =
  let sgn : Bits16 = if (b .&. 0x80) /= 0 then 0x8000 else 0x0000
      e : Nat = cast (shiftR b 3 .&. 0x0F); m : Bits16 = cast (b .&. 0x07)
  in if e == 0 then
       if m == 0 then sgn else if m == 1 then sgn .|. shiftL 6 10
       else if m < 4 then sgn .|. shiftL 7 10 .|. shiftL (m .&. 1) 9
       else sgn .|. shiftL 8 10 .|. shiftL (m .&. 3) 8
     else sgn .|. shiftL (cast (e + 8)) 10 .|. shiftL m 7

checkQuantOracle : Nat -> QuantCase -> Either String ()
checkQuantOracle scaleDrift q =
  let w = q.packedWord
      lop3 = \a, b, c => (a .&. b) .|. c
      shOut : Vect 4 Bits32
      shOut = map (\sh => let s = shiftL w sh in simMulF16x2Pow2C (lop3 s 0x80008000 (shiftR s 3 .&. 0x0E000E00)) 14)
                (the (Vect 4 (Fin 32)) [12, 8, 4, 0])
      mag = w .&. 0x77777777
      hi0 = simPrmtB32C e2m1Fp16Lut0 e2m1Fp16Lut1 mag
      hi1 = simPrmtB32C e2m1Fp16Lut0 e2m1Fp16Lut1 (shiftR mag 16)
      lutOut : Vect 4 Bits32
      lutOut = zipWith (\sh, sel => lop3 (shiftL w sh) 0x80008000 (simPrmtB32C hi0 hi1 sel .&. 0x7F007F00))
                 (the (Vect 4 (Fin 32)) [12, 8, 4, 0]) (the (Vect 4 Bits32) [0x4000, 0x5010, 0x6020, 0x7030])
      pair = \i, j => cast (e2m1SpecFp16C (cast (shr32C w (i * 4) .&. 0xF)))
                      .|. shiftL (cast {to = Bits32} (e2m1SpecFp16C (cast (shr32C w (j * 4) .&. 0xF)))) 16
      spOut : Vect 4 Bits32
      spOut = map (\i => pair i (i + 4)) [0, 1, 2, 3]
      evW = shiftL (w .&. 0x08080808) 4 .|. shiftL (w .&. 0x07070707) 2
      odW = (w .&. 0x80808080) .|. shiftR (w .&. 0x70707070) 2
      safeByte = \sh => let b = shiftR q.fp8Word sh .&. 0xFF in shiftL (if (b .&. 0x7F) == 0x7F then 0x7E else b) sh
      fp8Safe = safeByte 0 .|. safeByte 8 .|. safeByte 16 .|. safeByte 24
      e4Step = \sel => let t = simPrmtB32C fp8Safe 0 sel
                       in simMulF16x2Pow2C (lop3 t 0x80008000 (shiftR (t .&. 0x7F007F00) 1)) 8
      e4Lo = e4Step 0x1404; e4Hi = e4Step 0x3424
      e4Ok = all (\(val, sh) => val == cast (e4m3SpecFp16C (cast (shiftR fp8Safe sh .&. 0xFF))))
               (the (List (Bits32, Fin 32)) [(e4Lo .&. 0xFFFF, 0), (shiftR e4Lo 16, 8), (e4Hi .&. 0xFFFF, 16), (shiftR e4Hi 16, 24)])
  in case agree exactShow (MkSides ("ptx-mxf4-shift", shOut) ("ptx-mxf4-lut", lutOut) [("ocp-e2m1-spec", spOut)]) of
       Left dis => Left ("MXFP4 unpack disagreement: " ++ show dis)
       Right () =>
         if not (all (nibOk evW odW) [0 .. 7]) then Left ("E2M1/E8M0/microscale mismatch for " ++ show q)
         else if not e4Ok then Left ("FP8 E4M3FN dequant mismatch for " ++ hex32 fp8Safe)
         else Right ()
  where
    nibOk : Bits32 -> Bits32 -> Nat -> Bool
    nibOk evW odW idx =
      let nib4 : Bits8 = cast ((shiftR q.packedWord (restrict 31 (cast (idx * 4)))) .&. 0xF)
          reduced : Bits8 = cast (shr32C (if mod idx 2 == 1 then odW else evW) (div idx 2 * 8) .&. 0xFF)
          adjusted = cast q.e8m0Scale + minus 6 scaleDrift
          multiplier : Integer = cast (shiftL (the Bits32 1) (restrict 31 (cast (minus adjusted (cast q.e8m0Scale)))))
      in case natToFin (cast nib4) 16 of
           Nothing => False
           Just fn =>
             let expected = e2m1ValX2p24 fn
                 micro = e2m1TwiceMag fn * shiftPow2 q.microShift
                 decoded = maybe False (\sm => sm.neg == expected.neg && sm.mag * multiplier == expected.mag)
                             (decodeFP16x2p24 (e4m3SpecFp16C reduced))
             in adjusted < 255 && decoded && unpackE2M1ViaLutFP16 fn == e2m1SpecFp16C nib4 && micro <= 96 && micro < 127

situationsOf : CrossTargetCase -> List (Situation CrossFeat)
situationsOf c =
  let q = c.productCase
      arch = case q.tier of PtxSm86 => cfSm86; PtxBlackwell Sm100a => cfSm100a; PtxBlackwell Sm103a => cfSm103a
      engine = if q.matrix then (if q.tier /= PtxSm86 then cfTensor else cfWarp) else cfStrict
      base = [arch, engine, cfQuantMxfp4, cfQuantFp8, cfQuantInt8, cfSwizzle] ++
             (if q.transposed then [cfTransposed] else []) ++ (if q.bf16 then [cfBF16] else [])
  in map Single base ++ [Pair arch engine, Pair arch cfSwizzle]

public export
ConstructedIssuer : Type
ConstructedIssuer = (o : KernelOrder) -> (c : KernelConstruction) -> ConstructedKernel c ->
  Either String (AuthorizedKernel o c)

checkCrossCase : ConstructedIssuer -> (String -> String) -> Nat -> Nat -> CrossTargetCase -> Either String (List (Situation CrossFeat))
checkCrossCase issue mutPtx shiftDelta scaleDrift c = do
  checkPtxStructural issue c.productCase mutPtx
  checkSwizzleOracle shiftDelta c.swiz
  checkQuantOracle scaleDrift c.quant
  Right (situationsOf c)

genCrossCase : Gen CrossTargetCase
genCrossCase = do
  sw <- genSwarm {f = CrossFeat}
  arch <- swarmChoice sw [cfSm86, cfSm103a, cfSm100a]
  let tier = if arch == cfSm86 then PtxSm86 else if arch == cfSm103a then PtxBlackwell Sm103a else PtxBlackwell Sm100a
  (bBits, mBase, shiftS) <- pickV (the (Vect 10 (Nat, Nat, Nat))
    [ (1, 4, 1), (1, 4, 2), (1, 4, 3), (2, 4, 2), (2, 4, 3)
    , (2, 4, 4), (2, 5, 3), (3, 4, 3), (3, 4, 4), (3, 5, 3) ])
  product <- [| ProductOf (pure tier) genBool genBool genBool (pickV [64, 65, 128, 129]) (pickV [64, 72, 128]) (pickV [32, 48, 64]) |]
  swiz <- [| MkSwizzleCase (pure bBits) (pure mBase) (pure shiftS) (pickV [64, 128]) (map cast (chooseRange (mkRange 0 1023))) |]
  quant <- [| MkQuantCase (map cast pickBits64) (map cast (chooseRange (mkRange 0 248))) (genFin 4) (map cast pickBits64) |]
  pure (MkCrossTargetCase product swiz quant)

export
crossTargetProperty : ConstructedIssuer -> NamedProperty
crossTargetProperty issue =
  let killCase = \nm, why, mut, sd, sc => MkKill nm why (\c => map (const ()) (checkCrossCase issue mut sd sc c))
      kills =
        [ killCase "wrong-xor-swizzle-shift" "off-by-1 XOR shift breaks CuTe Swizzle involution and causes 32-bank conflicts" id 1 0
        , killCase "ptx-local-stack-spill" "injected .local declaration violates the storage contract"
            (replaceFirstSub "{\n" "{\n  .local .align 4 .b8 __spill[16];\n") 0 0
        , killCase "missed-ptx-barrier" "dropped CTA barrier breaks PTX synchronization contract"
            (replaceFirstSub "bar.sync 0;" "") 0 0
        , killCase "wrong-target" "emitted target disagrees with the selected plan"
            (replaceFirstSub ".target sm_" ".target sm_9") 0 0
        , killCase "wrong-dialect" "one Blackwell target emitted in the dialect of the other"
            (replaceFirstSub ".version 8.7" ".version 8.8") 0 0
        , killCase "unreleased-tmem" "completed MMA failed to release its columns"
            (replaceFirstSub "tcgen05.dealloc." "tcgen05.alloc.") 0 0
        , killCase "quant-e8m0-scale-drift" "off-by-1 E8M0 scale fold violates exact E2M1->E4M3FN roundtrip" id 0 1
        ]
  in named "gpu-ptx-quant-swizzle" $ explore $ MkExploreSpec
       (Plain genCrossCase) (map Single (allFiniteList CrossFeat)) (checkCrossCase issue id 0 0) show [] kills
       (MkBudget 80 60 Nothing (Bounded 200))
