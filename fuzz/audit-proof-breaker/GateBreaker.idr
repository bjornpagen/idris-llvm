-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Adversarial compiler-gate breaker: constructs malformed scratchpad overlays,
||| ceiling overflows, Metal cross-TG spinlocks, illegal tile/schedule geometries,
||| ill-typed / phase-violating UOp graphs, and corrupted UIRM\x01 wire payloads,
||| asserting that EVERY gate rejects every illegal artifact (`Left ...`).
module GateBreaker

import Data.Bits
import Data.List
import Data.Nat
import System
import UOp.Arena
import UOp.Bits
import UOp.Emit.Megakernel
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Schedule.Legality
import UOp.Schedule.Spec
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

assertRejected : Show e => String -> Either e a -> Either String String
assertRejected lbl (Left err) = Right ("REJECTED OK: " ++ lbl ++ " => " ++ show err)
assertRejected lbl (Right _)  = Left  ("BYPASS DETECTED: " ++ lbl ++ " unexpectedly returned Right!")

assertRejectedWith : (Eq e, Show e) => String -> (e -> Bool) -> Either e a -> Either String String
assertRejectedWith lbl pred (Left err) =
  if pred err
    then Right ("REJECTED OK: " ++ lbl ++ " => " ++ show err)
    else Left  ("WRONG ERROR: " ++ lbl ++ " => " ++ show err)
assertRejectedWith lbl _ (Right _) =
  Left ("BYPASS DETECTED: " ++ lbl ++ " unexpectedly returned Right!")

assertTrue : String -> Bool -> Either String String
assertTrue lbl True  = Right ("PASS: " ++ lbl)
assertTrue lbl False = Left  ("BYPASS DETECTED: " ++ lbl)

isOverlapErr : MegaErr -> Bool
isOverlapErr (ErrScratchOverlap _ _) = True
isOverlapErr _                       = False

isOverflowErr : MegaTarget -> MegaErr -> Bool
isOverflowErr tgt (ErrScratchOverflow t _ _) = t == tgt
isOverflowErr _   _                          = False

isMetalSpinErr : MegaErr -> Bool
isMetalSpinErr (ErrMetalCrossTgSpinForbidden _) = True
isMetalSpinErr _                                = False

isPhaseErr : Phase -> Op -> VerifyError -> Bool
isPhaseErr ph op (ErrPhaseViolation p o _) = p == ph && o == op
isPhaseErr _  _  _                         = False

isTypeErr : VerifyError -> Bool
isTypeErr (ErrTypeMismatch _ _) = True
isTypeErr _                     = False

isFloatingErr : Op -> VerifyError -> Bool
isFloatingErr op (ErrFloatingStmt o _) = o == op
isFloatingErr _  _                     = False

-- ============================================================================
-- Attack 3.1: Overlapping scratchpad schedules (verifyPlacedOverlay)
-- ============================================================================

attack1OverlappingScratch : Either String (List String)
attack1OverlappingScratch = do
  -- 1-byte raw byte-range overlap on overlapping phases [0, 3) and [2, 5):
  -- [0, 1024) vs [1023, 2048).
  let rA = MkScratchReq 1 PhaseQkvProj   0 3 1024 16
      rB = MkScratchReq 2 PhaseAttention 2 5 1025 16
      pA = MkPlacedScratch rA 0    1024
      pB = MkPlacedScratch rB 1023 1025
  c1 <- assertRejected "3.1a verifyPlacedOverlay rejects 1-byte overlap [0,1024) vs [1023,2048) on MegaPtxSm86"
          (verifyPlacedOverlay MegaPtxSm86 [pA, pB])
  c2 <- assertRejected "3.1b verifyPlacedOverlay rejects 1-byte overlap [0,1024) vs [1023,2048) on MegaMetalM6"
          (verifyPlacedOverlay MegaMetalM6 [pA, pB])
  c3 <- assertTrue "3.1c nonConflictingBool directly flags 1-byte overlap [0,1024) vs [1023,2048) as conflicting"
          (not (nonConflictingBool pA pB))

  -- Minimum 16B-aligned overlap [0, 1024) vs [1008, 2032) on phases [0, 3) and [2, 5)
  -- so alignment passes and the pairwise conflict gate itself MUST fire ErrScratchOverlap.
  let rBAligned = MkScratchReq 2 PhaseAttention 2 5 1024 16
      pBAligned = MkPlacedScratch rBAligned 1008 1024
  c4 <- assertRejectedWith "3.1d verifyPlacedOverlay fires ErrScratchOverlap on aligned overlap [0,1024) vs [1008,2032)"
          isOverlapErr
          (verifyPlacedOverlay MegaPtxSm86 [pA, pBAligned])
  c5 <- assertRejectedWith "3.1e verifyPlacedOverlay fires ErrScratchOverlap on MegaMetalM6"
          isOverlapErr
          (verifyPlacedOverlay MegaMetalM6 [pA, pBAligned])
  Right [c1, c2, c3, c4, c5]

-- ============================================================================
-- Attack 3.2: Scratchpad ceiling overflow by 1 byte (Metal 32 KiB, PTX 99 KiB)
-- ============================================================================

attack2CeilingOverflow : Either String (List String)
attack2CeilingOverflow = do
  -- Metal M6 ceiling = 32768 B (32 KiB). Exceed by 1 byte -> 32769 B.
  let reqMtlRaw     = MkScratchReq 1 PhaseRmsNorm 0 1 32769 16
      placedMtlRaw  = MkPlacedScratch reqMtlRaw 0 32769
      placedMtlAln  = MkPlacedScratch reqMtlRaw 0 32784
  m1 <- assertRejected "3.2a verifyPlacedOverlay rejects Metal M6 32769 B raw slice (32 KiB + 1 B)"
          (verifyPlacedOverlay MegaMetalM6 [placedMtlRaw])
  m2 <- assertRejectedWith "3.2b verifyPlacedOverlay fires ErrScratchOverflow on Metal M6 aligned 32769->32784 B"
          (isOverflowErr MegaMetalM6)
          (verifyPlacedOverlay MegaMetalM6 [placedMtlAln])
  m3 <- assertRejectedWith "3.2c allocateScratchOverlay fires ErrScratchOverflow on Metal M6 32769 B request"
          (isOverflowErr MegaMetalM6)
          (allocateScratchOverlay MegaMetalM6 [reqMtlRaw])

  -- PTX sm_86 ceiling = 101376 B (99 KiB). Exceed by 1 byte -> 101377 B.
  let reqPtxRaw     = MkScratchReq 2 PhaseAttention 0 1 101377 16
      placedPtxRaw  = MkPlacedScratch reqPtxRaw 0 101377
      placedPtxAln  = MkPlacedScratch reqPtxRaw 0 101392
  p1 <- assertRejected "3.2d verifyPlacedOverlay rejects PTX sm_86 101377 B raw slice (99 KiB + 1 B)"
          (verifyPlacedOverlay MegaPtxSm86 [placedPtxRaw])
  p2 <- assertRejectedWith "3.2e verifyPlacedOverlay fires ErrScratchOverflow on PTX sm_86 aligned 101377->101392 B"
          (isOverflowErr MegaPtxSm86)
          (verifyPlacedOverlay MegaPtxSm86 [placedPtxAln])
  p3 <- assertRejectedWith "3.2f allocateScratchOverlay fires ErrScratchOverflow on PTX sm_86 101377 B request"
          (isOverflowErr MegaPtxSm86)
          (allocateScratchOverlay MegaPtxSm86 [reqPtxRaw])

  -- Combined paged ring (6 * 16384 = 98304 B) + 3073 B control slice = 1 byte over 101376 B.
  let split4 = MkWarpRoleSplit 1 2 4 1
      badPagedPlan = MkMegakernelPlan "ptx-ring-plus-1b" 1
        (ExecPtxSm86 82 256 split4 255 (SmemPagedRing 6 16384) 6 2)
        [MkScratchReq 0 PhaseRmsNorm 0 1 3073 16]
        [StageRingEdge 0 6 ScopeGroup]
        [ActIssue 0 0 0, ActWait 0 0 0, ActDrain 0 0 0]
  p4 <- assertRejectedWith "3.2g planMegakernel rejects PTX 96 KiB paged ring + 3073 B slice (> 99 KiB)"
          (isOverflowErr MegaPtxSm86)
          (planMegakernel badPagedPlan)
  Right [m1, m2, m3, p1, p2, p3, p4]

-- ============================================================================
-- Attack 3.3: Illegal Metal cross-TG atomic spinlock
-- ============================================================================

attack3MetalSpinlock : Either String (List String)
attack3MetalSpinlock = do
  let devScoreboard = TileScoreboardEdge 0 4 ScopeDevice OrdRelease OrdAcquire
      sysScoreboard = TileScoreboardEdge 0 4 ScopeSystem OrdRelease OrdAcquire
      peerEpoch     = PeerEpochEdge 1 0 ScopeSystem OrdRelease OrdAcquire
      devStageRing  = StageRingEdge 0 2 ScopeDevice
      mkPlan : String -> SyncEdge -> MegakernelPlan MegaMetalM6
      mkPlan nm edge = MkMegakernelPlan nm 1
        (ExecMetalM6 1 256 64 128 True)
        [MkScratchReq 0 PhaseRmsNorm 0 1 4096 64]
        [edge]
        [ActIssue 0 0 0, ActWait 0 0 0, ActDrain 0 0 0]
  s1 <- assertRejectedWith "3.3a planMegakernel forbids ScopeDevice TileScoreboardEdge spinlock on MegaMetalM6"
          isMetalSpinErr
          (planMegakernel (mkPlan "metal-spin-dev" devScoreboard))
  s2 <- assertRejectedWith "3.3b planMegakernel forbids ScopeSystem TileScoreboardEdge spinlock on MegaMetalM6"
          isMetalSpinErr
          (planMegakernel (mkPlan "metal-spin-sys" sysScoreboard))
  s3 <- assertRejectedWith "3.3c planMegakernel forbids PeerEpochEdge cross-TG spinlock on MegaMetalM6"
          isMetalSpinErr
          (planMegakernel (mkPlan "metal-spin-peer" peerEpoch))
  s4 <- assertRejected "3.3d verifySyncProtocol forbids ScopeDevice StageRingEdge on MegaMetalM6"
          (verifySyncProtocol MegaMetalM6 [devStageRing] [ActIssue 0 0 0, ActWait 0 0 0, ActDrain 0 0 0])
  Right [s1, s2, s3, s4]

-- ============================================================================
-- Attack 3.4: Illegal tile/schedule geometry (UOp.Schedule.Legality)
-- ============================================================================

attack4ScheduleLegality : Either String (List String)
attack4ScheduleLegality = do
  let hwMtl = hwProfileFor HwMetalM6
      hwPtx = hwProfileFor HwPtxSm86
  l1 <- assertRejectedWith "3.4a checkSchedule rejects zero tile size (TileAxis 0 0)"
          (== ErrBadTileFactor 0)
          (checkSchedule hwMtl shapeGemm [TileAxis 0 0])
  l2 <- assertRejectedWith "3.4b checkSchedule rejects degenerate tile size 1 (TileAxis 0 1)"
          (== ErrBadTileFactor 1)
          (checkSchedule hwMtl shapeGemm [TileAxis 0 1])
  l3 <- assertRejectedWith "3.4c checkSchedule rejects unaligned/warp-misaligned threadgroup (17 not multiple of 32)"
          (== ErrWarpMisaligned 17 32)
          (checkSchedule hwMtl shapeGemm [TileAxis 0 17, BindAxis 0 AxisLocal])
  l4 <- assertRejectedWith "3.4d checkSchedule rejects shared-memory overflow on Metal M6 (33024 B > 32768 B)"
          (\case ErrSharedOverflow _ _ => True; _ => False)
          (checkSchedule hwMtl shapeGemm [TileAxis 0 128, SplitReduce 2 128, StageShared 0 1])
  l5 <- assertRejectedWith "3.4e checkSchedule rejects shared-memory overflow on PTX sm_86 (131072 B > 102400 B)"
          (\case ErrSharedOverflow _ _ => True; _ => False)
          (checkSchedule hwPtx shapeGemm [TileAxis 0 256, SplitReduce 2 256, StageShared 0 0])
  l6 <- assertRejectedWith "3.4f checkSchedule rejects register-file overflow on Metal M6 (264 > 128)"
          (\case ErrRegsOverflow _ _ => True; _ => False)
          (checkSchedule hwMtl shapeGemm [TileAxis 0 64, TileAxis 1 64, UpcastAxis 0 32, UnrollAxis 1 16])
  l7 <- assertRejectedWith "3.4g checkSchedule rejects register-file overflow on PTX sm_86 (520 > 255)"
          (\case ErrRegsOverflow _ _ => True; _ => False)
          (checkSchedule hwPtx shapeGemm [TileAxis 0 64, TileAxis 1 64, UpcastAxis 0 64, UnrollAxis 1 16])
  Right [l1, l2, l3, l4, l5, l6, l7]

-- ============================================================================
-- Attack 3.5: Malformed UOp IR (UOp.Arena.verifyFn & verifyPerceus)
-- ============================================================================

i64Ty : Ty
i64Ty = TInt W64 Signed

u64Ty : Ty
u64Ty = TInt W64 Unsigned

sampleTypeEnv : TypeEnv
sampleTypeEnv = MkTypeEnv [MkSumMeta 0 [[i64Ty]] False] []

attack5MalformedUOp : Either String (List String)
attack5MalformedUOp = do
  -- (a) OpField reading a non-sum type (i64 instead of TSum 0).
  let fgBadField = MkFnGraph "bad_field" [(i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0 OpParam  0 i64Ty 0 []  (ArgParamSlot 0 Borrow)
        , MkUOpNode 1 OpField  0 i64Ty 0 [0] (ArgField 0 0 0)
        , MkUOpNode 2 OpReturn 0 TUnit 0 [1] ArgNone
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [0] [] 2 ]
  u1 <- assertRejectedWith "3.5a verifyFn rejects OpField reading non-sum i64"
          isTypeErr
          (verifyFn PhPreDefunc sampleTypeEnv [] fgBadField)

  -- (b1) OpReuse using a forged non-TReuseTok token (i64 instead of TReuseTok).
  let fgBadReuse = MkFnGraph "bad_reuse_tok" [(i64Ty, Owned)] (TSum 0) 0
        [ MkUOpNode 0 OpParam  0 i64Ty    0 []     (ArgParamSlot 0 Owned)
        , MkUOpNode 1 OpReuse  0 (TSum 0) 0 [0, 0] (ArgReuse 0 0 0)
        , MkUOpNode 2 OpReturn 0 TUnit    0 [1]    ArgNone
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [0] [1] 2 ]
  u2 <- assertRejectedWith "3.5b verifyFn rejects OpReuse with forged non-TReuseTok operand"
          isTypeErr
          (verifyFn PhPostMemory sampleTypeEnv [] fgBadReuse)

  -- (b2) OpCast attempting to forge TReuseTok via bitcast from u64.
  let fgForgeCast = MkFnGraph "forge_tok_cast" [(u64Ty, Borrow)] TReuseTok 0
        [ MkUOpNode 0 OpParam  0 u64Ty     0 []  (ArgParamSlot 0 Borrow)
        , MkUOpNode 1 OpCast   0 TReuseTok 0 [0] (ArgCast CastBitcast)
        , MkUOpNode 2 OpReturn 0 TUnit     0 [1] ArgNone
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [0] [] 2 ]
  u3 <- assertRejectedWith "3.5c verifyFn rejects OpCast bitcast forging TReuseTok"
          isTypeErr
          (verifyFn PhPostMemory sampleTypeEnv [] fgForgeCast)

  -- (b3) verifyPerceus rejects OpDup on TReuseTok (strictly linear capability).
  let fgDupTok = MkFnGraph "dup_reuse_tok" [(TSum 0, Owned)] TReuseTok 0
        [ MkUOpNode 0 OpParam  0 (TSum 0)  0 []  (ArgParamSlot 0 Owned)
        , MkUOpNode 1 OpReset  0 TReuseTok 0 [0] ArgNone
        , MkUOpNode 2 OpDup    0 TUnit     0 [1] ArgNone
        , MkUOpNode 3 OpReturn 0 TUnit     0 [1] ArgNone
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [0] [1, 2] 3 ]
  u4 <- assertRejectedWith "3.5d verifyPerceus rejects OpDup on linear TReuseTok capability"
          (\case ErrDupLinearCapability _ => True; _ => False)
          (verifyPerceus PhPostMemory [] fgDupTok)

  -- (c1) Phase violation: post-memory OpDrop smuggled into PhPreDefunc.
  let fgEarlyDrop = MkFnGraph "early_drop" [(TSum 0, Owned)] TUnit 0
        [ MkUOpNode 0 OpParam  0 (TSum 0) 0 []  (ArgParamSlot 0 Owned)
        , MkUOpNode 1 OpDrop   0 TUnit    0 [0] (ArgDrop DropFull)
        , MkUOpNode 2 OpConst  0 TUnit    0 []  (ArgConst CUnit)
        , MkUOpNode 3 OpReturn 0 TUnit    0 [2] ArgNone
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [0] [1] 3 ]
  u5 <- assertRejectedWith "3.5e verifyFn rejects post-memory OpDrop in PhPreDefunc"
          (isPhaseErr PhPreDefunc OpDrop)
          (verifyFn PhPreDefunc sampleTypeEnv [] fgEarlyDrop)

  -- (c2) Phase violation: post-memory OpReset smuggled into PhPreDefunc.
  let fgEarlyReset = MkFnGraph "early_reset" [(TSum 0, Owned)] TReuseTok 0
        [ MkUOpNode 0 OpParam  0 (TSum 0)  0 []  (ArgParamSlot 0 Owned)
        , MkUOpNode 1 OpReset  0 TReuseTok 0 [0] ArgNone
        , MkUOpNode 2 OpReturn 0 TUnit     0 [1] ArgNone
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [0] [1] 2 ]
  u6 <- assertRejectedWith "3.5f verifyFn rejects post-memory OpReset in PhPreDefunc"
          (isPhaseErr PhPreDefunc OpReset)
          (verifyFn PhPreDefunc sampleTypeEnv [] fgEarlyReset)

  -- (c3) Unscheduled / floating OpBarrier omitted from region stmts.
  let fgFloatingBarrier = MkFnGraph "floating_barrier" [] TUnit 0
        [ MkUOpNode 0 OpBarrier 0 TUnit 0 []  (ArgBarrier UOp.Op.ScopeCta)
        , MkUOpNode 1 OpConst   0 TUnit 0 []  (ArgConst CUnit)
        , MkUOpNode 2 OpReturn  0 TUnit 0 [1] ArgNone
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [] [] 2 ]
  u7 <- assertRejectedWith "3.5g verifyFn rejects unscheduled/floating OpBarrier missing from stmts"
          (isFloatingErr OpBarrier)
          (verifyFn PhPostArrays sampleTypeEnv [] fgFloatingBarrier)

  -- (c4) OpBarrier with missing/wrong ArgPayload (ArgNone instead of ArgBarrier).
  let fgBadBarrierArg = MkFnGraph "bad_barrier_arg" [] TUnit 0
        [ MkUOpNode 0 OpBarrier 0 TUnit 0 []  ArgNone
        , MkUOpNode 1 OpConst   0 TUnit 0 []  (ArgConst CUnit)
        , MkUOpNode 2 OpReturn  0 TUnit 0 [1] ArgNone
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [] [0] 2 ]
  u8 <- assertRejectedWith "3.5h verifyFn rejects malformed OpBarrier payload"
          isTypeErr
          (verifyFn PhPostArrays sampleTypeEnv [] fgBadBarrierArg)

  -- (c5) Untrusted OpUnreachable must be rejected.
  let fgUntrustedUnreach = MkFnGraph "untrusted_unreachable" [] TUnit 0
        [ MkUOpNode 0 OpUnreachable 0 TUnit 0 [] (ArgUnreachable False) ]
        [ MkRegionNode 0 Nothing RgnFnBody [] [] 0 ]
  u9 <- assertRejectedWith "3.5i verifyFn rejects untrusted OpUnreachable"
          (\case ErrUntrustedUnreachable _ => True; _ => False)
          (verifyFn PhPreDefunc sampleTypeEnv [] fgUntrustedUnreach)

  Right [u1, u2, u3, u4, u5, u6, u7, u8, u9]

-- ============================================================================
-- Attack 3.6: Corrupted UIRM\x01 wire payloads (UOp.Wire.decodeModule)
-- ============================================================================

validSampleMod : UIRModule
validSampleMod =
  MkUIRModule "main" [(0, [[i64Ty]])]
    [ MkFnGraph "main" [] TUnit 0
        [ MkUOpNode 0 OpConst  0 TUnit 0 []  (ArgConst CUnit)
        , MkUOpNode 1 OpReturn 0 TUnit 0 [0] ArgNone
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [] [] 1 ]
    ]

dropLast : List a -> List a
dropLast []        = []
dropLast [_]       = []
dropLast (x :: xs) = x :: dropLast xs

attack6CorruptedWire : Either String (List String)
attack6CorruptedWire = do
  let validBytes = encodeModule validSampleMod
  w0 <- assertTrue "3.6.0 sanity: valid UIRM\\x01 module roundtrips cleanly"
          (decodeModule validBytes == Right validSampleMod)

  -- (a) Invalid Unicode scalar 0xD800 (surrogate): ULEB128(0xD800 = 55296) = [0x80, 0xB0, 0x03].
  let badSurrogateLo = uirModMagic ++ [1, 0x80, 0xB0, 0x03, 0, 0]
      badSurrogateHi = uirModMagic ++ [1, 0xFF, 0xBF, 0x03, 0, 0]
      badAboveMax    = uirModMagic ++ [1, 0x80, 0x80, 0x44, 0, 0] -- 0x110000
  w1 <- assertRejected "3.6a decodeModule rejects invalid Unicode scalar 0xD800"
          (decodeModule badSurrogateLo)
  w2 <- assertRejected "3.6b decodeModule rejects invalid Unicode scalar 0xDFFF"
          (decodeModule badSurrogateHi)
  w3 <- assertRejected "3.6c decodeModule rejects out-of-range Unicode scalar 0x110000"
          (decodeModule badAboveMax)

  -- (b) Illegal opcode byte 45 (valid opcodes are 0..44) inside a module function node.
  let badOpNodeBytes : List Bits8
      badOpNodeBytes =
        encodeNat 0         -- nodeId = 0
        ++ [45]             -- ILLEGAL opcode byte 45!
        ++ encodeBits16LE 0 -- flags = 0
        ++ encodeTy TUnit   -- ty = TUnit
        ++ encodeNat 0      -- home = 0
        ++ encodeList encodeNat [] -- src = []
        ++ encodeArg ArgNone
      badOpFnBytes : List Bits8
      badOpFnBytes =
        encodeString "f"
        ++ encodeList (encodePair encodeTy (\m => [ownershipCode m])) []
        ++ encodeTy TUnit
        ++ encodeNat 0
        ++ encodeNat 1 ++ badOpNodeBytes
        ++ encodeList encodeRegion [MkRegionNode 0 Nothing RgnFnBody [] [] 0]
      badOpModBytes : List Bits8
      badOpModBytes =
        uirModMagic
        ++ encodeString "f"
        ++ encodeList encodeSumDecl []
        ++ encodeNat 1 ++ badOpFnBytes
  w4 <- assertRejected "3.6d decodeModule rejects illegal opcode byte 45"
          (decodeModule badOpModBytes)

  -- (c) Truncated payloads (1 byte short, header-only, unterminated ULEB128).
  w5 <- assertRejected "3.6e decodeModule rejects payload truncated by 1 byte"
          (decodeModule (dropLast validBytes))
  w6 <- assertRejected "3.6f decodeModule rejects header-only truncated payload"
          (decodeModule uirModMagic)
  w7 <- assertRejected "3.6g decodeModule rejects unterminated ULEB128 payload"
          (decodeModule (uirModMagic ++ [0x80]))

  -- (d) Trailing garbage after a valid module.
  w8 <- assertRejected "3.6h decodeModule rejects trailing garbage byte [0x00]"
          (decodeModule (validBytes ++ [0x00]))
  w9 <- assertRejected "3.6i decodeModule rejects trailing garbage [0xDE, 0xAD]"
          (decodeModule (validBytes ++ [0xDE, 0xAD]))

  -- (e) Wrong version / bad magic header.
  w10 <- assertRejected "3.6j decodeModule rejects bad magic version UIRM\\x02"
           (decodeModule ([0x55, 0x49, 0x52, 0x4D, 0x02, 0, 0, 0]))

  Right [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10]

-- ============================================================================
-- Runner
-- ============================================================================

runAll : Either String (List String)
runAll = do
  r1 <- attack1OverlappingScratch
  r2 <- attack2CeilingOverflow
  r3 <- attack3MetalSpinlock
  r4 <- attack4ScheduleLegality
  r5 <- attack5MalformedUOp
  r6 <- attack6CorruptedWire
  Right (r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ r6)

printLines : List String -> IO ()
printLines []        = pure ()
printLines (x :: xs) = do
  putStrLn x
  printLines xs

export
main : IO ()
main =
  case runAll of
    Left err => do
      putStrLn err
      exitWith (ExitFailure 1)
    Right lines => do
      printLines lines
      putStrLn ("ATTACK 3 GATE-BREAKER: ALL " ++ show (length lines) ++ " GATE CHECKS PASSED (ZERO BYPASSES)")
