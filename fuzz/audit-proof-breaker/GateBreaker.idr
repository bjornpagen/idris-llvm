-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Adversarial compiler-gate breaker: illegal tile/schedule geometries,
||| ill-typed / phase-violating UOp graphs, and corrupted wire payloads.
module GateBreaker

import Data.Bits
import Data.List
import Data.Nat
import System
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Literal
import UOp.Module
import UOp.Op
import UOp.Schedule.Legality
import UOp.Schedule.Spec
import UOp.Types
import UOp.Wire

%default total

assertRejected : Show e => String -> Either e a -> Either String String
assertRejected lbl (Left err) = Right ("REJECTED OK: " ++ lbl ++ " => " ++ show err)
assertRejected lbl (Right _)  = Left  ("BYPASS DETECTED: " ++ lbl ++ " unexpectedly returned Right!")

assertRejectedWith : (Eq e, Show e) => String -> (e -> Bool) -> Either e a -> Either String String
assertRejectedWith lbl pred (Left err) =
  if pred err then Right ("REJECTED OK: " ++ lbl ++ " => " ++ show err) else Left ("WRONG ERROR: " ++ lbl ++ " => " ++ show err)
assertRejectedWith lbl _ (Right _) = Left ("BYPASS DETECTED: " ++ lbl ++ " unexpectedly returned Right!")

attack4ScheduleLegality : Either String (List String)
attack4ScheduleLegality =
  let hwMtl = hwProfileFor HwMetalM6; hwPtx = hwProfileFor HwPtxSm86
      isSmem = \case ErrSharedOverflow _ _ => True; _ => False
      isRegs = \case ErrRegsOverflow _ _ => True; _ => False
  in sequence
       [ assertRejectedWith "3.4a checkSchedule zero tile" (== ErrBadTileFactor 0) (checkSchedule hwMtl shapeGemm [TileAxis 0 0])
       , assertRejectedWith "3.4b checkSchedule unit tile" (== ErrBadTileFactor 1) (checkSchedule hwMtl shapeGemm [TileAxis 0 1])
       , assertRejectedWith "3.4c checkSchedule misaligned warp" (== ErrWarpMisaligned 17 32) (checkSchedule hwMtl shapeGemm [TileAxis 0 17, BindAxis 0 AxisLocal])
       , assertRejectedWith "3.4d checkSchedule Metal smem overflow" isSmem (checkSchedule hwMtl shapeGemm [TileAxis 0 128, SplitReduce 2 128, StageShared 0 1])
       , assertRejectedWith "3.4e checkSchedule PTX sm_86 smem overflow" isSmem (checkSchedule hwPtx shapeGemm [TileAxis 0 256, SplitReduce 2 256, StageShared 0 0])
       , assertRejectedWith "3.4f checkSchedule Metal regs overflow" isRegs (checkSchedule hwMtl shapeGemm [TileAxis 0 64, TileAxis 1 64, UpcastAxis 0 32, UnrollAxis 1 16])
       , assertRejectedWith "3.4g checkSchedule PTX sm_86 regs overflow" isRegs (checkSchedule hwPtx shapeGemm [TileAxis 0 64, TileAxis 1 64, UpcastAxis 0 64, UnrollAxis 1 16]) ]

i64Ty, u64Ty : Ty
i64Ty = TInt W64 Signed; u64Ty = TInt W64 Unsigned

sampleTypeEnv : TypeEnv
sampleTypeEnv = MkTypeEnv [MkSumMeta 0 [[i64Ty]] False] []

isTypeErr : VerifyError -> Bool
isTypeErr (ErrTypeMismatch _ _) = True; isTypeErr _ = False

attack5MalformedUOp : Either String (List String)
attack5MalformedUOp =
  let chk = \lbl, pred, ph, nm, ps, ret, ns, stmts, r =>
        assertRejectedWith lbl pred (verifyFn ph sampleTypeEnv [] (MkFnGraph nm ps ret 0 ns [MkRegionNode 0 Nothing RgnFnBody [0] stmts r]))
      pa = \t, m => MkUOpNode 0 OpParam 0 t 0 [] (ArgParamSlot 0 m)
      rt = \i, s => MkUOpNode i OpReturn 0 TUnit 0 [s] ArgNone
      noArgChk = \lbl, pred, ph, nm, ret, ns, stmts, r =>
        assertRejectedWith lbl pred (verifyFn ph sampleTypeEnv [] (MkFnGraph nm [] ret 0 ns [MkRegionNode 0 Nothing RgnFnBody [] stmts r]))
  in sequence
       [ chk "3.5a OpField non-sum" isTypeErr PhPreDefunc "bad_field" [(i64Ty, Borrow)] i64Ty
           [pa i64Ty Borrow, MkUOpNode 1 OpField 0 i64Ty 0 [0] (ArgField 0 0 0), rt 2 1] [] 2
       , chk "3.5b OpReuse non-tok" isTypeErr PhPostMemory "bad_reuse" [(i64Ty, Owned)] (TSum 0)
           [pa i64Ty Owned, MkUOpNode 1 OpReuse 0 (TSum 0) 0 [0, 0] (ArgReuse 0 0 0), rt 2 1] [1] 2
       , chk "3.5c CastBitcast -> TReuseTok" isTypeErr PhPostMemory "forge_tok" [(u64Ty, Borrow)] TReuseTok
           [pa u64Ty Borrow, MkUOpNode 1 OpCast 0 TReuseTok 0 [0] (ArgCast CastBitcast), rt 2 1] [] 2
       , assertRejectedWith "3.5d verifyPerceus OpDup TReuseTok" (\case ErrDupLinearCapability _ => True; _ => False)
           (verifyPerceus PhPostMemory [] $ MkFnGraph "dup_tok" [(TSum 0, Owned)] TReuseTok 0
             [pa (TSum 0) Owned, MkUOpNode 1 OpReset 0 TReuseTok 0 [0] ArgNone, MkUOpNode 2 OpDup 0 TUnit 0 [1] ArgNone, rt 3 1]
             [MkRegionNode 0 Nothing RgnFnBody [0] [1, 2] 3])
       , chk "3.5e early OpDrop" (\case ErrPhaseViolation PhPreDefunc OpDrop _ => True; _ => False) PhPreDefunc "early_drop" [(TSum 0, Owned)] TUnit
           [pa (TSum 0) Owned, MkUOpNode 1 OpDrop 0 TUnit 0 [0] (ArgDrop DropFull), MkUOpNode 2 OpConst 0 TUnit 0 [] (ArgConst CUnit), rt 3 2] [1] 3
       , chk "3.5f early OpReset" (\case ErrPhaseViolation PhPreDefunc OpReset _ => True; _ => False) PhPreDefunc "early_reset" [(TSum 0, Owned)] TReuseTok
           [pa (TSum 0) Owned, MkUOpNode 1 OpReset 0 TReuseTok 0 [0] ArgNone, rt 2 1] [1] 2
       , noArgChk "3.5g floating OpBarrier" (\case ErrFloatingStmt OpBarrier _ => True; _ => False) PhPostArrays "float_bar" TUnit
           [MkUOpNode 0 OpBarrier 0 TUnit 0 [] (ArgBarrier ScopeCta), MkUOpNode 1 OpConst 0 TUnit 0 [] (ArgConst CUnit), rt 2 1] [] 2
       , noArgChk "3.5h bad OpBarrier arg" isTypeErr PhPostArrays "bad_bar" TUnit
           [MkUOpNode 0 OpBarrier 0 TUnit 0 [] ArgNone, MkUOpNode 1 OpConst 0 TUnit 0 [] (ArgConst CUnit), rt 2 1] [0] 2
       , noArgChk "3.5i untrusted OpUnreachable" (\case ErrUntrustedUnreachable _ => True; _ => False) PhPreDefunc "bad_unreach" TUnit
           [MkUOpNode 0 OpUnreachable 0 TUnit 0 [] (ArgUnreachable False)] [] 0 ]

validSampleMod : UIRModule
validSampleMod = MkUIRModule "main" [(0, [[i64Ty]])]
  [ MkFnGraph "main" [] TUnit 0 [MkUOpNode 0 OpConst 0 TUnit 0 [] (ArgConst CUnit), MkUOpNode 1 OpReturn 0 TUnit 0 [0] ArgNone]
      [MkRegionNode 0 Nothing RgnFnBody [] [] 1] ]

attack6CorruptedWire : Either String (List String)
attack6CorruptedWire =
  let validBytes = encodeModule validSampleMod
      w0 = if decodeModule validBytes == Right validSampleMod then Right "PASS: 3.6.0 roundtrip" else Left "BYPASS DETECTED: roundtrip"
      badOpMod = uirModMagic ++ encodeString "f" ++ encodeList encodeSumDecl [] ++ encodeNat 1
                 ++ encodeString "f" ++ encodeList (encodePair encodeTy (\m => [ownershipCode m])) [] ++ encodeTy TUnit
                 ++ encodeNat 0 ++ encodeNat 1
                 ++ (encodeNat 0 ++ [45] ++ encodeBits16LE 0 ++ encodeTy TUnit ++ encodeNat 0 ++ encodeList encodeNat [] ++ encodeArg ArgNone)
                 ++ encodeList encodeRegion [MkRegionNode 0 Nothing RgnFnBody [] [] 0]
  in sequence
       [ w0
       , assertRejected "3.6a surrogate 0xD800" (decodeModule (uirModMagic ++ [1, 0x80, 0xB0, 0x03, 0, 0]))
       , assertRejected "3.6b surrogate 0xDFFF" (decodeModule (uirModMagic ++ [1, 0xFF, 0xBF, 0x03, 0, 0]))
       , assertRejected "3.6c scalar 0x110000" (decodeModule (uirModMagic ++ [1, 0x80, 0x80, 0x44, 0, 0]))
       , assertRejected "3.6d illegal opcode 45" (decodeModule badOpMod)
       , assertRejected "3.6e truncated 1B" (decodeModule (take (minus (length validBytes) 1) validBytes))
       , assertRejected "3.6f header-only" (decodeModule uirModMagic)
       , assertRejected "3.6g unterminated ULEB128" (decodeModule (uirModMagic ++ [0x80]))
       , assertRejected "3.6h trailing 0x00" (decodeModule (validBytes ++ [0x00]))
       , assertRejected "3.6i trailing DEAD" (decodeModule (validBytes ++ [0xDE, 0xAD]))
       , assertRejected "3.6j bad magic v2" (decodeModule [0x55, 0x49, 0x52, 0x4D, 0x02, 0, 0, 0]) ]

export
main : IO ()
main = case (do r4 <- attack4ScheduleLegality; r5 <- attack5MalformedUOp; r6 <- attack6CorruptedWire; pure (r4 ++ r5 ++ r6)) of
  Left err => putStrLn err >> exitWith (ExitFailure 1)
  Right ls => traverse_ putStrLn ls >> putStrLn ("ATTACK 3 GATE-BREAKER: ALL " ++ show (length ls) ++ " GATE CHECKS PASSED (ZERO BYPASSES)")
