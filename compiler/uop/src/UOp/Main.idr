-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Exhaustive contract, differential `evalTyped == evalArena`, binary `.uir`
||| wire round-trip, negative verifier/Perceus rejection, and small-scope search
||| test suite for the Scoped-Region UOp kernel.
module UOp.Main

import Data.List
import Data.String
import System
import UOp.Arena
import UOp.Bits
import UOp.Codec
import UOp.Effects
import UOp.Eval
import UOp.Examples
import UOp.ExtSym
import UOp.LowerProofs
import UOp.Module
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.Test
import UOp.Proofs
import UOp.Props
import UOp.Rewrite
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.WireProofs

%default total

assertEq : (Eq a, Show a) => String -> a -> a -> Either String String
assertEq label expected actual =
  if expected == actual then Right ("PASS: " ++ label)
  else Left ("FAIL: " ++ label ++ "\n  expected: " ++ show expected ++ "\n  actual:   " ++ show actual)

assertRight : Show e => String -> Either e a -> Either String a
assertRight label (Right x) = Right x
assertRight label (Left err) = Left ("FAIL: " ++ label ++ " unexpected error: " ++ show err)

assertLeftEq : (Eq e, Show e) => String -> e -> Either e a -> Either String String
assertLeftEq label expected (Left actual) = assertEq label expected actual
assertLeftEq label _ (Right _) = Left ("FAIL: " ++ label ++ " unexpectedly succeeded")

assertLeftAny : String -> Either e a -> Either String String
assertLeftAny label (Left _)  = Right ("PASS: " ++ label)
assertLeftAny label (Right _) = Left ("FAIL: " ++ label ++ " unexpectedly succeeded")

||| Exact differential check: running `TypedFn` directly via `runTypedFn` produces
||| the IDENTICAL outcome, return value, trace, liveAllocCount, allocsMade, and
||| rcOpsCount as lowering via `lowerToArena` + binary wire round-trip + `runFn`!
checkDifferential : String -> (ph : Phase) -> TypedFn UOp.Examples.exampleTypeEnv [] cenv ph ->
                    List Val -> Heap -> Either String (EvalOutcome, String)
checkDifferential label ph fn args h0 = do
  let g = lowerToArena fn
  _ <- assertRight (label ++ " verifyFn") (verifyFn ph UOp.Examples.exampleTypeEnv [] g)
  _ <- assertRight (label ++ " verifyPerceus") (verifyPerceus isManagedTy ph [] g)
  let bytes = encodeFn g
  gWire <- assertRight (label ++ " wire decodeFn") (decodeFn bytes)
  _ <- assertEq (label ++ " wire round-trip exact") g gWire
  let outTyped = runTypedFn 256 fn args h0
  let outArena = runFn 256 [gWire] gWire args h0
  case (outTyped, outArena) of
    (OutReturned v1 h1, OutReturned v2 h2) =>
      if v1 == v2 && heapTrace h1 == heapTrace h2 &&
         h1.liveAllocCount == h2.liveAllocCount &&
         h1.allocsMade == h2.allocsMade &&
         h1.rcOpsCount == h2.rcOpsCount
        then Right (outArena, "PASS: diff+wire " ++ label)
        else Left ("FAIL: diff " ++ label ++ " returned mismatch: " ++ show v1 ++ " vs " ++ show v2)
    (OutExited c1 h1, OutExited c2 h2) =>
      if c1 == c2 && heapTrace h1 == heapTrace h2 && h1.liveAllocCount == h2.liveAllocCount
        then Right (outArena, "PASS: diff+wire " ++ label)
        else Left ("FAIL: diff " ++ label ++ " exit mismatch")
    (OutCrashed c1 l1 h1, OutCrashed c2 l2 h2) =>
      if c1 == c2 && l1 == l2 && heapTrace h1 == heapTrace h2
        then Right (outArena, "PASS: diff+wire " ++ label)
        else Left ("FAIL: diff " ++ label ++ " crash mismatch")
    _ => Left ("FAIL: diff " ++ label ++ " outcome class mismatch")

buildList : List Integer -> Heap -> (Val, Heap)
buildList [] h = (VAtom 1 0, h)
buildList (x :: xs) h =
  let (tl, h1) = buildList xs h
      (a, h2)  = allocCell 1 1 [VBits W64 Signed (maskBits W64 x), tl] h1
  in (VCell a, h2)

readList : Nat -> Val -> Heap -> Either String (List Integer)
readList Z _ _ = Left "readList out of fuel"
readList _ (VAtom 1 0) _ = Right []
readList (S fuel) (VCell a) h =
  case lookup a h.cells of
    Just (CellLive _ 1 1 [VBits W64 Signed x, VHole ha]) =>
      case peekHole ha h of
        Left f => Left (show f)
        Right tl => map (toSigned W64 x ::) (readList fuel tl h)
    Just (CellLive _ 1 1 [VBits W64 Signed x, tl]) => map (toSigned W64 x ::) (readList fuel tl h)
    _ => Left ("bad list cell @" ++ show a)
readList _ v _ = Left ("unexpected list value: " ++ show v)

-- Negative structural verifier fixtures (hand-crafted illegal arenas)

badCyclicJoin : FnGraph
badCyclicJoin =
  let p0 = MkUOpNode 0 0 (TInt W64 Signed) 1 [] (InstParam 0 Owned)
      j1 = MkUOpNode 1 0 TUnit 0 [] (InstJoin 1)
      c0 = MkUOpNode 2 0 (TInt W64 Signed) 0 [] (InstConst (CBits W64 Signed 0))
      t0 = MkUOpNode 3 0 TUnit 0 [2] (InstJump 1)
      t1 = MkUOpNode 4 0 TUnit 1 [0] (InstJump 1)
      r0 = MkRegionNode 0 Nothing RgnFnBody [] [1] 3
      r1 = MkRegionNode 1 (Just 0) RgnJoin [0] [] 4
  in MkFnGraph "bad_cyclic_join" [] TUnit 0 [p0, j1, c0, t0, t1] [r0, r1]

badTermInStmts : FnGraph
badTermInStmts =
  let tc = MkUOpNode 0 0 TUnit 0 [] (InstTailCall 0 "f")
      r  = MkUOpNode 1 0 TUnit 0 [] InstReturn
      r0 = MkRegionNode 0 Nothing RgnFnBody [] [0] 1
  in MkFnGraph "bad_term_in_stmts" [] TUnit 0 [tc, r] [r0]

badUntrustedUnreachable : FnGraph
badUntrustedUnreachable =
  let u  = MkUOpNode 0 0 TUnit 0 [] (InstUnreachable False)
      r0 = MkRegionNode 0 Nothing RgnFnBody [] [] 0
  in MkFnGraph "bad_untrusted_unreachable" [] TUnit 0 [u] [r0]

badPhaseLambda : FnGraph
badPhaseLambda =
  let c0 = MkUOpNode 0 0 TUnit 1 [] (InstConst CUnit)
      t1 = MkUOpNode 1 0 TUnit 1 [0] InstReturn
      lm = MkUOpNode 2 0 (TClosure 0) 0 [] (InstLambda 0 1)
      t0 = MkUOpNode 3 0 TUnit 0 [2] InstReturn
      r0 = MkRegionNode 0 Nothing RgnFnBody [] [2] 3
      r1 = MkRegionNode 1 (Just 0) RgnLambda [] [] 1
  in MkFnGraph "bad_phase_lambda" [] (TClosure 0) 0 [c0, t1, lm, t0] [r0, r1]

badDuplicateCon : FnGraph
badDuplicateCon =
  let c0 = MkUOpNode 0 0 (TInt W64 Signed) 0 [] (InstConst (CBits W64 Signed 1))
      c1 = MkUOpNode 1 0 (TSum 1) 0 [] (InstConst (CAtom 1 0))
      cn = MkUOpNode 2 0 (TSum 1) 0 [0, 1] (InstCon 1 1 0)
      t0 = MkUOpNode 3 0 TUnit 0 [2] InstReturn
      r0 = MkRegionNode 0 Nothing RgnFnBody [] [2, 2] 3
  in MkFnGraph "bad_dup_con" [] (TSum 1) 0 [c0, c1, cn, t0] [r0]

badNonDominatingOperand : FnGraph
badNonDominatingOperand =
  let c0 = MkUOpNode 0 0 TBool 0 [] (InstConst (CBool True))
      x1 = MkUOpNode 1 0 (TInt W64 Signed) 1 [] (InstConst (CBits W64 Signed 7))
      t1 = MkUOpNode 2 0 TUnit 1 [1] InstReturn
      t2 = MkUOpNode 3 0 TUnit 2 [1] InstReturn
      sw = MkUOpNode 4 0 TUnit 0 [0] (InstSwitch [(1, 1)] 2)
      r0 = MkRegionNode 0 Nothing RgnFnBody [] [] 4
      r1 = MkRegionNode 1 (Just 0) RgnSwitchArm [] [] 2
      r2 = MkRegionNode 2 (Just 0) RgnSwitchArm [] [] 3
  in MkFnGraph "bad_nondom" [] (TInt W64 Signed) 0 [c0, x1, t1, t2, sw] [r0, r1, r2]

badDuplicateNodeId : FnGraph
badDuplicateNodeId =
  let c0 = MkUOpNode 0 0 TUnit 0 [] (InstConst CUnit)
      c1 = MkUOpNode 0 0 TUnit 0 [] (InstConst CUnit)
      t0 = MkUOpNode 1 0 TUnit 0 [0] InstReturn
      r0 = MkRegionNode 0 Nothing RgnFnBody [] [] 1
  in MkFnGraph "bad_dup_nid" [] TUnit 0 [c0, c1, t0] [r0]

badCyclicRegionTree : FnGraph
badCyclicRegionTree =
  let c0 = MkUOpNode 0 0 TUnit 0 [] (InstConst CUnit)
      t0 = MkUOpNode 1 0 TUnit 0 [0] InstReturn
      t1 = MkUOpNode 2 0 TUnit 1 [0] InstReturn
      t2 = MkUOpNode 3 0 TUnit 2 [0] InstReturn
      r0 = MkRegionNode 0 Nothing RgnFnBody [] [] 1
      r1 = MkRegionNode 1 (Just 2) RgnSwitchArm [] [] 2
      r2 = MkRegionNode 2 (Just 1) RgnSwitchArm [] [] 3
  in MkFnGraph "bad_cyclic_tree" [] TUnit 0 [c0, t0, t1, t2] [r0, r1, r2]

badCyclicPureDag : FnGraph
badCyclicPureDag =
  let a0 = MkUOpNode 0 0 (TInt W64 Signed) 0 [0, 0] (InstAlu AluAdd)
      t0 = MkUOpNode 1 0 TUnit 0 [0] InstReturn
      r0 = MkRegionNode 0 Nothing RgnFnBody [] [] 1
  in MkFnGraph "bad_cyclic_pure" [] (TInt W64 Signed) 0 [a0, t0] [r0]

badUseBeforeDef : FnGraph
badUseBeforeDef =
  let c0 = MkUOpNode 0 0 (TInt W64 Signed) 0 [] (InstConst (CBits W64 Signed 1))
      c1 = MkUOpNode 1 0 (TSum 1) 0 [] (InstConst (CAtom 1 0))
      cn = MkUOpNode 2 0 (TSum 1) 0 [0, 1] (InstCon 1 1 0)
      dr = MkUOpNode 3 0 TUnit 0 [2] (InstDrop DropFull)
      t0 = MkUOpNode 4 0 TUnit 0 [1] InstReturn
      -- ILLEGAL: DROP v2 scheduled BEFORE CON v2!
      r0 = MkRegionNode 0 Nothing RgnFnBody [] [3, 2] 4
  in MkFnGraph "bad_use_before_def" [] (TSum 1) 0 [c0, c1, cn, dr, t0] [r0]

badFloatingStore : FnGraph
badFloatingStore =
  let p0 = MkUOpNode 0 0 (TLArray 1 (TInt W64 Signed)) 0 [] (InstParam 0 Owned)
      c0 = MkUOpNode 1 0 (TInt W64 Signed) 0 [] (InstConst (CBits W64 Signed 0))
      st = MkUOpNode 2 0 TUnit 0 [0, 1, 1] (InstStore StoreRaw)
      t0 = MkUOpNode 3 0 TUnit 0 [0] InstReturn
      -- ILLEGAL: v2 OpStore omitted from stmts!
      r0 = MkRegionNode 0 Nothing RgnFnBody [0] [] 3
  in MkFnGraph "bad_floating_store" [(TLArray 1 (TInt W64 Signed), Owned)] (TLArray 1 (TInt W64 Signed)) 0 [p0, c0, st, t0] [r0]

badForgedCastToken : FnGraph
badForgedCastToken =
  let p0 = MkUOpNode 0 0 (TSum 1) 0 [] (InstParam 0 Owned)
      fk = MkUOpNode 1 0 TReuseTok 0 [0] (InstCast CastBitcast)
      t0 = MkUOpNode 2 0 TUnit 0 [1] InstReturn
      r0 = MkRegionNode 0 Nothing RgnFnBody [0] [] 2
  in MkFnGraph "bad_forged_tok" [(TSum 1, Owned)] TReuseTok 0 [p0, fk, t0] [r0]

badIsolationBreach : FnGraph
badIsolationBreach =
  let pArr = MkUOpNode 0 0 (TLArray 1 (TInt W64 Signed)) 0 [] (InstParam 0 Owned)
      c0   = MkUOpNode 1 0 (TInt W64 Signed) 0 [] (InstConst (CBits W64 Signed 0))
      pEl  = MkUOpNode 2 0 (TInt W64 Signed) 1 [] (InstParam 0 Owned)
      -- ILLEGAL: inside RgnUpdateBody r1, loads from outer pArr (v0)!
      ld   = MkUOpNode 3 0 (TInt W64 Signed) 1 [0, 1] (InstLoad LoadBorrow)
      t1   = MkUOpNode 4 0 TUnit 1 [3] InstReturn
      upd  = MkUOpNode 5 0 TUnit 0 [0, 1] (InstArrayUpdate 1)
      t0   = MkUOpNode 6 0 TUnit 0 [0] InstReturn
      r0   = MkRegionNode 0 Nothing RgnFnBody [0] [5] 6
      r1   = MkRegionNode 1 (Just 0) RgnUpdateBody [2] [3] 4
  in MkFnGraph "bad_isolation" [(TLArray 1 (TInt W64 Signed), Owned)] (TLArray 1 (TInt W64 Signed)) 0 [pArr, c0, pEl, ld, t1, upd, t0] [r0, r1]

-- Negative Perceus linear ownership fixtures (structurally valid, ownership ILLEGAL!)

badPerceusLeakOwned : FnGraph
badPerceusLeakOwned =
  let p0 = MkUOpNode 0 0 (TSum 1) 0 [] (InstParam 0 Owned)
      c0 = MkUOpNode 1 0 (TInt W64 Signed) 0 [] (InstConst (CBits W64 Signed 0))
      t0 = MkUOpNode 2 0 TUnit 0 [1] InstReturn
      r0 = MkRegionNode 0 Nothing RgnFnBody [0] [] 2
  in MkFnGraph "bad_leak_owned" [(TSum 1, Owned)] (TInt W64 Signed) 0 [p0, c0, t0] [r0]

badPerceusDoubleUseToken : FnGraph
badPerceusDoubleUseToken =
  let p0 = MkUOpNode 0 0 (TSum 1) 0 [] (InstParam 0 Owned)
      rs = MkUOpNode 1 0 TReuseTok 0 [0] InstReset
      d1 = MkUOpNode 2 0 TUnit 0 [1] (InstDrop DropMaybeToken)
      d2 = MkUOpNode 3 0 TUnit 0 [1] (InstDrop DropMaybeToken)
      c0 = MkUOpNode 4 0 TUnit 0 [] (InstConst CUnit)
      t0 = MkUOpNode 5 0 TUnit 0 [4] InstReturn
      r0 = MkRegionNode 0 Nothing RgnFnBody [0] [1, 2, 3] 5
  in MkFnGraph "bad_double_tok" [(TSum 1, Owned)] TUnit 0 [p0, rs, d1, d2, c0, t0] [r0]

badPerceusConsumeBorrowed : FnGraph
badPerceusConsumeBorrowed =
  let p0 = MkUOpNode 0 0 (TSum 1) 0 [] (InstParam 0 Borrow)
      dr = MkUOpNode 1 0 TUnit 0 [0] (InstDrop DropFull)
      c0 = MkUOpNode 2 0 TUnit 0 [] (InstConst CUnit)
      t0 = MkUOpNode 3 0 TUnit 0 [2] InstReturn
      r0 = MkRegionNode 0 Nothing RgnFnBody [0] [1] 3
  in MkFnGraph "bad_drop_borrow" [(TSum 1, Borrow)] TUnit 0 [p0, dr, c0, t0] [r0]

badPerceusDupLinearTok : FnGraph
badPerceusDupLinearTok =
  let p0 = MkUOpNode 0 0 (TSum 1) 0 [] (InstParam 0 Owned)
      rs = MkUOpNode 1 0 TReuseTok 0 [0] InstReset
      dp = MkUOpNode 2 0 TUnit 0 [1] InstDup
      d1 = MkUOpNode 3 0 TUnit 0 [1] (InstDrop DropMaybeToken)
      c0 = MkUOpNode 4 0 TUnit 0 [] (InstConst CUnit)
      t0 = MkUOpNode 5 0 TUnit 0 [4] InstReturn
      r0 = MkRegionNode 0 Nothing RgnFnBody [0] [1, 2, 3] 5
  in MkFnGraph "bad_dup_tok" [(TSum 1, Owned)] TUnit 0 [p0, rs, dp, d1, c0, t0] [r0]

-- Self-forcing blackhole memo fixture
blackholeMemoFn : FnGraph
blackholeMemoFn =
  let m0 = MkUOpNode 0 0 (TMemo (TInt W64 Signed)) 0 [] (InstMemoDelay True 1)
      f0 = MkUOpNode 1 0 (TInt W64 Signed) 0 [0] (InstMemoForce MemoShared (MkLoc "test" 1 1))
      t0 = MkUOpNode 2 0 TUnit 0 [1] InstReturn
      f1 = MkUOpNode 3 0 (TInt W64 Signed) 1 [0] (InstMemoForce MemoShared (MkLoc "test" 1 2))
      t1 = MkUOpNode 4 0 TUnit 1 [3] InstReturn
      r0 = MkRegionNode 0 Nothing RgnFnBody [] [0, 1] 2
      r1 = MkRegionNode 1 (Just 0) RgnMemo [] [3] 4
  in MkFnGraph "self_forcing_caf" [] (TInt W64 Signed) 0 [m0, f0, t0, f1, t1] [r0, r1]

-- Small-scope exhaustive search over generated arithmetic/control/rewrite programs

genSearchFn : Integer -> Integer -> Bool -> TypedFn UOp.Examples.exampleTypeEnv [] [] PhPostFrames
genSearchFn a b flag = MkTypedFn "gen_search" [(TInt W64 Signed, Borrow)] (TInt W64 Signed) $
  SPure (EConst (CBits W64 Signed a)) $
  SPure (EConst (CBits W64 Signed b)) $
  SPure (EAluBin AluAdd (There (There Here)) (There Here) (TInt W64 Signed)) $
  SPure (EAluBin AluXor Here (There Here) (TInt W64 Signed)) $
  SPure (EConst (CBool flag)) $
  SPure (EWhere (TInt W64 Signed) Here (There (There Here)) (There Here)) $
  TReturn Here

runSmallScopeSearch : List Integer -> List Integer -> List Bool -> List Integer -> Either String Nat
runSmallScopeSearch as bs fs xs = goA as 0
  where
    checkOne : Integer -> Integer -> Bool -> Integer -> Either String ()
    checkOne a b fl x = do
      let fn = genSearchFn a b fl
      let fnOpt = optimizeTypedFn fn
      let arg = [VBits W64 Signed (maskBits W64 x)]
      (outOrig, _) <- checkDifferential "gen" PhPostFrames fn arg emptyHeap
      (outOpt, _)  <- checkDifferential "gen_opt" PhPostFrames fnOpt arg emptyHeap
      case (outOrig, outOpt) of
        (OutReturned v1 _, OutReturned v2 _) =>
          if v1 == v2 then Right ()
          else Left ("FAIL: rewrite mismatch on (" ++ show a ++ "," ++ show b ++ "," ++ show x ++ ")")
        _ => Left "FAIL: gen unexpected outcome"

    goX : Integer -> Integer -> Bool -> List Integer -> Nat -> Either String Nat
    goX _ _ _ [] cnt = Right cnt
    goX a b fl (x :: xs') cnt = do checkOne a b fl x; goX a b fl xs' (S cnt)

    goF : Integer -> Integer -> List Bool -> Nat -> Either String Nat
    goF _ _ [] cnt = Right cnt
    goF a b (fl :: fs') cnt = do c1 <- goX a b fl xs cnt; goF a b fs' c1

    goB : Integer -> List Integer -> Nat -> Either String Nat
    goB _ [] cnt = Right cnt
    goB a (b :: bs') cnt = do c1 <- goF a b fs cnt; goB a bs' c1

    goA : List Integer -> Nat -> Either String Nat
    goA [] cnt = Right cnt
    goA (a :: as') cnt = do c1 <- goB a bs cnt; goA as' c1

runHardwareChecks : Either String (List String)
runHardwareChecks = do
  let mxf4BlockTy : Ty = TVec 16 (TPacked4 P4E2M1)
  r72i <- assertEq "TVec 16 (TPacked4 P4E2M1) layout == 16 bytes" (the Nat 16) (tySizeAlign mxf4BlockTy).byteSize
  let lop3Res : Either MachineFault Val
      lop3Res = evalAlu (AluLop3 (the Bits8 0xEA))
                  [VBits W32 Unsigned 0xF0F0, VBits W32 Unsigned 0xCCCC, VBits W32 Unsigned 0x00FF]
  r72j <- assertEq "AluLop3 0xEA eval ((a & b) | c)"
            (the (Either MachineFault Val) (Right (VBits W32 Unsigned 0xC0FF)))
            lop3Res
  r72k <- assertEq "OpShuffle/OpAsyncCopy RoleStmt & never hash-consed" True
            (opRole OpShuffle == RoleStmt && not (opCanHashCons OpShuffle)
             && opRole OpAsyncCopy == RoleStmt && not (opCanHashCons OpAsyncCopy))
  let hwFn : FnGraph
      hwFn = MkFnGraph "hardware_wire"
        [(mxf4BlockTy, Borrow), (mxf4BlockTy, Borrow), (TF32, Borrow), (TInt W32 Unsigned, Borrow), (TInt W64 Signed, Borrow)]
        TF32 0
        [ MkUOpNode 0 0 mxf4BlockTy         0 []              (InstParam 0 Borrow)
        , MkUOpNode 1 0 mxf4BlockTy         0 []              (InstParam 1 Borrow)
        , MkUOpNode 2 0 TF32                0 []              (InstParam 2 Borrow)
        , MkUOpNode 3 0 (TInt W32 Unsigned) 0 []              (InstParam 3 Borrow)
        , MkUOpNode 4 0 (TInt W64 Signed)   0 []              (InstParam 4 Borrow)
        , MkUOpNode 5 0 TF32                0 [2, 3]          (InstShuffle ShflXor)
        , MkUOpNode 6 0 THandle             0 [0, 1, 4]       (InstAsyncCopy CopyTma2D)
        , MkUOpNode 7 0 TUnit               0 []              (InstBarrier ScopeCta)
        , MkUOpNode 8 0 (TInt W32 Unsigned) 0 [3, 3, 3]       (InstAlu (AluLop3 0xEA))
        , MkUOpNode 9 0 TUnit               0 [5]             InstReturn
        ]
        [MkRegionNode 0 Nothing RgnFnBody [0, 1, 2, 3, 4] [5, 6, 7] 9]
  _ <- assertRight "verify hardware_wire" (verifyFn PhPostDefunc emptyTypeEnv [] hwFn)
  hwDec <- assertRight "decode hardware_wire" (decodeFn (encodeFn hwFn))
  r72l <- assertEq "OpShuffle/OpAsyncCopy/AluLop3/TVec wire roundtrip" True (hwFn == hwDec)
  Right [r72i, r72j, r72k, r72l]

checkPrimitives : Either String (List String)
checkPrimitives = do
  -- 0. Compile-time proof witnesses & bitvector edge cases (matching Inline.h!)
  r0 <- assertEq "closed opcode count" 44 (length UOp.Op.allOps)
  r1 <- assertEq "all opcodes distinct" True allOpCodesDistinct
  r2 <- assertEq "W8 unsigned wrap 255 + 1 == 0" 0 (bitAdd W8 255 1)
  r3 <- assertEq "W8 signed INT_MIN / -1 wraps to (INT_MIN, 0)" (128, 0) (bitEuclidDivMod W8 128 255)
  r4 <- assertEq "W64 Euclidean mod (-7) 3 == 2" 2 (bitEuclidMod W64 (-7) 3)
  r5 <- assertEq "W8 signed shift negative reverses dir (8 << -1 == 4)" 4 (bitShl W8 Signed 8 (-1))
  r6 <- assertEq "Unicode scalar rejects surrogate 0xD800" 0 (intToCharCode W32 Unsigned 0xD800)
  r7 <- assertEq "Unicode scalar accepts 'A' (65)" 65 (intToCharCode W32 Unsigned 65)
  r8 <- assertEq "IEEE-754 -0.0 /= +0.0 under eqF64Bits" False (eqF64Bits f64PosZeroBits f64NegZeroBits)
  r9 <- assertEq "IEEE-754 finite(+0.0) == True, finite(+Inf) == False" (True, False) (isFiniteF64Bits f64PosZeroBits, isFiniteF64Bits f64PosInfBits)
  r10 <- assertEq "IEEE-754 minusLeads(-0.0) == True, minusLeads(qNaN) == False" (True, False) (minusLeadsF64Bits f64NegZeroBits, minusLeadsF64Bits f64QuietNaNBits)
  Right [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10]

checkHostCalls : Either String (List String)
checkHostCalls = do
  -- 1. Hello + diff + wire round-trip + zero leaks
  (outHello, r11) <- checkDifferential "hello" PhPostFrames fnHello [] emptyHeap
  r12 <- case outHello of
           OutReturned VUnit h =>
             assertEq "hello stdout & 0 leaks" (["hello\n"], 0) (heapStdout h, h.liveAllocCount)
           _ => Left "FAIL: hello unexpected outcome"

  -- 2. Guarded exit (42 exits 42; 300 crashes ExitStatusOutOfRange)
  (outEx42, r13) <- checkDifferential "exit(42)" PhPostFrames fnExitGuarded [VBits W64 Signed 42] emptyHeap
  r14 <- case outEx42 of
           OutExited 42 h => assertEq "exit(42) 0 leaks" 0 h.liveAllocCount
           _ => Left "FAIL: exit(42) failed"
  (outEx300, r15) <- checkDifferential "exit(300)" PhPostFrames fnExitGuarded [VBits W64 Signed 300] emptyHeap
  r16 <- case outEx300 of
           OutCrashed CrashExitStatusOutOfRange _ _ => Right "PASS: exit(300) crashed ExitStatusOutOfRange"
           _ => Left "FAIL: exit(300) did not crash"
  Right [r11, r12, r13, r14, r15, r16]

checkCells : Either String (List String)
checkCells = do
  -- 3. Unforgeable Perceus FBIP RESET + REUSE: unique (0 allocs!) & shared (1 alloc, intact!)
  let (cellU, hU0) = allocCell 1 1 [VBits W64 Signed 10, VAtom 1 0] emptyHeap
  (outFbipU, r17) <- checkDifferential "fbip_unique" PhPostMemory fnUpdateHeadFBIP [VCell cellU, VBits W64 Signed 99] hU0
  r18 <- case outFbipU of
           OutReturned (VCell resA) hEnd => do
             _ <- assertEq "fbip unique reuses exact addr" cellU resA
             _ <- assertEq "fbip unique 0 new allocs" hU0.allocsMade hEnd.allocsMade
             hDrop <- assertRight "drop fbip unique" (dropVal DropFull (VCell resA) hEnd)
             assertEq "fbip unique 0 leaks" 0 hDrop.liveAllocCount
           _ => Left "FAIL: fbip unique failed"

  let (cellS, hS0) = allocCell 1 1 [VBits W64 Signed 10, VAtom 1 0] emptyHeap
  hS1 <- assertRight "dup shared cell" (dupVal (VCell cellS) hS0)
  (outFbipS, r19) <- checkDifferential "fbip_shared" PhPostMemory fnUpdateHeadFBIP [VCell cellS, VBits W64 Signed 99] hS1
  r20 <- case outFbipS of
           OutReturned (VCell resA) hEnd => do
             _ <- assertEq "fbip shared allocates fresh" True (resA /= cellS)
             hD1 <- assertRight "drop new" (dropVal DropFull (VCell resA) hEnd)
             hD2 <- assertRight "drop orig" (dropVal DropFull (VCell cellS) hD1)
             assertEq "fbip shared 0 leaks" 0 hD2.liveAllocCount
           _ => Left "FAIL: fbip shared failed"

  -- 4. Clean TRMC `keepOdd` with `SHoleRoot`/`SHoleField`/`SHoleFill`/`SHoleTake`
  let (inList, hT0) = buildList [1, 2, 3, 4, 5, 6, 7] emptyHeap
  (outTrmc, r21) <- checkDifferential "keep_odd_trmc" PhPostTRMC fnKeepOddTRMC [inList] hT0
  r22 <- case outTrmc of
           OutReturned outList hEnd => do
             xs <- readList 32 outList hEnd
             _  <- assertEq "keepOdd [1..7] == [1,3,5,7]" [1, 3, 5, 7] xs
             hD1 <- assertRight "drop outList" (dropVal DropFull outList hEnd)
             hD2 <- assertRight "drop inList" (dropVal DropFull inList hD1)
             assertEq "keepOdd TRMC 0 leaks" 0 hD2.liveAllocCount
           _ => Left "FAIL: keepOdd TRMC failed"
  Right [r17, r18, r19, r20, r21, r22]

checkArrays : Either String (List String)
checkArrays = do
  -- 5. Linear array zero-RC SWAP + self-swap
  let (arrId, hSw0) = allocArray [VBits W64 Signed 10, VBits W64 Signed 20, VBits W64 Signed 30] emptyHeap
  (outSwap, r23) <- checkDifferential "swap_larray" PhPostMemory fnSwapLArray [VArray arrId, VBits W64 Signed 0, VBits W64 Signed 2] hSw0
  r24 <- case outSwap of
           OutReturned (VArray a) hEnd => do
             _ <- assertEq "swap 0 allocs & 0 RC ops" (hSw0.allocsMade, 0) (hEnd.allocsMade, hEnd.rcOpsCount)
             hDrop <- assertRight "drop swapped arr" (dropVal DropFull (VArray a) hEnd)
             assertEq "swap 0 leaks" 0 hDrop.liveAllocCount
           _ => Left "FAIL: swap failed"

  -- 6. Pull-array `ARRAY_BUILD` (n=4 & n=0) + strided `ARRAY_VIEW`
  (outArr4, r25) <- checkDifferential "array_build(4)" PhPostDefunc fnBuildDoubled [VBits W64 Signed 4] emptyHeap
  r26 <- case outArr4 of
           OutReturned (VArray a) hEnd => do
             hDrop <- assertRight "drop arr4" (dropVal DropFull (VArray a) hEnd)
             assertEq "array_build(4) 0 leaks" 0 hDrop.liveAllocCount
           _ => Left "FAIL: array_build(4) failed"

  (outArr0, r27) <- checkDifferential "array_build(0)" PhPostDefunc fnBuildDoubled [VBits W64 Signed 0] emptyHeap
  r28 <- case outArr0 of
           OutReturned (VArray a) hEnd => do
             hDrop <- assertRight "drop arr0" (dropVal DropFull (VArray a) hEnd)
             assertEq "array_build(0) 0 leaks" 0 hDrop.liveAllocCount
           _ => Left "FAIL: array_build(0) failed"

  let (arrViewBase, hV0) = allocArray (map (\n => VBits W64 Signed n) [10, 11, 12, 13, 14, 15]) emptyHeap
  (outView, r29) <- checkDifferential "strided_view(2)" PhPostDefunc fnStridedViewLookup [VArray arrViewBase, VBits W64 Signed 2] hV0
  r30 <- case outView of
           OutReturned (VBits W64 Signed 15) hEnd => do
             hDrop <- assertRight "drop view base" (dropVal DropFull (VArray arrViewBase) hEnd)
             assertEq "strided_view(2) == 15 & 0 leaks" 0 hDrop.liveAllocCount
           _ => Left "FAIL: strided_view(2) failed"
  Right [r23, r24, r25, r26, r27, r28, r29, r30]

checkMemoAndWait : Either String (List String)
checkMemoAndWait = do
  -- 7. Consuming memo (full differential!) + blackhole self-force crash
  (outMemo, r31) <- checkDifferential "memo_consume" PhPostMemory fnMemoConsume [VBits W64 Signed 32] emptyHeap
  r31b <- case outMemo of
            OutReturned (VBits W64 Signed 42) hEnd => assertEq "memo_consume == 42 & 0 leaks" 0 hEnd.liveAllocCount
            _ => Left "FAIL: memo_consume failed"
  r32 <- case runFn 64 [blackholeMemoFn] blackholeMemoFn [] emptyHeap of
           OutCrashed CrashSuspensionForcedItself _ _ => Right "PASS: self-forcing memo crashed SuspensionForcedItself"
           _ => Left "FAIL: blackhole did not crash"

  -- 8. Linear string builder + async WAIT resume/cancel
  (outStr, r33) <- checkDifferential "build_greeting" PhPostMemory fnBuildGreeting [VBits W64 Signed 7] emptyHeap
  r34 <- case outStr of
           OutReturned (VStr "count=7!") hEnd => assertEq "str_put 0 leaks" 0 hEnd.liveAllocCount
           _ => Left "FAIL: build_greeting failed"

  let (wCell1, hW1) = allocCell 1 1 [VBits W64 Signed 1, VAtom 1 0] emptyHeap
  (outWRes, r35) <- checkDifferential "wait_resume" PhPostMemory fnWaitResource [VFuture (Just (VBits W64 Signed 55)), VCell wCell1] hW1
  r36 <- case outWRes of
           OutReturned (VBits W64 Signed 55) hEnd => assertEq "wait resume 0 leaks" 0 hEnd.liveAllocCount
           _ => Left "FAIL: wait resume failed"
  let (wCell2, hW2) = allocCell 1 1 [VBits W64 Signed 1, VAtom 1 0] emptyHeap
  (outWCan, r37) <- checkDifferential "wait_cancel" PhPostMemory fnWaitResource [VFuture Nothing, VCell wCell2] hW2
  r38 <- case outWCan of
           OutReturned (VBits W64 Signed raw) hEnd =>
             assertEq "wait cancel == -1 & 0 leaks" (-1, 0) (toSigned W64 raw, hEnd.liveAllocCount)
           _ => Left "FAIL: wait cancel failed"
  Right [r31, r31b, r32, r33, r34, r35, r36, r37, r38]

checkSharing : Either String (List String)
checkSharing = do
  -- 9. Scoped hash-consing + IEEE-754 `-0.0`/`+0.0` distinctness + non-consed CON
  let gCons = lowerToArena fnScopedConsDemo
  _ <- assertRight "verify scoped_cons_demo" (verifyFn PhPostDefunc UOp.Examples.exampleTypeEnv [] gCons)
  let rootAlus = filter (\n => n.op == OpAlu && n.home == gCons.root) gCons.nodes
  let armAlus  = filter (\n => n.op == OpAlu && n.home /= gCons.root) gCons.nodes
  let f64Csts  = filter (\n => n.op == OpConst && n.ty == TF64) gCons.nodes
  let conNodes = filter (\n => n.op == OpCon) gCons.nodes
  r39 <- assertEq "same-scope pure ALU conses to 1 node" 1 (length rootAlus)
  r40 <- assertEq "sibling-arm pure ALU stays 2 nodes" 2 (length armAlus)
  r41 <- assertEq "IEEE-754 +0.0 and -0.0 stay 2 distinct CONST nodes" 2 (length f64Csts)
  r42 <- assertEq "same-scope CON NEVER conses (stays 2 nodes)" 2 (length conNodes)
  Right [r39, r40, r41, r42]

checkUpdates : Either String (List String)
checkUpdates = do
  -- 10. Atomic `ARRAY_UPDATE` (0 new allocs via unforgeable `RESET`+`REUSE`), `REDUCE`, `EXCHANGE`, `FRAME_OP`, `LAMBDA`/`APPLY`
  let (cElem, hUp0) = allocCell 1 1 [VBits W64 Signed 5, VAtom 1 0] emptyHeap
  let (arrUp, hUp1) = allocArray [VCell cElem] hUp0
  (outUpd, r43) <- checkDifferential "array_update" PhPostMemory fnArrayUpdateInPlace [VArray arrUp, VBits W64 Signed 0] hUp1
  r44 <- case outUpd of
           OutReturned (VArray a) hEnd => do
             _ <- assertEq "array_update 0 new allocs" hUp1.allocsMade hEnd.allocsMade
             hDrop <- assertRight "drop updated arr" (dropVal DropFull (VArray a) hEnd)
             assertEq "array_update 0 leaks" 0 hDrop.liveAllocCount
           _ => Left "FAIL: array_update failed"

  (outRed, r45) <- checkDifferential "reduce(5)" PhPostArrays fnReduceSum [VBits W64 Signed 5] emptyHeap
  r46 <- case outRed of
           OutReturned (VBits W64 Signed 10) hEnd => assertEq "reduce(5) == 10 & 0 leaks" 0 hEnd.liveAllocCount
           _ => Left "FAIL: reduce(5) failed"

  let (cOld, hEx0) = allocCell 1 1 [VBits W64 Signed 1, VAtom 1 0] emptyHeap
  let (cNew, hEx1) = allocCell 1 1 [VBits W64 Signed 2, VAtom 1 0] hEx0
  let (arrEx, hEx2) = allocArray [VCell cOld] hEx1
  (outEx, r47) <- checkDifferential "exchange_slot" PhPostMemory fnExchangeSlot [VArray arrEx, VBits W64 Signed 0, VCell cNew] hEx2
  r48 <- case outEx of
           OutReturned (VArray a) hEnd => do
             hDrop <- assertRight "drop exchanged arr" (dropVal DropFull (VArray a) hEnd)
             assertEq "exchange + explicit drop 0 leaks" 0 hDrop.liveAllocCount
           _ => Left "FAIL: exchange failed"

  (outFr, r49) <- checkDifferential "frame_roundtrip" PhPostFrames fnFrameRoundtrip [VBits W64 Signed 777] emptyHeap
  r50 <- case outFr of
           OutReturned (VBits W64 Signed 777) hEnd => assertEq "frame_op stack empty after pop" 0 (length hEnd.frames)
           _ => Left "FAIL: frame_roundtrip failed"

  (outLam, r51) <- checkDifferential "lambda_capture" PhPreDefunc fnLambdaCapture [VBits W64 Signed 19, VBits W64 Signed 23] emptyHeap
  r51b <- case outLam of
            OutReturned (VBits W64 Signed 42) hEnd => assertEq "pre-defunc LAMBDA + APPLY == 42 & 0 leaks" 0 hEnd.liveAllocCount
            _ => Left "FAIL: lambda_capture failed"
  Right [r43, r44, r45, r46, r47, r48, r49, r50, r51, r51b]

checkRewrites : Either String (List String)
checkRewrites = do
  -- 11. Rewrite constant-folding + DCE + switch-folding + SCC `computeFnEffects`
  let fnFolded = optimizeTypedFn fnConstFoldTarget
  (outOrigF, _) <- checkDifferential "const_fold_orig" PhPostFrames fnConstFoldTarget [VBits W64 Signed 9] emptyHeap
  (outOptF, r52) <- checkDifferential "const_fold_opt" PhPostFrames fnFolded [VBits W64 Signed 9] emptyHeap
  r53 <- case (outOrigF, outOptF) of
           (OutReturned (VBits W64 Signed 42) _, OutReturned (VBits W64 Signed 42) _) =>
             assertEq "optimized fn shrinks node count" True (length (lowerToArena fnFolded).nodes < length (lowerToArena fnConstFoldTarget).nodes)
           _ => Left "FAIL: const_fold mismatch"

  let effs = computeFnEffects UOp.Examples.exampleTypeEnv [lowerToArena fnHello, lowerToArena fnExitGuarded, lowerToArena fnKeepOddTRMC, lowerToArena fnConstFoldTarget]
  r54 <- assertEq "computeFnEffects exact 5-bit rows"
           [("hello", effIO), ("exit_guarded", joinEff effCrash effExit), ("keep_odd_trmc", joinEff effCrash effDiverge), ("const_fold_target", pureEff)]
           effs
  Right [r52, r53, r54]

checkStructure : Either String (List String)
checkStructure = do
  -- 12. Negative structural verifier rejections (13 distinct illegal arenas!)
  let vEnv = UOp.Examples.exampleTypeEnv
  r55 <- assertLeftEq "reject cyclic JOIN" (ErrCyclicJoin 1 1) (verifyFn PhPostMemory vEnv [] badCyclicJoin)
  r56 <- assertLeftEq "reject TAIL_CALL in stmts" (ErrTerminatorInStmts OpTailCall 0) (verifyFn PhPostMemory vEnv [] badTermInStmts)
  r57 <- assertLeftEq "reject untrusted UNREACHABLE" (ErrUntrustedUnreachable 0) (verifyFn PhPostMemory vEnv [] badUntrustedUnreachable)
  r58 <- assertLeftEq "reject LAMBDA post-defunc" (ErrPhaseViolation PhPostDefunc OpLambda 2) (verifyFn PhPostDefunc vEnv [] badPhaseLambda)
  r59 <- assertLeftEq "reject consed/duplicate CON" (ErrDuplicateEffectfulStmt 2) (verifyFn PhPostMemory vEnv [] badDuplicateCon)
  r60 <- assertLeftEq "reject non-dominating operand" (ErrOperandNotDominating 1 1 2) (verifyFn PhPostMemory vEnv [] badNonDominatingOperand)
  r61 <- assertLeftEq "reject duplicate nodeId" (ErrDuplicateNodeId 0) (verifyFn PhPostMemory vEnv [] badDuplicateNodeId)
  r62 <- assertLeftAny "reject cyclic region parent tree" (verifyFn PhPostMemory vEnv [] badCyclicRegionTree)
  r63 <- assertLeftEq "reject cyclic pure DAG" (ErrCyclicPureDag 0) (verifyFn PhPostMemory vEnv [] badCyclicPureDag)
  r64 <- assertLeftEq "reject use-before-def stmt order" (ErrUseBeforeDef 3 2 0) (verifyFn PhPostMemory vEnv [] badUseBeforeDef)
  r65 <- assertLeftEq "reject floating OpStore outside stmts" (ErrFloatingStmt OpStore 2) (verifyFn PhPostMemory vEnv [] badFloatingStore)
  r66 <- assertLeftAny "reject forged CastBitcast -> TReuseTok" (verifyFn PhPostMemory vEnv [] badForgedCastToken)
  r67 <- assertLeftEq "reject RgnUpdateBody outer-array breach" (ErrIsolationBreach 1 0) (verifyFn PhPostMemory vEnv [] badIsolationBreach)
  Right [r55, r56, r57, r58, r59, r60, r61, r62, r63, r64, r65, r66, r67]

checkOwnership : Either String (List String)
checkOwnership = do
  -- 13. Negative Perceus linear ownership checker rejections (4 distinct ownership violations!)
  r68 <- assertLeftEq "Perceus reject leaked Owned param" (ErrLeakAtTerminator [0] 0) (verifyPerceus isManagedTy PhPostMemory [] badPerceusLeakOwned)
  r69 <- assertLeftEq "Perceus reject double-use TReuseTok" (ErrUseAfterConsume 1) (verifyPerceus isManagedTy PhPostMemory [] badPerceusDoubleUseToken)
  r70 <- assertLeftEq "Perceus reject DROP on Borrow param" (ErrConsumeBorrowed 0) (verifyPerceus isManagedTy PhPostMemory [] badPerceusConsumeBorrowed)
  r71 <- assertLeftEq "Perceus reject DUP on linear TReuseTok" (ErrDupLinearCapability 1) (verifyPerceus isManagedTy PhPostMemory [] badPerceusDupLinearTok)
  Right [r68, r69, r70, r71]

checkWire : Either String (List String)
checkWire = do
  -- 14. Compact LEB128 + primitive wire codec edge-value round-trips
  let lebCases : List (Nat, Nat)
      lebCases = [(0, 1), (1, 1), (127, 1), (128, 2), (16383, 2), (16384, 3), (2097151, 3), (2097152, 4)]
  r72a <- checkLebCases lebCases
  let bigNat : Nat = 1000000000000000000
  r72b <- assertEq "LEB128 large 60-bit Nat round-trip with trailing bytes"
            (Right (bigNat, [0xAA, 0x55]))
            (decodeNat (encodeNat bigNat ++ [0xAA, 0x55]))
  let intCases : List Integer = [0, 1, -1, 127, -128, 9223372036854775807, -9223372036854775808, 123456789012345678901234567890, -123456789012345678901234567890]
  r72c <- checkIntWireCases intCases
  r72d <- assertEq "wire string round-trip (empty + ASCII + punctuation)"
            (Right ("hello:uir/v1!", [0xFF]))
            (decodeString (encodeString "hello:uir/v1!" ++ [0xFF]))
  r72d2 <- assertEq "ASCII codec escapes quotes, backslashes, newlines, and control chars"
             "\\\"\\\\\\n\\a\\0\\x01"
             (escapeUirString "\"\\\n\a\0\x01")
  let childBeforeParentFn =
        MkFnGraph "codec_order" [(TBool, Owned)] TStr 1
          [ MkUOpNode 0 0 TBool 1 [] (InstParam 0 Owned)
          , MkUOpNode 1 0 TStr  0 [] (InstConst (CStr "a\nb"))
          , MkUOpNode 2 0 TUnit 0 [1] InstReturn
          , MkUOpNode 3 0 TUnit 1 [0] (InstSwitch [(1, 0)] 0)
          ]
          [ MkRegionNode 0 (Just 1) RgnSwitchArm [] [1] 2
          , MkRegionNode 1 Nothing  RgnFnBody    [0] [] 3
          ]
      printedCodec = printFn childBeforeParentFn
      headers = filter (isPrefixOf (unpack "  r") . unpack) (lines printedCodec)
      parentFirst = headers == ["  r1[fn](v0):", "  r0[arm]^r1():"]
      escOk = isInfixOf (unpack "const \"a\\nb\"") (unpack printedCodec)
  r72d3 <- assertEq "ASCII codec prints parent region before child and escapes strings"
             True (parentFirst && escOk)

  -- 15. UIRModule (`UIRM\x01`) wire round-trip & hardware target geometry checks
  let sampleMod = MkUIRModule "hello" [(1, [[], [TInt W64 Signed, TSum 1]])]
                    [lowerToArena fnHello, lowerToArena fnKeepOddTRMC, lowerToArena fnUpdateHeadFBIP]
  modDec <- assertRight "decode UIRModule" (decodeModule (encodeModule sampleMod))
  r72e <- assertEq "UIRModule (UIRM v1) binary wire round-trip exact" True (sampleMod == modDec)
  r72f <- assertEq "DMP pointer-first sort puts TSum/TStr before scalars"
            [(1, TSum 1), (3, TStr), (0, TInt W64 Signed), (2, TF32)]
            (dmpSortFields [(0, TInt W64 Signed), (1, TSum 1), (2, TF32), (3, TStr)])
  r72g <- assertEq "Rangeify tile split (tile=32, idx=100) == (3, 4)" (3, 4) (divModTile 31 100)
  Right [r72a, r72b, r72c, r72d, r72d2, r72d3, r72e, r72f, r72g]
  where
    checkLebCases : List (Nat, Nat) -> Either String String
    checkLebCases [] = Right "PASS: compact LEB128 exact byte lengths & round-trips (0..2^21)"
    checkLebCases ((n, expLen) :: rest) = do
      let enc = encodeNat n
      _ <- assertEq ("LEB128 len(" ++ show n ++ ")") expLen (length enc)
      _ <- assertEq ("LEB128 rt(" ++ show n ++ ")") (Right (n, [0x42])) (decodeNat (enc ++ [0x42]))
      checkLebCases rest

    checkIntWireCases : List Integer -> Either String String
    checkIntWireCases [] = Right "PASS: arbitrary-precision signed Integer wire round-trips"
    checkIntWireCases (n :: rest) = do
      _ <- assertEq ("int wire rt(" ++ show n ++ ")") (Right (n, [0x99])) (decodeInteger (encodeInteger n ++ [0x99]))
      checkIntWireCases rest

runSuite : Either String (List String)
runSuite = do
  primitives <- checkPrimitives
  hostCalls <- checkHostCalls
  cells <- checkCells
  arrays <- checkArrays
  memoAndWait <- checkMemoAndWait
  sharing <- checkSharing
  updates <- checkUpdates
  rewrites <- checkRewrites
  structure <- checkStructure
  ownership <- checkOwnership
  wire <- checkWire
  -- 15b. Hardware IR & type layout contracts
  hwLines <- runHardwareChecks

  -- 16. Small-scope exhaustive differential + wire + rewrite search (5 * 5 * 2 * 4 = 200 cases!)
  searchCount <- runSmallScopeSearch [0, 1, -1, 42, 9223372036854775807] [0, 1, -1, 7, -9223372036854775808] [False, True] [0, 1, -5, 1000]
  r73 <- assertEq "small-scope search 200/200 diff+wire+rewrite cases" 200 searchCount

  -- 17. Pure Idris 2 middle-end passes (Defunc & Layout)
  passLines <- runPassSuite

  Right (primitives ++ hostCalls ++ cells ++ arrays ++ memoAndWait ++ sharing
         ++ updates ++ rewrites ++ structure ++ ownership ++ wire
         ++ [r73] ++ hwLines ++ passLines)

public export
main : IO ()
main = do
  putStrLn "=== idris-llvm Scoped-Region UOp Kernel Verification ==="
  putStrLn ""
  putStrLn "--- Sample lossless .uir output (keep_odd_trmc) ---"
  putStr (printFn (lowerToArena fnKeepOddTRMC))
  putStrLn "--- Contract, Differential, Wire, Ownership & Small-Scope Search Suite ---"
  case runSuite of
    Left err => do
      putStrLn err
      putStrLn "FAILED"
      exitFailure
    Right linesOut => do
      traverse_ putStrLn linesOut
      putStrLn ("ALL " ++ show (length linesOut) ++ " CHECKS (+200 SEARCH CASES + ALL MACHINE-CHECKED PROOFS) PASSED.")
