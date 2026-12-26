-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Closed UOp contracts at the source, binary and physical boundaries.
module UOp.Main

import Data.Either
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import System
import UOp.Arena
import UOp.Bits
import UOp.Check
import UOp.Codec
import UOp.Effects
import UOp.Eval
import UOp.Examples
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.LowerProofs
import UOp.Module
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.Pipeline
import UOp.Pass.ExpandReuse
import UOp.Pass.AegraphTest
import UOp.Pass.DropSpecTest
import UOp.Pass.SoAUnboxTest
import UOp.Pass.DivConstTest
import UOp.Pass.TailTrmcTest
import UOp.Schedule.Test
import UOp.DecideTest
import UOp.Emit.PTX.BlackwellTest
import UOp.Pass.Test
import UOp.Proofs
import UOp.Props
import UOp.Request
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.WireProofs
import UOp.BoundsCheck

%hide UOp.Check.assertEq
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

sums : List (Nat, List (List Ty))
sums = map (\sm => (sm.sumId, sm.ctors)) exampleTypeEnv.sums

checked : String -> Phase -> ClosEnv -> FnGraph -> Either String FnGraph
checked label ph closures g = do
  let m = { sums := sums, closures := closures } (kernelModule g [])
  Because _ <- assertRight (label ++ " is read back as written") (wireModuleRoundtrip m)
  v <- assertRight (label ++ " wire decode") (decodeVerifiedModule ph noImports (encodeModule m))
  _ <- assertEq (label ++ " wire round trip") True (m == v.mod)
  Right g

owned : FnGraph -> Either String (Either OwnershipError ())
owned g = do
  let m = { sums := sums } (kernelModule g [])
  p <- assertRight "pre-ownership linkage" (checkLinked PhPostMemory noImports m)
  Right (() <$ verifyModulePerceus (computeLayouts m targetAppleM6) m p)

-- Exercise the public ingress and final frame verifier on the same image.
compile : ClosEnv -> FnGraph -> Either String UIRModule
compile closures g = do
  source <- assertRight (g.fnName ++ " admit")
              (admitSource noImports (LibraryImage []) g.fnName
                           ({ sums := sums, closures := closures } (kernelModule g [])))
  result <- assertRight g.fnName (runMiddleEnd targetAppleM6 noImports source)
  let m = emissionModule result
  written <- assertRight (g.fnName ++ " physical numbering") (numbered m)
  decoded <- assertRight (g.fnName ++ " physical decode")
               (decodeVerifiedModule PhPostFrames noImports (encodeModule m))
  _ <- assertEq (g.fnName ++ " physical round trip") True (decoded.mod == written)
  Right decoded.mod

invoke : UIRModule -> List Val -> Heap -> Either String EvalOutcome
invoke m args h = case find (\g => g.fnId == m.entry) m.fns of
  Nothing => Left ("missing entry " ++ show m.entry)
  Just g => Right (runFn 256 m.fns g args h)

execute : String -> Phase -> FnGraph -> List Val -> Heap -> Either String (EvalOutcome, String)
execute label ph fn args h = do
  g <- checked label ph [] fn
  case ph of
    PhPostMemory => do
      verdict <- owned g
      assertRight label verdict
    _ => Right ()
  Right (runFn 256 [g] g args h, "PASS: " ++ label ++ " verified wire")

buildList : List Integer -> Heap -> (Val, Heap)
buildList [] h = ((_ ** VPlain 1 0 []), h)
buildList (x :: xs) h =
  let (tl, h1) = buildList xs h
      (a, h2)  = allocCell 1 1 [mkVBits W64 Signed x, tl] h1
  in ((TSum 1 ** VCell a), h2)

readList : Nat -> Val -> Heap -> Either String (List Integer)
readList Z _ _ = Left "readList out of fuel"
readList _ (_ ** VPlain 1 0 []) _ = Right []
readList (S fuel) (_ ** VCell a) h =
  case stateAt a h of
    Right (Live _ (Cell (MkCtorTag 1 1) [Whole (_ ** VBits W64 Signed x), Open ha])) =>
      case peekHole ha h of
        Left f => Left (show f)
        Right tl => map (toSignedWord W64 x ::) (readList fuel tl h)
    Right (Live _ (Cell (MkCtorTag 1 1) [Whole (_ ** VBits W64 Signed x), Whole tl])) => map (toSignedWord W64 x ::) (readList fuel tl h)
    _ => Left ("bad list cell " ++ show a)
readList _ v _ = Left ("unexpected list value: " ++ show v)

i64 : Ty
i64 = TInt W64 Signed

word : UOpId -> RegionId -> Integer -> UOpNode
word id region n = bindNode id (TInt W64 Signed) region [] (InstConst (CBits W64 Signed n))

result : UOpId -> RegionId -> UOpId -> UOpNode
result id region x = (mkTermNode id region [x] InstReturn).node

badCyclicJoin : FnGraph
badCyclicJoin = MkFnGraph 0 "cyclic_join" TUnit 0
  [word 2 0 0, (mkTermNode 3 0 [2] (InstJump 1)).node, (mkTermNode 4 1 [0] (InstJump 1)).node]
  [MkRegionNode 0 Nothing RgnFnBody [] [(0, 1)] [] 3,
   MkRegionNode 1 (Just 0) RgnJoin [MkBlockArg 0 i64 Owned] [] [] 4]

badTermInStmts : FnGraph
badTermInStmts = MkFnGraph 0 "tail" TUnit 0
  [(mkTermNode 0 0 [] (InstTailCall 0)).node, (mkTermNode 1 0 [] InstReturn).node]
  [MkRegionNode 0 Nothing RgnFnBody [] [] [0] 1]

undeclaredCall : FnGraph
undeclaredCall = MkFnGraph 0 "undeclared" TUnit 0
  [(mkTermNode 0 0 [] (InstTailCall 1)).node]
  [MkRegionNode 0 Nothing RgnFnBody [] [] [] 0]

badPhaseLambda : FnGraph
badPhaseLambda = MkFnGraph 0 "residual_lambda" (TClosure 0) 0
  [bindNode 0 TUnit 1 [] (InstConst CUnit), result 1 1 0,
   bindNode 2 (TClosure 0) 0 [] (InstLambda 0 1), result 3 0 2]
  [MkRegionNode 0 Nothing RgnFnBody [] [] [2] 3,
   MkRegionNode 1 (Just 0) RgnLambda [] [] [] 1]

consGraph : List UOpId -> FnGraph
consGraph stmts = MkFnGraph 0 "constructor_order" (TSum 1) 0
  [word 0 0 1, bindNode 1 (TSum 1) 0 [] (InstConst (CAtom 1 0)),
   bindNode 2 (TSum 1) 0 [0, 1] (InstCon 1 1 FreshCell),
   bindNode 3 TUnit 0 [2] (InstDrop DropFull), result 4 0 1]
  [MkRegionNode 0 Nothing RgnFnBody [] [] stmts 4]

badNonDominatingOperand : FnGraph
badNonDominatingOperand = MkFnGraph 0 "nondominating" i64 0
  [bindNode 0 TBool 0 [] (InstConst (CBool True)), word 1 1 7, result 2 1 1,
   result 3 2 1, (mkTermNode 4 0 [0] (InstSwitch [(1, 1)] 2)).node]
  [MkRegionNode 0 Nothing RgnFnBody [] [] [] 4,
   MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] 2,
   MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [] 3]

badDuplicateNodeId : FnGraph
badDuplicateNodeId = MkFnGraph 0 "duplicate" i64 0 [word 0 0 1, word 0 0 2, result 1 0 0]
  [MkRegionNode 0 Nothing RgnFnBody [] [] [] 1]

badCyclicRegionTree : FnGraph
badCyclicRegionTree = MkFnGraph 0 "cyclic_tree" i64 0
  [word 0 0 0, result 1 0 0, result 2 1 0, result 3 2 0]
  [MkRegionNode 0 Nothing RgnFnBody [] [] [] 1,
   MkRegionNode 1 (Just 2) RgnSwitchArm [] [] [] 2,
   MkRegionNode 2 (Just 1) RgnSwitchArm [] [] [] 3]

badCyclicPureDag : FnGraph
badCyclicPureDag = MkFnGraph 0 "cyclic_recipe" i64 0
  [bindNode 0 (TInt W64 Signed) 0 [0, 0] (InstAlu AluAdd), result 1 0 0]
  [MkRegionNode 0 Nothing RgnFnBody [] [] [] 1]

badFloatingStore : FnGraph
badFloatingStore = MkFnGraph 0 "floating_store" (TLArray 1 i64) 0
  [word 1 0 0, bindNode 2 TUnit 0 [0, 1, 1] InstStore, result 3 0 0]
  [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TLArray 1 i64) Owned] [] [] 3]

badForgedCastToken : FnGraph
badForgedCastToken = MkFnGraph 0 "invalid_token" TReuseTok 0
  [bindNode 1 TReuseTok 0 [0] (InstCast CastBitcast), result 2 0 1]
  [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 1) Owned] [] [] 2]

badIsolationBreach : FnGraph
badIsolationBreach = MkFnGraph 0 "isolation" (TLArray 1 i64) 0
  [word 1 0 0, bindNode 3 (TInt W64 Signed) 1 [0, 1] InstLoad, result 4 1 3,
   bindNode 5 TUnit 0 [0, 1] (InstArrayUpdate 1), result 6 0 0]
  [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TLArray 1 i64) Owned] [] [5] 6,
   MkRegionNode 1 (Just 0) RgnUpdateBody [MkBlockArg 2 i64 Owned] [] [3] 4]

-- Structural linkage must succeed before checking the linear ledger.
badPerceusLeakOwned : FnGraph
badPerceusLeakOwned = MkFnGraph 0 "leak" i64 0 [word 1 0 0, result 2 0 1]
  [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 1) Owned] [] [] 2]

badPerceusConsumeBorrowed : FnGraph
badPerceusConsumeBorrowed = MkFnGraph 0 "release_borrow" TUnit 0
  [bindNode 1 TUnit 0 [0] (InstDrop DropFull), (mkTermNode 2 0 [] InstReturn).node]
  [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 1) Borrow] [] [1] 2]

misusedToken : UOpNode -> FnGraph
misusedToken step = MkFnGraph 0 "token" TUnit 0
  [bindNode 1 TReuseTok 0 [0] (InstReset ReleaseFields),
   step, bindNode 3 TUnit 0 [1] (InstDrop DropMaybeToken),
   (mkTermNode 4 0 [] InstReturn).node]
  [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 1) Owned] [] [1, 2, 3] 4]

-- The observer receives an already-running suspension. Re-entry must
-- crash before reading a value, without an illegal capture of itself.
forceBusy : FnGraph
forceBusy = MkFnGraph 0 "force_busy" (TInt W64 Signed) 0
  [bindNode 1 (TInt W64 Signed) 0 [0] (InstMemoForce (MkLoc "busy" 1 2)),
   (mkTermNode 2 0 [1] InstReturn).node]
  [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TMemo (TInt W64 Signed)) Borrow] [] [1] 2]

-- Small-scope exhaustive search over generated arithmetic/control/rewrite programs

genSearchFn : Integer -> Integer -> Bool -> TypedFn UOp.Examples.exampleTypeEnv [] [] PhPreDefunc
genSearchFn a b flag = MkTypedFn 0 "gen_search" [(TInt W64 Signed, Borrow)] (TInt W64 Signed) $
  SLet (EConst (CBits W64 Signed (maskBits W64 a))) $
  SLet (EConst (CBits W64 Signed (maskBits W64 b))) $
  SLet (EAluBin AluAdd (There (There Here)) (There Here) (TInt W64 Signed)) $
  SLet (EAluBin AluXor Here (There Here) (TInt W64 Signed)) $
  SLet (EConst (CBool flag)) $
  SLet (EWhere (TInt W64 Signed) Here (There (There Here)) (There Here)) $
  TReturn Here

arithmetic : (Integer, Integer, Bool) -> Either String Nat
arithmetic (a, b, fl) = do
  g <- checked "gen" PhPreDefunc [] (lowerToArena (genSearchFn a b fl))
  m <- compile [] g
  let probes : List Integer = [0, 1, -5, 1000]
  for_ probes $ \x => do
    let totalBits = bitAdd W64 x a
        expected = if fl then totalBits else bitXor W64 totalBits b
    out <- invoke m [mkVBits W64 Signed x] emptyHeap
    case out of
      OutReturned (_ ** VBits W64 Signed v) h =>
        () <$ assertEq ("arithmetic " ++ show (a, b, fl, x)) (expected, 0) (rawBits v, h.liveAllocCount)
      _ => Left "FAIL: arithmetic search did not return a signed word"
  Right (length probes)

runHardwareChecks : Either String (List String)
runHardwareChecks = do
  let mxf4BlockTy : Ty = TVec 16 (TPacked4 P4E2M1)
  r72i <- assertEq "TVec 16 (TPacked4 P4E2M1) layout == 16 bytes" (the Nat 16) (tySizeAlign mxf4BlockTy).byteSize
  r72j <- assertEq "AluLop3 0xEA eval ((a & b) | c)" (Right (the Integer 0xC0FF))
            (map number (evalPure 0 (TInt W32 Unsigned) (InstAlu (AluLop3 0xEA)) (map (mkVBits W32 Unsigned) [0xF0F0, 0xCCCC, 0x00FF])))
  r72k <- assertEq "shuffle and sync stay scheduled" True
            (all (\op => opRole op == RoleStmt && not (opCanHashCons op)) [OpShuffle,OpSync])
  let hwFn = MkFnGraph 0 "hardware_wire" TF32 0
        [ bindNode 4 (TInt W32 Unsigned) 0 [3, 3, 3] (InstAlu (AluLop3 0xEA))
        , bindNode 5 TF32 0 [2, 4] (InstShuffle ShflXor)
        , bindNode 6 TUnit 0 [] (InstSync ArriveCta)
        , (mkTermNode 7 0 [5] InstReturn).node
        ]
        [MkRegionNode 0 Nothing RgnFnBody
          [MkBlockArg 0 mxf4BlockTy Borrow, MkBlockArg 1 mxf4BlockTy Borrow,
           MkBlockArg 2 TF32 Borrow, MkBlockArg 3 (TInt W32 Unsigned) Borrow] [] [5,6] 7]
  hwDec <- checked "hardware" PhPostDefunc [] hwFn
  r72l <- assertEq "shuffle/sync/lop3/vector wire round trip" True (hwFn == hwDec)
  let bytes = map (cast {to = Bits8}) (the (List Nat) [0..255])
      sig = encodeNode (bodiesOf emptyBound []) (bindNode 6 TUnit 0 [] (InstSync ArriveCta))
  r72m <- assertEq "synchronization ABI is closed" [0,1,2,3,4]
           (map syncCode (mapMaybe syncFromCode bytes))
  r72n <- assertEq "retired barrier and malformed rendezvous refuse" True
           (all (\raw => case decodeNode Nothing raw of Left _ => True; _ => False)
             [take 1 sig ++ [28] ++ drop 2 sig, take 4 sig, take 4 sig ++ [5] ++ drop 5 sig])
  r72o <- assertEq "target bytes and tombstones" (map (cast {to = Bits8}) (the (List Nat) ([0..14] ++ [16,19,21,22,23])))
           (map concreteTargetCode (mapMaybe concreteTargetFromCode bytes))
  Right [r72i, r72j, r72k, r72l, r72m, r72n, r72o]

checkPrimitives : Either String (List String)
checkPrimitives = do
  let 0 _ : NoDup UOp.Op.allOps = UOp.Proofs.allOpsNoDup
  r0 <- assertEq "closed opcode count" 38 (length UOp.Op.allOps)
  r2 <- assertEq "W8 unsigned wrap 255 + 1 == 0" 0 (bitAdd W8 255 1)
  r3 <- assertEq "W8 signed INT_MIN / -1 wraps to (INT_MIN, 0)" (128, 0) (bitEuclidDivMod W8 128 255)
  r4 <- assertEq "W64 Euclidean mod (-7) 3 == 2" 2 (bitEuclidMod W64 (-7) 3)
  r5 <- assertEq "W8 signed shift negative reverses dir (8 << -1 == 4)" 4 (bitShl W8 Signed 8 (-1))
  r6 <- assertEq "Unicode scalar rejects surrogate 0xD800" 0 (intToCharCode W32 Unsigned 0xD800)
  r7 <- assertEq "Unicode scalar accepts 'A' (65)" 65 (intToCharCode W32 Unsigned 65)
  r8 <- assertEq "IEEE-754 -0.0 /= +0.0 under eqF64Bits" False (eqF64Bits f64PosZeroBits f64NegZeroBits)
  r9 <- assertEq "IEEE-754 finite(+0.0) == True, finite(+Inf) == False" (True, False) (isFiniteF64Bits f64PosZeroBits, isFiniteF64Bits f64PosInfBits)
  Right [r0, r2, r3, r4, r5, r6, r7, r8, r9]

checkHostCalls : Either String (List String)
checkHostCalls = do
  (outHello, r11) <- execute "hello" PhPostFrames fnHello [] emptyHeap
  r12 <- case outHello of
           OutReturned (_ ** VUnit) h =>
             assertEq "hello stdout & 0 leaks" (["hello\n"], 0) (heapStdout h, h.liveAllocCount)
           _ => Left "FAIL: hello unexpected outcome"

  (outEx42, r13) <- execute "exit(42)" PhPostFrames (lowerToArena fnExitGuarded) [mkVBits W64 Signed 42] emptyHeap
  r14 <- case outEx42 of
           OutExited 42 h => assertEq "exit(42) 0 leaks" 0 h.liveAllocCount
           _ => Left "FAIL: exit(42) failed"
  (outEx300, r15) <- execute "exit(300)" PhPostFrames (lowerToArena fnExitGuarded) [mkVBits W64 Signed 300] emptyHeap
  r16 <- case outEx300 of
           OutCrashed CrashExitStatusOutOfRange _ _ => Right "PASS: exit(300) crashed ExitStatusOutOfRange"
           _ => Left "FAIL: exit(300) did not crash"
  Right [r11, r12, r13, r14, r15, r16]

checkCells : Either String (List String)
checkCells = do
  let (cellU, hU0) = allocCell 1 1 [mkVBits W64 Signed 10, (_ ** VPlain 1 0 [])] emptyHeap
  (outFbipU, r17) <- execute "fbip_unique" PhPostMemory (lowerToArena fnUpdateHeadFBIP) [(TSum 1 ** VCell cellU), mkVBits W64 Signed 99] hU0
  r18 <- case outFbipU of
           OutReturned (_ ** VCell resA) hEnd => do
             _ <- assertEq "fbip unique reuses exact addr" cellU resA
             _ <- assertEq "fbip unique 0 new allocs" hU0.allocsMade hEnd.allocsMade
             hDrop <- assertRight "drop fbip unique" (dropVal VDFull (TSum 1 ** VCell resA) hEnd)
             assertEq "fbip unique 0 leaks" 0 hDrop.liveAllocCount
           _ => Left "FAIL: fbip unique failed"

  let (cellS, hS0) = allocCell 1 1 [mkVBits W64 Signed 10, (_ ** VPlain 1 0 [])] emptyHeap
  hS1 <- assertRight "dup shared cell" (dupVal (TSum 1 ** VCell cellS) hS0)
  (outFbipS, r19) <- execute "fbip_shared" PhPostMemory (lowerToArena fnUpdateHeadFBIP) [(TSum 1 ** VCell cellS), mkVBits W64 Signed 99] hS1
  r20 <- case outFbipS of
           OutReturned (_ ** VCell resA) hEnd => do
             _ <- assertEq "fbip shared allocates fresh" True (resA /= cellS)
             hD1 <- assertRight "drop new" (dropVal VDFull (TSum 1 ** VCell resA) hEnd)
             hD2 <- assertRight "drop orig" (dropVal VDFull (TSum 1 ** VCell cellS) hD1)
             assertEq "fbip shared 0 leaks" 0 hD2.liveAllocCount
           _ => Left "FAIL: fbip shared failed"

  let (inList, hT0) = buildList [1, 2, 3, 4, 5, 6, 7] emptyHeap
  (outTrmc, r21) <- execute "keep_odd_trmc" PhPostTRMC (lowerToArena fnKeepOddTRMC) [inList] hT0
  r22 <- case outTrmc of
           OutReturned outList hEnd => do
             xs <- readList 32 outList hEnd
             _  <- assertEq "keepOdd [1..7] == [1,3,5,7]" [1, 3, 5, 7] xs
             hD1 <- assertRight "drop outList" (dropVal VDFull outList hEnd)
             hD2 <- assertRight "drop inList" (dropVal VDFull inList hD1)
             assertEq "keepOdd TRMC 0 leaks" 0 hD2.liveAllocCount
           _ => Left "FAIL: keepOdd TRMC failed"
  Right [r17, r18, r19, r20, r21, r22]

checkArrays : Either String (List String)
checkArrays = do
  let (arrId, hSw0) = allocArray (map (word W64 Signed) [10, 20, 30]) emptyHeap
  (outSwap, r23) <- execute "swap_larray" PhPostMemory (lowerToArena fnSwapLArray) [(TLArray 1 i64 ** VArray OfArray arrId), mkVBits W64 Signed 0, mkVBits W64 Signed 2] hSw0
  r24 <- case outSwap of
           OutReturned arr@(_ ** VArray _ _) hEnd => do
             _ <- assertEq "swap 0 allocs & 0 RC ops" (hSw0.allocsMade, 0) (hEnd.allocsMade, hEnd.rcOpsCount)
             hDrop <- assertRight "drop swapped arr" (dropVal VDFull arr hEnd)
             assertEq "swap 0 leaks" 0 hDrop.liveAllocCount
           _ => Left "FAIL: swap failed"

  (outArr4, r25) <- execute "array_build(4)" PhPostDefunc (lowerToArena fnBuildDoubled) [mkVBits W64 Signed 4] emptyHeap
  r26 <- case outArr4 of
           OutReturned arr@(TArray _ _ ** _) hEnd => do
             hDrop <- assertRight "drop arr4" (dropVal VDFull arr hEnd)
             assertEq "array_build(4) 0 leaks" 0 hDrop.liveAllocCount
           _ => Left "FAIL: array_build(4) failed"

  (outArr0, r27) <- execute "array_build(0)" PhPostDefunc (lowerToArena fnBuildDoubled) [mkVBits W64 Signed 0] emptyHeap
  r28 <- case outArr0 of
           OutReturned arr@(TArray _ _ ** _) hEnd => do
             hDrop <- assertRight "drop arr0" (dropVal VDFull arr hEnd)
             assertEq "array_build(0) 0 leaks" 0 hDrop.liveAllocCount
           _ => Left "FAIL: array_build(0) failed"

  (OutReturned base hV0, _) <- execute "array_build(6)" PhPostDefunc (lowerToArena fnBuildDoubled) [mkVBits W64 Signed 6] emptyHeap
    | _ => Left "FAIL: array_build(6) failed"
  (outView, r29) <- execute "strided_view(2)" PhPostDefunc (lowerToArena fnStridedViewLookup) [base, mkVBits W64 Signed 2] hV0
  r30 <- case outView of
           OutReturned (_ ** VBits W64 Signed x) hEnd =>
             if rawBits x == 10 then do
               hDrop <- assertRight "drop view base" (dropVal VDFull base hEnd)
               assertEq "strided_view(2) == 10 & 0 leaks" 0 hDrop.liveAllocCount
             else Left ("FAIL: strided_view(2) returned " ++ show (rawBits x))
           _ => Left "FAIL: strided_view(2) failed"
  Right [r23, r24, r25, r26, r27, r28, r29, r30]

checkMemoAndStrings : Either String (List String)
checkMemoAndStrings = do
  delayed <- checked "memo" PhPreDefunc [] (lowerToArena fnMemo)
  m <- compile [] delayed
  outMemo <- invoke m [mkVBits W64 Signed 32] emptyHeap
  r31 <- case outMemo of
    OutReturned (_ ** VBits W64 Signed x) hEnd =>
      if rawBits x == 42 then
        assertEq "suspension lowered, returned 42 and released" (False, 0)
          (any (\n => elem n.op [OpMemoForce, OpMemoDelay]) (concatMap (.nodes) m.fns), hEnd.liveAllocCount)
      else Left ("FAIL: lowered memo returned " ++ show (rawBits x))
    _ => Left "FAIL: lowered memo did not return 42"
  let (busyAddr, busy) = allocMemo {t = i64} Forcing emptyHeap
  (outBusy, _) <- execute "force_busy" PhPreDefunc forceBusy [(_ ** VMemo busyAddr)] busy
  r32 <- case outBusy of
    OutCrashed CrashSuspensionForcedItself _ _ => Right "PASS: recursive force rejected"
    _ => Left "FAIL: recursive force did not crash"

  (outStr, r33) <- execute "build_greeting" PhPostMemory (lowerToArena fnBuildGreeting) [mkVBits W64 Signed 7] emptyHeap
  r34 <- case outStr of
           OutReturned v hEnd => assertEq "str_put, 0 leaks" ((_ ** VStr (unpack "count=7!")), 0) (v, hEnd.liveAllocCount)
           _ => Left "FAIL: build_greeting failed"

  Right [r31, r32, r33, r34]

checkSharing : Either String (List String)
checkSharing = do
  let gCons = lowerToArena fnScopedConsDemo
  _ <- assertRight "verify scoped_cons_demo" (verifyFn PhPostDefunc exampleTypeEnv [] [] gCons)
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
  let (cElem, hUp0) = allocCell 1 1 [mkVBits W64 Signed 5, (_ ** VPlain 1 0 [])] emptyHeap
  let (arrUp, hUp1) = allocArray {e = TSum 1} [VCell cElem] hUp0
  (outUpd, r43) <- execute "array_update" PhPostMemory (lowerToArena fnArrayUpdateInPlace) [(TLArray 1 (TSum 1) ** VArray OfArray arrUp), mkVBits W64 Signed 0] hUp1
  r44 <- case outUpd of
           OutReturned arr@(_ ** VArray _ _) hEnd => do
             _ <- assertEq "array_update 0 new allocs" hUp1.allocsMade hEnd.allocsMade
             hDrop <- assertRight "drop updated arr" (dropVal VDFull arr hEnd)
             assertEq "array_update 0 leaks" 0 hDrop.liveAllocCount
           _ => Left "FAIL: array_update failed"

  (outRed, r45) <- execute "reduce(5)" PhPostArrays (lowerToArena fnReduceSum) [mkVBits W64 Signed 5] emptyHeap
  r46 <- case outRed of
           OutReturned (_ ** VBits W64 Signed x) hEnd =>
             if rawBits x == 10 then assertEq "reduce(5) == 10 & 0 leaks" 0 hEnd.liveAllocCount
             else Left ("FAIL: reduce(5) returned " ++ show (rawBits x))
           _ => Left "FAIL: reduce(5) failed"

  let (cOld, hEx0) = allocCell 1 1 [mkVBits W64 Signed 1, (_ ** VPlain 1 0 [])] emptyHeap
  let (cNew, hEx1) = allocCell 1 1 [mkVBits W64 Signed 2, (_ ** VPlain 1 0 [])] hEx0
  let (arrEx, hEx2) = allocArray {e = TSum 1} [VCell cOld] hEx1
  (outEx, r47) <- execute "exchange_slot" PhPostMemory fnExchangeSlot [(TLArray 1 (TSum 1) ** VArray OfArray arrEx), mkVBits W64 Signed 0, (TSum 1 ** VCell cNew)] hEx2
  r48 <- case outEx of
           OutReturned arr@(_ ** VArray _ _) hEnd => do
             hDrop <- assertRight "drop exchanged arr" (dropVal VDFull arr hEnd)
             assertEq "exchange + explicit drop 0 leaks" 0 hDrop.liveAllocCount
           _ => Left "FAIL: exchange failed"

  (outFr, r49) <- execute "frame_roundtrip" PhPostFrames (lowerToArena fnFrameRoundtrip) [mkVBits W64 Signed 777] emptyHeap
  r50 <- case outFr of
           OutReturned (_ ** VBits W64 Signed x) hEnd =>
             if rawBits x == 777 then assertEq "frame_op stack empty after pop" 0 (length hEnd.frames)
             else Left ("FAIL: frame_roundtrip returned " ++ show (rawBits x))
           _ => Left "FAIL: frame_roundtrip failed"

  lam <- checked "lambda" PhPreDefunc exampleClosEnv (lowerToArena fnLambdaCapture)
  program <- compile exampleClosEnv lam
  r51 <- assertEq "closure family discharged" [] program.closures
  apart <- checked "isolated" PhPreDefunc exampleClosEnv (lowerToArena fnIsolatedOuterConst) >>= compile exampleClosEnv
  outApart <- invoke apart [mkVBits W64 Signed 9] emptyHeap
  r51c <- case outApart of
            OutReturned (_ ** VBits W64 Signed x) hEnd =>
              assertEq "isolated regions keep their own constants" (39, 0) (rawBits x, hEnd.liveAllocCount)
            _ => Left "FAIL: isolated_outer_const failed"
  outLam <- invoke program [mkVBits W64 Signed 19, mkVBits W64 Signed 23] emptyHeap
  r51b <- case outLam of
            OutReturned (_ ** VBits W64 Signed x) hEnd =>
              if rawBits x == 42 then assertEq "lowered LAMBDA + APPLY == 42 & 0 leaks" 0 hEnd.liveAllocCount
              else Left ("FAIL: lambda_capture returned " ++ show (rawBits x))
            _ => Left "FAIL: lambda_capture failed"
  Right [r43, r44, r45, r46, r47, r48, r49, r50, r51, r51b, r51c]

checkRewrites : Either String (List String)
checkRewrites = do
  let g = lowerToArena fnConstFoldTarget
      replay = \name => let f = { fnName := name } g
                            graph = { sums := sums } (kernelModule f [])
                        in decodeRequest targetAppleM6
                             (encodeRequestHeader targetAppleM6 "test" graph ++ encodeFnBody (moduleBodies graph) f)
  batch <- assertLeftEq "a retired batch symbol cannot dispatch or fall back"
             (ErrUnboundPlacement "idris_batch_0") (replay "idris_batch_0")
  home <- assertLeftEq "a retired home symbol cannot dispatch or fall back"
            (ErrUnboundPlacement "idris_at_home_1") (replay "idris_at_home_1")
  _ <- assertRight "user names containing placement text remain ordinary" (replay "idr_idris_batch_0")
  m <- compile [] g
  out <- invoke m [mkVBits W64 Signed 9] emptyHeap
  OutReturned (_ ** VBits W64 Signed x) _ <- pure out
    | _ => Left "FAIL: expected folded 42"
  _ <- assertEq "folded value == 42" 42 (rawBits x)
  r53 <- assertEq "constant selection eliminates ALU and control" False
    (any (\n => elem n.op [OpAlu, OpSwitch]) (concatMap (.nodes) m.fns))
  fenced <- compile [] (lowerToArena fnBarrierNoStaleField)
  r53b <- assertEq "a field is read again after a fence" 2
    (count (\n => n.op == OpField) (concatMap (.nodes) fenced.fns))
  r54 <- assertEq "intrinsic effects preserve I/O, exit, failure and arithmetic"
    [effIO, effExit, effCrash, pureEff]
    (map localEffects [InstExtCall (BuiltinCall SymIoPutStr), InstExtCall (BuiltinCall SymExit),
       InstGuard GuardNonZero CrashDivisionByZero (MkLoc "divide" 1 1), InstAlu AluAdd])
  Right [batch, home, r53, r53b, r54]

reject : {0 ph : Phase} -> {0 tenv : TypeEnv} -> {0 cenv : ClosEnv} -> {0 sigs : List FnSig} ->
         String -> VerifyError -> Either VerifyError (VerifiedFn ph tenv cenv sigs) -> Either String String
reject label err (Left (ErrInFunction _ why)) = assertEq label err why
reject label err other = assertLeftEq label err other

checkStructure : Either String (List String)
checkStructure = do
  -- Link all declarations while isolating each structural error.
  let vEnv = UOp.Examples.exampleTypeEnv
  r55 <- reject "reject cyclic JOIN" (ErrBadJumpTarget 1 1) (verifyFn PhPostMemory vEnv [] [] badCyclicJoin)
  r56 <- reject "reject TAIL_CALL in stmts" (ErrTerminatorInStmts OpTailCall 0) (verifyFn PhPostMemory vEnv [] [graphSignature badTermInStmts] badTermInStmts)
  r57 <- reject "reject undeclared call" (ErrTypeMismatch 0 (TCRUnknownCallee 1)) (verifyFn PhPostMemory vEnv [] [] undeclaredCall)
  r58 <- reject "reject LAMBDA post-defunc" (ErrOpenType (TClosure 0)) (verifyFn PhPostDefunc vEnv [] [] badPhaseLambda)
  r59 <- reject "reject consed/duplicate CON" (ErrDuplicateEffectfulStmt 2) (verifyFn PhPostMemory vEnv [] [] (consGraph [2, 2, 3]))
  r60 <- reject "reject non-dominating operand" (ErrOperandNotDominating 1 1 2) (verifyFn PhPostMemory vEnv [] [] badNonDominatingOperand)
  r61 <- reject "reject duplicate nodeId" (ErrDuplicateNodeId 0) (verifyFn PhPostMemory vEnv [] [] badDuplicateNodeId)
  r62 <- assertLeftAny "reject cyclic region parent tree" (verifyFn PhPostMemory vEnv [] [] badCyclicRegionTree)
  r63 <- reject "reject cyclic pure DAG" (ErrCyclicPureDag 0) (verifyFn PhPostMemory vEnv [] [] badCyclicPureDag)
  r64 <- reject "reject use-before-def stmt order" (ErrUseBeforeDef 3 2 0) (verifyFn PhPostMemory vEnv [] [] (consGraph [3, 2]))
  r65 <- reject "reject floating OpStore outside stmts" (ErrFloatingStmt OpStore 2) (verifyFn PhPostMemory vEnv [] [] badFloatingStore)
  r66 <- assertLeftAny "reject forged CastBitcast -> TReuseTok" (verifyFn PhPostMemory vEnv [] [] badForgedCastToken)
  r67 <- reject "reject RgnUpdateBody outer-array breach" (ErrOperandNotDominating 0 0 1) (verifyFn PhPostMemory vEnv [] [] badIsolationBreach)
  Right [r55, r56, r57, r58, r59, r60, r61, r62, r63, r64, r65, r66, r67]

||| All modules of up to three functions that each make one call, with ids at
||| and past the end of the numbering. One is accepted exactly when its functions
||| are issued and distinct, and the entry and every callee are among them. Its
||| names alone make a file, which has no ids: that is read exactly when the names
||| are distinct and hold the entry and every callee. An id is then a place.
checkLinkage : Either String (List String)
checkLinkage = do
  let calls = [(fn, callee) | fn <- ids, callee <- ids]
  traverse_ judge [(entry, end, rows) | end <- [0..3], entry <- ids, n <- the (List Nat) [0..3], rows <- traverse (const calls) (replicate n ())]
  let good = file 2 [(1, 2), (2, 0), (0, 0)]
      others = filter (/= wireVersion) (map cast (the (List Nat) [0..255]))
  cut <- assertEq "no beginning of a file is read" [] (filter (\n => isRight (decodeModule (take n good))) [0 .. minus (length good) 1])
  more <- assertLeftEq "no byte may follow a file" (ErrTrailingBytes ContainerModule) (decodeModule (good ++ [0]))
  other <- assertEq "no other version is read" True
    (all (\v => decodeModule (take 4 good ++ v :: drop 5 good) == Left (ErrBadMagic ContainerModule)) others)
  Right ["PASS: a module links exactly when every id names one of its functions",
         "PASS: a file is read exactly when every name in it is one function", cut, more, other]
  where
    ids : List FnId
    ids = [0, 1, 2]

    graph : FnId -> FnId -> FnId -> FnGraph
    graph name fn callee = MkFnGraph fn ("f" ++ show name) TUnit 0
      [(mkTermNode 0 0 [] (InstTailCall callee)).node] [MkRegionNode 0 Nothing RgnFnBody [] [] [] 0]

    file : FnId -> List (FnId, FnId) -> List Bits8
    file entry rows =
      let names = bodiesOf (boundAt 3) (map (\fn => graph fn fn fn) ids)
      in uirModMagic ++ encodeFnRef names entry ++ encodeList encodeSumDecl [] ++ encodeList encodeClosSig []
           ++ encodeList (\(fn, callee) => encodeFnBody names (graph fn fn callee)) rows

    judge : (FnId, Nat, List (FnId, FnId)) -> Either String ()
    judge (entry, end, rows) =
      let names = map fst rows
          whole = nub names == names && all (\fn => elem fn names) (entry :: map snd rows)
          linked = whole && all (within (boundAt end)) names
          numberedBy = \place, bound => MkUIRModule (place entry) bound [] [] (map (\(fn, callee) => graph fn (place fn) (place callee)) rows)
          read = numberedBy (\fn => idAt (length (takeWhile (/= fn) names))) (boundAt (length rows))
      in unless (isRight (verifyModule PhPostTRMC noImports (numberedBy id (boundAt end))) == linked
                 && either (const Nothing) Just (decodeModule (file entry rows)) == (if whole then Just read else Nothing)) $
           Left ("FAIL: linkage of entry " ++ show entry ++ ", end " ++ show end ++ ", calls " ++ show rows)

checkOwnership : Either String (List String)
checkOwnership = do
  leaked <- owned badPerceusLeakOwned
  twice <- owned (misusedToken (bindNode 2 TUnit 0 [1] (InstDrop DropMaybeToken)))
  borrowed <- owned badPerceusConsumeBorrowed
  let linearGraph = misusedToken (bindNode 2 TUnit 0 [1] InstDup)
      linearMod = { sums := sums } (kernelModule linearGraph [])
  sequence [assertLeftEq "reject leaked owner" (ErrOwnershipInFunction "leak" (ErrLeakAtTerminator [0] 0)) leaked,
            assertLeftEq "reject double-use token" (ErrOwnershipInFunction "token" (ErrUseAfterConsume 1)) twice,
            assertLeftEq "reject release of borrow" (ErrOwnershipInFunction "release_borrow" (ErrConsumeBorrowed 0)) borrowed,
            assertLeftEq "reject copy of token" (ErrInFunction "token" (ErrTypeMismatch 2 (TCRDupStrictlyLinear TReuseTok))) (checkLinked PhPostMemory noImports linearMod)]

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


checkWire : Either String (List String)
checkWire = do
  let lebCases : List (Nat, Nat)
      lebCases = [(0, 1), (1, 1), (127, 1), (128, 2), (16383, 2), (16384, 3), (2097151, 3), (2097152, 4)]
  r72a <- checkLebCases lebCases
  let bigNat : Nat = 1000000000000000000
  r72b <- assertEq "LEB128 large 60-bit Nat round-trip with trailing bytes"
            (Right (bigNat, [0xAA, 0x55]))
            (decodeNat (encodeNat bigNat ++ [0xAA, 0x55]))
  let intCases : List Integer = [0, 1, -1, 127, -128, 9223372036854775807, -9223372036854775808, 123456789012345678901234567890, -123456789012345678901234567890]
  r72c <- checkIntWireCases intCases
  r72d <- assertEq "wire string preserves punctuation and suffix"
            (Right ("hello:uir/v1!", [0xFF]))
            (decodeString (encodeString "hello:uir/v1!" ++ [0xFF]))
  r72d2 <- assertEq "ASCII codec escapes quotes, backslashes, newlines, and control chars"
             "\\\"\\\\\\n\\a\\0\\x01"
             (escapeUirString "\"\\\n\a\0\x01")
  let childBeforeParentFn = MkFnGraph 0 "codec_order" TStr 1
          [ bindNode 1 TStr 0 [] (InstConst (CStr "a\nb"))
          , (mkTermNode 2 0 [1] InstReturn).node
          , (mkTermNode 3 1 [0] (InstSwitch [(1, 0)] 0)).node
          ]
          [ MkRegionNode 0 (Just 1) RgnSwitchArm [] [] [] 2
          , MkRegionNode 1 Nothing RgnFnBody [MkBlockArg 0 TBool Owned] [] [] 3
          ]
      printedCodec = printFn childBeforeParentFn
      headers = filter (isPrefixOf (unpack "  r") . unpack) (lines printedCodec)
      parentFirst = headers == ["  r1[fn](v0 : own bool):", "  r0[arm]^r1():"]
      escOk = isInfixOf (unpack "const \"a\\nb\"") (unpack printedCodec)
  r72d3 <- assertEq "ASCII codec prints parent region before child and escapes strings"
             True (parentFirst && escOk)

  let sampleMod = { sums := sums } $ kernelModule fnHello [lowerToArena fnKeepOddTRMC, lowerToArena fnUpdateHeadFBIP]
  modDec <- assertRight "UIRModule wire decode" (decodeVerifiedModule PhPostTRMC noImports (encodeModule sampleMod))
  r72e <- assertEq "UIRModule verified wire round trip" True (sampleMod == modDec.mod)
  _ <- assertRight "constants at the edges of their types are read back as written" $
         traverse_ (\c => map (const ()) (wireConstRoundtrip c))
           [ CBig 0, CBig (-1), CBig 18446744073709551616, CBig (-18446744073709551616)
           , CBits W64 Unsigned 18446744073709551615, CF64 0, CF64 0xFFFFFFFFFFFFFFFF, CFin 0xFFFFFFFFFFFFFFFF 0
           , CChar '\0', CChar '\xD7FF', CChar '\xE000', CChar '\x10FFFF', CStr "", CStr "a\0\xE000\x10FFFF" ]
  r72f <- assertEq "DMP pointer-first sort puts TSum/TStr before scalars"
            [(1, TSum 1), (3, TStr), (0, TInt W64 Signed), (2, TF32)]
            (sortFieldsWithReprs (const Nothing) isDmpPtrTy [(0, TInt W64 Signed), (1, TSum 1), (2, TF32), (3, TStr)])
  let sp = divModTile 31 100
  r72g <- assertEq "Rangeify tile split (tile=32, idx=100) == (3, 4)" (3, 4) (sp.blockIdx, finToNat sp.laneIdx)
  Right [r72a, r72b, r72c, r72d, r72d2, r72d3, r72e, r72f, r72g]

contracts : Either String (List String)
contracts = do
  counts <- traverse arithmetic
              [(a, b, f) | a <- [0, 1, -1, 42, 9223372036854775807],
                           b <- [0, 1, -1, 7, -9223372036854775808], f <- [False, True]]
  pure <$> assertEq "200 arithmetic inputs through the physical module" 200 (sum counts)

run : Nat -> List (Lazy (Either String (List String))) -> IO ()
run count [] = putStrLn ("ALL " ++ show count ++ " UOP CONTRACT CHECKS PASSED")
run count (group :: groups) = case force group of
  Left err => do putStrLn err; exitFailure
  Right reports => do
    traverse_ putStrLn reports
    run (count + length reports) groups

main : IO ()
main = do
  putStrLn "=== idris-llvm Scoped-Region UOp Kernel Verification ==="
  putStrLn ""
  putStrLn "--- Lowered keep_odd_trmc ---"
  putStr (printFn (lowerToArena fnKeepOddTRMC))
  Right ok <- runBoundsCheck | Left err => die ("FAIL: UOp core bounds\n" ++ err)
  putStrLn ok
  run 1
    [Delay checkPrimitives,
     Delay checkHostCalls,
     Delay checkCells,
     Delay checkArrays,
     Delay checkMemoAndStrings,
     Delay checkSharing,
     Delay checkUpdates,
     Delay checkRewrites,
     Delay checkStructure,
     Delay checkLinkage,
     Delay checkOwnership,
     Delay checkWire,
     Delay runHardwareChecks,
     Delay contracts,
     Delay (mapFst show runPassSuite),
     Delay (mapFst show runDivConstSuite),
     Delay (mapFst show runTailTrmcSuite),
     Delay runScheduleTestSuite,
     Delay (mapFst show (sequence runContractSuite)),
     Delay runDequantSimSuite,
     Delay runRouterSimSuite,
     Delay runPtxContractSuite,
     Delay (mapFst show runDropSpecSuite),
     Delay (mapFst show runSoAUnboxSuite),
     Delay (mapFst show runScalarSuite)]
