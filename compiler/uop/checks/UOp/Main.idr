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
import System.File
import UOp.Arena
import UOp.Arena.Lower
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
import UOp.Pass.Test.Sweep.Clients
import UOp.Pass.Test.Pipeline
import UOp.Pass.ExpandReuse
import UOp.Pass.Test.Rewrite
import UOp.Pass.Test.DropSpec
import UOp.Pass.Test.SoAUnbox
import UOp.Pass.Test.DivConst
import UOp.Pass.Test.Tail.Trmc
import UOp.Schedule.Test
import UOp.DecideTest
import UOp.Emit.PTX.BlackwellTest
import UOp.Pass.Test
import UOp.Proofs
import UOp.Props
import Front.Request
import UOp.Target
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.WireProofs
import UOp.BoundsCheck

%default total

assertLeftEq : (Eq e, Show e) => String -> e -> Either e a -> Tested String
assertLeftEq label expected (Left actual) = assertEq label expected actual
assertLeftEq label _ (Right _) = Left (Broken (label ++ " unexpectedly succeeded"))

assertLeftAny : String -> Either e a -> Tested String
assertLeftAny label (Left _)  = Right ("PASS: " ++ label)
assertLeftAny label (Right _) = Left (Broken (label ++ " unexpectedly succeeded"))

sums : List (Nat, List (List Ty))
sums = map (\sm => (sm.sumId, sm.ctors)) exampleTypeEnv.sums

checked : String -> Phase -> ClosEnv -> FnGraph -> Tested FnGraph
checked label ph closures g = do
  let m = { sums := sums, closures := closures } (kernelModule g [])
  (decoded, _) <- roundTrip (label ++ " wire round trip") ph m
  entryGraph decoded

owned : FnGraph -> Tested (Either OwnershipError ())
owned g = do
  let m = { sums := sums } (kernelModule g [])
  p <- assertOk "pre-ownership linkage" (checkLinked PhPostMemory noImports m)
  Right (() <$ verifyModulePerceus (computeLayouts m targetAppleM6) m p)

-- Exercise the public ingress and final frame verifier on the same image.
compile : ClosEnv -> FnGraph -> Tested UIRModule
compile closures g = do
  source <- fixture (LibraryImage []) g.fnName ({ sums := sums, closures := closures } (kernelModule g []))
  m <- assertOk g.fnName (observe OptNotesOff source (\_, r => emissionModule r))
  map fst (roundTrip (g.fnName ++ " physical round trip") PhPostFrames m)

invoke : UIRModule -> List Val -> Heap -> Tested EvalOutcome
invoke m args h = map (\g => runFn 256 m.fns g args h) (entryGraph m)

execute : String -> Phase -> FnGraph -> List Val -> Heap -> Tested (EvalOutcome, String)
execute label ph fn args h = do
  g <- checked label ph [] fn
  case ph of
    PhPostMemory => do
      verdict <- owned g
      assertOk label verdict
    _ => Right ()
  Right (runFn 256 [g] g args h, "PASS: " ++ label ++ " verified wire")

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

arithmetic : (Integer, Integer, Bool) -> Tested Nat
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
      _ => Left (Broken "arithmetic search did not return a signed word")
  Right (length probes)

runHardwareChecks : Tested (List String)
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
      sig = encodeNode (bindNode 6 TUnit 0 [] (InstSync ArriveCta))
  r72m <- assertEq "synchronization ABI is closed" [0,1,2,3,4]
           (map syncCode (mapMaybe syncFromCode bytes))
  r72n <- assertEq "retired barrier and malformed rendezvous refuse" True
           (all (\raw => case decodeNode raw of Left _ => True; _ => False)
             [take 1 sig ++ [28] ++ drop 2 sig, take 4 sig, take 4 sig ++ [5] ++ drop 5 sig])
  r72o <- assertEq "target bytes and tombstones" (map (cast {to = Bits8}) (the (List Nat) ([0..14] ++ [16,21,22,26,27,28])))
           (map concreteTargetCode (mapMaybe concreteTargetFromCode bytes))
  Right [r72i, r72j, r72k, r72l, r72m, r72n, r72o]

checkPrimitives : Tested (List String)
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

checkHostCalls : Tested (List String)
checkHostCalls = do
  (OutReturned (_ ** VUnit) h, hello) <- execute "hello" PhPostFrames fnHello [] emptyHeap
    | _ => Left (Broken "hello unexpected outcome")
  output <- assertEq "hello stdout & 0 leaks" (["hello\n"], 0) (heapStdout h, h.liveAllocCount)
  let exitFn = lowerToArena fnExitGuarded
  (OutExited 42 clean, good) <- execute "exit(42)" PhPostFrames exitFn [mkVBits W64 Signed 42] emptyHeap
    | _ => Left (Broken "exit(42) failed")
  leaks <- assertEq "exit(42) 0 leaks" 0 clean.liveAllocCount
  (OutCrashed CrashExitStatusOutOfRange _ _, bad) <- execute "exit(300)" PhPostFrames exitFn [mkVBits W64 Signed 300] emptyHeap
    | _ => Left (Broken "exit(300) did not crash")
  Right [hello, output, good, leaks, bad, "PASS: exit(300) crashed ExitStatusOutOfRange"]

released : String -> List Val -> Heap -> Tested String
released label roots h = do
  end <- assertOk ("drop " ++ label) (dropVals roots h)
  assertEq (label ++ " 0 leaks") 0 end.liveAllocCount

singletonCell : Integer -> Heap -> (Addr Cells, Heap)
singletonCell x = allocCell 1 1 [mkVBits W64 Signed x, (_ ** VPlain 1 0 [])]

checkCells : Tested (List String)
checkCells = do
  let (cellU, hU) = singletonCell 10 emptyHeap
      update = lowerToArena fnUpdateHeadFBIP
      args : Addr Cells -> List Val
      args = \a => [(TSum 1 ** VCell a), mkVBits W64 Signed 99]
  (OutReturned (_ ** VCell reused) h1, unique) <- execute "fbip_unique" PhPostMemory update (args cellU) hU
    | _ => Left (Broken "fbip unique failed")
  expect "fbip unique reuses exact addr" cellU reused
  expect "fbip unique 0 new allocs" hU.allocsMade h1.allocsMade
  dropped <- released "fbip unique" [(TSum 1 ** VCell reused)] h1

  let (cellS, hS) = singletonCell 10 emptyHeap
      orig : Val = (TSum 1 ** VCell cellS)
  shared <- assertOk "dup shared cell" (dupVal orig hS)
  (OutReturned (_ ** VCell fresh) h2, dup) <- execute "fbip_shared" PhPostMemory update (args cellS) shared
    | _ => Left (Broken "fbip shared failed")
  expect "fbip shared allocates fresh" True (fresh /= cellS)
  both <- released "fbip shared" [(TSum 1 ** VCell fresh), orig] h2

  let (input, start) = buildListHeap [1, 2, 3, 4, 5, 6, 7] emptyHeap
  (OutReturned output end, trmc) <- execute "keep_odd_trmc" PhPostTRMC (lowerToArena fnKeepOddTRMC) [input] start
    | _ => Left (Broken "keepOdd TRMC failed")
  expect "keepOdd [1..7] == [1,3,5,7]" [1, 3, 5, 7] !(readListVal end output)
  clean <- released "keepOdd TRMC" [output, input] end
  Right [unique, dropped, dup, both, trmc, clean]

buildArray : Integer -> Tested (Val, Heap, String)
buildArray n = do
  let label = "array_build(" ++ show n ++ ")"
  (OutReturned arr@(TArray _ _ ** _) h, wire) <- execute label PhPostDefunc (lowerToArena fnBuildDoubled) [mkVBits W64 Signed n] emptyHeap
    | _ => Left (Broken (label ++ " failed"))
  Right (arr, h, wire)

checkArrays : Tested (List String)
checkArrays = do
  let (arrId, start) = allocArray (map (UOp.Value.word W64 Signed) [10, 20, 30]) emptyHeap
  (OutReturned arr@(_ ** VArray _ _) end, swap) <- execute "swap_larray" PhPostMemory (lowerToArena fnSwapLArray)
    [(TLArray 1 i64 ** VArray OfArray arrId), mkVBits W64 Signed 0, mkVBits W64 Signed 2] start
    | _ => Left (Broken "swap failed")
  expect "swap 0 allocs & 0 RC ops" (start.allocsMade, 0) (end.allocsMade, end.rcOpsCount)
  clean <- released "swap" [arr] end

  built <- for [4, 0] $ \n => do
    (v, h, wire) <- buildArray n
    msg <- released ("array_build(" ++ show n ++ ")") [v] h
    Right [wire, msg]
  (base, heap, _) <- buildArray 6
  (OutReturned (_ ** VBits W64 Signed x) viewed, stride) <-
    execute "strided_view(2)" PhPostDefunc (lowerToArena fnStridedViewLookup) [base, mkVBits W64 Signed 2] heap
    | _ => Left (Broken "strided_view(2) failed")
  hDrop <- assertOk "drop view base" (dropVal VDFull base viewed)
  value <- assertEq "strided_view(2) == 10 & 0 leaks" (10, 0) (rawBits x, hDrop.liveAllocCount)
  Right ([swap, clean] ++ concat built ++ [stride, value])

checkMemoAndStrings : Tested (List String)
checkMemoAndStrings = do
  delayed <- checked "memo" PhPreDefunc [] (lowerToArena fnMemo)
  m <- compile [] delayed
  OutReturned (_ ** VBits W64 Signed x) h <- invoke m [mkVBits W64 Signed 32] emptyHeap
    | _ => Left (Broken "lowered memo did not return 42")
  memo <- assertEq "suspension lowered, returned 42 and released" (42, False, 0)
    (rawBits x, any (\n => elem n.op [OpMemoForce, OpMemoDelay]) (concatMap (.nodes) m.fns), h.liveAllocCount)
  let (busyAddr, busy) = allocMemo {t = i64} Forcing emptyHeap
  (OutCrashed CrashSuspensionForcedItself _ _, _) <- execute "force_busy" PhPreDefunc forceBusy [(_ ** VMemo busyAddr)] busy
    | _ => Left (Broken "recursive force did not crash")

  (OutReturned v end, wire) <- execute "build_greeting" PhPostMemory (lowerToArena fnBuildGreeting) [mkVBits W64 Signed 7] emptyHeap
    | _ => Left (Broken "build_greeting failed")
  str <- assertEq "str_put, 0 leaks" ((_ ** VStr (unpack "count=7!")), 0) (v, end.liveAllocCount)
  Right [memo, "PASS: recursive force rejected", wire, str]

checkSharing : Tested (List String)
checkSharing = do
  let gCons = lowerToArena fnScopedConsDemo
  _ <- assertOk "verify scoped_cons_demo" (verifyFn PhPostDefunc exampleTypeEnv [] [] gCons)
  let rootAlus = filter (\n => n.op == OpAlu && n.home == gCons.root) gCons.nodes
  let armAlus  = filter (\n => n.op == OpAlu && n.home /= gCons.root) gCons.nodes
  let f64Csts  = filter (\n => n.op == OpConst && n.ty == TF64) gCons.nodes
  let conNodes = filter (\n => n.op == OpCon) gCons.nodes
  r39 <- assertEq "same-scope pure ALU conses to 1 node" 1 (length rootAlus)
  r40 <- assertEq "sibling-arm pure ALU stays 2 nodes" 2 (length armAlus)
  r41 <- assertEq "IEEE-754 +0.0 and -0.0 stay 2 distinct CONST nodes" 2 (length f64Csts)
  r42 <- assertEq "same-scope CON NEVER conses (stays 2 nodes)" 2 (length conNodes)
  Right [r39, r40, r41, r42]

checkUpdates : Tested (List String)
checkUpdates = do
  let (elem, h0) = singletonCell 5 emptyHeap
      (base, h1) = allocArray {e = TSum 1} [VCell elem] h0
  (OutReturned arr@(_ ** VArray _ _) h2, update) <- execute "array_update" PhPostMemory (lowerToArena fnArrayUpdateInPlace)
    [(TLArray 1 (TSum 1) ** VArray OfArray base), mkVBits W64 Signed 0] h1
    | _ => Left (Broken "array_update failed")
  expect "array_update 0 new allocs" h1.allocsMade h2.allocsMade
  clean <- released "array_update" [arr] h2

  (OutReturned (_ ** VBits W64 Signed x) h, reduce) <- execute "reduce(5)" PhPostArrays (lowerToArena fnReduceSum) [mkVBits W64 Signed 5] emptyHeap
    | _ => Left (Broken "reduce(5) failed")
  totalOk <- assertEq "reduce(5) == 10 & 0 leaks" (10, 0) (rawBits x, h.liveAllocCount)

  let (old, prev) = singletonCell 1 emptyHeap
      (new, next) = singletonCell 2 prev
      (slot, start) = allocArray {e = TSum 1} [VCell old] next
  (OutReturned changed@(_ ** VArray _ _) end, exchange) <- execute "exchange_slot" PhPostMemory fnExchangeSlot
    [(TLArray 1 (TSum 1) ** VArray OfArray slot), mkVBits W64 Signed 0, (TSum 1 ** VCell new)] start
    | _ => Left (Broken "exchange failed")
  dropped <- released "exchange + explicit drop" [changed] end

  (OutReturned (_ ** VBits W64 Signed frame) popped, push) <-
    execute "frame_roundtrip" PhPostFrames (lowerToArena fnFrameRoundtrip) [mkVBits W64 Signed 777] emptyHeap
    | _ => Left (Broken "frame_roundtrip failed")
  empty <- assertEq "frame_op stack empty after pop" (777, 0) (rawBits frame, length popped.frames)

  program <- checked "lambda" PhPreDefunc exampleClosEnv (lowerToArena fnLambdaCapture) >>= compile exampleClosEnv
  closed <- assertEq "closure family discharged" [] program.closures
  apart <- checked "isolated" PhPreDefunc exampleClosEnv (lowerToArena fnIsolatedOuterConst) >>= compile exampleClosEnv
  OutReturned (_ ** VBits W64 Signed local) isolated <- invoke apart [mkVBits W64 Signed 9] emptyHeap
    | _ => Left (Broken "isolated_outer_const failed")
  kept <- assertEq "isolated regions keep their own constants" (39, 0) (rawBits local, isolated.liveAllocCount)
  OutReturned (_ ** VBits W64 Signed answer) final <- invoke program [mkVBits W64 Signed 19, mkVBits W64 Signed 23] emptyHeap
    | _ => Left (Broken "lambda_capture failed")
  applied <- assertEq "lowered LAMBDA + APPLY == 42 & 0 leaks" (42, 0) (rawBits answer, final.liveAllocCount)
  Right [update, clean, reduce, totalOk, exchange, dropped, push, empty, closed, applied, kept]

checkRewrites : Tested (List String)
checkRewrites = do
  let g = lowerToArena fnConstFoldTarget
      closure = encodeNat 0 ++ encodeString "test" ++ encodeString "main" ++ encodeRoots (g.fnId ::: [])
      layout = concreteTargetCode (TgtMac MacM6) :: (encodeNat 1 ++ encodeBool False ++ encodeBool False ++ [0])
      header = encodeClaimSections (MkClaimSections Nothing closure (encodeNat 0 ++ [0])
        (encodeBool True ++ encodeNat 0) layout (encodeBool False ++ [0]) (encodeNat 0) [0])
      replay = \name => decodeRequestEnvelope
        (header ++ encodeModule ({ sums := sums } (kernelModule ({ fnName := name } g) [])))
  batch <- assertLeftEq "a retired batch symbol cannot dispatch or fall back"
             (ErrUnboundPlacement "idris_batch_0") (replay "idris_batch_0")
  home <- assertLeftEq "a retired home symbol cannot dispatch or fall back"
            (ErrUnboundPlacement "idris_at_home_1") (replay "idris_at_home_1")
  _ <- assertOk "user names containing placement text remain ordinary" (replay "idr_idris_batch_0")
  let ty = TSum 91
      rust = MkFnGraph g.fnId "rust" ty 0
        [allocatedNode 0 ty 0 [] (InstExtCall (RustCall "fixture::value")), (mkTermNode 1 0 [0] InstReturn).node]
        [MkRegionNode 0 Nothing RgnFnBody [] [] [0] 1]
      inspect = \rows => decodeRequestEnvelope (header ++ encodeModule ({sums := rows} (kernelModule rust [])))
  signature <- assertLeftEq "a Rust-only request still checks its signature"
                 (ErrRequestVerify (ErrOpenType ty)) (inspect [])
  valid <- assertOk "a declared Rust result passes inspection" (inspect [(91, [[TBool]])])
  VerifiedRustHost _ <- pure valid.verified
    | _ => Left (Broken "inspection cannot certify a Rust import")
  m <- compile [] g
  out <- invoke m [mkVBits W64 Signed 9] emptyHeap
  OutReturned (_ ** VBits W64 Signed x) _ <- pure out
    | _ => Left (Broken "expected folded 42")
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
  Right [batch, home, signature, r53, r53b, r54]

reject : String -> VerifyError -> Either VerifyError () -> Tested String
reject label err (Left (ErrInFunction _ why)) = assertEq label err why
reject label err other = assertLeftEq label err other

checkStructure : Tested (List String)
checkStructure = do
  -- Link all declarations while isolating each structural error.
  let vEnv = UOp.Examples.exampleTypeEnv
  r55 <- reject "reject cyclic JOIN" (ErrBadJumpTarget 1 1) (verifyFn PhPostMemory vEnv [] [] badCyclicJoin)
  r56 <- reject "reject TAIL_CALL in stmts" (ErrTerminatorInStmts OpTailCall 0) (verifyFn PhPostMemory vEnv [] [graphSignature badTermInStmts] badTermInStmts)
  r57 <- reject "reject undeclared call" (ErrTypeMismatch 0 (TCRUnknownCallee 1)) (verifyFn PhPostMemory vEnv [] [] undeclaredCall)
  r57b <- assertEq "an added function calls itself or is refused" [False, True] $
            map (\g => isRight (checkLinked PhPostMemory noImports (kernelModule fnHello [g]))) [undeclaredCall, { fnId := 1 } undeclaredCall]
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
  -- The narrowing arm needs x < 64 on every incoming edge. Reusing a
  -- predicate as its own false value encodes conjunction in a where node.
  let wide = TInt W64 Unsigned
      narrow : UOpId -> Integer -> UOpId -> List Integer -> Either VerifyError ()
      narrow compared limit onFalse keys = verifyFn PhPreDefunc vEnv [] [] $
        MkFnGraph 0 "fin_branch" (TFin 64) 0
          [ bindNode 4 (TInt W64 Unsigned) 0 [] (InstConst (CBits W64 Unsigned limit))
          , bindNode 5 TBool 0 [compared, 4] (InstAlu AluULt)
          , bindNode 6 TBool 0 [2, 5, onFalse] InstWhere
          , bindNode 7 TBool 0 [3, 6, 3] InstWhere
          , (mkTermNode 8 0 [7] (InstSwitch (map (, 1) keys) 2)).node
          , bindNode 9 (TInt W8 Unsigned) 1 [0] (InstCast CastTrunc)
          , bindNode 10 (TFin 64) 1 [9] (InstCast CastBitcast), result 11 1 10
          , bindNode 12 (TFin 64) 2 [] (InstConst (CFin 64 0)), result 13 2 12 ]
          [ MkRegionNode 0 Nothing RgnFnBody
              [MkBlockArg 0 wide Borrow, MkBlockArg 1 wide Borrow,
               MkBlockArg 2 TBool Borrow, MkBlockArg 3 TBool Borrow] [] [] 8
          , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] 11
          , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [] 13 ]
      missing = ErrTypeMismatch 10 (TCRUnprovedFinBound 9 64 11)
      shifted : Integer -> Either VerifyError ()
      shifted k = verifyFn PhPreDefunc vEnv [] [] $
        MkFnGraph 0 "fin_offset" (TFin 6) 0
          [ bindNode 1 (TInt W8 Unsigned) 0 [0] (InstCast CastBitcast)
          , bindNode 2 (TInt W8 Unsigned) 0 [] (InstConst (CBits W8 Unsigned k))
          , bindNode 3 (TInt W8 Unsigned) 0 [1, 2] (InstAlu AluAdd)
          , bindNode 4 (TFin 6) 0 [3] (InstCast CastBitcast), result 5 0 4 ]
          [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TFin 5) Borrow] [] [] 5 ]
      emptyArgGraph : Ty -> FnGraph
      emptyArgGraph badTy = MkFnGraph 0 "bad_ty" TUnit 0
        [ bindNode 1 TUnit 0 [] (InstConst CUnit), result 2 0 1 ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 badTy Borrow] [] [] 2 ]
  fin <- sequence
    [ assertEq "Fin 5 plus one fits Fin 6" (Right ()) (shifted 1)
    , reject "Fin 5 plus two can reach six" (ErrTypeMismatch 4 (TCRUnprovedFinBound 3 6 5)) (shifted 2)
    , assertEq "nested conjunction bounds the truncated Fin operand" (Right ()) (narrow 0 64 2 [1])
    , reject "another operand's bound cannot license Fin" missing (narrow 1 64 2 [1])
    , reject "Fin bound absent on the alternate path" missing (narrow 0 64 3 [1])
    , reject "Fin bound absent on the false edge" missing (narrow 0 64 2 [0])
    , reject "Fin bound absent on a shared arm" missing (narrow 0 64 2 [1,0])
    , reject "below 65 cannot license Fin 64" missing (narrow 0 65 2 [1]) ]
  malformedTypes <- sequence
    [ reject "reject direct TVec 0 parameter" (ErrOpenType (TVec 0 (TInt W32 Signed))) (verifyFn PhPreDefunc vEnv [] [] (emptyArgGraph (TVec 0 (TInt W32 Signed))))
    , reject "reject nested TProd [TVec 0] parameter" (ErrOpenType (TProd [TVec 0 TF32])) (verifyFn PhPreDefunc vEnv [] [] (emptyArgGraph (TProd [TVec 0 TF32])))
    , reject "reject nested TIORef (TVec 0) parameter" (ErrOpenType (TIORef (TVec 0 TBool))) (verifyFn PhPreDefunc vEnv [] [] (emptyArgGraph (TIORef (TVec 0 TBool))))
    , reject "reject TVec 4 wrapping undeclared TSum" (ErrOpenType (TVec 4 (TSum 999))) (verifyFn PhPreDefunc vEnv [] [] (emptyArgGraph (TVec 4 (TSum 999))))
    , reject "reject nested TProd [TFin 1] parameter" (ErrOpenType (TProd [TFin 1])) (verifyFn PhPreDefunc vEnv [] [] (emptyArgGraph (TProd [TFin 1])))
    , assertEq "admit valid positive-lane TVec 4" (Right ()) (verifyFn PhPreDefunc vEnv [] [] (emptyArgGraph (TVec 4 (TInt W32 Signed)))) ]
  Right ([r55, r56, r57, r57b, r58, r59, r60, r61, r62, r63, r64, r65, r66, r67] ++ fin ++ malformedTypes)

||| Enumerate up to three single-call functions and every possible bound.
||| Input identities can be sparse. The wire carries dense ordinals, with
||| separate duplicate-label and out-of-range reference checks.
checkLinkage : Tested (List String)
checkLinkage = do
  let calls = [(fn, callee) | fn <- ids, callee <- ids]
  traverse_ judge [(entry, end, rows) | end <- [0..3], entry <- ids, n <- the (List Nat) [0..3], rows <- traverse (const calls) (replicate n ())]
  let good = encodeModule (image 2 3 [(0, 2), (1, 0), (2, 0)])
      others = filter (/= wireVersion) (map cast (the (List Nat) [0..255]))
  cut <- assertEq "no beginning of a file is read" [] (filter (\n => isRight (decodeModule (take n good))) [0 .. minus (length good) 1])
  more <- assertLeftEq "no byte may follow a file" (ErrTrailingBytes ContainerModule) (decodeModule (good ++ [0]))
  other <- assertEq "no other version is read" True
    (all (\v => decodeModule (take 4 good ++ v :: drop 5 good) == Left (ErrBadMagic ContainerModule)) others)
  Right ["PASS: a module links exactly when every id names one of its functions",
         "PASS: the wire admits only dense, uniquely labelled functions with resolved references", cut, more, other]
  where
    ids : List FnId
    ids = [0, 1, 2]

    graph : FnId -> FnId -> FnId -> FnGraph
    graph name fn callee = MkFnGraph fn ("f" ++ show name) TUnit 0
      [(mkTermNode 0 0 [] (InstTailCall callee)).node] [MkRegionNode 0 Nothing RgnFnBody [] [] [] 0]

    image : FnId -> Nat -> List (FnId, FnId) -> UIRModule
    image root end rows = MkUIRModule (root ::: []) (boundAt end) [] [] (map (\(f,c) => graph f f c) rows)

    judge : (FnId, Nat, List (FnId, FnId)) -> Tested ()
    judge (root, end, rows) =
      let names = map fst rows
          whole = nub names == names && all (\fn => elem fn names) (root :: map snd rows)
          linked = whole && all (within (boundAt end)) names
          dense = names == take (length rows) ids
          source = image root end rows
          place = \fn => idAt (length (takeWhile (/= fn) names))
          read = MkUIRModule (place root ::: []) (boundAt (length rows)) [] []
                 (map (\(fn, callee) => graph fn (place fn) (place callee)) rows)
          packed = image root (length rows) rows
      in unless (isRight (verifyModule PhPostTRMC noImports source) == linked
                 && isRight (decodeModule (encodeModule packed)) == (dense && whole)
                 && either (const Nothing) (Just . fst) (numbered (image root 3 rows)) == (if whole then Just read else Nothing)) $
           Left (Broken ("linkage of entry " ++ show root ++ ", end " ++ show end ++ ", calls " ++ show rows))

checkOwnership : Tested (List String)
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

checkLebCases : List (Nat, Nat) -> Tested String
checkLebCases [] = Right "PASS: compact LEB128 exact byte lengths & round-trips (0..2^21)"
checkLebCases ((n, expLen) :: rest) = do
  let enc = encodeNat n
  _ <- assertEq ("LEB128 len(" ++ show n ++ ")") expLen (length enc)
  _ <- assertEq ("LEB128 rt(" ++ show n ++ ")") (Right (n, [0x42])) (decodeNat (enc ++ [0x42]))
  checkLebCases rest

checkIntWireCases : List Integer -> Tested String
checkIntWireCases [] = Right "PASS: arbitrary-precision signed Integer wire round-trips"
checkIntWireCases (n :: rest) = do
  _ <- assertEq ("int wire rt(" ++ show n ++ ")") (Right (n, [0x99])) (decodeInteger (encodeInteger n ++ [0x99]))
  checkIntWireCases rest


checkWire : Tested (List String)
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
  (_, r72e) <- roundTrip "UIRModule verified wire round trip" PhPostTRMC sampleMod
  _ <- assertOk "constants at the edges of their types are read back as written" $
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

contracts : Tested (List String)
contracts = do
  counts <- traverse arithmetic
              [(a, b, f) | a <- [0, 1, -1, 42, 9223372036854775807],
                           b <- [0, 1, -1, 7, -9223372036854775808], f <- [False, True]]
  pure <$> assertEq "200 arithmetic inputs through the physical module" 200 (sum counts)

-- One failed group invalidates the total without hiding independent results.
run : Maybe Nat -> List (Lazy (Tested (List String))) -> IO ()
run Nothing [] = exitFailure
run (Just count) [] = putStrLn ("ALL " ++ show count ++ " UOP CONTRACT CHECKS PASSED")
run count (group :: groups) = case force group of
  Left err => do
    ignore (fPutStrLn stderr (show err))
    run Nothing groups
  Right reports => do
    traverse_ putStrLn reports
    run (map (+ length reports) count) groups

covering
main : IO ()
main = do
  putStrLn "=== idris-llvm Scoped-Region UOp Kernel Verification ==="
  putStrLn ""
  putStrLn "--- Lowered keep_odd_trmc ---"
  putStr (printFn (lowerToArena fnKeepOddTRMC))
  breaches <- runBoundsCheck
  let policy = case breaches of
        [] => Right ["PASS: core String and Nat ceilings, and no text errors in any source"]
        _ => Left (Broken (unlines ("what sources may not say" :: map show breaches)))
  run (Just 0) $
    [Delay policy,
     Delay checkPrimitives,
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
     Delay contracts] ++
    passSuites ++
    [Delay promotionChecks,
     Delay runDivConstSuite,
     Delay runTailTrmcSuite] ++
    scheduleSuites ++
    map (\check => Delay (map (\s => [s]) check)) runContractSuite ++
    [Delay runDequantSimSuite,
     Delay runRouterSimSuite,
     Delay runPtxContractSuite,
     Delay runDropSpecSuite,
     Delay runSoAUnboxSuite,
     Delay runScalarSuite]
