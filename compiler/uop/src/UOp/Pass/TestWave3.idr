-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Wave 3 contracts: opt-notes diagnostics, untrusted profile hints,
||| scalar field splitting, alignment-packed inline layouts, pure-call CSE,
||| aliased-call borrow inference, join-exit bool-switch collapse, and
||| borrowed-temp post-drop TRMC.
module UOp.Pass.TestWave3

import Data.List
import Data.Maybe
import Data.String
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Eval
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Pass.Borrow
import UOp.Pass.Demand
import UOp.Pass.ExpandReuse
import UOp.Pass.Inline
import UOp.Pass.InlineSwitch
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.Perceus
import UOp.Pass.Pipeline
import UOp.Pass.ProfileHints
import UOp.Pass.Rewrite
import UOp.Pass.ScalarSplit
import UOp.Pass.Tail
import UOp.Pass.TestPipe
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

assertEq : (Eq a, Show a) => String -> a -> a -> Either String String
assertEq lbl expected actual =
  if expected == actual
    then Right ("PASS: " ++ lbl)
    else Left ("FAIL: " ++ lbl ++ "\n  expected: " ++ show expected ++ "\n  actual:   " ++ show actual)

assertOk : Show e => String -> Either e a -> Either String a
assertOk _ (Right x) = Right x
assertOk lbl (Left err) = Left ("FAIL: " ++ lbl ++ " -> " ++ show err)

i64Ty, u32Ty, u8Ty, pairTy, listTy : Ty
i64Ty  = TInt W64 Signed
u32Ty  = TInt W32 Unsigned
u8Ty   = TInt W8 Unsigned
pairTy = TSum 0
listTy = TSum 1

bn : UOpId -> Ty -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
     {auto 0 arity : Fits ins xs} -> UOpNode
bn u t h xs ins {arity} = allocatedNode u t h xs ins {arity}

countOp : Op -> FnGraph -> Nat
countOp o fg = length (filter (\n => n.op == o) fg.nodes)

findFn : String -> UIRModule -> Either String FnGraph
findFn nm m = maybe (Left ("missing function " ++ nm)) Right (find (\f => f.fnName == nm) m.fns)

evalFn : UIRModule -> String -> List Val -> Heap -> Either String (Val, Heap)
evalFn m fnNm args h = do
  fg <- findFn fnNm m
  case runFn 4000 m.fns fg args h of
    OutReturned v h1 => Right (v, h1)
    OutFault f _     => Left ("eval fault in " ++ fnNm ++ ": " ++ show f)
    OutExited c _    => Left ("eval exit in " ++ fnNm ++ ": " ++ show c)
    OutCrashed c _ _ => Left ("eval crash in " ++ fnNm ++ ": " ++ show c)

-- 1. OptNotes: structured emission, filtering, and zero codegen delta.
checkOptNotes : Either String (List String)
checkOptNotes = do
  let demo = mkFullPipelineDemoMod
  src <- assertOk "admit demo for opt-notes" (admitSource noImports ProgramImage "TestWave3" demo)
  let optsOff  = defaultPipelineOptions
      optsOn   = { optNotes := OptNotesOn Nothing } defaultPipelineOptions
      optsFilt = { optNotes := OptNotesOn (Just "keep_odd") } defaultPipelineOptions
  resOff  <- assertOk "pipeline opt-notes off" (runMiddleEndWith optsOff targetAppleM6 noImports src)
  resOn   <- assertOk "pipeline opt-notes on" (runMiddleEndWith optsOn targetAppleM6 noImports src)
  resFilt <- assertOk "pipeline opt-notes filtered" (runMiddleEndWith optsFilt targetAppleM6 noImports src)
  let notesAll  = pipelineOptNotes resOn
      notesFilt = pipelineOptNotes resFilt
      report    = renderOptNotesReport notesAll
      c1 = assertEq "opt-notes off produces empty notes and identical codegen to opt-notes on"
             (True, True, True)
             (null (pipelineOptNotes resOff),
              emissionModule resOff == emissionModule resOn,
              emissionModule resOff == emissionModule resFilt)
      c2 = assertEq "opt-notes on emits structured notes and non-empty report"
             (True, True, True)
             (not (null notesAll),
              isInfixOf "[opt-note]" report,
              isInfixOf "=== idris-llvm opt-notes summary" report)
      c3 = assertEq "opt-notes filter restricts function notes to matching substring"
             (True, True)
             (not (null notesFilt),
              all (\n => optNotesMatches (OptNotesOn (Just "keep_odd")) n.fnName) notesFilt)
  traverse id [c1, c2, c3]

-- 2. ProfileHints: report + edge parsing, generation-suffix stripping, and untrusted safety.
checkProfileHints : Either String (List String)
checkProfileHints = do
  let sampleReport = unlines
        [ "# comment line"
        , "garbage tokens that should be ignored safely"
        , "Total samples: 10000"
        , "=== TOP 35 SELF TIME ==="
        , "  34.20%  ( 3420)  [user_code     ]  idr_Grizzle_Hot_loop__f1234"
        , "   8.50%  (  850)  [user_code     ]  idr_Grizzle_Helper__f999__fast"
        , "   2.50%  (  250)  idr_Caller__f10 -> idr_Callee__f20"
        , "fn idr_Custom_Hot__f77 500"
        , "edge idr_Caller2__f10 idr_Callee2__f20 300"
        , "fn broken_count not_a_number"
        ]
      hints = parseProfileHints sampleReport
      c1 = assertEq "profile parser extracts report counts, fn hints, and base-name matches"
             (True, [3420, 3420, 850, 500, 250, 300])
             (hasProfileHints hints,
              [ fnSampleWeight hints "idr_Grizzle_Hot_loop__f1234"
              , fnSampleWeight hints "idr_Grizzle_Hot_loop__f8888"
              , fnSampleWeight hints "idr_Grizzle_Helper__f42"
              , fnSampleWeight hints "idr_Custom_Hot__f77"
              , edgeSampleWeight hints "idr_Caller__f99" "idr_Callee__f77"
              , edgeSampleWeight hints "idr_Caller2__f99" "idr_Callee2__f77" ])
      c2 = assertEq "hot classification respects total samples and ignores cold/unknown symbols"
             (HotHint, True, ColdHint)
             (fnHotness hints "idr_Grizzle_Hot_loop__f8888",
              isHotCallEdge hints "idr_Caller__f99" "idr_Callee__f77",
              fnHotness hints "idr_Never_Seen__f1")
  let demo = mkFullPipelineDemoMod
      advHints = parseProfileHints (unlines
        [ "fn keep_odd 10000"
        , "fn sum_list 9000"
        , "edge idris_main sum_list 8000"
        , "edge idris_main nonexistent_fn 99999"
        ])
  src <- assertOk "admit demo for profile hints" (admitSource noImports ProgramImage "TestWave3" demo)
  resPgo <- assertOk "pipeline with profile hints"
              (runMiddleEndWith ({ profile := advHints } defaultPipelineOptions) targetAppleM6 noImports src)
  let phys = emissionModule resPgo
  _ <- assertOk "verify PGO physical module" (verifyModule PhPostFrames noImports phys)
  (arrV, arrH) <- evalFn phys "array_pipeline" [] emptyHeap
  c3 <- assertEq "untrusted profile hints preserve verification and runtime semantics"
          (mkVBits W64 Signed 28, 0) (arrV, arrH.liveAllocCount)
  pure [!(c1), !(c2), c3]

-- 3. ScalarSplit: splits tail-recursive pair accumulator and removes all Con/Field.
mkScalarSplitMod : UIRModule
mkScalarSplitMod =
  let -- sum_acc(acc : Pair(i64, i64)) -> i64:
      --   let (n, s) = acc
      --   if n <= 0 then s else sum_acc(Pair(n - 1, s + n))
      sumAcc = MkFnGraph "sum_acc" i64Ty 0
        [ bn 1 i64Ty 0 [0] (InstField 0 0 0)
        , bn 2 i64Ty 0 [0] (InstField 0 0 1)
        , bn 3 i64Ty 0 []  (InstConst (CBits W64 Signed 0))
        , bn 4 TBool 0 [1, 3] (InstAlu AluSLe)
        , (mkTermNode 5 0 [4] (InstSwitch [(1, 1)] 2)).node
        , (mkTermNode 6 1 [2] InstReturn).node
        , bn 7 i64Ty 2 []  (InstConst (CBits W64 Signed 1))
        , bn 8 i64Ty 2 [1, 7] (InstAlu AluSub)
        , bn 9 i64Ty 2 [2, 1] (InstAlu AluAdd)
        , bn 10 pairTy 2 [8, 9] (InstCon 0 0 FreshCell)
        , (mkTermNode 11 2 [10] (InstTailCall "sum_acc")).node ]
        [ MkRegionNode 0 Nothing  RgnFnBody [MkBlockArg 0 pairTy Owned] [] [1, 2] 5
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] 6
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [10] 11 ]
      entry = MkFnGraph "split_entry" i64Ty 0
        [ bn 1 i64Ty 0 [] (InstConst (CBits W64 Signed 0))
        , bn 2 pairTy 0 [0, 1] (InstCon 0 0 FreshCell)
        , bn 3 i64Ty 0 [2] (InstCall "sum_acc")
        , (mkTermNode 4 0 [3] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 i64Ty Borrow] [] [2, 3] 4 ]
  in MkUIRModule "split_entry" [(0, [[i64Ty, i64Ty]])] [] [sumAcc, entry]

checkScalarSplit : Either String (List String)
checkScalarSplit = do
  let m0 = mkScalarSplitMod
  _ <- assertOk "verify pre-ScalarSplit" (verifyModule PhPostArrays noImports m0)
  let (m1, st) = runScalarSplit m0
  _ <- assertOk "verify post-ScalarSplit" (verifyModule PhPostArrays noImports m1)
  accFn   <- findFn "sum_acc" m1
  entryFn <- findFn "split_entry" m1
  (v0, h0) <- evalFn m1 "split_entry" [mkVBits W64 Signed 0] emptyHeap
  (v1, h1) <- evalFn m1 "split_entry" [mkVBits W64 Signed 1] emptyHeap
  (v10, h10) <- evalFn m1 "split_entry" [mkVBits W64 Signed 10] emptyHeap
  c1 <- assertEq "ScalarSplit splits accumulator pair and removes all Con/Field allocations"
          [1, 2, 2, 0, 0, 0, 0]
          [st.paramsSplit, st.callsRewritten, length accFn.params,
           countOp OpCon accFn, countOp OpField accFn,
           countOp OpCon entryFn, countOp OpField entryFn]
  c2 <- assertEq "ScalarSplit preserves exact triangle-sum semantics with 0 allocations"
          ([mkVBits W64 Signed 0, mkVBits W64 Signed 1, mkVBits W64 Signed 55], [0, 0, 0])
          ([v0, v1, v10], [h0.allocsMade, h1.allocsMade, h10.allocsMade])
  pure [c1, c2]

-- 4. Layout alignment-sorted packing for SLInlineProd and SLInlineOption.
checkPackedLayouts : Either String String
checkPackedLayouts = do
  let spec = MkUIRModule "pack_layout"
        [ (1, [[u8Ty, i64Ty, u8Ty]])       -- desc align => [i64, u8, u8] = 16B (was 24B!)
        , (2, [[], [i64Ty, u8Ty]])         -- asc align after i8 tag => [i8_tag, u8, i64] = 16B (was 24B!)
        ] [] []
      tbl = computeLayouts spec targetAppleM6
  Just pInfo <- pure (findSum 1 tbl) | Nothing => Left "missing packed prod layout"
  Just oInfo <- pure (findSum 2 tbl) | Nothing => Left "missing packed option layout"
  assertEq "alignment-sorted inline product and option pack into 16 bytes"
    (SLInlineProd [(1, i64Ty), (0, u8Ty), (2, u8Ty)] (MkSizeAlign 16 A8),
     SLInlineOption 0 1 [(1, u8Ty), (0, i64Ty)] (MkSizeAlign 16 A8))
    (pInfo.repr, oInfo.repr)

-- 5. Rewrite: pure allocating builtins don't flush heapCse, and pure calls CSE.
checkPureCallAndAllocCse : Either String String
checkPureCallAndAllocCse = do
  let sums : List (Nat, List (List Ty))
      sums = [(1, [[], [i64Ty, listTy]])]
      helper = MkFnGraph "pure_head_plus1" i64Ty 0
        [ bn 1 i64Ty 0 [0] (InstField 1 1 0)
        , bn 2 i64Ty 0 []  (InstConst (CBits W64 Signed 1))
        , bn 3 i64Ty 0 [1, 2] (InstAlu AluAdd)
        , (mkTermNode 4 0 [3] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 listTy Borrow] [] [1] 4 ]
      caller = MkFnGraph "cse_pure_entry" i64Ty 0
        [ bn 2 i64Ty 0 [0] (InstField 1 1 0)
        , bn 3 TBig  0 [1, 1] (InstExtCall (BuiltinCall SymBigAdd)) -- pure allocating builtin!
        , bn 4 i64Ty 0 [0] (InstField 1 1 0) -- must CSE with node 2!
        , bn 5 i64Ty 0 [0] (InstCall "pure_head_plus1")
        , bn 6 i64Ty 0 [0] (InstCall "pure_head_plus1") -- must CSE with node 5!
        , bn 7 i64Ty 0 [2, 4] (InstAlu AluAdd)
        , bn 8 i64Ty 0 [5, 6] (InstAlu AluAdd)
        , bn 9 i64Ty 0 [7, 8] (InstAlu AluAdd)
        , (mkTermNode 10 0 [9] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 listTy Borrow, MkBlockArg 1 TBig Borrow] [] [2, 3, 4, 5, 6] 10 ]
      m0 = MkUIRModule "cse_pure_entry" sums [] [helper, caller]
  _ <- assertOk "verify pre-CSE pure call" (verifyModule PhPostDefunc noImports m0)
  let (m1, _) = rewriteModuleWithStats targetAppleM6 m0
  _ <- assertOk "verify post-CSE pure call" (verifyModule PhPostDefunc noImports m1)
  fn1 <- findFn "cse_pure_entry" m1
  let (cAddr, h0) = allocCell 1 1 [mkVBits W64 Signed 20, VAtom 1 0] emptyHeap
  (v, _) <- evalFn m1 "cse_pure_entry" [VCell cAddr, VBig 5] h0
  assertEq "pure allocating builtin preserves heapCse and pure calls deduplicate"
    (1, 1, mkVBits W64 Signed 82)
    (countOp OpField fn1, countOp OpCall fn1, v)

-- 6. Borrow: always-aliased external call argument bypasses FBIP reservation.
checkAliasedBorrow : Either String String
checkAliasedBorrow = do
  let sums : List (Nat, List (List Ty))
      sums = [(1, [[], [i64Ty, listTy]])]
      -- helper(a : Owned, b : Owned) reads a.0 and builds Cons(a.0 + b.0, Nil).
      -- Both a and b are destructured in the same region as Con, so without the
      -- always-aliased check both would stay Owned for FBIP. When every external
      -- caller passes (x, x), neither can be unique on entry -> both infer Borrow!
      helper = MkFnGraph "aliased_helper" listTy 0
        [ bn 2 i64Ty 0 [0] (InstField 1 1 0)
        , bn 3 i64Ty 0 [1] (InstField 1 1 0)
        , bn 4 i64Ty 0 [2, 3] (InstAlu AluAdd)
        , bn 5 listTy 0 [] (InstConst (CAtom 1 0))
        , bn 6 listTy 0 [4, 5] (InstCon 1 1 FreshCell)
        , (mkTermNode 7 0 [6] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 listTy Owned, MkBlockArg 1 listTy Owned] [] [2, 3, 6] 7 ]
      entry = MkFnGraph "aliased_entry" listTy 0
        [ bn 1 listTy 0 [0, 0] (InstCall "aliased_helper")
        , (mkTermNode 2 0 [1] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 listTy Borrow] [] [1] 2 ]
      m0 = MkUIRModule "aliased_entry" sums [] [helper, entry]
      lt = computeLayouts m0 targetAppleM6
  _ <- assertOk "verify pre-borrow aliased" (verifyModule PhPostArrays noImports m0)
  let out = runMemoryPass (observeCalls m0) lt
  linked <- assertOk "verify post-memory aliased" (checkLinked PhPostMemory noImports out)
  _ <- assertOk "verify Perceus aliased" (verifyModulePerceus lt out linked)
  hFn <- findFn "aliased_helper" out
  assertEq "always-aliased helper parameters infer Borrow instead of FBIP reservation"
    [(listTy, Borrow), (listTy, Borrow)] hFn.params

-- 7. InlineSwitch: uniform OpJump boolean switch collapses directly to OpJump.
checkJoinBoolSwitchCollapse : Either String String
checkJoinBoolSwitchCollapse = do
  let fg = MkFnGraph "join_bool_sw" i64Ty 0
        [ (mkTermNode 1 0 [0] (InstSwitch [(1, 2)] 3)).node
        , (mkTermNode 4 1 [2] (InstSwitch [(1, 4)] 5)).node
        , bn 5 TBool 2 [] (InstConst (CBool True))
        , (mkTermNode 6 2 [5] (InstJump 1)).node
        , bn 7 TBool 3 [] (InstConst (CBool False))
        , (mkTermNode 8 3 [7] (InstJump 1)).node
        , bn 9 i64Ty 4 [] (InstConst (CBits W64 Signed 10))
        , (mkTermNode 10 4 [9] InstReturn).node
        , bn 11 i64Ty 5 [] (InstConst (CBits W64 Signed 20))
        , (mkTermNode 12 5 [11] InstReturn).node ]
        [ MkRegionNode 0 Nothing  RgnFnBody [MkBlockArg 0 TBool Borrow] [(0, 1)] [] 1
        , MkRegionNode 1 (Just 0) RgnJoin   [MkBlockArg 2 TBool Owned] [] [] 4
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [] 6
        , MkRegionNode 3 (Just 0) RgnSwitchArm [] [] [] 8
        , MkRegionNode 4 (Just 1) RgnSwitchArm [] [] [] 10
        , MkRegionNode 5 (Just 1) RgnSwitchArm [] [] [] 12 ]
      m0 = MkUIRModule "join_bool_sw" [] [] [fg]
  _ <- assertOk "verify pre-collapse join switch" (verifyModule PhPostDefunc noImports m0)
  let (fg1, changed) = runST (\_ => collapseBoolSwitchesST fg)
      m1 = { fns := [fg1] } m0
  _ <- assertOk "verify post-collapse join switch" (verifyModule PhPostDefunc noImports m1)
  (vT, _) <- evalFn m1 "join_bool_sw" [VBool True] emptyHeap
  (vF, _) <- evalFn m1 "join_bool_sw" [VBool False] emptyHeap
  assertEq "uniform OpJump boolean switch collapses to direct jump"
    (True, 1, mkVBits W64 Signed 10, mkVBits W64 Signed 20)
    (changed, countOp OpSwitch fg1, vT, vF)

-- 8. TailTrmc: borrowed-temp post-call DropFull promotes loop arg and lowers TRMC.
checkPostDropTrmc : Either String String
checkPostDropTrmc = do
  let sums : List (Nat, List (List Ty))
      sums = [(1, [[], [i64Ty, listTy]])]
      -- build_with_temp(n : i64, ctx : Borrow List) -> List:
      --   if n <= 0 then Nil
      --   else let tmp = Cons(n, Nil) -- owned temporary!
      --            rest = build_with_temp(n - 1, tmp)
      --            drop(tmp)          -- post-call DropFull!
      --            res = Cons(n, rest)
      --        in res
      fg = MkFnGraph "build_with_temp" listTy 0
        [ bn 2 i64Ty  0 [] (InstConst (CBits W64 Signed 0))
        , bn 3 TBool  0 [0, 2] (InstAlu AluSLe)
        , (mkTermNode 4 0 [3] (InstSwitch [(1, 1)] 2)).node
        , bn 5 listTy 1 [] (InstConst (CAtom 1 0))
        , (mkTermNode 6 1 [5] InstReturn).node
        , bn 7 listTy 2 [] (InstConst (CAtom 1 0))
        , bn 8 listTy 2 [0, 7] (InstCon 1 1 FreshCell)
        , bn 9 i64Ty  2 [] (InstConst (CBits W64 Signed 1))
        , bn 10 i64Ty 2 [0, 9] (InstAlu AluSub)
        , bn 11 listTy 2 [10, 8] (InstCall "build_with_temp")
        , bn 12 TUnit  2 [8] (InstDrop DropFull)
        , bn 13 listTy 2 [0, 11] (InstCon 1 1 FreshCell)
        , (mkTermNode 14 2 [13] InstReturn).node ]
        [ MkRegionNode 0 Nothing  RgnFnBody [MkBlockArg 0 i64Ty Borrow, MkBlockArg 1 listTy Borrow] [] [] 4
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] 6
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [8, 11, 12, 13] 14 ]
      m0 = MkUIRModule "build_with_temp" sums [] [fg]
      lt = computeLayouts m0 targetAppleM6
  _ <- assertOk "verify pre-TRMC post-drop" (verifyModule PhPostMemory noImports m0)
  let (m1, st) = runTailPassWithStats m0 lt
  ok1 <- assertOk "verify post-TRMC post-drop" (checkLinked PhPostTRMC noImports m1)
  _ <- assertOk "verify TRMC ownership & destination credits" (verifySpecializations lt m1 ok1)
  fn1 <- findFn "build_with_temp" m1
  let (initCtx, h0) = allocCell 1 1 [mkVBits W64 Signed 99, VAtom 1 0] emptyHeap
  (resV, h1) <- evalFn m1 "build_with_temp" [mkVBits W64 Signed 3, VCell initCtx] h0
  h2 <- assertOk "drop TRMC result" (dropVal DropFull resV h1)
  h3 <- assertOk "drop caller borrowed ctx" (dropVal DropFull (VCell initCtx) h2)
  assertEq "post-call borrowed-temp DropFull lowers to single-loop TRMC with 0 leaks"
    (1, True, True, 0)
    (st.trmcLoopsLowered,
     any (\r => r.kind == RgnLoop) fn1.regions,
     any (\n => n.op == OpHole) fn1.nodes,
     h3.liveAllocCount)

public export
runWave3Suite : Either String (List String)
runWave3Suite = do
  n <- checkOptNotes
  p <- checkProfileHints
  s <- checkScalarSplit
  l <- checkPackedLayouts
  r <- checkPureCallAndAllocCse
  b <- checkAliasedBorrow
  j <- checkJoinBoolSwitchCollapse
  t <- checkPostDropTrmc
  Right (n ++ p ++ s ++ [l, r, b, j, t])
