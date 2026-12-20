-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Contracts for inlining, constructor specialization and string writers.
||| Each optimized entry must validate and give the specified result.
module UOp.Pass.TestInline

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.Eval
import UOp.ExtSym
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Pass.Demand
import UOp.Pass.Inline
import UOp.Pass.InlineCaf
import UOp.Pass.InlineEnv
import UOp.Pass.InlineSpec
import UOp.Pass.Pipeline
import UOp.Pass.Rewrite
import UOp.Pass.StrWriter

%default total

assertEq : (Eq a, Show a) => String -> a -> a -> Either String String
assertEq lbl expected actual =
  if expected == actual
    then Right ("PASS: " ++ lbl)
    else Left ("FAIL: " ++ lbl ++ "\n  expected: " ++ show expected ++ "\n  actual:   " ++ show actual)

assertOk : Show e => String -> Either e a -> Either String a
assertOk _ (Right x) = Right x
assertOk lbl (Left err) = Left ("FAIL: " ++ lbl ++ ": " ++ show err)

i64Ty, u32Ty, pairTy, maybeTy, closTy : Ty
i64Ty = TInt W64 Signed
u32Ty = TInt W32 Unsigned
pairTy = TSum 0
maybeTy = TSum 1
closTy = TSum 2

testSums : List (Nat, List (List Ty))
testSums = [(0, [[i64Ty, i64Ty]]), (1, [[], [i64Ty]]), (2, [[i64Ty], []])]

twoInts : List BlockArg
twoInts = [MkBlockArg 0 i64Ty Borrow, MkBlockArg 1 i64Ty Borrow]

flagAndInt : List BlockArg
flagAndInt = [MkBlockArg 0 TBool Borrow, MkBlockArg 1 i64Ty Borrow]

mkGuardLeafMod : UIRModule
mkGuardLeafMod =
  let safeDiv = MkFnGraph "safe_div" i64Ty 0
        [ bindNode 2 i64Ty 0 [1] (InstGuard GuardNonZero CrashDivisionByZero (MkLoc "" 0 0))
        , bindNode 3 i64Ty 0 [0, 2] (InstAlu AluEuclidDiv)
        , (mkTermNode 4 0 [3] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody twoInts [] [2] 4 ]
      caller = MkFnGraph "main_div" i64Ty 0
        [ bindNode 2 i64Ty 0 [0, 1] (InstCall "safe_div")
        , (mkTermNode 3 0 [2] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody twoInts [] [2] 3 ]
  in MkUIRModule caller.fnName [] [] [safeDiv, caller]

mkConEtaMod : UIRModule
mkConEtaMod =
  let fg = MkFnGraph "id_pair" pairTy 0
        [ bindNode 1 i64Ty 0 [0] (InstField 0 0 0)
        , bindNode 2 i64Ty 0 [0] (InstField 0 0 1)
        , bindNode 3 pairTy 0 [1, 2] (InstCon 0 0 FreshCell)
        , (mkTermNode 4 0 [3] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 pairTy Owned] [] [1, 2, 3] 4 ]
  in MkUIRModule fg.fnName testSums [] [fg]

-- Subtraction distinguishes the two orders of the unboxed join arguments.
mkProductJoinMod : UIRModule
mkProductJoinMod =
  let args = flagAndInt ++ [MkBlockArg 2 i64Ty Borrow]
      fg = MkFnGraph "pick_pair" i64Ty 0
        [ (mkTermNode 3 0 [0] (InstSwitch [(1, 2)] 3)).node
        , bindNode 5 i64Ty 1 [4] (InstField 0 0 0)
        , bindNode 6 i64Ty 1 [4] (InstField 0 0 1)
        , bindNode 7 i64Ty 1 [5, 6] (InstAlu AluSub)
        , (mkTermNode 8 1 [7] InstReturn).node
        , bindNode 9 pairTy 2 [1, 2] (InstCon 0 0 FreshCell)
        , (mkTermNode 10 2 [9] (InstJump 1)).node
        , bindNode 11 pairTy 3 [2, 1] (InstCon 0 0 FreshCell)
        , (mkTermNode 12 3 [11] (InstJump 1)).node ]
        [ MkRegionNode 0 Nothing  RgnFnBody args [(0, 1)] [] 3
        , MkRegionNode 1 (Just 0) RgnJoin [MkBlockArg 4 pairTy Owned] [] [5, 6] 8
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [9] 10
        , MkRegionNode 3 (Just 0) RgnSwitchArm [] [] [11] 12 ]
  in MkUIRModule fg.fnName testSums [] [fg]

mkTagWhereMod : UIRModule
mkTagWhereMod =
  let fg = MkFnGraph "is_just_cond" TBool 0
        [ bindNode 2 maybeTy 0 [1] (InstCon 1 1 FreshCell)
        , bindNode 3 maybeTy 0 [] (InstConst (CAtom 1 0))
        , bindNode 4 maybeTy 0 [0, 2, 3] InstWhere
        , bindNode 5 u32Ty 0 [4] InstTag
        , (mkTermNode 6 0 [5] (InstSwitch [(1, 1)] 2)).node
        , bindNode 7 TBool 1 [] (InstConst (CBool True))
        , (mkTermNode 8 1 [7] InstReturn).node
        , bindNode 9 TBool 2 [] (InstConst (CBool False))
        , (mkTermNode 10 2 [9] InstReturn).node ]
        [ MkRegionNode 0 Nothing  RgnFnBody flagAndInt [] [2, 4, 5] 6
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] 8
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [] 10 ]
  in MkUIRModule fg.fnName testSums [] [fg]

mkThreadJoinMod : UIRModule
mkThreadJoinMod =
  let fg = MkFnGraph "thread_maybe" i64Ty 0
        [ (mkTermNode 2 0 [0] (InstSwitch [(1, 4)] 5)).node
        , bindNode 4 u32Ty 1 [3] InstTag
        , (mkTermNode 5 1 [4] (InstSwitch [(1, 2)] 3)).node
        , bindNode 6 i64Ty 2 [3] (InstField 1 1 0)
        , bindNode 7 i64Ty 2 [] (InstConst (CBits W64 Signed 10))
        , bindNode 8 i64Ty 2 [6, 7] (InstAlu AluAdd)
        , (mkTermNode 9 2 [8] InstReturn).node
        , bindNode 10 i64Ty 3 [] (InstConst (CBits W64 Signed 0))
        , (mkTermNode 11 3 [10] InstReturn).node
        , bindNode 12 maybeTy 4 [1] (InstCon 1 1 FreshCell)
        , (mkTermNode 13 4 [12] (InstJump 1)).node
        , bindNode 14 maybeTy 5 [] (InstConst (CAtom 1 0))
        , (mkTermNode 15 5 [14] (InstJump 1)).node ]
        [ MkRegionNode 0 Nothing  RgnFnBody flagAndInt [(0, 1)] [] 2
        , MkRegionNode 1 (Just 0) RgnJoin [MkBlockArg 3 maybeTy Owned] [] [4] 5
        , MkRegionNode 2 (Just 1) RgnSwitchArm [] [] [6] 9
        , MkRegionNode 3 (Just 1) RgnSwitchArm [] [] [] 11
        , MkRegionNode 4 (Just 0) RgnSwitchArm [] [] [12] 13
        , MkRegionNode 5 (Just 0) RgnSwitchArm [] [] [] 15 ]
  in MkUIRModule fg.fnName testSums [] [fg]

-- The captured addend stays fixed across the recursive call.
mkSpecClosMod : UIRModule
mkSpecClosMod =
  let args = [MkBlockArg 0 closTy Borrow, MkBlockArg 1 i64Ty Borrow]
      applyClos = MkFnGraph "apply_clos" i64Ty 0
        [ bindNode 2 u32Ty 0 [0] InstTag
        , (mkTermNode 3 0 [2] (InstSwitch [(0, 1)] 2)).node
        , bindNode 4 i64Ty 1 [0] (InstField 2 0 0)
        , bindNode 5 i64Ty 1 [1, 4] (InstAlu AluAdd)
        , (mkTermNode 6 1 [5] InstReturn).node
        , (mkTermNode 7 2 [] (InstCrash CrashPremiseFalse (MkLoc "" 0 0))).node ]
        [ MkRegionNode 0 Nothing RgnFnBody args [] [2] 3
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [4] 6
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [] 7 ]
      sumWith = MkFnGraph "sum_with" i64Ty 0
        [ bindNode 3 i64Ty 0 [] (InstConst (CBits W64 Signed 0))
        , bindNode 4 TBool 0 [1, 3] (InstAlu AluEq)
        , (mkTermNode 5 0 [4] (InstSwitch [(1, 1)] 2)).node
        , (mkTermNode 6 1 [2] InstReturn).node
        , bindNode 7 i64Ty 2 [0, 1] (InstCall "apply_clos")
        , bindNode 8 i64Ty 2 [] (InstConst (CBits W64 Signed 1))
        , bindNode 9 i64Ty 2 [1, 8] (InstAlu AluSub)
        , bindNode 10 i64Ty 2 [2, 7] (InstAlu AluAdd)
        , (mkTermNode 11 2 [0, 9, 10] (InstTailCall "sum_with")).node ]
        [ MkRegionNode 0 Nothing RgnFnBody (args ++ [MkBlockArg 2 i64Ty Borrow]) [] [] 5
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] 6
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [7] 11 ]
      entry = MkFnGraph "spec_entry" i64Ty 0
        [ bindNode 2 closTy 0 [0] (InstCon 2 0 FreshCell)
        , bindNode 3 i64Ty 0 [] (InstConst (CBits W64 Signed 0))
        , bindNode 4 i64Ty 0 [2, 1, 3] (InstCall "sum_with")
        , (mkTermNode 5 0 [4] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody twoInts [] [2, 4] 5 ]
  in MkUIRModule entry.fnName testSums [] [applyClos, sumWith, entry]

mkNonEscapingMemoMod : UIRModule
mkNonEscapingMemoMod =
  let fg = MkFnGraph "force_local" i64Ty 0
        [ bindNode 1 (TMemo i64Ty) 0 [0] (InstMemoDelay False 1)
        , bindNode 2 i64Ty 0 [1] (InstMemoForce (MkLoc "" 0 0))
        , (mkTermNode 3 0 [2] InstReturn).node
        , bindNode 5 i64Ty 1 [] (InstConst (CBits W64 Signed 3))
        , bindNode 6 i64Ty 1 [4, 5] (InstAlu AluMul)
        , bindNode 7 i64Ty 1 [] (InstConst (CBits W64 Signed 1))
        , bindNode 8 i64Ty 1 [6, 7] (InstAlu AluAdd)
        , (mkTermNode 9 1 [8] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 i64Ty Borrow] [] [1, 2] 3
        , MkRegionNode 1 (Just 0) RgnMemo [MkBlockArg 4 i64Ty Owned] [] [] 9 ]
  in MkUIRModule fg.fnName [] [] [fg]

signed : Integer -> Val
signed = mkVBits W64 Signed

countOp : Op -> FnGraph -> Nat
countOp target fg = length (filter (\nd => nd.op == target) fg.nodes)

findFn : String -> UIRModule -> Either String FnGraph
findFn name m = case find (\f => f.fnName == name) m.fns of
  Nothing => Left ("missing function @" ++ name)
  Just f => Right f

checkedEntry : UIRModule -> Either String FnGraph
checkedEntry m = do
  _ <- assertOk ("verify @" ++ m.entryName) (verifyModule PhPostDefunc noImports m)
  findFn m.entryName m

eval : UIRModule -> FnGraph -> List Val -> Heap -> Either String Val
eval m f args heap = case runFn 512 m.fns f args heap of
  OutReturned v _ => Right v
  OutCrashed c _ _ => Left ("eval @" ++ f.fnName ++ " crashed: " ++ show c)
  OutExited c _ => Left ("eval @" ++ f.fnName ++ " exited: " ++ show c)
  OutFault fault _ => Left ("eval @" ++ f.fnName ++ " fault: " ++ show fault)

inlined : UIRModule -> Either String (UIRModule, FnGraph, InlineStats)
inlined m = do
  _ <- assertOk ("input @" ++ m.entryName) (verifyModule PhPreDefunc noImports m)
  demands <- discoverDemands m
  plan <- planConstructorDemands (moduleTypeEnv (demandProgram demands)) demands
  _ <- assertOk "verify constructor plan" (verifyModule PhPostDefunc noImports (plannedConstructors plan))
  let (out, stats) = inlineModuleWithStats plan
  entry <- checkedEntry out
  Right (out, entry, stats)

mkPureCafMod : UIRModule
mkPureCafMod =
  let work = MkFnGraph "work_fn" i64Ty 0
        [ bindNode 1 i64Ty 0 [] (InstConst (CBits W64 Signed 2))
        , bindNode 2 i64Ty 0 [0, 1] (InstAlu AluMul)
        , (mkTermNode 3 0 [2] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 i64Ty Borrow] [] [] 3 ]
      caf = MkFnGraph "big_const" i64Ty 0
        [ bindNode 0 i64Ty 0 [] (InstConst (CBits W64 Signed 21))
        , bindNode 1 i64Ty 0 [0] (InstCall "work_fn")
        , (mkTermNode 2 0 [1] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [] [] [1] 2 ]
      entry = MkFnGraph "caf_entry" i64Ty 0
        [ bindNode 0 i64Ty 0 [] (InstCall "big_const")
        , bindNode 1 i64Ty 0 [] (InstCall "big_const")
        , bindNode 2 i64Ty 0 [0, 1] (InstAlu AluAdd)
        , (mkTermNode 3 0 [2] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [] [] [0, 1] 3 ]
  in MkUIRModule entry.fnName [] [] [work, caf, entry]

mkTailAccStrMod : UIRModule
mkTailAccStrMod =
  let args = [MkBlockArg 0 i64Ty Borrow, MkBlockArg 1 TStr Borrow, MkBlockArg 2 TStr Owned]
      rep = MkFnGraph "rep_tail" TStr 0
        [ bindNode 3 i64Ty 0 [] (InstConst (CBits W64 Signed 0))
        , bindNode 4 TBool 0 [0, 3] (InstAlu AluEq)
        , (mkTermNode 5 0 [4] (InstSwitch [(1, 1)] 2)).node
        , (mkTermNode 6 1 [2] InstReturn).node
        , bindNode 7 TStr 2 [2, 1] (InstExtCall (BuiltinCall SymStrConcat))
        , bindNode 8 i64Ty 2 [] (InstConst (CBits W64 Signed 1))
        , bindNode 9 i64Ty 2 [0, 8] (InstAlu AluSub)
        , (mkTermNode 10 2 [9, 1, 7] (InstTailCall "rep_tail")).node ]
        [ MkRegionNode 0 Nothing RgnFnBody args [] [] 5
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] 6
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [7] 10 ]
  in MkUIRModule rep.fnName [] [] [rep]

mkSelfRecStrMod : UIRModule
mkSelfRecStrMod =
  let wrap = MkFnGraph "wrap_rec" TStr 0
        [ bindNode 1 i64Ty 0 [] (InstConst (CBits W64 Signed 0))
        , bindNode 2 TBool 0 [0, 1] (InstAlu AluEq)
        , (mkTermNode 3 0 [2] (InstSwitch [(1, 1)] 2)).node
        , bindNode 4 TStr 1 [] (InstConst (CStr "*"))
        , (mkTermNode 5 1 [4] InstReturn).node
        , bindNode 6 i64Ty 2 [] (InstConst (CBits W64 Signed 1))
        , bindNode 7 i64Ty 2 [0, 6] (InstAlu AluSub)
        , bindNode 8 TStr 2 [7] (InstCall "wrap_rec")
        , bindNode 9 TStr 2 [] (InstConst (CStr "("))
        , bindNode 10 TStr 2 [] (InstConst (CStr ")"))
        , bindNode 11 TStr 2 [9, 8, 10] (InstExtCall (BuiltinCall SymStrConcat))
        , (mkTermNode 12 2 [11] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 i64Ty Borrow] [] [] 3
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] 5
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [8, 11] 12 ]
  in MkUIRModule wrap.fnName [] [] [wrap]

mkShowParensSelfRecMod : UIRModule
mkShowParensSelfRecMod =
  let args = [MkBlockArg 0 TBool Borrow, MkBlockArg 1 i64Ty Borrow]
      showN = MkFnGraph "show_nest" TStr 0
        [ bindNode 2 i64Ty 0 [] (InstConst (CBits W64 Signed 0))
        , bindNode 3 TBool 0 [1, 2] (InstAlu AluEq)
        , (mkTermNode 4 0 [3] (InstSwitch [(1, 1)] 2)).node
        , bindNode 5 TStr 1 [] (InstConst (CStr "Open"))
        , (mkTermNode 6 1 [5] InstReturn).node
        , bindNode 7 i64Ty 2 [] (InstConst (CBits W64 Signed 1))
        , bindNode 8 i64Ty 2 [1, 7] (InstAlu AluSub)
        , bindNode 9 TBool 2 [] (InstConst (CBool True))
        , bindNode 10 TStr 2 [9, 8] (InstCall "show_nest")
        , bindNode 11 TStr 2 [] (InstConst (CStr "Wrap "))
        , bindNode 12 TStr 2 [11, 10] (InstExtCall (BuiltinCall SymStrConcat))
        , (mkTermNode 13 2 [0] (InstSwitch [(1, 4)] 3)).node
        , (mkTermNode 14 3 [12] InstReturn).node
        , bindNode 15 TStr 4 [] (InstConst (CStr "("))
        , bindNode 16 TStr 4 [] (InstConst (CStr ")"))
        , bindNode 17 TStr 4 [15, 12, 16] (InstExtCall (BuiltinCall SymStrConcat))
        , (mkTermNode 18 4 [17] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody args [] [] 4
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] 6
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [10, 12] 13
        , MkRegionNode 3 (Just 2) RgnSwitchArm [] [] [] 14
        , MkRegionNode 4 (Just 2) RgnSwitchArm [] [] [17] 18 ]
  in MkUIRModule showN.fnName [] [] [showN]

-- An arm that discards the recursive call must refuse lowering so eager
-- crashes or divergence inside the call are never skipped.
mkSwitchSkipSelfMod : UIRModule
mkSwitchSkipSelfMod =
  let args = [MkBlockArg 0 TBool Borrow, MkBlockArg 1 i64Ty Borrow]
      fg = MkFnGraph "skip_rec" TStr 0
        [ bindNode 2 i64Ty 0 [] (InstConst (CBits W64 Signed 0))
        , bindNode 3 TBool 0 [1, 2] (InstAlu AluEq)
        , (mkTermNode 4 0 [3] (InstSwitch [(1, 1)] 2)).node
        , (mkTermNode 5 1 [] (InstCrash CrashNoClauseMatched (MkLoc "" 0 0))).node
        , bindNode 6 i64Ty 2 [] (InstConst (CBits W64 Signed 1))
        , bindNode 7 i64Ty 2 [1, 6] (InstAlu AluSub)
        , bindNode 8 TStr 2 [0, 7] (InstCall "skip_rec")
        , (mkTermNode 9 2 [0] (InstSwitch [(1, 4)] 3)).node
        , bindNode 10 TStr 3 [] (InstConst (CStr "("))
        , bindNode 11 TStr 3 [] (InstConst (CStr ")"))
        , bindNode 12 TStr 3 [10, 8, 11] (InstExtCall (BuiltinCall SymStrConcat))
        , (mkTermNode 13 3 [12] InstReturn).node
        , bindNode 14 TStr 4 [] (InstConst (CStr "dropped"))
        , (mkTermNode 15 4 [14] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody args [] [] 4
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] 5
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [8] 9
        , MkRegionNode 3 (Just 2) RgnSwitchArm [] [] [12] 13
        , MkRegionNode 4 (Just 2) RgnSwitchArm [] [] [] 15 ]
  in MkUIRModule fg.fnName [] [] [fg]

-- A non-concat statement after the self-call before the switch must refuse
-- lowering instead of hoisting or dropping effects.
mkSwitchGuardAfterSelfMod : UIRModule
mkSwitchGuardAfterSelfMod =
  let args = [MkBlockArg 0 TBool Borrow, MkBlockArg 1 i64Ty Borrow]
      fg = MkFnGraph "guard_after_rec" TStr 0
        [ bindNode 2 i64Ty 0 [] (InstConst (CBits W64 Signed 0))
        , bindNode 3 TBool 0 [1, 2] (InstAlu AluEq)
        , (mkTermNode 4 0 [3] (InstSwitch [(1, 1)] 2)).node
        , bindNode 5 TStr 1 [] (InstConst (CStr "*"))
        , (mkTermNode 6 1 [5] InstReturn).node
        , bindNode 7 i64Ty 2 [] (InstConst (CBits W64 Signed 1))
        , bindNode 8 i64Ty 2 [1, 7] (InstAlu AluSub)
        , bindNode 9 TStr 2 [0, 8] (InstCall "guard_after_rec")
        , bindNode 10 i64Ty 2 [8] (InstGuard GuardNonZero CrashDivisionByZero (MkLoc "" 0 0))
        , (mkTermNode 11 2 [0] (InstSwitch [(1, 4)] 3)).node
        , (mkTermNode 12 3 [9] InstReturn).node
        , bindNode 13 TStr 4 [] (InstConst (CStr "("))
        , bindNode 14 TStr 4 [] (InstConst (CStr ")"))
        , bindNode 15 TStr 4 [13, 9, 14] (InstExtCall (BuiltinCall SymStrConcat))
        , (mkTermNode 16 4 [15] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody args [] [] 4
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] 6
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [9, 10] 11
        , MkRegionNode 3 (Just 2) RgnSwitchArm [] [] [] 12
        , MkRegionNode 4 (Just 2) RgnSwitchArm [] [] [15] 16 ]
  in MkUIRModule fg.fnName [] [] [fg]

-- Reusing the self-call twice in a switch arm must refuse lowering.
mkSwitchDupSelfMod : UIRModule
mkSwitchDupSelfMod =
  let args = [MkBlockArg 0 TBool Borrow, MkBlockArg 1 i64Ty Borrow]
      fg = MkFnGraph "dup_rec" TStr 0
        [ bindNode 2 i64Ty 0 [] (InstConst (CBits W64 Signed 0))
        , bindNode 3 TBool 0 [1, 2] (InstAlu AluEq)
        , (mkTermNode 4 0 [3] (InstSwitch [(1, 1)] 2)).node
        , bindNode 5 TStr 1 [] (InstConst (CStr "*"))
        , (mkTermNode 6 1 [5] InstReturn).node
        , bindNode 7 i64Ty 2 [] (InstConst (CBits W64 Signed 1))
        , bindNode 8 i64Ty 2 [1, 7] (InstAlu AluSub)
        , bindNode 9 TStr 2 [0, 8] (InstCall "dup_rec")
        , bindNode 10 TStr 2 [] (InstConst (CStr "a"))
        , bindNode 11 TStr 2 [10, 9] (InstExtCall (BuiltinCall SymStrConcat))
        , (mkTermNode 12 2 [0] (InstSwitch [(1, 4)] 3)).node
        , (mkTermNode 13 3 [11] InstReturn).node
        , bindNode 14 TStr 4 [11, 11] (InstExtCall (BuiltinCall SymStrConcat))
        , (mkTermNode 15 4 [14] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody args [] [] 4
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] 6
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [9, 11] 12
        , MkRegionNode 3 (Just 2) RgnSwitchArm [] [] [] 13
        , MkRegionNode 4 (Just 2) RgnSwitchArm [] [] [14] 15 ]
  in MkUIRModule fg.fnName [] [] [fg]

-- Depth-2 nested switch after a single self-call (double showParens / nested
-- conditional wrapper) with intermediate concat in arm 4 and mixed tail/framed leaves.
mkNestedShowParensSelfRecMod : UIRModule
mkNestedShowParensSelfRecMod =
  let args = [MkBlockArg 0 TBool Borrow, MkBlockArg 1 TBool Borrow, MkBlockArg 2 i64Ty Borrow]
      fg = MkFnGraph "show_nested" TStr 0
        [ bindNode 3 i64Ty 0 [] (InstConst (CBits W64 Signed 0))
        , bindNode 4 TBool 0 [2, 3] (InstAlu AluEq)
        , (mkTermNode 5 0 [4] (InstSwitch [(1, 1)] 2)).node
        , bindNode 6 TStr 1 [] (InstConst (CStr "Open"))
        , (mkTermNode 7 1 [6] InstReturn).node
        , bindNode 8 i64Ty 2 [] (InstConst (CBits W64 Signed 1))
        , bindNode 9 i64Ty 2 [2, 8] (InstAlu AluSub)
        , bindNode 10 TBool 2 [] (InstConst (CBool True))
        , bindNode 11 TStr 2 [10, 1, 9] (InstCall "show_nested")
        , bindNode 12 TStr 2 [] (InstConst (CStr "Tag "))
        , bindNode 13 TStr 2 [12, 11] (InstExtCall (BuiltinCall SymStrConcat))
        , (mkTermNode 14 2 [1] (InstSwitch [(1, 4)] 3)).node
        , (mkTermNode 15 3 [0] (InstSwitch [(1, 6)] 5)).node
        , (mkTermNode 16 5 [13] InstReturn).node
        , bindNode 17 TStr 6 [] (InstConst (CStr "("))
        , bindNode 18 TStr 6 [] (InstConst (CStr ")"))
        , bindNode 19 TStr 6 [17, 13, 18] (InstExtCall (BuiltinCall SymStrConcat))
        , (mkTermNode 20 6 [19] InstReturn).node
        , bindNode 21 TStr 4 [] (InstConst (CStr "["))
        , bindNode 22 TStr 4 [] (InstConst (CStr "]"))
        , bindNode 23 TStr 4 [21, 13, 22] (InstExtCall (BuiltinCall SymStrConcat))
        , (mkTermNode 24 4 [0] (InstSwitch [(1, 8)] 7)).node
        , (mkTermNode 25 7 [23] InstReturn).node
        , bindNode 26 TStr 8 [] (InstConst (CStr "("))
        , bindNode 27 TStr 8 [] (InstConst (CStr ")"))
        , bindNode 28 TStr 8 [26, 23, 27] (InstExtCall (BuiltinCall SymStrConcat))
        , (mkTermNode 29 8 [28] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody args [] [] 5
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] 7
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [11, 13] 14
        , MkRegionNode 3 (Just 2) RgnSwitchArm [] [] [] 15
        , MkRegionNode 4 (Just 2) RgnSwitchArm [] [] [23] 24
        , MkRegionNode 5 (Just 3) RgnSwitchArm [] [] [] 16
        , MkRegionNode 6 (Just 3) RgnSwitchArm [] [] [19] 20
        , MkRegionNode 7 (Just 4) RgnSwitchArm [] [] [] 25
        , MkRegionNode 8 (Just 4) RgnSwitchArm [] [] [28] 29 ]
  in MkUIRModule fg.fnName [] [] [fg]

-- A depth-2 leaf discarding the self-call must refuse lowering and preserve
-- eager crashes inside the recursive call.
mkNestedSwitchSkipSelfMod : UIRModule
mkNestedSwitchSkipSelfMod =
  let args = [MkBlockArg 0 TBool Borrow, MkBlockArg 1 TBool Borrow, MkBlockArg 2 i64Ty Borrow]
      fg = MkFnGraph "skip_nested" TStr 0
        [ bindNode 3 i64Ty 0 [] (InstConst (CBits W64 Signed 0))
        , bindNode 4 TBool 0 [2, 3] (InstAlu AluEq)
        , (mkTermNode 5 0 [4] (InstSwitch [(1, 1)] 2)).node
        , (mkTermNode 6 1 [] (InstCrash CrashNoClauseMatched (MkLoc "" 0 0))).node
        , bindNode 7 i64Ty 2 [] (InstConst (CBits W64 Signed 1))
        , bindNode 8 i64Ty 2 [2, 7] (InstAlu AluSub)
        , bindNode 9 TStr 2 [0, 1, 8] (InstCall "skip_nested")
        , (mkTermNode 10 2 [1] (InstSwitch [(1, 4)] 3)).node
        , (mkTermNode 11 3 [0] (InstSwitch [(1, 6)] 5)).node
        , bindNode 12 TStr 5 [] (InstConst (CStr "("))
        , bindNode 13 TStr 5 [] (InstConst (CStr ")"))
        , bindNode 14 TStr 5 [12, 9, 13] (InstExtCall (BuiltinCall SymStrConcat))
        , (mkTermNode 15 5 [14] InstReturn).node
        , bindNode 16 TStr 6 [] (InstConst (CStr "dropped"))
        , (mkTermNode 17 6 [16] InstReturn).node
        , bindNode 18 TStr 4 [] (InstConst (CStr "["))
        , bindNode 19 TStr 4 [] (InstConst (CStr "]"))
        , bindNode 20 TStr 4 [18, 9, 19] (InstExtCall (BuiltinCall SymStrConcat))
        , (mkTermNode 21 4 [20] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody args [] [] 5
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] 6
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [9] 10
        , MkRegionNode 3 (Just 2) RgnSwitchArm [] [] [] 11
        , MkRegionNode 4 (Just 2) RgnSwitchArm [] [] [20] 21
        , MkRegionNode 5 (Just 3) RgnSwitchArm [] [] [14] 15
        , MkRegionNode 6 (Just 3) RgnSwitchArm [] [] [] 17 ]
  in MkUIRModule fg.fnName [] [] [fg]

mkIfConvMinMod : UIRModule
mkIfConvMinMod =
  let fg = MkFnGraph "min_i64" i64Ty 0
        [ bindNode 2 TBool 0 [0, 1] (InstAlu AluSLt)
        , (mkTermNode 3 0 [2] (InstSwitch [(1, 1)] 2)).node
        , (mkTermNode 4 1 [0] InstReturn).node
        , (mkTermNode 5 2 [1] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody twoInts [] [] 3
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] 4
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [] 5 ]
  in MkUIRModule fg.fnName [] [] [fg]

-- Follow the wrapper's call. The worker's generated name is immaterial.
writer : UIRModule -> (StrWriterStats -> Nat) -> Nat -> List Val -> String -> Either String String
writer m lowered puts args expected = do
  source <- either (Left . show) Right (admitSource noImports (LibraryImage []) m.entryName m)
  let (out, stats) = lowerStringWritersWithStats m
  wrapper <- checkedEntry out
  let [callee] = map (.callee) (mapMaybe directCall wrapper.nodes)
    | _ => Left ("expected a single writer call in @" ++ m.entryName)
  worker <- findFn callee out
  value <- eval out wrapper args emptyHeap
  finished <- assertOk ("full pipeline @" ++ m.entryName) (runMiddleEnd targetAppleM6 noImports source)
  assertEq ("String writer @" ++ m.entryName ++ " appends pieces and freezes the builder")
    (1, 0, True, 0, True, VStr expected, 1)
    (lowered stats, calls SymStrConcat worker, calls SymStrPutS worker >= puts,
     calls SymStrConcat wrapper, calls SymStrFreeze wrapper >= 1, value,
     lowered (pipelineStats finished).strWriterStats)
  where
    calls : BuiltinSym -> FnGraph -> Nat
    calls sym f = length (filter (\n => n.instr == InstExtCall (BuiltinCall sym)) f.nodes)

public export
runInlineAndStrWriterSuite : Either String (List String)
runInlineAndStrWriterSuite = do
  (m1, f1, st1) <- inlined mkGuardLeafMod
  quotient <- eval m1 f1 [signed 42, signed 6] emptyHeap
  let OutCrashed CrashDivisionByZero _ _ = runFn 512 m1.fns f1 [signed 42, signed 0] emptyHeap
    | _ => Left "inlined division by zero must crash at its guard"
  c1 <- assertEq "Guarded leaf is inlined and preserves division by zero"
    (1, 0, signed 7) (st1.callsInlined, countOp OpCall f1, quotient)

  (m2, f2, _) <- inlined mkConEtaMod
  let (address, heap) = allocCell 0 0 [signed 11, signed 31] emptyHeap
  pair <- eval m2 f2 [VCell address] heap
  c2 <- assertEq "Constructor eta reduction returns the input pair without rebuilding it"
    (0, 0, VCell address) (countOp OpCon f2, countOp OpField f2, pair)

  (m3, f3, st3) <- inlined mkProductJoinMod
  forward <- eval m3 f3 [VBool True, signed 53, signed 11] emptyHeap
  backward <- eval m3 f3 [VBool False, signed 53, signed 11] emptyHeap
  c3 <- assertEq "Unboxed product join preserves field order on both incoming edges"
    (True, 0, 0, signed 42, signed (-42))
    (st3.joinsSimplified > 0, countOp OpCon f3, countOp OpField f3, forward, backward)

  (m4, f4, _) <- inlined mkTagWhereMod
  present <- eval m4 f4 [VBool True, signed 9] emptyHeap
  absent <- eval m4 f4 [VBool False, signed 9] emptyHeap
  c4 <- assertEq "Tag of conditional constructor collapses the boolean switch"
    (0, VBool True, VBool False) (countOp OpSwitch f4, present, absent)

  (m5, f5, st5) <- inlined mkThreadJoinMod
  some <- eval m5 f5 [VBool True, signed 5] emptyHeap
  none <- eval m5 f5 [VBool False, signed 5] emptyHeap
  c5 <- assertEq "Known constructors thread both join edges without a box"
    (True, False, 0, 0, signed 15, signed 0)
    (st5.joinsSimplified > 0, any (\r => r.kind == RgnJoin) f5.regions,
     countOp OpCon f5, countOp OpField f5, some, none)

  (m6, f6, st6) <- inlined mkSpecClosMod
  sum <- eval m6 f6 [signed 10, signed 4] emptyHeap
  c6 <- assertEq "Specialization removes the invariant closure allocation"
    (True, 0, signed 50) (st6.specsCreated > 0, countOp OpCon f6, sum)

  (m7, f7, st7) <- inlined mkNonEscapingMemoMod
  forced <- eval m7 f7 [signed 7] emptyHeap
  c7 <- assertEq "Inlining a local memo preserves its capture"
    (1, 0, 0, signed 22) (st7.memosInlined, countOp OpMemoDelay f7, countOp OpMemoForce f7, forced)

  _ <- assertOk "pure CAF input" (verifyModule PhPreDefunc noImports mkPureCafMod)
  let (m8, memoized) = memoizePureCafs mkPureCafMod
  f8 <- checkedEntry m8
  caf <- findFn "big_const" m8
  let delayed = any (\n => case n.instr of InstMemoDelay True _ => True; _ => False) caf.nodes
  twice <- eval m8 f8 [] emptyHeap
  c8 <- assertEq "Repeated pure nullary work uses a CAF delay and force"
    (1, True, 1, signed 84) (memoized, delayed, countOp OpMemoForce caf, twice)

  c9 <- writer mkTailAccStrMod tailAccLowered 1 [signed 4, VStr "ab", VStr "!"] "!abababab"
  c10 <- writer mkSelfRecStrMod selfRecLowered 2 [signed 3] "(((*)))"
  c10a <- writer mkShowParensSelfRecMod selfRecLowered 3 [VBool False, signed 3] "Wrap (Wrap (Wrap Open))"
  c10b <- writer mkShowParensSelfRecMod selfRecLowered 3 [VBool True, signed 3] "(Wrap (Wrap (Wrap Open)))"
  let (outSkip, stSkip) = lowerStringWritersWithStats mkSwitchSkipSelfMod
  fSkip <- checkedEntry outSkip
  let OutCrashed CrashNoClauseMatched _ _ = runFn 512 outSkip.fns fSkip [VBool True, signed 2] emptyHeap
    | _ => Left "discarding arm after self-call must preserve eager crash"
  let (_, stGuard) = lowerStringWritersWithStats mkSwitchGuardAfterSelfMod
  let (_, stDup) = lowerStringWritersWithStats mkSwitchDupSelfMod
  c10c <- assertEq "Switch self-rec refuses discarding arm, trailing effect, and duplicate self use"
    (0, 0, 0) (stSkip.selfRecLowered, stGuard.selfRecLowered, stDup.selfRecLowered)
  c10d <- writer mkNestedShowParensSelfRecMod selfRecLowered 5 [VBool False, VBool True, signed 3] "[Tag ([Tag ([Tag Open])])]"
  c10e <- writer mkNestedShowParensSelfRecMod selfRecLowered 5 [VBool False, VBool False, signed 3] "Tag (Tag (Tag Open))"
  let (outNSkip, stNSkip) = lowerStringWritersWithStats mkNestedSwitchSkipSelfMod
  fNSkip <- checkedEntry outNSkip
  let OutCrashed CrashNoClauseMatched _ _ = runFn 512 outNSkip.fns fNSkip [VBool True, VBool False, signed 2] emptyHeap
    | _ => Left "nested discarding leaf after self-call must preserve eager crash"
  c10f <- assertEq "Nested switch self-rec refuses deep discarding leaf" 0 stNSkip.selfRecLowered

  (inl, branch, _) <- inlined mkIfConvMinMod
  let (m11, _) = rewriteModuleWithStats targetAppleM6 inl
  f11 <- checkedEntry m11
  right <- eval m11 f11 [signed 9, signed (-3)] emptyHeap
  left <- eval m11 f11 [signed (-4), signed 5] emptyHeap
  c11 <- assertEq "If conversion exposes signed minimum to rewriting"
    (0, 1, 0, True, signed (-3), signed (-4))
    (countOp OpSwitch branch, countOp OpWhere branch, countOp OpWhere f11,
     any (\n => n.instr == InstAlu AluMin) f11.nodes, right, left)
  Right [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c10a, c10b, c10c, c10d, c10e, c10f, c11]
