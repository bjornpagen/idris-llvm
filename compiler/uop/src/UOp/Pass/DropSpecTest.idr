-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Contract & differential `UOp.Eval` verification suite for `UOp.Pass.DropSpec`
||| and `UOp.Pass.ExpandReuse`:
||| - `RBTree.insert` (unique, shared, static; 1 branch / 0 RC ops / 1 write hot path)
||| - `List.map` & `inc_hd` (same-region `ExpandResetReuse` + same-ctor reuse)
||| - `Ast.mapExpr` (nested sum drop specialization across intervening stmts, `c=0/1/2`)
||| - Soundness barrier negative, self-recursive tail-drop guard, and idempotence.
module UOp.Pass.DropSpecTest

import Concurrent.Parallel
import Data.Bits
import Data.DPair
import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.Eval
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout
import UOp.Pass.Demand
import UOp.Pass.Perceus
import UOp.Pass.DropSpec
import UOp.Pass.ExpandReuse

%default total

------------------------------------------------------------------------------
-- 1. Verifier, Evaluator, Builder & Heap Oracle Helpers
------------------------------------------------------------------------------

root : List BlockArg -> List UOpId -> UOpId -> RegionNode
root args = MkRegionNode 0 Nothing RgnFnBody args []

arm : RegionId -> RegionId -> List UOpId -> UOpId -> RegionNode
arm r parent = MkRegionNode r (Just parent) RgnSwitchArm [] []

ret : UOpId -> RegionId -> UOpId -> UOpNode
ret u r v = (mkTermNode u r [v] InstReturn).node

split : UOpId -> RegionId -> UOpId -> List (Integer, RegionId) -> RegionId -> UOpNode
split u r v arms def = (mkTermNode u r [v] (InstSwitch arms def)).node

field : UOpId -> Ty -> RegionId -> UOpId -> Nat -> Nat -> Nat -> UOpNode
field u t r v sid cid slot = bindNode u t r [v] (InstField sid cid slot)

con : UOpId -> RegionId -> Nat -> List UOpId -> UOpNode
con u r cid fields = bindNode u (TSum 1) r fields (InstCon 1 cid FreshCell)

rootTag : UOpId -> UOpNode
rootTag u = bindNode u (TInt W32 Unsigned) 0 [0] InstTag

literal : UOpId -> RegionId -> ConstVal -> UOpNode
literal u r v = bindNode u (constTy v) r [] (InstConst v)

assertEq : (Eq a, Show a) => String -> a -> a -> Either String String
assertEq lbl exp act = if exp == act then Right ("PASS: " ++ lbl) else Left ("FAIL: " ++ lbl ++ "\n  expected: " ++ show exp ++ "\n  actual:   " ++ show act)

assertOk : Show e => String -> Either e a -> Either String a
assertOk _ (Right x) = Right x
assertOk lbl (Left err) = Left ("FAIL: " ++ lbl ++ " -> " ++ show err)

-- Shallow field transfers require the post-expansion ownership check.
specialize : LayoutTable -> UIRModule -> Either String UIRModule
specialize layouts m = do
  linked <- assertOk "memory linkage" (checkLinked PhPostMemory noImports m)
  paid <- assertOk "initial ownership" (verifyModulePerceus layouts m linked)
  revision <- assertOk "specialization" (runDropSpecAndExpandReuse layouts m paid)
  verified <- assertOk "revised linkage" (checkRevision PhPostMemory noImports m linked revision)
  let Element answer _ = checkSpecializations layouts m linked paid revision verified
  _ <- assertOk "specialized ownership" answer
  Right (revisedModule m revision)

-- The production revision carries proofs. Collect edit counters at
-- the component boundaries, without re-admitting a shallow transfer
-- as an initial owner.
componentEdits : LayoutTable -> UIRModule -> (UIRModule, ExpandReuseStats, DropSpecStats)
componentEdits table m =
  let (expanded, es) = expandResetReuseWithStats table m
      (done, ds) = specializeDropsWithStats table expanded
  in (done, es, ds)

stable : LayoutTable -> UIRModule -> Bool
stable table m =
  let (done, es, ds) = componentEdits table m
  in es == zeroExpandReuseStats && ds == zeroDropSpecStats && done == m

findFn : String -> UIRModule -> Either String FnGraph
findFn nm m = go m.fns
  where
    go : List FnGraph -> Either String FnGraph
    go [] = Left ("missing @" ++ nm)
    go (f :: fs) = if f.fnName == nm then Right f else go fs

evalFn : UIRModule -> String -> List Val -> Heap -> Either String (Val, Heap)
evalFn m fnNm args h = do
  fg <- findFn fnNm m
  case runFn 5000 m.fns fg args h of
    OutReturned v h1 => Right (v, h1)
    OutFault f _     => Left ("eval fault in " ++ fnNm ++ ": " ++ show f)
    OutExited c _    => Left ("eval exit in " ++ fnNm ++ ": " ++ show c)
    OutCrashed c _ _ => Left ("eval crash in " ++ fnNm ++ ": " ++ show c)

showM : ReuseMetrics -> String
showM m = "dups=" ++ show m.totalDups ++ "(hot=" ++ show m.hotPathDups ++ "), drops=" ++ show m.totalDrops
       ++ "(hot=" ++ show m.hotPathDrops ++ "), unexpReset=" ++ show m.unexpandedResets
       ++ ", unexpReuse=" ++ show m.unexpandedReuses ++ ", shallow=" ++ show m.shallowResets
       ++ ", knnReuse=" ++ show m.knownNonNullReuses ++ ", sameCtor=" ++ show m.sameCtorReuses
       ++ ", isUniqSw=" ++ show m.isUniqueSwitches ++ ", maxMask=" ++ show m.maxMaskPopcount
       ++ ", minWr=" ++ show m.minHotFieldWrites

i64Ty, treeTy, boxTy, listTy, exprTy : Ty
i64Ty = TInt W64 Signed
treeTy = TSum 1; boxTy = TSum 2; listTy = TSum 1; exprTy = TSum 1

mkStaticCell : Nat -> Nat -> List Val -> Heap -> (Val, Heap)
mkStaticCell sid cid fs h = (VCell h.nextAddr, { nextAddr := S h.nextAddr, cells := (h.nextAddr, CellStatic sid cid fs) :: h.cells } h)

mkBoxH : Integer -> Heap -> (Val, Heap)
mkBoxH n h = let (a, h1) = allocCell 2 0 [VBits W64 Signed (maskBits W64 n)] h in (VCell a, h1)

readBoxH : Heap -> Val -> Either String Integer
readBoxH h (VCell a) = case lookup a h.cells of
  Just (CellLive _ 2 0 [VBits W64 Signed n]) => Right (toSigned W64 n)
  Just (CellStatic 2 0 [VBits W64 Signed n]) => Right (toSigned W64 n)
  _ => Left ("bad box@" ++ show a)
readBoxH _ v = Left ("not box: " ++ show v)

mkNodeH : Bool -> Val -> Integer -> Integer -> Val -> Heap -> (Val, Heap)
mkNodeH col l k v r h0 =
  let (kb, h1) = mkBoxH k h0; (vb, h2) = mkBoxH v h1
      (a, h3) = allocCell 1 1 [VBool col, l, kb, vb, r] h2
  in (VCell a, h3)

readTreeH : Nat -> Heap -> Val -> Either String (List (Integer, Integer))
readTreeH Z _ _ = Left "tree depth"
readTreeH (S _) _ (VAtom 1 0) = Right []
readTreeH (S d) h (VCell a) = case lookup a h.cells of
  Just (CellLive _ 1 1 [VBool _, l, kb, vb, r]) => do ls <- readTreeH d h l; k <- readBoxH h kb; v <- readBoxH h vb; rs <- readTreeH d h r; Right (ls ++ [(k, v)] ++ rs)
  Just (CellStatic 1 1 [VBool _, l, kb, vb, r]) => do ls <- readTreeH d h l; k <- readBoxH h kb; v <- readBoxH h vb; rs <- readTreeH d h r; Right (ls ++ [(k, v)] ++ rs)
  _ => Left ("bad tree@" ++ show a)
readTreeH _ _ v = Left ("not tree: " ++ show v)

mkListH : List Integer -> Heap -> (Val, Heap)
mkListH [] h = (VAtom 1 0, h)
mkListH (x :: xs) h = let (t, h1) = mkListH xs h; (a, h2) = allocCell 1 1 [VBits W64 Signed (maskBits W64 x), t] h1 in (VCell a, h2)

readListH : Nat -> Heap -> Val -> Either String (List Integer)
readListH Z _ _ = Left "list depth"
readListH (S _) _ (VAtom 1 0) = Right []
readListH (S d) h (VCell a) = case lookup a h.cells of
  Just (CellLive _ 1 1 [VBits W64 Signed x, t]) => map (toSigned W64 x ::) (readListH d h t)
  _ => Left ("bad list@" ++ show a)
readListH _ _ v = Left ("not list: " ++ show v)

evalAstVal : Nat -> Heap -> Val -> Either String Integer
evalAstVal Z _ _ = Left "ast depth"
evalAstVal (S d) h (VCell a) = case lookup a h.cells of
  Just (CellLive _ 1 0 [VBits W64 Signed n]) => Right (toSigned W64 n)
  Just (CellLive _ 1 1 [l, r]) => do lv <- evalAstVal d h l; rv <- evalAstVal d h r; Right (lv + rv)
  Just (CellLive _ 1 2 [nm, rhs, bd]) => do nv <- readBoxH h nm; rv <- evalAstVal d h rhs; bv <- evalAstVal d h bd; Right (nv * 100 + rv + bv)
  Just (CellLive _ 1 3 [tg, sub]) => do tv <- readBoxH h tg; sv <- evalAstVal d h sub; Right (tv + sv)
  Just (CellLive _ 1 4 [sub]) => map (* 2) (evalAstVal d h sub)
  _ => Left ("bad ast@" ++ show a)
evalAstVal _ _ v = Left ("not ast: " ++ show v)

------------------------------------------------------------------------------
-- 2. Fixtures: RBTree.insert, List.map + inc_hd, Ast.mapExpr, Safety Negatives
------------------------------------------------------------------------------

mkRBTreeMod : UIRModule
mkRBTreeMod =
  let sums : List (Nat, List (List Ty)) = [(1, [[], [TBool, treeTy, boxTy, boxTy, treeTy]]), (2, [[i64Ty]])]
      fg = MkFnGraph "rbtree_insert" treeTy 0
        [ rootTag 3, split 4 0 3 [(0, 1)] 2
        , literal 5 1 (CBool True), literal 6 1 (CAtom 1 0)
        , con 7 1 1 [5, 6, 1, 2, 6], ret 8 1 7
        , field 9 TBool 2 0 1 1 0, field 10 treeTy 2 0 1 1 1
        , field 11 boxTy 2 0 1 1 2, field 12 boxTy 2 0 1 1 3
        , field 13 treeTy 2 0 1 1 4, field 14 i64Ty 2 11 2 0 0
        , field 15 i64Ty 2 1 2 0 0, bindNode 16 TBool 2 [15, 14] (InstAlu AluSLt)
        , split 17 2 16 [(1, 3)] 4
        , bindNode 18 treeTy 3 [10, 1, 2] (InstCall "rbtree_insert")
        , con 19 3 1 [9, 18, 11, 12, 13], ret 20 3 19
        , bindNode 21 TBool 4 [14, 15] (InstAlu AluSLt), split 22 4 21 [(1, 5)] 6
        , bindNode 23 treeTy 5 [13, 1, 2] (InstCall "rbtree_insert")
        , con 24 5 1 [9, 10, 11, 12, 23], ret 25 5 24
        , con 26 6 1 [9, 10, 11, 2, 13], ret 27 6 26 ]
        [ root [MkBlockArg 0 treeTy Owned, MkBlockArg 1 boxTy Owned, MkBlockArg 2 boxTy Owned] [3] 4
        , arm 1 0 [7] 8, arm 2 0 [9, 10, 11, 12, 13, 14, 15] 17, arm 3 2 [18, 19] 20
        , arm 4 2 [] 22, arm 5 4 [23, 24] 25, arm 6 4 [26] 27 ]
  in MkUIRModule "rbtree_insert" sums [] [fg]

mkListMapMod : UIRModule
mkListMapMod =
  let sums : List (Nat, List (List Ty)) = [(1, [[], [i64Ty, listTy]])]
      mapFg = MkFnGraph "list_map_inc" listTy 0
        [ rootTag 2, split 3 0 2 [(0, 1)] 2
        , literal 4 1 (CAtom 1 0), ret 5 1 4
        , field 6 i64Ty 2 0 1 1 0, field 7 listTy 2 0 1 1 1
        , bindNode 8 i64Ty 2 [6, 1] (InstAlu AluAdd), bindNode 9 listTy 2 [7, 1] (InstCall "list_map_inc")
        , con 10 2 1 [8, 9], ret 11 2 10 ]
        [ root [MkBlockArg 0 listTy Owned, MkBlockArg 1 i64Ty Borrow] [2] 3
        , arm 1 0 [] 5, arm 2 0 [6, 7, 9, 10] 11 ]
      incHdFg = MkFnGraph "inc_hd" listTy 0
        [ rootTag 1, split 2 0 1 [(0, 1)] 2
        , literal 3 1 (CAtom 1 0), ret 4 1 3
        , field 5 i64Ty 2 0 1 1 0, field 6 listTy 2 0 1 1 1
        , literal 7 2 (CBits W64 Signed 1)
        , bindNode 8 i64Ty 2 [5, 7] (InstAlu AluAdd), con 9 2 1 [8, 6], ret 10 2 9 ]
        [ root [MkBlockArg 0 listTy Owned] [1] 2, arm 1 0 [] 4, arm 2 0 [5, 6, 9] 10 ]
  in MkUIRModule "list_map_inc" sums [] [mapFg, incHdFg]

mkAstMapMod : UIRModule
mkAstMapMod =
  -- Expr(sum 1): 0=Lit[i64], 1=Add[Expr,Expr], 2=Let[Box,Expr,Expr], 3=Ann[Box,Expr], 4=Dup[Expr]
  let sums : List (Nat, List (List Ty)) = [(1, [[i64Ty], [exprTy, exprTy], [boxTy, exprTy, exprTy], [boxTy, exprTy], [exprTy]]), (2, [[i64Ty]])]
      fg = MkFnGraph "ast_map_expr" exprTy 0
        [ rootTag 2, split 3 0 2 [(0, 1), (1, 2), (2, 3), (3, 4)] 5
        , field 4 i64Ty 1 0 1 0 0, bindNode 5 i64Ty 1 [4, 1] (InstAlu AluAdd)
        , con 6 1 0 [5], ret 7 1 6
        , field 8 exprTy 2 0 1 1 0, field 9 exprTy 2 0 1 1 1
        , bindNode 10 exprTy 2 [8, 1] (InstCall "ast_map_expr")
        , bindNode 11 exprTy 2 [9, 1] (InstCall "ast_map_expr")
        , con 12 2 1 [10, 11], ret 13 2 12
        , field 14 boxTy 3 0 1 2 0, field 15 exprTy 3 0 1 2 1, field 16 exprTy 3 0 1 2 2
        , bindNode 17 exprTy 3 [15, 1] (InstCall "ast_map_expr")
        , bindNode 18 exprTy 3 [16, 1] (InstCall "ast_map_expr")
        , con 19 3 2 [14, 17, 18], ret 20 3 19
        , field 21 boxTy 4 0 1 3 0, field 22 exprTy 4 0 1 3 1
        , field 23 i64Ty 4 21 2 0 0, bindNode 24 i64Ty 4 [1, 23] (InstAlu AluAdd)
        , (mkTermNode 25 4 [22, 24] (InstTailCall "ast_map_expr")).node
        , field 26 exprTy 5 0 1 4 0, bindNode 27 exprTy 5 [26, 1] (InstCall "ast_map_expr")
        , bindNode 28 exprTy 5 [26, 1] (InstCall "ast_map_expr"), con 29 5 1 [27, 28], ret 30 5 29 ]
        [ root [MkBlockArg 0 exprTy Owned, MkBlockArg 1 i64Ty Borrow] [2] 3, arm 1 0 [4, 6] 7
        , arm 2 0 [8, 9, 10, 11, 12] 13, arm 3 0 [14, 15, 16, 17, 18, 19] 20
        , arm 4 0 [21, 22, 23] 25, arm 5 0 [26, 27, 28, 29] 30 ]
  in MkUIRModule "ast_map_expr" sums [] [fg]

mkSafetyNegMod : UIRModule
mkSafetyNegMod =
  let sums : List (Nat, List (List Ty)) = [(1, [[], [i64Ty, listTy]])]
      incoming = [MkBlockArg 0 listTy Owned]
      dropAll = MkFnGraph "drop_list_arm" i64Ty 0
        [ rootTag 1, split 2 0 1 [(0, 1)] 2, bindNode 3 TUnit 1 [0] (InstDrop DropFull)
        , literal 4 1 (CBits W64 Signed 0), ret 5 1 4
        , field 6 i64Ty 2 0 1 1 0, bindNode 7 TUnit 2 [0] (InstDrop DropFull), ret 8 2 6 ]
        [ root incoming [1] 2, arm 1 0 [3] 5, arm 2 0 [6, 7] 8 ]
      consumeL = MkFnGraph "consume_list" i64Ty 0
        [ bindNode 1 TUnit 0 [0] (InstDrop DropFull)
        , literal 2 0 (CBits W64 Signed 7), ret 3 0 2 ]
        [ root incoming [1] 3 ]
      barFn = MkFnGraph "barrier_test" i64Ty 0
        [ rootTag 1, split 2 0 1 [(0, 1)] 2, bindNode 3 TUnit 1 [0] (InstDrop DropFull)
        , literal 4 1 (CBits W64 Signed 0), ret 5 1 4
        , field 6 listTy 2 0 1 1 1, bindNode 7 TUnit 2 [6] InstDup
        , bindNode 8 i64Ty 2 [6] (InstCall "consume_list"), bindNode 9 TUnit 2 [0] (InstDrop DropFull), ret 10 2 8 ]
        [ root incoming [1] 2, arm 1 0 [3] 5, arm 2 0 [6, 7, 8, 9] 10 ]
  in MkUIRModule "barrier_test" sums [] [dropAll, consumeL, barFn]

------------------------------------------------------------------------------
-- 3. End-to-End Verification Suite
------------------------------------------------------------------------------

mkSampleTree : Heap -> (Val, Heap)
mkSampleTree h0 =
  let (l, h1) = mkNodeH False (VAtom 1 0) 10 100 (VAtom 1 0) h0
      (r, h2) = mkNodeH False (VAtom 1 0) 30 300 (VAtom 1 0) h1
  in mkNodeH True l 20 200 r h2

mkStaticTree : Heap -> (Val, Heap)
mkStaticTree h0 =
  let (k10, h1) = mkStaticCell 2 0 [VBits W64 Signed 10] h0; (v100, h2) = mkStaticCell 2 0 [VBits W64 Signed 100] h1
      (k20, h3) = mkStaticCell 2 0 [VBits W64 Signed 20] h2; (v200, h4) = mkStaticCell 2 0 [VBits W64 Signed 200] h3
      (l, h5)   = mkStaticCell 1 1 [VBool False, VAtom 1 0, k10, v100, VAtom 1 0] h4
  in mkStaticCell 1 1 [VBool True, l, k20, v200, VAtom 1 0] h5

public export
runDropSpecSuite : Either String (List String)
runDropSpecSuite = do
  -- 1. RBTree.insert: Perceus -> ExpandResetReuse + DropSpec
  let rbPre = mkRBTreeMod; rbLay = computeLayouts rbPre targetAppleM6
      rbMem = runMemoryPass (observeCalls rbPre) rbLay
  rbOpt <- specialize rbLay rbMem
  rbMemFn <- findFn "rbtree_insert" rbMem; rbOptFn <- findFn "rbtree_insert" rbOpt
  let mPre = measureReuseMetrics rbMemFn; mOpt = measureReuseMetrics rbOptFn
      (_, rbEdits, _) = componentEdits rbLay rbMem
  r1 <- assertEq ("RBTree metrics | pre: " ++ showM mPre ++ " | post: " ++ showM mOpt)
          ([1, 3, 0, 0, 0], [0, 0, 1, 3, 3, 1, 0, 4, 1], True)
          ([mPre.unexpandedResets, mPre.unexpandedReuses, mPre.shallowResets, mPre.knownNonNullReuses, mPre.isUniqueSwitches],
           [mOpt.unexpandedResets, mOpt.unexpandedReuses, mOpt.shallowResets, mOpt.knownNonNullReuses, mOpt.sameCtorReuses,
            mOpt.isUniqueSwitches, mOpt.hotPathDups, mOpt.maxMaskPopcount, mOpt.minHotFieldWrites],
           rbEdits.resetsExpanded >= 1 && rbEdits.dupsRemovedOnHot >= 4)

  -- RBTree UNIQUE insert(40,400), UNIQUE update(30->999), SHARED insert(40,400), STATIC root insert(30,300)
  let (tU1, hU1a) = mkSampleTree emptyHeap; (k40, hU1b) = mkBoxH 40 hU1a; (v400, hU1c) = mkBoxH 400 hU1b; ab1 = hU1c.allocsMade
  (rbPreV1, rbPreH1) <- evalFn rbPre "rbtree_insert" [tU1, k40, v400] hU1c
  (rbOptV1, rbOptH1) <- evalFn rbOpt "rbtree_insert" [tU1, k40, v400] hU1c
  trPre1 <- readTreeH 20 rbPreH1 rbPreV1; trOpt1 <- readTreeH 20 rbOptH1 rbOptV1
  hU1Clean <- assertOk "drop rbtree unique insert" (dropVal DropFull rbOptV1 rbOptH1)
  r2 <- assertEq "RBTree UNIQUE insert(40,400): exact parity, 1 leaf alloc, 0 RC ops, 0 leaks"
          (trPre1, S ab1, 0, 0) (trOpt1, rbOptH1.allocsMade, rbOptH1.rcOpsCount, hU1Clean.liveAllocCount)

  let (tU2, hU2a) = mkSampleTree emptyHeap; (k30, hU2b) = mkBoxH 30 hU2a; (v999, hU2c) = mkBoxH 999 hU2b; ab2 = hU2c.allocsMade
  (rbPreV2, rbPreH2) <- evalFn rbPre "rbtree_insert" [tU2, k30, v999] hU2c
  (rbOptV2, rbOptH2) <- evalFn rbOpt "rbtree_insert" [tU2, k30, v999] hU2c
  trPre2 <- readTreeH 20 rbPreH2 rbPreV2; trOpt2 <- readTreeH 20 rbOptH2 rbOptV2
  hU2Clean <- assertOk "drop rbtree unique update" (dropVal DropFull rbOptV2 rbOptH2)
  r3 <- assertEq "RBTree UNIQUE update(30->999): exact parity, 0 allocs, same root addr, 0 leaks"
          (trPre2, ab2, tU2, 0) (trOpt2, rbOptH2.allocsMade, rbOptV2, hU2Clean.liveAllocCount)

  let (tS1, hS1a) = mkSampleTree emptyHeap
  hS1b <- assertOk "dup shared rbtree" (dupVal tS1 hS1a)
  let (sk40, hS1c) = mkBoxH 40 hS1b; (sv400, hS1d) = mkBoxH 400 hS1c
  (rbOptS1, hOptS1) <- evalFn rbOpt "rbtree_insert" [tS1, sk40, sv400] hS1d
  trNewS1 <- readTreeH 20 hOptS1 rbOptS1; trOrigS1 <- readTreeH 20 hOptS1 tS1
  hS1c1 <- assertOk "drop shared new" (dropVal DropFull rbOptS1 hOptS1)
  hS1c2 <- assertOk "drop shared orig" (dropVal DropFull tS1 hS1c1)
  r4 <- assertEq "RBTree SHARED insert(40,400): fresh tree exact, original intact, 0 leaks"
          ([(10,100),(20,200),(30,300),(40,400)], [(10,100),(20,200),(30,300)], True, 0)
          (trNewS1, trOrigS1, rbOptS1 /= tS1, hS1c2.liveAllocCount)

  let (tSt, hSt0) = mkStaticTree emptyHeap; (stk30, hSt1) = mkBoxH 30 hSt0; (stv300, hSt2) = mkBoxH 300 hSt1
  (rbStV, hSt3) <- evalFn rbOpt "rbtree_insert" [tSt, stk30, stv300] hSt2
  trStNew <- readTreeH 20 hSt3 rbStV; trStOrig <- readTreeH 20 hSt3 tSt
  hStCl <- assertOk "drop static new" (dropVal DropFull rbStV hSt3)
  r5 <- assertEq "RBTree STATIC root insert(30,300): takes shared slow-path, orig intact, 0 leaks"
          ([(10,100),(20,200),(30,300)], [(10,100),(20,200)], True, 0)
          (trStNew, trStOrig, rbStV /= tSt, hStCl.liveAllocCount)

  -- 2. List.map & inc_hd (Mode 1 same-region ExpandResetReuse)
  let lmPre = mkListMapMod; lmLay = computeLayouts lmPre targetAppleM6
      lmMem = runMemoryPass (observeCalls lmPre) lmLay
  lmOpt <- specialize lmLay lmMem
  lmPreFn <- findFn "list_map_inc" lmMem; lmOptFn <- findFn "list_map_inc" lmOpt
  ihPreFn <- findFn "inc_hd" lmMem; ihOptFn <- findFn "inc_hd" lmOpt
  let lmPM = measureReuseMetrics lmPreFn; lmM = measureReuseMetrics lmOptFn
      ihPM = measureReuseMetrics ihPreFn; ihM = measureReuseMetrics ihOptFn
      (_, listEdits, _) = componentEdits lmLay lmMem
  r6 <- assertEq ("List.map pre(" ++ showM lmPM ++ ")->post(" ++ showM lmM ++ ") | inc_hd pre(" ++ showM ihPM ++ ")->post(" ++ showM ihM ++ ")")
          (2, [0, 0, 1, 1, 0], [0, 0, 1, 1, 1])
          (listEdits.sameRegionExpanded,
           [lmM.unexpandedResets, lmM.unexpandedReuses, lmM.knownNonNullReuses, lmM.sameCtorReuses, lmM.hotPathDups],
           [ihM.unexpandedResets, ihM.unexpandedReuses, ihM.knownNonNullReuses, ihM.maxMaskPopcount, ihM.minHotFieldWrites])

  let (lu, hLu0) = mkListH [10, 20, 30, 40] emptyHeap; allocsLu = hLu0.allocsMade
  (luPreV, hLuPre) <- evalFn lmPre "list_map_inc" [lu, VBits W64 Signed 5] hLu0
  (luOptV, hLuOpt) <- evalFn lmOpt "list_map_inc" [lu, VBits W64 Signed 5] hLu0
  lPre <- readListH 20 hLuPre luPreV; lOpt <- readListH 20 hLuOpt luOptV
  hLuCl <- assertOk "drop list unique" (dropVal DropFull luOptV hLuOpt)
  let (ls, hLs0) = mkListH [10, 20, 30, 40] emptyHeap
  hLs1 <- assertOk "dup shared list" (dupVal ls hLs0)
  (lsOptV, hLsOpt) <- evalFn lmOpt "list_map_inc" [ls, VBits W64 Signed 5] hLs1
  lNewS <- readListH 20 hLsOpt lsOptV; lOrigS <- readListH 20 hLsOpt ls
  hLsC1 <- assertOk "drop list shared new" (dropVal DropFull lsOptV hLsOpt)
  hLsC2 <- assertOk "drop list shared orig" (dropVal DropFull ls hLsC1)
  r7 <- assertEq "List.map UNIQUE (0 allocs, 0 RC, same addr, 0 leaks) & SHARED (orig intact, 0 leaks)"
          ((lPre, [allocsLu, 0, 0, 0]), (lu, the (List Integer) [15,25,35,45], the (List Integer) [10,20,30,40]))
          ((lOpt, [hLuOpt.allocsMade, hLuOpt.rcOpsCount, hLuCl.liveAllocCount, hLsC2.liveAllocCount]), (luOptV, lNewS, lOrigS))

  -- 3. Ast.mapExpr: nested sum DropSpec (Ann c=0/1, Dup c=2) + ExpandReuse (Lit, Add, Let mask=1)
  let astPre = mkAstMapMod; astLay = computeLayouts astPre targetAppleM6
      astMem = runMemoryPass (observeCalls astPre) astLay
  astOpt <- specialize astLay astMem
  astPreFn <- findFn "ast_map_expr" astMem; astOptFn <- findFn "ast_map_expr" astOpt
  let astM = measureReuseMetrics astOptFn
      (_, es, ds) = componentEdits astLay astMem
  r8 <- assertEq ("Ast.mapExpr pre(" ++ showM (measureReuseMetrics astPreFn) ++ ")->post(" ++ showM astM ++ ") | " ++ show ds)
          (True, True, True, True)
          (es.resetsExpanded >= 3 && astM.knownNonNullReuses >= 3, ds.dropsSpecialized >= 2,
           ds.dupsEliminatedOnUnique >= 2, ds.deadFieldDropsInlined >= 1)

  let mkAst : Heap -> (Val, Heap)
      mkAst h0 =
        let (b7, h1) = mkBoxH 7 h0; (b3, h2) = mkBoxH 3 h1
            (l10, h3) = allocCell 1 0 [VBits W64 Signed 10] h2; (ann, h4) = allocCell 1 3 [b3, VCell l10] h3
            (l2, h5) = allocCell 1 0 [VBits W64 Signed 2] h4; (dp, h6) = allocCell 1 4 [VCell l2] h5
            (l5, h7) = allocCell 1 0 [VBits W64 Signed 5] h6; (ad, h8) = allocCell 1 1 [VCell dp, VCell l5] h7
            (lt, h9) = allocCell 1 2 [b7, VCell ann, VCell ad] h8
        in (VCell lt, h9)
  let (aU, hAU0) = mkAst emptyHeap
  (aPreV, hAPre) <- evalFn astPre "ast_map_expr" [aU, VBits W64 Signed 1] hAU0
  (aOptV, hAOpt) <- evalFn astOpt "ast_map_expr" [aU, VBits W64 Signed 1] hAU0
  vAPre <- evalAstVal 20 hAPre aPreV; vAOpt <- evalAstVal 20 hAOpt aOptV
  hACl <- assertOk "drop ast unique" (dropVal DropFull aOptV hAOpt)
  let (aS, hAS0) = mkAst emptyHeap
  hAS1 <- assertOk "dup shared ast" (dupVal aS hAS0)
  (aSOptV, hASOpt) <- evalFn astOpt "ast_map_expr" [aS, VBits W64 Signed 1] hAS1
  vASNew <- evalAstVal 20 hASOpt aSOptV; vASOrig <- evalAstVal 20 hASOpt aS
  hASC1 <- assertOk "drop ast shared new" (dropVal DropFull aSOptV hASOpt)
  hASC2 <- assertOk "drop ast shared orig" (dropVal DropFull aS hASC1)
  r9 <- assertEq ("Ast.mapExpr Eval parity UNIQUE(rc=" ++ show hAOpt.rcOpsCount ++ ") & SHARED(orig=722, 0 leaks)")
          (vAPre, 0, vAPre, 722, 0) (vAOpt, hACl.liveAllocCount, vASNew, vASOrig, hASC2.liveAllocCount)

  -- 4. Safety negatives (barrier + self-recursive tail-drop guard) & universal idempotence
  let negPre = mkSafetyNegMod; negLay = computeLayouts negPre targetAppleM6
  negOpt <- specialize negLay negPre
  let (bList, hB0) = mkListH [1, 2] emptyHeap
  hB1 <- assertOk "dup barrier list" (dupVal bList hB0)
  (bRes, hB2) <- evalFn negOpt "barrier_test" [bList] hB1
  hB3 <- assertOk "drop barrier orig" (dropVal DropFull bList hB2)
  let (_, _, negDrops) = componentEdits negLay negPre
      idemOk = stable rbLay rbOpt && stable lmLay lmOpt && stable astLay astOpt
  r10 <- assertEq "Safety barrier + self-recursive drop guard (0 spec) + universal pass idempotence"
           (0, VBits W64 Signed 7, 0, True) (negDrops.dropsSpecialized, bRes, hB3.liveAllocCount, idemOk)

  Right [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10]
