-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Checked algebra, causal memory reads, bounds, borrowing and reuse.
module UOp.Pass.Test.Optimization

import Data.Bits
import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Id.Numbered
import UOp.Pass.ExpandReuse
import UOp.Bits
import UOp.Check
import UOp.Eval
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Pass.Layout
import UOp.Pass.Zone
import UOp.Pass.Rewrite
import UOp.Pass.Borrow
import UOp.Pass.Perceus
import UOp.Pass.Test.Pipeline

%default total

twoByteRead : Loc
twoByteRead = MkLoc "test" 9 13

-- Algebra and constant string and integer calls.
mkAlgebraMod : UIRModule
mkAlgebraMod =
  let nodes : List UOpNode =
        [ bindNode 2 i64Ty 0 [] (InstConst (CBits W64 Signed 0))
        , bindNode 3 i64Ty 0 [] (InstConst (CBits W64 Signed 1))
        , bindNode 4 i64Ty 0 [0, 2] (InstAlu AluAdd)        -- x + 0
        , bindNode 5 i64Ty 0 [4, 3] (InstAlu AluMul)        -- (x + 0) * 1
        , bindNode 6 i64Ty 0 [0, 2] (InstAlu AluMul)        -- x * 0
        , bindNode 7 i64Ty 0 [5, 6] (InstAlu AluAdd)        -- x + 0
        , bindNode 8 i64Ty 0 [0]    (InstCast CastBitcast)  -- same-ty cast => x
        , bindNode 9 listTy 0 []    (InstConst (CAtom 1 0))
        , bindNode 10 listTy 0 [7, 9] (InstCon 1 1 FreshCell)
        , bindNode 11 i64Ty 0 [10]   (InstField 1 1 0)       -- Field(Con) => x
        , bindNode 12 u32Ty 0 [10]   InstTag                -- Tag(Con) => 1u32
        , bindNode 13 i64Ty 0 [12]   (InstCast CastZExt)     -- 1i64
        , bindNode 14 TBig  0 []     (InstConst (CBig (-7)))
        , bindNode 15 TBig  0 [14]   (InstExtCall (BuiltinCall SymNatFromBig)) -- 0
        , bindNode 16 TBig  0 []     (InstConst (CBig 6))
        , bindNode 17 TBig  0 []     (InstConst (CBig 7))
        , bindNode 18 TBig  0 [16, 17] (InstExtCall (BuiltinCall SymBigMul))   -- 42
        , bindNode 19 TBig  0 [15, 18] (InstExtCall (BuiltinCall SymBigAdd))   -- 42
        , bindNode 20 i64Ty 0 [19]     (InstExtCall (BuiltinCall SymBigToInt)) -- 42i64
        , bindNode 21 TStr  0 []     (InstConst (CStr ""))
        , bindNode 22 TStr  0 []     (InstConst (CStr "hi"))
        , bindNode 23 TStr  0 []     (InstConst (CStr " "))
        , bindNode 24 TStr  0 []     (InstConst (CStr "idris"))
        , bindNode 25 TStr  0 [21, 22, 23, 24, 21] (InstExtCall (BuiltinCall SymStrConcat)) -- "hi idris"
        , bindNode 26 i64Ty 0 [25]   (InstExtCall (BuiltinCall SymStrLength))  -- 8i64
        , bindNode 27 TBool 0 [1]    (InstAlu AluNot)
        , bindNode 28 TBool 0 [27]   (InstAlu AluNot)        -- Not(Not cond) => cond
        , bindNode 29 i64Ty 0 [11, 20] (InstAlu AluAdd)      -- x + 42
        , bindNode 30 i64Ty 0 [8, 13]  (InstAlu AluAdd)      -- x + 1
        , bindNode 31 i64Ty 0 [30, 26] (InstAlu AluAdd)      -- x + 9
        , bindNode 32 i64Ty 0 [28, 29, 31] InstWhere
        , (mkTermNode 33 0 [32] InstReturn).node
        ]
      r0 = MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 i64Ty Borrow, MkBlockArg 1 TBool Borrow] [] [10, 11, 12, 15, 18, 19, 20, 25, 26] 33
      fg = MkFnGraph 0 "algebra_test" i64Ty 0 nodes [r0]
  in moduleOf 0 listSums [] [fg]

-- Pure-looking helper reading a heap field called before and after an InstStore barrier.
mkCseCallAcrossStoreMod : UIRModule
mkCseCallAcrossStoreMod =
  let reader = MkFnGraph 0 "read_hd" i64Ty 0
        [ bindNode 1 i64Ty 0 [0] (InstField 1 1 0), (mkTermNode 2 0 [1] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 listTy Borrow] [] [1] 2 ]
      caller = MkFnGraph 1 "call_across_store" i64Ty 0
        [ bindNode 2 i64Ty 0 [0] (InstCall 0)
        , bindNode 3 TUnit 0 [1, 2] InstStore
        , bindNode 4 i64Ty 0 [0] (InstCall 0)
        , bindNode 5 i64Ty 0 [2, 4] (InstAlu AluAdd)
        , (mkTermNode 6 0 [5] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 listTy Borrow, MkBlockArg 1 (TIORef i64Ty) Borrow] [] [2, 3, 4] 6 ]
  in moduleOf 1 listSums [] [reader, caller]

-- Repeated operand in FreshCell constructor and sibling strict guard preserve evaluation order.
mkRepeatedOperandConMod : UIRModule
mkRepeatedOperandConMod =
  let fg = MkFnGraph 0 "rep_con" i64Ty 0
        [ bindNode 1 i64Ty 0 [0] (InstGuard GuardNonZero CrashDivisionByZero loc0)
        , bindNode 2 (TSum 0) 0 [1, 1] (InstCon 0 0 FreshCell)
        , bindNode 3 i64Ty 0 [2] (InstField 0 0 0)
        , bindNode 4 i64Ty 0 [2] (InstField 0 0 1)
        , bindNode 5 i64Ty 0 [3, 4] (InstAlu AluAdd)
        , (mkTermNode 6 0 [5] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 i64Ty Borrow] [] [1, 2, 3, 4] 6 ]
  in moduleOf 0 [(0, [[i64Ty, i64Ty]])] [] [fg]

-- A store separates the third projection from two earlier reads.
mkCseBarrierMod : UIRModule
mkCseBarrierMod =
  let refTy = TIORef i64Ty
      nodes : List UOpNode =
        [ bindNode 2 i64Ty  0 [0] (InstField 1 1 0)
        , bindNode 3 i64Ty  0 [0] (InstField 1 1 0) -- duplicate before barrier -> CSE!
        , bindNode 4 i64Ty  0 [2, 3] (InstAlu AluAdd)
        , bindNode 5 i64Ty  0 [2, 3] (InstAlu AluAdd) -- duplicate ALU -> CSE!
        , bindNode 6 TUnit  0 [1, 4] InstStore -- memory barrier!
        , bindNode 7 i64Ty  0 [0] (InstField 1 1 0) -- AFTER barrier -> MUST survive!
        , bindNode 8 i64Ty  0 [5, 7] (InstAlu AluAdd)
        , (mkTermNode 9 0 [8] InstReturn).node
        ]
      r0 = MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 listTy Borrow, MkBlockArg 1 refTy Borrow] [] [2, 3, 6, 7] 9
      fg = MkFnGraph 0 "cse_barrier_test" i64Ty 0 nodes [r0]
  in moduleOf 0 listSums [] [fg]

-- A successful single-byte access cannot prove a two-byte access safe.
mkZoneMod : UIRModule
mkZoneMod =
  let nodes : List UOpNode =
        [ bindNode 3 i64Ty 0 [] (InstConst (CBits W64 Signed 0))
        , bindNode 4 TBool 0 [0, 3] (InstAlu AluEq)   -- i == 0
        , (mkTermNode 5 0 [4] (InstSwitch [(1, 1)] 2)).node
        -- Rgn 1: i == 0
        , (mkTermNode 6 1 [3] InstReturn).node
        -- Rgn 2: i /= 0
        , bindNode 7 i64Ty 2 [0]    (InstGuard GuardNonZero CrashDivisionByZero loc0)
        , bindNode 8 TBool 2 [3, 7] (InstAlu AluSLe)  -- 0 <= i
        , (mkTermNode 9 2 [8] (InstSwitch [(1, 3)] 4)).node
        -- Rgn 4: i < 0
        , bindNode 10 i64Ty 4 [] (InstConst (CBits W64 Signed 2))
        , (mkTermNode 11 4 [10] InstReturn).node
        -- Rgn 3: 0 <= i
        , bindNode 12 TBool 3 [7, 1] (InstAlu AluSLt)  -- i < n
        , (mkTermNode 13 3 [12] (InstSwitch [(1, 5)] 6)).node
        -- Rgn 6: i >= n
        , bindNode 14 i64Ty 6 [] (InstConst (CBits W64 Signed 1))
        , (mkTermNode 15 6 [14] InstReturn).node
        -- Rgn 5: 0 <= i && i < n
        , bindNode 16 i64Ty 5 [7, 1] (InstGuard GuardInBounds CrashIndexOutOfBounds loc0)
        , bindNode 17 i64Ty 5 [2]    (InstCast CastZExt) -- zext(u8) in [0, 255]
        , bindNode 18 i64Ty 5 [17]   (InstGuard GuardFitsByte CrashExitStatusOutOfRange loc0)
        , bindNode 19 i64Ty 5 []     (InstConst (CBits W64 Signed 1))
        , bindNode 20 i64Ty 5 [16, 19, 1] (InstGuard GuardInRange CrashIndexOutOfBounds loc0)
        , bindNode 21 i64Ty 5 []     (InstConst (CBits W64 Signed 2))
        , bindNode 22 i64Ty 5 [16, 21, 1] (InstGuard GuardInRange CrashIndexOutOfBounds twoByteRead)
        , bindNode 23 TF64  5 []     (InstConst (CF64 0x3FF0000000000000)) -- 1.0 finite
        , bindNode 24 TF64  5 [23]   (InstGuard GuardFinite CrashNonFiniteCast loc0)
        , bindNode 25 TStr  5 []     (InstConst (CStr "ok"))
        , bindNode 26 TStr  5 [25]   (InstGuard GuardNonEmpty CrashHeadOfEmptyString loc0)
        , bindNode 27 i64Ty 5 [22, 18] (InstAlu AluAdd)
        , (mkTermNode 28 5 [27] InstReturn).node
        ]
      r0 = MkRegionNode 0 Nothing  RgnFnBody    [MkBlockArg 0 i64Ty Borrow, MkBlockArg 1 i64Ty Borrow, MkBlockArg 2 u8Ty Borrow] [] [] 5
      r1 = MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] 6
      r2 = MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [7] 9
      r3 = MkRegionNode 3 (Just 2) RgnSwitchArm [] [] [] 13
      r4 = MkRegionNode 4 (Just 2) RgnSwitchArm [] [] [] 11
      r5 = MkRegionNode 5 (Just 3) RgnSwitchArm [] [] [16, 18, 20, 22, 24, 26] 28
      r6 = MkRegionNode 6 (Just 3) RgnSwitchArm [] [] [] 15
      fg = MkFnGraph 0 "zone_guards_test" i64Ty
                     0 nodes [r0, r1, r2, r3, r4, r5, r6]
  in moduleOf 0 listSums [] [fg]

-- Fold a constant switch and rebuild the projected constructor.
mkSwitchAndEtaMod : UIRModule
mkSwitchAndEtaMod =
  let swNodes : List UOpNode =
        [ bindNode 0 i64Ty 0 [] (InstConst (CBits W64 Signed 1))
        , (mkTermNode 1 0 [0] (InstSwitch [(0, 1), (1, 2)] 3)).node
        , (mkTermNode 2 1 [] (InstCrash CrashDivisionByZero loc0)).node
        , bindNode 3 i64Ty 2 [] (InstConst (CBits W64 Signed 42))
        , (mkTermNode 4 2 [3] InstReturn).node
        , (mkTermNode 5 3 [] (InstCrash CrashDivisionByZero loc0)).node
        ]
      swFg = MkFnGraph 0 "const_switch" i64Ty 0 swNodes
               [ MkRegionNode 0 Nothing  RgnFnBody    [] [] [] 1
               , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] 2
               , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [] 4
               , MkRegionNode 3 (Just 0) RgnSwitchArm [] [] [] 5 ]
      etaNodes : RegionId -> List UOpNode
      etaNodes r =
        [ bindNode 1 i64Ty  r [0] (InstField 1 1 0)
        , bindNode 2 listTy r [0] (InstField 1 1 1)
        , bindNode 3 listTy r [1, 2] (InstCon 1 1 FreshCell)
        , (mkTermNode 4 r [3] InstReturn).node
        ]
      etaFg = MkFnGraph 1 "con_eta" listTy 0
                ([ bindNode 5 u32Ty 0 [0] InstTag
                 , (mkTermNode 6 0 [5] (InstSwitch [(1, 1)] 2)).node
                 , (mkTermNode 7 2 [0] InstReturn).node ] ++ etaNodes 1)
                [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 listTy Borrow] [] [5] 6
                , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [1, 2, 3] 4
                , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [] 7 ]
      unproven = MkFnGraph 2 "fields_only" listTy 0 (etaNodes 0)
                [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 listTy Borrow] [] [1, 2, 3] 4 ]
  in moduleOf 0 listSums [] [swFg, etaFg, unproven]

-- The helpers share their input while reconstruction and the tail transfer own it.
mkMemorySuiteMod : UIRModule
mkMemorySuiteMod =
  let headFg = MkFnGraph 0 "head_or_zero" i64Ty 0
        [ bindNode 1 u32Ty  0 [0] InstTag
        , (mkTermNode 2 0 [1] (InstSwitch [(0, 1)] 2)).node
        , bindNode 3 i64Ty  1 [] (InstConst (CBits W64 Signed 0))
        , (mkTermNode 4 1 [3] InstReturn).node
        , bindNode 5 i64Ty  2 [0] (InstField 1 1 0)
        , (mkTermNode 6 2 [5] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [MkBlockArg 0 listTy Owned] [] [1] 2
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] []  4
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [5] 6 ]
      callHeadFg = MkFnGraph 1 "call_head" i64Ty 0
        [ bindNode 1 i64Ty  0 [0] (InstCall 0)
        , (mkTermNode 2 0 [1] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 listTy Owned] [] [1] 2 ]
      tailTargetFg = MkFnGraph 2 "tail_target" i64Ty 0
        [ bindNode 1 i64Ty  0 [0] (InstField 1 1 0)
        , (mkTermNode 2 0 [1] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 listTy Owned] [] [1] 2 ]
      makeAndTailFg = MkFnGraph 4 "make_and_tail" i64Ty 0
        [ bindNode 1 listTy 0 [] (InstConst (CAtom 1 0))
        , bindNode 2 listTy 0 [0, 1] (InstCon 1 1 FreshCell)
        , (mkTermNode 3 0 [2] (InstTailCall 2)).node
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 i64Ty Borrow] [] [2] 3 ]
      enumFg = MkFnGraph 5 "pure_enum_id" (TSum 2) 0
        [ (mkTermNode 1 0 [0] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 2) Owned] [] [] 1 ]
  in moduleOf 3 (listSums ++ [(2, [[], []])]) [] [headFg, callHeadFg, incHdFg, tailTargetFg, makeAndTailFg, enumFg]

-- Only the Cons arm establishes the tag before retirement. The nested
-- flag chooses between spending the reset token and releasing it.
mkCrossRegionReuseMod : UIRModule
mkCrossRegionReuseMod =
  let fg = MkFnGraph 0 "maybe_inc" listTy 0
        [ bindNode 11 u32Ty 0 [0] InstTag
        , (mkTermNode 12 0 [11] (InstSwitch [(1, 3)] 4)).node
        , bindNode 13 listTy 4 [] (InstConst (CAtom 1 0))
        , (mkTermNode 14 4 [13] InstReturn).node
        , bindNode 2 i64Ty  3 [0] (InstField 1 1 0)
        , bindNode 3 listTy 3 [0] (InstField 1 1 1)
        , (mkTermNode 4 3 [1] (InstSwitch [(1, 1)] 2)).node
        -- Arm 1 (flag = True): rebuild Cons(h + 1, tl)
        , bindNode 5 i64Ty  1 [] (InstConst (CBits W64 Signed 1))
        , bindNode 6 i64Ty  1 [2, 5] (InstAlu AluAdd)
        , bindNode 7 listTy 1 [6, 3] (InstCon 1 1 FreshCell)
        , (mkTermNode 8 1 [7] InstReturn).node
        -- Arm 2 (flag = False): return Nil (sibling arm gets DropMaybeToken!)
        , bindNode 9 listTy 2 [] (InstConst (CAtom 1 0))
        , (mkTermNode 10 2 [9] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [MkBlockArg 0 listTy Owned, MkBlockArg 1 TBool Borrow] [] [11] 12
        , MkRegionNode 3 (Just 0) RgnSwitchArm [] [] [2, 3] 4
        , MkRegionNode 4 (Just 0) RgnSwitchArm [] [] [] 14
        , MkRegionNode 1 (Just 3) RgnSwitchArm [] [] [7]    8
        , MkRegionNode 2 (Just 3) RgnSwitchArm [] [] []     10 ]
  in moduleOf 0 listSums [] [fg]

-- All the nested views share the same right input. A node budget
-- is sound only when repeated edges cannot crowd out the fresh call.
data ViewUse = ReturnView | PackViews | TailView

sharedViews : Nat -> ViewUse -> UIRModule
sharedViews n use =
  let out = idAt (n + 5)
      next = idAt (n + 6)
      (ret, finish, last) = case use of
        ReturnView => (listTy, [(mkTermNode next 0 [out] InstReturn).node], n + 5)
        PackViews => (TSum 3, [bindNode next (TSum 3) 0 [out,out,out] (InstCon 3 0 FreshCell),
                               (mkTermNode (idAt (n + 7)) 0 [next] InstReturn).node], n + 6)
        TailView => (i64Ty, [(mkTermNode next 0 [out] (InstTailCall 2)).node], n + 5)
      inputs = [MkBlockArg 0 TBool Owned, MkBlockArg 1 TBool Owned,
                MkBlockArg 2 listTy Borrow, MkBlockArg 3 listTy Borrow]
      choose = MkFnGraph 0 "choose" ret 0
        ([bindNode 4 listTy 0 [] (InstCall 1)] ++ map branch [1..n] ++
         [bindNode out listTy 0 [1,4,idAt (n+4)] InstWhere] ++ finish)
        [MkRegionNode 0 Nothing RgnFnBody inputs [] (map idAt [4..last]) (idAt (S last))]
      fresh = MkFnGraph 1 "fresh" listTy 0
        [bindNode 0 i64Ty 0 [] (InstConst (CBits W64 Signed 41)),
         bindNode 1 listTy 0 [] (InstConst (CAtom 1 0)),
         bindNode 2 listTy 0 [0,1] (InstCon 1 1 FreshCell),
         (mkTermNode 3 0 [2] InstReturn).node] [MkRegionNode 0 Nothing RgnFnBody [] [] [2] 3]
      read = MkFnGraph 2 "read" i64Ty 0
        [bindNode 1 i64Ty 0 [0] (InstField 1 1 0),
         (mkTermNode 2 0 [1] InstReturn).node]
        [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 listTy Owned] [] [1] 2]
  in moduleOf 0 ((3,[[listTy,listTy,listTy]]) :: listSums) [] [choose,fresh,read]
  where
    branch : Nat -> UOpNode
    branch i = bindNode (idAt (i+4)) listTy 0 [0,if i == 1 then 2 else idAt (i+3),3] InstWhere

checkViews : Nat -> ViewUse -> Tested ()
checkViews n use = do
  let m = sharedViews n use
  (out, _) <- probeMemory m
  case use of
    TailView => do
      target <- findFn "read" out
      expect "tail path includes an owned value" [(listTy,Owned)] target.params
    _ => Right ()
  traverse_ (observe out) [(True,True,41),(True,False,11),(False,False,22)]
  where
    observe : UIRModule -> (Bool,Bool,Integer) -> Tested ()
    observe m (c,d,expected) = do
      let (x,h) = allocCell 1 1 [mkVBits W64 Signed 11,(_ ** VPlain 1 0 [])] emptyHeap
          (y,h0) = allocCell 1 1 [mkVBits W64 Signed 22,(_ ** VPlain 1 0 [])] h
      (v,h1) <- evalFn m "choose" [(_ ** VBool c),(_ ** VBool d),(TSum 1 ** VCell x),(TSum 1 ** VCell y)] h0
      values <- case (use,v) of
        (ReturnView,_) => readListVal h1 v
        (PackViews,(_ ** VCell a)) => do
          Right (Live _ (Cell (MkCtorTag 3 0) vs)) <- pure (stateAt a h1) | _ => Left (Broken "missing shared results")
          concat <$> traverse (\case Whole x => readListVal h1 x; Open _ => Left (Broken "open shared result")) vs
        (TailView,(_ ** VBits W64 Signed i)) => Right [interpWord W64 Signed i]
        _ => Left (Broken "wrong shared result type")
      h2 <- assertOk "release result" (dropVal VDFull v h1)
      h3 <- assertOk "release left" (dropVal VDFull (TSum 1 ** VCell x) h2)
      h4 <- assertOk "release right" (dropVal VDFull (TSum 1 ** VCell y) h3)
      let copies : Nat = case use of PackViews => 3; _ => 1
      expect "view contents and balanced references" (replicate copies expected, 0)
             (values,h4.liveAllocCount)

checkEvalContracts : Tested String
checkEvalContracts = do
  let faultOf : Either MachineFault a -> Maybe MachineFault
      faultOf = either Just (const Nothing)
  let (ha, h0) = allocHole emptyHeap
  _ <- assertEq "dupVal rejects strictly linear capabilities"
         (Just FaultLinearDup, Just FaultLinearDup, Just FaultLinearDup)
         (faultOf (dupVal (_ ** VToken Nothing) h0), faultOf (dupVal (THolePtr i64Ty ** VHole ha) h0), faultOf (dupVal (_ ** VBuilder []) h0))
  let (ca, h1) = allocCell 1 1 [mkVBits W64 Signed 7, (_ ** VPlain 1 0 [])] emptyHeap
      retUnit : FnGraph
      retUnit = MkFnGraph 0 "noop" TUnit 0
                  [bindNode 0 TUnit 0 [] (InstConst CUnit), (mkTermNode 1 0 [0] InstReturn).node]
                  [MkRegionNode 0 Nothing RgnFnBody [] [] [] 1]
      dropped : DropKind -> Val -> Maybe MachineFault
      dropped dk v = case next [] retUnit (bindNode 9 TUnit 0 [8] (InstDrop dk)) [v] h1 of
        Done (Left (StopFault f _)) => Just f
        _ => Nothing
  _ <- assertEq "DropToken rejects non-tokens and null token; DropFull rejects tokens"
         (Just (FaultIllTyped (Node 9)), Just FaultDropNullToken, Just (FaultTokenDropKind DropFull))
         (dropped DropToken (TSum 1 ** VCell ca), dropped DropToken (_ ** VToken Nothing), dropped DropFull (_ ** VToken Nothing))
  hFilled <- assertOk "fill hole for drop test" (fillHole ha (mkVBits W64 Signed 9) h0)
  hDropped <- assertOk "drop filled hole once" (dropVal VDFull (THolePtr i64Ty ** VHole ha) hFilled)
  _ <- assertEq "second drop on taken hole faults as double free"
         (Just (FaultDoubleFree ha))
         (faultOf (dropVal VDFull (THolePtr i64Ty ** VHole ha) hDropped))
  let (_, hLeak) = allocCell 1 1 [mkVBits W64 Signed 1, (_ ** VPlain 1 0 [])] emptyHeap
  OutFault (FaultMemoryLeak 1) _ <- pure (runFnChecked 16 [retUnit] retUnit [] hLeak)
    | _ => Left (Broken "runFnChecked must detect leaked live allocations")
  OutFault (FaultMemoryLeak 1) _ <- pure (runFnChecked 16 [retUnit] retUnit [] h0)
    | _ => Left (Broken "runFnChecked must detect unconsumed TRMC holes")
  let placed : List UOpId -> UOpId -> Maybe MachineFault
      placed stmts end = case runFn 16 [] ({ regions := [MkRegionNode 0 Nothing RgnFnBody [] [] stmts end] } retUnit) [] emptyHeap of
        OutFault f _ => Just f
        _ => Nothing
  _ <- assertEq "a terminator ends a region and nothing else does"
         (Just (FaultMisplaced OpReturn), Just (FaultMisplaced OpConst)) (placed [1] 1, placed [] 0)
  let fillCaf : FnGraph
      fillCaf = loneGraph "fill_caf" TUnit 0
                  [ bindNode 1 i64Ty 0 [] (InstConst (CBits W64 Signed 7)), bindNode 2 listTy 0 [] (InstConst (CAtom 1 0))
                  , bindNode 3 (TIORef listTy) 0 [2] (InstAlloc AllocCaf), bindNode 4 listTy 0 [1, 2] (InstCon 1 1 FreshCell)
                  , bindNode 5 TUnit 0 [3, 4] InstStore, bindNode 6 TUnit 0 [4] (InstDrop DropFull)
                  , bindNode 7 TUnit 0 [] (InstConst CUnit), (mkTermNode 8 0 [7] InstReturn).node ]
                  [MkRegionNode 0 Nothing RgnFnBody [] [] [3, 4, 5, 6] 8]
  (OutReturned (_ ** VUnit) held, OutReturned (_ ** VUnit) done) <- pure (runFn 16 [fillCaf] fillCaf [] emptyHeap, runFnChecked 16 [fillCaf] fillCaf [] emptyHeap)
    | _ => Left (Broken "filling a constant must return")
  _ <- assertEq "a checked return releases what a constant holds" (1, 0) (held.liveAllocCount, done.liveAllocCount)
  let tally : FnGraph
      tally = loneGraph "tally" i64Ty 0
        [ bindNode 1 i64Ty 0 [] (InstConst (CBits W64 Signed 0)), (mkTermNode 2 0 [0, 1] (InstJump 1)).node
        , (mkTermNode 5 1 [3] (InstSwitch [(0, 2)] 3)).node, (mkTermNode 6 2 [4] InstReturn).node
        , bindNode 7 i64Ty 3 [3, 3] (InstAlu AluMul), bindNode 8 i64Ty 3 [3, 1] (InstReduce (MkScalarStep AcAdd i64Ty ReduceInt) fpContractStrict 4)
        , bindNode 10 i64Ty 4 [9, 3] (InstAlu AluMul), (mkTermNode 11 4 [10] InstReturn).node
        , bindNode 12 i64Ty 3 [7, 8] (InstAlu AluAdd), bindNode 13 i64Ty 3 [4, 12] (InstAlu AluAdd)
        , bindNode 14 i64Ty 1 [] (InstConst (CBits W64 Signed 1)), bindNode 15 i64Ty 3 [3, 14] (InstAlu AluSub)
        , (mkTermNode 16 3 [15, 13] (InstJump 1)).node ]
        [ MkRegionNode 0 Nothing  RgnFnBody     [MkBlockArg 0 i64Ty Borrow] [(0, 1)] [] 2
        , MkRegionNode 1 (Just 0) RgnLoop       [MkBlockArg 3 i64Ty Borrow, MkBlockArg 4 i64Ty Borrow] [] [] 5
        , MkRegionNode 2 (Just 1) RgnSwitchArm  [] [] [] 6
        , MkRegionNode 3 (Just 1) RgnSwitchArm  [] [] [8] 16
        , MkRegionNode 4 (Just 3) RgnReduceBody [MkBlockArg 9 i64Ty Borrow] [] [] 11 ]
  _ <- assertOk "verify a loop whose arm and reduction compute from its parameter" (verifyModule PhPostArrays noImports (kernelModule tally []))
  (OutReturned summed _) <- pure (runFn 64 [tally] tally [mkVBits W64 Signed 3] emptyHeap)
    | _ => Left (Broken "the loop must return")
  _ <- assertEq "no round of a loop sees a value computed in an earlier one" (mkVBits W64 Signed 25) summed
  let scalar : (t : Ty) -> Instruction -> List Val -> Either MachineFault Val
      scalar t ins vs = map (\v => (t ** v)) (evalPure 9 t ins vs)
      f64 : Bits64 -> Val
      f64 x = (TF64 ** VF64 x)
  let (Exact acBool, Modelled acF64) = (combine AcXor (VBool True) (VBool False), combine AcAdd (VF64 0x4000000000000000) (VF64 0x4008000000000000))
    | _ => Left (Broken "a reduction must combine booleans and doubles")
  _ <- assertEq "FMA rounds once, Lut4/AcOp roundtrip, width/non-finite rejection, and VBits normalization"
         [Right (f64 0xB970000000000000), Right (mkVBits W64 Unsigned 0xB), Right (f64 0x4000000000000000), Right (mkVBits W64 Signed 5),
           Left (FaultIllTyped (Node 9)), Left (FaultScalar NotFinite), Right (TBool ** VBool True), Right (mkVBits W8 Unsigned 1)]
         [scalar TF64 (InstAlu AluFma) (map f64 [0x3FF0000000000001, 0x3FEFFFFFFFFFFFFE, 0xBFF0000000000000]),
           scalar (TInt W64 Unsigned) (InstAlu AluLut4) [mkVBits W8 Unsigned 2, mkVBits W64 Unsigned 0x0000000000000B00],
           scalar TF64 (InstCast CastSIToFP) [mkVBits W64 Signed 2],
           scalar i64Ty (InstCast CastFPToSI) [(TF64 ** acF64)],
           scalar i64Ty (InstAlu AluAdd) [mkVBits W32 Signed 1, mkVBits W64 Signed 2],
           scalar i64Ty (InstCast CastFPToSI) [f64 0x7FF8000000000000], Right (TBool ** acBool), Right (mkVBits W8 Unsigned 257)]
  Right "PASS: checked Eval contracts (linear dup, token/hole drops, leak detection, FMA/Lut4/AcOp/casts, VBits)"

public export
runOptAndMemorySuite : Tested (List String)
runOptAndMemorySuite = do
  let ids = the (List Bits8) [0..119]
  o1 <- assertEq "public builtins retain their canonical IDs" [0,8,10,119]
          (map symCode [SymIoPutStr,SymBigAdd,SymNatFromBig,SymIoJobs])
  o2 <- assertEq "every assigned ID decodes canonically and retired slots are absent"
          (True, replicate 4 Nothing)
          (all (\i => maybe True (\sym => symCode sym == i) (symFromCode i)) ids, map symFromCode [12..15])

  (algRw, algFg, algSt, _) <- rewriteEntry mkAlgebraMod
  o3 <- assertEq "algebra_test folds all ExtCall/SymStrConcat/Field/Tag/Con away"
          ([0, 0, 0, 0], True, True)
          ([countOp OpExtCall algFg,
            countOp OpField algFg, countOp OpTag algFg, countOp OpCon algFg],
           algSt.folded >= 10, algSt.dced >= 15)
  (aPostT, _) <- evalFn algRw  "algebra_test" [mkVBits W64 Signed 10, (_ ** VBool True)]  emptyHeap
  (aPostF, _) <- evalFn algRw  "algebra_test" [mkVBits W64 Signed 10, (_ ** VBool False)] emptyHeap
  o4 <- assertEq "algebra branches yield 52 and 19"
          (mkVBits W64 Signed 52, mkVBits W64 Signed 19) (aPostT, aPostF)

  (_, cseFg, cseSt, _) <- rewriteEntry mkCseBarrierMod
  o5 <- assertEq "CSE deduplicates pre-barrier Field+ALU and preserves post-barrier Field"
          (2, 2, True)
          (countOp OpField cseFg, countOp OpAlu cseFg, cseSt.csed >= 2)

  (zoneRw, zoneFg, zoneSt, _) <- rewriteEntry mkZoneMod
  let boundary = [mkVBits W64 Signed 9, mkVBits W64 Signed 10, mkVBits W8 Unsigned 0]
  OutCrashed CrashIndexOutOfBounds site _ <- pure (runFn 200 zoneRw.fns zoneFg boundary emptyHeap)
    | _ => Left (Broken "lost the guard for a two-byte read at the last position")
  o6 <- assertEq "bounds facts remove work and preserve the first failing location"
          (True, twoByteRead) (zoneSt.guardsEliminated > 0, site)
  (zPost1, _) <- evalFn zoneRw  "zone_guards_test" [mkVBits W64 Signed 5, mkVBits W64 Signed 10, mkVBits W8 Unsigned 200] emptyHeap
  (zPost2, _) <- evalFn zoneRw  "zone_guards_test" [mkVBits W64 Signed 0, mkVBits W64 Signed 10, mkVBits W8 Unsigned 7]   emptyHeap
  o7 <- assertEq "zone checks preserve both outcomes"
          (mkVBits W64 Signed 205, mkVBits W64 Signed 0) (zPost1, zPost2)

  (seRw, swFg, seSt, _) <- rewriteEntry mkSwitchAndEtaMod
  etaFg <- findFn "con_eta" seRw
  unproven <- findFn "fields_only" seRw
  o8 <- assertEq "constant switch folds and constructor eta requires the matching tag"
          [1, 0, 0, 0, 1]
          [seSt.switchesFolded, countOp OpSwitch swFg, countOp OpCrash swFg, countOp OpCon etaFg, countOp OpCon unproven]
  (swV, _) <- evalFn seRw "const_switch" [] emptyHeap
  let (etaAddr, hEta) = allocCell 1 1 [mkVBits W64 Signed 99, (_ ** VPlain 1 0 [])] emptyHeap
  (etaPost, _) <- evalFn seRw  "con_eta" [(TSum 1 ** VCell etaAddr)] hEta
  etaList <- readListVal hEta etaPost
  o9 <- assertEq "const_switch returns 42 and con_eta preserves exact list value"
          (mkVBits W64 Signed 42, (TSum 1 ** VCell etaAddr), [99])
          (swV, etaPost, etaList)

  (memOut, memSt) <- probeMemory mkMemorySuiteMod
  headFn  <- findFn "head_or_zero"  memOut
  callHFn <- findFn "call_head"     memOut
  incHdFn <- findFn "inc_hd"        memOut
  tailTFn <- findFn "tail_target"   memOut
  _ <- findFn "make_and_tail" memOut
  enumFn  <- findFn "pure_enum_id"  memOut
  o10 <- assertEq "BorrowInfer promotes read-only helpers, preserves FBIP inc_hd & TailCall target"
           (2, [(listTy, Borrow)], [(listTy, Borrow)], [(listTy, Owned)], [(listTy, Owned)])
           (memSt.borrowParams, headFn.params, callHFn.params, incHdFn.params, tailTFn.params)

  let reuseMasks = map (\n => case n.instr of InstReuse _ _ m => reuseMask m; _ => 0)
                       (filter (\n => n.op == OpReuse) incHdFn.nodes)
  o11 <- assertEq "inc_hd emits 1 Reset + 1 Reuse with unchangedMask=2 (tail preserved) and 0 OpCon"
           ([1, 1, 0], [2])
           ([countOp OpReset incHdFn, countOp OpReuse incHdFn, countOp OpCon incHdFn], reuseMasks)

  o12 <- assertEq "pure_enum_id (maxCellBytes=0) emits 0 OpDup and 0 OpDrop"
           (0, 0) (countOp OpDup enumFn, countOp OpDrop enumFn)

  let (uAddr, hU0) = allocCell 1 1 [mkVBits W64 Signed 41, (_ ** VPlain 1 0 [])] emptyHeap
  let madeBefore = hU0.allocsMade
  (incPostU, hPostU) <- evalFn memOut "inc_hd" [(TSum 1 ** VCell uAddr)] hU0
  postListU <- readListVal hPostU incPostU
  hPostUDropped <- assertOk "drop inc_hd unique result" (dropVal VDFull incPostU hPostU)
  o13 <- assertEq "inc_hd returns [42] with same addr reused, 0 new allocs, 0 leaks"
           ([42], (TSum 1 ** VCell uAddr), madeBefore, 0)
           (postListU, incPostU, hPostU.allocsMade, hPostUDropped.liveAllocCount)

  let (sAddr, hS0) = allocCell 1 1 [mkVBits W64 Signed 41, (_ ** VPlain 1 0 [])] emptyHeap
  hS1 <- assertOk "dup shared input" (dupVal (TSum 1 ** VCell sAddr) hS0)
  (incPostS, hPostS) <- evalFn memOut "inc_hd" [(TSum 1 ** VCell sAddr)] hS1
  postListS <- readListVal hPostS incPostS
  origListS <- readListVal hPostS (TSum 1 ** VCell sAddr)
  hPostS1 <- assertOk "drop inc_hd shared result" (dropVal VDFull incPostS hPostS)
  hPostS2 <- assertOk "drop original shared input" (dropVal VDFull (TSum 1 ** VCell sAddr) hPostS1)
  o14 <- assertEq "shared inc_hd returns a fresh cell [42], original [41] intact, 0 leaks"
           ([42], [41], True, 0)
           (postListS, origListS, incPostS /= (TSum 1 ** VCell sAddr), hPostS2.liveAllocCount)

  (mtPost, hMt)  <- evalFn memOut "make_and_tail" [mkVBits W64 Signed 77] emptyHeap
  let (chAddr, hCh0) = allocCell 1 1 [mkVBits W64 Signed 55, (_ ** VPlain 1 0 [])] emptyHeap
  (chPost, hCh1) <- evalFn memOut "call_head" [(TSum 1 ** VCell chAddr)] hCh0
  hCh2 <- assertOk "drop borrowed input after call_head" (dropVal VDFull (TSum 1 ** VCell chAddr) hCh1)
  o15 <- assertEq "make_and_tail and call_head results & 0 heap leaks"
           (mkVBits W64 Signed 77, 0, mkVBits W64 Signed 55, 0)
           (mtPost, hMt.liveAllocCount, chPost, hCh2.liveAllocCount)

  (crOut, _) <- probeMemory mkCrossRegionReuseMod
  crFn <- findFn "maybe_inc" crOut
  let maybeTokDrops = length (filter (\n => n.instr == InstDrop DropMaybeToken) crFn.nodes)
  o16 <- assertEq "maybe_inc emits cross-region Reset + Reuse + sibling Drop(MaybeToken)"
           [1, 1, 1, 0]
           [countOp OpReset crFn, countOp OpReuse crFn, maybeTokDrops, countOp OpCon crFn]

  let (c1Addr, hC1) = allocCell 1 1 [mkVBits W64 Signed 10, (_ ** VPlain 1 0 [])] emptyHeap
  let madeC1 = hC1.allocsMade
  (crTruePost, hCrTPost) <- evalFn crOut "maybe_inc" [(TSum 1 ** VCell c1Addr), (_ ** VBool True)]  hC1
  lCrTPost <- readListVal hCrTPost crTruePost
  hCrTDrop <- assertOk "drop maybe_inc True result" (dropVal VDFull crTruePost hCrTPost)
  let (c2Addr, hC2) = allocCell 1 1 [mkVBits W64 Signed 10, (_ ** VPlain 1 0 [])] emptyHeap
  (crFalsePost, hCrFPost) <- evalFn crOut "maybe_inc" [(TSum 1 ** VCell c2Addr), (_ ** VBool False)] hC2
  o17 <- assertEq "maybe_inc cross-region true arm returns [11], same addr reused, 0 allocs, 0 leaks"
           ([11], (TSum 1 ** VCell c1Addr), madeC1, 0)
           (lCrTPost, crTruePost, hCrTPost.allocsMade, hCrTDrop.liveAllocCount)
  o18 <- assertEq "maybe_inc cross-region false arm returns Nil, DropMaybeToken frees token (0 leaks)"
           ((_ ** VPlain 1 0 []), 0)
           (crFalsePost, hCrFPost.liveAllocCount)

  traverse_ (\n => traverse_ (checkViews n) [ReturnView,PackViews,TailView]) ([1..16] ++ [32])
  let views = "PASS: shared views preserve every owner and repeated transfer"
  (csOut, csFn, _, _) <- rewriteEntry mkCseCallAcrossStoreMod
  _ <- assertOk "verify cse call across store" (checkLinked PhPostArrays noImports csOut)
  oCseCall <- assertEq "InstCall reading heap is not CSE'd across InstStore barrier"
                2 (countOp OpCall csFn)
  (rcOut, rcFn, _, _) <- rewriteEntry mkRepeatedOperandConMod
  (rcVal, _) <- evalFn rcOut rcFn.fnName [mkVBits W64 Signed 7] emptyHeap
  let OutCrashed CrashDivisionByZero _ _ = runFn 512 rcOut.fns rcFn [mkVBits W64 Signed 0] emptyHeap
        | _ => Left (Broken "repeated-operand strict guard must still crash on zero")
  oRep <- assertEq "Repeated operand constructor preserves value and strict guard crash"
            (mkVBits W64 Signed 14) rcVal
  oEval <- checkEvalContracts
  Right [o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, views, oCseCall, oRep, oEval]
