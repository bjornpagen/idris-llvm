-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Checked algebra, causal memory reads, bounds, borrowing and reuse.
module UOp.Pass.TestOpt

import Data.Bits
import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Pass.ExpandReuse
import UOp.Pass.Demand
import UOp.Bits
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

%default total

-- Shared assertion & signature helpers

assertEq : (Eq a, Show a) => String -> a -> a -> Either String String
assertEq lbl expected actual =
  if expected == actual
    then Right ("PASS: " ++ lbl)
    else Left ("FAIL: " ++ lbl ++ "\n  expected: " ++ show expected ++ "\n  actual:   " ++ show actual)

assertOk : Show e => String -> Either e a -> Either String a
assertOk _ (Right x) = Right x
assertOk lbl (Left err) = Left ("FAIL: " ++ lbl ++ " -> " ++ show err)

countOp : Op -> FnGraph -> Nat
countOp o fg = length (filter (\n => n.op == o) fg.nodes)

findFn : String -> UIRModule -> Either String FnGraph
findFn nm m = go m.fns
  where
    go : List FnGraph -> Either String FnGraph
    go [] = Left ("missing function " ++ nm)
    go (fg :: rest) = if fg.fnName == nm then Right fg else go rest

i64Ty : Ty
i64Ty = TInt W64 Signed

u32Ty : Ty
u32Ty = TInt W32 Unsigned

u8Ty : Ty
u8Ty = TInt W8 Unsigned

listSumId : Nat
listSumId = 1

listTy : Ty
listTy = TSum listSumId

-- Shared List Int64 sum layout: 0 = Nil [], 1 = Cons [i64, TSum 1]
listSums : List (Nat, List (List Ty))
listSums = [ (1, [[], [i64Ty, listTy]])
           , (2, [[], []]) ]

loc0 : Loc
loc0 = MkLoc "test" 1 1

twoByteRead : Loc
twoByteRead = MkLoc "test" 9 13

readListVal : Nat -> Heap -> Val -> Either String (List Integer)
readListVal Z _ _ = Left "readListVal depth exceeded"
readListVal (S k) h (VAtom 1 0) = Right []
readListVal (S k) h (VCell a) =
  case lookup a h.cells of
    Just (CellLive _ 1 1 [VBits W64 Signed hd, tl]) => do
      rest <- readListVal k h tl
      Right (interpWord W64 Signed hd :: rest)
    _ => Left ("unexpected cell at addr " ++ show a)
readListVal _ _ v = Left ("unexpected list val: " ++ show v)

evalVal : UIRModule -> String -> List Val -> Heap -> Either String (Val, Heap)
evalVal m fnNm args h = do
  fg <- findFn fnNm m
  case runFn 200 m.fns fg args h of
    OutReturned v h1  => Right (v, h1)
    OutFault f _      => Left ("eval fault in " ++ fnNm ++ ": " ++ show f)
    OutExited c _     => Left ("eval exit in " ++ fnNm ++ ": " ++ show c)
    OutCrashed c _ _  => Left ("eval crash in " ++ fnNm ++ ": " ++ show c)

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
      fg = MkFnGraph "algebra_test" i64Ty 0 nodes [r0]
  in MkUIRModule "algebra_test" listSums [] [fg]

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
      fg = MkFnGraph "cse_barrier_test" i64Ty 0 nodes [r0]
  in MkUIRModule "cse_barrier_test" listSums [] [fg]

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
      fg = MkFnGraph "zone_guards_test" i64Ty
                     0 nodes [r0, r1, r2, r3, r4, r5, r6]
  in MkUIRModule "zone_guards_test" listSums [] [fg]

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
      swFg = MkFnGraph "const_switch" i64Ty 0 swNodes
               [ MkRegionNode 0 Nothing  RgnFnBody    [] [] [] 1
               , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] 2
               , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [] 4
               , MkRegionNode 3 (Just 0) RgnSwitchArm [] [] [] 5 ]
      etaNodes : List UOpNode =
        [ bindNode 1 i64Ty  0 [0] (InstField 1 1 0)
        , bindNode 2 listTy 0 [0] (InstField 1 1 1)
        , bindNode 3 listTy 0 [1, 2] (InstCon 1 1 FreshCell) -- eta => 0!
        , (mkTermNode 4 0 [3] InstReturn).node
        ]
      etaFg = MkFnGraph "con_eta" listTy 0 etaNodes
                [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 listTy Borrow] [] [1, 2, 3] 4 ]
  in MkUIRModule "const_switch" listSums [] [swFg, etaFg]

-- The helpers share their input while reconstruction and the tail transfer own it.
mkMemorySuiteMod : UIRModule
mkMemorySuiteMod =
  let headFg = MkFnGraph "head_or_zero" i64Ty 0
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
      callHeadFg = MkFnGraph "call_head" i64Ty 0
        [ bindNode 1 i64Ty  0 [0] (InstCall "head_or_zero")
        , (mkTermNode 2 0 [1] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 listTy Owned] [] [1] 2 ]
      incHdFg = MkFnGraph "inc_hd" listTy 0
        [ bindNode 1 u32Ty  0 [0] InstTag
        , (mkTermNode 2 0 [1] (InstSwitch [(0, 1)] 2)).node
        -- Arm 1 (Nil): return Nil
        , bindNode 3 listTy 1 [] (InstConst (CAtom 1 0))
        , (mkTermNode 4 1 [3] InstReturn).node
        -- Arm 2 (Cons): extract h, tl; return Cons(h + 1, tl)
        , bindNode 5 i64Ty  2 [0] (InstField 1 1 0)
        , bindNode 6 listTy 2 [0] (InstField 1 1 1)
        , bindNode 7 i64Ty  2 [] (InstConst (CBits W64 Signed 1))
        , bindNode 8 i64Ty  2 [5, 7] (InstAlu AluAdd)
        , bindNode 9 listTy 2 [8, 6] (InstCon 1 1 FreshCell)
        , (mkTermNode 10 2 [9] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [MkBlockArg 0 listTy Owned] [] [1] 2
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] []  4
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [5, 6, 9] 10 ]
      tailTargetFg = MkFnGraph "tail_target" i64Ty 0
        [ bindNode 1 i64Ty  0 [0] (InstField 1 1 0)
        , (mkTermNode 2 0 [1] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 listTy Owned] [] [1] 2 ]
      makeAndTailFg = MkFnGraph "make_and_tail" i64Ty 0
        [ bindNode 1 listTy 0 [] (InstConst (CAtom 1 0))
        , bindNode 2 listTy 0 [0, 1] (InstCon 1 1 FreshCell)
        , (mkTermNode 3 0 [2] (InstTailCall "tail_target")).node
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 i64Ty Borrow] [] [2] 3 ]
      enumFg = MkFnGraph "pure_enum_id" (TSum 2) 0
        [ (mkTermNode 1 0 [0] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 2) Owned] [] [] 1 ]
  in MkUIRModule "inc_hd" listSums [] [headFg, callHeadFg, incHdFg, tailTargetFg, makeAndTailFg, enumFg]

-- Only the Cons arm establishes the tag before retirement. The nested
-- flag chooses between spending the reset token and releasing it.
mkCrossRegionReuseMod : UIRModule
mkCrossRegionReuseMod =
  let fg = MkFnGraph "maybe_inc" listTy 0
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
  in MkUIRModule "maybe_inc" listSums [] [fg]

-- All the nested views share the same right input. A node budget
-- is sound only when repeated edges cannot crowd out the fresh call.
data ViewUse = ReturnView | PackViews | TailView

sharedViews : Nat -> ViewUse -> UIRModule
sharedViews n use =
  let out = n + 5
      (ret, finish, last) = case use of
        ReturnView => (listTy, [(mkTermNode (S out) 0 [out] InstReturn).node], out)
        PackViews => (TSum 3, [bindNode (S out) (TSum 3) 0 [out,out,out] (InstCon 3 0 FreshCell),
                               (mkTermNode (S (S out)) 0 [S out] InstReturn).node], S out)
        TailView => (i64Ty, [(mkTermNode (S out) 0 [out] (InstTailCall "read")).node], out)
      inputs = [MkBlockArg 0 TBool Owned, MkBlockArg 1 TBool Owned,
                MkBlockArg 2 listTy Borrow, MkBlockArg 3 listTy Borrow]
      choose = MkFnGraph "choose" ret 0
        ([bindNode 4 listTy 0 [] (InstCall "fresh")] ++ map branch [1..n] ++
         [bindNode out listTy 0 [1,4,n+4] InstWhere] ++ finish)
        [MkRegionNode 0 Nothing RgnFnBody inputs [] [4..last] (S last)]
      fresh = MkFnGraph "fresh" listTy 0
        [bindNode 0 i64Ty 0 [] (InstConst (CBits W64 Signed 41)),
         bindNode 1 listTy 0 [] (InstConst (CAtom 1 0)),
         bindNode 2 listTy 0 [0,1] (InstCon 1 1 FreshCell),
         (mkTermNode 3 0 [2] InstReturn).node] [MkRegionNode 0 Nothing RgnFnBody [] [] [2] 3]
      read = MkFnGraph "read" i64Ty 0
        [bindNode 1 i64Ty 0 [0] (InstField 1 1 0),
         (mkTermNode 2 0 [1] InstReturn).node]
        [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 listTy Owned] [] [1] 2]
  in MkUIRModule "choose" ((3,[[listTy,listTy,listTy]]) :: listSums) [] [choose,fresh,read]
  where
    branch : Nat -> UOpNode
    branch i = bindNode (i+4) listTy 0 [0,if i == 1 then 2 else i+3,3] InstWhere

checkOwnership : LayoutTable -> UIRModule -> Either String ()
checkOwnership table m = do
  linked <- assertOk "check lowered graph" (checkLinked PhPostMemory noImports m)
  _ <- assertOk "check ownership" (verifyModulePerceus table m linked)
  Right ()

checkViews : Nat -> ViewUse -> Either String ()
checkViews n use = do
  let m = sharedViews n use
      layouts = computeLayouts m targetAppleM6
  _ <- assertOk "verify shared views" (verifyModule PhPostArrays noImports m)
  let out = runMemoryPass (observeCalls m) layouts
  checkOwnership layouts out
  case use of
    TailView => do
      target <- findFn "read" out
      _ <- assertEq "tail path includes an owned value" [(listTy,Owned)] target.params
      Right ()
    _ => Right ()
  traverse_ (observe out) [(True,True,41),(True,False,11),(False,False,22)]
  where
    observe : UIRModule -> (Bool,Bool,Integer) -> Either String ()
    observe m (c,d,expected) = do
      let (x,h) = allocCell 1 1 [mkVBits W64 Signed 11,VAtom 1 0] emptyHeap
          (y,h0) = allocCell 1 1 [mkVBits W64 Signed 22,VAtom 1 0] h
      (v,h1) <- evalVal m "choose" [VBool c,VBool d,VCell x,VCell y] h0
      values <- case (use,v) of
        (ReturnView,_) => readListVal 2 h1 v
        (PackViews,VCell a) => do
          Just (CellLive _ 3 0 vs) <- pure (lookup a h1.cells) | _ => Left "missing shared results"
          concat <$> traverse (readListVal 2 h1) vs
        (TailView,VBits W64 Signed i) => Right [interpWord W64 Signed i]
        _ => Left "wrong shared result type"
      h2 <- assertOk "release result" (dropVal DropFull v h1)
      h3 <- assertOk "release left" (dropVal DropFull (VCell x) h2)
      h4 <- assertOk "release right" (dropVal DropFull (VCell y) h3)
      let copies : Nat = case use of PackViews => 3; _ => 1
      _ <- assertEq "view contents and balanced references" (replicate copies expected, 0)
             (values,h4.liveAllocCount)
      Right ()

checkEvalContracts : Either String String
checkEvalContracts = do
  let faultOf : Either MachineFault a -> Maybe MachineFault
      faultOf = either Just (const Nothing)
  let (ha, h0) = allocHole emptyHeap
  _ <- assertEq "dupVal rejects strictly linear capabilities"
         (Just FaultLinearDup, Just FaultLinearDup, Just FaultLinearDup)
         (faultOf (dupVal (VToken Nothing) h0), faultOf (dupVal (VHole ha) h0), faultOf (dupVal (VBuilder "") h0))
  let (ca, h1) = allocCell 1 1 [mkVBits W64 Signed 7, VAtom 1 0] emptyHeap
  _ <- assertEq "DropToken rejects non-tokens and null token; DropFull rejects tokens"
         (Just (FaultTokenDropKind DropToken), Just FaultDropNullToken, Just (FaultTokenDropKind DropFull))
         (faultOf (dropVal DropToken (VCell ca) h1),
          faultOf (dropVal DropToken (VToken Nothing) h1),
          faultOf (dropVal DropFull (VToken Nothing) h1))
  hFilled <- assertOk "fill hole for drop test" (fillHole ha (mkVBits W64 Signed 9) h0)
  hDropped <- assertOk "drop filled hole once" (dropVal DropFull (VHole ha) hFilled)
  _ <- assertEq "second drop on taken hole faults as double free"
         (Just (FaultDoubleFree (AddrHole ha)))
         (faultOf (dropVal DropFull (VHole ha) hDropped))
  let (_, hLeak) = allocCell 1 1 [mkVBits W64 Signed 1, VAtom 1 0] emptyHeap
      retUnit : FnGraph
      retUnit = MkFnGraph "noop" TUnit 0
                  [bindNode 0 TUnit 0 [] (InstConst CUnit), (mkTermNode 1 0 [0] InstReturn).node]
                  [MkRegionNode 0 Nothing RgnFnBody [] [] [] 1]
  OutFault (FaultMemoryLeak 1) _ <- pure (runFnChecked 16 [retUnit] retUnit [] hLeak)
    | _ => Left "runFnChecked must detect leaked live allocations"
  OutFault (FaultMemoryLeak 1) _ <- pure (runFnChecked 16 [retUnit] retUnit [] h0)
    | _ => Left "runFnChecked must detect unconsumed TRMC holes"
  f2 <- assertOk "SIToFP 2" (evalCast CastSIToFP TF64 (mkVBits W64 Signed 2))
  f3 <- assertOk "SIToFP 3" (evalCast CastSIToFP TF64 (mkVBits W64 Signed 3))
  f4 <- assertOk "SIToFP 4" (evalCast CastSIToFP TF64 (mkVBits W64 Signed 4))
  f10 <- assertOk "FMA 2*3+4" (evalAlu AluFma [f2, f3, f4])
  i10 <- assertOk "FPToSI 10" (evalCast CastFPToSI i64Ty f10)
  lut <- assertOk "Lut4 nibble 2" (evalAlu AluLut4 [mkVBits W8 Unsigned 2, mkVBits W64 Unsigned 0x0000000000000B00])
  acBool <- assertOk "AcOp bool xor" (evalAcOp AcXor (VBool True) (VBool False))
  acF64  <- assertOk "AcOp f64 add"  (evalAcOp AcAdd f2 f3)
  acF64I <- assertOk "FPToSI 5"      (evalCast CastFPToSI i64Ty acF64)
  _ <- assertEq "FMA/Lut4/AcOp roundtrip, width/non-finite rejection, and VBits normalization"
         (mkVBits W64 Signed 10,
          mkVBits W64 Unsigned 0xB,
          VBool True,
          mkVBits W64 Signed 5,
          Just (FaultMismatch (MismatchAcOp AcAdd)),
          Just (FaultMismatch (MismatchCastNonFinite CastFPToSI)),
          mkVBits W8 Unsigned 1)
         (i10,
          lut,
          acBool,
          acF64I,
          faultOf (evalAcOp AcAdd (mkVBits W32 Signed 1) (mkVBits W64 Signed 2)),
          faultOf (evalCast CastFPToSI i64Ty (VF64 0x7FF8000000000000)),
          mkVBits W8 Unsigned 257)
  Right "PASS: checked Eval contracts (linear dup, token/hole drops, leak detection, FMA/Lut4/AcOp/casts, VBits)"

public export
runOptAndMemorySuite : Either String (List String)
runOptAndMemorySuite = do
  let ids = the (List Bits8) [0..119]
  o1 <- assertEq "public builtins retain their canonical IDs" [0,8,10,119]
          (map symCode [SymIoPutStr,SymBigAdd,SymNatFromBig,SymIoJobs])
  o2 <- assertEq "every assigned ID decodes canonically and retired slots are absent"
          (True, replicate 4 Nothing)
          (all (\i => maybe True (\sym => symCode sym == i) (symFromCode i)) ids, map symFromCode [12..15])

  let algMod = mkAlgebraMod
  _ <- assertOk "verify pre-rewrite algebra_test" (verifyModule PhPostDefunc noImports algMod)
  let (algRw, algSt) = rewriteModuleWithStats targetAppleM6 algMod
  _ <- assertOk "verify post-rewrite algebra_test" (verifyModule PhPostDefunc noImports algRw)
  algFg <- findFn "algebra_test" algRw
  o3 <- assertEq "algebra_test folds all ExtCall/SymStrConcat/Field/Tag/Con away"
          ([0, 0, 0, 0], True, True)
          ([countOp OpExtCall algFg,
            countOp OpField algFg, countOp OpTag algFg, countOp OpCon algFg],
           algSt.folded >= 10, algSt.dced >= 15)
  (aPostT, _) <- evalVal algRw  "algebra_test" [mkVBits W64 Signed 10, VBool True]  emptyHeap
  (aPostF, _) <- evalVal algRw  "algebra_test" [mkVBits W64 Signed 10, VBool False] emptyHeap
  o4 <- assertEq "algebra branches yield 52 and 19"
          (mkVBits W64 Signed 52, mkVBits W64 Signed 19) (aPostT, aPostF)

  let cseMod = mkCseBarrierMod
  _ <- assertOk "verify pre-rewrite cse_barrier_test" (verifyModule PhPostDefunc noImports cseMod)
  let (cseRw, cseSt) = rewriteModuleWithStats targetAppleM6 cseMod
  _ <- assertOk "verify post-rewrite cse_barrier_test" (verifyModule PhPostDefunc noImports cseRw)
  cseFg <- findFn "cse_barrier_test" cseRw
  o5 <- assertEq "CSE deduplicates pre-barrier Field+ALU and preserves post-barrier Field"
          (2, 2, True)
          (countOp OpField cseFg, countOp OpAlu cseFg, cseSt.csed >= 2)

  let zoneMod = mkZoneMod
  _ <- assertOk "verify pre-rewrite zone_guards_test" (verifyModule PhPostDefunc noImports zoneMod)
  let (zoneRw, zoneSt) = rewriteModuleWithStats targetAppleM6 zoneMod
  _ <- assertOk "verify post-rewrite zone_guards_test" (verifyModule PhPostDefunc noImports zoneRw)
  zoneFg <- findFn "zone_guards_test" zoneRw
  let boundary = [mkVBits W64 Signed 9, mkVBits W64 Signed 10, mkVBits W8 Unsigned 0]
  OutCrashed CrashIndexOutOfBounds site _ <- pure (runFn 200 zoneRw.fns zoneFg boundary emptyHeap)
    | _ => Left "lost the guard for a two-byte read at the last position"
  o6 <- assertEq "bounds facts remove work and preserve the first failing location"
          (True, twoByteRead) (zoneSt.guardsEliminated > 0, site)
  (zPost1, _) <- evalVal zoneRw  "zone_guards_test" [mkVBits W64 Signed 5, mkVBits W64 Signed 10, mkVBits W8 Unsigned 200] emptyHeap
  (zPost2, _) <- evalVal zoneRw  "zone_guards_test" [mkVBits W64 Signed 0, mkVBits W64 Signed 10, mkVBits W8 Unsigned 7]   emptyHeap
  o7 <- assertEq "zone checks preserve both outcomes"
          (mkVBits W64 Signed 205, mkVBits W64 Signed 0) (zPost1, zPost2)

  let seMod = mkSwitchAndEtaMod
  _ <- assertOk "verify pre-rewrite switch_eta" (verifyModule PhPostDefunc noImports seMod)
  let (seRw, seSt) = rewriteModuleWithStats targetAppleM6 seMod
  _ <- assertOk "verify post-rewrite switch_eta" (verifyModule PhPostDefunc noImports seRw)
  swFg  <- findFn "const_switch" seRw
  etaFg <- findFn "con_eta" seRw
  o8 <- assertEq "const_switch folds switch+crashes away and con_eta eliminates OpCon"
          [1, 0, 0, 0]
          [seSt.switchesFolded, countOp OpSwitch swFg, countOp OpCrash swFg, countOp OpCon etaFg]
  (swV, _) <- evalVal seRw "const_switch" [] emptyHeap
  let (etaAddr, hEta) = allocCell 1 1 [mkVBits W64 Signed 99, VAtom 1 0] emptyHeap
  (etaPost, _) <- evalVal seRw  "con_eta" [VCell etaAddr] hEta
  o9 <- assertEq "const_switch returns 42 and con_eta preserves exact list value"
          (mkVBits W64 Signed 42, VCell etaAddr, Right [99])
          (swV, etaPost, readListVal 10 hEta etaPost)

  let memMod = mkMemorySuiteMod
  let lt = computeLayouts memMod targetAppleM6
  _ <- assertOk "verify pre-memory suite" (verifyModule PhPostDefunc noImports memMod)
  let (memOut, memSt) = runMemoryPassWithStats (observeCalls memMod) lt
  checkOwnership lt memOut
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

  let (uAddr, hU0) = allocCell 1 1 [mkVBits W64 Signed 41, VAtom 1 0] emptyHeap
  let madeBefore = hU0.allocsMade
  (incPostU, hPostU) <- evalVal memOut "inc_hd" [VCell uAddr] hU0
  postListU <- readListVal 10 hPostU incPostU
  hPostUDropped <- assertOk "drop inc_hd unique result" (dropVal DropFull incPostU hPostU)
  o13 <- assertEq "inc_hd returns [42] with same addr reused, 0 new allocs, 0 leaks"
           ([42], VCell uAddr, madeBefore, 0)
           (postListU, incPostU, hPostU.allocsMade, hPostUDropped.liveAllocCount)

  let (sAddr, hS0) = allocCell 1 1 [mkVBits W64 Signed 41, VAtom 1 0] emptyHeap
  hS1 <- assertOk "dup shared input" (dupVal (VCell sAddr) hS0)
  (incPostS, hPostS) <- evalVal memOut "inc_hd" [VCell sAddr] hS1
  postListS <- readListVal 10 hPostS incPostS
  origListS <- readListVal 10 hPostS (VCell sAddr)
  hPostS1 <- assertOk "drop inc_hd shared result" (dropVal DropFull incPostS hPostS)
  hPostS2 <- assertOk "drop original shared input" (dropVal DropFull (VCell sAddr) hPostS1)
  o14 <- assertEq "shared inc_hd returns a fresh cell [42], original [41] intact, 0 leaks"
           ([42], [41], True, 0)
           (postListS, origListS, incPostS /= VCell sAddr, hPostS2.liveAllocCount)

  (mtPost, hMt)  <- evalVal memOut "make_and_tail" [mkVBits W64 Signed 77] emptyHeap
  let (chAddr, hCh0) = allocCell 1 1 [mkVBits W64 Signed 55, VAtom 1 0] emptyHeap
  (chPost, hCh1) <- evalVal memOut "call_head" [VCell chAddr] hCh0
  hCh2 <- assertOk "drop borrowed input after call_head" (dropVal DropFull (VCell chAddr) hCh1)
  o15 <- assertEq "make_and_tail and call_head results & 0 heap leaks"
           (mkVBits W64 Signed 77, 0, mkVBits W64 Signed 55, 0)
           (mtPost, hMt.liveAllocCount, chPost, hCh2.liveAllocCount)

  let crMod = mkCrossRegionReuseMod
  let ltCr  = computeLayouts crMod targetAppleM6
  _ <- assertOk "verify pre-memory maybe_inc" (verifyModule PhPostDefunc noImports crMod)
  let (crOut, crSt) = runMemoryPassWithStats (observeCalls crMod) ltCr
  checkOwnership ltCr crOut
  crFn <- findFn "maybe_inc" crOut
  let maybeTokDrops = length (filter (\n => n.instr == InstDrop DropMaybeToken) crFn.nodes)
  o16 <- assertEq "maybe_inc emits cross-region Reset + Reuse + sibling Drop(MaybeToken)"
           [1, 1, 1, 0]
           [countOp OpReset crFn, countOp OpReuse crFn, maybeTokDrops, countOp OpCon crFn]

  let (c1Addr, hC1) = allocCell 1 1 [mkVBits W64 Signed 10, VAtom 1 0] emptyHeap
  let madeC1 = hC1.allocsMade
  (crTruePost, hCrTPost) <- evalVal crOut "maybe_inc" [VCell c1Addr, VBool True]  hC1
  lCrTPost <- readListVal 10 hCrTPost crTruePost
  hCrTDrop <- assertOk "drop maybe_inc True result" (dropVal DropFull crTruePost hCrTPost)
  let (c2Addr, hC2) = allocCell 1 1 [mkVBits W64 Signed 10, VAtom 1 0] emptyHeap
  (crFalsePost, hCrFPost) <- evalVal crOut "maybe_inc" [VCell c2Addr, VBool False] hC2
  o17 <- assertEq "maybe_inc cross-region true arm returns [11], same addr reused, 0 allocs, 0 leaks"
           ([11], VCell c1Addr, madeC1, 0)
           (lCrTPost, crTruePost, hCrTPost.allocsMade, hCrTDrop.liveAllocCount)
  o18 <- assertEq "maybe_inc cross-region false arm returns Nil, DropMaybeToken frees token (0 leaks)"
           (VAtom 1 0, 0)
           (crFalsePost, hCrFPost.liveAllocCount)

  traverse_ (\n => traverse_ (checkViews n) [ReturnView,PackViews,TailView]) ([1..16] ++ [32])
  let views = "PASS: shared views preserve every owner and repeated transfer"
  oEval <- checkEvalContracts
  Right [o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, views, oEval]
