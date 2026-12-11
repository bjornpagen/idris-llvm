-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Self-contained verification suite for `UOp.Pass.Defunc` and `UOp.Pass.Layout`.
|||
||| Compiles and runs identically on BOTH stock Idris 2 (Chez via `make uop-check`)
||| and natively through `idris-llvm-front` + `idris-llvm --checked`.
module UOp.Pass.Test

import Data.Buffer
import Data.List
import Data.Nat
import System
import System.File
import System.File.Buffer
import UOp.Arena
import UOp.Bits
import UOp.Eval
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Defunc
import UOp.Pass.Layout
import UOp.Pass.Pipeline as Pipe
import UOp.Pass.TestInline
import UOp.Pass.TestOpt
import UOp.Pass.TestPipe
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%hide Pipe.verifyModule
%default total

assertEq : (Eq a, Show a) => String -> a -> a -> Either String String
assertEq label expected actual =
  if expected == actual then Right ("PASS: " ++ label)
  else Left ("FAIL: " ++ label ++ "\n  expected: " ++ show expected ++ "\n  actual:   " ++ show actual)

assertOk : Show e => String -> Either e a -> Either String a
assertOk label (Right x)  = Right x
assertOk label (Left err) = Left ("FAIL: " ++ label ++ ": " ++ show err)

-- Fixture 1: Single capturing lambda + tail-position Apply
--   lambda_capture(x: i64, y: i64) -> i64 =
--     let f = \a => a + x in f(y)
modSingleLambda : UIRModule
modSingleLambda =
  let pX   = MkUOpNode 0 OpParam 0 (TInt W64 Signed) 0 [] (ArgParamSlot 0 Borrow)
      pY   = MkUOpNode 1 OpParam 0 (TInt W64 Signed) 0 [] (ArgParamSlot 1 Borrow)
      -- Lambda body region r1: params [a(2), capX(3)] -> return (a + capX)
      pA   = MkUOpNode 2 OpParam 0 (TInt W64 Signed) 1 [] (ArgParamSlot 0 Owned)
      pCap = MkUOpNode 3 OpParam 0 (TInt W64 Signed) 1 [] (ArgParamSlot 1 Owned)
      addN = MkUOpNode 4 OpAlu   0 (TInt W64 Signed) 1 [2, 3] (ArgAlu AluAdd)
      ret1 = MkUOpNode 5 OpReturn 0 TUnit 1 [4] ArgNone
      -- Root region r0: clos = lambda(0, r1)[x]; res = apply(clos, y); return res
      lam  = MkUOpNode 6 OpLambda 0 (TClosure 0) 0 [0] (ArgLambda 0 1)
      app  = MkUOpNode 7 OpApply  0 (TInt W64 Signed) 0 [6, 1] ArgNone
      ret0 = MkUOpNode 8 OpReturn 0 TUnit 0 [7] ArgNone
      r0   = MkRegionNode 0 Nothing  RgnFnBody [0, 1] [6, 7] 8
      r1   = MkRegionNode 1 (Just 0) RgnLambda [2, 3] []     5
      fg   = MkFnGraph "lambda_capture"
               [(TInt W64 Signed, Borrow), (TInt W64 Signed, Borrow)]
               (TInt W64 Signed) 0
               [pX, pY, pA, pCap, addN, ret1, lam, app, ret0]
               [r0, r1]
  in MkUIRModule "lambda_capture" [] [fg]

-- Fixture 2: Multi-lambda closure family combining 0-capture (CAtom) and
-- 2-capture (OpCon) lambdas, merged via RgnJoin and non-tail Apply.
--   choose_and_apply(flag: bool, base: i64, scale: i64, x: i64) -> i64 =
--     let f = if flag then (\a => a + 1) else (\a => a * scale + base)
--     in f(x) + 10
modMultiLambda : UIRModule
modMultiLambda =
  let pFlag  = MkUOpNode 0  OpParam 0 TBool             0 [] (ArgParamSlot 0 Borrow)
      pBase  = MkUOpNode 1  OpParam 0 (TInt W64 Signed) 0 [] (ArgParamSlot 1 Borrow)
      pScale = MkUOpNode 2  OpParam 0 (TInt W64 Signed) 0 [] (ArgParamSlot 2 Borrow)
      pX     = MkUOpNode 3  OpParam 0 (TInt W64 Signed) 0 [] (ArgParamSlot 3 Borrow)
      -- Join region r1(clos : TClosure 0): res = apply(clos, x); return res + 10
      pClos  = MkUOpNode 4  OpParam 0 (TClosure 0)      1 [] (ArgParamSlot 0 Owned)
      appN   = MkUOpNode 5  OpApply 0 (TInt W64 Signed) 1 [4, 3] ArgNone
      c10    = MkUOpNode 6  OpConst 0 (TInt W64 Signed) 1 [] (ArgConst (CBits W64 Signed 10))
      outAdd = MkUOpNode 7  OpAlu   0 (TInt W64 Signed) 1 [5, 6] (ArgAlu AluAdd)
      retJ   = MkUOpNode 8  OpReturn 0 TUnit            1 [7] ArgNone
      joinN  = MkUOpNode 9  OpJoin  0 TUnit             0 [] (ArgRegion 1)
      -- Arm True (r2): 0-capture lambda r3: \a => a + 1
      pA1    = MkUOpNode 10 OpParam 0 (TInt W64 Signed) 3 [] (ArgParamSlot 0 Owned)
      c1     = MkUOpNode 11 OpConst 0 (TInt W64 Signed) 3 [] (ArgConst (CBits W64 Signed 1))
      incN   = MkUOpNode 12 OpAlu   0 (TInt W64 Signed) 3 [10, 11] (ArgAlu AluAdd)
      retL1  = MkUOpNode 13 OpReturn 0 TUnit            3 [12] ArgNone
      lam1   = MkUOpNode 14 OpLambda 0 (TClosure 0)     2 [] (ArgLambda 0 3)
      jmp1   = MkUOpNode 15 OpJump  0 TUnit             2 [14] (ArgJump 1)
      -- Arm False (r4): 2-capture lambda r5: \a => a * scale + base
      pA2    = MkUOpNode 16 OpParam 0 (TInt W64 Signed) 5 [] (ArgParamSlot 0 Owned)
      pCapB  = MkUOpNode 17 OpParam 0 (TInt W64 Signed) 5 [] (ArgParamSlot 1 Owned)
      pCapS  = MkUOpNode 18 OpParam 0 (TInt W64 Signed) 5 [] (ArgParamSlot 2 Owned)
      mulN   = MkUOpNode 19 OpAlu   0 (TInt W64 Signed) 5 [16, 18] (ArgAlu AluMul)
      addB   = MkUOpNode 20 OpAlu   0 (TInt W64 Signed) 5 [19, 17] (ArgAlu AluAdd)
      retL2  = MkUOpNode 21 OpReturn 0 TUnit            5 [20] ArgNone
      lam2   = MkUOpNode 22 OpLambda 0 (TClosure 0)     4 [1, 2] (ArgLambda 0 5)
      jmp2   = MkUOpNode 23 OpJump  0 TUnit             4 [22] (ArgJump 1)
      swN    = MkUOpNode 24 OpSwitch 0 TUnit            0 [0] (ArgSwitch [(1, 2)] 4)
      r0     = MkRegionNode 0 Nothing  RgnFnBody    [0, 1, 2, 3] [9]  24
      r1     = MkRegionNode 1 (Just 0) RgnJoin      [4]          [5]  8
      r2     = MkRegionNode 2 (Just 0) RgnSwitchArm []           [14] 15
      r3     = MkRegionNode 3 (Just 2) RgnLambda    [10]         []   13
      r4     = MkRegionNode 4 (Just 0) RgnSwitchArm []           [22] 23
      r5     = MkRegionNode 5 (Just 4) RgnLambda    [16, 17, 18] []   21
      fg     = MkFnGraph "choose_and_apply"
                 [ (TBool, Borrow), (TInt W64 Signed, Borrow)
                 , (TInt W64 Signed, Borrow), (TInt W64 Signed, Borrow) ]
                 (TInt W64 Signed) 0
                 [ pFlag, pBase, pScale, pX, pClos, appN, c10, outAdd, retJ, joinN
                 , pA1, c1, incN, retL1, lam1, jmp1
                 , pA2, pCapB, pCapS, mulN, addB, retL2, lam2, jmp2, swN ]
                 [r0, r1, r2, r3, r4, r5]
  in MkUIRModule "choose_and_apply" [] [fg]

-- Fixture 3: Nested curried lambda (deepest-first lifting + TClosure in retTy)
--   curried_add(x: i64, y: i64) -> i64 =
--     let mk = \a => (\b => a + b) in (mk x) y
modNestedLambda : UIRModule
modNestedLambda =
  let pX     = MkUOpNode 0  OpParam 0 (TInt W64 Signed) 0 [] (ArgParamSlot 0 Borrow)
      pY     = MkUOpNode 1  OpParam 0 (TInt W64 Signed) 0 [] (ArgParamSlot 1 Borrow)
      -- Outer lambda r1 (closId 0, 0 captures, takes a : i64, returns TClosure 1)
      pA     = MkUOpNode 2  OpParam 0 (TInt W64 Signed) 1 [] (ArgParamSlot 0 Owned)
      -- Inner lambda r2 (closId 1, captures a, takes b : i64, returns b + a)
      pB     = MkUOpNode 3  OpParam 0 (TInt W64 Signed) 2 [] (ArgParamSlot 0 Owned)
      pCapA  = MkUOpNode 4  OpParam 0 (TInt W64 Signed) 2 [] (ArgParamSlot 1 Owned)
      addAB  = MkUOpNode 5  OpAlu   0 (TInt W64 Signed) 2 [3, 4] (ArgAlu AluAdd)
      retIn  = MkUOpNode 6  OpReturn 0 TUnit            2 [5] ArgNone
      lamIn  = MkUOpNode 7  OpLambda 0 (TClosure 1)     1 [2] (ArgLambda 1 2)
      retOut = MkUOpNode 8  OpReturn 0 TUnit            1 [7] ArgNone
      -- Root r0: mk = lambda(0, r1)[]; f1 = apply(mk, x); r = apply(f1, y); return r
      lamOut = MkUOpNode 9  OpLambda 0 (TClosure 0)     0 [] (ArgLambda 0 1)
      app1   = MkUOpNode 10 OpApply  0 (TClosure 1)     0 [9, 0] ArgNone
      app2   = MkUOpNode 11 OpApply  0 (TInt W64 Signed) 0 [10, 1] ArgNone
      ret0   = MkUOpNode 12 OpReturn 0 TUnit            0 [11] ArgNone
      r0     = MkRegionNode 0 Nothing  RgnFnBody [0, 1] [9, 10, 11] 12
      r1     = MkRegionNode 1 (Just 0) RgnLambda [2]    [7]         8
      r2     = MkRegionNode 2 (Just 1) RgnLambda [3, 4] []          6
      fg     = MkFnGraph "curried_add"
                 [(TInt W64 Signed, Borrow), (TInt W64 Signed, Borrow)]
                 (TInt W64 Signed) 0
                 [pX, pY, pA, pB, pCapA, addAB, retIn, lamIn, retOut, lamOut, app1, app2, ret0]
                 [r0, r1, r2]
  in MkUIRModule "curried_add" [] [fg]

-- Fixture 4: Lambda with one live capture and one dead capture (exercises pruning)
--   dead_cap(live: i64, dead: i64, y: i64) -> i64 =
--     let f = \[live, dead] a => a + live in f(y)
modDeadCapture : UIRModule
modDeadCapture =
  let pLive  = MkUOpNode 0 OpParam 0 (TInt W64 Signed) 0 [] (ArgParamSlot 0 Borrow)
      pDead  = MkUOpNode 1 OpParam 0 (TInt W64 Signed) 0 [] (ArgParamSlot 1 Borrow)
      pY     = MkUOpNode 2 OpParam 0 (TInt W64 Signed) 0 [] (ArgParamSlot 2 Borrow)
      pA     = MkUOpNode 3 OpParam 0 (TInt W64 Signed) 1 [] (ArgParamSlot 0 Owned)
      pCapL  = MkUOpNode 4 OpParam 0 (TInt W64 Signed) 1 [] (ArgParamSlot 1 Owned)
      pCapD  = MkUOpNode 5 OpParam 0 (TInt W64 Signed) 1 [] (ArgParamSlot 2 Owned)
      addN   = MkUOpNode 6 OpAlu   0 (TInt W64 Signed) 1 [3, 4] (ArgAlu AluAdd)
      ret1   = MkUOpNode 7 OpReturn 0 TUnit            1 [6] ArgNone
      lam    = MkUOpNode 8 OpLambda 0 (TClosure 0)     0 [0, 1] (ArgLambda 0 1)
      app    = MkUOpNode 9 OpApply  0 (TInt W64 Signed) 0 [8, 2] ArgNone
      ret0   = MkUOpNode 10 OpReturn 0 TUnit           0 [9] ArgNone
      r0     = MkRegionNode 0 Nothing  RgnFnBody [0, 1, 2] [8, 9] 10
      r1     = MkRegionNode 1 (Just 0) RgnLambda [3, 4, 5] []     7
      fg     = MkFnGraph "dead_cap"
                 [(TInt W64 Signed, Borrow), (TInt W64 Signed, Borrow), (TInt W64 Signed, Borrow)]
                 (TInt W64 Signed) 0
                 [pLive, pDead, pY, pA, pCapL, pCapD, addN, ret1, lam, app, ret0]
                 [r0, r1]
  in MkUIRModule "dead_cap" [] [fg]

-- Fixture 5: Uninhabited TClosure 9 appearing only in fn signature & sum field
modUninhabitedClosure : UIRModule
modUninhabitedClosure =
  let p0   = MkUOpNode 0 OpParam 0 (TClosure 9) 0 [] (ArgParamSlot 0 Borrow)
      cU   = MkUOpNode 1 OpConst 0 TUnit        0 [] (ArgConst CUnit)
      ret0 = MkUOpNode 2 OpReturn 0 TUnit       0 [1] ArgNone
      r0   = MkRegionNode 0 Nothing RgnFnBody [0] [] 2
      fg   = MkFnGraph "ignore_clos" [(TClosure 9, Borrow)] TUnit 0 [p0, cU, ret0] [r0]
  in MkUIRModule "ignore_clos" [(0, [[TClosure 9]])] [fg]

lookupEntry : UIRModule -> Maybe FnGraph
lookupEntry m = go m.fns
  where
    go : List FnGraph -> Maybe FnGraph
    go [] = Nothing
    go (f :: fs) = if f.fnName == m.entryName then Just f else go fs

evalEntryI64 : UIRModule -> List Val -> Either String Integer
evalEntryI64 m args =
  case lookupEntry m of
    Nothing => Left ("missing entry @" ++ m.entryName)
    Just fg =>
      case runFn 256 m.fns fg args emptyHeap of
        OutReturned (VBits W64 Signed raw) _ => Right (toSigned W64 raw)
        OutReturned v _ => Left ("unexpected return val: " ++ show v)
        OutCrashed c _ _ => Left ("crashed: " ++ show c)
        OutExited c _ => Left ("exited: " ++ show c)
        OutFault f _ => Left ("fault: " ++ show f)

findFnByName : String -> List FnGraph -> Maybe FnGraph
findFnByName _ [] = Nothing
findFnByName nm (f :: fs) = if f.fnName == nm then Just f else findFnByName nm fs

-- Layout verification helpers

checkRuntimeSlotInvariants : CtorLayout -> Bool
checkRuntimeSlotInvariants cl =
  let tb = ctorTotalBytes cl
      fs = ctorFields cl
  in mod8Zero tb && (ctorIsAtom cl || walk 8 False fs tb)
  where
    mod8Zero : Nat -> Bool
    mod8Zero n = alignUp n A8 == n

    walk : Nat -> Bool -> List FieldSlot -> Nat -> Bool
    walk cur _ [] endB = cur <= endB
    walk cur seenScalar (s :: rest) endB =
      let alignOk = alignUp s.byteOffset s.align == s.byteOffset
          orderOk = cur <= s.byteOffset
          dmpOk   = not (seenScalar && s.isDmpPtr)
          seen'   = seenScalar || not s.isDmpPtr
      in alignOk && orderOk && dmpOk && walk (s.byteOffset + s.byteSize) seen' rest endB

checkAllLogicalFound : Nat -> CtorLayout -> Bool
checkAllLogicalFound Z     _  = True
checkAllLogicalFound (S k) cl =
  case findLogicalField k cl of
    Just _  => checkAllLogicalFound k cl
    Nothing => False

-- Generate all permutations of a small list (small-scope exhaustive property search)
insertEverywhere : a -> List a -> List (List a)
insertEverywhere x []        = [[x]]
insertEverywhere x (y :: ys) = (x :: y :: ys) :: map (y ::) (insertEverywhere x ys)

permsOf : List a -> List (List a)
permsOf []        = [[]]
permsOf (x :: xs) = concatMap (insertEverywhere x) (permsOf xs)

checkPermInvariant : List Ty -> Bool
checkPermInvariant fields =
  let info = computeSumLayout 99 [fields]
  in case findCtor 0 info of
       Nothing => False
       Just cl =>
            ctorTotalBytes cl == 40
         && ctorPtrFieldCount cl == 2
         && map (.byteOffset) (ctorFields cl) == [8, 16, 24, 32]
         && checkRuntimeSlotInvariants cl
         && checkLogicalTypes 0 fields cl
  where
    checkLogicalTypes : Nat -> List Ty -> CtorLayout -> Bool
    checkLogicalTypes _ [] _ = True
    checkLogicalTypes i (t :: ts) cl =
      case findLogicalField i cl of
        Just s  => s.ty == t && checkLogicalTypes (S i) ts cl
        Nothing => False

-- Complete pass test suite

public export
runPassSuite : Either String (List String)
runPassSuite = do
  -- 1. Defunc: Single capturing lambda + tail-call promotion + differential eval
  _ <- assertOk "pre-defunc single lambda verify" (verifyModule PhPreDefunc modSingleLambda)
  let (out1, st1) = defunctionalizeModuleWithStats modSingleLambda
  r1 <- assertEq "defunc single lambda stats" (MkDefuncStats 1 1 1 1) st1
  _ <- assertOk "post-defunc single lambda verify" (verifyModule PhPostDefunc out1)
  r2 <- assertEq "post-defunc single lambda closure-free" True (isClosureFree out1)
  v1Pre  <- evalEntryI64 modSingleLambda [VBits W64 Signed 19, VBits W64 Signed 23]
  v1Post <- evalEntryI64 out1 [VBits W64 Signed 19, VBits W64 Signed 23]
  r3 <- assertEq "defunc single lambda differential eval == 42" (42, 42) (v1Pre, v1Post)
  r4 <- case findFnByName "lambda_capture" out1.fns of
          Nothing => Left "missing lambda_capture"
          Just fg => assertEq "tail-position Apply promoted to OpTailCall" True (any (\nd => nd.op == OpTailCall) fg.nodes)

  -- 2. Defunc: Multi-lambda (0-capture CAtom + 2-capture OpCon) + Tag/Switch dispatcher + Layout composition
  _ <- assertOk "pre-defunc multi lambda verify" (verifyModule PhPreDefunc modMultiLambda)
  let (out2, st2) = defunctionalizeModuleWithStats modMultiLambda
  r5 <- assertEq "defunc multi lambda stats" (MkDefuncStats 2 1 1 1) st2
  _ <- assertOk "post-defunc multi lambda verify" (verifyModule PhPostDefunc out2)
  r6 <- assertEq "post-defunc multi lambda closure-free" True (isClosureFree out2)
  v2TPre  <- evalEntryI64 modMultiLambda [VBool True,  VBits W64 Signed 100, VBits W64 Signed 3, VBits W64 Signed 7]
  v2TPost <- evalEntryI64 out2           [VBool True,  VBits W64 Signed 100, VBits W64 Signed 3, VBits W64 Signed 7]
  r7 <- assertEq "defunc multi lambda (0-cap arm) differential == 18" (18, 18) (v2TPre, v2TPost)
  v2FPre  <- evalEntryI64 modMultiLambda [VBool False, VBits W64 Signed 100, VBits W64 Signed 3, VBits W64 Signed 7]
  v2FPost <- evalEntryI64 out2           [VBool False, VBits W64 Signed 100, VBits W64 Signed 3, VBits W64 Signed 7]
  r8 <- assertEq "defunc multi lambda (2-cap arm) differential == 131" (131, 131) (v2FPre, v2FPost)
  r9 <- case findFnByName "__idris_apply_clos_0" out2.fns of
          Nothing => Left "missing __idris_apply_clos_0"
          Just disp =>
            let hasTag    = any (\nd => nd.op == OpTag) disp.nodes
                hasSwitch = any (\nd => nd.op == OpSwitch) disp.nodes
                fieldCnt  = length (filter (\nd => nd.op == OpField) disp.nodes)
            in assertEq "dispatcher has OpTag + OpSwitch + 2 OpFields" (True, True, 2) (hasTag, hasSwitch, fieldCnt)
  r10 <- case findFnByName "choose_and_apply" out2.fns of
           Nothing => Left "missing choose_and_apply"
           Just entryFg =>
             let hasCAtom = any (\nd => case (nd.op, nd.arg) of (OpConst, ArgConst (CAtom _ 0)) => True; _ => False) entryFg.nodes
                 hasCon   = any (\nd => case (nd.op, nd.arg) of (OpCon, ArgCon _ 1 0) => True; _ => False) entryFg.nodes
             in assertEq "0-cap lambda -> CAtom, 2-cap lambda -> OpCon" (True, True) (hasCAtom, hasCon)
  let closLayouts = computeLayouts out2 targetAppleM6
  r11 <- case findSum 0 closLayouts of
           Nothing => Left "missing closure sum#0 layout"
           Just sl => assertEq "0-cap + 2-cap closure sum gets SLPtrNiche(1, 0, 1) & 24B max cell"
                        (SLPtrNiche 1 0 1, 24) (sl.repr, sl.maxCellBytes)

  -- 3. Defunc: Nested curried lambdas (deepest-first lifting + TClosure in retTy)
  _ <- assertOk "pre-defunc nested lambda verify" (verifyModule PhPreDefunc modNestedLambda)
  let (out3, st3) = defunctionalizeModuleWithStats modNestedLambda
  r12 <- assertEq "defunc nested lambda stats" (MkDefuncStats 2 2 2 2) st3
  _ <- assertOk "post-defunc nested lambda verify" (verifyModule PhPostDefunc out3)
  r13 <- assertEq "post-defunc nested lambda closure-free" True (isClosureFree out3)
  v3Pre  <- evalEntryI64 modNestedLambda [VBits W64 Signed 17, VBits W64 Signed 25]
  v3Post <- evalEntryI64 out3            [VBits W64 Signed 17, VBits W64 Signed 25]
  r14 <- assertEq "defunc nested curried lambda differential == 42" (42, 42) (v3Pre, v3Post)

  -- 4. Defunc: Dead capture pruning shrinks closure env from 2 fields to 1 field
  _ <- assertOk "pre-defunc dead capture verify" (verifyModule PhPreDefunc modDeadCapture)
  let (out4, _) = defunctionalizeModuleWithStats modDeadCapture
  _ <- assertOk "post-defunc dead capture verify" (verifyModule PhPostDefunc out4)
  r15 <- assertEq "dead capture pruned to 1-field closure sum" [(0, [[TInt W64 Signed]])] out4.sums
  v4Pre  <- evalEntryI64 modDeadCapture [VBits W64 Signed 30, VBits W64 Signed 999, VBits W64 Signed 12]
  v4Post <- evalEntryI64 out4           [VBits W64 Signed 30, VBits W64 Signed 999, VBits W64 Signed 12]
  r16 <- assertEq "defunc dead capture differential == 42" (42, 42) (v4Pre, v4Post)

  -- 5. Defunc: Uninhabited TClosure in signatures/sums eliminated cleanly
  let (out5, st5) = defunctionalizeModuleWithStats modUninhabitedClosure
  _ <- assertOk "post-defunc uninhabited closure verify" (verifyModule PhPostDefunc out5)
  r17 <- assertEq "uninhabited TClosure eliminated & empty sum created" (True, 1) (isClosureFree out5, st5.sumsCreated)

  -- 6. Layout: Pure-atom enums (Bool, Ordering), ZeroWord (Void, Unit), Niched sums (Maybe, FileError),
  --    Mixed DMP/scalar ctors (`Cons (i64, TStr, u8, TSum)` and descending-alignment packing), Tagged (`Either`)
  let layoutMod = MkUIRModule "layout_test"
        [ (0, [])                                                              -- Void
        , (1, [[]])                                                            -- Unit
        , (2, [[], []])                                                        -- Bool (2 atoms)
        , (3, [[], [], []])                                                    -- Ordering (3 atoms)
        , (4, [[], [TInt W64 Signed]])                                         -- Maybe i64
        , (5, [[TInt W64 Signed], [], [], [], [], []])                         -- FileError (1 payload + 5 atoms)
        , (6, [[TInt W64 Signed, TStr, TInt W8 Unsigned, TSum 4]])             -- Cons (i64, TStr, u8, TSum)
        , (7, [[TInt W8 Unsigned, TStr, TInt W16 Signed, TInt W64 Signed, TSum 4, TF32]]) -- Descending scalar packing
        , (8, [[TInt W64 Signed], [TStr]])                                     -- Either i64 Str (Tagged)
        ] []
  let lt = computeLayouts layoutMod targetAppleM6

  r18 <- case (findSum 0 lt, findSum 1 lt) of
           (Just sv, Just su) =>
             assertEq "Void & Unit are ZeroWord with 0B maxCellBytes"
               (ZeroWord, 0, ZeroWord, 0)
               (sumKind sv, sv.maxCellBytes, sumKind su, su.maxCellBytes)
           _ => Left "missing Void/Unit layout"

  r19 <- case (findSum 2 lt, findSum 3 lt) of
           (Just sb, Just so) =>
             assertEq "Bool & Ordering are SLPureEnum Niched with 0B maxCellBytes"
               (Niched, SLPureEnum 2, 0, Niched, SLPureEnum 3, 0)
               (sumKind sb, sb.repr, sb.maxCellBytes, sumKind so, so.repr, so.maxCellBytes)
           _ => Left "missing Bool/Ordering layout"

  r20 <- case findSum 4 lt of
           Just sm =>
             case (findCtor 0 sm, findCtor 1 sm) of
               (Just cNoth, Just cJust) =>
                 assertEq "Maybe is SLPtrNiche(1,0,1): Nothing=0B, Just=16B, max=16B"
                   (Niched, SLPtrNiche 1 0 1, 0, 16, 16)
                   (sumKind sm, sm.repr, ctorTotalBytes cNoth, ctorTotalBytes cJust, sm.maxCellBytes)
               _ => Left "missing Maybe ctors"
           Nothing => Left "missing Maybe layout"

  r21 <- case findSum 5 lt of
           Just sfe =>
             case (findCtor 0 sfe, findCtor 5 sfe) of
               (Just cGen, Just cEx) =>
                 assertEq "FileError is SLPtrNiche(0,0,5): payload=16B, atoms=0B, max=16B"
                   (Niched, SLPtrNiche 0 0 5, 16, 0, 16)
                   (sumKind sfe, sfe.repr, ctorTotalBytes cGen, ctorTotalBytes cEx, sfe.maxCellBytes)
               _ => Left "missing FileError ctors"
           Nothing => Left "missing FileError layout"

  r22 <- case findSum 6 lt of
           Just sc =>
             case findCtor 0 sc of
               Just cl =>
                 let slotSummary = map (\s => (s.logicalIdx, s.byteOffset, s.byteSize, s.isDmpPtr)) (ctorFields cl)
                 in assertEq "Cons (i64, TStr, u8, TSum): managed-first offsets [8,16,24,32], total=40B"
                      (Single, 2, 40, A8, [(1, 8, 8, True), (3, 16, 8, True), (0, 24, 8, False), (2, 32, 1, False)])
                      (sumKind sc, ctorPtrFieldCount cl, ctorTotalBytes cl, ctorAlign cl, slotSummary)
               Nothing => Left "missing Cons ctor"
           Nothing => Left "missing Cons layout"

  r23 <- case findSum 7 lt of
           Just sp =>
             case findCtor 0 sp of
               Just cl =>
                 let slotSummary = map (\s => (s.logicalIdx, s.byteOffset, s.byteSize, s.isDmpPtr)) (ctorFields cl)
                 in assertEq "Mixed descending-alignment packing eliminates internal padding (40B)"
                      (2, 40, [(1, 8, 8, True), (4, 16, 8, True), (3, 24, 8, False), (5, 32, 4, False), (2, 36, 2, False), (0, 38, 1, False)])
                      (ctorPtrFieldCount cl, ctorTotalBytes cl, slotSummary)
               Nothing => Left "missing packed ctor"
           Nothing => Left "missing packed layout"

  r24 <- case findSum 8 lt of
           Just se => assertEq "Either i64 Str is Tagged W8, 16B" (Tagged, SLTagged W8, 16) (sumKind se, se.repr, se.maxCellBytes)
           Nothing => Left "missing Either layout"

  -- 7. Runtime verification of slot invariants, wire round-trip, and 24-permutation search
  let allCtors = concatMap (.ctors) lt.sums
  r25 <- assertEq "all layout ctors satisfy aligned8 + non-overlap + DMP ptr-first"
           True (all checkRuntimeSlotInvariants allCtors)
  r26 <- case (findSum 6 lt >>= findCtor 0, findSum 7 lt >>= findCtor 0) of
           (Just c6, Just c7) =>
             assertEq "every logical field index remains addressable"
               (True, True) (checkAllLogicalFound 4 c6, checkAllLogicalFound 6 c7)
           _ => Left "missing mixed ctors"
  out2Wire <- assertOk "decode defunc multi-lambda UIRM wire" (decodeModule (encodeModule out2))
  r27 <- assertEq "defunc multi-lambda binary UIRM wire round-trip exact" True (out2 == out2Wire)
  let allPerms = permsOf [TInt W64 Signed, TStr, TInt W8 Unsigned, TSum 4]
  r28 <- assertEq "all 24 permutations of (i64, TStr, u8, TSum) pack identically to 40B [8,16,24,32]"
           (24, True) (length allPerms, all checkPermInvariant allPerms)

  optLines    <- runOptAndMemorySuite
  inlineLines <- runInlineAndStrWriterSuite
  pipeLines   <- runTailAndPipelineSuite

  Right ([ r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17
         , r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28 ]
         ++ optLines ++ inlineLines ++ pipeLines)

readUirmBytes : String -> IO (Either String (List Bits8))
readUirmBytes path = do
  Right fh <- openFile path Read
    | Left err => pure (Left ("failed opening " ++ path ++ ": " ++ show err))
  Right sz <- fileSize fh
    | Left err => do closeFile fh; pure (Left ("failed sizing " ++ path ++ ": " ++ show err))
  let cap = if sz > 0 then sz else 0
  if cap == 0
    then do closeFile fh; pure (Right [])
    else do
      Just buf <- newBuffer cap
        | Nothing => do closeFile fh; pure (Left ("failed allocating " ++ show cap ++ "-byte read buffer"))
      res <- readBufferData fh buf 0 cap
      closeFile fh
      case res of
        Left err  => pure (Left ("failed reading " ++ path ++ ": " ++ show err))
        Right got => do
          let n : Nat = if got > 0 then cast got else 0
          bs <- drainBuf buf n []
          pure (Right bs)
  where
    drainBuf : Buffer -> Nat -> List Bits8 -> IO (List Bits8)
    drainBuf _ Z acc = pure acc
    drainBuf buf (S k) acc = do
      b <- getBits8 buf (cast k)
      drainBuf buf k (b :: acc)

writeUirmBytes : String -> List Bits8 -> IO (Either String ())
writeUirmBytes path bytes = do
  let len = cast {to = Int} (length bytes)
  Just buf <- newBuffer len
    | Nothing => pure (Left ("failed to allocate " ++ show len ++ "-byte buffer"))
  fillBuf buf 0 bytes
  Right () <- writeBufferToFile path buf len
    | Left (ferr, _) => pure (Left ("failed writing " ++ path ++ ": " ++ show ferr))
  pure (Right ())
  where
    fillBuf : Buffer -> Int -> List Bits8 -> IO ()
    fillBuf _ _ []            = pure ()
    fillBuf buf idx (b :: bs) = setBits8 buf idx b >> fillBuf buf (idx + 1) bs

runOptUirmCli : String -> String -> IO ()
runOptUirmCli inPath outPath = do
  Right inBytes <- readUirmBytes inPath
    | Left ioErr => putStrLn ("FAIL: " ++ ioErr) >> exitFailure
  case decodeModule inBytes of
    Left decErr => putStrLn ("FAIL: decode failed on " ++ inPath ++ ": " ++ decErr) >> exitFailure
    Right mod0  =>
      case Pipe.compileMiddleEndToUirm targetAppleM6 mod0 of
        Left (Pipe.ErrRefusal ref) => ignore (fPutStrLn stderr (show ref)) >> exitWith (ExitFailure 3)
        Left pipeErr               => putStrLn ("FAIL: " ++ show pipeErr) >> exitFailure
        Right (outBytes, res) => do
          Right () <- writeUirmBytes outPath outBytes
            | Left ioErr => putStrLn ("FAIL: " ++ ioErr) >> exitFailure
          putStrLn ("OPT " ++ inPath ++ " (" ++ show (length inBytes) ++ "B -> "
                    ++ show (length outBytes) ++ "B, "
                    ++ show (length mod0.fns) ++ "->" ++ show (length res.postTail.mod.fns) ++ " fns) | "
                    ++ show res.stats)

export
main : IO ()
main = do
  args <- getArgs
  case args of
    [_, "--emit-demo-uirm", outPath] => do
      res <- emitDemoUirm outPath
      case res of
        Left err => do
          putStrLn ("FAIL: " ++ err)
          exitFailure
        Right msg => putStrLn msg
    [_, "--opt-uirm", inPath, outPath] => runOptUirmCli inPath outPath
    _ => do
      putStrLn "=== idris-llvm Pure Idris 2 Pass Verification (Full Middle-End Pipeline) ==="
      case runPassSuite of
        Left err => do
          putStrLn err
          putStrLn "FAILED"
          exitFailure
        Right linesOut => do
          traverse_ putStrLn linesOut
          putStrLn ("ALL " ++ show (length linesOut) ++ " PASS CHECKS SUCCEEDED.")
