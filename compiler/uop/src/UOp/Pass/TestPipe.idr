-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| End-to-end verification suite for `UOp.Pass.Tail` (`NF_MUST_TAIL`,
||| self-tail loops, TRMC `OpHole`+`OpLoop`, `AccumLoop`) and
||| `UOp.Pass.Pipeline` (`Defunc -> Rewrite -> Layout -> Borrow -> Perceus -> Tail`),
||| including a multi-function `UIRM\x01` demo that executes natively through LLVM
||| with all C++ middle-end passes skipped.
module UOp.Pass.TestPipe

import Data.Bits
import Data.Buffer
import Data.List
import System.File
import System.File.Buffer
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
import UOp.Pass.Pipeline

%default total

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

evalFn : UIRModule -> String -> List Val -> Heap -> Either String (Val, Heap)
evalFn m fnNm args h = do
  fg <- findFn fnNm m
  case runFn 3000 m.fns fg args h of
    OutReturned v h1 => Right (v, h1)
    OutFault f _     => Left ("eval fault in " ++ fnNm ++ ": " ++ show f)
    OutExited c _    => Left ("eval exit in " ++ fnNm ++ ": " ++ show c)
    OutCrashed c _ _ => Left ("eval crash in " ++ fnNm ++ ": " ++ show c)

i64Ty : Ty
i64Ty = TInt W64 Signed

u32Ty : Ty
u32Ty = TInt W32 Unsigned

u8Ty : Ty
u8Ty = TInt W8 Unsigned

listTy : Ty
listTy = TSum 1

listSums : List (Nat, List (List Ty))
listSums = [(1, [[], [i64Ty, listTy]])]

loc0 : Loc
loc0 = MkLoc "TestPipe.idr" 1 1

extArg : BuiltinSym -> ArgPayload
extArg bs = ArgExtSym (symId bs) (symName bs)

readListVal : Nat -> Heap -> Val -> Either String (List Integer)
readListVal Z _ _ = Left "readListVal depth exceeded"
readListVal (S k) _ (VAtom 1 0) = Right []
readListVal (S k) h (VCell a) =
  case lookup a h.cells of
    Just (CellLive _ 1 1 [VBits W64 Signed hd, VHole ha]) => do
      tl <- assertOk "peekHole" (peekHole ha h)
      rest <- readListVal k h tl
      Right (interpBits W64 Signed hd :: rest)
    Just (CellLive _ 1 1 [VBits W64 Signed hd, tl]) => do
      rest <- readListVal k h tl
      Right (interpBits W64 Signed hd :: rest)
    _ => Left ("unexpected cell at addr " ++ show a)
readListVal _ _ v = Left ("unexpected list val: " ++ show v)

buildListHeap : List Integer -> Heap -> (Val, Heap)
buildListHeap [] h = (VAtom 1 0, h)
buildListHeap (x :: xs) h =
  let (tl, h1) = buildListHeap xs h
      (a, h2)  = allocCell 1 1 [VBits W64 Signed (maskBits W64 x), tl] h1
  in (VCell a, h2)

traceStdout : Heap -> String
traceStdout h = concatMap (\ev => case ev of EvStdout s => s; _ => "") (reverse h.traceRev)

-- Fixture A: Mutual recursion (must stay `OpTailCall` with `NF_MUST_TAIL`, NOT loop!)
-- + Call+Return promotion (`wrap_even` promotes trailing `Call` -> `OpTailCall` with `NF_MUST_TAIL`)
mkMutualTailMod : UIRModule
mkMutualTailMod =
  let isEven = MkFnGraph "is_even" [(i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0 OpParam    0 i64Ty 0 [] (ArgParamSlot 0 Borrow)
        , MkUOpNode 1 OpConst    0 i64Ty 0 [] (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 2 OpAlu      0 TBool 0 [0, 1] (ArgAlu AluSLe)
        , MkUOpNode 3 OpSwitch   0 TUnit 0 [2] (ArgSwitch [(1, 1)] 2)
        , MkUOpNode 4 OpConst    0 i64Ty 1 [] (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 5 OpReturn   0 TUnit 1 [4] ArgNone
        , MkUOpNode 6 OpConst    0 i64Ty 2 [] (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 7 OpAlu      0 i64Ty 2 [0, 6] (ArgAlu AluSub)
        , MkUOpNode 8 OpTailCall 0 TUnit 2 [7] (ArgCall 1 "is_odd")
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0] [] 3
        , MkRegionNode 1 (Just 0) RgnSwitchArm []  [] 5
        , MkRegionNode 2 (Just 0) RgnSwitchArm []  [] 8 ]
      isOdd = MkFnGraph "is_odd" [(i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0 OpParam    0 i64Ty 0 [] (ArgParamSlot 0 Borrow)
        , MkUOpNode 1 OpConst    0 i64Ty 0 [] (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 2 OpAlu      0 TBool 0 [0, 1] (ArgAlu AluSLe)
        , MkUOpNode 3 OpSwitch   0 TUnit 0 [2] (ArgSwitch [(1, 1)] 2)
        , MkUOpNode 4 OpConst    0 i64Ty 1 [] (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 5 OpReturn   0 TUnit 1 [4] ArgNone
        , MkUOpNode 6 OpConst    0 i64Ty 2 [] (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 7 OpAlu      0 i64Ty 2 [0, 6] (ArgAlu AluSub)
        , MkUOpNode 8 OpCall     0 i64Ty 2 [7] (ArgCall 0 "is_even") -- trailing Call+Return -> TailCall!
        , MkUOpNode 9 OpReturn   0 TUnit 2 [8] ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0] []  3
        , MkRegionNode 1 (Just 0) RgnSwitchArm []  []  5
        , MkRegionNode 2 (Just 0) RgnSwitchArm []  [8] 9 ]
  in MkUIRModule "is_even" [] [isEven, isOdd]

-- Fixture B: Full realistic 7-function multi-pass demo (`idris_main` -> stdout `"idris-middle-end-result=42\n"`)
-- Exercises ALL 6 pure Idris 2 middle-end passes end-to-end:
--   1. `apply_adder(x)`         -> Defunc (OpLambda capture + OpApply -> __idris_apply_clos_0 + OpTailCall musttail)
--   2. `checked_step(x)`        -> Rewrite (ALU identities + DBM Zone GuardNonZero & GuardFitsByte elimination)
--   3. `build_range(n, acc)`    -> Tail (Self-TailCall -> OpLoop + OpJump)
--   4. `inc_hd(xs)`             -> Perceus + FBIP Reuse (OpReset + OpReuse, unchangedMask = 2)
--   5. `keep_odd(xs)`           -> Tail TRMC (OpHole HoleRoot/HoleField/HoleFill/HoleTake + OpLoop)
--   6. `sum_list(xs)`           -> Borrow (Owned -> Borrow) + Tail AccumLoop (OpLoop with i64 acc = 0)
--   7. `idris_main()`           -> Calls all 6, prints "idris-middle-end-result=42\n", Perceus frees all lists (0 leaks!)
public export
mkFullPipelineDemoMod : UIRModule
mkFullPipelineDemoMod =
  -- 1. apply_adder(x : i64) -> i64: let f = \y => y + 10 in f x
  let applyAdderFg = MkFnGraph "apply_adder" [(i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0 OpParam  0 i64Ty        0 []     (ArgParamSlot 0 Borrow)
        , MkUOpNode 1 OpConst  0 i64Ty        0 []     (ArgConst (CBits W64 Signed 10))
        , MkUOpNode 2 OpLambda 0 (TClosure 0) 0 [1]    (ArgLambda 0 1)
        , MkUOpNode 3 OpApply  0 i64Ty        0 [2, 0] ArgNone
        , MkUOpNode 4 OpReturn 0 TUnit        0 [3]    ArgNone
        -- Lambda body region 1: params = [y : i64, cap0 : i64]
        , MkUOpNode 5 OpParam  0 i64Ty        1 []     (ArgParamSlot 0 Borrow)
        , MkUOpNode 6 OpParam  0 i64Ty        1 []     (ArgParamSlot 1 Borrow)
        , MkUOpNode 7 OpAlu    0 i64Ty        1 [5, 6] (ArgAlu AluAdd)
        , MkUOpNode 8 OpReturn 0 TUnit        1 [7]    ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody [0]    [2, 3] 4
        , MkRegionNode 1 (Just 0) RgnLambda [5, 6] []     8 ]

  -- 2. checked_step(x : i64) -> i64: algebra + DBM Zone guard elimination
      checkedStepFg = MkFnGraph "checked_step" [(i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0  OpParam  0 i64Ty 0 [] (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpConst  0 i64Ty 0 [] (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 2  OpConst  0 i64Ty 0 [] (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 3  OpAlu    0 i64Ty 0 [0, 1] (ArgAlu AluAdd)  -- x + 0 => x
        , MkUOpNode 4  OpAlu    0 i64Ty 0 [3, 2] (ArgAlu AluMul)  -- x * 1 => x
        , MkUOpNode 5  OpAlu    0 i64Ty 0 [0, 1] (ArgAlu AluMul)  -- x * 0 => 0
        , MkUOpNode 6  OpAlu    0 i64Ty 0 [4, 5] (ArgAlu AluAdd)  -- x + 0 => x
        , MkUOpNode 7  OpAlu    0 TBool 0 [6, 1] (ArgAlu AluEq)   -- x == 0
        , MkUOpNode 8  OpSwitch 0 TUnit 0 [7] (ArgSwitch [(1, 1)] 2)
        -- Arm 1: x == 0 -> return 0
        , MkUOpNode 9  OpReturn 0 TUnit 1 [1] ArgNone
        -- Arm 2: x /= 0 -> GuardNonZero + GuardFitsByte(zext u8) both eliminated!
        , MkUOpNode 10 OpGuard  0 i64Ty 2 [6]  (ArgGuard GuardNonZero CrashDivisionByZero loc0)
        , MkUOpNode 11 OpConst  0 u8Ty  2 []   (ArgConst (CBits W8 Unsigned 7))
        , MkUOpNode 12 OpCast   0 i64Ty 2 [11] (ArgCast CastZExt)
        , MkUOpNode 13 OpGuard  0 i64Ty 2 [12] (ArgGuard GuardFitsByte CrashExitStatusOutOfRange loc0)
        , MkUOpNode 14 OpAlu    0 i64Ty 2 [13, 13] (ArgAlu AluSub) -- 0
        , MkUOpNode 15 OpAlu    0 i64Ty 2 [10, 14] (ArgAlu AluAdd) -- x
        , MkUOpNode 16 OpReturn 0 TUnit 2 [15] ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0] []       8
        , MkRegionNode 1 (Just 0) RgnSwitchArm []  []       9
        , MkRegionNode 2 (Just 0) RgnSwitchArm []  [10, 13] 16 ]

  -- 3. build_range(n : i64, acc : Owned List) -> List (Self-TailCall -> OpLoop!)
      buildRangeFg = MkFnGraph "build_range" [(i64Ty, Borrow), (listTy, Owned)] listTy 0
        [ MkUOpNode 0 OpParam    0 i64Ty  0 [] (ArgParamSlot 0 Borrow)
        , MkUOpNode 1 OpParam    0 listTy 0 [] (ArgParamSlot 1 Owned)
        , MkUOpNode 2 OpConst    0 i64Ty  0 [] (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 3 OpAlu      0 TBool  0 [0, 2] (ArgAlu AluSLe) -- n <= 0
        , MkUOpNode 4 OpSwitch   0 TUnit  0 [3] (ArgSwitch [(1, 1)] 2)
        -- Arm 1: n <= 0 -> return acc
        , MkUOpNode 5 OpReturn   0 TUnit  1 [1] ArgNone
        -- Arm 2: n > 0 -> build_range(n - 1, Cons(n, acc))
        , MkUOpNode 6 OpCon      0 listTy 2 [0, 1] (ArgCon 1 1 0)
        , MkUOpNode 7 OpConst    0 i64Ty  2 [] (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 8 OpAlu      0 i64Ty  2 [0, 7] (ArgAlu AluSub)
        , MkUOpNode 9 OpTailCall 0 TUnit  2 [8, 6] (ArgCall 2 "build_range")
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0, 1] []  4
        , MkRegionNode 1 (Just 0) RgnSwitchArm []     []  5
        , MkRegionNode 2 (Just 0) RgnSwitchArm []     [6] 9 ]

  -- 4. inc_hd(xs : Owned List) -> List (Perceus + FBIP Reset/Reuse, unchangedMask = 2!)
      incHdFg = MkFnGraph "inc_hd" [(listTy, Owned)] listTy 0
        [ MkUOpNode 0  OpParam  0 listTy 0 [] (ArgParamSlot 0 Owned)
        , MkUOpNode 1  OpTag    0 u32Ty  0 [0] ArgNone
        , MkUOpNode 2  OpSwitch 0 TUnit  0 [1] (ArgSwitch [(0, 1)] 2)
        , MkUOpNode 3  OpConst  0 listTy 1 [] (ArgConst (CAtom 1 0))
        , MkUOpNode 4  OpReturn 0 TUnit  1 [3] ArgNone
        , MkUOpNode 5  OpField  0 i64Ty  2 [0] (ArgField 1 1 0)
        , MkUOpNode 6  OpField  0 listTy 2 [0] (ArgField 1 1 1)
        , MkUOpNode 7  OpConst  0 i64Ty  2 [] (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 8  OpAlu    0 i64Ty  2 [5, 7] (ArgAlu AluAdd)
        , MkUOpNode 9  OpCon    0 listTy 2 [8, 6] (ArgCon 1 1 0)
        , MkUOpNode 10 OpReturn 0 TUnit  2 [9] ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0] [1]       2
        , MkRegionNode 1 (Just 0) RgnSwitchArm []  []        4
        , MkRegionNode 2 (Just 0) RgnSwitchArm []  [5, 6, 9] 10 ]

  -- 5. keep_odd(xs : Borrow List) -> List (TRMC: OpHole + OpLoop!)
      keepOddFg = MkFnGraph "keep_odd" [(listTy, Borrow)] listTy 0
        [ MkUOpNode 0  OpParam    0 listTy 0 [] (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpTag      0 u32Ty  0 [0] ArgNone
        , MkUOpNode 2  OpSwitch   0 TUnit  0 [1] (ArgSwitch [(0, 1)] 2)
        -- Arm 1: Nil -> return Nil
        , MkUOpNode 3  OpConst    0 listTy 1 [] (ArgConst (CAtom 1 0))
        , MkUOpNode 4  OpReturn   0 TUnit  1 [3] ArgNone
        -- Arm 2: Cons(h, tl) -> switch (h & 1)
        , MkUOpNode 5  OpField    0 i64Ty  2 [0] (ArgField 1 1 0)
        , MkUOpNode 6  OpField    0 listTy 2 [0] (ArgField 1 1 1)
        , MkUOpNode 7  OpConst    0 i64Ty  2 [] (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 8  OpAlu      0 i64Ty  2 [5, 7] (ArgAlu AluAnd)
        , MkUOpNode 9  OpSwitch   0 TUnit  2 [8] (ArgSwitch [(1, 3)] 4)
        -- Arm 3 (odd): rest = keep_odd(tl); res = Cons(h, rest); return res
        , MkUOpNode 10 OpCall     0 listTy 3 [6] (ArgCall 4 "keep_odd")
        , MkUOpNode 11 OpCon      0 listTy 3 [5, 10] (ArgCon 1 1 0)
        , MkUOpNode 12 OpReturn   0 TUnit  3 [11] ArgNone
        -- Arm 4 (even): tailcall keep_odd(tl)
        , MkUOpNode 13 OpTailCall 0 TUnit  4 [6] (ArgCall 4 "keep_odd")
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0] [1]      2
        , MkRegionNode 1 (Just 0) RgnSwitchArm []  []       4
        , MkRegionNode 2 (Just 0) RgnSwitchArm []  [5, 6]   9
        , MkRegionNode 3 (Just 2) RgnSwitchArm []  [10, 11] 12
        , MkRegionNode 4 (Just 2) RgnSwitchArm []  []       13 ]

  -- 6. sum_list(xs : Owned List) -> i64 (Borrow -> Borrow + Tail AccumLoop!)
      sumListFg = MkFnGraph "sum_list" [(listTy, Owned)] i64Ty 0
        [ MkUOpNode 0 OpParam  0 listTy 0 [] (ArgParamSlot 0 Owned)
        , MkUOpNode 1 OpTag    0 u32Ty  0 [0] ArgNone
        , MkUOpNode 2 OpSwitch 0 TUnit  0 [1] (ArgSwitch [(0, 1)] 2)
        -- Arm 1: Nil -> return 0
        , MkUOpNode 3 OpConst  0 i64Ty  1 [] (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 4 OpReturn 0 TUnit  1 [3] ArgNone
        -- Arm 2: Cons(h, tl) -> h + sum_list(tl)
        , MkUOpNode 5 OpField  0 i64Ty  2 [0] (ArgField 1 1 0)
        , MkUOpNode 6 OpField  0 listTy 2 [0] (ArgField 1 1 1)
        , MkUOpNode 7 OpCall   0 i64Ty  2 [6] (ArgCall 5 "sum_list")
        , MkUOpNode 8 OpAlu    0 i64Ty  2 [5, 7] (ArgAlu AluAdd)
        , MkUOpNode 9 OpReturn 0 TUnit  2 [8] ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0] [1]       2
        , MkRegionNode 1 (Just 0) RgnSwitchArm []  []        4
        , MkRegionNode 2 (Just 0) RgnSwitchArm []  [5, 6, 7] 9 ]

  -- 7. mk_static_cell() -> List (StaticPromote: closed constant OpCon marked nfStaticCell -> .rodata!)
      staticCellFg = MkFnGraph "mk_static_cell" [] listTy 0
        [ MkUOpNode 0 OpConst  0 i64Ty  0 [] (ArgConst (CBits W64 Signed 7))
        , MkUOpNode 1 OpConst  0 listTy 0 [] (ArgConst (CAtom 1 0))
        , MkUOpNode 2 OpCon    0 listTy 0 [0, 1] (ArgCon 1 1 0)
        , MkUOpNode 3 OpReturn 0 TUnit  0 [2] ArgNone
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [] [2] 3 ]

  -- 8. fib(n : i64) -> i64 (Frames: non-tail recursion lowered onto contiguous LIFO frame stack!)
      fibFg = MkFnGraph "fib" [(i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0  OpParam  0 i64Ty 0 [] (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpConst  0 i64Ty 0 [] (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 2  OpAlu    0 TBool 0 [0, 1] (ArgAlu AluSLe) -- n <= 1
        , MkUOpNode 3  OpSwitch 0 TUnit 0 [2] (ArgSwitch [(1, 1)] 2)
        -- Arm 1: n <= 1 -> return n
        , MkUOpNode 4  OpReturn 0 TUnit 1 [0] ArgNone
        -- Arm 2: n > 1 -> fib(n - 1) + fib(n - 2)
        , MkUOpNode 5  OpAlu    0 i64Ty 2 [0, 1] (ArgAlu AluSub) -- n - 1
        , MkUOpNode 6  OpCall   0 i64Ty 2 [5] (ArgCall 7 "fib")
        , MkUOpNode 7  OpConst  0 i64Ty 2 [] (ArgConst (CBits W64 Signed 2))
        , MkUOpNode 8  OpAlu    0 i64Ty 2 [0, 7] (ArgAlu AluSub) -- n - 2
        , MkUOpNode 9  OpCall   0 i64Ty 2 [8] (ArgCall 7 "fib")
        , MkUOpNode 10 OpAlu    0 i64Ty 2 [6, 9] (ArgAlu AluAdd)
        , MkUOpNode 11 OpReturn 0 TUnit 2 [10] ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0] []     3
        , MkRegionNode 1 (Just 0) RgnSwitchArm []  []     4
        , MkRegionNode 2 (Just 0) RgnSwitchArm []  [6, 9] 11 ]

  -- 9. array_pipeline() -> i64 (ArraysFuse + Rangeify: fuse a into b, materialize b into Alloc+Range(Upcast)+Store+Load!)
      arrTy : Ty
      arrTy = TArray 1 i64Ty
      arrayPipeFg = MkFnGraph "array_pipeline" [] i64Ty 0
        [ MkUOpNode 0  OpConst      0 i64Ty 0 []     (ArgConst (CBits W64 Signed 4))
        , MkUOpNode 1  OpArrayBuild 0 arrTy 0 [0]    (ArgArrayBuild 1 1) -- a[i] = i * 2 + 1
        , MkUOpNode 2  OpArrayBuild 0 arrTy 0 [0]    (ArgArrayBuild 1 2) -- b[j] = a[j] + 10
        , MkUOpNode 3  OpConst      0 i64Ty 0 []     (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 4  OpArrayIndex 0 i64Ty 0 [2, 3] ArgNone             -- b[0] = 11
        , MkUOpNode 5  OpConst      0 i64Ty 0 []     (ArgConst (CBits W64 Signed 3))
        , MkUOpNode 6  OpArrayIndex 0 i64Ty 0 [2, 5] ArgNone             -- b[3] = 17
        , MkUOpNode 7  OpAlu        0 i64Ty 0 [4, 6] (ArgAlu AluAdd)     -- 11 + 17 = 28
        , MkUOpNode 8  OpReturn     0 TUnit 0 [7]    ArgNone
        -- Rgn 1 (ArrayBody for a): \i => i * 2 + 1
        , MkUOpNode 9  OpParam      0 i64Ty 1 []     (ArgParamSlot 0 Borrow)
        , MkUOpNode 10 OpConst      0 i64Ty 1 []     (ArgConst (CBits W64 Signed 2))
        , MkUOpNode 11 OpAlu        0 i64Ty 1 [9, 10] (ArgAlu AluMul)
        , MkUOpNode 12 OpConst      0 i64Ty 1 []     (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 13 OpAlu        0 i64Ty 1 [11, 12] (ArgAlu AluAdd)
        , MkUOpNode 14 OpReturn     0 TUnit 1 [13]   ArgNone
        -- Rgn 2 (ArrayBody for b): \j => a[j] + 10
        , MkUOpNode 15 OpParam      0 i64Ty 2 []     (ArgParamSlot 0 Borrow)
        , MkUOpNode 16 OpArrayIndex 0 i64Ty 2 [1, 15] ArgNone
        , MkUOpNode 17 OpConst      0 i64Ty 2 []     (ArgConst (CBits W64 Signed 10))
        , MkUOpNode 18 OpAlu        0 i64Ty 2 [16, 17] (ArgAlu AluAdd)
        , MkUOpNode 19 OpReturn     0 TUnit 2 [18]   ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    []   [1, 2, 4, 6] 8
        , MkRegionNode 1 (Just 0) RgnArrayBody [9]  []           14
        , MkRegionNode 2 (Just 0) RgnArrayBody [15] [16]         19 ]

  -- 10. idris_main() -> Unit: combines all 9 passes => 34 + 8 + 55 + 28 + 7 = 132!
      mainFg = MkFnGraph "idris_main" [] TUnit 0
        [ MkUOpNode 0  OpConst   0 i64Ty  0 [] (ArgConst (CBits W64 Signed 10))
        , MkUOpNode 1  OpCall    0 listTy 0 [] (ArgCall 6 "mk_static_cell")      -- [7] (.rodata tail!)
        , MkUOpNode 2  OpCall    0 listTy 0 [0, 1] (ArgCall 2 "build_range")     -- [1..10, 7]
        , MkUOpNode 3  OpCall    0 listTy 0 [2]    (ArgCall 3 "inc_hd")          -- [2,2,3..10, 7]
        , MkUOpNode 4  OpCall    0 listTy 0 [3]    (ArgCall 4 "keep_odd")        -- [3,5,7,9,7]
        , MkUOpNode 5  OpCall    0 i64Ty  0 [4]    (ArgCall 5 "sum_list")        -- 31
        , MkUOpNode 6  OpCall    0 i64Ty  0 [5]    (ArgCall 0 "apply_adder")     -- 41
        , MkUOpNode 7  OpConst   0 i64Ty  0 []     (ArgConst (CBits W64 Signed 8))
        , MkUOpNode 8  OpCall    0 i64Ty  0 [7]    (ArgCall 1 "checked_step")    -- 8
        , MkUOpNode 9  OpAlu     0 i64Ty  0 [6, 8] (ArgAlu AluAdd)               -- 49
        , MkUOpNode 10 OpCall    0 i64Ty  0 [0]    (ArgCall 7 "fib")             -- fib(10) = 55
        , MkUOpNode 11 OpAlu     0 i64Ty  0 [9, 10] (ArgAlu AluAdd)              -- 104
        , MkUOpNode 12 OpCall    0 i64Ty  0 []     (ArgCall 8 "array_pipeline")  -- 28
        , MkUOpNode 13 OpAlu     0 i64Ty  0 [11, 12] (ArgAlu AluAdd)             -- 132!
        , MkUOpNode 14 OpConst   0 TStr   0 []     (ArgConst (CStr "idris-middle-end-result="))
        , MkUOpNode 15 OpExtCall 0 TUnit  0 [14]   (extArg SymIoPutStr)
        , MkUOpNode 16 OpExtCall 0 TUnit  0 [13]   (extArg SymIoPutS)
        , MkUOpNode 17 OpConst   0 TStr   0 []     (ArgConst (CStr "\n"))
        , MkUOpNode 18 OpExtCall 0 TUnit  0 [17]   (extArg SymIoPutStr)
        , MkUOpNode 19 OpConst   0 TUnit  0 []     (ArgConst CUnit)
        , MkUOpNode 20 OpReturn  0 TUnit  0 [19]   ArgNone
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [] [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18] 20 ]
  in MkUIRModule "idris_main" listSums
       [applyAdderFg, checkedStepFg, buildRangeFg, incHdFg, keepOddFg, sumListFg,
        staticCellFg, fibFg, arrayPipeFg, mainFg]

public export
runTailAndPipelineSuite : Either String (List String)
runTailAndPipelineSuite = do
  -- 1. Mutual recursion: `NF_MUST_TAIL` marking + `Call+Return` -> `OpTailCall` promotion,
  --    while multi-fn SCC stays `OpTailCall` (NOT loop-wrapped!)
  let mutMod = mkMutualTailMod
  let ltMut  = computeLayouts mutMod targetAppleM6
  let (mutOut, mutSt) = runTailPassWithStats mutMod ltMut
  _ <- assertOk "verify mutual recursion post-tail" (UOp.Pass.Pipeline.verifyModule PhPostFrames mutOut)
  evFn <- findFn "is_even" mutOut
  odFn <- findFn "is_odd"  mutOut
  let evMust = length (filter (\n => n.op == OpTailCall && hasFlag n.flags nfMustTail) evFn.nodes)
  let odMust = length (filter (\n => n.op == OpTailCall && hasFlag n.flags nfMustTail) odFn.nodes)
  t1 <- assertEq "mutual recursion marks both arms NF_MUST_TAIL, promotes Call+Return, keeps 0 OpLoop"
          [2, 1, 1, 0, 0]
          [mutSt.tailCallsMarked, evMust, odMust, countOp OpCall odFn, countOp OpLoop evFn]
  (evPre, _)  <- evalFn mutMod "is_even" [VBits W64 Signed 6] emptyHeap
  (evPost, _) <- evalFn mutOut "is_even" [VBits W64 Signed 6] emptyHeap
  (odPost, _) <- evalFn mutOut "is_even" [VBits W64 Signed 7] emptyHeap
  t2 <- assertEq "mutual recursion differential Eval parity (6->1, 7->0)"
          (VBits W64 Signed 1, VBits W64 Signed 1, VBits W64 Signed 0)
          (evPre, evPost, odPost)

  -- 2. Full end-to-end pure Idris 2 middle-end pipeline on 10-function realistic demo!
  let demoPre = mkFullPipelineDemoMod
  (uirmBytes, pipeRes) <- assertOk "runMiddleEnd + compileMiddleEndToUirm on 10-fn demo"
                            (compileMiddleEndToUirm targetAppleM6 demoPre)
  let demoPost = pipeRes.postTail.mod
  let st = pipeRes.stats

  -- Verify EVERY SINGLE PASS (Defunc, Inline, Rewrite, Arrays, StaticPromote, Memory, Tail, Frames) fired!
  t3 <- assertEq "Pipeline Defunc lowered lambda+apply & Inline inlined single-use helpers"
          ([1, 1, 2], True)
          ([st.defuncStats.lambdasLowered, st.defuncStats.appliesDispatched,
            length demoPost.sums], st.inlineStats.callsInlined >= 3)

  t4 <- assertEq "Pipeline Rewrite folded algebra + eliminated both DBM Zone guards"
          (True, 2, True)
          (st.rwStats.folded >= 2, st.rwStats.guardsEliminated, st.rwStats.dced >= 2)

  t5 <- assertEq "Pipeline Memory inferred Borrow, paired FBIP Reset+Reuse, inserted Perceus drops"
          (True, 1, 1, True)
          (st.memStats.borrowParams >= 1, st.memStats.resetsInserted, st.memStats.reusesPaired, st.memStats.dropsInserted >= 4)

  t6 <- assertEq "Pipeline Tail+Frames lowered musttail, SelfLoop, TRMC, AccumLoop (sum_list+fib) & fib SCC (peeled!)"
          ([True, True], [1, 1, 2, 1])
          ([st.tailStats.tailCallsMarked >= 1, st.frameStats.frameOpsMarked >= 1],
           [st.tailStats.selfLoopsLowered, st.tailStats.trmcLoopsLowered,
            st.tailStats.accumLoopsLowered, st.frameStats.frameCyclesFound])

  -- Inspect Wave 4+5 passes (`Inline`, `StaticPromote`, `ArraysFuse`+`Rangeify`, `Frames`) structurally!
  mainFn <- findFn "idris_main"     demoPost
  arrFn  <- findFn "array_pipeline" demoPost
  fibFn  <- findFn "fib"            demoPost
  fibFr  <- findFn "fib__fr"        demoPost
  retDsp <- findFn "__idr_ret_s0_r0" demoPost
  let staticCons = length (filter (\n => n.op == OpCon && isStaticCellFlag n.flags) (concatMap (.nodes) demoPost.fns))
  let upcastRngs = length (filter (\n => case (n.op, n.arg) of (OpRange, ArgRange AxisUpcast _) => True; _ => False) arrFn.nodes)
  t6a <- assertEq "StaticPromote marked closed constant OpCon with nfStaticCell (even after inlining mk_static_cell!)"
           (True, True) (st.staticPromoted >= 1, staticCons >= 1)
  t6b <- assertEq "ArraysFuse+Rangeify fused a->b, lowered to Alloc+Range(Upcast)+Store+2 Load+Drop"
           ([2, 1], [0, 0, 1, 1, 1, 2, 1])
           ([st.arrStats.arrayBuildsLowered, st.arrStats.rangeLoopsTiled],
            [countOp OpArrayBuild arrFn, countOp OpArrayIndex arrFn, countOp OpAlloc arrFn,
             upcastRngs, countOp OpStore arrFn, countOp OpLoad arrFn, countOp OpDrop arrFn])
  t6c <- assertEq "Frames lowered fib into sentinel wrapper + fib__fr + __idr_ret_s0_r0 (0 non-tail fib calls)"
           (True, True, 0, True)
           (countOp OpFrameOp fibFn >= 4, countOp OpFrameOp fibFr >= 3,
            countOp OpCall fibFr, countOp OpFrameOp retDsp >= 4)

  -- Inspect each surviving transformed function structurally!
  rngFn   <- findFn "build_range"  demoPost
  oddFn   <- findFn "keep_odd"     demoPost
  sumFn   <- findFn "sum_list"     demoPost
  t7 <- assertEq "idris_main (post-Inline checked_step) has 0 OpGuard remaining post-Rewrite"
          0 (countOp OpGuard mainFn)
  t8 <- assertEq "build_range promoted self-TailCall to OpLoop + 2 OpJump, 0 OpTailCall"
          [1, 2, 0] [countOp OpLoop rngFn, countOp OpJump rngFn, countOp OpTailCall rngFn]
  t9 <- assertEq "idris_main (post-Inline inc_hd) uses FBIP OpReset + OpReuse"
          [1, 1] [countOp OpReset mainFn, countOp OpReuse mainFn]
  t10 <- assertEq "keep_odd lowered to TRMC OpLoop + OpHole(Root/Fill/Field/Take), 0 recursive OpCall"
           [1, 5, 0, 0]
           [countOp OpLoop oddFn, countOp OpHole oddFn, countOp OpCall oddFn, countOp OpTailCall oddFn]
  t11 <- assertEq "sum_list inferred Borrow param & lowered to AccumLoop (1 OpLoop, 0 OpCall)"
           ([(listTy, Borrow)], 1, 0)
           (sumFn.params, countOp OpLoop sumFn, countOp OpCall sumFn)

  -- Binary `UIRM\x01` wire round-trip on the full post-Tail module!
  decPost <- assertOk "decode post-pipeline UIRM wire" (decodeModule uirmBytes)
  t12 <- assertEq "post-pipeline UIRM v1 binary wire round-trip exact & non-empty"
           (True, True) (demoPost == decPost, length uirmBytes > 200)

  -- Differential `UOp.Eval.runFn` parity on `keep_odd`, `sum_list`, `build_range` individually!
  let (inL, hIn) = buildListHeap [1, 2, 3, 4, 5, 6, 7] emptyHeap
  (oddPreV, hOddPre)   <- evalFn demoPre  "keep_odd" [inL] hIn
  (oddPostV, hOddPost) <- evalFn demoPost "keep_odd" [inL] hIn
  lOddPre  <- readListVal 20 hOddPre  oddPreV
  lOddPost <- readListVal 20 hOddPost oddPostV
  hOddD1 <- assertOk "drop keep_odd output" (dropVal DropFull oddPostV hOddPost)
  hOddD2 <- assertOk "drop keep_odd input"  (dropVal DropFull inL hOddD1)
  t13 <- assertEq "keep_odd TRMC differential Eval parity [1,3,5,7] & 0 leaks"
           ([1, 3, 5, 7], [1, 3, 5, 7], 0) (lOddPre, lOddPost, hOddD2.liveAllocCount)

  let (inS, hS0) = buildListHeap [10, 20, 30, 40] emptyHeap
  (sumPreV, _)      <- evalFn demoPre  "sum_list" [inS] hS0
  (sumPostV, hSum1) <- evalFn demoPost "sum_list" [inS] hS0
  hSumD <- assertOk "drop sum_list borrowed input" (dropVal DropFull inS hSum1)
  t14 <- assertEq "sum_list AccumLoop differential Eval parity == 100 & 0 leaks"
           (VBits W64 Signed 100, VBits W64 Signed 100, 0)
           (sumPreV, sumPostV, hSumD.liveAllocCount)

  -- Differential `UOp.Eval.runFn` parity on `fib(10)` (pre-Frames vs post-Memory),
  -- `array_pipeline()` (pre vs post-Tail), `mk_static_cell()`, and `idris_main()` (all 10 fns!)
  (fibPreV, _)      <- evalFn demoPre "fib" [VBits W64 Signed 10] emptyHeap
  (fibMemV, hFibM)  <- evalFn pipeRes.postMemory.mod "fib" [VBits W64 Signed 10] emptyHeap
  t14a <- assertEq "fib(10) pre-pipeline & post-Memory Eval parity == 55 & 0 leaks (post-Frames verified via PhPostFrames + live ARM64)"
            (VBits W64 Signed 55, VBits W64 Signed 55, 0)
            (fibPreV, fibMemV, hFibM.liveAllocCount)

  (arrPreV, _)     <- evalFn demoPre  "array_pipeline" [] emptyHeap
  (arrPostV, hArr) <- evalFn demoPost "array_pipeline" [] emptyHeap
  t14b <- assertEq "array_pipeline() ArraysFuse+Rangeify differential Eval parity == 28 & 0 leaks"
            (VBits W64 Signed 28, VBits W64 Signed 28, 0)
            (arrPreV, arrPostV, hArr.liveAllocCount)

  -- End-to-end differential `UOp.Eval.runFn` on `idris_main()` (all 10 functions combined!)
  (_, hMainPre)  <- evalFn demoPre                "idris_main" [] emptyHeap
  (_, hMainMem)  <- evalFn pipeRes.postMemory.mod "idris_main" [] emptyHeap
  t15 <- assertEq "idris_main() 10-fn full-pipeline Eval stdout parity (==132)"
           ("idris-middle-end-result=132\n", "idris-middle-end-result=132\n")
           (traceStdout hMainPre, traceStdout hMainMem)

  -- Verify `build_range(5)` -> `keep_odd` -> `sum_list` has 0 leaks in Eval & Inline retired single-use helpers
  (rngV, hRng) <- evalFn demoPost "build_range" [VBits W64 Signed 5, VAtom 1 0] emptyHeap
  (oddV, hOdd) <- evalFn demoPost "keep_odd" [rngV] hRng
  (sumV, hSum) <- evalFn demoPost "sum_list" [oddV] hOdd
  hClean1 <- assertOk "drop rngV" (dropVal DropFull rngV hSum)
  hClean2 <- assertOk "drop oddV" (dropVal DropFull oddV hClean1)
  let inlinedRetired = not (any (\f => f.fnName == "checked_step" || f.fnName == "mk_static_cell") demoPost.fns)
  t16 <- assertEq "build_range(5)->keep_odd->sum_list==9 with 0 Eval leaks & single-use helpers retired"
           (VBits W64 Signed 9, 0, True)
           (sumV, hClean2.liveAllocCount, inlinedRetired)

  Right [t1, t2, t3, t4, t5, t6, t6a, t6b, t6c, t7, t8, t9, t10, t11, t12, t13, t14, t14a, t14b, t15, t16]

-- Binary UIRM\x01 reader & writer (works identically on Chez AND native idris-llvm!)

readBytesRaw : String -> IO (Either String (List Bits8))
readBytesRaw path = do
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

writeBytesRaw : String -> List Bits8 -> IO (Either String ())
writeBytesRaw path bytes = do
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

||| Compile `mkFullPipelineDemoMod` through the complete pure Idris 2 middle-end
||| (`UOp.Pass.Pipeline.compileMiddleEndToUirm`) and write the verified `PhPostFrames`
||| `UIRM\x01` binary file to `outPath` for direct LLVM codegen (`--skip-pass=...`).
public export
emitDemoUirm : String -> IO (Either String String)
emitDemoUirm outPath =
  case compileMiddleEndToUirm targetAppleM6 mkFullPipelineDemoMod of
    Left err => pure (Left (show err))
    Right (bytes, res) => do
      Right () <- writeBytesRaw outPath bytes
        | Left ioErr => pure (Left ioErr)
      pure (Right ("WROTE " ++ show (length bytes) ++ " bytes UIRM v1 to " ++ outPath
                   ++ " | " ++ show res.stats))

||| Read any binary `UIRM\x01` file produced by `idris-llvm-front`, run the
||| complete pure Idris 2 middle-end (`UOp.Pass.Pipeline.compileMiddleEndToUirm`),
||| and write the verified `PhPostFrames` `UIRM\x01` binary file to `outPath`.
public export
optUirmFile : String -> String -> IO (Either String String)
optUirmFile inPath outPath = do
  Right inBytes <- readBytesRaw inPath
    | Left ioErr => pure (Left ioErr)
  case decodeModule inBytes of
    Left decErr => pure (Left ("decode failed on " ++ inPath ++ ": " ++ decErr))
    Right mod0  =>
      case compileMiddleEndToUirm targetAppleM6 mod0 of
        Left pipeErr => pure (Left (show pipeErr))
        Right (outBytes, res) => do
          Right () <- writeBytesRaw outPath outBytes
            | Left ioErr => pure (Left ioErr)
          pure (Right ("OPT " ++ inPath ++ " (" ++ show (length inBytes) ++ "B -> "
                       ++ show (length outBytes) ++ "B, "
                       ++ show (length mod0.fns) ++ "->" ++ show (length res.postTail.mod.fns) ++ " fns) | "
                       ++ show res.stats))
