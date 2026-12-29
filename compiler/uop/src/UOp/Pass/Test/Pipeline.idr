-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Tail transfers, closure lowering and a verified round trip of the physical module.
module UOp.Pass.Test.Pipeline

import Data.Bits
import Data.Either
import Data.List
import Data.List1
import Linear.ST
import UOp.Arena
import UOp.Id.Numbered
import UOp.Pass
import UOp.Pass.Transition
import UOp.Pass.DirectResult
import UOp.Pass.Defunc.Types
import UOp.Pass.Layout
import UOp.Pass.Perceus
import UOp.Pass.StaticPromote
import UOp.Pass.Sweep
import UOp.Pass.Tail
import UOp.Bits
import UOp.Check
import UOp.Eval
import UOp.ExtSym
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Pass.Pipeline
import public UOp.Pass.Pipeline.Steps

%default total

public export
countOp : Op -> FnGraph -> Nat
countOp o fg = length (filter (\n => n.op == o) fg.nodes)

||| The heap learns from the layout which sums are copied and not counted.
public export
evalFn : UIRModule -> String -> List Val -> Heap -> Tested (Val, Heap)
evalFn m fnNm args h = do
  fg <- findFn fnNm m
  let copied = [s.sumId | s <- (computeLayouts m targetAppleM6).sums, not s.needsRC]
  case runFn 20000 m.fns fg args ({ uncounted := copied } h) of
    OutReturned v h1 => Right (v, h1)
    OutFault f _     => Left (Refused ("eval fault in " ++ fnNm) f)
    OutExited c _    => Left (Refused ("eval exit in " ++ fnNm) c)
    OutCrashed c _ _ => Left (Refused ("eval crash in " ++ fnNm) c)

||| Its numbering ends after the last function it is given.
export
moduleOf : FnId -> List (Nat, List (List Ty)) -> ClosEnv -> List FnGraph -> UIRModule
moduleOf entry sums closures fns = MkUIRModule (entry ::: []) (spanning (.fnId) emptyBound fns) sums closures fns

public export
i64Ty, u32Ty, u8Ty, listTy : Ty
i64Ty  = TInt W64 Signed
u32Ty  = TInt W32 Unsigned
u8Ty   = TInt W8 Unsigned
listTy = TSum 1

export
listSums : List (Nat, List (List Ty))
listSums = [(1, [[], [i64Ty, listTy]])]

public export
loc0 : Loc
loc0 = MkLoc "Pipeline.Test.idr" 1 1

extCall : BuiltinSym -> Instruction
extCall bs = InstExtCall (BuiltinCall bs)

-- Each cons needs a distinct heap object. Running out of rows before
-- reaching nil is evidence of a cycle, even through destination holes.
export
readListVal : Heap -> Val -> Tested (List Integer)
readListVal h = walk h.objects
  where
    walk : List a -> Val -> Tested (List Integer)
    walk _ (_ ** VPlain 1 0 []) = Right []
    walk [] _ = Left (Broken "cyclic list in evaluator heap")
    walk (_ :: rows) (_ ** VCell addr) = do
      Right (Live _ (Cell (MkCtorTag 1 1) [Whole (_ ** VBits W64 Signed hd), tail])) <- pure (stateAt addr h)
        | _ => Left (Refused "unexpected list cell" addr)
      next <- case tail of
        Open hole => assertOk "peekHole" (peekHole hole h)
        Whole v => Right v
      (interpWord W64 Signed hd ::) <$> walk rows next
    walk _ v = Left (Refused "unexpected list val" v)

public export
buildListHeap : List Integer -> Heap -> (Val, Heap)
buildListHeap [] h = ((_ ** VPlain 1 0 []), h)
buildListHeap (x :: xs) h =
  let (tl, h1) = buildListHeap xs h
      (a, h2)  = allocCell 1 1 [mkVBits W64 Signed x, tl] h1
  in ((TSum 1 ** VCell a), h2)

-- An explicit tail call and a strict call immediately followed by return.
mkMutualTailMod : UIRModule
mkMutualTailMod =
  let isEven = MkFnGraph 0 "is_even" i64Ty 0
        [ bindNode 1 i64Ty 0 [] (InstConst (CBits W64 Signed 0))
        , bindNode 2 TBool 0 [0, 1] (InstAlu AluSLe)
        , (mkTermNode 3 0 [2] (InstSwitch [(1, 1)] 2)).node
        , bindNode 4 i64Ty 1 [] (InstConst (CBits W64 Signed 1))
        , (mkTermNode 5 1 [4] InstReturn).node
        , bindNode 6 i64Ty 2 [] (InstConst (CBits W64 Signed 1))
        , bindNode 7 i64Ty 2 [0, 6] (InstAlu AluSub)
        , (mkTermNode 8 2 [7] (InstTailCall 1)).node
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [MkBlockArg 0 i64Ty Borrow] [] [] 3
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] 5
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [] 8 ]
      isOdd = MkFnGraph 1 "is_odd" i64Ty 0
        [ bindNode 1 i64Ty 0 [] (InstConst (CBits W64 Signed 0))
        , bindNode 2 TBool 0 [0, 1] (InstAlu AluSLe)
        , (mkTermNode 3 0 [2] (InstSwitch [(1, 1)] 2)).node
        , bindNode 4 i64Ty 1 [] (InstConst (CBits W64 Signed 0))
        , (mkTermNode 5 1 [4] InstReturn).node
        , bindNode 6 i64Ty 2 [] (InstConst (CBits W64 Signed 1))
        , bindNode 7 i64Ty 2 [0, 6] (InstAlu AluSub)
        , bindNode 8 i64Ty 2 [7] (InstCall 0) -- trailing Call+Return -> TailCall!
        , (mkTermNode 9 2 [8] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [MkBlockArg 0 i64Ty Borrow] [] []  3
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] []  5
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [8] 9 ]
  in moduleOf 0 [] [] [isEven, isOdd]

-- Wire identities are independent names. This closure uses sparse IDs
-- for both regions, the formal, the lambda's arguments and a result.
applyAdderFg : FnGraph
applyAdderFg = MkFnGraph 0 "apply_adder" i64Ty 8191
  [ bindNode 1 i64Ty 8191 [] (InstConst (CBits W64 Signed 10))
  , bindNode 2 (TClosure 0) 8191 [1] (InstLambda 0 97)
  , bindNode 65537 i64Ty 8191 [2, 4099] InstApply
  , (mkTermNode 4 8191 [65537] InstReturn).node
  , bindNode 7 i64Ty 97 [59, 1031] (InstAlu AluAdd)
  , (mkTermNode 8 97 [7] InstReturn).node
  ]
  [ MkRegionNode 8191 Nothing RgnFnBody [MkBlockArg 4099 i64Ty Borrow] [] [2, 65537] 4
  , MkRegionNode 97 (Just 8191) RgnLambda [MkBlockArg 59 i64Ty Borrow, MkBlockArg 1031 i64Ty Owned] [] [] 8 ]

checkedStepFg : FnGraph
checkedStepFg = MkFnGraph 1 "checked_step" i64Ty 0
  [ bindNode 1 i64Ty 0 [] (InstConst (CBits W64 Signed 0))
  , bindNode 2 i64Ty 0 [] (InstConst (CBits W64 Signed 1))
  , bindNode 3 i64Ty 0 [0, 1] (InstAlu AluAdd)  -- x + 0 => x
  , bindNode 4 i64Ty 0 [3, 2] (InstAlu AluMul)  -- x * 1 => x
  , bindNode 5 i64Ty 0 [0, 1] (InstAlu AluMul)  -- x * 0 => 0
  , bindNode 6 i64Ty 0 [4, 5] (InstAlu AluAdd)  -- x + 0 => x
  , bindNode 7 TBool 0 [6, 1] (InstAlu AluEq)   -- x == 0
  , (mkTermNode 8 0 [7] (InstSwitch [(1, 1)] 2)).node
  -- Arm 1: x == 0 -> return 0
  , (mkTermNode 9 1 [1] InstReturn).node
  , bindNode 10 i64Ty 2 [6]  (InstGuard GuardNonZero CrashDivisionByZero loc0)
  , bindNode 11 u8Ty  2 []   (InstConst (CBits W8 Unsigned 7))
  , bindNode 12 i64Ty 2 [11] (InstCast CastZExt)
  , bindNode 13 i64Ty 2 [12] (InstGuard GuardFitsByte CrashExitStatusOutOfRange loc0)
  , bindNode 14 i64Ty 2 [13, 13] (InstAlu AluSub) -- 0
  , bindNode 15 i64Ty 2 [10, 14] (InstAlu AluAdd) -- x
  , (mkTermNode 16 2 [15] InstReturn).node
  ]
  [ MkRegionNode 0 Nothing  RgnFnBody    [MkBlockArg 0 i64Ty Borrow] [] []       8
  , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] []       9
  , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [10, 13] 16 ]

-- build_range(n : i64, acc : Owned List) -> List (Self-TailCall -> RgnLoop)
buildRangeFg : FnGraph
buildRangeFg = MkFnGraph 2 "build_range" listTy 0
  [ bindNode 2 i64Ty  0 [] (InstConst (CBits W64 Signed 0))
  , bindNode 3 TBool  0 [0, 2] (InstAlu AluSLe) -- n <= 0
  , (mkTermNode 4 0 [3] (InstSwitch [(1, 1)] 2)).node
  -- Arm 1: n <= 0 -> return acc
  , (mkTermNode 5 1 [1] InstReturn).node
  -- Arm 2: n > 0 -> build_range(n - 1, Cons(n, acc))
  , bindNode 6 listTy 2 [0, 1] (InstCon 1 1 FreshCell)
  , bindNode 7 i64Ty  2 [] (InstConst (CBits W64 Signed 1))
  , bindNode 8 i64Ty  2 [0, 7] (InstAlu AluSub)
  , (mkTermNode 9 2 [8, 6] (InstTailCall 2)).node
  ]
  [ MkRegionNode 0 Nothing  RgnFnBody    [MkBlockArg 0 i64Ty Borrow, MkBlockArg 1 listTy Owned] [] []  4
  , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] []  5
  , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [6] 9 ]

public export
incHdFg : FnGraph
incHdFg = MkFnGraph 3 "inc_hd" listTy 0
  [ bindNode 1 u32Ty  0 [0] InstTag
  , (mkTermNode 2 0 [1] (InstSwitch [(0, 1)] 2)).node
  , bindNode 3 listTy 1 [] (InstConst (CAtom 1 0))
  , (mkTermNode 4 1 [3] InstReturn).node
  , bindNode 5 i64Ty  2 [0] (InstField 1 1 0)
  , bindNode 6 listTy 2 [0] (InstField 1 1 1)
  , bindNode 7 i64Ty  2 [] (InstConst (CBits W64 Signed 1))
  , bindNode 8 i64Ty  2 [5, 7] (InstAlu AluAdd)
  , bindNode 9 listTy 2 [8, 6] (InstCon 1 1 FreshCell)
  , (mkTermNode 10 2 [9] InstReturn).node
  ]
  [ MkRegionNode 0 Nothing  RgnFnBody    [MkBlockArg 0 listTy Owned] [] [1]       2
  , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] []        4
  , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [5, 6, 9] 10 ]

keepOddFg : FnGraph
keepOddFg = MkFnGraph 4 "keep_odd" listTy 0
  [ bindNode 1 u32Ty  0 [0] InstTag
  , (mkTermNode 2 0 [1] (InstSwitch [(0, 1)] 2)).node
  -- Arm 1: Nil -> return Nil
  , bindNode 3 listTy 1 [] (InstConst (CAtom 1 0))
  , (mkTermNode 4 1 [3] InstReturn).node
  -- Arm 2: Cons(h, tl) -> switch (h & 1)
  , bindNode 5 i64Ty  2 [0] (InstField 1 1 0)
  , bindNode 6 listTy 2 [0] (InstField 1 1 1)
  , bindNode 7 i64Ty  2 [] (InstConst (CBits W64 Signed 1))
  , bindNode 8 i64Ty  2 [5, 7] (InstAlu AluAnd)
  , (mkTermNode 9 2 [8] (InstSwitch [(1, 3)] 4)).node
  -- Arm 3 (odd): rest = keep_odd(tl); res = Cons(h, rest); return res
  , bindNode 10 listTy 3 [6] (InstCall 4)
  , bindNode 11 listTy 3 [5, 10] (InstCon 1 1 FreshCell)
  , (mkTermNode 12 3 [11] InstReturn).node
  -- Arm 4 (even): tailcall keep_odd(tl)
  , (mkTermNode 13 4 [6] (InstTailCall 4)).node
  ]
  [ MkRegionNode 0 Nothing  RgnFnBody    [MkBlockArg 0 listTy Borrow] [] [1]      2
  , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] []       4
  , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [5, 6]   9
  , MkRegionNode 3 (Just 2) RgnSwitchArm [] [] [10, 11] 12
  , MkRegionNode 4 (Just 2) RgnSwitchArm [] [] []       13 ]

sumListFg : FnGraph
sumListFg = MkFnGraph 5 "sum_list" i64Ty 0
  [ bindNode 1 u32Ty  0 [0] InstTag
  , (mkTermNode 2 0 [1] (InstSwitch [(0, 1)] 2)).node
  -- Arm 1: Nil -> return 0
  , bindNode 3 i64Ty  1 [] (InstConst (CBits W64 Signed 0))
  , (mkTermNode 4 1 [3] InstReturn).node
  -- Arm 2: Cons(h, tl) -> h + sum_list(tl)
  , bindNode 5 i64Ty  2 [0] (InstField 1 1 0)
  , bindNode 6 listTy 2 [0] (InstField 1 1 1)
  , bindNode 7 i64Ty  2 [6] (InstCall 5)
  , bindNode 8 i64Ty  2 [5, 7] (InstAlu AluAdd)
  , (mkTermNode 9 2 [8] InstReturn).node
  ]
  [ MkRegionNode 0 Nothing  RgnFnBody    [MkBlockArg 0 listTy Owned] [] [1]       2
  , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] []        4
  , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [5, 6, 7] 9 ]

staticCellFg : FnGraph
staticCellFg = MkFnGraph 6 "mk_static_cell" listTy 0
  [ bindNode 0 i64Ty  0 [] (InstConst (CBits W64 Signed 7))
  , bindNode 1 listTy 0 [] (InstConst (CAtom 1 0))
  , bindNode 2 listTy 0 [0, 1] (InstCon 1 1 FreshCell)
  , (mkTermNode 3 0 [2] InstReturn).node
  ]
  [ MkRegionNode 0 Nothing RgnFnBody [] [] [2] 3 ]

fibFg : FnGraph
fibFg = MkFnGraph 7 "fib" i64Ty 0
  [ bindNode 1 i64Ty 0 [] (InstConst (CBits W64 Signed 1))
  , bindNode 2 TBool 0 [0, 1] (InstAlu AluSLe) -- n <= 1
  , (mkTermNode 3 0 [2] (InstSwitch [(1, 1)] 2)).node
  -- Arm 1: n <= 1 -> return n
  , (mkTermNode 4 1 [0] InstReturn).node
  -- Arm 2: n > 1 -> fib(n - 1) + fib(n - 2)
  , bindNode 5 i64Ty 2 [0, 1] (InstAlu AluSub) -- n - 1
  , bindNode 6 i64Ty 2 [5] (InstCall 7)
  , bindNode 7 i64Ty 2 [] (InstConst (CBits W64 Signed 2))
  , bindNode 8 i64Ty 2 [0, 7] (InstAlu AluSub) -- n - 2
  , bindNode 9 i64Ty 2 [8] (InstCall 7)
  , bindNode 10 i64Ty 2 [6, 9] (InstAlu AluAdd)
  , (mkTermNode 11 2 [10] InstReturn).node
  ]
  [ MkRegionNode 0 Nothing  RgnFnBody    [MkBlockArg 0 i64Ty Borrow] [] []     3
  , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] []     4
  , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [6, 9] 11 ]

arrayPipeFg : FnGraph
arrayPipeFg = MkFnGraph 8 "array_pipeline" i64Ty 0
  [ bindNode 0 i64Ty 0 []     (InstConst (CBits W64 Signed 4))
  , bindNode 1 (TArray 1 i64Ty) 0 [0]    (InstArrayBuild 1 1) -- a[i] = i * 2 + 1
  , bindNode 2 (TArray 1 i64Ty) 0 [0]    (InstArrayBuild 1 2) -- b[j] = a[j] + 10
  , bindNode 3 i64Ty 0 []     (InstConst (CBits W64 Signed 0))
  , bindNode 4 i64Ty 0 [2, 3] InstArrayIndex             -- b[0] = 11
  , bindNode 5 i64Ty 0 []     (InstConst (CBits W64 Signed 3))
  , bindNode 6 i64Ty 0 [2, 5] InstArrayIndex             -- b[3] = 17
  , bindNode 7 i64Ty 0 [4, 6] (InstAlu AluAdd)     -- 11 + 17 = 28
  , (mkTermNode 8 0 [7] InstReturn).node
  -- Rgn 1 (ArrayBody for a): \i => i * 2 + 1
  , bindNode 10 i64Ty 1 []     (InstConst (CBits W64 Signed 2))
  , bindNode 11 i64Ty 1 [9, 10] (InstAlu AluMul)
  , bindNode 12 i64Ty 1 []     (InstConst (CBits W64 Signed 1))
  , bindNode 13 i64Ty 1 [11, 12] (InstAlu AluAdd)
  , (mkTermNode 14 1 [13] InstReturn).node
  -- Rgn 2 (ArrayBody for b): \j => a[j] + 10
  , bindNode 16 i64Ty 2 [1, 15] InstArrayIndex
  , bindNode 17 i64Ty 2 []     (InstConst (CBits W64 Signed 10))
  , bindNode 18 i64Ty 2 [16, 17] (InstAlu AluAdd)
  , (mkTermNode 19 2 [18] InstReturn).node
  ]
  [ MkRegionNode 0 Nothing  RgnFnBody    [] [] [1, 2, 4, 6] 8
  , MkRegionNode 1 (Just 0) RgnArrayBody [MkBlockArg 9 i64Ty Borrow] [] []           14
  , MkRegionNode 2 (Just 0) RgnArrayBody [MkBlockArg 15 i64Ty Borrow] [] [16]         19 ]

mainFg : FnGraph
mainFg = MkFnGraph 9 "idris_main" TUnit 0
  [ bindNode 0 i64Ty  0 [] (InstConst (CBits W64 Signed 10))
  , bindNode 1 listTy 0 [] (InstCall staticCellFg.fnId)      -- [7] (.rodata tail!)
  , bindNode 2 listTy 0 [0, 1] (InstCall buildRangeFg.fnId)     -- [1..10, 7]
  , bindNode 3 listTy 0 [2]    (InstCall incHdFg.fnId)          -- [2,2,3..10, 7]
  , bindNode 4 listTy 0 [3]    (InstCall keepOddFg.fnId)        -- [3,5,7,9,7]
  , bindNode 5 i64Ty  0 [4]    (InstCall sumListFg.fnId)        -- 31
  , bindNode 6 i64Ty  0 [5]    (InstCall applyAdderFg.fnId)     -- 41
  , bindNode 7 i64Ty  0 []     (InstConst (CBits W64 Signed 8))
  , bindNode 8 i64Ty  0 [7]    (InstCall checkedStepFg.fnId)    -- 8
  , bindNode 9 i64Ty  0 [6, 8] (InstAlu AluAdd)               -- 49
  , bindNode 10 i64Ty  0 [0]    (InstCall fibFg.fnId)             -- fib(10) = 55
  , bindNode 11 i64Ty  0 [9, 10] (InstAlu AluAdd)              -- 104
  , bindNode 12 i64Ty  0 []     (InstCall arrayPipeFg.fnId)  -- 28
  , bindNode 13 i64Ty  0 [11, 12] (InstAlu AluAdd)             -- 132!
  , bindNode 14 TStr   0 []     (InstConst (CStr "idris-middle-end-result="))
  , bindNode 15 TUnit  0 [14]   (extCall SymIoPutStr)
  , bindNode 16 TUnit  0 [13]   (extCall SymIoPutS)
  , bindNode 17 TStr   0 []     (InstConst (CStr "\n"))
  , bindNode 18 TUnit  0 [17]   (extCall SymIoPutStr)
  , bindNode 19 TUnit  0 []     (InstConst CUnit)
  , (mkTermNode 20 0 [19] InstReturn).node
  ]
  [ MkRegionNode 0 Nothing RgnFnBody [] [] [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18] 20 ]

public export
mkFullPipelineDemoMod : UIRModule
mkFullPipelineDemoMod =
  -- The evaluator invokes these entries directly, independently of idris_main.
  let roots = mainFg.fnId ::: map (.fnId) [arrayPipeFg, fibFg, keepOddFg, buildRangeFg, sumListFg]
      fns = [applyAdderFg, checkedStepFg, buildRangeFg, incHdFg, keepOddFg, sumListFg,
             staticCellFg, fibFg, arrayPipeFg, mainFg]
  in MkUIRModule roots (spanning (.fnId) emptyBound fns) listSums [MkClosSig [(i64Ty, Borrow)] i64Ty] fns

mutualCalls : UIRModule -> Tested (List String)
mutualCalls m = do
  (memory, _) <- probeMemory m
  (out, _) <- probeTail (computeLayouts m targetAppleM6) memory
  evenFn <- findFn "is_even" out
  oddFn <- findFn "is_odd" out
  transfers <- assertEq "both recursive edges transfer in tail position" [1,1,0,0]
                [countOp OpTailCall evenFn, countOp OpTailCall oddFn, countOp OpCall evenFn, countOp OpCall oddFn]
  (a, _) <- evalFn out "is_even" [mkVBits W64 Signed 6] emptyHeap
  (b, _) <- evalFn out "is_even" [mkVBits W64 Signed 7] emptyHeap
  values <- assertEq "even and odd arms" (mkVBits W64 Signed 1, mkVBits W64 Signed 0) (a,b)
  Right [transfers, values]

pipeline : UIRModule -> Tested (List String)
pipeline m = do
  (raw,names) <- roundTrip "wire preserves source coordinates through ingress" PhPreDefunc m
  input <- fixture ProgramImage "Pipeline.Test" raw
  (prior, result) <- assertOk "checked frames" (observe OptNotesOff input MkPair)
  let memory = prior.mod
      physical = emissionModule result
      stats = pipelineStats result
      nodes = concatMap (.nodes) physical.fns
      ops = map (.op) nodes
  (_,wire) <- roundTrip "post-frame graph survives verified binary round trip" PhPostFrames physical
  lowered <- assertEq "lambda and apply retire before emission"
               (1, False) (stats.defuncStats.lambdasLowered,
                 any (\op => elem op ops) [OpLambda, OpApply])
  frames <- assertEq "non-tail recursion has physical frame operations" True (elem OpFrameOp ops)
  loops <- assertEq "tail and destination loops are represented structurally"
             (True, True) (any (\r => r.kind == RgnLoop) (concatMap (.regions) physical.fns), elem OpHole ops)
  static <- assertEq "a closed cell was promoted" True (any isStaticCell nodes)
  accum <- assertEq "accumulation closes the recursive arithmetic" True (stats.tailStats.accumLoopsLowered > 0)
  (arr, ha) <- evalFn physical "array_pipeline" [] emptyHeap
  arrayResult <- assertEq "array endpoints sum to 28 and all storage retires" (mkVBits W64 Signed 28,0)
                   (arr,ha.liveAllocCount)
  (fib, hf) <- evalFn memory "fib" [mkVBits W64 Signed 10] emptyHeap
  fibValue <- assertEq "recursive Fibonacci before physical frames" (mkVBits W64 Signed 55, 0) (fib,hf.liveAllocCount)
  (_, mainHeap) <- evalFn memory "idris_main" [] emptyHeap
  output <- assertEq "entry exercises range, closure, checks, list, array and recursion"
              "idris-middle-end-result=132\n" (concat (heapStdout mainHeap))
  let (xs, h) = buildListHeap [1,2,3,4,5,6,7] emptyHeap
  (odds, kept) <- evalFn physical "keep_odd" [xs] h
  items <- readListVal kept odds
  clean <- assertOk "drop filtered output" (dropVal VDFull odds kept)
  done <- assertOk "drop borrowed input" (dropVal VDFull xs clean)
  trmc <- assertEq "destination loop fills every selected element" ([1,3,5,7],0) (items,done.liveAllocCount)
  (rng, hr) <- evalFn physical "build_range" [mkVBits W64 Signed 5, (_ ** VPlain 1 0 [])] emptyHeap
  (ys, hy) <- evalFn physical "keep_odd" [rng] hr
  -- sum_list consumes its argument. Keep a separate caller credit and
  -- read it after the transfer, before retiring both lists.
  shared <- assertOk "retain selected list for the caller" (dupVal ys hy)
  (totalVal, ht) <- evalFn physical "sum_list" [ys] shared
  selected <- readListVal ht ys
  h1 <- assertOk "drop range" (dropVal VDFull rng ht)
  h2 <- assertOk "drop selected list" (dropVal VDFull ys h1)
  summary <- assertEq "range, filter and sum release all allocations" (mkVBits W64 Signed 9,[1,3,5],0)
             (totalVal, selected, h2.liveAllocCount)
  Right [names,wire,lowered,frames,loops,static,accum,arrayResult,fibValue,output,trmc,summary]

-- Promotion checks again only the bodies it edits, and that answers for the whole module.
promotion : Tested (List String)
promotion = do
  let roots = staticCellFg.fnId ::: [buildRangeFg.fnId, fibFg.fnId]
      fns = [buildRangeFg, staticCellFg, fibFg, checkedStepFg]
      m = MkUIRModule roots (spanning (.fnId) emptyBound fns) listSums [] fns
  src <- fixture ProgramImage "promotion" m
  arrays <- assertOk "array program" (prepareArrays OptNotesOff targetAppleM6 noImports src)
  linked <- assertOk "admit three bodies" (checkLinked PhPostArrays noImports (arrayBody arrays).mod)
  Pass.Revised cells _ <- assertOk "promote closed cells" $
    runStaticPromotion src (enterStage (AtPromote noImports) (arrayBody arrays).mod (arrayPath arrays) linked)
  let base = (arrayBody arrays).mod
  fib <- findFn "fib" base
  edits <- traverse (\ns => assertOk "select fib" $ runST (\s =>
    selectBodies {s} {stable = \_ => Void} {task = \_ => ()} (arrayBody arrays).mod (\_ => pure (Run ()))
      (\f, _ => pure (if f.fnId == fib.fnId then Just ({ nodes := ns } f) else Nothing)))) [fib.nodes, []]
  let changed = [g.fnName | (f, g) <- zip base.fns cells.promoted.fns, f /= g]
      whole = map (\r => map (const ()) (verifyModule PhPostArrays noImports (revisedModule (arrayBody arrays).mod r))) edits
  traverse id
    [ assertEq "keep caller-visible bodies and delete the uncalled private one"
        (True, False) (all (\r => any (\f => r == f.fnId) base.fns) roots, any (\f => f.fnId == checkedStepFg.fnId) base.fns)
    , assertEq "only the closed cell is promoted" (["mk_static_cell"], 1) (changed, cells.promotedCount)
    , assertEq "a revision holds the edited body and no other" [["fib"], ["fib"]] (map (map (.fnName) . (.pending)) edits)
    , assertEq "its check answers like the whole one" (whole, [True, False])
        (map (\r => map (const ()) (checkRevision PhPostArrays noImports (arrayBody arrays).mod linked r)) edits, map isRight whole) ]

-- The zero arm is unreachable at every call. Its exclusion is still
-- the evidence that makes division in the default arm well formed.
divisionWitness : Tested String
divisionWitness = do
  let fee = MkFnGraph 0 "fee" u32Ty 0
        [ bindNode 1 u32Ty 0 [0] InstTag
        , (mkTermNode 2 0 [1] (InstSwitch [(0, 1)] 2)).node
        , (mkTermNode 3 1 [1] InstReturn).node
        , bindNode 4 u32Ty 2 [] (InstConst (CBits W32 Unsigned 10))
        , bindNode 5 u32Ty 2 [4,1] (InstAlu AluUDiv)
        , (mkTermNode 6 2 [5] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 1) Owned] [] [1] 2
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] 3
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [] 6 ]
      order = MkFnGraph 1 "order" u32Ty 0
        [ bindNode 0 (TSum 1) 0 [] (InstConst (CAtom 1 1))
        , (mkTermNode 1 0 [0] (InstTailCall 0)).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [] [] [] 1 ]
      m = moduleOf 1 [(1,[[],[]])] [] [fee,order]
  entered <- assertOk "admit guarded fee" (checkLinked PhPostDefunc noImports m)
  change <- assertOk "plan transitions" (pruneDispatch m entered)
  _ <- assertOk "preserve divisor evidence" (checkRevision PhPostDefunc noImports m entered change)
  (price, _) <- evalFn (revisedModule m change) "order" [] emptyHeap
  assertEq "a private constructor dispatch still protects its divisor" (mkVBits W32 Unsigned 10) price

directTransferWitness : Tested (List String)
directTransferWitness = do
  let sum0 = [(0, [[i64Ty]])]
      arg0 = [MkBlockArg 0 i64Ty Owned]
      root0 : List UOpId -> UOpId -> RegionNode
      root0 ss t = MkRegionNode 0 Nothing RgnFnBody arg0 [] ss t
      callerBefore = MkFnGraph 0 "caller" i64Ty 0
        [ bindNode 1 (TSum 0) 0 [0] (InstCall 1)
        , bindNode 2 i64Ty 0 [1] (InstField 0 0 0)
        , (mkTermNode 3 0 [2] InstReturn).node ]
        [ root0 [1, 2] 3 ]
      workerBefore = MkFnGraph 1 "worker" (TSum 0) 0
        [ bindNode 1 (TSum 0) 0 [0] (InstCon 0 0 FreshCell)
        , (mkTermNode 2 0 [1] InstReturn).node ]
        [ root0 [1] 2 ]
      callerAfter = MkFnGraph 0 "caller" i64Ty 0
        [ (mkTermNode 1 0 [0] (InstTailCall 1)).node ]
        [ root0 [] 1 ]
      workerAfter = MkFnGraph 1 "worker" i64Ty 0
        [ (mkTermNode 1 0 [0] InstReturn).node ]
        [ root0 [] 1 ]
      extra = MkFnGraph 2 "extra" (TSum 0) 0
        [ bindNode 1 (TSum 0) 0 [0] (InstCall 1)
        , (mkTermNode 2 0 [1] InstReturn).node ]
        [ root0 [1] 2 ]
      callerBadCall = MkFnGraph 0 "caller" i64Ty 0
        [ bindNode 1 i64Ty 0 [0] (InstCall 1)
        , (mkTermNode 2 0 [1] InstReturn).node ]
        [ root0 [1] 2 ]
      workerRebuilt = MkFnGraph 1 "worker" i64Ty 0
        [ bindNode 1 (TSum 0) 0 [0] (InstCon 0 0 FreshCell)
        , bindNode 2 i64Ty 0 [1] (InstField 0 0 0)
        , (mkTermNode 3 0 [2] InstReturn).node ]
        [ root0 [1, 2] 3 ]
      step = MkDirectTransferStep 0 1 "caller" "worker" 0 1 1
      modBefore = moduleOf 0 sum0 [] [callerBefore, workerBefore]
      modAfter = moduleOf 0 sum0 [] [callerAfter, workerAfter]
      modBadCall = moduleOf 0 sum0 [] [callerBadCall, workerAfter]
      modRebuilt = moduleOf 0 sum0 [] [callerAfter, workerRebuilt]
      modDup = MkUIRModule (0 ::: []) modBefore.nextFn sum0 [] [callerBefore, workerBefore, workerBefore]
      modExtra = moduleOf 0 sum0 [] [callerBefore, workerBefore, extra]
      withWorker : UIRModule -> UIRModule
      withWorker m = { roots := 0 ::: [1] } m
      modRootWorker = withWorker modBefore
  lpBefore <- assertOk "direct before" (checkLinked PhPostArrays noImports modBefore)
  lpAfter <- assertOk "direct after" (checkLinked PhPostArrays noImports modAfter)
  lpBadCall <- assertOk "direct bad call" (checkLinked PhPostArrays noImports modBadCall)
  lpRebuilt <- assertOk "direct rebuilt" (checkLinked PhPostArrays noImports modRebuilt)
  let run : (b : UIRModule) -> BeforeSubject noImports b -> (a : UIRModule) -> LinkedProof PhPostArrays noImports a -> List DirectTransferStep -> Either DirectError ()
      run b sub a ok ss = checkDirectTransfers b sub a ok ss
  traverse id
    [ assertEq "direct transfer accepts valid linked handoff" (Right ())
        (mapFst show $ run modBefore (BeforeLinked lpBefore) modAfter lpAfter [step])
    , assertEq "direct transfer rejects duplicate worker" (Left (show (LostIncoming "worker")))
        (mapFst show $ run modBefore (BeforeLinked lpBefore) modAfter lpAfter [step, step])
    , assertEq "direct transfer rejects worker root" (Left (show (LostWorker "root#1")))
        (mapFst show $ run modRootWorker BeforeUntrusted modAfter lpAfter [step])
    , assertEq "direct transfer rejects duplicate fnId in untrusted before" (Left (show (LostWorker "worker")))
        (mapFst show $ run modDup BeforeUntrusted modAfter lpAfter [step])
    , assertEq "direct transfer rejects escaping incoming call" (Left (show (LostIncoming "extra")))
        (mapFst show $ run modExtra BeforeUntrusted modAfter lpAfter [step])
    , assertEq "direct transfer rejects non-tail call in after" (Left (show (LostTail "caller" "1")))
        (mapFst show $ run modBefore (BeforeLinked lpBefore) modBadCall lpBadCall [step])
    , assertEq "direct transfer rejects rebuilt sum in after" (Left (show (RebuiltSum "worker" 0)))
        (mapFst show $ run modBefore (BeforeLinked lpBefore) modRebuilt lpRebuilt [step]) ]

public export
runTailAndPipelineSuite : Tested (List String)
runTailAndPipelineSuite = do
  direct <- directTransferWitness
  guarded <- divisionWitness
  cells <- promotion
  edges <- mutualCalls mkMutualTailMod
  result <- pipeline mkFullPipelineDemoMod
  Right (direct ++ guarded :: cells ++ edges ++ result)
