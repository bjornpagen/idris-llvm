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
import UOp.Pass.Carrier
import UOp.Pass.Transition
import UOp.Pass.DirectResult
import UOp.Pass.Defunc.Types
import UOp.Pass.ExpandReuse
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
  let base = (arrayModule arrays)
  linked <- assertOk "admit three bodies" (checkLinked PhPostArrays noImports base)
  Pass.Revised cells _ <- assertOk "promote closed cells" $
    runStaticPromotion src (enterStage {licence=()} (AtPromote noImports) (arrayModule arrays) (arrayPath arrays) (arrayLink arrays))
  fib <- findFn "fib" base
  let buildFibDelta : List UOpNode -> (fs : List FnGraph) -> (outFns : List FnGraph ** DeltaRow fs outFns)
      buildFibDelta _ [] = ([] ** DeltaNil)
      buildFibDelta ns (f :: fs) =
        let (ys ** tl) = buildFibDelta ns fs
        in if f.fnId == fib.fnId
             then ({ nodes := ns } f :: ys ** DeltaReplace tl)
             else (f :: ys ** DeltaKeep tl)
      replacedNames : {0 xs : List FnGraph} -> (ys : List FnGraph) -> DeltaRow xs ys -> List String
      replacedNames _ DeltaNil = []
      replacedNames (_ :: ys) (DeltaKeep tl) = replacedNames ys tl
      replacedNames (g :: ys) (DeltaReplace tl) = g.fnName :: replacedNames ys tl
      replacedNames ys (DeltaDrop tl) = replacedNames ys tl
      replacedNames ys DeltaAdd = map (.fnName) ys
      edits = map (\ns => buildFibDelta ns base.fns) [fib.nodes, []]
      changed = [g.fnName | (f, g) <- zip base.fns cells.promoted.fns, f /= g]
      whole = map (\(outFns ** _) => map (const ()) (verifyModule PhPostArrays noImports (MkUIRModule base.roots base.nextFn base.sums base.closures outFns))) edits
  traverse id
    [ assertEq "keep caller-visible bodies and delete the uncalled private one"
        (True, False) (all (\r => any (\f => r == f.fnId) base.fns) roots, any (\f => f.fnId == checkedStepFg.fnId) base.fns)
    , assertEq "only the closed cell is promoted" (["mk_static_cell"], 1) (changed, cells.promotedCount)
    , assertEq "a delta replaces only fib" [["fib"], ["fib"]] (map (\(outFns ** d) => replacedNames outFns d) edits)
    , assertEq "its check answers like the whole one" (whole, [True, False])
        (map (\(outFns ** d) => map (const ()) (checkSameSpaceDelta (UpgradeRefl PhPostArrays) noImports base linked outFns d)) edits, map isRight whole) ]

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
  RevisedRows outFns delta <- assertOk "plan transitions" (pruneDispatch m entered)
  _ <- assertOk "preserve divisor evidence" (checkSameSpaceDelta (UpgradeRefl PhPostDefunc) noImports m entered outFns delta)
  (price, _) <- evalFn (MkUIRModule m.roots m.nextFn m.sums m.closures outFns) "order" [] emptyHeap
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
  let run : (b : UIRModule) -> BeforeSubject UOp.ExtSym.noImports b -> (a : UIRModule) -> LinkedProof PhPostArrays UOp.ExtSym.noImports a -> List DirectTransferStep -> Either DirectError ()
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

pairSum : List (Nat, List (List Ty))
pairSum = [(0, [[i64Ty, i64Ty]])]
arg1 : List BlockArg
arg1 = [MkBlockArg 0 i64Ty Owned]
arg2 : List BlockArg
arg2 = [MkBlockArg 0 i64Ty Owned, MkBlockArg 1 i64Ty Owned]
inputs : List Integer
inputs = the (List Integer) [0, 1, 2, 42, -9]
routeMod : String -> UIRModule -> Tested (UIRModule, Bool)
routeMod label m = do
  src <- fixture ProgramImage label m
  lp <- assertOk (label ++ " link") (checkLinked PhPostArrays noImports m)
  let promoted = promotedCalls (observeCalls m)
                   (replace {p = \m => LinkedProof PhPostArrays noImports m} (sym (callsGraph m)) lp)
  (outD ** returns) <- assertOk (label ++ " route") (routeResults noImports src promoted)
  Right (demandProgram outD, isDirectTransfer returns 1)
eval1 : UIRModule -> String -> List Integer -> Tested (List Integer)
eval1 m name xs = traverse (\x => do
  (v, _) <- evalFn m name [mkVBits W64 Signed x] emptyHeap
  case v of
    (_ ** VBits W64 Signed bits) => Right (interpWord W64 Signed bits)
    other => Left (Refused ("unexpected result in " ++ name) other)) xs
-- (2, x) returning 2 - x (non-commutative: catches swap & wrong slot at x /= 2)
pair2Worker : FnGraph
pair2Worker = MkFnGraph 1 "pair2" (TSum 0) 0
  [ bindNode 1 i64Ty 0 [] (InstConst (CBits W64 Signed 2))
  , bindNode 2 (TSum 0) 0 [1, 0] (InstCon 0 0 FreshCell)
  , (mkTermNode 3 0 [2] InstReturn).node ]
  [ MkRegionNode 0 Nothing RgnFnBody arg1 [] [2] 3 ]
select2Caller : FnGraph
select2Caller = MkFnGraph 0 "select2" i64Ty 0
  [ bindNode 1 TStr 0 [] (InstConst (CStr "pre\n"))
  , bindNode 2 TUnit 0 [1] (extCall SymIoPutStr)
  , bindNode 3 (TSum 0) 0 [0] (InstCall 1)
  , bindNode 4 i64Ty 0 [3] (InstField 0 0 0)
  , bindNode 5 i64Ty 0 [3] (InstField 0 0 1)
  , bindNode 6 i64Ty 0 [4, 5] (InstAlu AluSub)
  , (mkTermNode 7 0 [6] InstReturn).node ]
  [ MkRegionNode 0 Nothing RgnFnBody arg1 [] [2, 3, 4, 5] 7 ]
-- Equal-typed swap: (a, b) -> field 1 - field 0
swapWorker : FnGraph
swapWorker = MkFnGraph 1 "swap_pair" (TSum 0) 0
  [ bindNode 2 (TSum 0) 0 [0, 1] (InstCon 0 0 FreshCell)
  , (mkTermNode 3 0 [2] InstReturn).node ]
  [ MkRegionNode 0 Nothing RgnFnBody arg2 [] [2] 3 ]
diffCaller : FnGraph
diffCaller = MkFnGraph 0 "diff_pair" i64Ty 0
  [ bindNode 2 (TSum 0) 0 [0, 1] (InstCall 1)
  , bindNode 3 i64Ty 0 [2] (InstField 0 0 1)
  , bindNode 4 i64Ty 0 [2] (InstField 0 0 0)
  , bindNode 5 i64Ty 0 [3, 4] (InstAlu AluSub)
  , (mkTermNode 6 0 [5] InstReturn).node ]
  [ MkRegionNode 0 Nothing RgnFnBody arg2 [] [2, 3, 4] 6 ]
-- Legal repeated operand: (x, x) with dual OpField on slot 0 -> (f0a - f0b) + (f0a + f1) = 2x
dupWorker : FnGraph
dupWorker = MkFnGraph 1 "dup_pair" (TSum 0) 0
  [ bindNode 1 (TSum 0) 0 [0, 0] (InstCon 0 0 FreshCell)
  , (mkTermNode 2 0 [1] InstReturn).node ]
  [ MkRegionNode 0 Nothing RgnFnBody arg1 [] [1] 2 ]
sumDupCaller : FnGraph
sumDupCaller = MkFnGraph 0 "sum_dup" i64Ty 0
  [ bindNode 1 (TSum 0) 0 [0] (InstCall 1)
  , bindNode 2 i64Ty 0 [1] (InstField 0 0 0)
  , bindNode 3 i64Ty 0 [1] (InstField 0 0 0)
  , bindNode 4 i64Ty 0 [1] (InstField 0 0 1)
  , bindNode 5 i64Ty 0 [2, 3] (InstAlu AluSub)
  , bindNode 6 i64Ty 0 [2, 4] (InstAlu AluAdd)
  , bindNode 7 i64Ty 0 [5, 6] (InstAlu AluAdd)
  , (mkTermNode 8 0 [7] InstReturn).node ]
  [ MkRegionNode 0 Nothing RgnFnBody arg1 [] [1, 2, 3, 4] 8 ]
-- Two calls to the same callee in one caller must NOT trigger direct transfer
twoCallsCaller : FnGraph
twoCallsCaller = MkFnGraph 0 "two_calls" i64Ty 0
  [ bindNode 1 (TSum 0) 0 [0] (InstCall 1)
  , bindNode 2 (TSum 0) 0 [0] (InstCall 1)
  , bindNode 3 i64Ty 0 [1] (InstField 0 0 0)
  , bindNode 4 i64Ty 0 [1] (InstField 0 0 1)
  , bindNode 5 i64Ty 0 [2] (InstField 0 0 0)
  , bindNode 6 i64Ty 0 [2] (InstField 0 0 1)
  , bindNode 7 i64Ty 0 [3, 4] (InstAlu AluSub)
  , bindNode 8 i64Ty 0 [5, 6] (InstAlu AluSub)
  , bindNode 9 i64Ty 0 [7, 8] (InstAlu AluAdd)
  , (mkTermNode 10 0 [9] InstReturn).node ]
  [ MkRegionNode 0 Nothing RgnFnBody arg1 [] [1, 2, 3, 4, 5, 6] 10 ]
-- Unprojected Unique second field must block direct transfer
linPairSum : List (Nat, List (List Ty))
linPairSum = [(0, [[i64Ty, TSum 1]]), (1, [[i64Ty]])]
linWorker : FnGraph
linWorker = MkFnGraph 1 "lin_pair" (TSum 0) 0
  [ bindNode 2 (TSum 0) 0 [1, 0] (InstCon 0 0 FreshCell)
  , (mkTermNode 3 0 [2] InstReturn).node ]
  [ MkRegionNode 0 Nothing RgnFnBody
      [MkBlockArg 0 (TSum 1) Unique, MkBlockArg 1 i64Ty Owned] [] [2] 3 ]
linCaller : FnGraph
linCaller = MkFnGraph 0 "lin_drop_second" i64Ty 0
  [ bindNode 2 (TSum 0) 0 [0, 1] (InstCall 1)
  , bindNode 3 i64Ty 0 [2] (InstField 0 0 0)
  , (mkTermNode 4 0 [3] InstReturn).node ]
  [ MkRegionNode 0 Nothing RgnFnBody
      [MkBlockArg 0 (TSum 1) Unique, MkBlockArg 1 i64Ty Owned] [] [2, 3] 4 ]
-- Capturing a tracked heap pointer projected from a Borrow caller arg must block direct transfer
borSum : List (Nat, List (List Ty))
borSum = [(0, [[i64Ty, i64Ty]]), (1, [[TSum 2, i64Ty]]), (2, [[i64Ty]])]
borCapCaller : FnGraph
borCapCaller = MkFnGraph 0 "bor_cap" i64Ty 0
  [ bindNode 2 (TSum 2) 0 [0] (InstField 1 0 0)
  , bindNode 3 (TSum 0) 0 [1] (InstCall 1)
  , bindNode 4 i64Ty 0 [3] (InstField 0 0 1)
  , bindNode 5 i64Ty 0 [2] (InstField 2 0 0)
  , bindNode 6 i64Ty 0 [5, 4] (InstAlu AluAdd)
  , (mkTermNode 7 0 [6] InstReturn).node ]
  [ MkRegionNode 0 Nothing RgnFnBody
      [MkBlockArg 0 (TSum 1) Borrow, MkBlockArg 1 i64Ty Owned] [] [2, 3, 4, 5] 7 ]
-- Unprojected multi-step unscheduled crashing pure tree (1 + (10 div x)) must block direct transfer
crashTreeWorker : FnGraph
crashTreeWorker = MkFnGraph 1 "crash_tree_pair" (TSum 0) 0
  [ bindNode 1 i64Ty 0 [] (InstConst (CBits W64 Signed 10))
  , bindNode 2 i64Ty 0 [] (InstConst (CBits W64 Signed 1))
  , bindNode 7 i64Ty 0 [0] (InstGuard GuardNonZero CrashDivisionByZero (MkLoc "division" 1 1))
  , bindNode 3 i64Ty 0 [1, 7] (InstAlu AluEuclidDiv)
  , bindNode 4 i64Ty 0 [2, 3] (InstAlu AluAdd)
  , bindNode 5 (TSum 0) 0 [4, 0] (InstCon 0 0 FreshCell)
  , (mkTermNode 6 0 [5] InstReturn).node ]
  [ MkRegionNode 0 Nothing RgnFnBody arg1 [] [7, 5] 6 ]
crashTreeCaller : FnGraph
crashTreeCaller = MkFnGraph 0 "crash_tree_drop" i64Ty 0
  [ bindNode 1 (TSum 0) 0 [0] (InstCall 1)
  , bindNode 2 i64Ty 0 [1] (InstField 0 0 1)
  , (mkTermNode 3 0 [2] InstReturn).node ]
  [ MkRegionNode 0 Nothing RgnFnBody arg1 [] [1, 2] 3 ]
-- Shared 32-step squaring diamond (x(i+1) = x_i * x_i) must stay O(V+E):
-- pure diamond drops cleanly; diamond rooted in (10 div x) blocks transfer.
mkDiamondNodes : Nat -> Nat -> List UOpNode -> (UOpId, List UOpNode)
mkDiamondNodes cur Z acc = (idAt cur, reverse acc)
mkDiamondNodes cur (S k) acc =
  let nxt = S cur
  in mkDiamondNodes nxt k (bindNode (idAt nxt) i64Ty 0 [idAt cur, idAt cur] (InstAlu AluMul) :: acc)
pureChain : (UOpId, List UOpNode)
pureChain = mkDiamondNodes 0 32 []
pureDiamondWorker : FnGraph
pureDiamondWorker = MkFnGraph 1 "pure_diamond_pair" (TSum 0) 0
  (snd pureChain ++
    [ bindNode 33 (TSum 0) 0 [fst pureChain, 0] (InstCon 0 0 FreshCell)
    , (mkTermNode 34 0 [33] InstReturn).node ])
  [ MkRegionNode 0 Nothing RgnFnBody arg1 [] [33] 34 ]
divChain : (UOpId, List UOpNode)
divChain = mkDiamondNodes 2 32 []
divDiamondWorker : FnGraph
divDiamondWorker = MkFnGraph 1 "div_diamond_pair" (TSum 0) 0
  ( [ bindNode 1 i64Ty 0 [] (InstConst (CBits W64 Signed 10))
    , bindNode 37 i64Ty 0 [0] (InstGuard GuardNonZero CrashDivisionByZero (MkLoc "division" 1 1))
  , bindNode 2 i64Ty 0 [1, 37] (InstAlu AluEuclidDiv) ] ++
    snd divChain ++
    [ bindNode 35 (TSum 0) 0 [fst divChain, 0] (InstCon 0 0 FreshCell)
    , (mkTermNode 36 0 [35] InstReturn).node ])
  [ MkRegionNode 0 Nothing RgnFnBody arg1 [] [37, 35] 36 ]
diamondCaller : FnGraph
diamondCaller = MkFnGraph 0 "diamond_drop" i64Ty 0
  [ bindNode 1 (TSum 0) 0 [0] (InstCall 1)
  , bindNode 2 i64Ty 0 [1] (InstField 0 0 1)
  , (mkTermNode 3 0 [2] InstReturn).node ]
  [ MkRegionNode 0 Nothing RgnFnBody arg1 [] [1, 2] 3 ]
-- Drop Unique field on one switch branch only (arm 0 uses it, arm 1 drops it)
branchSum : List (Nat, List (List Ty))
branchSum = [(0, [[TSum 1, i64Ty], [TSum 1, i64Ty]]), (1, [[i64Ty]])]
branchArgs : List BlockArg
branchArgs = [MkBlockArg 0 (TSum 1) Unique, MkBlockArg 1 i64Ty Owned, MkBlockArg 2 TBool Owned]
branchDropWorker : FnGraph
branchDropWorker = MkFnGraph 1 "branch_drop_w" (TSum 0) 0
  [ (mkTermNode 3 0 [2] (InstSwitch [(1, 1)] 2)).node
  , bindNode 4 (TSum 0) 1 [0, 1] (InstCon 0 0 FreshCell)
  , (mkTermNode 5 1 [4] InstReturn).node
  , bindNode 6 (TSum 0) 2 [0, 1] (InstCon 0 1 FreshCell)
  , (mkTermNode 7 2 [6] InstReturn).node ]
  [ MkRegionNode 0 Nothing RgnFnBody branchArgs [] [] 3
  , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [4] 5
  , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [6] 7 ]
branchDropCaller : FnGraph
branchDropCaller = MkFnGraph 0 "branch_drop_c" i64Ty 0
  [ bindNode 3 (TSum 0) 0 [0, 1, 2] (InstCall 1)
  , bindNode 4 u32Ty 0 [3] InstTag
  , (mkTermNode 5 0 [4] (InstSwitch [(0, 1)] 2)).node
  , bindNode 6 (TSum 1) 1 [3] (InstField 0 0 0)
  , bindNode 7 i64Ty 1 [3] (InstField 0 0 1)
  , bindNode 8 i64Ty 1 [6] (InstField 1 0 0)
  , bindNode 9 i64Ty 1 [7, 8] (InstAlu AluAdd)
  , (mkTermNode 10 1 [9] InstReturn).node
  , bindNode 11 i64Ty 2 [3] (InstField 0 1 1)
  , (mkTermNode 12 2 [11] InstReturn).node ]
  [ MkRegionNode 0 Nothing RgnFnBody branchArgs [] [3, 4] 5
  , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [6, 7, 8] 10
  , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [11] 12 ]

-- End-to-end value-identity controls for (2, x) across x ∈ {0, 1, 2, 42, -9},
-- equal-typed swaps, repeated operands (x, x), and strict pre-call effects.
observePair : Tested String
observePair = do
  (m2, took2) <- routeMod "pair2" (moduleOf 0 pairSum [] [select2Caller, pair2Worker])
  vals2 <- eval1 m2 "select2" inputs
  (_, hEff) <- evalFn m2 "select2" [mkVBits W64 Signed 42] emptyHeap
  assertEq "pair2 computes exact 2 - x across 0,1,2,42,-9 with pre-call output"
        (True, map (\x => 2 - x) inputs, "pre\n")
        (took2, vals2, concat (heapStdout hEff))

observeSwap : Tested String
observeSwap = do
  (mSw, tookSw) <- routeMod "swap_pair" (moduleOf 0 pairSum [] [diffCaller, swapWorker])
  (dFwd, _) <- evalFn mSw "diff_pair" [mkVBits W64 Signed 2, mkVBits W64 Signed 42] emptyHeap
  (dRev, _) <- evalFn mSw "diff_pair" [mkVBits W64 Signed 42, mkVBits W64 Signed 2] emptyHeap
  assertEq "equal-typed swap preserves subtraction sign"
        (True, mkVBits W64 Signed 40, mkVBits W64 Signed (-40))
        (tookSw, dFwd, dRev)

-- The continuation reads x again after passing it as worker parameter 1.
-- Its old id 0 denotes y in that worker, so an identity map is also wrong.
observeCapturedArgument : Tested String
observeCapturedArgument = do
  let caller = MkFnGraph 0 "capture" i64Ty 0
        [ bindNode 2 (TSum 0) 0 [1, 0] (InstCall 1)
        , bindNode 3 i64Ty 0 [2] (InstField 0 0 0)
        , bindNode 4 i64Ty 0 [3, 0] (InstAlu AluSub)
        , (mkTermNode 5 0 [4] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody arg2 [] [2, 3] 5 ]
  (m, moved) <- routeMod "capture" (moduleOf 0 pairSum [] [caller, swapWorker])
  (value, _) <- evalFn m "capture" [mkVBits W64 Signed 2, mkVBits W64 Signed 42] emptyHeap
  assertEq "direct transfer reuses the matching incoming argument" (True, mkVBits W64 Signed 40) (moved, value)

observeDup : Tested String
observeDup = do
  (mDp, tookDp) <- routeMod "dup_pair" (moduleOf 0 pairSum [] [sumDupCaller, dupWorker])
  valsDp <- eval1 mDp "sum_dup" inputs
  assertEq "repeated operand (x, x) and dual slot-0 OpField preserve all occurrences"
        (True, map (\x => x + x) inputs) (tookDp, valsDp)

observeTwoCalls : Tested String
observeTwoCalls = do
  (mTwo, tookTwo) <- routeMod "two_calls" (moduleOf 0 pairSum [] [twoCallsCaller, pair2Worker])
  valsTwo <- eval1 mTwo "two_calls" inputs
  assertEq "two calls to same callee decline transfer and preserve 2*(2 - x)"
        (False, map (\x => 2 * (2 - x)) inputs) (tookTwo, valsTwo)

-- 3-arg cyclic capture permutation: caller [0,1,2] calls worker [1,2,0],
-- worker returns Pair(0 - 1, 2), caller computes (f0 - 0) - (f1 - 2).
observeCyclicCapture : Tested String
observeCyclicCapture = do
  let arg3 = [MkBlockArg 0 i64Ty Owned, MkBlockArg 1 i64Ty Owned, MkBlockArg 2 i64Ty Owned]
      worker = MkFnGraph 1 "cyclic_w" (TSum 0) 0
        [ bindNode 3 i64Ty 0 [0, 1] (InstAlu AluSub)
        , bindNode 4 (TSum 0) 0 [3, 2] (InstCon 0 0 FreshCell)
        , (mkTermNode 5 0 [4] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody arg3 [] [4] 5 ]
      caller = MkFnGraph 0 "cyclic_c" i64Ty 0
        [ bindNode 3 (TSum 0) 0 [1, 2, 0] (InstCall 1)
        , bindNode 4 i64Ty 0 [3] (InstField 0 0 0)
        , bindNode 5 i64Ty 0 [3] (InstField 0 0 1)
        , bindNode 6 i64Ty 0 [4, 0] (InstAlu AluSub)
        , bindNode 7 i64Ty 0 [5, 2] (InstAlu AluSub)
        , bindNode 8 i64Ty 0 [6, 7] (InstAlu AluSub)
        , (mkTermNode 9 0 [8] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody arg3 [] [3, 4, 5] 9 ]
  (m, moved) <- routeMod "cyclic_cap" (moduleOf 0 pairSum [] [caller, worker])
  (v1, _) <- evalFn m "cyclic_c" [mkVBits W64 Signed 2, mkVBits W64 Signed 11, mkVBits W64 Signed 5] emptyHeap
  (v2, _) <- evalFn m "cyclic_c" [mkVBits W64 Signed 100, mkVBits W64 Signed 7, mkVBits W64 Signed 3] emptyHeap
  assertEq "3-arg cyclic capture permutation preserves exact arithmetic"
        (True, mkVBits W64 Signed 7, mkVBits W64 Signed (-193)) (moved, v1, v2)

-- The atom is scheduled in the parent of the arm returning it. Its binding
-- must leave that schedule when the two fresh exits and the atom transfer.
observeBranchCapture : Tested String
observeBranchCapture = do
  let branchTypes = [(0, [[i64Ty], [i64Ty], []])]
      cArgs = [MkBlockArg 0 i64Ty Owned, MkBlockArg 1 i64Ty Owned, MkBlockArg 2 u32Ty Owned]
      wArgs = [MkBlockArg 0 u32Ty Owned, MkBlockArg 1 i64Ty Owned, MkBlockArg 2 i64Ty Owned]
      worker = MkFnGraph 1 "branch_w" (TSum 0) 0
        [ bindNode 8 (TSum 0) 0 [] (InstConst (CAtom 0 2))
        , (mkTermNode 3 0 [0] (InstSwitch [(1, 1), (0, 2)] 3)).node
        , bindNode 4 (TSum 0) 1 [1] (InstCon 0 0 FreshCell), (mkTermNode 5 1 [4] InstReturn).node
        , bindNode 6 (TSum 0) 2 [2] (InstCon 0 1 FreshCell), (mkTermNode 7 2 [6] InstReturn).node
        , (mkTermNode 9 3 [8] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody wArgs [] [8] 3
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [4] 5
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [6] 7
        , MkRegionNode 3 (Just 0) RgnSwitchArm [] [] [] 9 ]
      caller = MkFnGraph 0 "branch_c" i64Ty 0
        [ bindNode 3 (TSum 0) 0 [2, 1, 0] (InstCall 1)
        , bindNode 4 u32Ty 0 [3] InstTag
        , (mkTermNode 5 0 [4] (InstSwitch [(0, 1), (1, 2)] 3)).node
        , bindNode 6 i64Ty 1 [3] (InstField 0 0 0)
        , bindNode 7 i64Ty 1 [6, 0] (InstAlu AluSub)
        , (mkTermNode 8 1 [7] InstReturn).node
        , bindNode 9 i64Ty 2 [3] (InstField 0 1 0)
        , bindNode 10 i64Ty 2 [9, 1] (InstAlu AluSub)
        , (mkTermNode 11 2 [10] InstReturn).node
        , (mkTermNode 12 3 [0] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody cArgs [] [3, 4] 5
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [6] 8
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [9] 11
        , MkRegionNode 3 (Just 0) RgnSwitchArm [] [] [] 12 ]
      src = moduleOf 0 branchTypes [] [caller, worker]
      expected = map (mkVBits W64 Signed) [37, -37, 3]
  (m, moved) <- routeMod "branch_cap" src
  values <- traverse (\g => traverse (\k => map fst (evalFn g "branch_c"
    [mkVBits W64 Signed 3, mkVBits W64 Signed 40, mkVBits W32 Unsigned k] emptyHeap)) [1, 0, 2]) [src, m]
  assertEq "caseArms preserves both arm subtractions and a parent-scheduled atom exit"
        (True, [expected, expected]) (moved, values)

directValueIdentityWitness : Tested (List String)
directValueIdentityWitness = sequence
  [ observePair, observeSwap, observeCapturedArgument, observeCyclicCapture, observeBranchCapture, observeDup, observeTwoCalls
  , assertEq "unprojected Unique second field blocks transfer" False . snd =<< routeMod "lin_drop_second" (moduleOf 0 linPairSum [] [linCaller, linWorker])
  , assertEq "capture projected from Borrow caller arg blocks transfer" False . snd =<< routeMod "bor_cap" (moduleOf 0 borSum [] [borCapCaller, pair2Worker])
  , assertEq "unprojected multi-step unscheduled crash tree blocks transfer" False . snd =<< routeMod "crash_tree_drop" (moduleOf 0 pairSum [] [crashTreeCaller, crashTreeWorker])
  , assertEq "unprojected 32-step pure diamond drops in O(V+E)" True . snd =<< routeMod "pure_diamond_drop" (moduleOf 0 pairSum [] [diamondCaller, pureDiamondWorker])
  , assertEq "unprojected 32-step crashing diamond blocks transfer in O(V+E)" False . snd =<< routeMod "div_diamond_drop" (moduleOf 0 pairSum [] [diamondCaller, divDiamondWorker])
  , assertEq "dropping Unique field on one branch only blocks transfer" False . snd =<< routeMod "branch_drop_unique" (moduleOf 0 branchSum [] [branchDropCaller, branchDropWorker])
  ]

-- Branch-argument permutation & aliasing controls for Perceus.checkUniquenessPromises
uniquenessJumpPermutationWitness : Tested (List String)
uniquenessJumpPermutationWitness = do
  let boxSum = [(0, [[i64Ty]])]
      mkJumpMod : List UOpId -> UIRModule
      mkJumpMod jumpArgs = moduleOf 0 boxSum []
        [ MkFnGraph 0 "jump_perm" TUnit 0
            [ bindNode 2 (TSum 0) 0 [1] (InstCon 0 0 FreshCell)
            , (mkTermNode 3 0 jumpArgs (InstJump 1)).node
            , bindNode 6 TUnit 1 [4] (InstDrop DropFull)
            , bindNode 7 TUnit 1 [5] (InstDrop DropFull)
            , bindNode 8 TUnit 1 [] (InstConst CUnit)
            , (mkTermNode 9 1 [8] InstReturn).node ]
            [ MkRegionNode 0 Nothing RgnFnBody
                [MkBlockArg 0 (TSum 0) Owned, MkBlockArg 1 i64Ty Owned] [(0, 1)] [2] 3
            , MkRegionNode 1 (Just 0) RgnJoin
                [MkBlockArg 4 (TSum 0) Owned, MkBlockArg 5 (TSum 0) Unique] [] [6, 7] 9 ] ]
      mPerm = mkJumpMod [2, 0]
      mAlias = mkJumpMod [2, 2]
  lpPerm <- assertOk "jump_perm link" (checkLinked PhPostMemory noImports mPerm)
  lpAlias <- assertOk "jump_alias link" (checkLinked PhPostMemory noImports mAlias)
  let rejectedPerm = isLeft (checkUniquenessPromises (computeLayouts mPerm targetAppleM6) mPerm lpPerm)
      rejectedAlias = isLeft (checkUniquenessPromises (computeLayouts mAlias targetAppleM6) mAlias lpAlias)
  traverse id
    [ assertEq "permuted non-exclusive argument jumped to Unique join parameter is rejected" True rejectedPerm
    , assertEq "aliased fresh argument jumped twice to (Owned, Unique) is rejected" True rejectedAlias ]

calleeResultChanged : FnGraph -> FnGraph -> FnGraph -> Tested Bool
calleeResultChanged caller old new = do
  linked <- assertOk "callee_sig base link" (checkLinked PhPostArrays noImports (moduleOf 0 [(0, [[i64Ty]])] [] [caller, old]))
  pure (isLeft (checkSameSpaceDelta (UpgradeRefl PhPostArrays) noImports (moduleOf 0 [(0, [[i64Ty]])] [] [caller, old]) linked
               [caller, new] (DeltaKeep (DeltaReplace DeltaNil))))

staleBorrowAndCalleeWitness : Tested (List String)
staleBorrowAndCalleeWitness = do
  let boxSum = [(0, [[i64Ty]])]
      -- Control A: duplicating a Unique parameter invalidates exclusivity before Reset
      mDupReset = moduleOf 0 boxSum []
        [ MkFnGraph 0 "dup_then_reset" (TSum 0) 0
            [ bindNode 1 TUnit 0 [0] InstDup
            , bindNode 2 TReuseTok 0 [0] (InstReset ReleaseFields)
            , bindNode 3 i64Ty 0 [] (InstConst (CBits W64 Signed 7))
            , bindNode 4 (TSum 0) 0 [2, 3] (InstReuse 0 0 RetagCell)
            , (mkTermNode 5 0 [4] InstReturn).node ]
            [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 0) Unique] [] [1, 2, 4] 5 ] ]
      -- Control B: duplicating a Unique parameter invalidates passing it to a Unique callee
      mDupCall = moduleOf 0 boxSum []
        [ MkFnGraph 0 "dup_then_call" TUnit 0
            [ bindNode 1 TUnit 0 [0] InstDup
            , bindNode 2 TUnit 0 [0] (InstCall 1)
            , bindNode 3 TUnit 0 [0] (InstDrop DropFull)
            , bindNode 4 TUnit 0 [] (InstConst CUnit)
            , (mkTermNode 5 0 [4] InstReturn).node ]
            [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 0) Unique] [] [1, 2, 3] 5 ]
        , MkFnGraph 1 "take_uniq" TUnit 0
            [ bindNode 1 TUnit 0 [0] (InstDrop DropFull)
            , bindNode 2 TUnit 0 [] (InstConst CUnit)
            , (mkTermNode 3 0 [2] InstReturn).node ]
            [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 0) Unique] [] [1] 3 ] ]
      -- Control C: changing callee return type while leaving caller untouched fails checkSameSpaceDelta
      caller = MkFnGraph 0 "caller_sig" i64Ty 0
        [ bindNode 1 i64Ty 0 [0] (InstCall 1)
        , (mkTermNode 2 0 [1] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 i64Ty Owned] [] [1] 2 ]
      callee = MkFnGraph 1 "callee_sig" i64Ty 0
        [ (mkTermNode 1 0 [0] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 i64Ty Owned] [] [] 1 ]
      calleeChanged = MkFnGraph 1 "callee_sig" (TSum 0) 0
        [ bindNode 1 (TSum 0) 0 [0] (InstCon 0 0 FreshCell)
        , (mkTermNode 2 0 [1] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 i64Ty Owned] [] [1] 2 ]

  lpDupReset <- assertOk "dup_then_reset link" (checkLinked PhPostMemory noImports mDupReset)
  lpDupCall <- assertOk "dup_then_call link" (checkLinked PhPostMemory noImports mDupCall)
  rejectedCalleeChg <- calleeResultChanged caller callee calleeChanged
  let rejectedDupReset = isLeft (checkUniquenessPromises (computeLayouts mDupReset targetAppleM6) mDupReset lpDupReset)
      rejectedDupCall = isLeft (checkUniquenessPromises (computeLayouts mDupCall targetAppleM6) mDupCall lpDupCall)
  traverse id
    [ assertEq "stale exclusivity after dup before Reset is rejected" True rejectedDupReset
    , assertEq "stale exclusivity after dup before Unique call is rejected" True rejectedDupCall
    , assertEq "changed callee return type with untouched caller is rejected" True rejectedCalleeChg ]

-- The optional reset token buys a new shell even when it is empty.
-- A shared string is harmless, a shared child from either arm is not.
resultOwner : Formation -> Bool -> Tested Bool
resultOwner how spend = do
  let box = TSum 0
      pair = TSum 1
      outer = MkFnGraph 0 "outer" pair 0
        [ bindNode 2 box 0 [0] (InstCall 1)
        , bindNode 3 TUnit 0 [if spend then 1 else 2] (InstDrop DropFull)
        , bindNode 5 TReuseTok 0 [4] (InstReset ReleaseFields)
        , bindNode 6 TStr 0 [] (InstConst (CStr "shared"))
        , bindNode 7 (TSum 1) 0 [5, 6, if spend then 2 else 1] (InstReuse 1 0 (TryReuse 0))
        , (mkTermNode 8 0 [7] (InstTailCall 3)).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 TBool Owned, MkBlockArg 1 box Unique, MkBlockArg 4 pair Owned] [] [2, 3, 5, 7] 8 ]
      choose = MkFnGraph 1 "choose" box 0
        [ (mkTermNode 1 0 [0] (InstSwitch [(1, 1)] 2)).node
        , bindNode 2 i64Ty 1 [] (InstConst (CBits W64 Signed 7))
        , bindNode 3 (TSum 0) 1 [2] (InstCon 0 0 FreshCell), (mkTermNode 4 1 [3] (InstTailCall 2)).node
        , bindNode 5 i64Ty 2 [] (InstConst (CBits W64 Signed 7))
        , bindNode 6 (TSum 0) 2 [5] (InstCon 0 0 how), (mkTermNode 7 2 [6] (InstTailCall 2)).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 TBool Owned] [] [] 1
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [3] 4
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [6] 7 ]
      keep : FnId -> String -> Ty -> OwnershipMode -> FnGraph
      keep fn name ty mode = MkFnGraph fn name ty 0 [ (mkTermNode 1 0 [0] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 ty mode] [] [] 1 ]
      m = moduleOf 0 [(0, [[i64Ty]]), (1, [[TStr, box]])] [] [outer, choose, keep 2 "producer" box Owned, keep 3 "sink" pair Unique]
  lp <- assertOk "result owner link" (checkLinked PhPostMemory noImports m)
  Right (isRight (checkUniquenessPromises (computeLayouts m targetAppleM6) m lp))

-- Each edge pays for an Owned argument. Its continuation can spend
-- that argument as Unique only if both arrivals provide an exclusive cell.
joinOwner : Formation -> Formation -> Tested Bool
joinOwner a b = do
  let choose = MkFnGraph 0 "share_join" (TSum 0) 0
        [ (mkTermNode 1 0 [0] (InstSwitch [(1, 1)] 2)).node
        , bindNode 2 i64Ty 1 [] (InstConst (CBits W64 Signed 7))
        , bindNode 3 (TSum 0) 1 [2] (InstCon 0 0 a), (mkTermNode 4 1 [3] (InstJump 3)).node
        , bindNode 5 i64Ty 2 [] (InstConst (CBits W64 Signed 8))
        , bindNode 6 (TSum 0) 2 [5] (InstCon 0 0 b), (mkTermNode 7 2 [6] (InstJump 3)).node
        , (mkTermNode 9 3 [8] (InstTailCall 1)).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 TBool Owned] [(0, 3)] [] 1
        , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [3] 4
        , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [6] 7
        , MkRegionNode 3 (Just 0) RgnJoin [MkBlockArg 8 (TSum 0) Owned] [] [] 9 ]
      sink = MkFnGraph 1 "sink" (TSum 0) 0 [(mkTermNode 1 0 [0] InstReturn).node]
        [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 0) Unique] [] [] 1]
      m = moduleOf 0 [(0, [[i64Ty]])] [] [choose, sink]
  lp <- assertOk "shared join link" (checkLinked PhPostMemory noImports m)
  Right (isRight (checkUniquenessPromises (computeLayouts m targetAppleM6) m lp))

-- Adversarial double-use through two predecessors jumping to a RgnJoin:
-- arm 2 dups & drops c before jumping to the join targeting a Unique sink,
-- keeping credits balanced (verifyModulePerceus Right) while breaking exclusivity.
joinDoubleUseControl : Tested String
joinDoubleUseControl = do
  let box = [(0, [[i64Ty]])]
      mkMod : Bool -> UIRModule
      mkMod bad =
        let arm = bindNode 7 (TSum 0) 2 [6] (InstCon 0 0 FreshCell) ::
                    (if bad then [bindNode 8 TUnit 2 [7] InstDup, bindNode 9 TUnit 2 [7] (InstDrop DropFull)] else [])
        in moduleOf 0 box []
        [ MkFnGraph 0 "two_pred_dup" (TSum 0) 0
            ([ (mkTermNode 2 0 [0] (InstSwitch [(1, 1)] 2)).node
            , bindNode 3 i64Ty 1 [] (InstConst (CBits W64 Signed 1))
            , bindNode 4 (TSum 0) 1 [3] (InstCon 0 0 FreshCell)
            , (mkTermNode 5 1 [4] (InstJump 3)).node
            , bindNode 6 i64Ty 2 [] (InstConst (CBits W64 Signed 2)) ] ++ arm ++
            [ (mkTermNode 10 2 [7] (InstJump 3)).node
            , (mkTermNode 12 3 [11] (InstTailCall 1)).node ])
            [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 TBool Owned] [(0, 3)] [] 2
            , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [4] 5
            , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] (map (.nodeId) arm) 10
            , MkRegionNode 3 (Just 0) RgnJoin [MkBlockArg 11 (TSum 0) Owned] [] [] 12 ]
        , MkFnGraph 1 "sink" (TSum 0) 0
            [ (mkTermNode 1 0 [0] InstReturn).node ]
            [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 0) Unique] [] [] 1 ] ]
      checkPair : Bool -> Tested (Bool, Bool)
      checkPair bad = do
        let m = mkMod bad
            lays = computeLayouts m targetAppleM6
        lp <- assertOk "two_pred link" (checkLinked PhPostMemory noImports m)
        Right (isRight (verifyModulePerceus lays m lp), isRight (checkUniquenessPromises lays m lp))
  clean <- checkPair False
  duped <- checkPair True
  assertEq "two-predecessor dup+drop stays credit-balanced but fails uniqueness"
        ((True, True), (True, False)) (clean, duped)

-- Both retained paths must leave the tree together. A repeated leaf,
-- a retained ancestor or an early spend keeps a second route to the leaf.
nestedReleaseControl : Tested String
nestedReleaseControl = do
  let sums = [(0, [[i64Ty]]), (1, [[TSum 0, TSum 0]]), (2, [[TSum 1]])]
      sink = MkFnGraph 1 "take_leaf" TUnit 0
        [ bindNode 1 TUnit 0 [0] (InstDrop DropFull), bindNode 2 TUnit 0 [] (InstConst CUnit)
        , (mkTermNode 3 0 [2] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 0) Unique] [] [1] 3 ]
      checkCase : UOpId -> Bool -> Tested Bool
      checkCase other early = do
        let spend = bindNode 6 TUnit 0 [2] (InstCall 1)
            release = bindNode 7 TReuseTok 0 [0] (InstReset ReleaseFields)
            body = [ bindNode 1 (TSum 1) 0 [0] (InstField 2 0 0)
                   , bindNode 2 (TSum 0) 0 [1] (InstField 1 0 0)
                   , bindNode 3 (TSum 0) 0 [1] (InstField 1 0 1)
                   , bindNode 4 TUnit 0 [2] InstDup, bindNode 5 TUnit 0 [other] InstDup ]
                ++ (if early then [spend, release] else [release, spend])
                ++ [bindNode 8 TUnit 0 [7] (InstDrop DropMaybeToken), bindNode 9 TUnit 0 [other] (InstDrop DropFull)]
            tree = MkFnGraph 0 "release_tree" TUnit 0 (body ++ [(mkTermNode 10 0 [6] InstReturn).node])
                     [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 2) Unique] [] (map (.nodeId) body) 10]
            m = moduleOf 0 sums [] [tree, sink]
            lays = computeLayouts m targetAppleM6
        lp <- assertOk "nested release link" (checkLinked PhPostMemory noImports m)
        _ <- assertOk "nested release credits" (verifyModulePerceus lays m lp)
        Right (isRight (checkUniquenessPromises lays m lp))
  outcomes <- sequence [checkCase 3 False, checkCase 2 False, checkCase 1 False, checkCase 3 True]
  assertEq "only disjoint nested fields transfer at release" [True, False, False, False] outcomes

-- W13 localShells shell-vs-nested identity escape control.
shellVsNestedControl : Tested String
shellVsNestedControl = do
  let sums = [(0, [[i64Ty]]), (1, [[TSum 0, i64Ty]])]
      checkCase : Formation -> Bool -> Tested Bool
      checkCase innerForm spendChild = do
        let outer = MkFnGraph 0 "shell_caller" i64Ty 0
              [ bindNode 1 i64Ty 0 [] (InstConst (CBits W64 Signed 7))
              , bindNode 2 (TSum 0) 0 [1] (InstCon 0 0 innerForm)
              , bindNode 3 i64Ty 0 [] (InstConst (CBits W64 Signed 9))
              , bindNode 4 (TSum 1) 0 [2, 3] (InstCon 1 0 FreshCell)
              , bindNode 5 i64Ty 0 [4] (InstCall 1)
              , (mkTermNode 6 0 [5] InstReturn).node ]
              [ MkRegionNode 0 Nothing RgnFnBody [] [] [2, 4, 5] 6 ]
            child = if spendChild then [bindNode 1 (TSum 0) 0 [0] (InstField 1 0 0),
                                        bindNode 3 TUnit 0 [1] (InstCall 2)] else []
            body = bindNode 2 i64Ty 0 [0] (InstField 1 0 1) :: (child ++ [bindNode 4 TUnit 0 [0] (InstDrop DropFull)])
            callee = MkFnGraph 1 "shell_callee" i64Ty 0
              (body ++ [(mkTermNode 5 0 [2] InstReturn).node])
              [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 1) Unique] []
                  (map (.nodeId) body) 5 ]
            sink = MkFnGraph 2 "take_child" TUnit 0
              [ bindNode 1 TUnit 0 [0] (InstDrop DropFull)
              , bindNode 2 TUnit 0 [] (InstConst CUnit)
              , (mkTermNode 3 0 [2] InstReturn).node ]
              [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 0) Unique] [] [1] 3 ]
            m = moduleOf 0 sums [] (if spendChild then [outer, callee, sink] else [outer, callee])
        lp <- assertOk "shell_vs_nested link" (checkLinked PhPostMemory noImports m)
        Right (isRight (checkUniquenessPromises (computeLayouts m targetAppleM6) m lp))
  res <- sequence [checkCase StaticCell False, checkCase StaticCell True, checkCase FreshCell True]
  assertEq "localShells allows static child when only shell is destroyed, refuses nested Unique spend"
        [True, False, True] res

public export
runTailAndPipelineSuite : Tested (List String)
runTailAndPipelineSuite = do
  direct <- directTransferWitness
  identity <- directValueIdentityWitness
  jumpPerm <- uniquenessJumpPermutationWitness
  staleCallee <- staleBorrowAndCalleeWitness
  owner <- assertEq "only results spent as Unique need every returning arm to own its payload"
                    [True, False, True] !(sequence [resultOwner FreshCell True, resultOwner StaticCell True, resultOwner StaticCell False])
  joined <- assertEq "a shared join keeps only credits supplied by every edge"
                     [True, False, False] !(sequence [joinOwner FreshCell FreshCell, joinOwner StaticCell FreshCell, joinOwner FreshCell StaticCell])
  twoPred <- joinDoubleUseControl
  nested <- nestedReleaseControl
  shellNeg <- shellVsNestedControl
  guarded <- divisionWitness
  cells <- promotion
  edges <- mutualCalls mkMutualTailMod
  result <- pipeline mkFullPipelineDemoMod
  Right (direct ++ identity ++ jumpPerm ++ staleCallee ++ owner :: joined :: twoPred :: nested :: shellNeg :: guarded :: cells ++ edges ++ result)
