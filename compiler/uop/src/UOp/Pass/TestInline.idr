-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Verification and differential `UOp.Eval` parity suite for `UOp.Pass.Inline`
||| (Guard-leaf, Con-eta, Product-Con join unboxing, `Tag(Where)` bool-switch
||| collapse, injective known-Con join threading, closure specialization,
||| `inlineNonEscapingMemos`, `memoizePureCafs`) and `UOp.Pass.StrWriter`
||| (tail-accumulator & self-recursive `SymStrConcat` -> `TBuilder` + `SymStrPut*`
||| + `SymStrFreeze`).
module UOp.Pass.TestInline

import Data.List
import UOp.Arena
import UOp.Bits
import UOp.Eval
import UOp.ExtSym
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.Pass.Inline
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

i64Ty : Ty
i64Ty = TInt W64 Signed

u32Ty : Ty
u32Ty = TInt W32 Unsigned

pairTy : Ty
pairTy = TSum 0

maybeTy : Ty
maybeTy = TSum 1

closTy : Ty
closTy = TSum 2

testSums : List (Nat, List (List Ty))
testSums =
  [ (0, [[i64Ty, i64Ty]])       -- Pair(a, b)
  , (1, [[], [i64Ty]])          -- Maybe = Nothing | Just i64
  , (2, [[i64Ty]])              -- Clos = AddK i64
  ]

countOp : Op -> FnGraph -> Nat
countOp target fg = length (filter (\nd => nd.op == target) fg.nodes)

findFn : String -> UIRModule -> Either String FnGraph
findFn nm m = go m.fns
  where
    go : List FnGraph -> Either String FnGraph
    go [] = Left ("missing function @" ++ nm)
    go (f :: fs) = if f.fnName == nm then Right f else go fs

evalFn : UIRModule -> String -> List Val -> Heap -> Either String (Val, Heap)
evalFn m nm args h0 = do
  fg <- findFn nm m
  case runFn 512 m.fns fg args h0 of
    OutReturned v h1 => Right (v, h1)
    OutCrashed c _ _ => Left ("eval @" ++ nm ++ " crashed: " ++ show c)
    OutExited c _    => Left ("eval @" ++ nm ++ " exited: " ++ show c)
    OutFault f _     => Left ("eval @" ++ nm ++ " fault: " ++ show f)

-- Fixture 1: Guard-leaf inlining
mkGuardLeafMod : UIRModule
mkGuardLeafMod =
  let safeDiv = MkFnGraph "safe_div" [(i64Ty, Borrow), (i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0 OpParam  0 i64Ty 0 []     (ArgParamSlot 0 Borrow)
        , MkUOpNode 1 OpParam  0 i64Ty 0 []     (ArgParamSlot 1 Borrow)
        , MkUOpNode 2 OpGuard  0 i64Ty 0 [1]    (ArgGuard GuardNonZero CrashDivisionByZero (MkLoc "" 0 0))
        , MkUOpNode 3 OpAlu    0 i64Ty 0 [0, 2] (ArgAlu AluEuclidDiv)
        , MkUOpNode 4 OpReturn 0 TUnit 0 [3]    ArgNone
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [0, 1] [2] 4 ]
      caller = MkFnGraph "main_div" [(i64Ty, Borrow), (i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0 OpParam  0 i64Ty 0 []     (ArgParamSlot 0 Borrow)
        , MkUOpNode 1 OpParam  0 i64Ty 0 []     (ArgParamSlot 1 Borrow)
        , MkUOpNode 2 OpCall   0 i64Ty 0 [0, 1] (ArgCall 0 "safe_div")
        , MkUOpNode 3 OpReturn 0 TUnit 0 [2]    ArgNone
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [0, 1] [2] 3 ]
  in MkUIRModule "main_div" testSums [safeDiv, caller]

-- Fixture 2: OpCon eta-reduction: Pair(Field 0 p, Field 1 p) -> p
mkConEtaMod : UIRModule
mkConEtaMod =
  let idPair = MkFnGraph "id_pair" [(pairTy, Owned)] pairTy 0
        [ MkUOpNode 0 OpParam  0 pairTy 0 []     (ArgParamSlot 0 Owned)
        , MkUOpNode 1 OpField  0 i64Ty  0 [0]    (ArgField 0 0 0)
        , MkUOpNode 2 OpField  0 i64Ty  0 [0]    (ArgField 0 0 1)
        , MkUOpNode 3 OpCon    0 pairTy 0 [1, 2] (ArgCon 0 0 0)
        , MkUOpNode 4 OpReturn 0 TUnit  0 [3]    ArgNone
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [0] [1, 2, 3] 4 ]
  in MkUIRModule "id_pair" testSums [idPair]

-- Fixture 3: Product-Con join unboxing (Rule 4b)
mkProductJoinMod : UIRModule
mkProductJoinMod =
  let fg = MkFnGraph "pick_pair" [(TBool, Borrow), (i64Ty, Borrow), (i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0  OpParam  0 TBool  0 []     (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpParam  0 i64Ty  0 []     (ArgParamSlot 1 Borrow)
        , MkUOpNode 2  OpParam  0 i64Ty  0 []     (ArgParamSlot 2 Borrow)
        , MkUOpNode 3  OpJoin   0 TUnit  0 []     (ArgRegion 1)
        , MkUOpNode 4  OpSwitch 0 TUnit  0 [0]    (ArgSwitch [(1, 2)] 3)
        -- Join r1(p : Pair): return Field 0 p + Field 1 p
        , MkUOpNode 5  OpParam  0 pairTy 1 []     (ArgParamSlot 0 Owned)
        , MkUOpNode 6  OpField  0 i64Ty  1 [5]    (ArgField 0 0 0)
        , MkUOpNode 7  OpField  0 i64Ty  1 [5]    (ArgField 0 0 1)
        , MkUOpNode 8  OpAlu    0 i64Ty  1 [6, 7] (ArgAlu AluAdd)
        , MkUOpNode 9  OpReturn 0 TUnit  1 [8]    ArgNone
        -- Arm r2 (True): Pair(x, y) -> jump r1
        , MkUOpNode 10 OpCon    0 pairTy 2 [1, 2] (ArgCon 0 0 0)
        , MkUOpNode 11 OpJump   0 TUnit  2 [10]   (ArgJump 1)
        -- Arm r3 (False): Pair(y, x) -> jump r1
        , MkUOpNode 12 OpCon    0 pairTy 3 [2, 1] (ArgCon 0 0 0)
        , MkUOpNode 13 OpJump   0 TUnit  3 [12]   (ArgJump 1)
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0, 1, 2] [3]    4
        , MkRegionNode 1 (Just 0) RgnJoin      [5]       [6, 7] 9
        , MkRegionNode 2 (Just 0) RgnSwitchArm []        [10]   11
        , MkRegionNode 3 (Just 0) RgnSwitchArm []        [12]   13
        ]
  in MkUIRModule "pick_pair" testSums [fg]

-- Fixture 4: Tag(Where(...)) boolean switch collapse
mkTagWhereMod : UIRModule
mkTagWhereMod =
  let fg = MkFnGraph "is_just_cond" [(TBool, Borrow), (i64Ty, Borrow)] TBool 0
        [ MkUOpNode 0  OpParam  0 TBool   0 []        (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpParam  0 i64Ty   0 []        (ArgParamSlot 1 Borrow)
        , MkUOpNode 2  OpCon    0 maybeTy 0 [1]       (ArgCon 1 1 0)
        , MkUOpNode 3  OpConst  0 maybeTy 0 []        (ArgConst (CAtom 1 0))
        , MkUOpNode 4  OpWhere  0 maybeTy 0 [0, 2, 3] ArgNone
        , MkUOpNode 5  OpTag    0 u32Ty   0 [4]       ArgNone
        , MkUOpNode 6  OpSwitch 0 TUnit   0 [5]       (ArgSwitch [(1, 1)] 2)
        -- r1: return True
        , MkUOpNode 7  OpConst  0 TBool   1 []        (ArgConst (CBool True))
        , MkUOpNode 8  OpReturn 0 TUnit   1 [7]       ArgNone
        -- r2: return False
        , MkUOpNode 9  OpConst  0 TBool   2 []        (ArgConst (CBool False))
        , MkUOpNode 10 OpReturn 0 TUnit   2 [9]       ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0, 1] [2, 5] 6
        , MkRegionNode 1 (Just 0) RgnSwitchArm []     []     8
        , MkRegionNode 2 (Just 0) RgnSwitchArm []     []     10
        ]
  in MkUIRModule "is_just_cond" testSums [fg]

-- Fixture 5: Injective known-Con join threading (Rule 3)
mkThreadJoinMod : UIRModule
mkThreadJoinMod =
  let fg = MkFnGraph "thread_maybe" [(TBool, Borrow), (i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0  OpParam  0 TBool   0 []      (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpParam  0 i64Ty   0 []      (ArgParamSlot 1 Borrow)
        , MkUOpNode 2  OpJoin   0 TUnit   0 []      (ArgRegion 1)
        , MkUOpNode 3  OpSwitch 0 TUnit   0 [0]     (ArgSwitch [(1, 4)] 5)
        -- Join r1(m : Maybe): switch Tag m { 1 => Field 0 m + 10 | _ => 0 }
        , MkUOpNode 4  OpParam  0 maybeTy 1 []      (ArgParamSlot 0 Owned)
        , MkUOpNode 5  OpTag    0 u32Ty   1 [4]     ArgNone
        , MkUOpNode 6  OpSwitch 0 TUnit   1 [5]     (ArgSwitch [(1, 2)] 3)
        -- Arm r2 (Just): Field 0 m + 10
        , MkUOpNode 7  OpField  0 i64Ty   2 [4]     (ArgField 1 1 0)
        , MkUOpNode 8  OpConst  0 i64Ty   2 []      (ArgConst (CBits W64 Signed 10))
        , MkUOpNode 9  OpAlu    0 i64Ty   2 [7, 8]  (ArgAlu AluAdd)
        , MkUOpNode 10 OpReturn 0 TUnit   2 [9]     ArgNone
        -- Arm r3 (Nothing): 0
        , MkUOpNode 11 OpConst  0 i64Ty   3 []      (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 12 OpReturn 0 TUnit   3 [11]    ArgNone
        -- Arm r4 (True): Just x -> jump r1
        , MkUOpNode 13 OpCon    0 maybeTy 4 [1]     (ArgCon 1 1 0)
        , MkUOpNode 14 OpJump   0 TUnit   4 [13]    (ArgJump 1)
        -- Arm r5 (False): Nothing -> jump r1
        , MkUOpNode 15 OpConst  0 maybeTy 5 []      (ArgConst (CAtom 1 0))
        , MkUOpNode 16 OpJump   0 TUnit   5 [15]    (ArgJump 1)
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0, 1] [2]  3
        , MkRegionNode 1 (Just 0) RgnJoin      [4]    [5]  6
        , MkRegionNode 2 (Just 1) RgnSwitchArm []     [7]  10
        , MkRegionNode 3 (Just 1) RgnSwitchArm []     []   12
        , MkRegionNode 4 (Just 0) RgnSwitchArm []     [13] 14
        , MkRegionNode 5 (Just 0) RgnSwitchArm []     []   16
        ]
  in MkUIRModule "thread_maybe" testSums [fg]

-- Fixture 6: Invariant closure constructor specialization (specializes Clos AddK(k))
mkSpecClosMod : UIRModule
mkSpecClosMod =
  let applyClos = MkFnGraph "apply_clos" [(closTy, Borrow), (i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0 OpParam  0 closTy 0 []     (ArgParamSlot 0 Borrow)
        , MkUOpNode 1 OpParam  0 i64Ty  0 []     (ArgParamSlot 1 Borrow)
        , MkUOpNode 2 OpTag    0 u32Ty  0 [0]    ArgNone
        , MkUOpNode 3 OpSwitch 0 TUnit  0 [2]    (ArgSwitch [(0, 1)] 2)
        , MkUOpNode 4 OpField  0 i64Ty  1 [0]    (ArgField 2 0 0)
        , MkUOpNode 5 OpAlu    0 i64Ty  1 [1, 4] (ArgAlu AluAdd)
        , MkUOpNode 6 OpReturn 0 TUnit  1 [5]    ArgNone
        , MkUOpNode 7 OpUnreachable 0 TUnit 2 [] (ArgUnreachable True)
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0, 1] [2] 3
        , MkRegionNode 1 (Just 0) RgnSwitchArm []     [4] 6
        , MkRegionNode 2 (Just 0) RgnSwitchArm []     []  7
        ]
      -- Recursive loop: sum_with(f, n, acc) = if n == 0 then acc else sum_with(f, n-1, acc + apply_clos(f, n))
      sumWith = MkFnGraph "sum_with" [(closTy, Borrow), (i64Ty, Borrow), (i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0  OpParam    0 closTy 0 []        (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpParam    0 i64Ty  0 []        (ArgParamSlot 1 Borrow)
        , MkUOpNode 2  OpParam    0 i64Ty  0 []        (ArgParamSlot 2 Borrow)
        , MkUOpNode 3  OpConst    0 i64Ty  0 []        (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 4  OpAlu      0 TBool  0 [1, 3]    (ArgAlu AluEq)
        , MkUOpNode 5  OpSwitch   0 TUnit  0 [4]       (ArgSwitch [(1, 1)] 2)
        -- r1: return acc
        , MkUOpNode 6  OpReturn   0 TUnit  1 [2]       ArgNone
        -- r2: step = apply_clos(f, n); tailcall sum_with(f, n-1, acc + step)
        , MkUOpNode 7  OpCall     0 i64Ty  2 [0, 1]    (ArgCall 0 "apply_clos")
        , MkUOpNode 8  OpConst    0 i64Ty  2 []        (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 9  OpAlu      0 i64Ty  2 [1, 8]    (ArgAlu AluSub)
        , MkUOpNode 10 OpAlu      0 i64Ty  2 [2, 7]    (ArgAlu AluAdd)
        , MkUOpNode 11 OpTailCall 0 TUnit  2 [0, 9, 10] (ArgCall 1 "sum_with")
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0, 1, 2] []  5
        , MkRegionNode 1 (Just 0) RgnSwitchArm []        []  6
        , MkRegionNode 2 (Just 0) RgnSwitchArm []        [7] 11
        ]
      entry = MkFnGraph "spec_entry" [(i64Ty, Borrow), (i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0 OpParam  0 i64Ty  0 []        (ArgParamSlot 0 Borrow)
        , MkUOpNode 1 OpParam  0 i64Ty  0 []        (ArgParamSlot 1 Borrow)
        , MkUOpNode 2 OpCon    0 closTy 0 [0]       (ArgCon 2 0 0)
        , MkUOpNode 3 OpConst  0 i64Ty  0 []        (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 4 OpCall   0 i64Ty  0 [2, 1, 3] (ArgCall 1 "sum_with")
        , MkUOpNode 5 OpReturn 0 TUnit  0 [4]       ArgNone
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [0, 1] [2, 4] 5 ]
  in MkUIRModule "spec_entry" testSums [applyClos, sumWith, entry]

-- Fixture 7: Non-escaping memo inlining (`inlineNonEscapingMemos`)
mkNonEscapingMemoMod : UIRModule
mkNonEscapingMemoMod =
  let fg = MkFnGraph "force_local" [(i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0 OpParam     0 i64Ty        0 []     (ArgParamSlot 0 Borrow)
        , MkUOpNode 1 OpMemoDelay 0 (TMemo i64Ty) 0 [0]   (ArgMemoDelay False 1)
        , MkUOpNode 2 OpMemoForce 0 i64Ty        0 [1]    (ArgMemoForce MemoShared (MkLoc "" 0 0))
        , MkUOpNode 3 OpReturn    0 TUnit        0 [2]    ArgNone
        -- r1: memo body(cap) = cap * 3 + 1
        , MkUOpNode 4 OpParam     0 i64Ty        1 []     (ArgParamSlot 0 Owned)
        , MkUOpNode 5 OpConst     0 i64Ty        1 []     (ArgConst (CBits W64 Signed 3))
        , MkUOpNode 6 OpAlu       0 i64Ty        1 [4, 5] (ArgAlu AluMul)
        , MkUOpNode 7 OpConst     0 i64Ty        1 []     (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 8 OpAlu       0 i64Ty        1 [6, 7] (ArgAlu AluAdd)
        , MkUOpNode 9 OpReturn    0 TUnit        1 [8]    ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody [0] [1, 2] 3
        , MkRegionNode 1 (Just 0) RgnMemo   [4] []     9
        ]
  in MkUIRModule "force_local" testSums [fg]

-- Fixture 8: Pure CAF memoization (`memoizePureCafs`)
mkPureCafMod : UIRModule
mkPureCafMod =
  let work = MkFnGraph "work_fn" [(i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0 OpParam  0 i64Ty 0 []     (ArgParamSlot 0 Borrow)
        , MkUOpNode 1 OpConst  0 i64Ty 0 []     (ArgConst (CBits W64 Signed 2))
        , MkUOpNode 2 OpAlu    0 i64Ty 0 [0, 1] (ArgAlu AluMul)
        , MkUOpNode 3 OpReturn 0 TUnit 0 [2]    ArgNone
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [0] [] 3 ]
      caf = MkFnGraph "big_const" [] i64Ty 0
        [ MkUOpNode 0 OpConst  0 i64Ty 0 []  (ArgConst (CBits W64 Signed 21))
        , MkUOpNode 1 OpCall   0 i64Ty 0 [0] (ArgCall 0 "work_fn")
        , MkUOpNode 2 OpReturn 0 TUnit 0 [1] ArgNone
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [] [1] 2 ]
      entry = MkFnGraph "caf_entry" [] i64Ty 0
        [ MkUOpNode 0 OpCall   0 i64Ty 0 []     (ArgCall 1 "big_const")
        , MkUOpNode 1 OpCall   0 i64Ty 0 []     (ArgCall 1 "big_const")
        , MkUOpNode 2 OpAlu    0 i64Ty 0 [0, 1] (ArgAlu AluAdd)
        , MkUOpNode 3 OpReturn 0 TUnit 0 [2]    ArgNone
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [] [0, 1] 3 ]
  in MkUIRModule "caf_entry" testSums [work, caf, entry]

-- Fixture 9: StrWriter Pass 1 — Tail-recursive String accumulator
mkTailAccStrMod : UIRModule
mkTailAccStrMod =
  let rep = MkFnGraph "rep_tail" [(i64Ty, Borrow), (TStr, Borrow), (TStr, Owned)] TStr 0
        [ MkUOpNode 0  OpParam     0 i64Ty 0 []        (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpParam     0 TStr  0 []        (ArgParamSlot 1 Borrow)
        , MkUOpNode 2  OpParam     0 TStr  0 []        (ArgParamSlot 2 Owned)
        , MkUOpNode 3  OpConst     0 i64Ty 0 []        (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 4  OpAlu       0 TBool 0 [0, 3]    (ArgAlu AluEq)
        , MkUOpNode 5  OpSwitch    0 TUnit 0 [4]       (ArgSwitch [(1, 1)] 2)
        -- r1: return acc
        , MkUOpNode 6  OpReturn    0 TUnit 1 [2]       ArgNone
        -- r2: acc1 = SymStrConcat [acc, s]; tailcall rep_tail(n-1, s, acc1)
        , MkUOpNode 7  OpExtCall   0 TStr  2 [2, 1]    (ArgExtSym (symId SymStrConcat) symStrConcat.name)
        , MkUOpNode 8  OpConst     0 i64Ty 2 []        (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 9  OpAlu       0 i64Ty 2 [0, 8]    (ArgAlu AluSub)
        , MkUOpNode 10 OpTailCall  0 TUnit 2 [9, 1, 7] (ArgCall 0 "rep_tail")
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0, 1, 2] []  5
        , MkRegionNode 1 (Just 0) RgnSwitchArm []        []  6
        , MkRegionNode 2 (Just 0) RgnSwitchArm []        [7] 10
        ]
  in MkUIRModule "rep_tail" [] [rep]

-- Fixture 10: StrWriter Pass 2 — Self-recursive StrConcat builder (pre + self + post)
mkSelfRecStrMod : UIRModule
mkSelfRecStrMod =
  let wrap = MkFnGraph "wrap_rec" [(i64Ty, Borrow)] TStr 0
        [ MkUOpNode 0  OpParam     0 i64Ty 0 []        (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpConst     0 i64Ty 0 []        (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 2  OpAlu       0 TBool 0 [0, 1]    (ArgAlu AluEq)
        , MkUOpNode 3  OpSwitch    0 TUnit 0 [2]       (ArgSwitch [(1, 1)] 2)
        -- r1: return "*"
        , MkUOpNode 4  OpConst     0 TStr  1 []        (ArgConst (CStr "*"))
        , MkUOpNode 5  OpReturn    0 TUnit 1 [4]       ArgNone
        -- r2: sub = wrap_rec(n-1); r = "(" ++ sub ++ ")"; return r
        , MkUOpNode 6  OpConst     0 i64Ty 2 []        (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 7  OpAlu       0 i64Ty 2 [0, 6]    (ArgAlu AluSub)
        , MkUOpNode 8  OpCall      0 TStr  2 [7]       (ArgCall 0 "wrap_rec")
        , MkUOpNode 9  OpConst     0 TStr  2 []        (ArgConst (CStr "("))
        , MkUOpNode 10 OpConst     0 TStr  2 []        (ArgConst (CStr ")"))
        , MkUOpNode 11 OpExtCall   0 TStr  2 [9, 8, 10] (ArgExtSym (symId SymStrConcat) symStrConcat.name)
        , MkUOpNode 12 OpReturn    0 TUnit 2 [11]      ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0] []      3
        , MkRegionNode 1 (Just 0) RgnSwitchArm []  []      5
        , MkRegionNode 2 (Just 0) RgnSwitchArm []  [8, 11] 12
        ]
  in MkUIRModule "wrap_rec" [] [wrap]

modTEnv : UIRModule -> TypeEnv
modTEnv = UOp.Pass.Rewrite.moduleTypeEnv

verMod : (ph : Phase) -> UIRModule -> Either VerifyError (VerifiedModule ph)
verMod = UOp.Pass.Pipeline.verifyModule

-- Fixture 11: Pure-arm Switch -> OpWhere if-conversion -> AluMin folding
mkIfConvMinMod : UIRModule
mkIfConvMinMod =
  let fg = MkFnGraph "min_i64" [(i64Ty, Borrow), (i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0 OpParam  0 i64Ty 0 []     (ArgParamSlot 0 Borrow)
        , MkUOpNode 1 OpParam  0 i64Ty 0 []     (ArgParamSlot 1 Borrow)
        , MkUOpNode 2 OpAlu    0 TBool 0 [0, 1] (ArgAlu AluSLt)
        , MkUOpNode 3 OpSwitch 0 TUnit 0 [2]    (ArgSwitch [(1, 1)] 2)
        , MkUOpNode 4 OpReturn 0 TUnit 1 [0]    ArgNone
        , MkUOpNode 5 OpReturn 0 TUnit 2 [1]    ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0, 1] [] 3
        , MkRegionNode 1 (Just 0) RgnSwitchArm []     [] 4
        , MkRegionNode 2 (Just 0) RgnSwitchArm []     [] 5
        ]
  in MkUIRModule "min_i64" [] [fg]

public export
runInlineAndStrWriterSuite : Either String (List String)
runInlineAndStrWriterSuite = do
  -- 1. Guard-leaf inlining
  let m1 = mkGuardLeafMod
  let (m1Out, st1) = inlineModuleWithStats (modTEnv m1) m1
  _ <- assertOk "verify Guard-leaf post-Inline" (verMod PhPostDefunc m1Out)
  fn1 <- findFn "main_div" m1Out
  (v1Pre, _)  <- evalFn m1    "main_div" [VBits W64 Signed 42, VBits W64 Signed 6] emptyHeap
  (v1Post, _) <- evalFn m1Out "main_div" [VBits W64 Signed 42, VBits W64 Signed 6] emptyHeap
  c1 <- assertEq "Inline Guard-leaf inlined safe_div (0 OpCall left) & Eval parity == 7"
          (1, 0, VBits W64 Signed 7, VBits W64 Signed 7)
          (st1.callsInlined, countOp OpCall fn1, v1Pre, v1Post)

  -- 2. OpCon eta-reduction
  let m2 = mkConEtaMod
  let (m2Out, _) = inlineModuleWithStats (modTEnv m2) m2
  _ <- assertOk "verify Con-eta post-Inline" (verMod PhPostDefunc m2Out)
  fn2 <- findFn "id_pair" m2Out
  c2 <- assertEq "Inline Con-eta eliminates redundant Pair(Field 0 p, Field 1 p) (0 OpCon, 0 OpField)"
          (0, 0) (countOp OpCon fn2, countOp OpField fn2)

  -- 3. Product-Con join unboxing (Rule 4b)
  let m3 = mkProductJoinMod
  let (m3Out, st3) = inlineModuleWithStats (modTEnv m3) m3
  _ <- assertOk "verify Product-Join unboxing post-Inline" (verMod PhPostDefunc m3Out)
  fn3 <- findFn "pick_pair" m3Out
  (v3TPre, _)  <- evalFn m3    "pick_pair" [VBool True,  VBits W64 Signed 11, VBits W64 Signed 31] emptyHeap
  (v3TPost, _) <- evalFn m3Out "pick_pair" [VBool True,  VBits W64 Signed 11, VBits W64 Signed 31] emptyHeap
  (v3FPost, _) <- evalFn m3Out "pick_pair" [VBool False, VBits W64 Signed 11, VBits W64 Signed 31] emptyHeap
  c3 <- assertEq "Inline Product-Con join unboxing eliminates Pair boxing (0 OpCon, 0 OpField) & Eval parity == 42"
          (True, 0, 0, VBits W64 Signed 42, VBits W64 Signed 42, VBits W64 Signed 42)
          (st3.joinsSimplified >= 1, countOp OpCon fn3, countOp OpField fn3, v3TPre, v3TPost, v3FPost)

  -- 4. Tag(Where(...)) boolean switch collapse
  let m4 = mkTagWhereMod
  let (m4Out, _) = inlineModuleWithStats (modTEnv m4) m4
  _ <- assertOk "verify Tag(Where) post-Inline" (verMod PhPostDefunc m4Out)
  fn4 <- findFn "is_just_cond" m4Out
  (v4TPre, _)  <- evalFn m4    "is_just_cond" [VBool True,  VBits W64 Signed 9] emptyHeap
  (v4TPost, _) <- evalFn m4Out "is_just_cond" [VBool True,  VBits W64 Signed 9] emptyHeap
  (v4FPost, _) <- evalFn m4Out "is_just_cond" [VBool False, VBits W64 Signed 9] emptyHeap
  c4 <- assertEq "Inline collapseBoolSwitches eliminates Tag(Where) OpSwitch & Eval parity (True/False)"
          (0, VBool True, VBool True, VBool False)
          (countOp OpSwitch fn4, v4TPre, v4TPost, v4FPost)

  -- 5. Injective known-Con join threading (Rule 3)
  let m5 = mkThreadJoinMod
  let (m5Out, st5) = inlineModuleWithStats (modTEnv m5) m5
  _ <- assertOk "verify injective join threading post-Inline" (verMod PhPostDefunc m5Out)
  fn5 <- findFn "thread_maybe" m5Out
  (v5TPre, _)  <- evalFn m5    "thread_maybe" [VBool True,  VBits W64 Signed 5] emptyHeap
  (v5TPost, _) <- evalFn m5Out "thread_maybe" [VBool True,  VBits W64 Signed 5] emptyHeap
  (v5FPost, _) <- evalFn m5Out "thread_maybe" [VBool False, VBits W64 Signed 5] emptyHeap
  c5 <- assertEq "Inline injective known-Con join threading eliminates OpJoin/OpCon/OpField & Eval parity (15/0)"
          (True, 0, 0, 0, VBits W64 Signed 15, VBits W64 Signed 15, VBits W64 Signed 0)
          (st5.joinsSimplified >= 1, countOp OpJoin fn5, countOp OpCon fn5, countOp OpField fn5, v5TPre, v5TPost, v5FPost)

  -- 6. Closure specialization (`specializeInvariantCtors` + arm peeling!)
  let m6 = mkSpecClosMod
  let (m6Out, st6) = inlineModuleWithStats (modTEnv m6) m6
  _ <- assertOk "verify closure specialization post-Inline" (verMod PhPostDefunc m6Out)
  fn6 <- findFn "spec_entry" m6Out
  (v6Pre, _)  <- evalFn m6    "spec_entry" [VBits W64 Signed 10, VBits W64 Signed 4] emptyHeap
  (v6Post, _) <- evalFn m6Out "spec_entry" [VBits W64 Signed 10, VBits W64 Signed 4] emptyHeap
  c6 <- assertEq "Inline closure specialization creates unboxed __sp0 (0 OpCon in entry) & Eval parity == 50"
          (True, 0, VBits W64 Signed 50, VBits W64 Signed 50)
          (st6.specsCreated >= 1, countOp OpCon fn6, v6Pre, v6Post)

  -- 7. Non-escaping memo inlining (`inlineNonEscapingMemos`)
  let m7 = mkNonEscapingMemoMod
  let (m7Out, st7) = inlineModuleWithStats (modTEnv m7) m7
  _ <- assertOk "verify non-escaping memo post-Inline" (verMod PhPostDefunc m7Out)
  fn7 <- findFn "force_local" m7Out
  (v7Pre, _)  <- evalFn m7    "force_local" [VBits W64 Signed 7] emptyHeap
  (v7Post, _) <- evalFn m7Out "force_local" [VBits W64 Signed 7] emptyHeap
  c7 <- assertEq "Inline inlineNonEscapingMemos removes OpMemoDelay + OpMemoForce & Eval parity == 22"
          (1, 0, 0, VBits W64 Signed 22, VBits W64 Signed 22)
          (st7.memosInlined, countOp OpMemoDelay fn7, countOp OpMemoForce fn7, v7Pre, v7Post)

  -- 8. Pure CAF memoization (`memoizePureCafs`)
  let m8 = mkPureCafMod
  let (m8Out, cafCnt) = memoizePureCafs (modTEnv m8) m8
  _ <- assertOk "verify pure CAF post-memoizePureCafs" (verMod PhPostDefunc m8Out)
  cafFn <- findFn "big_const" m8Out
  let hasCafDelay = any (\nd => case (nd.op, nd.arg) of (OpMemoDelay, ArgMemoDelay True _) => True; _ => False) cafFn.nodes
  (v8Pre, _)  <- evalFn m8    "caf_entry" [] emptyHeap
  (v8Post, _) <- evalFn m8Out "caf_entry" [] emptyHeap
  c8 <- assertEq "Inline memoizePureCafs wraps 0-param pure multi-call CAF & Eval parity == 84"
          (1, True, 1, VBits W64 Signed 84, VBits W64 Signed 84)
          (cafCnt, hasCafDelay, countOp OpMemoForce cafFn, v8Pre, v8Post)

  -- 9. StrWriter Pass 1 — Tail-recursive String accumulator + full runMiddleEnd!
  let countExtSym : (BuiltinSym -> Bool) -> FnGraph -> Nat
      countExtSym p fg = length (filter (\nd => case (nd.op, nd.arg) of
        (OpExtCall, ArgExtSym sid nm) => maybe False p (resolveBuiltinSym sid nm)
        _ => False) fg.nodes)
  let m9 = mkTailAccStrMod
  let (m9Out, sw9) = lowerStringWritersWithStats m9
  _ <- assertOk "verify StrWriter tailAcc post-StrWriter" (verMod PhPostDefunc m9Out)
  sw9Fn <- findFn "rep_tail__sw" m9Out
  wr9Fn <- findFn "rep_tail" m9Out
  let hasFreeze9 = countExtSym (== SymStrFreeze) wr9Fn >= 1
  (v9Pre, _)  <- evalFn m9    "rep_tail" [VBits W64 Signed 4, VStr "ab", VStr "!"] emptyHeap
  (v9Post, _) <- evalFn m9Out "rep_tail" [VBits W64 Signed 4, VStr "ab", VStr "!"] emptyHeap
  pipe9 <- assertOk "full runMiddleEnd on StrWriter tailAcc" (runMiddleEnd targetAppleM6 m9)
  c9 <- assertEq "StrWriter tailAcc lowers to TBuilder + SymStrPut* + SymStrFreeze & full pipeline + Eval parity"
          (1, 0, True, 0, True, VStr "!abababab", VStr "!abababab", 1)
          (sw9.tailAccLowered, countExtSym (== SymStrConcat) sw9Fn, countExtSym isStrPutSym sw9Fn >= 1,
           countExtSym (== SymStrConcat) wr9Fn, hasFreeze9, v9Pre, v9Post, pipe9.stats.strWriterStats.tailAccLowered)

  -- 10. StrWriter Pass 2 — Self-recursive StrConcat builder + full runMiddleEnd!
  let m10 = mkSelfRecStrMod
  let (m10Out, sw10) = lowerStringWritersWithStats m10
  _ <- assertOk "verify StrWriter selfRec post-StrWriter" (verMod PhPostDefunc m10Out)
  sw10Fn <- findFn "wrap_rec__sw" m10Out
  wr10Fn <- findFn "wrap_rec" m10Out
  let hasFreeze10 = countExtSym (== SymStrFreeze) wr10Fn >= 1
  (v10Pre, _)  <- evalFn m10    "wrap_rec" [VBits W64 Signed 3] emptyHeap
  (v10Post, _) <- evalFn m10Out "wrap_rec" [VBits W64 Signed 3] emptyHeap
  pipe10 <- assertOk "full runMiddleEnd on StrWriter selfRec" (runMiddleEnd targetAppleM6 m10)
  c10 <- assertEq "StrWriter selfRec lowers to TBuilder + SymStrPut* + SymStrFreeze & full pipeline + Eval parity"
           (1, 0, True, True, VStr "(((*)))", VStr "(((*)))", 1)
           (sw10.selfRecLowered, countExtSym (== SymStrConcat) sw10Fn, countExtSym isStrPutSym sw10Fn >= 2,
            hasFreeze10, v10Pre, v10Post, pipe10.stats.strWriterStats.selfRecLowered)

  -- 11. Pure-arm Switch -> OpWhere if-conversion + Rewrite OpWhere -> AluMin!
  let m11 = mkIfConvMinMod
  let (m11Inl, _) = inlineModuleWithStats (modTEnv m11) m11
  let (m11Rw, _)  = rewriteModuleWithStats m11Inl
  _ <- assertOk "verify if-convert + min post-Rewrite" (verMod PhPostDefunc m11Rw)
  fn11Inl <- findFn "min_i64" m11Inl
  fn11Rw  <- findFn "min_i64" m11Rw
  let hasMin = any (\nd => nd.op == OpAlu && nd.arg == ArgAlu AluMin) fn11Rw.nodes
  (v11Pre, _)  <- evalFn m11   "min_i64" [VBits W64 Signed 9, VBits W64 Signed (-3)] emptyHeap
  (v11Post, _) <- evalFn m11Rw "min_i64" [VBits W64 Signed 9, VBits W64 Signed (-3)] emptyHeap
  c11 <- assertEq "Inline ifConvertPureSwitches + Rewrite Where->AluMin (0 Switch, 0 Where, AluMin, parity == -3)"
           (0, 1, 0, True, VBits W64 Signed (-3), VBits W64 Signed (-3))
           (countOp OpSwitch fn11Inl, countOp OpWhere fn11Inl, countOp OpWhere fn11Rw, hasMin, v11Pre, v11Post)

  Right [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]
