-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Contract & differential `UOp.Eval` verification suite for Generalized TRMC
||| (`UOp.Pass.TailTrmc` + `UOp.Pass.Tail` + `UOp.Pass.FrameCycles`):
||| - Binary tree `map_tree` (left-heavy, right-heavy, balanced, + 25 PRNG trees):
|||   single-fn `lowerTrmcInFn` AND split-worker `runTailPassWithStats` ->
|||   `runFrameCyclePlanningWithStats` (`verifyFn`, `verifyPerceus`, exact Eval
|||   parity, 0 leaks, 0 non-tail cycles, zero-alloca `__trmc` worker).
||| - In-order side-effect preservation (`map_tree_io` stdout trace parity).
||| - Binary search tree `insert_bst` (mixed hole indices 0 and 2 -> single loop).
||| - Multi-ctor chains (`topId /= botId`) + sibling non-recursive ctors.
||| - FBIP `OpReuse` TRMC (unchanged-field bitmask preservation + hole bit clear).
||| - 4-way mixed switch (base / pure self-tail / unary TRMC / binary TRMC) + idempotence.
||| - Effectful / aliasing / multi-use negative tests (IO after call, Guard after
|||   call, unsafe borrow Drop after call, duplicate call use -> rejected).
module UOp.Pass.TailTrmcTest

import Data.Bits
import Data.List
import Data.Maybe
import System
import UOp.Arena
import UOp.Bits
import UOp.Emit.Driver
import UOp.Eval
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.Pass.FrameCycles
import UOp.Pass.Layout
import UOp.Pass.Pipeline
import UOp.Pass.Rewrite
import UOp.Pass.Tail
import UOp.Pass.TailTrmc

%default total

-- 1. Oracle, verifier, builder, and tree-model helpers

nd : UOpId -> Op -> Ty -> RegionId -> List UOpId -> ArgPayload -> UOpNode
nd i o t r s a = MkUOpNode i o 0 t r s a

rn : RegionId -> Maybe RegionId -> RegionKind -> List UOpId -> List UOpId -> UOpId -> RegionNode
rn = MkRegionNode

assertEq : (Eq a, Show a) => String -> a -> a -> Either String String
assertEq lbl exp act =
  if exp == act then Right ("PASS: " ++ lbl)
  else Left ("FAIL: " ++ lbl ++ "\n  expected: " ++ show exp ++ "\n  actual:   " ++ show act)

assertOk : Show e => String -> Either e a -> Either String a
assertOk _   (Right x) = Right x
assertOk lbl (Left e)  = Left ("FAIL: " ++ lbl ++ " -> " ++ show e)

hasResidualNonTailCycle : UIRModule -> Bool
hasResidualNonTailCycle md =
  let cg = computeCallGraphSccs md
  in any (sccHasIntraNonTail cg) cg.sccs

countOp : Op -> FnGraph -> Nat
countOp o fg = length (filter (\n => n.op == o) fg.nodes)

countHoleKind : HoleKind -> FnGraph -> Nat
countHoleKind hk fg =
  length (filter (\n => n.op == OpHole && n.arg == ArgHole hk) fg.nodes)

countHoleField : FnGraph -> Nat
countHoleField fg =
  length (filter (\n => case (n.op, n.arg) of (OpHole, ArgHole (HoleField _)) => True; _ => False) fg.nodes)

findFn : String -> UIRModule -> Either String FnGraph
findFn nm m = go m.fns
  where
    go : List FnGraph -> Either String FnGraph
    go [] = Left ("missing function " ++ nm)
    go (fg :: rest) = if fg.fnName == nm then Right fg else go rest

evalFn : UIRModule -> String -> List Val -> Heap -> Either String (Val, Heap)
evalFn m fnNm args h = do
  fg <- findFn fnNm m
  case runFn 20000 m.fns fg args h of
    OutReturned v h1 => Right (v, h1)
    OutFault f _     => Left ("eval fault in " ++ fnNm ++ ": " ++ show f)
    OutExited c _    => Left ("eval exit in " ++ fnNm ++ ": " ++ show c)
    OutCrashed c _ _ => Left ("eval crash in " ++ fnNm ++ ": " ++ show c)

i64Ty : Ty
i64Ty = TInt W64 Signed

u32Ty : Ty
u32Ty = TInt W32 Unsigned

treeTy : Ty
treeTy = TSum 1

wrapTy : Ty
wrapTy = TSum 2

-- Sum 1 (Tree): 0=Leaf, 1=Node(l, x, r), 2=Skip(t), 3=Unary(x, r), 4=Wrapped(w), 5=PairWrap(l, w, tag)
-- Sum 2 (Wrap): 0=Box(t), 1=Tag(x)
treeSums : List (Nat, List (List Ty))
treeSums =
  [ (1, [[], [treeTy, i64Ty, treeTy], [treeTy], [i64Ty, treeTy], [wrapTy], [treeTy, treeTy, wrapTy]])
  , (2, [[treeTy], [i64Ty]])
  ]

data SpecTree
  = SLeaf
  | SNode SpecTree Integer SpecTree
  | SSkip SpecTree
  | SUnary Integer SpecTree
  | SWrap SpecTree
  | SPairWrap SpecTree SpecTree Integer

Eq SpecTree where
  SLeaf              == SLeaf              = True
  SNode l1 x1 r1     == SNode l2 x2 r2     = x1 == x2 && l1 == l2 && r1 == r2
  SSkip a            == SSkip b            = a == b
  SUnary x1 r1       == SUnary x2 r2       = x1 == x2 && r1 == r2
  SWrap a            == SWrap b            = a == b
  SPairWrap l1 r1 x1 == SPairWrap l2 r2 x2 = x1 == x2 && l1 == l2 && r1 == r2
  _                  == _                  = False

Show SpecTree where
  show SLeaf             = "L"
  show (SNode l x r)     = "N(" ++ show l ++ "," ++ show x ++ "," ++ show r ++ ")"
  show (SSkip t)         = "S(" ++ show t ++ ")"
  show (SUnary x r)      = "U(" ++ show x ++ "," ++ show r ++ ")"
  show (SWrap t)         = "W(" ++ show t ++ ")"
  show (SPairWrap l r x) = "PW(" ++ show l ++ "," ++ show r ++ "," ++ show x ++ ")"

buildTreeHeap : SpecTree -> Heap -> (Val, Heap)
buildTreeHeap SLeaf h = (VAtom 1 0, h)
buildTreeHeap (SNode l x r) h =
  let (vl, h1) = buildTreeHeap l h
      (vr, h2) = buildTreeHeap r h1
      (a, h3)  = allocCell 1 1 [vl, VBits W64 Signed (maskBits W64 x), vr] h2
  in (VCell a, h3)
buildTreeHeap (SSkip t) h =
  let (vt, h1) = buildTreeHeap t h
      (a, h2)  = allocCell 1 2 [vt] h1
  in (VCell a, h2)
buildTreeHeap (SUnary x r) h =
  let (vr, h1) = buildTreeHeap r h
      (a, h2)  = allocCell 1 3 [VBits W64 Signed (maskBits W64 x), vr] h1
  in (VCell a, h2)
buildTreeHeap (SWrap t) h =
  let (vt, h1) = buildTreeHeap t h
      (wa, h2) = allocCell 2 0 [vt] h1
      (a, h3)  = allocCell 1 4 [VCell wa] h2
  in (VCell a, h3)
buildTreeHeap (SPairWrap l r x) h =
  let (vl, h1) = buildTreeHeap l h
      (vr, h2) = buildTreeHeap r h1
      (ta, h3) = allocCell 2 1 [VBits W64 Signed (maskBits W64 x)] h2
      (a, h4)  = allocCell 1 5 [vl, vr, VCell ta] h3
  in (VCell a, h4)

resolveHoleOrVal : Heap -> Val -> Either String Val
resolveHoleOrVal h (VHole ha) = assertOk "peekHole" (peekHole ha h)
resolveHoleOrVal _ v          = Right v

readTreeVal : Nat -> Heap -> Val -> Either String SpecTree
readTreeVal Z _ _ = Left "readTreeVal depth exceeded"
readTreeVal (S _) _ (VAtom 1 0) = Right SLeaf
readTreeVal (S k) h (VCell a) =
  case lookup a h.cells of
    Just (CellLive _ 1 1 [fl, VBits W64 Signed x, fr]) => do
      vl <- resolveHoleOrVal h fl
      vr <- resolveHoleOrVal h fr
      sl <- readTreeVal k h vl
      sr <- readTreeVal k h vr
      Right (SNode sl (interpBits W64 Signed x) sr)
    Just (CellLive _ 1 2 [ft]) => do
      vt <- resolveHoleOrVal h ft
      st <- readTreeVal k h vt
      Right (SSkip st)
    Just (CellLive _ 1 3 [VBits W64 Signed x, fr]) => do
      vr <- resolveHoleOrVal h fr
      sr <- readTreeVal k h vr
      Right (SUnary (interpBits W64 Signed x) sr)
    Just (CellLive _ 1 4 [fw]) => do
      vw <- resolveHoleOrVal h fw
      case vw of
        VCell wa => case lookup wa h.cells of
          Just (CellLive _ 2 0 [ft]) => do
            vt <- resolveHoleOrVal h ft
            st <- readTreeVal k h vt
            Right (SWrap st)
          _ => Left ("unexpected wrap cell@" ++ show wa)
        _ => Left ("expected wrap cell, got " ++ show vw)
    Just (CellLive _ 1 5 [fl, fr, ft]) => do
      vl <- resolveHoleOrVal h fl
      vr <- resolveHoleOrVal h fr
      vt <- resolveHoleOrVal h ft
      sl <- readTreeVal k h vl
      sr <- readTreeVal k h vr
      case vt of
        VCell ta => case lookup ta h.cells of
          Just (CellLive _ 2 1 [VBits W64 Signed x]) => Right (SPairWrap sl sr (interpBits W64 Signed x))
          _ => Left ("unexpected tag cell@" ++ show ta)
        _ => Left ("expected tag cell, got " ++ show vt)
    _ => Left ("unexpected tree cell@" ++ show a)
readTreeVal _ _ v = Left ("unexpected tree val: " ++ show v)

-- Deterministic tree shapes & PRNG generator (testing-by-search)

mkLeftHeavy : Nat -> SpecTree
mkLeftHeavy Z     = SLeaf
mkLeftHeavy (S k) = SNode (mkLeftHeavy k) (cast (S k)) SLeaf

mkRightHeavy : Nat -> SpecTree
mkRightHeavy Z     = SLeaf
mkRightHeavy (S k) = SNode SLeaf (cast (S k)) (mkRightHeavy k)

mkBalanced : Nat -> Integer -> SpecTree
mkBalanced Z     _ = SLeaf
mkBalanced (S k) v = SNode (mkBalanced k (2 * v)) v (mkBalanced k (2 * v + 1))

nextSeed : Bits64 -> Bits64
nextSeed s = s * 6364136223846793005 + 1442695040888963407

genBinTree : Nat -> Bits64 -> (SpecTree, Bits64)
genBinTree Z     s = (SLeaf, s)
genBinTree (S d) s =
  let s1 = nextSeed s
      k  = prim__and_Bits64 (prim__shr_Bits64 s1 16) 7
  in if k < 2
       then (SLeaf, s1)
       else
         let val : Integer = cast (prim__and_Bits64 (prim__shr_Bits64 s1 24) 63)
             (l, s2) = genBinTree d s1
             (r, s3) = genBinTree d s2
         in (SNode l val r, s3)

genMixedTree : Nat -> Bits64 -> (SpecTree, Bits64)
genMixedTree Z     s = (SLeaf, s)
genMixedTree (S d) s =
  let s1 = nextSeed s
      k  = prim__and_Bits64 (prim__shr_Bits64 s1 16) 7
      val : Integer = cast (prim__and_Bits64 (prim__shr_Bits64 s1 24) 31)
  in if k == 0 then (SLeaf, s1)
     else if k == 1 then let (t, s2) = genMixedTree d s1 in (SSkip t, s2)
     else if k == 2 then let (r, s2) = genMixedTree d s1 in (SUnary val r, s2)
     else let (l, s2) = genMixedTree d s1
              (r, s3) = genMixedTree d s2
          in (SNode l val r, s3)

traceStdout : Heap -> String
traceStdout h = concatMap (\ev => case ev of EvStdout s => s; _ => "") (reverse h.traceRev)

extArg : BuiltinSym -> ArgPayload
extArg bs = ArgExtSym (symId bs) (symName bs)

loc0 : Loc
loc0 = MkLoc "TailTrmcTest.idr" 1 1

-- 2. Test fixtures (binary trees, BST, multi-ctor chains, OpReuse, mixed switch, negatives)

-- Fixture 1: map_tree(t : Borrow Tree) -> Tree
--   Leaf        => Leaf
--   Node l x r  => Node (map_tree l) (x + 1) (map_tree r)
mkMapTreeMod : UIRModule
mkMapTreeMod =
  let fg = MkFnGraph "map_tree" [(treeTy, Borrow)] treeTy 0
        [ nd 0  OpParam  treeTy 0 [] (ArgParamSlot 0 Borrow)
        , nd 1  OpTag    u32Ty  0 [0] ArgNone
        , nd 2  OpSwitch TUnit  0 [1] (ArgSwitch [(0, 1)] 2)
        -- Arm 1: Leaf
        , nd 3  OpConst  treeTy 1 [] (ArgConst (CAtom 1 0))
        , nd 4  OpReturn TUnit  1 [3] ArgNone
        -- Arm 2: Node l x r
        , nd 5  OpField  treeTy 2 [0] (ArgField 1 1 0)
        , nd 6  OpField  i64Ty  2 [0] (ArgField 1 1 1)
        , nd 7  OpField  treeTy 2 [0] (ArgField 1 1 2)
        , nd 8  OpCall   treeTy 2 [5] (ArgCall 0 "map_tree")
        , nd 9  OpConst  i64Ty  2 []  (ArgConst (CBits W64 Signed 1))
        , nd 10 OpAlu    i64Ty  2 [6, 9] (ArgAlu AluAdd)
        , nd 11 OpCall   treeTy 2 [7] (ArgCall 0 "map_tree")
        , nd 12 OpCon    treeTy 2 [8, 10, 11] (ArgCon 1 1 0)
        , nd 13 OpReturn TUnit  2 [12] ArgNone
        ]
        [ rn 0 Nothing  RgnFnBody    [0] [1]                 2
        , rn 1 (Just 0) RgnSwitchArm []  []                  4
        , rn 2 (Just 0) RgnSwitchArm []  [5, 6, 7, 8, 11, 12] 13 ]
  in MkUIRModule "map_tree" treeSums [fg]

-- Fixture 2: map_tree_io(t : Borrow Tree) -> Tree
--   Node l x r => let l' = map_tree_io l; _ = putS x; r' = map_tree_io r in Node l' (x + 1) r'
--   (IO BEFORE final self-call: MUST succeed and preserve exact in-order stdout trace!)
mkMapTreeIoMod : UIRModule
mkMapTreeIoMod =
  let fg = MkFnGraph "map_tree_io" [(treeTy, Borrow)] treeTy 0
        [ nd 0  OpParam   treeTy 0 [] (ArgParamSlot 0 Borrow)
        , nd 1  OpTag     u32Ty  0 [0] ArgNone
        , nd 2  OpSwitch  TUnit  0 [1] (ArgSwitch [(0, 1)] 2)
        , nd 3  OpConst   treeTy 1 [] (ArgConst (CAtom 1 0))
        , nd 4  OpReturn  TUnit  1 [3] ArgNone
        , nd 5  OpField   treeTy 2 [0] (ArgField 1 1 0)
        , nd 6  OpField   i64Ty  2 [0] (ArgField 1 1 1)
        , nd 7  OpField   treeTy 2 [0] (ArgField 1 1 2)
        , nd 8  OpCall    treeTy 2 [5] (ArgCall 0 "map_tree_io")
        , nd 9  OpExtCall TUnit  2 [6] (extArg SymIoPutS)
        , nd 10 OpConst   TStr   2 []  (ArgConst (CStr ","))
        , nd 11 OpExtCall TUnit  2 [10] (extArg SymIoPutStr)
        , nd 12 OpConst   i64Ty  2 []  (ArgConst (CBits W64 Signed 1))
        , nd 13 OpAlu     i64Ty  2 [6, 12] (ArgAlu AluAdd)
        , nd 14 OpCall    treeTy 2 [7] (ArgCall 0 "map_tree_io")
        , nd 15 OpCon     treeTy 2 [8, 13, 14] (ArgCon 1 1 0)
        , nd 16 OpReturn  TUnit  2 [15] ArgNone
        ]
        [ rn 0 Nothing  RgnFnBody    [0] [1]                        2
        , rn 1 (Just 0) RgnSwitchArm []  []                         4
        , rn 2 (Just 0) RgnSwitchArm []  [5, 6, 7, 8, 9, 11, 14, 15] 16 ]
  in MkUIRModule "map_tree_io" treeSums [fg]

-- Fixture 3: insert_bst(k : i64, t : Borrow Tree) -> Tree
--   Leaf => Node Leaf k Leaf
--   Node l x r => if k < x then Node (insert_bst k l) x r (hole=0)
--                 else if x < k then Node l x (insert_bst k r) (hole=2)
--                 else Node l x r
mkInsertBstMod : UIRModule
mkInsertBstMod =
  let fg = MkFnGraph "insert_bst" [(i64Ty, Borrow), (treeTy, Borrow)] treeTy 0
        [ nd 0  OpParam  i64Ty  0 [] (ArgParamSlot 0 Borrow)
        , nd 1  OpParam  treeTy 0 [] (ArgParamSlot 1 Borrow)
        , nd 2  OpTag    u32Ty  0 [1] ArgNone
        , nd 3  OpSwitch TUnit  0 [2] (ArgSwitch [(0, 1)] 2)
        -- Arm 1: Leaf -> Node Leaf k Leaf
        , nd 4  OpConst  treeTy 1 [] (ArgConst (CAtom 1 0))
        , nd 5  OpCon    treeTy 1 [4, 0, 4] (ArgCon 1 1 0)
        , nd 6  OpReturn TUnit  1 [5] ArgNone
        -- Arm 2: Node l x r
        , nd 7  OpField  treeTy 2 [1] (ArgField 1 1 0)
        , nd 8  OpField  i64Ty  2 [1] (ArgField 1 1 1)
        , nd 9  OpField  treeTy 2 [1] (ArgField 1 1 2)
        , nd 10 OpAlu    TBool  2 [0, 8] (ArgAlu AluSLt) -- k < x
        , nd 11 OpSwitch TUnit  2 [10] (ArgSwitch [(1, 3)] 4)
        -- Arm 3: k < x -> Node (insert_bst k l) x r (holeFieldIdx = 0!)
        , nd 12 OpCall   treeTy 3 [0, 7] (ArgCall 0 "insert_bst")
        , nd 13 OpDup    TUnit  3 [9]    ArgNone -- share unchanged right subtree `r`
        , nd 14 OpCon    treeTy 3 [12, 8, 9] (ArgCon 1 1 0)
        , nd 15 OpReturn TUnit  3 [14] ArgNone
        -- Arm 4: check x < k
        , nd 16 OpAlu    TBool  4 [8, 0] (ArgAlu AluSLt) -- x < k
        , nd 17 OpSwitch TUnit  4 [16] (ArgSwitch [(1, 5)] 6)
        -- Arm 5: x < k -> Node l x (insert_bst k r) (holeFieldIdx = 2!)
        , nd 18 OpCall   treeTy 5 [0, 9] (ArgCall 0 "insert_bst")
        , nd 19 OpDup    TUnit  5 [7]    ArgNone -- share unchanged left subtree `l`
        , nd 20 OpCon    treeTy 5 [7, 8, 18] (ArgCon 1 1 0)
        , nd 21 OpReturn TUnit  5 [20] ArgNone
        -- Arm 6: k == x -> rebuild Node l x r (base exit)
        , nd 22 OpDup    TUnit  6 [7]    ArgNone
        , nd 23 OpDup    TUnit  6 [9]    ArgNone
        , nd 24 OpCon    treeTy 6 [7, 8, 9] (ArgCon 1 1 0)
        , nd 25 OpReturn TUnit  6 [24] ArgNone
        ]
        [ rn 0 Nothing  RgnFnBody    [0, 1] [2]           3
        , rn 1 (Just 0) RgnSwitchArm []     [5]           6
        , rn 2 (Just 0) RgnSwitchArm []     [7, 8, 9]     11
        , rn 3 (Just 2) RgnSwitchArm []     [12, 13, 14]  15
        , rn 4 (Just 2) RgnSwitchArm []     []            17
        , rn 5 (Just 4) RgnSwitchArm []     [18, 19, 20]  21
        , rn 6 (Just 4) RgnSwitchArm []     [22, 23, 24]  25 ]
  in MkUIRModule "insert_bst" treeSums [fg]

-- Fixture 4: Multi-ctor chain (`topId /= botId`) + sibling non-recursive ctor + earlier self-call!
--   Leaf       => Leaf
--   Node l x r => let l' = wrap_chain l
--                     r' = wrap_chain r
--                     b  = Box r'         -- botId (Sum 2, ctor 0)
--                     w  = Wrapped b      -- midId (Sum 1, ctor 4)
--                     t  = Tag x          -- later sibling non-recursive OpCon!
--                 in Node l' x w          -- topId (Sum 1, ctor 1), chain = [b, w, top]
mkMultiCtorTreeMod : UIRModule
mkMultiCtorTreeMod =
  let fg = MkFnGraph "wrap_chain" [(treeTy, Borrow)] treeTy 0
        [ nd 0  OpParam  treeTy 0 [] (ArgParamSlot 0 Borrow)
        , nd 1  OpTag    u32Ty  0 [0] ArgNone
        , nd 2  OpSwitch TUnit  0 [1] (ArgSwitch [(0, 1)] 2)
        , nd 3  OpConst  treeTy 1 [] (ArgConst (CAtom 1 0))
        , nd 4  OpReturn TUnit  1 [3] ArgNone
        , nd 5  OpField  treeTy 2 [0] (ArgField 1 1 0)
        , nd 6  OpField  i64Ty  2 [0] (ArgField 1 1 1)
        , nd 7  OpField  treeTy 2 [0] (ArgField 1 1 2)
        , nd 8  OpCall   treeTy 2 [5] (ArgCall 0 "wrap_chain")
        , nd 9  OpCall   treeTy 2 [7] (ArgCall 0 "wrap_chain")
        , nd 10 OpCon    wrapTy 2 [9] (ArgCon 2 0 0)         -- botId: Box(r')
        , nd 11 OpCon    treeTy 2 [10] (ArgCon 1 4 0)        -- midId: Wrapped(Box(r'))
        , nd 12 OpCon    wrapTy 2 [6] (ArgCon 2 1 0)         -- sibling non-rec Tag(x) built AFTER midId
        , nd 13 OpCon    treeTy 2 [8, 11, 12] (ArgCon 1 5 0) -- topId: PairWrap(l', Wrapped(Box(r')), Tag(x))
        , nd 14 OpReturn TUnit  2 [13] ArgNone
        ]
        [ rn 0 Nothing  RgnFnBody    [0] [1]                        2
        , rn 1 (Just 0) RgnSwitchArm []  []                         4
        , rn 2 (Just 0) RgnSwitchArm []  [5, 6, 7, 8, 9, 10, 11, 12, 13] 14 ]
  in MkUIRModule "wrap_chain" treeSums [fg]

-- Fixture 5: FBIP `OpReuse` binary tree TRMC (`map_tree_reuse`, post-Perceus with unchangedMask=6: bits 1&2)
--   Owned Tree: `x` (bit 1) is unchanged, `r'` (bit 2) becomes the TRMC hole so mask MUST become `6 & ~4 = 2`!
mkMapTreeReuseMod : UIRModule
mkMapTreeReuseMod =
  let fg = MkFnGraph "map_tree_reuse" [(treeTy, Owned)] treeTy 0
        [ nd 0  OpParam  treeTy    0 [] (ArgParamSlot 0 Owned)
        , nd 1  OpTag    u32Ty     0 [0] ArgNone
        , nd 2  OpSwitch TUnit     0 [1] (ArgSwitch [(0, 1)] 2)
        -- Arm 1: Leaf (drop owned atom param, return Leaf)
        , nd 3  OpDrop   TUnit     1 [0] (ArgDrop DropFull)
        , nd 4  OpConst  treeTy    1 [] (ArgConst (CAtom 1 0))
        , nd 5  OpReturn TUnit     1 [4] ArgNone
        -- Arm 2: Node l x r -> dup l, dup r, tok = reset t, l' = map l, r' = map r, reuse(mask=6) tok Node(l', x, r')
        , nd 6  OpField  treeTy    2 [0] (ArgField 1 1 0)
        , nd 7  OpField  i64Ty     2 [0] (ArgField 1 1 1)
        , nd 8  OpField  treeTy    2 [0] (ArgField 1 1 2)
        , nd 9  OpDup    TUnit     2 [6] ArgNone
        , nd 10 OpDup    TUnit     2 [8] ArgNone
        , nd 11 OpReset  TReuseTok 2 [0] ArgNone
        , nd 12 OpCall   treeTy    2 [6] (ArgCall 0 "map_tree_reuse")
        , nd 13 OpCall   treeTy    2 [8] (ArgCall 0 "map_tree_reuse")
        , nd 14 OpReuse  treeTy    2 [11, 12, 7, 13] (ArgReuse 1 1 6) -- bit1 (x) + bit2 (r') set
        , nd 15 OpReturn TUnit     2 [14] ArgNone
        ]
        [ rn 0 Nothing  RgnFnBody    [0] [1]                               2
        , rn 1 (Just 0) RgnSwitchArm []  [3]                               5
        , rn 2 (Just 0) RgnSwitchArm []  [6, 7, 8, 9, 10, 11, 12, 13, 14]  15 ]
  in MkUIRModule "map_tree_reuse" treeSums [fg]

-- Fixture 6: 4-way mixed switch (Leaf base, Skip pure self-tail, Unary TRMC, Node binary TRMC)
mkMixedSwitchMod : UIRModule
mkMixedSwitchMod =
  let fg = MkFnGraph "mixed_tree" [(treeTy, Borrow)] treeTy 0
        [ nd 0  OpParam    treeTy 0 [] (ArgParamSlot 0 Borrow)
        , nd 1  OpTag      u32Ty  0 [0] ArgNone
        , nd 2  OpSwitch   TUnit  0 [1] (ArgSwitch [(0, 1), (2, 2), (3, 3)] 4)
        -- Arm 1: Leaf -> return Leaf (base case)
        , nd 3  OpConst    treeTy 1 [] (ArgConst (CAtom 1 0))
        , nd 4  OpReturn   TUnit  1 [3] ArgNone
        -- Arm 2: Skip t -> pure self-tail call mixed_tree(t)
        , nd 5  OpField    treeTy 2 [0] (ArgField 1 2 0)
        , nd 6  OpTailCall TUnit  2 [5] (ArgCall 0 "mixed_tree")
        -- Arm 3: Unary x r -> Unary (x + 10) (mixed_tree r) (single-child TRMC, hole=1)
        , nd 7  OpField    i64Ty  3 [0] (ArgField 1 3 0)
        , nd 8  OpField    treeTy 3 [0] (ArgField 1 3 1)
        , nd 9  OpConst    i64Ty  3 []  (ArgConst (CBits W64 Signed 10))
        , nd 10 OpAlu      i64Ty  3 [7, 9] (ArgAlu AluAdd)
        , nd 11 OpCall     treeTy 3 [8] (ArgCall 0 "mixed_tree")
        , nd 12 OpCon      treeTy 3 [10, 11] (ArgCon 1 3 0)
        , nd 13 OpReturn   TUnit  3 [12] ArgNone
        -- Arm 4: Node l x r -> Node (mixed_tree l) (x + 1) (mixed_tree r) (binary TRMC, hole=2)
        , nd 14 OpField    treeTy 4 [0] (ArgField 1 1 0)
        , nd 15 OpField    i64Ty  4 [0] (ArgField 1 1 1)
        , nd 16 OpField    treeTy 4 [0] (ArgField 1 1 2)
        , nd 17 OpCall     treeTy 4 [14] (ArgCall 0 "mixed_tree")
        , nd 18 OpConst    i64Ty  4 []   (ArgConst (CBits W64 Signed 1))
        , nd 19 OpAlu      i64Ty  4 [15, 18] (ArgAlu AluAdd)
        , nd 20 OpCall     treeTy 4 [16] (ArgCall 0 "mixed_tree")
        , nd 21 OpCon      treeTy 4 [17, 19, 20] (ArgCon 1 1 0)
        , nd 22 OpReturn   TUnit  4 [21] ArgNone
        ]
        [ rn 0 Nothing  RgnFnBody    [0] [1]                     2
        , rn 1 (Just 0) RgnSwitchArm []  []                      4
        , rn 2 (Just 0) RgnSwitchArm []  [5]                     6
        , rn 3 (Just 0) RgnSwitchArm []  [7, 8, 11, 12]          13
        , rn 4 (Just 0) RgnSwitchArm []  [14, 15, 16, 17, 20, 21] 22 ]
  in MkUIRModule "mixed_tree" treeSums [fg]

-- Negative Fixture A: effectful IO call AFTER the recursive call -> MUST NOT TRMC!
mkNegIoAfterMod : UIRModule
mkNegIoAfterMod =
  let fg = MkFnGraph "neg_io_after" [(treeTy, Borrow)] treeTy 0
        [ nd 0  OpParam   treeTy 0 [] (ArgParamSlot 0 Borrow)
        , nd 1  OpTag     u32Ty  0 [0] ArgNone
        , nd 2  OpSwitch  TUnit  0 [1] (ArgSwitch [(0, 1)] 2)
        , nd 3  OpConst   treeTy 1 [] (ArgConst (CAtom 1 0))
        , nd 4  OpReturn  TUnit  1 [3] ArgNone
        , nd 5  OpField   treeTy 2 [0] (ArgField 1 1 0)
        , nd 6  OpField   i64Ty  2 [0] (ArgField 1 1 1)
        , nd 7  OpField   treeTy 2 [0] (ArgField 1 1 2)
        , nd 8  OpCall    treeTy 2 [5] (ArgCall 0 "neg_io_after")
        , nd 9  OpCall    treeTy 2 [7] (ArgCall 0 "neg_io_after")
        , nd 10 OpExtCall TUnit  2 [6] (extArg SymIoPutS) -- EFFECTFUL IO AFTER r'!
        , nd 11 OpCon     treeTy 2 [8, 6, 9] (ArgCon 1 1 0)
        , nd 12 OpReturn  TUnit  2 [11] ArgNone
        ]
        [ rn 0 Nothing  RgnFnBody    [0] [1]                     2
        , rn 1 (Just 0) RgnSwitchArm []  []                      4
        , rn 2 (Just 0) RgnSwitchArm []  [5, 6, 7, 8, 9, 10, 11] 12 ]
  in MkUIRModule "neg_io_after" treeSums [fg]

-- Negative Fixture B: OpGuard (may crash) AFTER recursive call -> MUST NOT TRMC!
mkNegGuardAfterMod : UIRModule
mkNegGuardAfterMod =
  let fg = MkFnGraph "neg_guard_after" [(treeTy, Borrow)] treeTy 0
        [ nd 0  OpParam  treeTy 0 [] (ArgParamSlot 0 Borrow)
        , nd 1  OpTag    u32Ty  0 [0] ArgNone
        , nd 2  OpSwitch TUnit  0 [1] (ArgSwitch [(0, 1)] 2)
        , nd 3  OpConst  treeTy 1 [] (ArgConst (CAtom 1 0))
        , nd 4  OpReturn TUnit  1 [3] ArgNone
        , nd 5  OpField  treeTy 2 [0] (ArgField 1 1 0)
        , nd 6  OpField  i64Ty  2 [0] (ArgField 1 1 1)
        , nd 7  OpField  treeTy 2 [0] (ArgField 1 1 2)
        , nd 8  OpCall   treeTy 2 [7] (ArgCall 0 "neg_guard_after")
        , nd 9  OpGuard  i64Ty  2 [6] (ArgGuard GuardNonZero CrashDivisionByZero loc0)
        , nd 10 OpCon    treeTy 2 [5, 9, 8] (ArgCon 1 1 0)
        , nd 11 OpReturn TUnit  2 [10] ArgNone
        ]
        [ rn 0 Nothing  RgnFnBody    [0] [1]                2
        , rn 1 (Just 0) RgnSwitchArm []  []                 4
        , rn 2 (Just 0) RgnSwitchArm []  [5, 6, 7, 8, 9, 10] 11 ]
  in MkUIRModule "neg_guard_after" treeSums [fg]

-- Negative Fixture C: Unsafe `OpDrop` of borrowed parent cell AFTER recursive call -> MUST NOT TRMC!
mkNegUnsafeDropMod : UIRModule
mkNegUnsafeDropMod =
  let fg = MkFnGraph "neg_unsafe_drop" [(treeTy, Borrow)] treeTy 0
        [ nd 0  OpParam  treeTy 0 [] (ArgParamSlot 0 Borrow)
        , nd 1  OpTag    u32Ty  0 [0] ArgNone
        , nd 2  OpSwitch TUnit  0 [1] (ArgSwitch [(0, 1)] 2)
        , nd 3  OpConst  treeTy 1 [] (ArgConst (CAtom 1 0))
        , nd 4  OpReturn TUnit  1 [3] ArgNone
        , nd 5  OpField  treeTy 2 [0] (ArgField 1 1 0)
        , nd 6  OpField  i64Ty  2 [0] (ArgField 1 1 1)
        , nd 7  OpField  treeTy 2 [0] (ArgField 1 1 2)
        , nd 8  OpCall   treeTy 2 [7] (ArgCall 0 "neg_unsafe_drop")
        , nd 9  OpDrop   TUnit  2 [0] (ArgDrop DropFull) -- drops parent of borrowed `7`!
        , nd 10 OpCon    treeTy 2 [5, 6, 8] (ArgCon 1 1 0)
        , nd 11 OpReturn TUnit  2 [10] ArgNone
        ]
        [ rn 0 Nothing  RgnFnBody    [0] [1]                2
        , rn 1 (Just 0) RgnSwitchArm []  []                 4
        , rn 2 (Just 0) RgnSwitchArm []  [5, 6, 7, 8, 9, 10] 11 ]
  in MkUIRModule "neg_unsafe_drop" treeSums [fg]

-- Negative Fixture D: Duplicate use of recursive result `Node r' x r'` -> MUST NOT TRMC!
mkNegDupUseMod : UIRModule
mkNegDupUseMod =
  let fg = MkFnGraph "neg_dup_use" [(treeTy, Borrow)] treeTy 0
        [ nd 0  OpParam  treeTy 0 [] (ArgParamSlot 0 Borrow)
        , nd 1  OpTag    u32Ty  0 [0] ArgNone
        , nd 2  OpSwitch TUnit  0 [1] (ArgSwitch [(0, 1)] 2)
        , nd 3  OpConst  treeTy 1 [] (ArgConst (CAtom 1 0))
        , nd 4  OpReturn TUnit  1 [3] ArgNone
        , nd 5  OpField  i64Ty  2 [0] (ArgField 1 1 1)
        , nd 6  OpField  treeTy 2 [0] (ArgField 1 1 2)
        , nd 7  OpCall   treeTy 2 [6] (ArgCall 0 "neg_dup_use")
        , nd 8  OpCon    treeTy 2 [7, 5, 7] (ArgCon 1 1 0) -- `7` used TWICE!
        , nd 9  OpReturn TUnit  2 [8] ArgNone
        ]
        [ rn 0 Nothing  RgnFnBody    [0] [1]        2
        , rn 1 (Just 0) RgnSwitchArm []  []         4
        , rn 2 (Just 0) RgnSwitchArm []  [5, 6, 7, 8] 9 ]
  in MkUIRModule "neg_dup_use" treeSums [fg]

-- 3. Differential oracle helpers

checkTreeParity : String -> UIRModule -> UIRModule -> String -> SpecTree -> Either String ()
checkTreeParity lbl modPre modPost fnNm tree = do
  let (inV, h0) = buildTreeHeap tree emptyHeap
  (vPre,  hPre)  <- evalFn modPre  fnNm [inV] h0
  (vPost, hPost) <- evalFn modPost fnNm [inV] h0
  tPre  <- readTreeVal 200 hPre  vPre
  tPost <- readTreeVal 200 hPost vPost
  _ <- assertEq (lbl ++ " tree value parity") tPre tPost
  _ <- assertEq (lbl ++ " stdout trace parity") (traceStdout hPre) (traceStdout hPost)
  hD1 <- assertOk (lbl ++ " drop post output") (dropVal DropFull vPost hPost)
  hD2 <- assertOk (lbl ++ " drop post input")  (dropVal DropFull inV   hD1)
  _ <- assertEq (lbl ++ " 0 heap leaks") 0 hD2.liveAllocCount
  Right ()

checkRandomTrees : String -> (Nat -> Bits64 -> (SpecTree, Bits64)) ->
                   UIRModule -> UIRModule -> String -> Nat -> Bits64 -> Either String ()
checkRandomTrees _ _ _ _ _ Z _ = Right ()
checkRandomTrees lbl gen modPre modPost fnNm (S k) seed = do
  let (tr, seed') = gen 5 seed
  checkTreeParity (lbl ++ "#" ++ show k) modPre modPost fnNm tr
  checkRandomTrees lbl gen modPre modPost fnNm k seed'

-- 4. Full contract & differential suite

public export
runTailTrmcSuite : Either String (List String)
runTailTrmcSuite = do
  -- Test 1: Binary tree `map_tree` — BOTH single-fn `lowerTrmcInFn` AND split-worker `runTailPassWithStats` + `FrameCycles`
  let mMap = mkMapTreeMod
  let ltMap = computeLayouts mMap targetAppleM6
  fgMap0 <- findFn "map_tree" mMap
  -- 1a. Single-fn `lowerTrmcInFn` on binary tree: right call -> OpLoop+OpHole, left call stays intact!
  fgMapSingle <- case lowerTrmcInFn mMap ltMap fgMap0 of
                   Just g  => Right g
                   Nothing => Left "FAIL: lowerTrmcInFn returned Nothing on binary map_tree"
  let mMapSingle = { fns := [fgMapSingle] } mMap
  _ <- assertOk "verify map_tree single-fn TRMC (PhPostTRMC)" (UOp.Pass.Pipeline.verifyModule PhPostTRMC mMapSingle)
  _ <- assertOk "verify map_tree single-fn TRMC (PhPostFrames)" (UOp.Pass.Pipeline.verifyModule PhPostFrames mMapSingle)
  t1a <- assertEq "map_tree single-fn TRMC: 1 OpLoop, 1 left OpCall kept, right OpCall -> HoleRoot/Fill/Field/Take"
           [1, 1, 1, 2, 1, 1]
           [countOp OpLoop fgMapSingle, countOp OpCall fgMapSingle,
            countHoleKind HoleRoot fgMapSingle, countHoleKind HoleFill fgMapSingle,
            countHoleField fgMapSingle, countHoleKind HoleTake fgMapSingle]
  checkTreeParity "map_tree single-fn leaf"        mMap mMapSingle "map_tree" SLeaf
  checkTreeParity "map_tree single-fn left-heavy"  mMap mMapSingle "map_tree" (mkLeftHeavy 12)
  checkTreeParity "map_tree single-fn right-heavy" mMap mMapSingle "map_tree" (mkRightHeavy 12)
  checkTreeParity "map_tree single-fn balanced"    mMap mMapSingle "map_tree" (mkBalanced 4 1)

  -- 1b. Whole-module `runTailPassWithStats` -> `TrmcSplitWorker` (`map_tree` + `map_tree__trmc`)
  let (mMapTail, stMapTail) = runTailPassWithStats mMap ltMap
  _ <- assertOk "verify map_tree split-worker (PhPostTRMC)" (UOp.Pass.Pipeline.verifyModule PhPostTRMC mMapTail)
  _ <- assertOk "verify map_tree split-worker (PhPostFrames)" (UOp.Pass.Pipeline.verifyModule PhPostFrames mMapTail)
  fgMapE <- findFn "map_tree" mMapTail
  fgMapW <- findFn "map_tree__trmc" mMapTail
  t1b <- assertEq "map_tree split-worker: 0 HoleRoot/HoleTake, 1 left OpCall each, musttail __trmc"
           ([1, 2], [0, 0, 1, 1, 1], [0, 0, 1, 2, 1, 1])
           ([stMapTail.trmcLoopsLowered, length mMapTail.fns],
            [countHoleKind HoleRoot fgMapE, countHoleKind HoleTake fgMapE,
             countOp OpCall fgMapE, countHoleField fgMapE, countOp OpTailCall fgMapE],
            [countHoleKind HoleRoot fgMapW, countHoleKind HoleTake fgMapW,
             countOp OpCall fgMapW, countHoleKind HoleFill fgMapW,
             countHoleField fgMapW, countOp OpTailCall fgMapW])
  checkTreeParity "map_tree split leaf"        mMap mMapTail "map_tree" SLeaf
  checkTreeParity "map_tree split left-heavy"  mMap mMapTail "map_tree" (mkLeftHeavy 12)
  checkTreeParity "map_tree split right-heavy" mMap mMapTail "map_tree" (mkRightHeavy 12)
  checkTreeParity "map_tree split balanced"    mMap mMapTail "map_tree" (mkBalanced 4 1)
  checkRandomTrees "map_tree prng" genBinTree  mMap mMapTail "map_tree" 25 0x123456789ABCDEF

  -- 1c. `FrameCycles` interaction on `map_tree` + `map_tree__trmc`:
  --     Left-child non-tail call is frame-stacked (`frameCyclesFound == 1`, 0 non-tail cycles!),
  --     while right-spine TRMC remains `OpTailCall` to `map_tree__trmc__fr` (zero frames!).
  let (mMapFr, stMapFr) = runFrameCyclePlanningWithStats mMapTail ltMap
  _ <- assertOk "verify map_tree post-Frames (PhPostFrames)" (UOp.Pass.Pipeline.verifyModule PhPostFrames mMapFr)
  fgMapFrE <- findFn "map_tree__fr" mMapFr
  fgMapFrW <- findFn "map_tree__trmc__fr" mMapFr
  t1c <- assertEq "map_tree post-Frames: SCC lowered, 0 OpCall in __fr workers, 0 residual non-tail cycles"
           (1, True, 0, 0, False)
           (stMapFr.frameCyclesFound, stMapFr.frameOpsMarked >= 2,
            countOp OpCall fgMapFrE, countOp OpCall fgMapFrW, hasResidualNonTailCycle mMapFr)

  -- Test 2: Side-effect order preservation (`map_tree_io`: IO between left & right calls)
  let mIo = mkMapTreeIoMod
  let ltIo = computeLayouts mIo targetAppleM6
  let (mIoTail, stIo) = runTailPassWithStats mIo ltIo
  _ <- assertOk "verify map_tree_io post-Tail" (UOp.Pass.Pipeline.verifyModule PhPostFrames mIoTail)
  checkTreeParity "map_tree_io balanced"    mIo mIoTail "map_tree_io" (mkBalanced 3 1)
  checkTreeParity "map_tree_io right-heavy" mIo mIoTail "map_tree_io" (mkRightHeavy 8)
  checkTreeParity "map_tree_io left-heavy"  mIo mIoTail "map_tree_io" (mkLeftHeavy 8)
  t2 <- assertEq "map_tree_io: TRMC lowered & exact in-order stdout trace preserved" 1 stIo.trmcLoopsLowered

  -- Test 3: Binary search tree `insert_bst` (single-spine multi-branch with hole=0 & hole=2)
  let mBst = mkInsertBstMod
  let ltBst = computeLayouts mBst targetAppleM6
  let (mBstTail, stBst) = runTailPassWithStats mBst ltBst
  let (mBstFr, stBstFr) = runFrameCyclePlanningWithStats mBstTail ltBst
  _ <- assertOk "verify insert_bst post-Frames" (UOp.Pass.Pipeline.verifyModule PhPostFrames mBstFr)
  fgBst <- findFn "insert_bst" mBstTail
  t3a <- assertEq "insert_bst: single-fn TRMC OpLoop (hole=0 & hole=2), 0 OpCall, 0 FrameCycles"
           [1, 1, 1, 0, 2, 0]
           [stBst.trmcLoopsLowered, length mBstTail.fns, countOp OpLoop fgBst,
            countOp OpCall fgBst, countHoleField fgBst, stBstFr.frameCyclesFound]
  let insertAll : UIRModule -> List Integer -> Either String (SpecTree, Nat)
      insertAll md ks = go ks (VAtom 1 0) emptyHeap
        where
          go : List Integer -> Val -> Heap -> Either String (SpecTree, Nat)
          go [] cur h = do
            tr <- readTreeVal 200 h cur
            h1 <- assertOk "drop bst" (dropVal DropFull cur h)
            Right (tr, h1.liveAllocCount)
          go (k :: rest) cur h = do
            (nxt, h1) <- evalFn md "insert_bst" [VBits W64 Signed (maskBits W64 k), cur] h
            h2 <- assertOk "drop old bst" (dropVal DropFull cur h1)
            go rest nxt h2
  let keys : List Integer = [5, 2, 8, 1, 3, 7, 9, 4, 6, 8, 2]
  (bstPre,  leaksPre)  <- insertAll mBst     keys
  (bstPost, leaksPost) <- insertAll mBstTail keys
  t3b <- assertEq "insert_bst differential Eval parity & 0 leaks" (bstPre, 0, 0) (bstPost, leaksPre, leaksPost)

  -- Test 4: Multi-ctor chain (`topId /= botId`) + sibling non-recursive ctor + earlier self-call
  let mChain = mkMultiCtorTreeMod
  let ltChain = computeLayouts mChain targetAppleM6
  let (mChainTail, stChain) = runTailPassWithStats mChain ltChain
  let (mChainFr, stChainFr) = runFrameCyclePlanningWithStats mChainTail ltChain
  _ <- assertOk "verify wrap_chain post-Tail" (UOp.Pass.Pipeline.verifyModule PhPostTRMC mChainTail)
  _ <- assertOk "verify wrap_chain post-Frames" (UOp.Pass.Pipeline.verifyModule PhPostFrames mChainFr)
  checkTreeParity "wrap_chain balanced"    mChain mChainTail "wrap_chain" (mkBalanced 3 1)
  checkTreeParity "wrap_chain right-heavy" mChain mChainTail "wrap_chain" (mkRightHeavy 6)
  checkTreeParity "wrap_chain left-heavy"  mChain mChainTail "wrap_chain" (mkLeftHeavy 6)
  t4 <- assertEq "wrap_chain multi-ctor TRMC + FrameCycles: lowered, 0 residual cycles, exact parity"
          (1, 1, False) (stChain.trmcLoopsLowered, stChainFr.frameCyclesFound, hasResidualNonTailCycle mChainFr)

  -- Test 5: FBIP `OpReuse` binary-tree TRMC (unchanged bit 1 kept, hole bit 2 cleared, Perceus + Frames valid!)
  let mReuse = mkMapTreeReuseMod
  let ltReuse = computeLayouts mReuse targetAppleM6
  _ <- assertOk "verify map_tree_reuse input Perceus" (UOp.Pass.Pipeline.verifyModulePerceusStrict PhPostMemory mReuse)
  let (mReuseTail, stReuse) = runTailPassWithStats mReuse ltReuse
  _ <- assertOk "verify map_tree_reuse post-Tail (PhPostMemory)" (UOp.Pass.Pipeline.verifyModule PhPostMemory mReuseTail)
  _ <- assertOk "verify map_tree_reuse post-Tail Perceus" (UOp.Pass.Pipeline.verifyModulePerceusStrict PhPostMemory mReuseTail)
  fgReuseE <- findFn "map_tree_reuse" mReuseTail
  fgReuseW <- findFn "map_tree_reuse__trmc" mReuseTail
  let reuseMasksE = mapMaybe (\n => case (n.op, n.arg) of (OpReuse, ArgReuse _ _ m) => Just m; _ => Nothing) fgReuseE.nodes
  let reuseMasksW = mapMaybe (\n => case (n.op, n.arg) of (OpReuse, ArgReuse _ _ m) => Just m; _ => Nothing) fgReuseW.nodes
  let (mReuseFr, stReuseFr) = runFrameCyclePlanningWithStats mReuseTail ltReuse
  _ <- assertOk "verify map_tree_reuse post-Frames" (UOp.Pass.Pipeline.verifyModule PhPostFrames mReuseFr)
  t5 <- assertEq "map_tree_reuse FBIP TRMC: OpReuse preserved, unchanged mask 6->2, Perceus+Frames PASS, 0 residual cycles"
          (1, [2], [2], 1, False)
          (stReuse.trmcLoopsLowered, reuseMasksE, reuseMasksW, stReuseFr.frameCyclesFound, hasResidualNonTailCycle mReuseFr)

  -- Test 6: 4-way mixed switch (base / pure self-tail / unary TRMC / binary TRMC) + idempotence
  let mMix = mkMixedSwitchMod
  let ltMix = computeLayouts mMix targetAppleM6
  let (mMixTail, stMix) = runTailPassWithStats mMix ltMix
  let (mMixIdem, stMixIdem) = runTailPassWithStats mMixTail ltMix
  let (mMixFr, stMixFr) = runFrameCyclePlanningWithStats mMixTail ltMix
  _ <- assertOk "verify mixed_tree post-Tail" (UOp.Pass.Pipeline.verifyModule PhPostTRMC mMixTail)
  _ <- assertOk "verify mixed_tree post-Frames" (UOp.Pass.Pipeline.verifyModule PhPostFrames mMixFr)
  checkRandomTrees "mixed_tree prng" genMixedTree mMix mMixTail "mixed_tree" 20 0xCAFEBABE0001
  t6 <- assertEq "mixed_tree 4-way switch + idempotence + FrameCycles 0 residual cycles"
          (1, 0, True, 1, False)
          (stMix.trmcLoopsLowered, stMixIdem.trmcLoopsLowered, mMixTail == mMixIdem,
           stMixFr.frameCyclesFound, hasResidualNonTailCycle mMixFr)

  -- Test 7: Effectful / unsafe / multi-use negative tests (MUST NOT be turned into TRMC!)
  let negCheck : String -> UIRModule -> Either String Nat
      negCheck nm md = do
        let lt = computeLayouts md targetAppleM6
        fg <- findFn nm md
        let singleRes = lowerTrmcInFn md lt fg
        let (_, st) = runTailPassWithStats md lt
        _ <- assertEq ("negative " ++ nm ++ " lowerTrmcInFn == Nothing") True (isNothing singleRes)
        Right st.trmcLoopsLowered
  nIo    <- negCheck "neg_io_after"    mkNegIoAfterMod
  nGuard <- negCheck "neg_guard_after" mkNegGuardAfterMod
  nDrop  <- negCheck "neg_unsafe_drop" mkNegUnsafeDropMod
  nDup   <- negCheck "neg_dup_use"     mkNegDupUseMod
  t7 <- assertEq "all 4 negative guards reject TRMC (IO-after, Guard-after, UnsafeDrop, DupUse)"
          [0, 0, 0, 0] [nIo, nGuard, nDrop, nDup]

  Right [t1a, t1b, t1c, t2, t3a, t3b, t4, t5, t6, t7]

main : IO ()
main =
  case runTailTrmcSuite of
    Left err => do
      putStrLn err
      exitFailure
    Right msgs => do
      traverse_ putStrLn msgs
      putStrLn ("ALL " ++ show (length msgs) ++ " GENERALIZED TRMC CHECKS PASSED")
