-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Destination passing, frame credits and observable effects on trees.
module UOp.Pass.Test.Tail.Trmc

import Array
import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Check
import UOp.Eval
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Module
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Pass.Destination
import UOp.Pass.ExpandReuse
import UOp.Pass.FrameCredits
import UOp.Pass.FrameCycles
import UOp.Pass.Layout
import UOp.Pass.Tail
import UOp.Pass.Test.Pipeline

%default total
%hide Prelude.count

i64 : Ty
i64 = i64Ty

tree : Ty
tree = TSum 1

-- The wrapper is a distinct sum. A hole in it has a different type from its owner.
trees : List (Nat, List (List Ty))
trees = [(1, [[], [tree,i64,tree], [tree], [i64,tree], [TSum 2], [tree,tree,TSum 2]]),
         (2, [[tree], [i64]])]

data Tree = Leaf | Node Tree Integer Tree | Skip Tree | Unary Integer Tree
          | Wrapped Tree | PairWrap Tree Tree Integer

Eq Tree where
  Leaf == Leaf = True
  Node a x b == Node p y q = a == p && x == y && b == q
  Skip a == Skip b = a == b
  Unary x a == Unary y b = x == y && a == b
  Wrapped a == Wrapped b = a == b
  PairWrap a b x == PairWrap p q y = a == p && b == q && x == y
  _ == _ = False

Show Tree where
  show Leaf = "."
  show (Node l x r) = "(" ++ show l ++ " " ++ show x ++ " " ++ show r ++ ")"
  show (Skip t) = "skip " ++ show t
  show (Unary x t) = "unary " ++ show x ++ " " ++ show t
  show (Wrapped t) = "wrap " ++ show t
  show (PairWrap l r x) = "pair " ++ show l ++ " " ++ show r ++ " " ++ show x

integer : Integer -> Val
integer x = mkVBits W64 Signed x

cell : Nat -> Nat -> List Val -> Heap -> (Val, Heap)
cell s c fields h = let (a,h1) = allocCell s c fields h in ((TSum s ** VCell a), h1)

encode : Tree -> Heap -> (Val, Heap)
encode Leaf h = ((_ ** VPlain 1 0 []),h)
encode (Node l x r) h =
  let (a,h1) = encode l h
      (b,h2) = encode r h1
  in cell 1 1 [a,integer x,b] h2
encode (Skip t) h = let (a,h1) = encode t h in cell 1 2 [a] h1
encode (Unary x t) h = let (a,h1) = encode t h in cell 1 3 [integer x,a] h1
encode (Wrapped t) h =
  let (a,h1) = encode t h
      (b,h2) = cell 2 0 [a] h1
  in cell 1 4 [b] h2
encode (PairWrap l r x) h =
  let (a,h1) = encode l h
      (b,h2) = encode r h1
      (c,h3) = cell 2 1 [integer x] h2
  in cell 1 5 [a,b,c] h3

decode : Nat -> Heap -> Field -> Tested Tree
decode Z _ _ = Left (Broken "cyclic tree")
decode (S n) h field = do
  value <- case field of
    Open a  => assertOk "read initialized destination" (peekHole a h)
    Whole v => Right v
  case value of
    (_ ** VPlain 1 0 []) => Right Leaf
    (_ ** VCell a) => case stateAt a h of
      Right (Live _ (Cell (MkCtorTag 1 1) [l, Whole (_ ** VBits W64 Signed x), r])) =>
        Node <$> decode n h l <*> pure (interpWord W64 Signed x) <*> decode n h r
      Right (Live _ (Cell (MkCtorTag 1 2) [x])) => Skip <$> decode n h x
      Right (Live _ (Cell (MkCtorTag 1 3) [Whole (_ ** VBits W64 Signed x), r])) =>
        Unary (interpWord W64 Signed x) <$> decode n h r
      Right (Live _ (Cell (MkCtorTag 1 4) [Whole (_ ** VCell b)])) => case stateAt b h of
        Right (Live _ (Cell (MkCtorTag 2 0) [x])) => Wrapped <$> decode n h x
        _ => Left (Broken "missing wrapped subtree")
      Right (Live _ (Cell (MkCtorTag 1 5) [l, r, Whole (_ ** VCell b)])) => case stateAt b h of
        Right (Live _ (Cell (MkCtorTag 2 1) [Whole (_ ** VBits W64 Signed x)])) =>
          PairWrap <$> decode n h l <*> decode n h r <*> pure (interpWord W64 Signed x)
        _ => Left (Broken "missing sibling tag")
      _ => Left (Refused "invalid tree cell" a)
    _ => Left (Refused "invalid tree" value)

shapes : Bool -> Nat -> List Tree
shapes _ Z = [Leaf]
shapes mixed (S k) =
  let smaller = shapes mixed k
      nodes = [Node l (cast k - 1) r | l <- smaller, r <- smaller]
      unary = if mixed then map Skip smaller ++ map (Unary 13) smaller else []
  in Leaf :: nodes ++ unary

heavy : Bool -> Nat -> Tree
heavy _ Z = Leaf
heavy left (S n) = let child = heavy left n in
  if left then Node child (cast n) Leaf else Node Leaf (cast n) child

full : Nat -> Integer -> Tree
full Z _ = Leaf
full (S n) x = Node (full n (2*x)) x (full n (2*x+1))

examples : List Tree
examples = heavy True 12 :: heavy False 12 :: full 4 1 :: shapes False 3

-- A range visits the left subtree once and drops the result.
spine : Tree -> Tree
spine (Node l x r) = Node l (x + 1) (spine r)
spine t = t

mapTree : Tree -> Tree
mapTree (Node l x r) = Node (mapTree l) (x+1) (mapTree r)
mapTree (Skip t) = mapTree t
mapTree (Unary x t) = Unary (x+10) (mapTree t)
mapTree _ = Leaf

wrapTree : Tree -> Tree
wrapTree (Node l x r) = PairWrap (wrapTree l) (Wrapped (wrapTree r)) x
wrapTree _ = Leaf

recycledTree : Tree -> Tree
recycledTree (Node l x r) = Node (recycledTree l) x (Unary x (recycledTree r))
recycledTree _ = Leaf

inorder : Tree -> String
inorder (Node l x r) = inorder l ++ show x ++ "," ++ inorder r
inorder _ = ""

insertKey : Integer -> Tree -> Tree
insertKey key (Node l x r) =
  if key < x then Node (insertKey key l) x r
  else if x < key then Node l x (insertKey key r) else Node l x r
insertKey key _ = Node Leaf key Leaf

joinSingleSpec : Tree -> Tree
joinSingleSpec (Unary 34 t) = Unary 99 (joinSingleSpec t)
joinSingleSpec (Unary x t) = Unary (x + 1) (joinSingleSpec t)
joinSingleSpec _ = Leaf

joinSplitSpec : Tree -> Tree
joinSplitSpec (Node l 0 r) = Node (joinSplitSpec l) 99 (joinSplitSpec r)
joinSplitSpec (Node l x r) = Node (joinSplitSpec l) (x + 1) (joinSplitSpec r)
joinSplitSpec _ = Leaf

arm : RegionId -> RegionId -> List UOpId -> UOpId -> RegionNode
arm id parent = MkRegionNode id (Just parent) RgnSwitchArm [] []

ret : UOpId -> RegionId -> UOpId -> UOpNode
ret u r v = (mkTermNode u r [v] InstReturn).node

switch : UOpId -> RegionId -> UOpId -> List (Integer, RegionId) -> RegionId -> UOpNode
switch u r v keys other = (mkTermNode u r [v] (InstSwitch keys other)).node

tag : UOpId -> UOpId -> UOpNode
tag u v = bindNode u (TInt W32 Unsigned) 0 [v] InstTag

field : UOpId -> Ty -> RegionId -> UOpId -> Nat -> Nat -> UOpNode
field u t r base cid ix = bindNode u t r [base] (InstField 1 cid ix)

node : UOpId -> RegionId -> UOpId -> UOpId -> UOpId -> UOpNode
node u r l x y = bindNode u (TSum 1) r [l,x,y] (InstCon 1 1 FreshCell)

inc : RegionId -> UOpId -> UOpId -> UOpId -> Integer -> List UOpNode
inc r x c y n = [recipeNode c r (PKConst (CBits W64 Signed n)), recipeNode y r (PKAlu AluAdd i64 [x,c])]

call : UOpId -> RegionId -> UOpId -> UOpNode
call u r v = bindNode u tree r [v] (InstCall 0) {result=Refl}

-- A single shared input graph varies only the statements at the recursive cut.
data Walk = MapNodes | InRange | PrintNodes | WrapNodes | Mixed | Recycle Bits64 | RecycleOuter
          | LateSibling | LateIO | LateGuard | LateDrop | Duplicate

wrapNodes : List UOpNode
wrapNodes =
  [call 8 2 5, call 9 2 7, bindNode 10 (TSum 2) 2 [9] (InstCon 2 0 FreshCell),
   bindNode 11 (TSum 1) 2 [10] (InstCon 1 4 FreshCell),
   bindNode 12 (TSum 2) 2 [6] (InstCon 2 1 FreshCell),
   bindNode 13 (TSum 1) 2 [8,11,12] (InstCon 1 5 FreshCell)]

resetInput : List UOpNode
resetInput =
  [bindNode 8 TUnit 2 [5] InstDup, bindNode 9 TUnit 2 [7] InstDup,
   bindNode 10 TReuseTok 2 [0] (InstReset ReleaseFields), call 11 2 5, call 12 2 7]

suffix : Walk -> (List UOpNode, List UOpId, UOpId)
suffix PrintNodes =
  (inc 2 6 12 13 1 ++ [call 8 2 5, bindNode 9 TUnit 2 [6] (InstExtCall (BuiltinCall SymIoPutS)),
    recipeNode 10 2 (PKConst (CStr ",")), bindNode 11 TUnit 2 [10] (InstExtCall (BuiltinCall SymIoPutStr)),
    call 14 2 7, node 15 2 8 13 14], [8,9,11,14,15],15)
suffix WrapNodes = (wrapNodes,[8,12,9,10,11,13],13)
suffix LateSibling = (wrapNodes,[8,9,10,11,12,13],13)
suffix (Recycle mask) =
  (resetInput ++ [bindNode 13 (TSum 1) 2 [10,11,6,12] (InstReuse 1 1 (TryReuse mask))],
   [8,9,10,11,12,13],13)
suffix RecycleOuter =
  (resetInput ++ [bindNode 13 (TSum 1) 2 [6,12] (InstCon 1 3 FreshCell),
   bindNode 14 (TSum 1) 2 [10,11,6,13] (InstReuse 1 1 (TryReuse 2))], [8,9,10,11,12,13,14],14)
suffix LateIO =
  ([call 8 2 5, call 9 2 7, bindNode 10 TUnit 2 [6] (InstExtCall (BuiltinCall SymIoPutS)),
    node 11 2 8 6 9], [8,9,10,11],11)
suffix LateGuard =
  ([bindNode 27 TUnit 2 [5] InstDup, call 8 2 7, bindNode 9 i64 2 [6] (InstGuard GuardNonZero CrashDivisionByZero (MkLoc "walk" 1 1)),
    node 10 2 5 9 8], [27,8,9,10],10)
suffix LateDrop =
  ([bindNode 27 TUnit 2 [5] InstDup, bindNode 28 TUnit 2 [7] InstDup, call 8 2 7, bindNode 9 TUnit 2 [0] (InstDrop DropFull),
    node 10 2 5 6 8], [27,28,8,9,10],10)
suffix Duplicate = ([call 8 2 7, bindNode 27 TUnit 2 [8] InstDup, node 9 2 8 6 8], [8,27,9],9)
suffix InRange =
  (inc 2 6 9 10 1 ++ [recipeNode 27 2 (PKConst (CBits W64 Signed 1)), bindNode 28 TUnit 2 [5] InstDup,
    bindNode 8 TUnit 2 [27] (InstRange AxisLoop 3), call 11 2 7, node 12 2 5 10 11,
    call 17 3 5, bindNode 18 TUnit 3 [17] (InstDrop DropFull), recipeNode 19 3 (PKConst CUnit), ret 20 3 19], [28,8,11,12],12)
suffix _ = (inc 2 6 9 10 1 ++ [call 8 2 5, call 11 2 7, node 12 2 8 10 11], [8,11,12],12)

crashOnSkip : List RegionNode -> (List (Integer,RegionId), List UOpNode, List RegionNode)
crashOnSkip rs = ([(1,2),(2,4)], [(mkTermNode 30 4 [] (InstCrash CrashDivisionByZero loc0)).node],
                  arm 4 0 [] 30 :: rs)

walk : Walk -> UIRModule
walk which =
  let (ns,spine,out) = suffix which
      mode = case which of
        Recycle _ => Owned
        RecycleOuter => Owned
        LateDrop => Owned
        _ => Borrow
      (extra,leaf) = the (List UOpNode, List UOpId) $ case mode of
        Owned => ([bindNode 16 TUnit 1 [0] (InstDrop DropFull)], [16])
        _ => ([], [])
      (keys,arms,regions) = the (List (Integer,RegionId), List UOpNode, List RegionNode) $ case which of
        Mixed => ([(1,2),(2,3),(3,4)],
          [field 17 tree 3 0 2 0, (mkTermNode 18 3 [17] (InstTailCall 0)).node,
           field 19 i64 4 0 3 0, field 20 tree 4 0 3 1] ++ inc 4 19 21 22 10 ++
          [call 23 4 20, bindNode 24 (TSum 1) 4 [22,23] (InstCon 1 3 FreshCell), ret 25 4 24],
          [arm 3 0 [17] 18, arm 4 0 [19,20,23,24] 25])
        InRange => crashOnSkip [MkRegionNode 3 (Just 2) RgnRangeBody [MkBlockArg 29 i64 Borrow] [] [17,18] 20]
        MapNodes => crashOnSkip []
        _ => ([(1,2)], [], [])
      graph = MkFnGraph 0 "walk" tree 0
        ([tag 1 0, switch 2 0 1 keys 1, recipeNode 3 1 (PKConst (CAtom 1 0)), ret 4 1 3,
          field 5 tree 2 0 1 0, field 6 i64 2 0 1 1, field 7 tree 2 0 1 2]
          ++ extra ++ ns ++ [ret 26 2 out] ++ arms)
        ([MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 tree mode] [] [1] 2,
          arm 1 0 leaf 4, arm 2 0 ([5,6,7] ++ spine) 26] ++ regions)
  in moduleOf 0 trees [] [graph]

-- Retain the unchanged subtree before the recursive call.
insertTree : UIRModule
insertTree = moduleOf 0 trees [] [MkFnGraph 0 "insert" tree 0
  [tag 2 1, switch 3 0 2 [(1,2)] 1,
   recipeNode 4 1 (PKConst (CAtom 1 0)), node 5 1 4 0 4, ret 6 1 5,
   field 7 tree 2 1 1 0, field 8 i64 2 1 1 1, field 9 tree 2 1 1 2,
   recipeNode 10 2 (PKAlu AluSLt TBool [0,8]), switch 11 2 10 [(1,3)] 4,
   bindNode 12 tree 3 [0,7] (InstCall 0) {result=Refl}, bindNode 13 TUnit 3 [9] InstDup,
   node 14 3 12 8 9, ret 15 3 14,
   recipeNode 16 4 (PKAlu AluSLt TBool [8,0]), switch 17 4 16 [(1,5)] 6,
   bindNode 18 tree 5 [0,9] (InstCall 0) {result=Refl}, bindNode 19 TUnit 5 [7] InstDup,
   node 20 5 7 8 18, ret 21 5 20,
   bindNode 22 TUnit 6 [7] InstDup, bindNode 23 TUnit 6 [9] InstDup,
   node 24 6 7 8 9, ret 25 6 24]
  [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 i64 Borrow, MkBlockArg 1 tree Borrow] [] [2] 3,
   arm 1 0 [5] 6, arm 2 0 [7,8,9] 11, arm 3 2 [13,12,14] 15, arm 4 2 [] 17,
   arm 5 4 [19,18,20] 21, arm 6 4 [22,23,24] 25]]

-- Minimal `showLitString`-shaped TRMC function: literal arm and fallback RgnJoin
-- both wrap a recursive self-call, while the base arm jumps to a root-declared RgnJoin.
joinSingle : UIRModule
joinSingle = moduleOf 0 trees [] [MkFnGraph 0 "joinSingle" tree 0
  [tag 1 0, switch 2 0 1 [(3,2)] 1,
   (mkTermNode 3 1 [] (InstJump 5)).node,
   field 4 i64 2 0 3 0, field 5 tree 2 0 3 1, switch 6 2 4 [(34,3)] 4,
   recipeNode 7 3 (PKConst (CBits W64 Signed 99)), call 8 3 5,
   bindNode 9 tree 3 [7,8] (InstCon 1 3 FreshCell), ret 10 3 9,
   (mkTermNode 11 4 [] (InstJump 6)).node,
   recipeNode 12 5 (PKConst (CAtom 1 0)), ret 13 5 12,
   recipeNode 14 6 (PKConst (CBits W64 Signed 1)),
   recipeNode 15 6 (PKAlu AluAdd i64 [4,14]), call 16 6 5,
   bindNode 17 tree 6 [15,16] (InstCon 1 3 FreshCell), ret 18 6 17]
  [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 tree Borrow] [(1,5)] [1] 2,
   arm 1 0 [] 3,
   MkRegionNode 2 (Just 0) RgnSwitchArm [] [(2,6)] [4,5] 6,
   arm 3 2 [8,9] 10,
   arm 4 2 [] 11,
   MkRegionNode 5 (Just 0) RgnJoin [] [] [] 13,
   MkRegionNode 6 (Just 2) RgnJoin [] [] [16,17] 18]]

-- Split-worker TRMC with a root-declared base RgnJoin and an arm-declared
-- parameterized RgnJoin holding both a non-TRMC left call and a TRMC right call.
joinSplit : UIRModule
joinSplit = moduleOf 0 trees [] [MkFnGraph 0 "joinSplit" tree 0
  [tag 1 0, switch 2 0 1 [(1,2)] 1,
   (mkTermNode 3 1 [] (InstJump 5)).node,
   field 4 tree 2 0 1 0, field 5 i64 2 0 1 1, field 6 tree 2 0 1 2,
   switch 7 2 5 [(0,3)] 4,
   recipeNode 8 3 (PKConst (CBits W64 Signed 99)),
   (mkTermNode 9 3 [8] (InstJump 6)).node,
   recipeNode 10 4 (PKConst (CBits W64 Signed 1)),
   recipeNode 11 4 (PKAlu AluAdd i64 [5,10]),
   (mkTermNode 12 4 [11] (InstJump 6)).node,
   recipeNode 13 5 (PKConst (CAtom 1 0)), ret 14 5 13,
   call 16 6 4, call 17 6 6, node 18 6 16 15 17, ret 19 6 18]
  [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 tree Borrow] [(1,5)] [1] 2,
   arm 1 0 [] 3,
   MkRegionNode 2 (Just 0) RgnSwitchArm [] [(3,6)] [4,5,6] 7,
   arm 3 2 [] 9,
   arm 4 2 [] 12,
   MkRegionNode 5 (Just 0) RgnJoin [] [] [] 14,
   MkRegionNode 6 (Just 2) RgnJoin [MkBlockArg 15 i64 Owned] [] [16,17,18] 19]]

-- Nested constructors with an InstDup of a borrowed string field between inner
-- and outer allocations must be declined rather than emitting InstDup in Open state.
nestedDup : UIRModule
nestedDup = moduleOf 0 [(1, [[], [TStr, TSum 2]]), (2, [[TSum 1]])] [] [MkFnGraph 0 "nestedDup" (TSum 1) 0
  [tag 1 0, switch 2 0 1 [(1,2)] 1,
   recipeNode 3 1 (PKConst (CAtom 1 0)), ret 4 1 3,
   field 5 TStr 2 0 1 0, field 6 (TSum 2) 2 0 1 1,
   bindNode 7 (TSum 1) 2 [6] (InstField 2 0 0),
   bindNode 8 (TSum 1) 2 [7] (InstCall 0) {result=Refl},
   bindNode 9 (TSum 2) 2 [8] (InstCon 2 0 FreshCell),
   bindNode 10 TUnit 2 [5] InstDup,
   bindNode 11 (TSum 1) 2 [5,9] (InstCon 1 1 FreshCell),
   ret 12 2 11]
  [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 1) Borrow] [] [1] 2,
   arm 1 0 [] 4,
   arm 2 0 [5,6,7,8,9,10,11] 12]]

evaluate : UIRModule -> List Val -> Heap -> Tested (Val, Heap)
evaluate m args h = evalFn m m.entryName args h

checkTree : String -> UIRModule -> (Tree -> Tree) -> (Tree -> String) -> Tree -> Tested ()
checkTree label m expected output t = do
  let (arg,h) = encode t emptyHeap
  (val,h1) <- evaluate m [arg] h
  actual <- decode 200 h1 (Whole val)
  expect label (expected t) actual
  expect (label ++ " stdout") (output t) (concat (heapStdout h1))
  h2 <- assertOk "drop output" (dropVal VDFull val h1)
  f <- entryGraph m
  h3 <- case f.params of
    [(_,Borrow)] => assertOk "drop input" (dropVal VDFull arg h2)
    [(_,Owned)] => Right h2
    _ => Left (Broken "unexpected tree calling convention")
  expect (label ++ " live cells") 0 h3.liveAllocCount

checkInsert : UIRModule -> Tested ()
checkInsert m = go [5,2,8,1,3,7,9,4,6,8,2] Leaf (_ ** VPlain 1 0 []) emptyHeap
  where
    go : List Integer -> Tree -> Val -> Heap -> Tested ()
    go [] _ current h = do
      done <- assertOk "drop final tree" (dropVal VDFull current h)
      expect "insertion live cells" 0 done.liveAllocCount
    go (k :: ks) expected current h = do
      (next,h1) <- evaluate m [integer k,current] h
      h2 <- assertOk "drop old tree" (dropVal VDFull current h1)
      actual <- decode 200 h2 (Whole next)
      expect "insert" (insertKey k expected) actual
      go ks actual next h2

count : (UOpNode -> Bool) -> FnGraph -> Nat
count p g = length (filter p g.nodes)

holes : HoleKind -> FnGraph -> Nat
holes k = count (\n => n.instr == InstHole k)

loops : FnGraph -> Nat
loops g = length (filter (\r => r.kind == RgnLoop) g.regions)

-- Every suspension must be justified by the credits for this exact graph.
framed : Nat -> UIRModule -> Tested UIRModule
framed cycles m = do
  let layouts = computeLayouts m targetAppleM6
  linked <- assertOk "post TRMC" (checkLinked PhPostTRMC noImports m)
  paid <- assertOk "destination and credit" (verifySpecializations layouts m linked)
  (output ** (stats,loans)) <- assertOk "frame planning" (runFrameCyclePlanningWithStats m layouts paid)
  afterRaw <- assertOk "post frames" (checkModuleDelta UpgradeFrames noImports m linked
                                        output.roots output.nextFn output.fns (frameDelta loans))
  let after = replace {p = \m => LinkedProof PhPostFrames noImports m} (frameModuleShape loans) afterRaw
  _ <- assertOk "frame ownership" (verifyFrameCredits layouts paid linked output after loans)
  let suspending = runST (\s => do
        cg <- computeCallGraphST {s} output; found <- newSTRef (the (List FnId) [])
        forSuspendingST cg (\scc => modifySTRef found (scc ++)); readSTRef found)
      bounded = \g => isSuffixOf (unpack "__fast") (unpack g.fnName)
  expect "frame cycles" cycles stats.frameCyclesFound
  let frames = activations loans
      sentinels = length (filter (\a => a.tag == 0) frames)
      frameCount = \op => sum (map (count (\n => case n.instr of InstFrameOp x _ => x == op; _ => False)) output.fns)
  expect "one push per activation" (length frames) (frameCount FramePush)
  expect "one pop per sentinel and continuation" (sentinels + stats.frameOpsMarked) (frameCount FramePop)
  expect "each cycle has a continuation" True (stats.frameOpsMarked >= cycles)
  expect "unbounded residual non-tail cycles" [] (map (.fnName) (filter (\g => elem g.fnId suspending && not (bounded g)) output.fns))
  Right output

lower : UIRModule -> Tested UIRModule
lower m = do
  (result, stats) <- probeTail (computeLayouts m targetAppleM6) m
  expect "one TRMC plan" 1 stats.trmcLoopsLowered
  Right result

-- Reach the crash after advancing the destination. It consumes the open
-- cursor, but can never pay for a separate retain of the input tree.
checkAbort : UIRModule -> Tested ()
checkAbort m = do
  let (arg,h) = encode (Node Leaf 0 (Skip Leaf)) emptyHeap
  OutCrashed CrashDivisionByZero _ _ <- pure (runFn 2000 m.fns !(entryGraph m) [arg] h)
    | _ => Left (Broken "lost the crash with an open destination")
  [(g,x)] <- pure [(f,a.argId) | f <- m.fns, r <- f.regions,
                    any (\b => b.argTy == THolePtr tree) r.args,
                    a <- r.args, a.argTy == tree, a.argMode == Borrow]
    | _ => Left (Broken "expected a borrowed tree beside the cursor")
  [stop] <- pure (filter (\n => n.op == OpCrash) g.nodes)
    | _ => Left (Broken "expected a crash in the destination owner")
  let (u,_) = allot (definitionCapacity g)
      retain = bindNode u TUnit stop.home [x] InstDup
      leak = the (RegionNode -> RegionNode) $ \r => if r.term == stop.nodeId then {stmts $= (++ [u])} r else r
      bad = {nodes := retain :: g.nodes, regions := map leak g.regions} g
      changed = {fns $= map (\f => if f.fnId == g.fnId then bad else f)} m
  shape <- assertOk "well-typed stray retain" (checkLinked PhPostTRMC noImports changed)
  Left (_, ErrLeakAtTerminator [v] rid) <- pure (verifySpecializations (computeLayouts changed targetAppleM6) changed shape)
    | _ => Left (Broken "crash hid a stray retain or lost its destination")
  expect "only the extra credit leaks" (x,stop.home) (v,rid)

-- A program that pays for its memory, but whose hole would move past a statement or a second use.
reject : Walk -> Tested ()
reject kind = do
  let m = walk kind
  (_, stats) <- probeTail (computeLayouts m targetAppleM6) m
  expect "unsafe destination" 0 stats.trmcLoopsLowered

-- Reject only a well-linked edit, and only for the missing transfer.
requireIncomplete : UIRModule -> String -> FnGraph -> Tested UOpId
requireIncomplete m label edited = do
  let changed = { fns $= map (\f => if f.fnId == edited.fnId then edited else f) } m
  shape <- assertOk (label ++ " linkage") (checkLinked PhPostTRMC noImports changed)
  Left (_, ErrUnverifiedCredit atNode CFIncompleteDestinationTransfer) <-
    pure (verifySpecializations (computeLayouts changed targetAppleM6) changed shape)
    | Left err => Left (Refused (label ++ " wrong refusal") err)
    | Right _ => Left (Broken (label ++ " accepted weakened join transfer"))
  Right atNode

-- Both callers can exit their base join without filling the destination.
unfilledReturn : FnGraph -> RegionNode -> Tested FnGraph
unfilledReturn g base = do
  Just leaf <- pure (find (\n => n.home == base.rgnId && n.instr == InstConst (CAtom 1 0)) g.nodes)
    | Nothing => Left (Broken "expected leaf constant in base join")
  let keep : UOpNode -> Bool
      keep = \n => n.home /= base.rgnId || n.op /= OpHole
      stmts = filter (\u => maybe False keep (lookupNode u g.nodes)) base.stmts
  Right ({ nodes $= map (\n => if n.nodeId == base.term then ret base.term base.rgnId leaf.nodeId else n) . filter keep,
           regions $= map (\r => if r.rgnId == base.rgnId then {stmts := stmts} r else r) } g)

-- Move the open cell and its cursor together so both uses remain valid.
escapeOpen : FnGraph -> RegionNode -> Tested FnGraph
escapeOpen g r = do
  Just cursor <- pure (find (\n => n.home == r.rgnId && case n.instr of
                             InstHole (HoleField _) => True
                             _ => False) g.nodes)
    | Nothing => Left (Broken "missing field cursor")
  [u] <- pure cursor.src | _ => Left (Broken "missing cursor source")
  Just cell <- pure (lookupNode u g.nodes) | Nothing => Left (Broken "missing open constructor")
  let (dest, _) = allot (regionCapacity g)
      (rootArg, n1) = allot (definitionCapacity g)
      (cursorArg, n2) = allot n1
      (stop, _) = allot n2
      end = (mkTermNode stop dest [] (InstCrash CrashDivisionByZero loc0)).node
      fresh = MkRegionNode dest (Just r.rgnId) RgnJoin
                [MkBlockArg rootArg cell.ty Owned, MkBlockArg cursorArg cursor.ty Owned] [] [] stop
      jump = (mkTermNode r.term r.rgnId [u, cursor.nodeId] (InstJump dest)).node
      keep : UOpNode -> Bool
      keep = \n => n.home /= r.rgnId || n.instr /= InstHole HoleFill
      stmts = filter (\v => maybe False keep (lookupNode v g.nodes)) r.stmts
      arm = { stmts := stmts, decls := r.decls ++ [(length stmts, dest)] } r
  Right ({ nodes $= \ns => end :: map (\n => if n.nodeId == r.term then jump else n) (filter keep ns),
           regions $= \rs => map (\old => if old.rgnId == r.rgnId then arm else old) rs ++ [fresh] } g)

-- Verify RgnJoin admission does not weaken TRMC destination obligations.
checkJoinGuards : UIRModule -> Tested ()
checkJoinGuards m = do
  [g] <- pure m.fns | _ => Left (Broken "expected single-loop joinSingle")
  Just loop <- pure (find (\r => r.kind == RgnLoop) g.regions)
    | Nothing => Left (Broken "expected RgnLoop in joinSingle")
  Just (hArg :: _) <- pure (Just loop.args)
    | _ => Left (Broken "expected hole cursor arg on RgnLoop")
  [baseJoin] <- pure (filter (\r => r.kind == RgnJoin && r.parent == Just loop.rgnId) g.regions)
    | _ => Left (Broken "expected root-declared base RgnJoin")
  [baseJump] <- pure (filter (\r => any (\n => n.nodeId == r.term && n.instr == InstJump baseJoin.rgnId) g.nodes) g.regions)
    | _ => Left (Broken "expected jump into base RgnJoin")
  [trmcArm] <- pure (filter (\r => r.kind == RgnSwitchArm &&
                                   any (\n => n.nodeId == r.term && n.instr == InstJump loop.rgnId) g.nodes &&
                                   any (\n => elem n.nodeId r.stmts && n.instr == InstHole HoleFill) g.nodes) g.regions)
    | _ => Left (Broken "expected TRMC arm jumping back to loop")
  let replaceFn : FnGraph -> UIRModule
      replaceFn g' = { fns := [g'] } m
      expectIncomplete = requireIncomplete m
  -- Keep the next cursor's single use so the transfer itself is judged.
  Just (next :: _) <- pure (map (.src) (lookupNode trmcArm.term g.nodes))
    | _ => Left (Broken "missing next cursor")
  let orphan = replaceFn ({ nodes $= map (\n =>
        if n.nodeId == trmcArm.term then (mkTermNode n.nodeId n.home [] (InstJump baseJoin.rgnId)).node else n) } g)
  linked <- assertOk "orphan cursor linkage" (checkLinked PhPostTRMC noImports orphan)
  Left (_, ErrUnverifiedCredit atField CFInvalidDestinationUse) <-
    pure (verifySpecializations (computeLayouts orphan targetAppleM6) orphan linked)
    | _ => Left (Broken "lost cursor was not rejected at projection")
  expect "unused cursor rejected at the field" next atField
  let (dest, _) = allot (regionCapacity g)
      (arg, nextDef) = allot (definitionCapacity g)
      (stop, _) = allot nextDef
      target = MkRegionNode dest (Just trmcArm.rgnId) RgnJoin [MkBlockArg arg hArg.argTy Owned] [] [] stop
      exit = (mkTermNode stop dest [] (InstCrash CrashDivisionByZero loc0)).node
      openJump = { nodes $= \ns => exit :: map (\n =>
                     if n.nodeId == trmcArm.term then (mkTermNode n.nodeId n.home [next] (InstJump dest)).node else n) ns,
                   regions $= \rs => map (\r => if r.rgnId == trmcArm.rgnId
                     then { decls $= (++ [(length r.stmts, dest)]) } r else r) rs ++ [target] } g
  site <- expectIncomplete "join from Advanced state" openJump
  expect "advanced cursor rejected at the jump" trmcArm.term site
  _ <- expectIncomplete "unfilled RgnJoin return" !(unfilledReturn g baseJoin)
  -- 3. Passing a THolePtr binder into RgnJoin is rejected.
  let (freshH, _) = allot (definitionCapacity g)
      holeBinderJoin = { nodes $= map (\n =>
                           if n.nodeId == baseJump.term then (mkTermNode n.nodeId n.home [hArg.argId] (InstJump baseJoin.rgnId)).node else n),
                         regions $= map (\r =>
                           if r.rgnId == baseJoin.rgnId then { args := [MkBlockArg freshH (THolePtr tree) Owned] } r else r) } g
  _ <- expectIncomplete "THolePtr join binder" holeBinderJoin
  -- 4. Nested constructor with InstDup between inner and outer allocation is declined.
  (_, dupStats) <- probeTail (computeLayouts nestedDup targetAppleM6) nestedDup
  expect "nested dup between constructors declined" 0 dupStats.trmcLoopsLowered
  openSite <- expectIncomplete "join from Open state" !(escapeOpen g trmcArm)
  expect "open cursor rejected at the jump" trmcArm.term openSite

-- Half-hole Local loops: only-fill (missing HoleTake) and only-take (missing HoleFill).
checkHalfHoleGuards : Tested ()
checkHalfHoleGuards = do
  let onlyFill = moduleOf 0 trees [] [MkFnGraph 0 "onlyFill" tree 0
        [ bindNode 1 (THolePtr tree) 0 [] (InstHole HoleRoot)
        , (mkTermNode 2 0 [1] (InstJump 1)).node
        , recipeNode 4 1 (PKConst (CAtom 1 0))
        , bindNode 5 TUnit 1 [3, 4] (InstHole HoleFill)
        , ret 6 1 4 ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 tree Borrow] [(1, 1)] [1] 2
        , MkRegionNode 1 (Just 0) RgnLoop [MkBlockArg 3 (THolePtr tree) Owned] [] [5] 6 ]]
      onlyTake = moduleOf 0 trees [] [MkFnGraph 0 "onlyTake" tree 0
        [ bindNode 1 (THolePtr tree) 0 [] (InstHole HoleRoot)
        , (mkTermNode 2 0 [1] (InstJump 1)).node
        , bindNode 4 tree 1 [1] (InstHole HoleTake) {result=Refl}
        , ret 5 1 4 ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 tree Borrow] [(1, 1)] [1] 2
        , MkRegionNode 1 (Just 0) RgnLoop [MkBlockArg 3 (THolePtr tree) Owned] [] [4] 5 ]]
  lpFill <- assertOk "only-fill linkage" (checkLinked PhPostTRMC noImports onlyFill)
  Left (_, ErrUnverifiedCredit 6 CFIncompleteDestinationTransfer) <-
    pure (verifySpecializations (computeLayouts onlyFill targetAppleM6) onlyFill lpFill)
    | Left err => Left (Refused "only-fill wrong refusal" err)
    | Right _ => Left (Broken "accepted only-fill loop without HoleTake")
  lpTake <- assertOk "only-take linkage" (checkLinked PhPostTRMC noImports onlyTake)
  Left (_, ErrPrematureHoleTake 1) <-
    pure (verifySpecializations (computeLayouts onlyTake targetAppleM6) onlyTake lpTake)
    | Left err => Left (Refused "only-take wrong refusal" err)
    | Right _ => Left (Broken "accepted only-take loop without HoleFill")
  Right ()

-- Worker-scope RgnJoin guards: escaping ordinary root, unfilled return, and Open-state jump.
checkWorkerGuards : UIRModule -> Tested ()
checkWorkerGuards m = do
  [w] <- pure (filter (\f => isJust (workerPair f)) m.fns)
    | _ => Left (Broken "expected exactly one split worker in joinSplit")
  Just (rootArg, _) <- pure (workerPair w)
    | Nothing => Left (Broken "expected workerPair")
  [baseJoin] <- pure (filter (\r => r.kind == RgnJoin && r.parent == Just w.root) w.regions)
    | _ => Left (Broken "expected root-declared base RgnJoin in worker")
  [baseJump] <- pure (filter (\r => any (\n => n.nodeId == r.term && n.instr == InstJump baseJoin.rgnId) w.nodes) w.regions)
    | _ => Left (Broken "expected jump into worker base RgnJoin")
  [trmcJoin] <- pure (filter (\r => r.kind == RgnJoin &&
                                    any (\n => n.nodeId == r.term && n.instr == InstTailCall w.fnId) w.nodes &&
                                    any (\n => elem n.nodeId r.stmts && n.instr == InstHole HoleFill) w.nodes) w.regions)
    | _ => Left (Broken "expected TRMC RgnJoin in worker")
  let expectIncomplete = requireIncomplete m
  -- 1. Ordinary root : TSum 1 escaping into worker baseJoin.
  let (freshR, _) = allot (definitionCapacity w)
      rootEscape = { nodes $= map (\n =>
                       if n.nodeId == baseJump.term
                         then (mkTermNode n.nodeId n.home [rootArg] (InstJump baseJoin.rgnId)).node
                         else n)
                   , regions $= map (\r =>
                       if r.rgnId == baseJoin.rgnId
                         then { args := [MkBlockArg freshR tree Owned] } r
                         else r) } w
  escSite <- expectIncomplete "worker ordinary root escape into RgnJoin" rootEscape
  expect "worker root escape rejected at jump" baseJump.term escSite
  _ <- expectIncomplete "worker unfilled RgnJoin return" !(unfilledReturn w baseJoin)
  wOpenSite <- expectIncomplete "worker join from Open state" !(escapeOpen w trmcJoin)
  expect "worker open cursor rejected at jump" trmcJoin.term wOpenSite

-- Direct Destination checks for nestedDup, duplicate nested leaves,
-- RgnJoin -> RgnJoin transport + crash-only exit, and unequal incoming join credits.
checkNestedAndJoinChainGuards : Tested ()
checkNestedAndJoinChainGuards = do
  -- The parent must supply every field. Omitting its first slot shifts the child
  -- into the same packed position as the first of two equal-typed fields.
  let layouts = computeLayouts joinSingle targetAppleM6
      child = bindNode 1 tree 0 [2] (InstCon 1 3 (formation 2))
      slot : ReusePlan -> List UOpId -> Maybe Nat
      slot plan fields = map fst (enclosingField layouts (bindNode 6 tree 0 (3 :: fields) (InstReuse 1 5 plan)) child)
  expect "only complete parents enclose an open child" [Just 1, Nothing, Nothing]
    [slot (SameCtor 0) [4,1,5], slot (SameCtor 2) [4,1,5], slot (OpenReuse True 0 1) [1,5]]
  -- 1. Hand-lowered nestedDup with InstDup in Open state rejected directly by verifySpecializations.
  let ndSums = [(1, [[], [TStr, TSum 2]]), (2, [[TSum 1]])]
      badNestedDup = moduleOf 0 ndSums [] [MkFnGraph 0 "badNestedDup" (TSum 1) 0
        [ bindNode 1 (THolePtr (TSum 1)) 0 [] (InstHole HoleRoot)
        , (mkTermNode 2 0 [1,0] (InstJump 1)).node
        , bindNode 4 (TInt W32 Unsigned) 1 [3] InstTag
        , switch 5 1 4 [(1, 3)] 2
        , recipeNode 6 2 (PKConst (CAtom 1 0))
        , bindNode 7 TUnit 2 [15, 6] (InstHole HoleFill)
        , bindNode 8 tree 2 [1] (InstHole HoleTake) {result=Refl}
        , ret 9 2 8
        , field 10 TStr 3 3 1 0
        , field 11 (TSum 2) 3 3 1 1
        , bindNode 12 (TSum 1) 3 [11] (InstField 2 0 0)
        , bindNode 13 (TSum 2) 3 [] (InstCon 2 0 (formation 1))
        , bindNode 14 (THolePtr (TSum 1)) 3 [13] (InstHole (HoleField 0))
        , bindNode 16 TUnit 3 [10] InstDup
        , bindNode 17 (TSum 1) 3 [10, 13] (InstCon 1 1 FreshCell)
        , bindNode 18 TUnit 3 [15, 17] (InstHole HoleFill)
        , (mkTermNode 19 3 [14,12] (InstJump 1)).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 1) Borrow] [(1, 1)] [1] 2
        , MkRegionNode 1 (Just 0) RgnLoop [MkBlockArg 15 (THolePtr (TSum 1)) Owned, MkBlockArg 3 (TSum 1) Borrow] [] [4] 5
        , MkRegionNode 2 (Just 1) RgnSwitchArm [] [] [7, 8] 9
        , MkRegionNode 3 (Just 1) RgnSwitchArm [] [] [10, 11, 12, 13, 14, 16, 17, 18] 19 ]]
  lpND <- assertOk "badNestedDup linkage" (checkLinked PhPostTRMC noImports badNestedDup)
  Left (_, ErrUnverifiedCredit 16 CFInvalidDestinationUse) <-
    pure (verifySpecializations (computeLayouts badNestedDup targetAppleM6) badNestedDup lpND)
    | Left err => Left (Refused "badNestedDup wrong refusal" err)
    | Right _ => Left (Broken "accepted InstDup in Open TRMC state")
  -- 2. Duplicate nested leaf declined by probeTail and rejected directly by verifySpecializations.
  let nestedDupLeaf = moduleOf 0 trees [] [MkFnGraph 0 "nestedDupLeaf" tree 0
        [ tag 1 0, switch 2 0 1 [(1, 2)] 1
        , recipeNode 3 1 (PKConst (CAtom 1 0)), ret 4 1 3
        , field 5 tree 2 0 1 0, field 6 i64 2 0 1 1, field 7 tree 2 0 1 2
        , call 8 2 7
        , bindNode 11 TUnit 2 [8] InstDup
        , bindNode 9 tree 2 [8, 6, 8] (InstCon 1 1 FreshCell)
        , ret 10 2 9 ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 tree Borrow] [] [1] 2
        , arm 1 0 [] 4, arm 2 0 [5, 6, 7, 8, 11, 9] 10 ]]
  (_, dupLeafStats) <- probeTail (computeLayouts nestedDupLeaf targetAppleM6) nestedDupLeaf
  expect "duplicate nested leaf declined" 0 dupLeafStats.trmcLoopsLowered
  let badDupLeaf = moduleOf 0 trees [] [MkFnGraph 0 "badDupLeaf" tree 0
        [ bindNode 1 (THolePtr tree) 0 [] (InstHole HoleRoot)
        , (mkTermNode 2 0 [1,0] (InstJump 1)).node
        , bindNode 4 (TInt W32 Unsigned) 1 [3] InstTag, switch 5 1 4 [(1, 3)] 2
        , recipeNode 6 2 (PKConst (CAtom 1 0))
        , bindNode 7 TUnit 2 [15, 6] (InstHole HoleFill)
        , bindNode 8 tree 2 [1] (InstHole HoleTake) {result=Refl}
        , ret 9 2 8
        , field 10 i64 3 3 1 1, field 11 tree 3 3 1 2
        , bindNode 12 tree 3 [11, 10] (InstCon 1 1 (formation 4))
        , bindNode 13 (THolePtr tree) 3 [12] (InstHole (HoleField 2))
        , bindNode 14 TUnit 3 [15, 12] (InstHole HoleFill)
        , (mkTermNode 16 3 [13,12] (InstJump 1)).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 tree Borrow] [(1, 1)] [1] 2
        , MkRegionNode 1 (Just 0) RgnLoop [MkBlockArg 15 (THolePtr tree) Owned, MkBlockArg 3 tree Borrow] [] [4] 5
        , MkRegionNode 2 (Just 1) RgnSwitchArm [] [] [7, 8] 9
        , MkRegionNode 3 (Just 1) RgnSwitchArm [] [] [10, 11, 12, 13, 14] 16 ]]
  lpDL <- assertOk "badDupLeaf linkage" (checkLinked PhPostTRMC noImports badDupLeaf)
  Left (_, ErrUnverifiedCredit _ CFInvalidDestinationUse) <-
    pure (verifySpecializations (computeLayouts badDupLeaf targetAppleM6) badDupLeaf lpDL)
    | Left err => Left (Refused "badDupLeaf wrong refusal" err)
    | Right _ => Left (Broken "accepted duplicate nested leaf")
  -- 3. RgnJoin -> RgnJoin transport with crash-only exit (rgn 6 declared BEFORE rgn 5).
  let mkJoinChain : Bool -> UIRModule
      mkJoinChain leak = moduleOf 0 trees [] [MkFnGraph 0 "joinChain" tree 0
        ([ switch 7 0 0 [(1, 1)] 2
        , (mkTermNode 2 1 [] (InstJump 5)).node
        , (mkTermNode 3 2 [] (InstJump 6)).node
        , (mkTermNode 4 5 [] (InstJump 6)).node
        , (mkTermNode 6 6 [] (InstCrash CrashDivisionByZero loc0)).node ] ++
        (if leak then [bindNode 5 TUnit 6 [1] InstDup] else []))
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 TBool Owned, MkBlockArg 1 tree Borrow] [(0, 6), (0, 5)] [] 7
        , arm 1 0 [] 2
        , arm 2 0 [] 3
        , MkRegionNode 5 (Just 0) RgnJoin [] [] [] 4
        , MkRegionNode 6 (Just 0) RgnJoin [] [] (if leak then [5] else []) 6 ]]
  lpChainOk <- assertOk "joinChain ok linkage" (checkLinked PhPostTRMC noImports (mkJoinChain False))
  _ <- assertOk "joinChain crash-only ok" (verifySpecializations (computeLayouts (mkJoinChain False) targetAppleM6) (mkJoinChain False) lpChainOk)
  lpChainBad <- assertOk "joinChain leak linkage" (checkLinked PhPostTRMC noImports (mkJoinChain True))
  Left (_, ErrLeakAtTerminator [1] 6) <-
    pure (verifySpecializations (computeLayouts (mkJoinChain True) targetAppleM6) (mkJoinChain True) lpChainBad)
    | Left err => Left (Refused "joinChain leak wrong refusal" err)
    | Right _ => Left (Broken "accepted stray dup in crash-only RgnJoin")
  -- 4. Unequal incoming credits into a RgnJoin.
  let unequalJoin = moduleOf 0 trees [] [MkFnGraph 0 "unequalJoin" tree 0
        [ switch 6 0 0 [(1, 1)] 2
        , bindNode 2 TUnit 1 [1] InstDup
        , (mkTermNode 3 1 [] (InstJump 3)).node
        , (mkTermNode 4 2 [] (InstJump 3)).node
        , (mkTermNode 5 3 [] (InstCrash CrashDivisionByZero loc0)).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 TBool Owned, MkBlockArg 1 tree Borrow] [(0, 3)] [] 6
        , arm 1 0 [2] 3
        , arm 2 0 [] 4
        , MkRegionNode 3 (Just 0) RgnJoin [] [] [] 5 ]]
  lpUneq <- assertOk "unequalJoin linkage" (checkLinked PhPostTRMC noImports unequalJoin)
  Left (_, ErrLeakAtTerminator [1] 3) <-
    pure (verifySpecializations (computeLayouts unequalJoin targetAppleM6) unequalJoin lpUneq)
    | Left err => Left (Refused "unequalJoin wrong refusal" err)
    | Right _ => Left (Broken "accepted unequal incoming credits at RgnJoin")
  Right ()

-- Captured InstTag frame-provenance positive control + mergeOrigins negative controls.
checkFrameProvenanceGuards : Tested ()
checkFrameProvenanceGuards = do
  let capturedTagMod = moduleOf 0 trees [] [MkFnGraph 0 "tagAcrossCall" tree 0
        [ tag 2 1
        , switch 3 0 0 [(1, 1)] 2
        , recipeNode 4 1 (PKConst (CBool False))
        , recipeNode 5 1 (PKConst (CAtom 1 0))
        , bindNode 6 tree 1 [4, 5] (InstCall 0) {result = Refl}
        , switch 7 1 2 [(3, 3)] 4
        , ret 8 2 1
        , bindNode 9 TBool 3 [1] InstIsUnique
        , switch 10 3 9 [(1, 5)] 6
        , bindNode 11 TUnit 4 [6] (InstDrop DropFull)
        , ret 12 4 1
        , field 13 i64 5 1 3 0
        , field 14 tree 5 1 3 1
        , bindNode 15 TReuseTok 5 [1, 14] (InstReset (TakeFields 1 3))
        , bindNode 16 tree 5 [15, 13, 14] (InstReuse 1 3 (SameCtor 0))
        , bindNode 17 TUnit 5 [6] (InstDrop DropFull)
        , ret 18 5 16
        , bindNode 19 TUnit 6 [1] (InstDrop DropUnshare)
        , bindNode 20 TUnit 6 [6] (InstDrop DropFull)
        , recipeNode 21 6 (PKConst (CAtom 1 0))
        , ret 22 6 21 ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 TBool Owned, MkBlockArg 1 tree Owned] [] [2] 3
        , arm 1 0 [6] 7
        , arm 2 0 [] 8
        , arm 3 1 [9] 10
        , arm 4 1 [11] 12
        , arm 5 3 [13, 14, 15, 16, 17] 18
        , arm 6 3 [19, 20] 22 ]]
  out <- framed 1 capturedTagMod
  let (arg, h0) = encode (Unary 7 Leaf) emptyHeap
  (val, h1) <- evaluate out [(_ ** VBool True), arg] h0
  actual <- decode 50 h1 (Whole val)
  expect "captured InstTag across frame split" (Unary 7 Leaf) actual
  h2 <- assertOk "drop capturedTag output" (dropVal VDFull val h1)
  expect "capturedTag live cells" 0 h2.liveAllocCount
  let layouts = computeLayouts joinSingle targetAppleM6
  Just kt <- pure (mkKnownTag layouts 1 3)
    | Nothing => Left (Broken "expected KnownTag for tree Unary")
  let armOrig = FromCall (singleton 0 (KnownArm kt)) empty empty empty
      prodOrig = FromCall (singleton 0 (KnownProducer kt)) empty empty empty
      tagOfOrig = FromCall empty empty (singleton 0 1) empty
      fieldOrig = FromCall empty (singleton 0 (1, 1, 3, 1)) empty empty
      refused = Left (ErrUnverifiedCredit 0 CFBrokenFrameDestination)
      merge = \a, b => map (const ()) (mergeOrigins 0 (Just a) b)
  expect "matching frame origins" (Right ()) (merge armOrig armOrig)
  for_ [(armOrig, emptyOrigins), (prodOrig, armOrig), (tagOfOrig, emptyOrigins), (fieldOrig, emptyOrigins)] $ \(x, y) =>
    expect "incompatible frame origins" refused (merge x y)

lend, own : Ty -> UOpId -> BlockArg
lend t u = MkBlockArg u t Borrow
own t u = MkBlockArg u t Owned

-- The blocks of a function in order: parent, kind and nodes, of which the last ends the block.
graph : FnId -> String -> Ty -> List (UOpId -> BlockArg) -> List (Maybe RegionId, RegionKind, List UOpNode) -> FnGraph
graph fn name result args blocks = MkFnGraph fn name result 0 (concatMap (\(r,_,_,ns) => map (rehomeNode r) ns) rows) (map region rows)
  where
    rows : List (RegionId, Maybe RegionId, RegionKind, List UOpNode)
    rows = zip (map idAt [0..length blocks]) blocks
    region : (RegionId, Maybe RegionId, RegionKind, List UOpNode) -> RegionNode
    region (r, parent, kind, ns) =
      let stmts = map (.nodeId) (filter (\n => opRole n.op == RoleStmt) ns) in
      MkRegionNode r parent kind (if isJust parent then [] else zipWith (\i,a => a (idAt i)) [0..length args] args)
        [(length stmts, j) | (j, up, k, _) <- rows, k == RgnJoin && up == Just r] stmts (maybe 0 (.nodeId) (last' ns))

line : FnId -> String -> List (UOpId -> BlockArg) -> List UOpNode -> FnGraph
line fn name args ns = graph fn name TBool args [(Nothing, RgnFnBody, ns)]

-- A flag, or the tag of a list, selects block 1 or block 2.
choose : (tags : List UOpNode) -> FnId -> String -> Ty -> List (UOpId -> BlockArg) -> (one, two : List UOpNode) ->
         List (RegionId, RegionKind, List UOpNode) -> FnGraph
choose tags fn name result args one two rest = graph fn name result args $
  (Nothing, RgnFnBody, tags ++ [switch 31 0 (if null tags then 0 else 30) [(1,2)] 1]) :: (Just 0, RgnSwitchArm, one) :: (Just 0, RgnSwitchArm, two) :: map (\(r,b) => (Just r,b)) rest

flag : UOpId -> Bool -> UOpNode
flag u b = recipeNode u 0 (PKConst (CBool b))

free : UOpId -> UOpId -> UOpNode
free u v = bindNode u TUnit 0 [v] (InstDrop DropFull)

no : List UOpNode
no = [flag 20 False, ret 21 0 20]

-- Recurses into the tail of a list, and then asks for node 9.
visit : List UOpId -> (ask : List UOpNode) -> List UOpNode
visit xs ask = [flag 12 True, field 10 tree 0 0 1 1, bindNode 11 TBool 0 xs (InstCall 0)] ++ ask ++
               [bindNode 13 TBool 0 [9,12,11] InstWhere, ret 14 0 13]

base, moved, leaves, counts : Bool -> List FnGraph
base fine = choose [tag 30 0] 0 "worker" TBool [lend tree]
  [flag 5 False, flag 6 True, bindNode 4 TBool 0 [5] (InstCall 1), bindNode 7 TBool 0 [4,5,6] InstWhere, ret 8 0 7]
  (visit [10] [field 9 TBool 0 0 1 0]) [] :: peers fine
  where
    -- Function 1 returns only if function 2 does.
    peers : Bool -> List FnGraph
    peers returns =
      let pass = \to => [(mkTermNode 1 0 [0] (InstTailCall to)).node] in
      [line 1 "p" [lend TBool] (pass 2), line 2 "q" [lend TBool] (if returns then no else pass 1)]
moved fine = choose [tag 30 0] 0 "worker" TBool [lend tree]
  ([recipeNode 3 0 (PKConst (CStr "end")), bindNode 4 TUnit 0 [3] (InstExtCall (BuiltinCall SymIoPutStr))] ++ no)
  (visit [10] [bindNode 9 TBool 0 [12] (InstCall 1)]) [] :: drop 1 (base fine)

leaves fine =
  let use = [flag 10 True, bindNode 11 TBool 0 [2,10,8] InstWhere, ret 12 0 11]; jump = \u => [(mkTermNode u 0 [] (InstJump 5)).node] in
  [choose [] 0 "worker" TBool [lend TBool, lend TBool, lend TBool] [(mkTermNode 6 0 [] (InstCrash CrashDivisionByZero loc0)).node]
    [flag 7 False, bindNode 8 TBool 0 [7,1,2] (InstCall 0), switch 9 0 1 [(1,4)] 3]
    [(2, RgnSwitchArm, jump 13), (2, RgnSwitchArm, if fine then jump 14 else use), (if fine then 2 else 0, RgnJoin, if fine then use else no)]]

-- Function 1 changes the count of a mutable cell. Only a borrowed cell has a credit elsewhere.
counts fine =
  let held = \ns => if fine then [] else ns; cell = if fine then lend else own in
  [choose [tag 30 0] 0 "worker" TBool [lend tree, cell (TIORef i64)] (held [free 3 1] ++ no)
     (held [bindNode 2 TUnit 0 [1] InstDup] ++ visit [10,1] (bindNode 9 TBool 0 [10,1] (InstCall 1) :: held [free 4 1])) [],
   line 1 "counts" [lend tree, lend (TIORef i64)] ([bindNode 2 TUnit 0 [1] InstDup, free 3 1] ++ no)]

-- Two functions call each other with the tail of their list, or with all of it.
rounds : (there, back : Bool) -> Bool -> List FnGraph
rounds there back fine = [choose [tag 30 0] 0 "worker" TBool [lend tree] no (visit [10] [bindNode 9 TBool 0 [10] (InstCall 1)]) [],
                          half 1 2 there, half 2 1 back]
  where
    half : FnId -> FnId -> Bool -> FnGraph
    half me other part = choose [tag 30 0] me ("half" ++ show me) TBool [lend tree] [flag 3 True, ret 4 0 3]
      [field 5 tree 0 0 1 1, bindNode 6 TBool 0 [if fine && part then 5 else 0] (InstCall other), ret 7 0 6] []

-- The cell made by function 1 dies after the recursive call, which reads from it or from the parameter.
owner : (dies : UOpNode) -> Bool -> List FnGraph
owner dies fine =
  let atom = \u => recipeNode u 0 (PKConst (CAtom 1 0)) in
  [choose [tag 30 0] 0 "worker" TBool [lend tree] no
    [field 5 TBool 0 0 1 0, field 6 tree 0 0 1 1, bindNode 8 tree 0 [5] (InstCall 1) {result=Refl}, tag 9 8, switch 10 0 9 [(1,4)] 3]
    [(2, RgnSwitchArm, [free 11 8, flag 12 False, ret 13 0 12]),
     (2, RgnSwitchArm, [field 14 tree 0 8 1 1, bindNode 15 TBool 0 [if fine then 6 else 14] (InstCall 0), dies, flag 17 True,
                        bindNode 18 TBool 0 [5,17,15] InstWhere, ret 19 0 18])],
   choose [] 1 "make" tree [lend TBool] [atom 2, ret 3 0 2]
     [atom 4, flag 5 False, flag 6 True, bindNode 7 tree 0 [5,4] (InstCon 1 1 FreshCell),
      bindNode 8 tree 0 [6,7] (InstCon 1 1 FreshCell), ret 9 0 8] [],
   line 2 "eats" [own tree] (free 1 0 :: no)]

-- The recursion frees the handle that its caller asks about.
asks : (ask : UOpNode) -> Bool -> List FnGraph
asks ask fine =
  let self = bindNode 7 TBool 0 [6,1] (InstCall 0) in
  [choose [] 0 "worker" TBool [lend TBool, lend i64] (bindNode 3 TUnit 0 [1] (InstExtCall (BuiltinCall SymIoHandleFree)) :: no)
    (flag 6 False :: (if fine then [ask,self] else [self,ask]) ++ [flag 9 True, bindNode 10 TBool 0 [8,9,7] InstWhere, ret 11 0 10]) [],
   line 1 "holds" [lend i64] [bindNode 1 TBool 0 [0] (InstExtCall (BuiltinCall SymHandleHoldsString)), ret 2 0 1]]

-- Folding a recursive `or` into a loop runs the rest of the body before the recursion and may stop early.
-- Each program is wrong to fold, beside one that differs in a single place and still folds.
checkFolds : Tested ()
checkFolds = do
  let folded = \f => count (\n => n.instr == InstCall 0) f == 0
      early = \f => folded f && count (\n => n.op == OpReturn) f > 1
      dropped = owner (free 16 8); handed = owner (bindNode 16 TBool 0 [8] (InstCall 2))
      rows : List (String, FnGraph -> Bool, Bool -> List FnGraph)
      rows = [("skips a base that never returns", early, base), ("moves a call that never returns", folded, moved),
              ("drops a jump out of the arm", folded, leaves), ("counts a cell it owns", folded, counts),
              ("frees the owner of an argument", folded, dropped), ("hands that owner on", folded, handed),
              ("asks before the free", folded, asks (bindNode 8 TBool 0 [1] (InstExtCall (BuiltinCall SymHandleHoldsString)))),
              ("asks through a helper before the free", folded, asks (bindNode 8 TBool 0 [1] (InstCall 1)))] ++
             [("moves a call into a round that never shrinks", folded, rounds a b) | (a,b) <- [(True,True), (True,False), (False,True)]]
  for_ rows $ \(name, wrong, fns) => do
    seen <- for [False,True] $ \fine => do
      (_, out) <- both (fns fine)
      (again, stats) <- probeTail (computeLayouts out targetAppleM6) out
      expect "a second run folds nothing" (True, 0) (again == out, stats.accumLoopsLowered)
      wrong <$> entryGraph out
    expect name [False,True] seen
  for_ [leaves False, leaves True] $ \fns => do
    (m, out) <- both fns
    for_ [m,out] $ \x => do
      OutCrashed CrashDivisionByZero _ _ <- pure (runFn 2000 x.fns !(entryGraph x) [yes, (_ ** VBool False), yes] emptyHeap)
        | _ => Left (Broken "lost the crash below a discarded result")
      Right ()
  let (list, h) = cell 1 1 [yes, (_ ** VPlain 1 0 [])] emptyHeap
  for_ [dropped False, dropped True, handed False, handed True, rounds True False True] $ \fns => do
    (m, out) <- both fns
    for_ [m,out] $ \x => expect "one flag in the list" yes . fst =<< evaluate x [list] h
  where
    yes : Val
    yes = (_ ** VBool True)
    both : List FnGraph -> Tested (UIRModule, UIRModule)
    both fns = let m = moduleOf 0 [(1, [[], [TBool,tree]])] [] fns in map (\(out,_) => (m, out)) (probeTail (computeLayouts m targetAppleM6) m)

public export
runTailTrmcSuite : Tested (List String)
runTailTrmcSuite = do
  one <- lower (walk InRange)
  _ <- assertOk "single loop post frames" (verifyModule PhPostFrames noImports one)
  g <- entryGraph one
  expect "single loop, left call and right destination" [1,1,1,1,2,1,1]
    [length one.fns, loops g, count (\n => n.op == OpCall) g, holes HoleRoot g, holes HoleFill g,
     holes (HoleField 2) g, holes HoleTake g]
  traverse_ (checkTree "single loop" one spine (const "")) examples

  split <- lower (walk MapNodes)
  traverse_ checkAbort [one,split]
  e <- entryGraph split
  [w] <- pure (filter (\g => g.fnId /= split.entry) split.fns)
    | _ => Left (Broken "expected exactly one split worker")
  for_ [e,w] $ \f => expect "left call retained and right branch transferred" [0,0,1,1,1]
    [holes HoleRoot f, holes HoleTake f, count (\n => n.op == OpCall) f,
     holes (HoleField 2) f, count (\n => n.instr == InstTailCall w.fnId) f]
  expect "two worker exits fill" 2 (holes HoleFill w)
  traverse_ (checkTree "split" split mapTree (const "")) examples
  frames <- framed 1 split
  let calls = count (\n => n.op == OpCall)
      entries = map (.fnName) split.fns
      slows = map (++ "__slow") entries
      fasts = map (++ "__fast") entries
      sentinels = filter (\g => elem g.fnName slows) frames.fns
      framedWorkers = filter (\g => not (elem g.fnName entries || elem g.fnName slows || elem g.fnName fasts)) frames.fns
  expect "one sentinel entry per source function" [1,1] (map calls sentinels)
  expect "all framed recursive calls split" 0 (sum (map calls framedWorkers))

  io <- lower (walk PrintNodes)
  _ <- framed 1 io
  traverse_ (checkTree "in-order" io mapTree inorder) examples

  insert <- lower insertTree
  _ <- framed 0 insert
  bst <- entryGraph insert
  expect "one loop with left and right destinations" [1,1,1,4,2,1,1,0]
    [length insert.fns, loops bst, holes HoleRoot bst, holes HoleFill bst, holes HoleTake bst,
     holes (HoleField 0) bst, holes (HoleField 2) bst, count (\n => n.op == OpCall) bst]
  checkInsert insertTree
  checkInsert insert

  wrapped <- lower (walk WrapNodes)
  _ <- framed 1 wrapped
  traverse_ (checkTree "nested constructors" wrapped wrapTree (const "")) examples

  recycled <- lower (walk RecycleOuter)
  _ <- framed 1 recycled
  traverse_ (checkTree "recycled parent" recycled recycledTree (const "")) examples
  expect "split recycled parent" 2 (length recycled.fns)
  for_ recycled.fns $ \fg => do
    expect "unchanged scalar preserved" 1 (count (\n => n.instr == InstReuse 1 1 (TryReuse 2)) fg)
    expect "fresh unary hole" 1 (holes (HoleField 1) fg)

  mixed <- lower (walk Mixed)
  _ <- framed 1 mixed
  Left (ErrInFunction _ (ErrPhaseViolation PhPostMemory OpHole _)) <- pure (verifyModule PhPostMemory noImports mixed)
    | _ => Left (Broken "admitted a lowered program for a second lowering")
  traverse_ (checkTree "mixed arms" mixed mapTree (const "")) (shapes True 3)
  traverse_ reject [LateIO,LateGuard,LateDrop,Duplicate,LateSibling,Recycle 2]
  -- The recursive result replaces the right subtree. Only the payload
  -- is unchanged, even if the allocator happens to return the same address.
  let valid = walk (Recycle 2)
      stale = walk (Recycle 6)
      layouts = computeLayouts stale targetAppleM6
  good <- assertOk "valid reuse shape" (checkLinked PhPostMemory noImports valid)
  _ <- assertOk "valid unchanged scalar" (verifyModulePerceus layouts valid good)
  shape <- assertOk "reuse mask shape" (checkLinked PhPostMemory noImports stale)
  Left (ErrOwnershipInFunction _ (ErrUnverifiedCredit _ _)) <- pure (verifyModulePerceus layouts stale shape)
    | Left err => Left (Refused "wrong reuse refusal" err)
    | Right _ => Left (Broken "accepted a replaced subtree as unchanged")
  checkFolds
  joined1 <- lower joinSingle
  _ <- framed 0 joined1
  jg1 <- entryGraph joined1
  expect "single loop RgnJoin counts" [1,1,2,3,1]
    [loops jg1, holes HoleRoot jg1, holes (HoleField 1) jg1, holes HoleFill jg1, holes HoleTake jg1]
  traverse_ (checkTree "join single" joined1 joinSingleSpec (const ""))
    [Leaf, Unary 34 Leaf, Unary 7 (Unary 34 (Unary 12 Leaf)), Node Leaf 1 Leaf]
  checkJoinGuards joined1
  checkHalfHoleGuards
  joinedSplit <- lower joinSplit
  checkWorkerGuards joinedSplit
  checkNestedAndJoinChainGuards
  checkFrameProvenanceGuards
  joinedFrames <- framed 1 joinedSplit
  expect "split worker RgnJoin count" 2 (length joinedSplit.fns)
  traverse_ (checkTree "join split" joinedSplit joinSplitSpec (const "")) examples
  traverse_ (checkTree "join split framed" joinedFrames joinSplitSpec (const "")) examples
  Right ["PASS: single loop and split worker destinations", "PASS: frame credits and call cycles",
         "PASS: in-order IO and exact tree values", "PASS: insertion with two hole indices",
         "PASS: nested and recycled parents", "PASS: mixed arms and repeated lowering",
         "PASS: reject observable, duplicated and recycled hole candidates",
         "PASS: boolean folds keep crashes, owners and endless calls",
         "PASS: RgnJoin TRMC single-loop, split-worker, framed and negative guards",
         "PASS: half-hole, worker-scope, nested-dup, join-chain and unequal-credit guards",
         "PASS: captured InstTag frame provenance and strict mergeOrigins guards"]
