-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Destination passing, frame credits and observable effects on trees.
module UOp.Pass.TailTrmcTest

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
import UOp.Pass.ExpandReuse
import UOp.Pass.FrameCredits
import UOp.Pass.FrameCycles
import UOp.Pass.Layout
import UOp.Pass.Tail
import UOp.Pass.TailLoop
import UOp.Pass.TailTrmc

%default total
%hide Prelude.count

expect : (Eq a, Show a) => String -> a -> a -> Either String ()
expect label wanted got =
  if wanted == got then Right ()
  else Left (label ++ " expected " ++ show wanted ++ ", got " ++ show got)

checked : Show e => String -> Either e a -> Either String a
checked _ (Right x) = Right x
checked label (Left e) = Left (label ++ " failed with " ++ show e)

i64 : Ty
i64 = TInt W64 Signed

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
cell s c fields h = let (a,h1) = allocCell s c fields h in (VCell a, h1)

encode : Tree -> Heap -> (Val, Heap)
encode Leaf h = (VAtom 1 0,h)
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

resolve : Heap -> Val -> Either String Val
resolve h (VHole a) = checked "read initialized destination" (peekHole a h)
resolve _ v = Right v

decode : Nat -> Heap -> Val -> Either String Tree
decode Z _ _ = Left "cyclic tree"
decode (S n) h v = do
  value <- resolve h v
  case value of
    VAtom 1 0 => Right Leaf
    VCell a => case lookup a h.cells of
      Just (CellLive _ 1 1 [l,VBits W64 Signed x,r]) =>
        Node <$> decode n h l <*> pure (interpWord W64 Signed x) <*> decode n h r
      Just (CellLive _ 1 2 [x]) => Skip <$> decode n h x
      Just (CellLive _ 1 3 [VBits W64 Signed x,r]) =>
        Unary (interpWord W64 Signed x) <$> decode n h r
      Just (CellLive _ 1 4 [VCell b]) => case lookup b h.cells of
        Just (CellLive _ 2 0 [x]) => Wrapped <$> decode n h x
        _ => Left "missing wrapped subtree"
      Just (CellLive _ 1 5 [l,r,VCell b]) => case lookup b h.cells of
        Just (CellLive _ 2 1 [VBits W64 Signed x]) =>
          PairWrap <$> decode n h l <*> decode n h r <*> pure (interpWord W64 Signed x)
        _ => Left "missing sibling tag"
      _ => Left ("invalid tree cell " ++ show a)
    _ => Left ("invalid tree " ++ show value)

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
call u r v = bindNode u tree r [v] (InstCall "walk")

-- A single shared input graph varies only the statements at the recursive cut.
data Walk = MapNodes | PrintNodes | WrapNodes | Mixed | Recycle Bits64 | RecycleOuter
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
  ([call 8 2 7, bindNode 9 i64 2 [6] (InstGuard GuardNonZero CrashDivisionByZero (MkLoc "walk" 1 1)),
    node 10 2 5 9 8], [8,9,10],10)
suffix LateDrop = ([call 8 2 7, bindNode 9 TUnit 2 [0] (InstDrop DropFull), node 10 2 5 6 8], [8,9,10],10)
suffix Duplicate = ([call 8 2 7, node 9 2 8 6 8], [8,9],9)
suffix _ = (inc 2 6 9 10 1 ++ [call 8 2 5, call 11 2 7, node 12 2 8 10 11], [8,11,12],12)

walk : Walk -> UIRModule
walk which =
  let (ns,spine,out) = suffix which
      mode = case which of
        Recycle _ => Owned
        RecycleOuter => Owned
        _ => Borrow
      (extra,leaf) = the (List UOpNode, List UOpId) $ case mode of
        Owned => ([bindNode 16 TUnit 1 [0] (InstDrop DropFull)], [16])
        _ => ([], [])
      (keys,arms,regions) = the (List (Integer,RegionId), List UOpNode, List RegionNode) $ case which of
        Mixed => ([(1,2),(2,3),(3,4)],
          [field 17 tree 3 0 2 0, (mkTermNode 18 3 [17] (InstTailCall "walk")).node,
           field 19 i64 4 0 3 0, field 20 tree 4 0 3 1] ++ inc 4 19 21 22 10 ++
          [call 23 4 20, bindNode 24 (TSum 1) 4 [22,23] (InstCon 1 3 FreshCell), ret 25 4 24],
          [arm 3 0 [17] 18, arm 4 0 [19,20,23,24] 25])
        _ => ([(1,2)], [], [])
      graph = MkFnGraph "walk" tree 0
        ([tag 1 0, switch 2 0 1 keys 1, recipeNode 3 1 (PKConst (CAtom 1 0)), ret 4 1 3,
          field 5 tree 2 0 1 0, field 6 i64 2 0 1 1, field 7 tree 2 0 1 2]
          ++ extra ++ ns ++ [ret 26 2 out] ++ arms)
        ([MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 tree mode] [] [1] 2,
          arm 1 0 leaf 4, arm 2 0 ([5,6,7] ++ spine) 26] ++ regions)
  in MkUIRModule "walk" trees [] [graph]

-- Retain the unchanged subtree before the recursive call.
insertTree : UIRModule
insertTree = MkUIRModule "insert" trees [] [MkFnGraph "insert" tree 0
  [tag 2 1, switch 3 0 2 [(1,2)] 1,
   recipeNode 4 1 (PKConst (CAtom 1 0)), node 5 1 4 0 4, ret 6 1 5,
   field 7 tree 2 1 1 0, field 8 i64 2 1 1 1, field 9 tree 2 1 1 2,
   recipeNode 10 2 (PKAlu AluSLt TBool [0,8]), switch 11 2 10 [(1,3)] 4,
   bindNode 12 tree 3 [0,7] (InstCall "insert"), bindNode 13 TUnit 3 [9] InstDup,
   node 14 3 12 8 9, ret 15 3 14,
   recipeNode 16 4 (PKAlu AluSLt TBool [8,0]), switch 17 4 16 [(1,5)] 6,
   bindNode 18 tree 5 [0,9] (InstCall "insert"), bindNode 19 TUnit 5 [7] InstDup,
   node 20 5 7 8 18, ret 21 5 20,
   bindNode 22 TUnit 6 [7] InstDup, bindNode 23 TUnit 6 [9] InstDup,
   node 24 6 7 8 9, ret 25 6 24]
  [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 i64 Borrow, MkBlockArg 1 tree Borrow] [] [2] 3,
   arm 1 0 [5] 6, arm 2 0 [7,8,9] 11, arm 3 2 [13,12,14] 15, arm 4 2 [] 17,
   arm 5 4 [19,18,20] 21, arm 6 4 [22,23,24] 25]]

entry : UIRModule -> Either String FnGraph
entry m = maybe (Left "no entry") Right (find (\f => f.fnName == m.entryName) m.fns)

evaluate : UIRModule -> List Val -> Heap -> Either String (Val, Heap)
evaluate m args h = do
  f <- entry m
  case runFn 20000 m.fns f args h of
    OutReturned v h1 => Right (v,h1)
    OutFault e _ => Left (show e)
    OutExited n _ => Left ("exit " ++ show n)
    OutCrashed e _ _ => Left (show e)

checkTree : String -> UIRModule -> (Tree -> Tree) -> (Tree -> String) -> Tree -> Either String ()
checkTree label m expected output t = do
  let (arg,h) = encode t emptyHeap
  (val,h1) <- evaluate m [arg] h
  actual <- decode 200 h1 val
  expect label (expected t) actual
  let stdout = concatMap (\e => case e of EvStdout s => s; _ => "") (reverse h1.traceRev)
  expect (label ++ " stdout") (output t) stdout
  h2 <- checked "drop output" (dropVal DropFull val h1)
  f <- entry m
  h3 <- case f.params of
    [(_,Borrow)] => checked "drop input" (dropVal DropFull arg h2)
    [(_,Owned)] => Right h2
    _ => Left "unexpected tree calling convention"
  expect (label ++ " live cells") 0 h3.liveAllocCount

checkInsert : UIRModule -> Either String ()
checkInsert m = go [5,2,8,1,3,7,9,4,6,8,2] Leaf (VAtom 1 0) emptyHeap
  where
    go : List Integer -> Tree -> Val -> Heap -> Either String ()
    go [] _ current h = do
      done <- checked "drop final tree" (dropVal DropFull current h)
      expect "insertion live cells" 0 done.liveAllocCount
    go (k :: ks) expected current h = do
      (next,h1) <- evaluate m [integer k,current] h
      h2 <- checked "drop old tree" (dropVal DropFull current h1)
      actual <- decode 200 h2 next
      expect "insert" (insertKey k expected) actual
      go ks actual next h2

count : (UOpNode -> Bool) -> FnGraph -> Nat
count p g = length (filter p g.nodes)

holes : HoleKind -> FnGraph -> Nat
holes k = count (\n => n.instr == InstHole k)

loops : FnGraph -> Nat
loops g = length (filter (\r => r.kind == RgnLoop) g.regions)

-- Every suspension must be justified by the credits for this exact graph.
framed : Nat -> UIRModule -> Either String UIRModule
framed cycles m = do
  let layouts = computeLayouts m targetAppleM6
  linked <- checked "post TRMC" (checkLinked PhPostTRMC noImports m)
  paid <- checked "destination and credit" (verifySpecializations layouts m linked)
  (output ** (stats,loans)) <- runFrameCyclePlanningWithStats m layouts paid
  after <- checked "post frames" (checkLinked PhPostFrames noImports output)
  _ <- checked "frame ownership" (verifyFrameCredits layouts paid output after loans)
  let cg = computeCallGraphSccs output
  let isFastNm : String -> Bool
      isFastNm s = isSuffixOf (unpack "__fast") (unpack s)
      hasUnbounded : List Nat -> Bool
      hasUnbounded scc =
        sccHasIntraNonTail cg scc &&
        any (\i => maybe True (not . isFastNm) (lookupIdx i (map (.fnName) output.fns))) scc
        where
          lookupIdx : Nat -> List a -> Maybe a
          lookupIdx _ [] = Nothing
          lookupIdx Z (x :: _) = Just x
          lookupIdx (S k) (_ :: xs) = lookupIdx k xs
  expect "frame cycles" cycles stats.frameCyclesFound
  expect "frame operations" True (stats.frameOpsMarked >= 2 * cycles)
  expect "unbounded residual non-tail cycles" False (any hasUnbounded cg.sccs)
  Right output

lower : UIRModule -> Either String UIRModule
lower m = do
  let layouts = computeLayouts m targetAppleM6
  linked <- checked "post memory" (checkLinked PhPostMemory noImports m)
  _ <- checked "source ownership" (verifyModulePerceus layouts m linked)
  let (result, stats) = runTailPassWithStats m layouts
  expect "one TRMC plan" 1 stats.trmcLoopsLowered
  Right result

reject : Walk -> Either String ()
reject kind = do
  let m = walk kind
      layouts = computeLayouts m targetAppleM6
      (_,stats) = runTailPassWithStats m layouts
  f <- entry m
  expect "unsafe single destination" True (isNothing (lowerTrmcInFn layouts f))
  expect "unsafe split destination" 0 stats.trmcLoopsLowered

public export
runTailTrmcSuite : Either String (List String)
runTailTrmcSuite = do
  let source = walk MapNodes
      layouts = computeLayouts source targetAppleM6
  f <- entry source
  Just g <- pure (lowerTrmcInFn layouts f) | Nothing => Left "missing single loop"
  let one = { fns := [g] } source
  _ <- checked "single loop" (verifyModule PhPostTRMC noImports one)
  _ <- checked "single loop post frames" (verifyModule PhPostFrames noImports one)
  expect "single loop, left call and right destination" [1,1,1,2,1,1]
    [loops g, count (\n => n.op == OpCall) g, holes HoleRoot g, holes HoleFill g,
     holes (HoleField 2) g, holes HoleTake g]
  traverse_ (checkTree "single loop" one mapTree (const "")) examples

  split <- lower source
  e <- entry split
  [w] <- pure (filter (\g => g.fnName /= split.entryName) split.fns)
    | _ => Left "expected exactly one split worker"
  for_ [e,w] $ \f => expect "left call retained and right branch transferred" [0,0,1,1,1]
    [holes HoleRoot f, holes HoleTake f, count (\n => n.op == OpCall) f,
     holes (HoleField 2) f, count (\n => n.instr == InstTailCall w.fnName) f]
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
  bst <- entry insert
  expect "one loop with left and right destinations" [1,1,1,1,0]
    [length insert.fns, loops bst, holes (HoleField 0) bst, holes (HoleField 2) bst, count (\n => n.op == OpCall) bst]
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
  let (again, stats) = runTailPassWithStats mixed layouts
  expect "idempotent destination selection" (True,0) (again == mixed,stats.trmcLoopsLowered)
  traverse_ (checkTree "mixed arms" mixed mapTree (const "")) (shapes True 3)
  traverse_ reject [LateIO,LateGuard,LateDrop,Duplicate,LateSibling,Recycle 2]
  -- The recursive result replaces the right subtree. Only the payload
  -- is unchanged, even if the allocator happens to return the same address.
  let valid = walk (Recycle 2)
      stale = walk (Recycle 6)
  good <- checked "valid reuse shape" (checkLinked PhPostMemory noImports valid)
  _ <- checked "valid unchanged scalar" (verifyModulePerceus layouts valid good)
  shape <- checked "reuse mask shape" (checkLinked PhPostMemory noImports stale)
  Left (ErrOwnershipInFunction _ (ErrUnverifiedCredit _ _)) <- pure (verifyModulePerceus layouts stale shape)
    | Left err => Left ("wrong reuse refusal " ++ show err)
    | Right _ => Left "accepted a replaced subtree as unchanged"
  Right ["PASS: single loop and split worker destinations", "PASS: frame credits and call cycles",
         "PASS: in-order IO and exact tree values", "PASS: insertion with two hole indices",
         "PASS: nested and recycled parents", "PASS: mixed arms and repeated lowering",
         "PASS: reject observable, duplicated and recycled hole candidates"]
