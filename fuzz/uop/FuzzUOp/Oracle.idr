-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Compare observed programs, including the memory and frame obligations
||| of the physical program. Invalid cases never count as observations.
module FuzzUOp.Oracle

import Data.Bits
import Data.Either
import Data.String
import Test.Search
import UOp.Arena
import UOp.Bits
import UOp.Check
import UOp.Eval
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Defunc
import UOp.Pass.ExpandReuse
import UOp.Pass.FrameCycles
import UOp.Pass.Inline
import UOp.Pass.Layout
import UOp.Pass.Perceus
import UOp.Pass.Pipeline
import UOp.Pass.Pipeline.Steps
import UOp.Pass.ArraysFuse
import UOp.Pass.Rewrite
import UOp.Pass.SoAUnbox
import UOp.Pass.Tail
import UOp.Schedule.Apply
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire
import FuzzUOp.Model

%default total

public export
record ProcOutcome where
  constructor MkProcOutcome
  exitCode : Int
  stdout   : String

public export
Eq ProcOutcome where
  a == b = a.exitCode == b.exitCode && a.stdout == b.stdout

public export
Show ProcOutcome where
  show p = "exit=" ++ show p.exitCode ++ ", stdout=" ++ show p.stdout

export
context : Show e => String -> Either e a -> Either String a
context name = either (\e => Left (name ++ " " ++ show e)) Right

-- Only a physical program has layouts, and they say which cells are counted.
evaluate : Maybe LayoutTable -> UIRModule -> Either String EvalOutcome
evaluate layouts m = do
  Just entry <- pure (find (\f => f.fnId == m.entry) m.fns)
    | Nothing => Left "missing entry"
  Right $ case layouts of
    Nothing => runFn 20000 m.fns entry [] emptyHeap
    Just t => runFnChecked 20000 m.fns entry [] ({ uncounted := [s.sumId | s <- t.sums, not s.needsRC] } emptyHeap)

-- All generated executables return unit and print their result. An exit,
-- a machine fault or an unexpected return type is not an empty success.
export
observe : String -> Maybe LayoutTable -> UIRModule -> Either String ProcOutcome
observe stage layouts m = do
  outcome <- evaluate layouts m
  case outcome of
    OutReturned (_ ** VUnit) h => Right (MkProcOutcome 0 (fastConcat (heapStdout h)))
    OutReturned (_ ** v) _ => Left (stage ++ " returned " ++ show v)
    OutExited n _ => Left (stage ++ " exited " ++ show n)
    OutCrashed c _ _ => Left (stage ++ " crashed " ++ show c)
    OutFault f _ => Left (stage ++ " fault " ++ show f)

-- The first argument is what a wrong reader does to the program it read.
roundTrip : (UIRModule -> UIRModule) -> UIRModule -> Either String ()
roundTrip misread m = do
  expected <- context "number" (numbered m)
  got <- context "wire" (decodeModule (encodeModule m))
  unless (misread got == expected) (Left "wire changed the numbered graph")

contains : Instruction -> FnGraph -> Bool
contains i f = any (\n => n.instr == i) f.nodes

count : (Instruction -> Bool) -> UIRModule -> Nat
count p m = sum [length (filter (p . (.instr)) f.nodes) | f <- m.fns]

-- The presence of FMA hardware never licenses a change in rounding.
fpCounts : UIRModule -> List Nat
fpCounts m = [count (== InstAlu a) m | a <- [AluFMul, AluFAdd, AluFma]]

fpModule : FnGraph -> UIRModule
fpModule f = MkUIRModule f.fnId (spanning (.fnId) emptyBound [f]) [] [] [f]

checkFp : FnGraph -> Either String ()
checkFp f = do
  let m = fpModule f
  unless (contains (InstAlu AluFMul) f && contains (InstAlu AluFAdd) f) (Left "missing split multiply-add")
  roundTrip id m
  for_ [targetAppleM6, targetWasm64] $ \hw => do
    (out, _) <- context "fp" (simplified hw m)
    (again, _) <- context "fp again" (simplified hw out)
    unless (out == again) (Left "unstable floating rewrite")
    unless (fpCounts m == fpCounts out) (Left "floating contraction changed rounding")

divOp : Instruction -> Bool
divOp (InstAlu a) = elem a [AluUDiv, AluURem, AluEuclidDiv, AluEuclidMod]
divOp _ = False

bitsOp : Instruction -> Bool
bitsOp (InstAlu (AluLop3 _)) = True
bitsOp (InstAlu AluPrmt) = True
bitsOp _ = False

special : FnGraph -> Bool
special f =
  let r = measureReuseMetrics f
  in r.shallowResets + r.knownNonNullReuses + r.sameCtorReuses + r.isUniqueSwitches > 0 ||
     any (\d => contains (InstDrop d) f) [DropUniqueDeep, DropToken, DropUnshare]

-- A second application of specialization must preserve the physical graph.
-- A reset that takes its fields exists only in the pass's own output, and
-- its input check refuses it. Such a graph pays the full check instead.
recheck : LayoutTable -> UIRModule -> Either String ()
recheck layouts m = if any (any takesFields . (.nodes)) m.fns then again else do
  linked <- context "recheck" (checkLinked PhPostMemory noImports m)
  charged <- context "credits" (verifyModulePerceus layouts m linked)
  edits <- context "reuse" (runDropSpecAndExpandReuse layouts m charged)
  unless (m == revisedModule m edits) (Left "specialization changed on second application")
  where
    takesFields : UOpNode -> Bool
    takesFields n = case n.instr of InstReset (TakeFields _ _) => True; _ => False
    again : Either String ()
    again = do
      linked <- context "recheck" (checkLinked PhPostTRMC noImports m)
      map (const ()) (context "credits" (verifySpecializations layouts m linked))

export
admitted : UIRModule -> Either String (SourceGraph UOp.ExtSym.noImports)
admitted = context "admission" . admitSource noImports ProgramImage "generated"

export
physical : HwTarget -> SourceGraph UOp.ExtSym.noImports -> Either String (LayoutTable, UIRModule, UIRModule, PipelineStats)
physical hw src = do
  ready <- context "prepare" (prepareMiddleEnd hw noImports src)
  result <- context "finish" (execute (PlanFrames ready))
  let memory = memoryProgram ready
  recheck (emissionLayouts result) memory.mod
  Right (emissionLayouts result, memory.mod, emissionModule result, pipelineStats result)

-- The independent path deliberately omits scalar rewriting. It cannot
-- authorize emission. Compare each admitted intermediate with its source.
checkAt : ProcOutcome -> String -> UIRModule -> Either String ()
checkAt expected stage m = do
  actual <- observe stage Nothing m
  unless (actual == expected) (Left (stage ++ " " ++ show actual ++ " expected " ++ show expected))

rewriteKernel : GpuProfileId -> UIRModule -> Either String UIRModule
rewriteKernel p m = map fst (context "kernel rewrite" (simplified (gpuProfileTarget p) m))

export
checkPipeline : FuzzProgram -> Either String (List PipeFeat)
checkPipeline fp = do
  traverse_ checkFp fp.fpFn
  for_ fp.devicePlan $ \(p,_,m) => do
    launched <- observe "kernel" Nothing m
    for_ [ProfPtx PtxSm86, p] $ \profile => checkAt launched "rewritten kernel" !(rewriteKernel profile m)
  -- Later passes remove guards, closures and names, so only the source shows
  -- whether the codec keeps them.
  roundTrip id fp.mod
  src <- admitted fp.mod
  expected <- observe "input" Nothing fp.mod
  (closed, _) <- context "defunc" (defunctionalizeModuleChecked src.input)
  checkAt expected "defunc" closed
  ((inlined, _), _) <- context "inline" (refined closed)
  checkAt expected "inline" inlined
  ready <- context "columns" (verifyModule PhPostDefunc noImports inlined)
  let split = columns ready
      baseline = fst (runArraysPassWithStats split)
  checkAt expected "no scalar rewrite" baseline
  let table = computeLayouts baseline targetAppleM6
  (plain, _) <- context "independent memory" (placed baseline)
  skipped <- observe "independent memory" (Just table) plain
  (loops, _) <- context "independent tails" (tailed table plain)
  looped <- observe "independent tails" (Just table) loops
  scheduled <- context "schedule" (execute (ScheduleSource defaultPipelineOptions targetAppleM6 noImports src))
  let arrays = arrayModule scheduled
  checkAt expected "schedule" arrays
  (rewritten, _) <- context "scalar" (simplified targetAppleM6 arrays)
  checkAt expected "scalar" rewritten
  (final, memory, frames, st) <- physical targetAppleM6 src
  paid <- observe "counted" (Just final) memory
  last <- observe "frames" (Just final) frames
  case agree exactShow (MkSides ("input", expected) ("memory", paid)
                        [("frames", last), ("skip scalar", skipped), ("skip scalar tails", looped)]) of
    Left err => Left (show err)
    Right () => Right ()
  roundTrip id frames
  when (fp.expectStatic && st.staticPromoted == 0) (Left "closed constant was not promoted")
  when (fp.expectFrame && st.frameStats.frameCyclesFound == 0) (Left "recursive frame missing")
  let divs = count divOp arrays > count divOp rewritten
      hits = [(HitAegraphElim, count (\case InstAlu _ => True; _ => False) arrays >
                              count (\case InstAlu _ => True; _ => False) rewritten)
             ,(HitDivConstNeg, divs && any negative fp.divCorners)
             ,(HitDivConstPow2, divs && any power fp.divCorners)
             ,(HitDivConstOdd, divs && any oddDiv fp.divCorners)
             ,(HitDivConstIntMin, divs && any (\case DCIntMin => True; _ => False) fp.divCorners)
             ,(HitHwBitOps, count bitsOp fp.mod > 0)
             ,(HitFpStrictFma, isJust fp.fpFn)
             ,(HitDefuncLambda, st.defuncStats.lambdasLowered > 0)
             ,(HitZoneGuardElim, st.rwStats.guardsEliminated > 0)
             ,(HitReusePair, st.memStats.reusesPaired > 0)
             ,(HitDropSpec, any special memory.fns)
             ,(HitTrmcLoop, st.tailStats.trmcLoopsLowered > 0)
             ,(HitSelfOrAccumLoop, st.tailStats.selfLoopsLowered + st.tailStats.accumLoopsLowered > 0)
             ,(HitFrameCycle, st.frameStats.frameCyclesFound > 0)
             ,(HitArrayFuse, st.arrStats.arrayBuildsLowered > 0)
             ,(HitSoAUnbox, (unboxedStats split).arraysUnboxed > 0)]
  Right (HitZeroLeaks :: [feat | (feat, hit) <- hits, hit])
  where
    negative, power, oddDiv : DivCorner -> Bool
    negative DCNegOne = True
    negative DCNegPow2 = True
    negative DCNegOdd = True
    negative DCNegEvenNonPow2 = True
    negative _ = False
    power DCNegPow2 = True
    power DCPosPow2 = True
    power _ = False
    oddDiv DCNegOdd = True
    oddDiv DCPosOdd = True
    oddDiv _ = False

-- Only a change in a valid program's observed result kills a value mutant.
-- Rejected graphs, evaluator faults and timeouts do not count.
changed : (UIRModule -> Bool) -> (FnGraph -> FnGraph) -> UIRModule -> Either String ()
changed valid edit before =
  let after = { fns $= map edit } before in
  if before == after then Right () else
    case (valid after, observe "input" Nothing before, observe "changed" Nothing after) of
      (True, Right a, Right b) =>
        unless (a == b) (Left (show a ++ " vs " ++ show b))
      _ => Right ()

replaceNode : (UOpNode -> UOpNode) -> FnGraph -> FnGraph
replaceNode f g = { nodes $= map f } g

-- Replace a split multiply-add with an actual FMA over the same operands.
contract : FnGraph -> FnGraph
contract f = replaceNode fuse f
  where
    productAt : UOpId -> Maybe (List UOpId)
    productAt u = do
      n <- find (\v => v.nodeId == u && v.instr == InstAlu AluFMul) f.nodes
      Just n.src
    fuse : UOpNode -> UOpNode
    fuse n = case (n.instr, n.src) of
      (InstAlu AluFAdd, [x,y]) => case (productAt x, productAt y) of
        (Just [a,b], _) => allocatedNode n.nodeId n.ty n.home [a,b,y] (InstAlu AluFma)
        (_, Just [a,b]) => allocatedNode n.nodeId n.ty n.home [a,b,x] (InstAlu AluFma)
        _ => n
      _ => n

export
killBrokenFpStrict : Kill FuzzProgram
killBrokenFpStrict = MkKill "broken-fp-strict-contract" "contracted split multiply-add" $ \fp =>
  case fp.fpFn of
    Nothing => Right ()
    Just f =>
      let m = fpModule (contract f) in
      case (checkFp f, verifyModule PhPostDefunc noImports m) of
        (Right (), Right _) => unless (fpCounts (fpModule f) == fpCounts m) (Left "changed rounding")
        _ => Right ()

negativeDiv : FnGraph -> FnGraph
negativeDiv f = replaceNode corrupt f
  where
    neg : UOpNode -> Bool
    neg n = case n.instr of
      InstConst (CBits w Signed raw) => toSigned w raw < 0
      _ => False
    corrupt : UOpNode -> UOpNode
    corrupt n = case (n.instr, n.src) of
      (InstAlu op, [a,b]) =>
        if elem op [AluEuclidDiv, AluEuclidMod] && any (\d => d.nodeId == b && neg d) f.nodes
        then allocatedNode n.nodeId n.ty n.home [a,b] (InstAlu AluAdd)
        else n
      _ => n

swap : UOpNode -> UOpNode
swap n = case (n.instr, n.src) of
  (InstWhere, [c,t,f]) => allocatedNode n.nodeId n.ty n.home [c,f,t] InstWhere
  _ => n

flipTable : UOpNode -> UOpNode
flipTable n = case (n.instr, n.src) of
  (InstAlu (AluLop3 bits), [a,b,c]) =>
    allocatedNode n.nodeId n.ty n.home [a,b,c] (InstAlu (AluLop3 (xor bits 0x55)))
  _ => n

dropOne : List FnGraph -> List FnGraph
dropOne [] = []
dropOne (f :: fs) = case find (\n => n.op == OpDrop) f.nodes of
  Nothing => f :: dropOne fs
  Just n => { regions $= map (\r => { stmts $= filter (/= n.nodeId) } r) } f :: fs

leak : FuzzProgram -> Either String ()
leak p =
  case admitted p.mod >>= physical targetAppleM6 of
    Left _ => Right ()
    Right (layouts, m, _) =>
      case (evaluate (Just layouts) m, evaluate (Just layouts) ({ fns $= dropOne } m)) of
        (Right (OutReturned _ _), Right (OutFault (FaultMemoryLeak (S n)) _)) =>
          Left ("missing drop leaked " ++ show (S n) ++ " live resources")
        _ => Right ()

-- Below the native bound nobody reads a frame, so only a program that
-- outgrows the hardware stack can notice a field that was never written.
unwritten : FuzzProgram -> Either String ()
unwritten p =
  case admitted p.mod >>= physical targetAppleM6 of
    Left _ => Right ()
    Right (layouts, _, m, _) =>
      case (evaluate (Just layouts) m, evaluate (Just layouts) ({ fns $= map unstored } m)) of
        (Right (OutReturned _ _), Right (OutFault err _)) => Left ("missing frame field: " ++ show err)
        _ => Right ()
  where
    store : UOpNode -> Bool
    store n = case n.instr of InstFrameOp FrameFieldStore _ => True; _ => False
    unstored : FnGraph -> FnGraph
    unstored f =
      let gone = map (.nodeId) (filter store f.nodes)
      in { regions $= map { stmts $= filter (\u => not (elem u gone)) } } f

-- Only a kernel has a global loop, so no other rewrite can show this fault.
unread : FnGraph -> FnGraph
unread f = { nodes $= filter (not . lost), regions $= map { stmts $= filter (\u => not (elem u gone)) } } f
  where
    loops : List RegionId
    loops = mapMaybe (\n => case n.instr of InstRange AxisGlobal body => Just body; _ => Nothing) f.nodes
    lost : UOpNode -> Bool
    lost n = n.instr == InstStore && elem n.home loops
    gone : List UOpId
    gone = map (.nodeId) (filter lost f.nodes)

-- The final frames must read back as written under the same fault. Then
-- the round trip of the source is the only one that can notice it.
unsited : FuzzProgram -> Either String ()
unsited p =
  case admitted p.mod >>= physical targetAppleM6 of
    Left _ => Right ()
    Right (_, _, frames, _) =>
      if isRight (roundTrip id p.mod) && isRight (roundTrip forget frames) then roundTrip forget p.mod else Right ()
  where
    nowhere : Loc
    nowhere = MkLoc "" 0 0
    bare : UOpNode -> UOpNode
    bare n = case (n.instr, n.src) of
      (InstGuard GuardNonZero c _, [x]) => allocatedNode n.nodeId n.ty n.home [x] (InstGuard GuardNonZero c nowhere)
      (InstGuard GuardInBounds c _, [i,k]) =>
        allocatedNode n.nodeId n.ty n.home [i,k] (InstGuard GuardInBounds c nowhere)
      _ => n
    forget : UIRModule -> UIRModule
    forget = { fns $= map (replaceNode bare) }

export
mutations : List (Kill FuzzProgram)
mutations =
  [ killBrokenFpStrict
  , MkKill "broken-neg-euclid-divconst" "replace division by a negative constant" (changed source negativeDiv . (.mod))
  , MkKill "dropped-opdrop-memory-leak" "skip one scheduled drop" leak
  , MkKill "unwritten-frame-field" "skip every store into a frame" unwritten
  , MkKill "swapped-where-branch" "reverse select arms" (changed source (replaceNode swap) . (.mod))
  , MkKill "corrupted-lop3-truth-table" "flip alternate truth-table bits"
      (changed source (replaceNode flipTable) . (.mod))
  , MkKill "dead-kernel-store" "rewrite a kernel as if nobody read what its global loop stores" $ \p =>
      for_ p.devicePlan $ \(_,_,m) =>
        either (const (Right ())) (changed lowered unread) (rewriteKernel (ProfPtx PtxSm86) m)
  , MkKill "unsited-guard" "read a source program without the places of its guards" unsited
  ]
  where
    source, lowered : UIRModule -> Bool
    source = isRight . admitted
    lowered = isRight . verifyModule PhPostArrays noImports
