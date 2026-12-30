-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Contracts for inlining, constructor specialization and string writers.
||| Each optimized entry must validate and give the specified result.
module UOp.Pass.Test.Inline


import Data.DPair
import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.Check
import UOp.Eval
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Pass
import UOp.Pass.Defunc.Types
import UOp.Pass.Demand
import UOp.Pass.Inline
import UOp.Pass.Inline.Caf
import UOp.Pass.Layout
import UOp.Pass.Perceus
import UOp.Pass.Pipeline
import UOp.Pass.Rewrite
import UOp.Pass.StrWriter
import UOp.Pass.Test.Pipeline

%default total

pairTy, maybeTy, closTy : Ty
pairTy = TSum 0
maybeTy = TSum 1
closTy = TSum 2

testSums : List (Nat, List (List Ty))
testSums = [(0, [[i64Ty, i64Ty]]), (1, [[], [i64Ty]]), (2, [[i64Ty], []])]

twoInts : List BlockArg
twoInts = [MkBlockArg 0 i64Ty Borrow, MkBlockArg 1 i64Ty Borrow]

flagAndInt : List BlockArg
flagAndInt = [MkBlockArg 0 TBool Borrow, MkBlockArg 1 i64Ty Borrow]

cStr : UOpId -> RegionId -> String -> UOpNode
cStr id r s = bindNode id TStr r [] (InstConst (CStr s))

cI64 : UOpId -> RegionId -> Integer -> UOpNode
cI64 id r n = bindNode id i64Ty r [] (InstConst (CBits W64 Signed n))

catStr : UOpId -> RegionId -> List UOpId -> UOpNode
catStr id r xs = bindNode id TStr r xs (InstExtCall (BuiltinCall SymStrConcat))

retN : UOpId -> RegionId -> UOpId -> UOpNode
retN id r v = (mkTermNode id r [v] InstReturn).node

fnRoot : List BlockArg -> List UOpId -> UOpId -> RegionNode
fnRoot args ss t = MkRegionNode 0 Nothing RgnFnBody args [] ss t

swArm : RegionId -> RegionId -> List UOpId -> UOpId -> RegionNode
swArm r p ss t = MkRegionNode r (Just p) RgnSwitchArm [] [] ss t

wrapParen : Nat -> RegionId -> String -> String -> UOpId -> List UOpNode
wrapParen base r l rS mid =
  [ cStr (idAt base) r l, cStr (idAt (base + 1)) r rS
  , catStr (idAt (base + 2)) r [idAt base, mid, idAt (base + 1)], retN (idAt (base + 3)) r (idAt (base + 2)) ]

swRecHead : Nat -> UOpId -> UOpNode -> Nat -> List UOpNode
swRecHead eq0 nArg baseTerm sub0 =
  [ cI64 (idAt eq0) 0 0, bindNode (idAt (eq0 + 1)) TBool 0 [nArg, idAt eq0] (InstAlu AluEq)
  , (mkTermNode (idAt (eq0 + 2)) 0 [idAt (eq0 + 1)] (InstSwitch [(1, 1)] 2)).node, baseTerm
  , cI64 (idAt sub0) 2 1, bindNode (idAt (sub0 + 1)) i64Ty 2 [nArg, idAt sub0] (InstAlu AluSub) ]

mkGuardLeafMod : UIRModule
mkGuardLeafMod =
  let safeDiv = MkFnGraph 0 "safe_div" i64Ty 0
        [ bindNode 2 i64Ty 0 [1] (InstGuard GuardNonZero CrashDivisionByZero (MkLoc "" 0 0))
        , bindNode 3 i64Ty 0 [0, 2] (InstAlu AluEuclidDiv), retN 4 0 3 ]
        [ fnRoot twoInts [2] 4 ]
      caller = MkFnGraph 1 "main_div" i64Ty 0
        [ bindNode 2 i64Ty 0 [0, 1] (InstCall 0), retN 3 0 2 ]
        [ fnRoot twoInts [2] 3 ]
  in moduleOf caller.fnId [] [] [safeDiv, caller]

mkConEtaMod : UIRModule
mkConEtaMod =
  let fg = MkFnGraph 0 "id_pair" pairTy 0
        [ bindNode 1 i64Ty 0 [0] (InstField 0 0 0), bindNode 2 i64Ty 0 [0] (InstField 0 0 1)
        , bindNode 3 pairTy 0 [1, 2] (InstCon 0 0 FreshCell), retN 4 0 3 ]
        [ fnRoot [MkBlockArg 0 pairTy Owned] [1, 2, 3] 4 ]
  in moduleOf fg.fnId testSums [] [fg]

-- Subtraction distinguishes the two orders of the unboxed join arguments.
mkProductJoinMod : UIRModule
mkProductJoinMod =
  let args = flagAndInt ++ [MkBlockArg 2 i64Ty Borrow]
      fg = MkFnGraph 0 "pick_pair" i64Ty 0
        [ (mkTermNode 3 0 [0] (InstSwitch [(1, 2)] 3)).node
        , bindNode 5 i64Ty 1 [4] (InstField 0 0 0), bindNode 6 i64Ty 1 [4] (InstField 0 0 1)
        , bindNode 7 i64Ty 1 [5, 6] (InstAlu AluSub), retN 8 1 7
        , bindNode 9 pairTy 2 [1, 2] (InstCon 0 0 FreshCell), (mkTermNode 10 2 [9] (InstJump 1)).node
        , bindNode 11 pairTy 3 [2, 1] (InstCon 0 0 FreshCell), (mkTermNode 12 3 [11] (InstJump 1)).node ]
        [ MkRegionNode 0 Nothing RgnFnBody args [(0, 1)] [] 3
        , MkRegionNode 1 (Just 0) RgnJoin [MkBlockArg 4 pairTy Owned] [] [5, 6] 8
        , swArm 2 0 [9] 10, swArm 3 0 [11] 12 ]
  in moduleOf fg.fnId testSums [] [fg]

mkTagWhereMod : UIRModule
mkTagWhereMod =
  let fg = MkFnGraph 0 "is_just_cond" TBool 0
        [ bindNode 2 maybeTy 0 [1] (InstCon 1 1 FreshCell), bindNode 3 maybeTy 0 [] (InstConst (CAtom 1 0))
        , bindNode 4 maybeTy 0 [0, 2, 3] InstWhere, bindNode 5 u32Ty 0 [4] InstTag
        , (mkTermNode 6 0 [5] (InstSwitch [(1, 1)] 2)).node
        , bindNode 7 TBool 1 [] (InstConst (CBool True)), retN 8 1 7
        , bindNode 9 TBool 2 [] (InstConst (CBool False)), retN 10 2 9 ]
        [ fnRoot flagAndInt [2, 4, 5] 6, swArm 1 0 [] 8, swArm 2 0 [] 10 ]
  in moduleOf fg.fnId testSums [] [fg]

mkThreadJoinMod : UIRModule
mkThreadJoinMod =
  let fg = MkFnGraph 0 "thread_maybe" i64Ty 0
        [ (mkTermNode 2 0 [0] (InstSwitch [(1, 4)] 5)).node
        , bindNode 4 u32Ty 1 [3] InstTag, (mkTermNode 5 1 [4] (InstSwitch [(1, 2)] 3)).node
        , bindNode 6 i64Ty 2 [3] (InstField 1 1 0), cI64 7 2 10
        , bindNode 8 i64Ty 2 [6, 7] (InstAlu AluAdd), retN 9 2 8, cI64 10 3 0, retN 11 3 10
        , bindNode 12 maybeTy 4 [1] (InstCon 1 1 FreshCell), (mkTermNode 13 4 [12] (InstJump 1)).node
        , bindNode 14 maybeTy 5 [] (InstConst (CAtom 1 0)), (mkTermNode 15 5 [14] (InstJump 1)).node ]
        [ MkRegionNode 0 Nothing RgnFnBody flagAndInt [(0, 1)] [] 2
        , MkRegionNode 1 (Just 0) RgnJoin [MkBlockArg 3 maybeTy Owned] [] [4] 5
        , swArm 2 1 [6] 9, swArm 3 1 [] 11, swArm 4 0 [12] 13, swArm 5 0 [] 15 ]
  in moduleOf fg.fnId testSums [] [fg]

-- The captured addend stays fixed across the recursive call.
mkSpecClosMod : UIRModule
mkSpecClosMod =
  let args = [MkBlockArg 0 closTy Borrow, MkBlockArg 1 i64Ty Borrow]
      applyClos = MkFnGraph 0 "apply_clos" i64Ty 0
        [ bindNode 2 u32Ty 0 [0] InstTag, (mkTermNode 3 0 [2] (InstSwitch [(0, 1)] 2)).node
        , bindNode 4 i64Ty 1 [0] (InstField 2 0 0), bindNode 5 i64Ty 1 [1, 4] (InstAlu AluAdd), retN 6 1 5
        , (mkTermNode 7 2 [] (InstCrash CrashPremiseFalse (MkLoc "" 0 0))).node ]
        [ fnRoot args [2] 3, swArm 1 0 [4] 6, swArm 2 0 [] 7 ]
      sumWith = MkFnGraph 1 "sum_with" i64Ty 0
        (swRecHead 3 1 (retN 6 1 2) 8 ++
         [ bindNode 7 i64Ty 2 [0, 1] (InstCall 0)
         , bindNode 10 i64Ty 2 [2, 7] (InstAlu AluAdd)
         , (mkTermNode 11 2 [0, 9, 10] (InstTailCall 1)).node ])
        [ fnRoot (args ++ [MkBlockArg 2 i64Ty Borrow]) [] 5, swArm 1 0 [] 6, swArm 2 0 [7] 11 ]
      entry = MkFnGraph 2 "spec_entry" i64Ty 0
        [ bindNode 2 closTy 0 [0] (InstCon 2 0 FreshCell), cI64 3 0 0
        , bindNode 4 i64Ty 0 [2, 1, 3] (InstCall 1), retN 5 0 4 ]
        [ fnRoot twoInts [2, 4] 5 ]
  in moduleOf entry.fnId testSums [] [applyClos, sumWith, entry]

mkNonEscapingMemoMod : UIRModule
mkNonEscapingMemoMod =
  let fg = MkFnGraph 0 "force_local" i64Ty 0
        [ bindNode 1 (TMemo i64Ty) 0 [0] (InstMemoDelay False 1)
        , bindNode 2 i64Ty 0 [1] (InstMemoForce (MkLoc "" 0 0)), retN 3 0 2
        , cI64 5 1 3, bindNode 6 i64Ty 1 [4, 5] (InstAlu AluMul)
        , cI64 7 1 1, bindNode 8 i64Ty 1 [6, 7] (InstAlu AluAdd), retN 9 1 8 ]
        [ fnRoot [MkBlockArg 0 i64Ty Borrow] [1, 2] 3
        , MkRegionNode 1 (Just 0) RgnMemo [MkBlockArg 4 i64Ty Owned] [] [] 9 ]
  in moduleOf fg.fnId [] [] [fg]

signed : Integer -> Val
signed = mkVBits W64 Signed

eval : UIRModule -> FnGraph -> List Val -> Heap -> Tested Val
eval m f args heap = map fst (evalFn m f.fnName args heap)

-- Keep the exact caller before inlining, even when the planner edits its
-- representation. The post-inline graph alone cannot show a lost obligation.
refined : UIRModule -> Tested ((UIRModule, FnGraph, InlineStats), FnGraph)
refined m = do
  src <- fixture (LibraryImage []) m.entryName m
  Pass.Revised (closed, _) rev <- assertOk "close" (defunctionalizeModuleChecked noImports src)
  linked <- assertOk "link" (linkProgram closed)
  Pass.Revised plan _ <- assertOk "demands" $
    takeInput (\p => Either VerifyError (Change {a=DemandPlan noImports} src Nothing Nothing PhPostDefunc PhPostDefunc
      (programModule p) (\r => programModule (plannedProgram r)))) (enterStage (AtStartInline OptNotesOff) closed rev linked) $
      \_, p, _, lk => discoverDemands src noImports p lk
  prior <- entryGraph (programModule (plannedProgram plan))
  done <- assertOk "inline" (runInlining OptNotesOff (plannedProgram plan) (plannedDemands plan) (plannedGraph plan) (plannedLink plan))
  first <- entryGraph done.inlinedModule
  Right ((done.inlinedModule, first, done.inlinedStats), prior)

export
inlined : UIRModule -> Tested (UIRModule, FnGraph, InlineStats)
inlined m = map fst (refined m)

-- Both parity workers have an outside caller and a backedge. Only the relay
-- on the even-to-odd edge can disappear without copying a recursive body.
sharedCycle : Tested String
sharedCycle = do
  let arg = [MkBlockArg 0 i64Ty Borrow]
      worker : FnId -> String -> Integer -> FnId -> FnGraph
      worker fn name base next = MkFnGraph fn name i64Ty 0
        (swRecHead 1 0 (retN 5 1 4) 6 ++
          [cI64 4 1 base, (mkTermNode 8 2 [7] (InstTailCall next)).node])
        [fnRoot arg [] 3, swArm 1 0 [] 5, swArm 2 0 [] 8]
      relay = MkFnGraph 2 "relay" i64Ty 0 [(mkTermNode 1 0 [0] (InstTailCall 1)).node] [fnRoot arg [] 1]
      entry = MkFnGraph 3 "parity" i64Ty 0
        [ bindNode 2 i64Ty 0 [0] (InstCall 0), bindNode 3 i64Ty 0 [1] (InstCall 1)
        , bindNode 4 i64Ty 0 [2, 3] (InstAlu AluSub), retN 5 0 4 ]
        [fnRoot twoInts [2, 3] 5]
  (m, root, stats) <- inlined (moduleOf entry.fnId [] [] [worker 0 "even" 1 2, worker 1 "odd" 0 0, relay, entry])
  let [a,b] = filter (\f => f.fnId /= root.fnId) m.fns | _ => Left (Broken "expected two shared parity workers")
  let calls = mapMaybe directCall root.nodes
      linked : FnGraph -> FnGraph -> Bool
      linked = \f, g => elem (MkCallTarget DirectCall f.fnId) calls &&
                        mapMaybe directCall f.nodes == [MkCallTarget TailCall g.fnId]
  values <- traverse (\(x,y) => eval m root [signed x, signed y] emptyHeap) (the (List (Integer, Integer)) [(2,4),(3,5),(2,3)])
  assertEq "Inlining retires a private relay while keeping both recursive workers shared"
    (True, True, 2, 0, map signed [1, -1, 0])
    (stats.tailCallsInlined > 0, linked a b && linked b a, length calls, countOp OpSwitch root, values)

shared : UIRModule -> Tested (UIRModule, FnGraph, Nat)
shared m = do
  src <- fixture (LibraryImage []) m.entryName m
  body <- probeSimplify targetAppleM6 m
  valid <- assertOk "simplified" (checkLinked PhPostArrays noImports body.simplified)
  Pass.Revised done _ <- assertOk "memoized" (memoizePureCafs src body.simplified valid)
  first <- entryGraph done.memoized
  Right (done.memoized, first, done.cafCount)

withWriters : UIRModule -> Tested (UIRModule, FnGraph, StrWriterStats)
withWriters m = do
  (cached, _, _) <- shared m
  let done = lowerStringWriters cached
  _ <- assertOk "string writers" (checkLinked PhPostArrays noImports done.written)
  first <- entryGraph done.written
  Right (done.written, first, done.writerStats)

-- Use the post-rewrite entry point so inlining cannot erase the relay.
-- Appending after a tail edge is legal only outside its cycle.
writerTail : Bool -> Tested String
writerTail cyclic = do
  let arg = [MkBlockArg 0 i64Ty Borrow]
      wrap = MkFnGraph 0 "wrap" TStr 0
        ([ cI64 1 0 1, bindNode 2 i64Ty 0 [0, 1] (InstAlu AluSub)
         , (mkTermNode 3 0 [0] (InstSwitch [(0, 1), (1, 2)] 3)).node
         , cStr 4 1 "*", retN 5 1 4, bindNode 6 TStr 2 [2] (InstCall 0)
         , (mkTermNode 11 3 [2] (InstTailCall 1)).node ] ++ wrapParen 7 2 "(" ")" 6)
        [fnRoot arg [] 3, swArm 1 0 [] 5, swArm 2 0 [6, 9] 10, swArm 3 0 [] 11]
      relay = if cyclic
        then MkFnGraph 1 "relay" TStr 0 [(mkTermNode 1 0 [0] (InstTailCall 0)).node] [fnRoot arg [] 1]
        else MkFnGraph 1 "relay" TStr 0 [cStr 1 0 "#", retN 2 0 1] [fnRoot arg [] 2]
      input = moduleOf wrap.fnId [] [] [wrap, relay]
      expected : (Nat, Nat, Val) = if cyclic then (0, 1, (_ ** VStr ['(', '*', ')'])) else (1, 0, (_ ** VStr ['#']))
  (out, entry, stats) <- withWriters input
  result <- eval out entry [signed 4] emptyHeap
  assertEq (if cyclic then "Writer preserves mutual tail transfers" else "Writer accepts an acyclic tail exit")
    expected (stats.selfRecLowered, countOp OpTailCall entry, result)

mkPureCafMod : UIRModule
mkPureCafMod =
  let work = MkFnGraph 0 "work_fn" i64Ty 0
        [ cI64 1 0 2, bindNode 2 i64Ty 0 [0, 1] (InstAlu AluMul), retN 3 0 2 ]
        [ fnRoot [MkBlockArg 0 i64Ty Borrow] [] 3 ]
      caf = MkFnGraph 1 "big_const" i64Ty 0
        [ cI64 0 0 21, bindNode 1 i64Ty 0 [0] (InstCall 0), retN 2 0 1 ]
        [ fnRoot [] [1] 2 ]
      entry = MkFnGraph 2 "caf_entry" i64Ty 0
        [ bindNode 0 i64Ty 0 [] (InstCall 1), bindNode 1 i64Ty 0 [] (InstCall 3)
        , bindNode 2 i64Ty 0 [0, 1] (InstAlu AluAdd), retN 3 0 2 ]
        [ fnRoot [] [0, 1] 3 ]
      other = MkFnGraph 3 "other_use" i64Ty 0 [ bindNode 0 i64Ty 0 [] (InstCall 1), retN 1 0 0 ] [ fnRoot [] [0] 1 ]
  in moduleOf entry.fnId [] [] [work, caf, entry, other]

mkTailAccStrMod : UIRModule
mkTailAccStrMod =
  let args = [MkBlockArg 0 i64Ty Borrow, MkBlockArg 1 TStr Borrow, MkBlockArg 2 TStr Owned]
      rep = MkFnGraph 0 "rep_tail" TStr 0
        (swRecHead 3 0 (retN 6 1 2) 8 ++
         [ catStr 7 2 [2, 1], (mkTermNode 10 2 [9, 1, 7] (InstTailCall 0)).node ])
        [ fnRoot args [] 5, swArm 1 0 [] 6, swArm 2 0 [7] 10 ]
  in moduleOf rep.fnId [] [] [rep]

-- A formatter joins two alternative pieces before calling a separate
-- append function. Even one edge forwarding the prefix would alias it.
data PieceFlow = OrderedPieces | ReversedPieces | SharedPrefix

pieceLeaf : List UOpId -> FnGraph
pieceLeaf order = MkFnGraph 1 "pieces" TStr 0 [catStr 2 0 order, retN 3 0 2]
  [fnRoot [MkBlockArg 0 TStr Borrow, MkBlockArg 1 TStr Borrow] [2] 3]

joinedText : PieceFlow -> UIRModule
joinedText flow =
  let order : List UOpId = case flow of ReversedPieces => [1, 0]; _ => [0, 1]
      other : UOpId = case flow of SharedPrefix => 2; _ => 14
      args = [MkBlockArg 0 i64Ty Borrow, MkBlockArg 1 TBool Borrow, MkBlockArg 2 TStr Owned]
      rep = MkFnGraph 0 "format" TStr 0
        (swRecHead 3 0 (retN 6 1 2) 7 ++
         [ (mkTermNode 9 2 [1] (InstSwitch [(1, 4)] 5)).node
         , cStr 10 4 "x", (mkTermNode 11 4 [10] (InstJump 3)).node
         , cStr 14 5 "y", (mkTermNode 15 5 [other] (InstJump 3)).node
         , bindNode 13 TStr 3 [2, 12] (InstCall 1)
         , (mkTermNode 16 3 [8, 1, 13] (InstTailCall 0)).node ])
        [ fnRoot args [] 5, swArm 1 0 [] 6, MkRegionNode 2 (Just 0) RgnSwitchArm [] [(0, 3)] [] 9
        , MkRegionNode 3 (Just 2) RgnJoin [MkBlockArg 12 TStr Owned] [] [13] 16
        , swArm 4 2 [] 11, swArm 5 2 [] 15 ]
  in moduleOf rep.fnId [] [] [rep, pieceLeaf order]

-- A right fold entered from a shared join. Its suffix goes through an
-- identity after the self-call, then the enclosing append is a tail call.
nestedText : Bool -> UIRModule
nestedText duplicate =
  let ident = MkFnGraph 2 "unchanged" TStr 0 [retN 1 0 0] [fnRoot [MkBlockArg 0 TStr Owned] [] 1]
      fg = MkFnGraph 0 "nest" TStr 0
        (swRecHead 2 1 (retN 6 1 5) 7 ++
         [ cStr 5 1 ".", (mkTermNode 9 2 [0] (InstSwitch [(1, 4)] 5)).node
         , cStr 10 4 "[", (mkTermNode 11 4 [10] (InstJump 3)).node
         , cStr 12 5 "<", (mkTermNode 13 5 [12] (InstJump 3)).node
         , bindNode 15 TStr 3 [0, 8] (InstCall 0), cStr 16 3 "]"
         , bindNode 17 TStr 3 [16] (InstCall 2), catStr 18 3 [15, 17]
         , (mkTermNode 19 3 [if duplicate then 15 else 14, 18] (InstTailCall 1)).node ])
        [ fnRoot flagAndInt [] 4, swArm 1 0 [] 6, MkRegionNode 2 (Just 0) RgnSwitchArm [] [(0, 3)] [] 9
        , MkRegionNode 3 (Just 2) RgnJoin [MkBlockArg 14 TStr Owned] [] [15, 17, 18] 19
        , swArm 4 2 [] 11, swArm 5 2 [] 13 ]
  in moduleOf fg.fnId [] [] [fg, pieceLeaf [0, 1], ident]

mkSelfRecStrMod : UIRModule
mkSelfRecStrMod =
  let wrap = MkFnGraph 0 "wrap_rec" TStr 0
        (swRecHead 1 0 (retN 5 1 4) 6 ++
         [ cStr 4 1 "*", bindNode 8 TStr 2 [7] (InstCall 0) ] ++ wrapParen 9 2 "(" ")" 8)
        [ fnRoot [MkBlockArg 0 i64Ty Borrow] [] 3, swArm 1 0 [] 5, swArm 2 0 [8, 11] 12 ]
  in moduleOf wrap.fnId [] [] [wrap]

mkShowParensSelfRecMod : UIRModule
mkShowParensSelfRecMod =
  let fg = MkFnGraph 0 "show_nest" TStr 0
        (swRecHead 2 1 (retN 6 1 5) 7 ++
         [ cStr 5 1 "Open", bindNode 9 TBool 2 [] (InstConst (CBool True))
         , bindNode 10 TStr 2 [9, 8] (InstCall 0)
         , cStr 11 2 "Wrap ", catStr 12 2 [11, 10]
         , (mkTermNode 13 2 [0] (InstSwitch [(1, 4)] 3)).node, retN 14 3 12 ] ++
         wrapParen 15 4 "(" ")" 12)
        [ fnRoot flagAndInt [] 4, swArm 1 0 [] 6, swArm 2 0 [10, 12] 13, swArm 3 2 [] 14, swArm 4 2 [17] 18 ]
  in moduleOf fg.fnId [] [] [fg]

-- An arm that discards the recursive call must refuse lowering so eager
-- crashes or divergence inside the call are never skipped.
mkSwitchSkipSelfMod : UIRModule
mkSwitchSkipSelfMod =
  let fg = MkFnGraph 0 "skip_rec" TStr 0
        (swRecHead 2 1 (mkTermNode 5 1 [] (InstCrash CrashNoClauseMatched (MkLoc "" 0 0))).node 6 ++
         [ bindNode 8 TStr 2 [0, 7] (InstCall 0)
         , (mkTermNode 9 2 [0] (InstSwitch [(1, 4)] 3)).node ] ++
         wrapParen 10 3 "(" ")" 8 ++ [ cStr 14 4 "dropped", retN 15 4 14 ])
        [ fnRoot flagAndInt [] 4, swArm 1 0 [] 5, swArm 2 0 [8] 9, swArm 3 2 [12] 13, swArm 4 2 [] 15 ]
  in moduleOf fg.fnId [] [] [fg]

-- A non-concat statement after the self-call before the switch must refuse
-- lowering instead of hoisting or dropping effects.
mkSwitchGuardAfterSelfMod : UIRModule
mkSwitchGuardAfterSelfMod =
  let fg = MkFnGraph 0 "guard_after_rec" TStr 0
        (swRecHead 2 1 (retN 6 1 5) 7 ++
         [ cStr 5 1 "*", bindNode 9 TStr 2 [0, 8] (InstCall 0)
         , bindNode 10 i64Ty 2 [8] (InstGuard GuardNonZero CrashDivisionByZero (MkLoc "" 0 0))
         , (mkTermNode 11 2 [0] (InstSwitch [(1, 4)] 3)).node, retN 12 3 9 ] ++
         wrapParen 13 4 "(" ")" 9)
        [ fnRoot flagAndInt [] 4, swArm 1 0 [] 6, swArm 2 0 [9, 10] 11, swArm 3 2 [] 12, swArm 4 2 [15] 16 ]
  in moduleOf fg.fnId [] [] [fg]

-- Reusing the self-call twice in a switch arm must refuse lowering.
mkSwitchDupSelfMod : UIRModule
mkSwitchDupSelfMod =
  let fg = MkFnGraph 0 "dup_rec" TStr 0
        (swRecHead 2 1 (retN 6 1 5) 7 ++
         [ cStr 5 1 "*", bindNode 9 TStr 2 [0, 8] (InstCall 0)
         , cStr 10 2 "a", catStr 11 2 [10, 9]
         , (mkTermNode 12 2 [0] (InstSwitch [(1, 4)] 3)).node
         , retN 13 3 11, catStr 14 4 [11, 11], retN 15 4 14 ])
        [ fnRoot flagAndInt [] 4, swArm 1 0 [] 6, swArm 2 0 [9, 11] 12, swArm 3 2 [] 13, swArm 4 2 [14] 15 ]
  in moduleOf fg.fnId [] [] [fg]

-- Depth-2 nested switch after a single self-call with mixed tail/framed leaves.
mkNestedShowParensSelfRecMod : UIRModule
mkNestedShowParensSelfRecMod =
  let args = [MkBlockArg 0 TBool Borrow, MkBlockArg 1 TBool Borrow, MkBlockArg 2 i64Ty Borrow]
      fg = MkFnGraph 0 "show_nested" TStr 0
        (swRecHead 3 2 (retN 7 1 6) 8 ++
         [ cStr 6 1 "Open", bindNode 10 TBool 2 [] (InstConst (CBool True))
         , bindNode 11 TStr 2 [10, 1, 9] (InstCall 0)
         , cStr 12 2 "Tag ", catStr 13 2 [12, 11]
         , (mkTermNode 14 2 [1] (InstSwitch [(1, 4)] 3)).node
         , (mkTermNode 15 3 [0] (InstSwitch [(1, 6)] 5)).node, retN 16 5 13 ] ++
         wrapParen 17 6 "(" ")" 13 ++
         [ cStr 21 4 "[", cStr 22 4 "]", catStr 23 4 [21, 13, 22]
         , (mkTermNode 24 4 [0] (InstSwitch [(1, 8)] 7)).node, retN 25 7 23 ] ++
         wrapParen 26 8 "(" ")" 23)
        [ fnRoot args [] 5, swArm 1 0 [] 7, swArm 2 0 [11, 13] 14, swArm 3 2 [] 15
        , swArm 4 2 [23] 24, swArm 5 3 [] 16, swArm 6 3 [19] 20, swArm 7 4 [] 25, swArm 8 4 [28] 29 ]
  in moduleOf fg.fnId [] [] [fg]

-- A depth-2 leaf discarding the self-call must refuse lowering and preserve
-- eager crashes inside the recursive call.
mkNestedSwitchSkipSelfMod : UIRModule
mkNestedSwitchSkipSelfMod =
  let args = [MkBlockArg 0 TBool Borrow, MkBlockArg 1 TBool Borrow, MkBlockArg 2 i64Ty Borrow]
      fg = MkFnGraph 0 "skip_nested" TStr 0
        (swRecHead 3 2 (mkTermNode 6 1 [] (InstCrash CrashNoClauseMatched (MkLoc "" 0 0))).node 7 ++
         [ bindNode 9 TStr 2 [0, 1, 8] (InstCall 0)
         , (mkTermNode 10 2 [1] (InstSwitch [(1, 4)] 3)).node
         , (mkTermNode 11 3 [0] (InstSwitch [(1, 6)] 5)).node ] ++
         wrapParen 12 5 "(" ")" 9 ++ [ cStr 16 6 "dropped", retN 17 6 16 ] ++
         wrapParen 18 4 "[" "]" 9)
        [ fnRoot args [] 5, swArm 1 0 [] 6, swArm 2 0 [9] 10, swArm 3 2 [] 11
        , swArm 4 2 [20] 21, swArm 5 3 [14] 15, swArm 6 3 [] 17 ]
  in moduleOf fg.fnId [] [] [fg]

-- Bug #1: arm-peeling a retained Unique callee must trigger verifyPreRetained
-- and enforce exclusivity after switch collapse (both with and without InstField).
mkRetainedPeelMod : Bool -> Bool -> UIRModule
mkRetainedPeelMod readField shared =
  let arm1 = if readField
        then [ bindNode 3 i64Ty 1 [0] (InstField 0 0 0), cI64 4 1 1, bindNode 5 i64Ty 1 [3, 4] (InstAlu AluAdd)
             , bindNode 6 (TSum 0) 1 [5, 4] (InstCon 0 0 FreshCell), retN 7 1 6 ]
        else [ cI64 4 1 1, bindNode 6 (TSum 0) 1 [4, 4] (InstCon 0 0 FreshCell), retN 7 1 6 ]
      bump = MkFnGraph 0 "bump_box" (TSum 0) 0
        ([ bindNode 1 u32Ty 0 [0] InstTag, (mkTermNode 2 0 [1] (InstSwitch [(0, 1)] 2)).node ] ++ arm1 ++
         [ cI64 8 2 0, bindNode 9 (TSum 0) 2 [8] (InstCon 0 1 FreshCell), retN 10 2 9 ])
        [ fnRoot [MkBlockArg 0 (TSum 0) Unique] [1] 2
        , swArm 1 0 (if readField then [3, 6] else [6]) 7, swArm 2 0 [9] 10 ]
      caller = MkFnGraph 1 "peel_entry" (TSum 1) 0
        ([ bindNode 1 (TSum 0) 0 [0, 0] (InstCon 0 0 FreshCell), bindNode 2 (TSum 0) 0 [1] (InstCall 0) ] ++
         (if shared
            then [ bindNode 3 (TSum 1) 0 [2, 1] (InstCon 1 0 FreshCell), retN 4 0 3 ]
            else [ bindNode 3 (TSum 1) 0 [2, 2] (InstCon 1 1 FreshCell), retN 4 0 3 ]))
        [ fnRoot [MkBlockArg 0 i64Ty Borrow] [1, 2, 3] 4 ]
  in moduleOf caller.fnId [(0, [[i64Ty, i64Ty], [i64Ty]]), (1, [[TSum 0, TSum 0], [TSum 0, TSum 0]])] [] [bump, caller]

-- Bug #2: InstReset on a promoted InstField must enforce child exclusivity
-- while keeping in-place reuse when both outer shell and inner child are unique.
mkNestedFieldResetMod : Bool -> UIRModule
mkNestedFieldResetMod shared =
  let bump = MkFnGraph 0 "bump_nested" (TSum 0) 0
        [ bindNode 1 i64Ty 0 [0] (InstField 0 0 0), bindNode 2 (TSum 1) 0 [0] (InstField 0 0 3)
        , bindNode 3 u32Ty 0 [2] InstTag, (mkTermNode 4 0 [3] (InstSwitch [(1, 1)] 2)).node
        , bindNode 5 i64Ty 1 [2] (InstField 1 1 0), bindNode 14 (TSum 1) 1 [2] (InstField 1 1 1)
        , cI64 6 1 1, bindNode 7 i64Ty 1 [5, 6] (InstAlu AluAdd)
        , bindNode 8 (TSum 1) 1 [7, 14] (InstCon 1 1 FreshCell)
        , bindNode 9 (TSum 0) 1 [1, 1, 1, 8] (InstCon 0 0 FreshCell), retN 10 1 9
        , bindNode 11 (TSum 1) 2 [] (InstConst (CAtom 1 0))
        , bindNode 12 (TSum 0) 2 [1, 1, 1, 11] (InstCon 0 0 FreshCell), retN 13 2 12 ]
        [ fnRoot [MkBlockArg 0 (TSum 0) Unique] [1, 2, 3] 4, swArm 1 0 [5, 14, 8, 9] 10, swArm 2 0 [12] 13 ]
      entry = MkFnGraph 1 "nested_entry" (TSum 0) 0
        ([ bindNode 9 (TSum 1) 0 [] (InstConst (CAtom 1 0))
         , bindNode 1 (TSum 1) 0 [0, 9] (InstCon 1 1 FreshCell)
         , bindNode 2 (TSum 0) 0 [0, 0, 0, 1] (InstCon 0 0 FreshCell)
         , bindNode 3 (TSum 0) 0 [2] (InstCall 0) ] ++
         (if shared
            then [ bindNode 4 i64Ty 0 [3] (InstField 0 0 0)
                 , bindNode 5 (TSum 0) 0 [4, 0, 0, 1] (InstCon 0 0 FreshCell), retN 6 0 5 ]
            else [ retN 4 0 3 ]))
        [ fnRoot [MkBlockArg 0 i64Ty Borrow] (if shared then [1, 2, 3, 4, 5] else [1, 2, 3]) (if shared then 6 else 4) ]
  in moduleOf entry.fnId [(0, [[i64Ty, i64Ty, i64Ty, TSum 1]]), (1, [[], [i64Ty, TSum 1]])] [] [bump, entry]

mkIfConvMinMod : Ty -> (cmp : AluOp) -> {auto 0 two : aluArity cmp = 2} -> UIRModule
mkIfConvMinMod t cmp {two} =
  let fg = MkFnGraph 0 "ordered_choice" t 0
        [ bindNode 2 TBool 0 [0, 1] (InstAlu cmp) {arity = two}, (mkTermNode 3 0 [2] (InstSwitch [(1, 1)] 2)).node
        , retN 4 1 0, retN 5 2 1 ]
        [ fnRoot [MkBlockArg 0 t Borrow, MkBlockArg 1 t Borrow] [] 3, swArm 1 0 [] 4, swArm 2 0 [] 5 ]
  in moduleOf fg.fnId [] [] [fg]

mkTwoCallRetireMod : UIRModule
mkTwoCallRetireMod =
  let helper = MkFnGraph 0 "inc1" i64Ty 0
        [ cI64 1 0 1, bindNode 2 i64Ty 0 [0, 1] (InstAlu AluAdd), retN 3 0 2 ]
        [ fnRoot [MkBlockArg 0 i64Ty Borrow] [] 3 ]
      caller = MkFnGraph 1 "two_calls" i64Ty 0
        [ bindNode 2 i64Ty 0 [0] (InstCall 0)
        , bindNode 3 i64Ty 0 [1] (InstCall 0)
        , bindNode 4 i64Ty 0 [2, 3] (InstAlu AluAdd)
        , retN 5 0 4 ]
        [ fnRoot twoInts [2, 3] 5 ]
  in moduleOf caller.fnId [] [] [helper, caller]


-- Follow the wrapper's call. The worker's generated name is immaterial.
writer : UIRModule -> (StrWriterStats -> Nat) -> Nat -> List Val -> String -> Tested String
writer m lowered puts args expected = do
  source <- fixture (LibraryImage []) m.entryName m
  (out, wrapper, stats) <- withWriters m
  let [callee] = map (.callee) (mapMaybe directCall wrapper.nodes)
    | _ => Left (Broken ("expected a single writer call in @" ++ m.entryName))
  Just worker <- pure (find (\fg => fg.fnId == callee) out.fns) | Nothing => Left (Broken "missing writer")
  value <- eval out wrapper args emptyHeap
  finished <- assertOk ("full pipeline @" ++ m.entryName) (observe OptNotesOff source (\_, r => pipelineStats r))
  assertEq ("String writer @" ++ m.entryName ++ " appends pieces and freezes the builder")
    (the Nat 1, the Nat 0, True, the Nat 0, True, (_ ** VStr (unpack expected)), the Nat 1)
    (lowered stats, calls SymStrConcat worker, calls SymStrPutS worker >= puts,
     calls SymStrConcat wrapper, calls SymStrFreeze wrapper >= 1, value,
     lowered finished.strWriterStats)
  where
    calls : BuiltinSym -> FnGraph -> Nat
    calls sym f = length (filter (\n => n.instr == InstExtCall (BuiltinCall sym)) f.nodes)

guardedDivision, etaPair, productJoin, conditionalTag, threadJoin : Tested String
guardedDivision = do
  (m1, f1, st1) <- inlined mkGuardLeafMod
  quotient <- eval m1 f1 [signed 42, signed 6] emptyHeap
  let OutCrashed CrashDivisionByZero _ _ = runFn 512 m1.fns f1 [signed 42, signed 0] emptyHeap
    | _ => Left (Broken "inlined division by zero must crash at its guard")
  assertEq "Guarded leaf is inlined and preserves division by zero"
    (1, 0, signed 7) (st1.callsInlined, countOp OpCall f1, quotient)

etaPair = do
  (m2, f2, _) <- inlined mkConEtaMod
  let (address, heap) = allocCell 0 0 [signed 11, signed 31] emptyHeap
  pair <- eval m2 f2 [(TSum 0 ** VCell address)] heap
  assertEq "Constructor eta reduction returns the input pair without rebuilding it"
    (0, 0, (TSum 0 ** VCell address)) (countOp OpCon f2, countOp OpField f2, pair)

productJoin = do
  (m3, f3, st3) <- inlined mkProductJoinMod
  forward <- eval m3 f3 [(_ ** VBool True), signed 53, signed 11] emptyHeap
  backward <- eval m3 f3 [(_ ** VBool False), signed 53, signed 11] emptyHeap
  assertEq "Unboxed product join preserves field order on both incoming edges"
    (True, 0, 0, signed 42, signed (-42))
    (st3.joinsSimplified > 0, countOp OpCon f3, countOp OpField f3, forward, backward)

conditionalTag = do
  (m4, f4, _) <- inlined mkTagWhereMod
  present <- eval m4 f4 [(_ ** VBool True), signed 9] emptyHeap
  absent <- eval m4 f4 [(_ ** VBool False), signed 9] emptyHeap
  assertEq "Tag of conditional constructor collapses the boolean switch"
    (0, (_ ** VBool True), (_ ** VBool False)) (countOp OpSwitch f4, present, absent)

threadJoin = do
  (m5, f5, st5) <- inlined mkThreadJoinMod
  some <- eval m5 f5 [(_ ** VBool True), signed 5] emptyHeap
  none <- eval m5 f5 [(_ ** VBool False), signed 5] emptyHeap
  assertEq "Known constructors thread both join edges without a box"
    (True, False, the Nat 0, the Nat 0, signed 15, signed 0)
    (st5.joinsSimplified > 0, any (\r => r.kind == RgnJoin) f5.regions,
     countOp OpCon f5, countOp OpField f5, some, none)

specializedClosure, localMemo, repeatedCaf : Tested String
specializedClosure = do
  (m6, f6, st6) <- inlined mkSpecClosMod
  sum <- eval m6 f6 [signed 10, signed 4] emptyHeap
  assertEq "Specialization removes the invariant closure allocation"
    (True, 0, signed 50) (st6.specsCreated > 0, countOp OpCon f6, sum)

localMemo = do
  (m7, f7, st7) <- inlined mkNonEscapingMemoMod
  forced <- eval m7 f7 [signed 7] emptyHeap
  assertEq "Inlining a local memo preserves its capture"
    (1, 0, 0, signed 22) (st7.memosInlined, countOp OpMemoDelay f7, countOp OpMemoForce f7, forced)

repeatedCaf = do
  (m8, f8, memoized) <- shared mkPureCafMod
  caf <- findFn "big_const" m8
  let delayed = any (\n => case n.instr of InstMemoDelay True _ => True; _ => False) caf.nodes
  twice <- eval m8 f8 [] emptyHeap
  assertEq "Repeated pure nullary work uses a CAF delay and force"
    (1, True, 1, signed 84) (memoized, delayed, countOp OpMemoForce caf, twice)

refuseSwitch, refuseNestedSwitch, signedMinimum, floatChoice : Tested String
refuseSwitch = do
  (outSkip, fSkip, stSkip) <- withWriters mkSwitchSkipSelfMod
  let OutCrashed CrashNoClauseMatched _ _ = runFn 512 outSkip.fns fSkip [(_ ** VBool True), signed 2] emptyHeap
    | _ => Left (Broken "discarding arm after self-call must preserve eager crash")
  (_, _, stGuard) <- withWriters mkSwitchGuardAfterSelfMod
  (_, _, stDup) <- withWriters mkSwitchDupSelfMod
  -- The rewriter leaves no concatenation inside another, so the writer sees both uses side by side.
  (_, dup, _) <- rewriteEntry mkSwitchDupSelfMod
  let joins = filter strConcat dup.nodes
  assertEq "Switch self-rec refuses discarding arm, trailing effect, and duplicate self use"
    (0, 0, 0, False) (stSkip.selfRecLowered, stGuard.selfRecLowered, stDup.selfRecLowered,
                      any (\n => any (\u => any (\j => j.nodeId == u) joins) n.src) joins)

refuseNestedSwitch = do
  (outNSkip, fNSkip, stNSkip) <- withWriters mkNestedSwitchSkipSelfMod
  let OutCrashed CrashNoClauseMatched _ _ = runFn 512 outNSkip.fns fNSkip [(_ ** VBool True), (_ ** VBool False), signed 2] emptyHeap
    | _ => Left (Broken "nested discarding leaf after self-call must preserve eager crash")
  assertEq "Nested switch self-rec refuses deep discarding leaf" 0 stNSkip.selfRecLowered

signedMinimum = do
  (inl, branch, _) <- inlined (mkIfConvMinMod i64Ty AluSLt)
  (m11, f11, _) <- rewriteEntry inl
  right <- eval m11 f11 [signed 9, signed (-3)] emptyHeap
  left <- eval m11 f11 [signed (-4), signed 5] emptyHeap
  assertEq "If conversion exposes signed minimum to rewriting"
    (0, 1, 0, True, signed (-3), signed (-4))
    (countOp OpSwitch branch, countOp OpWhere branch, countOp OpWhere f11,
     any (\n => n.instr == InstAlu AluMin) f11.nodes, right, left)

floatChoice = do
  (inl, _, _) <- inlined (mkIfConvMinMod TF64 AluFLt)
  (m, f, _) <- rewriteEntry inl
  let fp : Bits64 -> Val
      fp x = (TF64 ** VF64 x)
      plus = fp f64PosZeroBits
      minusZero = fp f64NegZeroBits
      nan = fp 0x7FF8000000000042
      one = fp 0x3FF0000000000000
  values <- traverse (\xs => eval m f xs emptyHeap)
    [[plus, minusZero], [minusZero, plus], [one, nan], [nan, one], [plus, one]]
  assertEq "Ordered float choice preserves signed zero and NaN payload bits"
    (0, 1, [minusZero, plus, nan, one, plus]) (countOp OpSwitch f, countOp OpWhere f, values)

runPipe : String -> UIRModule -> Tested (Either PipelineError PipelineStats)
runPipe nm m = map (\s => observe OptNotesOff s (\_, r => pipelineStats r)) (fixture (LibraryImage []) nm m)

refused : Either PipelineError PipelineStats -> Bool
refused (Left (ErrRefusal _)) = True
refused _ = False

retainedPeel, nestedReset : Tested String
retainedPeel = do
  ((_, _, st12), uncopied) <- refined (mkRetainedPeelMod True True)
  badPeelField <- runPipe "peel_entry" (mkRetainedPeelMod True True)
  badPeelNoField <- runPipe "peel_entry" (mkRetainedPeelMod False True)
  okPeel <- runPipe "peel_entry" (mkRetainedPeelMod True False)
  assertEq "Retained Unique arm-peeling enforces exclusivity end-to-end with or without field reads"
    (True, (1, 0), True, True, True)
    (st12.armsPeeled > 0, (countOp OpCall uncopied, countOp OpSwitch uncopied),
     refused badPeelField, refused badPeelNoField, either (const False) (const True) okPeel)

nestedReset = do
  badNested <- runPipe "nested_entry" (mkNestedFieldResetMod True)
  okNested <- runPipe "nested_entry" (mkNestedFieldResetMod False)
  assertEq "Direct nested InstField reset refuses shared child and reuses unique child"
    (True, True)
    (refused badNested,
     case okNested of Right res => res.memStats.resetsInserted >= 2 && res.memStats.reusesPaired >= 2; _ => False)

refusePiece : UIRModule -> List Val -> String -> Tested String
refusePiece input args expected = do
  (m, f, stats) <- withWriters input
  actual <- eval m f args emptyHeap
  assertEq ("Preserve nonlinear or reordered append " ++ expected)
    (MkStrWriterStats 0 0, (_ ** VStr (unpack expected))) (stats, actual)

twoCallRetire : Tested String
twoCallRetire = do
  (m, root, _) <- inlined mkTwoCallRetireMod
  val <- eval m root [signed 10, signed 30] emptyHeap
  assertEq "Two calls to private clean helper both inline and retire helper"
    (0, 1, signed 42) (countOp OpCall root, length m.fns, val)

-- f₀(x) = x² + x. Each next level sums the previous one at x−1, x, x+1.
-- No edge selects a known arm or exposes a recursive specialization.
sharedCalls : Tested String
sharedCalls = do
  let args = [MkBlockArg 0 i64Ty Borrow]
      leaf = MkFnGraph 0 "leaf" i64Ty 0
        [ bindNode 1 i64Ty 0 [0,0] (InstAlu AluMul)
        , bindNode 2 i64Ty 0 [1,0] (InstAlu AluAdd), retN 3 0 2 ] [fnRoot args [] 3]
      layer : FnId -> String -> FnId -> FnGraph
      layer fn name prev = MkFnGraph fn name i64Ty 0
        [ cI64 1 0 1, bindNode 2 i64Ty 0 [0,1] (InstAlu AluSub)
        , bindNode 3 i64Ty 0 [0,1] (InstAlu AluAdd)
        , bindNode 4 i64Ty 0 [2] (InstCall prev), bindNode 5 i64Ty 0 [0] (InstCall prev)
        , bindNode 6 i64Ty 0 [3] (InstCall prev)
        , bindNode 7 i64Ty 0 [4,5] (InstAlu AluAdd)
        , bindNode 8 i64Ty 0 [7,6] (InstAlu AluAdd), retN 9 0 8 ] [fnRoot args [4,5,6] 9]
      fs = [leaf, layer 1 "a" 0, layer 2 "b" 1, layer 3 "c" 2, layer 4 "d" 3]
      edges : List FnGraph -> Nat
      edges = sum . map (countOp OpCall)
  (m, root, _) <- inlined (moduleOf 4 [] [] fs)
  val <- eval m root [signed 1] emptyHeap
  assertEq "Inlining a shared call DAG preserves the answer without multiplying edges"
    (True, signed 378) (edges m.fns <= edges fs, val)

refuseUniqueAccStr : Tested String
refuseUniqueAccStr = do
  let args = [MkBlockArg 0 i64Ty Borrow, MkBlockArg 1 TStr Borrow, MkBlockArg 2 TStr Unique]
      rep = MkFnGraph 0 "rep_unique_acc" TStr 0
        (swRecHead 3 0 (retN 6 1 2) 8 ++
         [ catStr 7 2 [2, 1], (mkTermNode 10 2 [9, 1, 7] (InstTailCall 0)).node ])
        [ fnRoot args [] 5, swArm 1 0 [] 6, swArm 2 0 [7] 10 ]
      input = moduleOf rep.fnId [] [] [rep]
      done = lowerStringWriters input
  _ <- assertOk "unique acc string writers" (checkLinked PhPostArrays noImports done.written)
  f <- entryGraph done.written
  actual <- eval done.written f [signed 3, (_ ** VStr ['a']), (_ ** VStr ['!'])] emptyHeap
  assertEq "StrWriter refuses Unique accumulator parameter"
    (0, (_ ** VStr (unpack "!aaa"))) (done.writerStats.tailAccLowered, actual)

refuseUnaryTextLeaf : Tested String
refuseUnaryTextLeaf = do
  let unaryLeaf = MkFnGraph 1 "unary_cat" TStr 0 [catStr 2 0 [0], retN 3 0 2]
        [fnRoot [MkBlockArg 0 TStr Borrow] [2] 3]
      args = [MkBlockArg 0 i64Ty Borrow, MkBlockArg 1 TStr Borrow, MkBlockArg 2 TStr Owned]
      rep = MkFnGraph 0 "rep_unary_leaf" TStr 0
        (swRecHead 3 0 (retN 6 1 2) 8 ++
         [ bindNode 7 TStr 2 [2] (InstCall 1)
         , (mkTermNode 10 2 [9, 1, 7] (InstTailCall 0)).node ])
        [ fnRoot args [] 5, swArm 1 0 [] 6, swArm 2 0 [7] 10 ]
      input = moduleOf rep.fnId [] [] [rep, unaryLeaf]
      done = lowerStringWriters input
  _ <- assertOk "unary text leaf string writers" (checkLinked PhPostArrays noImports done.written)
  f <- entryGraph done.written
  actual <- eval done.written f [signed 3, (_ ** VStr ['a']), (_ ** VStr ['!'])] emptyHeap
  assertEq "StrWriter refuses 1-arg SymStrConcat textLeaf"
    (0, (_ ** VStr (unpack "!"))) (done.writerStats.tailAccLowered, actual)

refuseInlineFloatingCrash : OwnershipMode -> Tested String
refuseInlineFloatingCrash mode = do
  let dropArg = MkFnGraph 0 "drop_arg" i64Ty 0
        [ cI64 1 0 42, retN 2 0 1 ]
        [ fnRoot [MkBlockArg 0 i64Ty mode] [] 2 ]
      entry = MkFnGraph 1 "entry" i64Ty 0
        [ cI64 1 0 10
        , cI64 2 0 1
        , bindNode 3 i64Ty 0 [0] (InstGuard GuardNonZero CrashDivisionByZero (MkLoc "" 0 0))
        , bindNode 4 i64Ty 0 [1, 3] (InstAlu AluEuclidDiv)
        , bindNode 5 i64Ty 0 [2, 4] (InstAlu AluAdd)
        , bindNode 6 i64Ty 0 [5] (InstCall 0)
        , retN 7 0 6 ]
        [ fnRoot [MkBlockArg 0 i64Ty Borrow] [3, 6] 7 ]
  (m, root, stats) <- inlined (moduleOf entry.fnId [] [] [dropArg, entry])
  let OutCrashed CrashDivisionByZero _ _ = runFn 128 m.fns root [signed 0] emptyHeap
    | _ => Left (Broken "inlining unused arg must preserve 2-step floating division-by-zero crash")
  assertEq ("Inliner refuses dropping 2-step floating crash recipe (" ++ show mode ++ ")")
    (0, 1) (stats.callsInlined, countOp OpCall root)

export
inlineAndWriterChecks : List (Lazy (Tested String))
inlineAndWriterChecks =
  [ Delay guardedDivision, Delay sharedCycle, Delay etaPair, Delay productJoin
  , Delay conditionalTag, Delay threadJoin, Delay specializedClosure, Delay localMemo, Delay repeatedCaf
  , Delay twoCallRetire, Delay sharedCalls, Delay refuseUniqueAccStr, Delay refuseUnaryTextLeaf
  , Delay (refuseInlineFloatingCrash Owned), Delay (refuseInlineFloatingCrash Borrow)
  , Delay (writer mkTailAccStrMod tailAccLowered 1 [signed 4, (_ ** VStr ['a', 'b']), (_ ** VStr ['!'])] "!abababab")
  , Delay (writer (joinedText OrderedPieces) tailAccLowered 1 [signed 3, (_ ** VBool True), (_ ** VStr ['!'])] "!xxx")
  , Delay (refusePiece (joinedText ReversedPieces) [signed 3, (_ ** VBool False), (_ ** VStr ['!'])] "yyy!")
  , Delay (refusePiece (joinedText SharedPrefix) [signed 3, (_ ** VBool False), (_ ** VStr ['!'])] "!!!!!!!!")
  , Delay (writerTail True), Delay (writerTail False)
  , Delay (writer (nestedText False) selfRecLowered 3 [(_ ** VBool True), signed 2] "[[.]]")
  , Delay (refusePiece (nestedText True) [(_ ** VBool True), signed 2] "..]..]]")
  , Delay (writer mkSelfRecStrMod selfRecLowered 2 [signed 3] "(((*)))")
  , Delay (writer mkShowParensSelfRecMod selfRecLowered 3 [(_ ** VBool False), signed 3] "Wrap (Wrap (Wrap Open))")
  , Delay (writer mkShowParensSelfRecMod selfRecLowered 3 [(_ ** VBool True), signed 3] "(Wrap (Wrap (Wrap Open)))")
  , Delay refuseSwitch
  , Delay (writer mkNestedShowParensSelfRecMod selfRecLowered 5 [(_ ** VBool False), (_ ** VBool True), signed 3] "[Tag ([Tag ([Tag Open])])]")
  , Delay (writer mkNestedShowParensSelfRecMod selfRecLowered 5 [(_ ** VBool False), (_ ** VBool False), signed 3] "Tag (Tag (Tag Open))")
  , Delay refuseNestedSwitch, Delay signedMinimum, Delay floatChoice, Delay retainedPeel, Delay nestedReset ]
