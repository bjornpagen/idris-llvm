-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| O(V + E) SCC cycle detection and pure CAF memoization (`memoizePureCafs`).
module UOp.Pass.Inline.Caf

import Data.List
import Data.Maybe
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Pass
import UOp.Pass.Inline.Graph
import UOp.Pass.Inline.Util
import UOp.Pass.OptNotes
import UOp.Pass.Suspension
import UOp.Pass.Rewrite
import UOp.Pass.STTables
import UOp.Props
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

freshNullary : FnGraph -> Bool
freshNullary fg = case fastRootRegion fg of
  Nothing => False
  Just rr => null rr.args && case rr.stmts of
    [s0, s1] => case map (.instr) (lookupNode s0 fg.nodes) of
      Just (InstMemoDelay True _) => map (.op) (lookupNode s1 fg.nodes) /= Just OpMemoForce
      _ => True
    _ => True

cafBodyOk : FnGraph -> Bool
cafBodyOk fg =
  not (anyList (\nd =>
    (isBlockOp nd.op && nd.op /= OpMemoDelay) ||
    elem nd.op [OpLoad, OpStore, OpExchange, OpShuffle]) fg.nodes) &&
  (anyList (\r => r.kind == RgnLoop) fg.regions ||
   anyList (\nd => isCallNode nd || nd.op == OpExtCall) fg.nodes)

export
data Memoized : (0 hw : HwTarget) -> (0 cfg : OptNotesConfig) -> (0 input : UIRModule) -> Type where
  Cached : UIRModule -> Nat -> Memoized hw cfg input

export (.memoized) : Memoized hw cfg input -> UIRModule
(.memoized) (Cached m _) = m
export (.cafCount) : Memoized hw cfg input -> Nat
(.cafCount) (Cached _ n) = n

export
memoizePureCafs : (0 src : Subject hw imports) -> (done : Simplified hw cfg input) ->
                  (linked : LinkedProof PhPostArrays imports done.simplified) ->
                  Change {a=Memoized hw cfg input} src Nothing Nothing PhPostArrays PhPostArrays done.simplified (.memoized)
memoizePureCafs {hw} src done linked =
  let mod = done.simplified
      cand = \fg => not (exposedRoot mod.roots fg) && fg.retTy /= TUnit && maybe False null fg.rootArgs
  in if not (anyList cand mod.fns) then Revised (Cached done.simplified 0) (unchanged linked)
     else runST (\s => do
       let end = mod.nextFn
           uniqueArg : (SS.SortedSet Nat, List Ty) -> BlockArg -> (SS.SortedSet Nat, List Ty)
           uniqueArg acc@(sids, ts) a = if a.argMode /= Unique then acc else case a.argTy of
             TSum sid => (SS.insert sid sids, ts)
             ty => if elem ty ts then acc else (sids, ty :: ts)
       let (uniqSums, uniqOther) = foldl (\a, fg => foldl uniqueArg a (fromMaybe [] fg.rootArgs)) (SS.empty, []) mod.fns
       called <- newSTBitSet {s} end
       multiSeeds <- newSTVec 8
       let repeats = \r => elem r.kind [RgnLoop, RgnRangeBody, RgnReduceBody, RgnArrayBody]
       forEachST mod.fns (\fg => do
         loopRgns <- ifST (anyList repeats fg.regions) (do
           rm <- loadRgnTblST fg.regions
           map Just (inheritST (\outer, r => pure (fromMaybe False outer || repeats r))
                       rm fg.regions (regionCapacity fg))) (pure Nothing)
         forEachST fg.nodes (\nd => whenJustST (directCall nd) (\ct => do
           let ci = ct.callee
           again <- testBitST called ci
           setBitST called ci
           inLoop <- maybe (pure False) (\tbl => lookupNatMapOr tbl nd.home False) loopRgns
           whenST ((again || inLoop) && within end ci) (ignore (pushSTVec multiSeeds ci)))))
       edges <- callEdgesST mod
       inCycle <- newSTBitSet end
       forRecursiveST edges !(callComponentsST edges) (\u =>
         setBitST inCycle u >> whenST (within end u) (ignore (pushSTVec multiSeeds u)))
       Right mayMultiView <- visitOnceCheckedST end !(toListSTVec multiSeeds) (\u => map (filter (within end)) (calleesST edges u))
         | Left _ => pure (Revised (Cached done.simplified 0) (unchanged linked))
       let ix = linkedDeclarations linked
           unique = \t => case t of
             TSum sid => SS.contains sid uniqSums
             _ => elem t uniqOther
       eligible <- filterListST (\fg => do
         True <- memberVisited mayMultiView fg.fnId | False => pure False
         False <- testBitST inCycle fg.fnId | True => pure False
         pure (not (exposedRoot mod.roots fg) && fg.retTy /= TUnit && freshNullary fg &&
               not (unique fg.retTy) && cafBodyOk fg && immutableResultTy ix fg.retTy)) mod.fns
       False <- pure (isNil eligible) | True => pure (Revised (Cached done.simplified 0) (unchanged linked))
       impure <- carriersST (blocksSharing EvaluateNow) mod edges
       cafs <- filterListST (map not . memberVisited impure . (.fnId)) eligible
       False <- pure (isNil cafs) | True => pure (Revised (Cached done.simplified 0) (unchanged linked))
       let selected = factsFrom False end (map (\f => (f.fnId, True)) cafs)
           select : (f : FnGraph) -> ST s (Verdict (factAt selected f.fnId = False) ())
           select = \f => pure $ case decideBool (factAt selected f.fnId) of
             IsTrue _ => Run ()
             IsFalse no => Reuse no
       count <- newSTRef (the Nat 0)
       result <- sweep {stable = \f => factAt selected f.fnId = False} {task = \_ => ()}
                  src Nothing PhPostArrays done.simplified linked select (\f, _ => pure (wrapPureCaf f)) (\_ => modifySTRef count S)
       pure (Revised (Cached (output result) !(readSTRef count)) (evidence result)))
