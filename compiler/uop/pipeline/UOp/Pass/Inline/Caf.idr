-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| O(V + E) SCC cycle detection and pure CAF memoization (`memoizePureCafs`).
module UOp.Pass.Inline.Caf

import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Pass
import UOp.Pass.Graph
import UOp.Pass.OptNotes
import UOp.Pass.Suspension
import UOp.Pass.STTables
import UOp.Props
import UOp.TargetProofs
import UOp.Types

%hide Prelude.(>>)
%default total

freshNullary : (UOpId -> Maybe UOpNode) -> FnGraph -> Bool
freshNullary fetch fg = case fastRootRegion fg of
  Nothing => False
  Just rr => null rr.args && case rr.stmts of
    [s0, s1] => case map (.instr) (fetch s0) of
      Just (InstMemoDelay True _) => map (.op) (fetch s1) /= Just OpMemoForce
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
data Memoized : (0 imports : RustRegistry) -> (0 input : UIRModule) -> Type where
  Cached : (out : UIRModule) -> (ok : LinkedProof PhPostArrays imports out) -> Nat -> Memoized imports input

export (.memoized) : Memoized imports input -> UIRModule
(.memoized) (Cached m _ _) = m
export (.memoizedLink) : (c : Memoized imports input) -> LinkedProof PhPostArrays imports c.memoized
(.memoizedLink) (Cached _ ok _) = ok
export (.cafCount) : Memoized imports input -> Nat
(.cafCount) (Cached _ _ n) = n

export
memoizePureCafs : {imports : RustRegistry} -> (0 src : PassInput hw imports) -> (mod : UIRModule) ->
                  (linked : LinkedProof PhPostArrays imports mod) ->
                  Either VerifyError (Change {a=Memoized imports mod} src Nothing Nothing PhPostArrays PhPostArrays mod (.memoized))
memoizePureCafs {hw} {imports} src mod linked =
  let cand = \fg => not (exposedRoot mod.roots fg) && fg.retTy /= TUnit && maybe False null fg.rootArgs
  in if not (anyList cand mod.fns) then Right (Revised (Cached mod linked 0) (unchanged linked))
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
         | Left _ => pure (Right (Revised (Cached mod linked 0) (unchanged linked)))
       let ix = linkedDeclarations linked
           unique = \t => case t of
             TSum sid => SS.contains sid uniqSums
             _ => elem t uniqOther
       eligible <- filterListST (\fg => do
         True <- memberVisited mayMultiView fg.fnId | False => pure False
         False <- testBitST inCycle fg.fnId | True => pure False
         let fetch = maybe (const Nothing) bodyNode (linkedBody linked fg.fnId)
         pure (not (exposedRoot mod.roots fg) && fg.retTy /= TUnit && freshNullary fetch fg &&
               not (unique fg.retTy) && cafBodyOk fg && immutableResultTy ix fg.retTy)) mod.fns
       False <- pure (isNil eligible) | True => pure (Right (Revised (Cached mod linked 0) (unchanged linked)))
       impure <- carriersST (\fg => blocksSharing EvaluateNow fg || anyList (not . cafNodeLocalPure) fg.nodes) mod edges
       cafs <- filterListST (map not . memberVisited impure . (.fnId)) eligible
       False <- pure (isNil cafs) | True => pure (Right (Revised (Cached mod linked 0) (unchanged linked)))
       pureRef <- newSTRef (the (SM.SortedMap Nat ()) SM.empty)
       Right _ <- visitOnceCheckedST end (filter (within end) (map (.fnId) cafs)) (\u => do
         False <- memberVisited impure u | True => pure []
         modifySTRef pureRef (SM.insert u.ordinal ())
         map (filter (within end)) (calleesST edges u))
         | Left _ => pure (Right (Revised (Cached mod linked 0) (unchanged linked)))
       pureFns <- readSTRef pureRef
       Just (Element () envClosed) <- pure (checkClosedCafPureEnv mod pureFns)
         | Nothing => pure (Right (Revised (Cached mod linked 0) (unchanged linked)))
       let selected = factsFrom False end (map (\f => (f.fnId, True)) cafs)
           select : (f : FnGraph) -> ST s (Verdict () (CafAdmissible mod f))
           select = \f => pure $ if factAt selected f.fnId
             then case checkCafAdmissible mod pureFns envClosed f of
               Just wit => Run wit
               Nothing  => Reuse ()
             else Reuse ()
       count <- newSTRef (the Nat 0)
       result <- sweep {stable = \_ => ()} {task = \f => CafAdmissible mod f}
                  src Nothing PhPostArrays mod linked select (\f, wit => pure (wrapPureCaf f wit)) (\_ => modifySTRef count S)
       case checkSwept (UpgradeRefl PhPostArrays) mod linked result of
         Left err => pure (Left err)
         Right (out ** Element ok rev) => pure (Right (Revised (Cached out ok !(readSTRef count)) rev)))
