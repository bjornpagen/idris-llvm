-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| O(V + E) SCC cycle detection and pure CAF memoization (`memoizePureCafs`).
module UOp.Pass.InlineCaf

import Data.List
import Data.Maybe
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Pass
import UOp.Pass.InlineGraph
import UOp.Pass.InlineUtil
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.Rewrite
import UOp.Pass.STTables
import UOp.Props
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

CafSums : Type
CafSums = KeyIndex (Nat, List (List Ty))

-- Pop fields last-to-first over the finite sum table (no mutable/table CAF exception).
pureReturn : CafSums -> Nat -> Ty -> Bool
pureReturn sums bound ty = walk bound SS.empty [ty]
  where
    walk : Nat -> SS.SortedSet Nat -> List Ty -> Bool
    walk _ _ [] = True
    walk Z _ (_ :: _) = False
    walk (S k) seen (t :: ts) = case t of
      TSum sid => if SS.contains sid seen then walk k seen ts else case lookupKey sid sums of
        Nothing => False
        Just (_, cs) => walk k (SS.insert sid seen) (foldl reverseOnto ts cs)
      TProd es => walk k seen (reverseOnto ts es)
      TMemo a => walk k seen (a :: ts)
      _ => (elem t [TBool, TF32, TF64, TChar, TBig, TStr, TUnit] ||
            (case t of
               TInt _ _ => True
               TFin _ => True
               _ => False)) && walk k seen ts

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

-- Transitive purity covering memory, alloc, sync, crash, guard, partial ALU/cast,
-- unknown apply, Rust FFI, IO, exit, wait, and divergence (Bug #1).
fnHasLocalImpure : FnGraph -> Bool
fnHasLocalImpure fg = anyList (\nd => case nd.instr of
  InstCall _ => False
  InstTailCall _ => False
  InstExtCall (BuiltinCall bs) =>
    let e = (builtinExtSym bs).effects
    in e.io || e.exit || e.wait || e.crash || e.diverge || not (canEliminate e)
  _ => instrMustKeep nd.instr) fg.nodes

wrapCaf : (fg : FnGraph) -> Edit Nothing PhPostArrays plain fg
wrapCaf fg0 =
  let fg1 = normalizeDenseIds fg0
      oldRoot = fg1.root
      sub = if anyList ((== OpTailCall) . (.op)) fg1.nodes then collectSubtreeRegions True fg1 oldRoot else []
      fg2 = foldl (\g, r => case lookupRegion r g.regions >>= (\rn => lookupNode rn.term g.nodes) of
              Just tn => demoteTailCall tn r g
              Nothing => g) fg1 sub
      (newRoot, _) = allot (regionCapacity fg2)
      (mId, afterDelay) = allot (definitionCapacity fg2)
      (fId, afterForce) = allot afterDelay
      (rId, _) = allot afterForce
      mNd = (mkStmtNode mId (TMemo fg2.retTy) newRoot [] (InstMemoDelay True oldRoot)).node
      fNd = (mkStmtNode fId fg2.retTy newRoot [mId] (InstMemoForce (MkLoc "" 0 0)) {result = Refl}).node
      rNd = (mkTermNode rId newRoot [fId] InstReturn).node
      rootRgn = MkRegionNode newRoot Nothing RgnFnBody [] [] [mId, fId] rId
      rgs' = map (\rn => if rn.rgnId == oldRoot then { parent := Just newRoot, kind := RgnMemo } rn else rn) fg2.regions ++ [rootRgn]
  in offer ({ root := newRoot, nodes := fg2.nodes ++ [mNd, fNd, rNd], regions := rgs' } fg0)

export
data Memoized : (0 hw : HwTarget) -> (0 cfg : OptNotesConfig) -> (0 input : UIRModule) -> Type where
  Cached : UIRModule -> Nat -> Memoized hw cfg input

export (.memoized) : Memoized hw cfg input -> UIRModule
(.memoized) (Cached m _) = m
export (.cafCount) : Memoized hw cfg input -> Nat
(.cafCount) (Cached _ n) = n

export
memoizePureCafs : (0 src : SourceGraph hw imports) -> (done : Simplified hw cfg input) ->
                  (0 linked : LinkedProof PhPostArrays imports done.simplified) ->
                  Change {a=Memoized hw cfg input} src Nothing Nothing PhPostArrays PhPostArrays done.simplified (.memoized)
memoizePureCafs {hw} src done linked =
  let mod = done.simplified
      cand = \fg => not (exposedRoot mod.roots fg) && fg.retTy /= TUnit && maybe False null fg.rootArgs
  in if not (anyList cand mod.fns) then Revised (Cached mod 0) (unchanged linked)
     else runST (\s => do
       let end = mod.nextFn
           sumBound = S (length mod.sums)
           uniqueArg = \acc@(sids, ts), a => if a.argMode /= Unique then acc else case a.argTy of
             TSum sid => (SS.insert sid sids, ts)
             ty => if elem ty ts then acc else (sids, ty :: ts)
           (uniqSums, uniqOther) = foldl (\a, fg => foldl uniqueArg a (fromMaybe [] fg.rootArgs)) (SS.empty, []) mod.fns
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
       forEachST !(callComponentsST edges) (\comp => do
         cyclic <- case comp of
           [u] => map (elem u) (calleesST edges u)
           _ => pure True
         whenST cyclic (forEachST comp (\u => setBitST inCycle u >> whenST (within end u) (ignore (pushSTVec multiSeeds u)))))
       Right mayMultiView <- visitOnceCheckedST end !(toListSTVec multiSeeds) (\u => map (filter (within end)) (calleesST edges u))
         | Left _ => pure (Revised (Cached mod 0) (unchanged linked))
       let sumTbl = keyIndex fst mod.sums
           unique = \t => case t of
             TSum sid => SS.contains sid uniqSums
             _ => elem t uniqOther
       eligible <- filterListST (\fg => do
         True <- memberVisited mayMultiView fg.fnId | False => pure False
         False <- testBitST inCycle fg.fnId | True => pure False
         pure (not (exposedRoot mod.roots fg) && fg.retTy /= TUnit && freshNullary fg &&
               not (unique fg.retTy) && cafBodyOk fg && pureReturn sumTbl sumBound fg.retTy)) mod.fns
       False <- pure (isNil eligible) | True => pure (Revised (Cached mod 0) (unchanged linked))
       impure <- carriersST fnHasLocalImpure mod edges
       cafs <- filterListST (map not . memberVisited impure . (.fnId)) eligible
       False <- pure (isNil cafs) | True => pure (Revised (Cached mod 0) (unchanged linked))
       let selected = factsFrom False end (map (\f => (f.fnId, True)) cafs)
           select = \f => pure $ case decideBool (factAt selected f.fnId) of
             IsTrue _ => Run ()
             IsFalse no => Reuse no
       count <- newSTRef (the Nat 0)
       result <- sweep {stable = \f => factAt selected f.fnId = False} {task = \_ => ()}
                  src Nothing PhPostArrays mod linked select (\f, _ => pure (wrapCaf f)) (\_ => modifySTRef count S)
       pure (Revised (Cached (output result) !(readSTRef count)) (evidence result)))
