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
fnHasLocalImpure fg = anyList (\nd => case (nd.instr, nd.ty) of
  (InstCall _, _) => False
  (InstTailCall _, _) => False
  (InstCast CastBitcast, TFin _) => True
  (InstExtCall (BuiltinCall bs), _) =>
    let e = (builtinExtSym bs).effects
    in e.io || e.exit || e.wait || e.crash || e.diverge || not (canEliminate e)
  (ins, _) => instrMustKeep ins) fg.nodes

wrapCaf : (fg : FnGraph) -> Edit Nothing PhPostArrays plain fg
wrapCaf fg0 =
  let (nodes2, extra, rgns2, capN) =
        if anyList ((== OpTailCall) . (.op)) fg0.nodes
          then runST (\s => do
            nm <- loadNodeTblST {s} fg0.nodes
            rm <- loadRgnTblST fg0.regions
            kids <- buildChildRgnTblST True fg0.regions
            sub <- collectSubtreeRegionsST (regionCapacity fg0) kids fg0.root
            nextN <- newSTRef (definitionCapacity fg0)
            added <- newSTVec 8
            forEachST sub (\r => whenJustST !(lookupST rm r) (\rn =>
              whenJustST !(lookupST nm rn.term) (\tn => case tn.instr of
                InstTailCall fn => do
                  cid <- allotST nextN
                  ignore (pushSTVec added (mkStmtNode cid fg0.retTy r tn.src (InstCall fn) {result = Refl}).node)
                  insertST nm tn.nodeId (mkTermNode tn.nodeId r [cid] InstReturn).node
                  insertST rm r ({ stmts := rn.stmts ++ [cid] } rn)
                _ => pure ())))
            ns' <- mapListST (\n => lookupNatMapOr nm n.nodeId n) fg0.nodes
            ex <- toListSTVec added
            rs' <- mapListST (\rn => lookupNatMapOr rm rn.rgnId rn) fg0.regions
            cap <- readSTRef nextN
            pure (ns', ex, rs', cap))
          else (fg0.nodes, [], fg0.regions, definitionCapacity fg0)
      (newRoot, _) = allot (regionCapacity fg0)
      (mId, a1) = allot capN
      (fId, a2) = allot a1
      (rId, _) = allot a2
      mNd = (mkStmtNode mId (TMemo fg0.retTy) newRoot [] (InstMemoDelay True fg0.root)).node
      fNd = (mkStmtNode fId fg0.retTy newRoot [mId] (InstMemoForce (MkLoc "" 0 0)) {result = Refl}).node
      rNd = (mkTermNode rId newRoot [fId] InstReturn).node
      rootRgn = MkRegionNode newRoot Nothing RgnFnBody [] [] [mId, fId] rId
      rgs' = map (\rn => if rn.rgnId == fg0.root then { parent := Just newRoot, kind := RgnMemo } rn else rn) rgns2 ++ [rootRgn]
      out = { root := newRoot, nodes := nodes2 ++ extra ++ [mNd, fNd, rNd], regions := rgs' } fg0
  in case sameSignatureDec out fg0 of
       Yes _ => offer out
       No _  => keep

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
