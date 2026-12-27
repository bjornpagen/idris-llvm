-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| O(V + E) SCC cycle detection and pure CAF memoization
||| (`memoizePureCafs`) backed by flat O(1) `Linear.ST` tables and bitsets.
module UOp.Pass.InlineCaf

import Data.List
import Data.Maybe
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Pass.InlineGraph
import UOp.Pass.InlineUtil
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.Rewrite
import UOp.Pass.STTables
import UOp.Pass
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- Both the module inventory and each CAF's reachable subset are keyed
-- by logical sum names, which need not be declaration ordinals.
CafSums : Type
CafSums = KeyIndex (Nat, List (List Ty))

-- Only cache tables whose element reads cannot expose a shared owner.
tableElement : CafSums -> Ty -> Bool
tableElement sums (TSum sid) = case map (classifySum . snd) (lookupKey sid sums) of
  Just (SLPureEnum _) => True
  _ => False
tableElement _ el = isPrimScalarTy el || el == TChar || case el of TFin _ => True; _ => False

-- Pop fields last-to-first, charging one unit per occurrence. An exhausted
-- walk never grants permission while a reachable field remains unexamined.
pureReturn : CafSums -> Nat -> Bool -> Ty -> Bool
pureReturn sums bound readOnly ty = walk bound SS.empty [ty]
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
      TIOArray el => readOnly && tableElement sums el && walk k seen ts
      _ => (case t of
              TBool => True
              TInt _ _ => True
              TF32 => True
              TF64 => True
              TChar => True
              TFin _ => True
              TBig => True
              TStr => True
              TUnit => True
              _ => False) && walk k seen ts

buildsTable : UOpNode -> Bool
buildsTable nd = case (nd.instr, nd.ty) of
  (InstArrayBuild 1 _, TIOArray _) => True
  _ => False

-- A closed builder has no input heap. Restrict the entire call graph to
-- value computation and initialization of freshly allocated storage.
tableBuilderNode : UOpNode -> Bool
tableBuilderNode nd = case nd.instr of
  InstArrayBuild _ _ => buildsTable nd
  InstCon _ _ form => holeMask form == 0
  _ => elem nd.op [OpConst, OpAlu, OpCast, OpWhere, OpField, OpTag,
                   OpJump, OpSwitch, OpCall, OpTailCall, OpReturn, OpStore]

-- Only tag inspection and projection followed by indexing or length are
-- observations. A tail call, a forwarded alias or any other use disqualifies
-- the producer globally, including when it has another read-only caller.
checkTableUses : STSet FnId s -> List (FnId, UOpId) -> FnGraph -> ST s ()
checkTableUses _ [] _ = pure ()
checkTableUses escaped calls fg = do
  let cap = definitionCapacity fg
      nodes = fg.nodes
  badSlots <- newSTBitSet cap
  badRoots <- newSTBitSet cap
  forEachST nodes (\nd => unlessST (nd.op == OpLoad) (forEachST nd.src (setBitST badSlots)))
  forEachST nodes (\nd => do
    ok <- case (nd.instr, nd.ty) of
      (InstTag, _) => pure True
      (InstField _ _ _, TIOArray _) => map not (testBitST badSlots nd.nodeId)
      _ => pure False
    unlessST ok (forEachST nd.src (setBitST badRoots)))
  forEachST calls (\(callee, uid) => whenST !(testBitST badRoots uid) (setBitST escaped callee))

freshNullary : FnGraph -> Bool
freshNullary fg = case fastRootRegion fg of
  Nothing => False
  Just rr => null rr.args && case rr.stmts of
    [s0, s1] => case map (.instr) (lookupNode s0 fg.nodes) of
      Just (InstMemoDelay True _) => map (.op) (lookupNode s1 fg.nodes) /= Just OpMemoForce
      _ => True
    _ => True

cafBodyOk : Bool -> FnGraph -> Bool
cafBodyOk table fg =
  not (anyList (\nd =>
              (isBlockOp nd.op && nd.op /= OpMemoDelay
                && not (table && buildsTable nd)) ||
              nd.op == OpLoad || nd.op == OpStore || nd.op == OpExchange ||
              nd.op == OpShuffle) fg.nodes) &&
  (anyList (\r => r.kind == RgnLoop) fg.regions ||
   anyList (\nd => isCallNode nd || nd.op == OpExtCall) fg.nodes)

fnHasLocalImpure : FnGraph -> Bool
fnHasLocalImpure fg = anyList (\nd => case nd.instr of
  InstApply => True
  InstExtCall (RustCall _) => True
  InstExtCall (BuiltinCall bs) => let e = (builtinExtSym bs).effects in e.io || e.exit || e.wait
  _ => False) fg.nodes

wrapCaf : (fg : FnGraph) -> Edit Nothing PhPostArrays plain fg
wrapCaf fg0 =
  let fg1     = normalizeDenseIds fg0
      oldRoot = fg1.root
      sub     = if anyList ((== OpTailCall) . (.op)) fg1.nodes then collectSubtreeRegions True fg1 oldRoot else []
      fg2     = foldl (\g, r =>
                  case lookupRegion r g.regions >>= (\rn => lookupNode rn.term g.nodes) of
                    Just tn => demoteTailCall tn r g
                    Nothing => g) fg1 sub
      (newRoot, _) = allot (regionCapacity fg2)
      (mId, afterDelay) = allot (definitionCapacity fg2)
      (fId, afterForce) = allot afterDelay
      (rId, _) = allot afterForce
      mNd     = (mkStmtNode mId (TMemo fg2.retTy) newRoot [] (InstMemoDelay True oldRoot)).node
      fNd     = (mkStmtNode fId fg2.retTy newRoot [mId] (InstMemoForce (MkLoc "" 0 0)) {result = Refl}).node
      rNd     = (mkTermNode rId newRoot [fId] InstReturn).node
      rootRgn = MkRegionNode newRoot Nothing RgnFnBody [] [] [mId, fId] rId
      rgs'    = map (\rn => if rn.rgnId == oldRoot
                              then { parent := Just newRoot, kind := RgnMemo } rn
                              else rn) fg2.regions ++ [rootRgn]
  in offer ({ root := newRoot, nodes := fg2.nodes ++ [mNd, fNd, rNd], regions := rgs' } fg0)

export
data Memoized : (0 hw : HwTarget) -> (0 cfg : OptNotesConfig) -> (0 input : UIRModule) -> Type where
  Cached : UIRModule -> Nat -> Memoized hw cfg input

export (.memoized) : Memoized hw cfg input -> UIRModule
(.memoized) (Cached m _) = m
export (.cafCount) : Memoized hw cfg input -> Nat
(.cafCount) (Cached _ n) = n

||| Wrap pure multi-call / in-loop 0-parameter work-doing CAFs in a shared
||| `OpMemoDelay True` + `OpMemoForce` thunk.
export
memoizePureCafs : (0 src : SourceGraph hw imports) -> (done : Simplified hw cfg input) ->
                  Change src Nothing PhPostArrays PhPostArrays done.simplified (\(m : Memoized hw cfg input) => m.memoized)
memoizePureCafs {hw} src done =
  let mod = done.simplified
      candidate = \fg => not (exposedRoot mod.roots fg) && fg.retTy /= TUnit && maybe False null fg.rootArgs
  in if not (anyList candidate mod.fns) then Revised (Cached mod 0) unchanged
     else runST (\s => do
       let end       = mod.nextFn
           sumBound  = S (length mod.sums * 8 + 32)
           uniqueArg : (SS.SortedSet Nat, List Ty) -> BlockArg -> (SS.SortedSet Nat, List Ty)
           uniqueArg acc@(sids, ts) a = if a.argMode /= Unique then acc else case a.argTy of
             TSum sid => (SS.insert sid sids, ts)
             ty => if elem ty ts then acc else (sids, ty :: ts)
       tableRoots <- newSTBitSet {s} end
       (uniqSums, uniqOther) <- foldListST (\acc, fg => do
         let args = fg.rootArgs
         case fg.retTy of
           TSum _ => whenST (maybe False isNil args && anyList buildsTable fg.nodes)
                       (setBitST tableRoots fg.fnId)
           _ => pure ()
         pure (foldl uniqueArg acc (fromMaybe [] args))) (SS.empty, []) mod.fns
       called <- newSTBitSet end
       mayMulti <- newVisitWorklist end
       escaped <- newSTBitSet end
       -- The second direct use or the first loop use suffices, even in memo bodies.
       let repeats : RegionNode -> Bool
           repeats r = elem r.kind [RgnLoop, RgnRangeBody, RgnReduceBody, RgnArrayBody]
       forEachST mod.fns (\fg => do
         loopRgns <- ifST (anyList repeats fg.regions) (do
           rm <- loadRgnTblST fg.regions
           map Just (inheritST (\outer, r => pure (fromMaybe False outer || repeats r))
                       rm fg.regions (regionCapacity fg))) (pure Nothing)
         calls <- foldListST (\acc, nd => do
           Just ct <- pure (directCall nd) | Nothing => pure acc
           let ci = ct.callee
           again <- testBitST called ci
           setBitST called ci
           inLoop <- maybe (pure False) (\tbl => lookupNatMapOr tbl nd.home False) loopRgns
           whenST (again || inLoop) (ignore (pushWorklist mayMulti ci))
           True <- pure (isNil nd.src) | False => pure acc
           True <- testBitST tableRoots ci | False => pure acc
           ifST (nd.op == OpTailCall) (setBitST escaped ci >> pure acc)
                (pure ((ci, nd.nodeId) :: acc))) [] fg.nodes
         checkTableUses escaped calls fg)
       edges <- callEdgesST mod
       inCycle <- newSTBitSet end
       forEachST !(callComponentsST edges) (\component => do
         cyclic <- case component of
           [u] => map (elem u) (calleesST edges u)
           _ => pure True
         whenST cyclic (forEachST component (\u => do
           setBitST inCycle u
           ignore (pushWorklist mayMulti u))))
       drainVisitOnce mayMulti (\u => calleesST edges u >>= pushAllWorklist mayMulti)
       let sumTbl = keyIndex fst mod.sums
           unique : Ty -> Bool
           unique (TSum sid) = SS.contains sid uniqSums
           unique t = elem t uniqOther

           syntacticCafOk : FnGraph -> ST s Bool
           syntacticCafOk fg = do
             True <- isVisited mayMulti fg.fnId | False => pure False
             False <- testBitST inCycle fg.fnId | True => pure False
             False <- testBitST escaped fg.fnId | True => pure False
             table <- testBitST tableRoots fg.fnId
             pure (not (exposedRoot mod.roots fg) && fg.retTy /= TUnit && freshNullary fg &&
                   not (unique fg.retTy) && cafBodyOk table fg && pureReturn sumTbl sumBound table fg.retTy)
       eligible <- filterListST syntacticCafOk mod.fns
       False <- pure (isNil eligible) | True => pure (Revised (Cached mod 0) unchanged)
       impure <- carriersST fnHasLocalImpure mod edges
       clean <- filterListST (map not . testBitST impure . (.fnId)) eligible
       tables <- anyListST (testBitST tableRoots . (.fnId)) clean
       cafs <- ifST tables (do
         unsafe <- carriersST (not . allList tableBuilderNode . (.nodes)) mod edges
         filterListST (\fg => do
           True <- testBitST tableRoots fg.fnId | False => pure True
           map not (testBitST unsafe fg.fnId)) clean) (pure clean)
       False <- pure (isNil cafs) | True => pure (Revised (Cached mod 0) unchanged)
       let selected = factsFrom False end (map (\f => (f.fnId, True)) cafs)
           select : (f : FnGraph) -> ST s (Verdict (factAt selected f.fnId = False) ())
           select f = pure $ case decideBool (factAt selected f.fnId) of
             IsTrue _ => Run ()
             IsFalse no => Reuse no
       count <- newSTRef (the Nat 0)
       result <- sweep {stable = \f => factAt selected f.fnId = False} {task = \_ => ()}
                  src Nothing PhPostArrays mod select (\f, _ => pure (wrapCaf f)) (\_ => modifySTRef count S)
       pure (Revised (Cached (output result) !(readSTRef count)) (evidence result)))
