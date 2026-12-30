-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Rewrite.Split

import Data.DPair
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Dce
import UOp.Pass.Inline.Fold
import UOp.Pass.Inline.Graph
import UOp.Pass.OptNotes
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%hide UOp.Arena.before
%hide UOp.Arena.LawfulGraphEdit.after
%default total

public export
record ScalarSplitStats where
  constructor MkScalarSplitStats
  paramsSplit, callsRewritten : Nat

public export
Eq ScalarSplitStats where
  a == b = a.paramsSplit == b.paramsSplit && a.callsRewritten == b.callsRewritten

public export
Show ScalarSplitStats where
  show s = "ScalarSplit{params=" ++ show s.paramsSplit ++ ", calls=" ++ show s.callsRewritten ++ "}"

data ParamSplit = KeepParam | SplitParam Nat (List Ty)

export
data SplitPlan : (0 source : UIRModule) -> Type where
  Chosen : Nat -> FnFacts (Maybe (Nat, List ParamSplit)) -> SplitPlan m

export
data SplitExecution : (0 before, after : UIRModule) -> Type where
  MkSplitExecution :
    {0 outFns : List FnGraph} ->
    (0 plan   : SplitPlan before) ->
    (delta    : DeltaRow before.fns outFns) ->
    (dirtyFns : List FnId) ->
    (stats    : ScalarSplitStats) ->
    SplitExecution before (MkUIRModule before.roots before.nextFn before.sums before.closures outFns)

-- Only the function rows change. The result travels with the edit that produced it.
public export
data SplitEdit : (0 before : UIRModule) -> Type where
  SplitRows : (after : UIRModule) -> SplitExecution before after -> SplitEdit before

export
0 splitPlan : SplitExecution before after -> SplitPlan before
splitPlan (MkSplitExecution plan _ _ _) = plan

export
0 splitShape : {0 before, after : UIRModule} -> SplitExecution before after ->
               after = MkUIRModule before.roots before.nextFn before.sums before.closures after.fns
splitShape (MkSplitExecution _ _ _ _) = Refl

export
checkSplit : (0 imports : RustRegistry) -> (before : UIRModule) ->
             LinkedProof PhPostArrays imports before -> (after : UIRModule) ->
             SplitExecution before after -> Either VerifyError (LinkedProof PhPostArrays imports after)
checkSplit imports before linked (MkUIRModule _ _ _ _ outFns) (MkSplitExecution _ delta _ _) =
  checkSameSpaceDelta (UpgradeRefl PhPostArrays) imports before linked outFns delta

export
splitDirtyFns : SplitExecution before after -> List FnId
splitDirtyFns (MkSplitExecution _ _ dirty _) = dirty

export
splitStats : SplitExecution before after -> ScalarSplitStats
splitStats (MkSplitExecution _ _ _ stats) = stats

splitAtFn : SplitPlan m -> FnId -> Maybe (Nat, List ParamSplit)
splitAtFn (Chosen _ rows) = factAt rows

splitStatsFor : SplitPlan m -> Nat -> ScalarSplitStats
splitStatsFor (Chosen n _) = MkScalarSplitStats n

singleCtorTable : List (Nat, List (List Ty)) -> SM.SortedMap Nat (List Ty)
singleCtorTable = foldl (\acc, (sid, cs) => case cs of
  [fs] => if length fs >= 2 && all (\t => t /= TUnit && not (isStrictlyLinearTy t) && slotElementOk RetainSlot t) fs
            then SM.insert sid fs acc else acc
  _ => acc) SM.empty

-- One plan rewrites each internal signature and its direct and tail calls.
-- Fields keep their parameter's ownership mode.
planSplits : (m : UIRModule) -> OptNoteLog s -> ST s (Maybe (SplitPlan m))
planSplits m notes = do
  let singleMap = singleCtorTable m.sums
  if null singleMap then pure Nothing else do
    let arityOf = factsFrom Nothing m.nextFn (map (\fg => (fg.fnId, map (length . (.args)) (fastRootRegion fg))) m.fns)
    hits <- newSTIdTable m.nextFn (Just (the (SM.SortedMap Nat ()) SM.empty))
    blk <- newSTRef (the (SM.SortedMap Nat ()) SM.empty)
    let blockTy = \t => case t of TSum sid => modifySTRef blk (SM.insert sid ()); _ => pure ()
    forEachST m.fns (\fg => do
      defs <- definitionTableST fg
      let close = writeIdTable hits fg.fnId Nothing
          blockSrcs = \xs => forEachST xs (\u => whenJustST !(lookupST defs u) (blockTy . defTy))
      whenST (exposedRoot m.roots fg) close
      forPromisedSumsST fg (\sid => modifySTRef blk (SM.insert sid ()) >> close)
      forEachST fg.nodes (\nd => case nd.instr of
        InstExtCall _ => blockTy nd.ty >> blockSrcs nd.src
        InstAlloc AllocCaf => blockTy nd.ty >> blockSrcs nd.src
        InstReset _ => blockSrcs nd.src
        InstReuse sid _ _ => modifySTRef blk (SM.insert sid ())
        InstIsUnique => blockSrcs nd.src
        InstHole _ => blockTy nd.ty >> blockSrcs nd.src
        InstCon sid _ (OpenFields _ _) => modifySTRef blk (SM.insert sid ())
        _ => whenJustST (directCall nd) (\ct =>
          if factAt arityOf ct.callee /= Just (length nd.src)
            then writeIdTable hits ct.callee Nothing
            else forEachST (indexFrom 0 nd.src) (\(idx, u) => do
              Just (Result arg) <- lookupST defs u | _ => pure ()
              InstCon sid 0 FreshCell <- pure arg.instr | _ => pure ()
              whenST (not (isStaticCell arg) && isJust (SM.lookup sid singleMap))
                (modifyIdTable hits ct.callee (map (SM.insert idx ())))))))
    blocked <- readSTRef blk
    (pCount, planRows) <- foldListST (\acc@(tot, rows), fg => do
      Just (Just sites) <- readIdTable hits fg.fnId | _ => pure acc
      Just root <- pure (fastRootRegion fg) | Nothing => pure acc
      let projOk = projectedArgs fg root singleMap blocked sites
          choose : Nat -> BlockArg -> ST s (ParamSplit, Nat)
          choose idx a = case SM.lookup a.argId projOk of
            Nothing => pure (KeepParam, 0)
            Just (sid, fs) =>
              emitOptNoteST notes PassScalarSplit fg.fnName (SubjParam idx) (OptApplied (AppScalarSplitLoop (length fs))) >>
              pure (SplitParam sid fs, 1)
      (sp, cnt) <- foldListST (\(ps, c), (i, a) => map (\(p, d) => (p :: ps, c + d)) (choose i a)) ([], the Nat 0) (indexFrom 0 root.args)
      pure (if cnt == 0 then acc else (tot + cnt, (fg.fnId, Just (length root.args, reverse sp)) :: rows))) (the Nat 0, []) m.fns
    pure (if pCount == 0 then Nothing else Just (Chosen pCount (factsFrom Nothing m.nextFn planRows)))
  where
    -- Single O(V + E) pass per function validating all candidate params simultaneously.
    projectedArgs : FnGraph -> RegionNode -> SM.SortedMap Nat (List Ty) -> SM.SortedMap Nat () ->
                    SM.SortedMap Nat () -> SM.SortedMap UOpId (Nat, List Ty)
    projectedArgs fg root singleMap blocked sites =
      let seed : SM.SortedMap UOpId (Nat, Nat, List Ty)
          seed = foldl (\m, (idx, a) => case a.argTy of
            TSum sid => case SM.lookup sid singleMap of
              Just fs => if a.argMode == Unique || isJust (SM.lookup sid blocked) || isNothing (SM.lookup idx sites)
                           then m
                           else SM.insert a.argId (idx, sid, fs) m
              Nothing => m
            _ => m) SM.empty (indexFrom 0 root.args)
      in if null seed then SM.empty
         else map (\(_, sid, fs) => (sid, fs)) (foldl step seed fg.nodes)
      where
        killAll : SM.SortedMap UOpId (Nat, Nat, List Ty) -> List UOpId -> SM.SortedMap UOpId (Nat, Nat, List Ty)
        killAll m = foldl (flip SM.delete) m

        step : SM.SortedMap UOpId (Nat, Nat, List Ty) -> UOpNode -> SM.SortedMap UOpId (Nat, Nat, List Ty)
        step m nd = if null m then m else case (nd.instr, nd.src) of
          (InstField fsid 0 fi, [x]) => case SM.lookup x m of
            Just (_, sid, fs) => if fsid == sid && fi < length fs then m else SM.delete x m
            Nothing => m
          (InstTag, [_]) => m
          _ => case directCall nd of
            Just ct =>
              if ct.callee == fg.fnId && length nd.src == length root.args
                then foldl (\acc, (i, u) => case SM.lookup u acc of
                       Just (slotIdx, _, _) => if i == slotIdx then acc else SM.delete u acc
                       Nothing => acc) m (indexFrom 0 nd.src)
                else killAll m nd.src
            Nothing => killAll m nd.src

applySplitsST : (m : UIRModule) -> (plan : SplitPlan m) -> ST s (SplitEdit m)
applySplitsST m plan = do
  calls <- newSTRef (the Nat 0)
  (rows ** (delta, dirty)) <- buildSplit calls m.fns
  totalCalls <- readSTRef calls
  pure (SplitRows (MkUIRModule m.roots m.nextFn m.sums m.closures rows)
                  (MkSplitExecution plan delta dirty (splitStatsFor plan totalCalls)))
  where
    expandArgs : STRef s (Bound Definitions) -> STMap UOpId s (List UOpId) -> List BlockArg -> List ParamSplit -> ST s (List BlockArg)
    expandArgs nRef pMap (a :: as) (SplitParam _ fTys :: ps) = do
      cur <- readSTRef nRef
      let newAs = freshArgs cur (map (\t => (t, a.argMode)) fTys)
      writeSTRef nRef (spanning (.argId) cur newAs)
      insertST pMap a.argId (map argId newAs)
      map (newAs ++) (expandArgs nRef pMap as ps)
    expandArgs nRef pMap (a :: as) (KeepParam :: ps) = map (a ::) (expandArgs nRef pMap as ps)
    expandArgs _ _ as _ = pure as

    rewriteSplitFn : STRef s Nat -> FnGraph -> ST s (Maybe FnGraph)
    rewriteSplitFn callsRef fg = do
      let myPlan = splitAtFn plan fg.fnId
          hasCall = any (\n => maybe False (isJust . splitAtFn plan . (.callee)) (directCall n)) fg.nodes
      if isNothing myPlan && not hasCall then pure Nothing else do
        let cap0 = definitionCapacity fg
            rCap = regionCapacity fg
            origRoot = fastRootRegion fg
            origArgs = maybe [] (.args) origRoot
        nextRef <- newSTRef cap0
        nm <- loadNodeTblST fg.nodes
        rm <- loadRgnTblST fg.regions
        rVis <- newSTBitSet rCap
        paramMap <- newSTTable cap0
        subst <- newSTTable cap0
        repls <- newSTTable cap0
        added <- newSTVec 16
        rootArgs' <- case (myPlan, origRoot) of
          (Just (arity, cuts), Just root) =>
            if length root.args == arity
              then expandArgs nextRef paramMap root.args cuts
              else pure root.args
          (_, Just root) => pure root.args
          (_, Nothing) => pure []
        whenJustST myPlan (\_ => forEachST fg.nodes (\nd => case (nd.instr, nd.src) of
          (InstField _ 0 fi, [p]) => whenJustST !(lookupST paramMap p) (\fids =>
            whenJustST (listNth fi fids) (\fid => insertST subst nd.nodeId fid >> insertST repls nd.nodeId (mkUnitTombstoneNode nd.nodeId nd.home, Nothing)))
          (InstTag, [p]) => whenST !(containsST paramMap p) (insertST repls nd.nodeId (knownTag nd 0, Nothing))
          _ => pure ()))
        let projLoop : RegionId -> Nat -> Nat -> List Ty -> UOpId -> ST s (List UOpId)
            projLoop _ _ _ [] _ = pure []
            projLoop h sid fi (t :: ts) u = do
              fid <- allotST nextRef; _ <- pushSTVec added (mkStmtNode fid t h [u] (InstField sid 0 fi) {result = Refl}).node
              map (fid ::) (projLoop h sid (S fi) ts u)
            fields : RegionId -> Nat -> List Ty -> UOpId -> ST s (List UOpId, List UOpId)
            fields h sid tys u = case !(lookupST paramMap u) of
              Just xs => pure (xs, [])
              Nothing => do
                let project = map (\a => (a, a)) (projLoop h sid 0 tys u)
                Just (k, 0, xs) <- findKnownConST rCap rVis nm rm h u | _ => project
                if k == sid && length xs == length tys then pure (xs, []) else project
            expandCall : RegionId -> List ParamSplit -> List UOpId -> ST s (List UOpId, List UOpId)
            expandCall h (KeepParam :: ps) (u :: us) = map (\(rs, pr) => (u :: rs, pr)) (expandCall h ps us)
            expandCall h (SplitParam sid fTys :: ps) (u :: us) = do (xs, lds) <- fields h sid fTys u; (rs, pr) <- expandCall h ps us; pure (xs ++ rs, lds ++ pr)
            expandCall _ _ us = pure (us, [])
        forEachST fg.nodes (\nd => whenJustST (directCall nd) (\ct => whenJustST (splitAtFn plan ct.callee) (\(arity, cuts) =>
          whenST (length nd.src == arity) $ do
            (newSrc, pre) <- expandCall nd.home cuts nd.src
            insertST repls nd.nodeId (retargetCall nd ct.callee newSrc, Just pre)
            modifySTRef callsRef S)))
        let remap = \nd => map (withNodeSrc nd) (remapSrcM (\u => lookupNatMapOr subst u u) nd.src)
        baseN <- mapListST (\nd => lookupST repls nd.nodeId >>= (remap . maybe nd fst)) fg.nodes
        extraN <- mapListST remap !(toListSTVec added)
        rgns' <- mapListST (\rn => do
          rn1 <- expandStmtsST (\u => case !(lookupST repls u) of
            Nothing => pure [u]
            Just (_, pre) => pure (maybe [] (++ [u]) pre)) rn
          let termPre = fromMaybe (the (List UOpId) []) (!(lookupST repls rn.term) >>= Builtin.snd)
              rn2 = if null termPre then rn1 else { stmts $= (++ termPre) } rn1
          pure (if rn2.rgnId == fg.root then { args := rootArgs' } rn2 else rn2)) fg.regions
        pure (Just (compactInline ({ nodes := baseN ++ extraN, regions := rgns' } fg)))

    buildSplit : STRef s Nat -> (fs : List FnGraph) ->
                 ST s (rows : List FnGraph ** (DeltaRow fs rows, List FnId))
    buildSplit _ [] = pure ([] ** (DeltaNil, []))
    buildSplit callsRef (fg :: rest) = do
      mEdited <- rewriteSplitFn callsRef fg
      (rows ** (delta, dirty)) <- buildSplit callsRef rest
      case mEdited of
        Nothing => pure (fg :: rows ** (DeltaKeep delta, dirty))
        Just g  => pure (g :: rows ** (DeltaReplace delta, fg.fnId :: dirty))

||| Sole sealed producer deriving plan, rewritten bodies, parameter order,
||| call edits, dirty rows, stats, and DeltaRow together in one pass.
export
runSplitsST : (m : UIRModule) -> OptNoteLog s -> ST s (Maybe (SplitEdit m))
runSplitsST m notes = do
  Just plan <- planSplits m notes | Nothing => pure Nothing
  map Just (applySplitsST m plan)
