-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Rewrite.Split

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Inline.Graph
import UOp.Pass.OptNotes
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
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

public export
data ParamSplit = KeepParam | SplitParam Nat (List Ty)

export
data SplitPlan : (0 source : UIRModule) -> Type where
  Chosen : Nat -> FnFacts (Maybe (Nat, List ParamSplit)) -> SplitPlan m

export
splitAtFn : SplitPlan m -> FnId -> Maybe (Nat, List ParamSplit)
splitAtFn (Chosen _ rows) = factAt rows

export
splitStatsFor : SplitPlan m -> Nat -> ScalarSplitStats
splitStatsFor (Chosen n _) = MkScalarSplitStats n

singleCtorTable : List (Nat, List (List Ty)) -> SM.SortedMap Nat (List Ty)
singleCtorTable = foldl (\acc, (sid, cs) => case cs of
  [fs] => if length fs >= 2 && all (\t => t /= TUnit && not (isStrictlyLinearTy t) && slotElementOk RetainSlot t) fs
            then SM.insert sid fs acc else acc
  _ => acc) SM.empty

-- One plan rewrites each internal signature and its direct and tail calls.
-- Fields keep their parameter's ownership mode.
export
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
