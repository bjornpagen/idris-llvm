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
      let choose : Nat -> BlockArg -> ST s (ParamSplit, Nat)
          choose idx a = case a.argTy of
            TSum sid => case SM.lookup sid singleMap of
              Just fs => if a.argMode == Unique || isJust (SM.lookup sid blocked) || isNothing (SM.lookup idx sites)
                           || not (onlyProjected fg idx a sid (length fs))
                         then pure (KeepParam, 0)
                         else emitOptNoteST notes PassScalarSplit fg.fnName (SubjParam idx) (OptApplied (AppScalarSplitLoop (length fs))) >>
                              pure (SplitParam sid fs, 1)
              Nothing => pure (KeepParam, 0)
            _ => pure (KeepParam, 0)
      (sp, cnt) <- foldListST (\(ps, c), (i, a) => map (\(p, d) => (p :: ps, c + d)) (choose i a)) ([], the Nat 0) (indexFrom 0 root.args)
      pure (if cnt == 0 then acc else (tot + cnt, (fg.fnId, Just (length root.args, reverse sp)) :: rows))) (the Nat 0, []) m.fns
    pure (if pCount == 0 then Nothing else Just (Chosen pCount (factsFrom Nothing m.nextFn planRows)))
  where
    onlyProjected : FnGraph -> Nat -> BlockArg -> Nat -> Nat -> Bool
    onlyProjected fg slotIdx arg sid nF = all (\nd =>
      if not (elem arg.argId nd.src) then True
      else case (nd.instr, nd.src) of
        (InstField fsid 0 fi, [x]) => x == arg.argId && fsid == sid && fi < nF
        (InstTag, [x]) => x == arg.argId
        _ => maybe False (\ct => ct.callee == fg.fnId && maybe False ((== length nd.src) . length . (.args)) (fastRootRegion fg) && all (\(i, u) => u /= arg.argId || i == slotIdx) (indexFrom 0 nd.src)) (directCall nd)) fg.nodes
