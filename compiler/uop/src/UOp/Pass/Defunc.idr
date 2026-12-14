-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure, total closure defunctionalization lowering (`PhPreDefunc -> PhPostDefunc`)
||| backed by rank-2 `Linear.ST` flat O(1) tables, bitsets, and growable vectors.
|||
||| Coordinates dead-capture pruning, closure-family collection, deepest-first
||| lambda lifting (`DefuncLift`), dispatcher synthesis and type closing.
module UOp.Pass.Defunc

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import public UOp.Pass.DefuncCollect
import UOp.Pass.DefuncLift
import UOp.Pass.Ordered
import UOp.Pass.Perceus
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

-- Applications are direct calls before lifting. The same downstream
-- pass decides tail position for these and all other direct calls.
rewriteBody : STTable s ResolvedFamily -> FnGraph -> ST s (Maybe FnGraph)
rewriteBody families fg =
  ifST (allClosed Functions fg) (pure (Just fg)) $ do
    let env = Dispatch families
    Just ret <- closeType env fg.retTy | _ => pure Nothing
    Just rs <- closeRegions env fg.regions | _ => pure Nothing
    Just nodes <- mapStrictST (\nd => do
      Just ty <- closeType env nd.ty | _ => pure Nothing
      pure (Just (withNodeTyAndSrc ty nd (sameSrc nd.src)))) fg.nodes | _ => pure Nothing
    pure (Just (MkFnGraph fg.fnName ret fg.root nodes rs))

-- Lift inside-out. A failed extraction cannot be skipped because later
-- sites already refer to this exact function and constructor ordinal.
liftAll : STTable s ResolvedFamily -> List LambdaSite -> List FnGraph ->
          ST s (Either DefuncError (List FnGraph))
liftAll families sites originals = do
  let indexed = indexFrom 0 originals
  sources <- newSTTable (length originals)
  forEachST indexed (\(i, fg) => whenST (any (\n => n.op == OpLambda) fg.nodes) $ do
    source <- mkOrigST fg
    insertST sources i source)
  regions <- newSTTable 32
  nodes <- newSTTable 64
  stack <- newSTVec 32
  rs <- newSTVec 32
  ns <- newSTVec 64
  Right lifted <- mapCheckedST (\site => do
    Right fn <- liftOneLambdaST sources families regions nodes stack rs ns site
      | Left e => pure (Left (InvalidFamily site.closId e))
    pure (Right fn)) (sortBy compareSites sites) | Left e => pure (Left e)
  Right fns <- mapCheckedST (\(i, fg) => do
    Just src <- lookupST sources i | _ => pure (Right fg)
    Right out <- finalizeOrigST src | Left e => pure (Left (InvalidBody fg.fnName e))
    pure (Right out)) indexed | Left e => pure (Left e)
  pure (Right (fns ++ lifted))

-- Admission fixes the full closure table before the direct-parameter
-- projection. That projection changes neither lambda nor apply signatures.
-- Every family has a layout. Only an application needs a dispatcher.
export
defunctionalizeModuleChecked : VerifiedModule PhPreDefunc imports ->
                              Either DefuncError (UIRModule, DefuncStats)
defunctionalizeModuleChecked input = runST (\s => do
  let m = eliminateDeadParams input.mod
  Right (originals, rows) <- collectPlan {s} m | Left err => pure (Left err)
  ifST (null rows) (pure (Right ({ fns := originals } m, emptyDefuncStats))) $ do
    let families = map fst rows
        sites = concatMap (.sites) families
        calls = foldl (\n, (_, count) => n + count) 0 rows
        needed = mapMaybe (\(fam, count) => if count == 0 then Nothing else Just fam) rows
        layouts = map (\f => (f.sumId, map (map fst . capParams) f.sites)) families
    table <- newSTTable (length families)
    forEachST families (\fam => insertST table fam.closId fam)
    Right lifted <- liftAll table sites originals | Left err => pure (Left err)
    workers <- mapListST buildDispatcherST needed
    Just sums <- mapStrictST (closeSum (Dispatch table)) (m.sums ++ layouts)
      | _ => pure (Left (InvalidLayout "unbound family in constructor signature"))
    Right fs <- mapCheckedST (\f => do
      Just graph <- rewriteBody table f | _ => pure (Left (InvalidBody f.fnName "unbound closure"))
      pure (Right graph)) (lifted ++ workers) | Left err => pure (Left err)
    let typed = MkUIRModule m.entryName sums [] fs
    splits <- newSplits typed needed
    specialized <- case splits of
      Nothing => pure fs
      Just _ => mapListST (splitCalls splits typed) fs
    (output, n) <- finishSplits splits ({ fns := specialized } typed)
    pure (Right (output, MkDefuncStats (length sites) calls (length layouts + n) (length workers + n))))
