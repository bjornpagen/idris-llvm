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
import UOp.Pass.Perceus
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- Applications are direct calls before lifting. The same downstream
-- pass decides tail position for these and all other direct calls.
rewriteBody : STTable s ResolvedFamily -> FnGraph -> ST s (Either VerifyError FnGraph)
rewriteBody families fg =
  ifST (allClosed Functions fg) (pure (Right fg)) $ map (mapFst (ErrInFunction fg.fnName)) $ do
    let env = Dispatch families
    Right ret <- closeType env fg.retTy | Left err => pure (Left err)
    Right rs <- closeRegions env fg.regions | Left err => pure (Left err)
    Right nodes <- mapCheckedST (\nd =>
      map (map (\ty => withNodeTyAndSrc ty nd (sameSrc nd.src))) (closeType env nd.ty)) fg.nodes
      | Left err => pure (Left err)
    pure (Right (MkFnGraph fg.fnName ret fg.root nodes rs))

-- Lift inside-out. A failed extraction cannot be skipped because later
-- sites already refer to this exact function and constructor ordinal.
liftAll : List (ResolvedFamily, LambdaSite) -> List FnGraph -> ST s (Either VerifyError (List FnGraph))
liftAll sites originals = do
  let indexed = indexFrom 0 originals
  sources <- liftSourcesST snd sites indexed
  regions <- newSTTable emptyBound
  nodes <- newSTTable emptyBound
  stack <- newSTVec 32
  rs <- newSTVec 32
  ns <- newSTVec 64
  Right lifted <- mapCheckedST (\at => map (mapFst (ErrInFunction (snd at).liftedName))
    (liftOneLambdaST sources regions nodes stack rs ns at)) (sortBy (\a, b => compareSites (snd a) (snd b)) sites)
    | Left err => pure (Left err)
  map (map (++ lifted)) (finalizeSourcesST sources indexed)

-- Admission fixes the full closure table before the direct-parameter
-- projection. That projection changes neither lambda nor apply signatures.
-- Every family has a layout. Only an application needs a dispatcher.
export
defunctionalizeModuleChecked : VerifiedModule PhPreDefunc imports ->
                              Either VerifyError (UIRModule, DefuncStats)
defunctionalizeModuleChecked input = runST (\s => do
  let rows = input.mod.fns
  Right packed <- ifST (all packedSource rows) (pure (Right rows)) (mapCheckedST {s} (\f =>
    ifST (packedSource f) (pure (Right f)) (packSourceST f)) rows) | Left err => pure (Left err)
  let m = eliminateDeadParams ({ fns := packed } input.mod)
  Right (originals, families, needed, calls) <- collectPlan {s} m | Left err => pure (Left err)
  ifST (null families) (pure (Right ({ fns := originals } m, MkDefuncStats 0 0 0 0))) $ do
    let sites = concatMap (\f => map (f,) f.sites) families
        layouts = map (\f => (f.sumId, map (map fst . capParams) f.sites)) families
    table <- newSTTable (length families)
    forEachST families (\fam => insertST table fam.closId fam)
    Right lifted <- liftAll sites originals | Left err => pure (Left err)
    workers <- mapListST buildClosureDispatcherST needed
    Right sums <- mapCheckedST (closeSum (Dispatch table)) (m.sums ++ layouts) | Left err => pure (Left err)
    Right fs <- mapCheckedST (rewriteBody table) (lifted ++ workers) | Left err => pure (Left err)
    let typed = MkUIRModule m.entryName sums [] fs
    pure (Right (typed, MkDefuncStats (length sites) calls (length layouts) (length needed))))
