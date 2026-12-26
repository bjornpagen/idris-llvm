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
import UOp.Pass
import public UOp.Pass.DefuncCollect
import UOp.Pass.DefuncLift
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
    pure (Right (MkFnGraph fg.fnId fg.fnName ret fg.root nodes rs))

-- Every family has a layout. Only an application needs a dispatcher.
export
defunctionalizeModuleChecked : VerifiedModule PhPreDefunc imports ->
                              Either VerifyError (UIRModule, DefuncStats)
defunctionalizeModuleChecked input = runST (\s => do
  Right (m, families, needed, calls) <- collectPlan {s} input | Left err => pure (Left err)
  ifST (isNil families) (pure (Right (m, MkDefuncStats 0 0 0 0))) $ do
    let sites = concatMap (\f => map (f,) f.sites) families
        layouts = map (\f => (f.sumId, map (map fst . capParams) f.sites)) families
    table <- newSTTable (length families)
    forEachST families (\fam => insertST table fam.closId fam)
    Right (owners, lifted) <- liftClosures (ForClosures (m, sites)) | Left err => pure (Left err)
    workers <- mapListST (\fam => dispatchClosure (ForClosures fam)) needed
    Right sums <- mapCheckedST (closeSum (Dispatch table)) (m.sums ++ layouts) | Left err => pure (Left err)
    Right fs <- mapCheckedST (rewriteBody table) (owners ++ lifted ++ workers) | Left err => pure (Left err)
    let typed = MkUIRModule m.entry m.nextFn sums [] fs
    pure (Right (typed, MkDefuncStats (length sites) calls (length layouts) (length needed))))
