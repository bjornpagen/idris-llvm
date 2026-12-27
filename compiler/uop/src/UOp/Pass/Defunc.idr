-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure, total closure defunctionalization lowering (`PhPreDefunc -> PhPostDefunc`)
||| backed by rank-2 `Linear.ST` flat O(1) tables, bitsets, and growable vectors.
|||
||| Coordinates dead-capture pruning, closure-family collection, deepest-first
||| lambda lifting (`DefuncLift`), dispatcher synthesis and type closing.
module UOp.Pass.Defunc

import Data.List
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

-- Even an empty family inventory can follow edits during call preparation.
export
defunctionalizeModuleChecked : (imports : RustRegistry) -> (source : SourceGraph hw imports) ->
  Either VerifyError (Change {a=(Program PhPostDefunc imports, DefuncStats)}
    source Nothing Nothing PhPreDefunc PhPostDefunc source.input.mod (\r => programModule (fst r)))
defunctionalizeModuleChecked imports source with (defuncIdle source.input.mod) proof idle
  _ | True with (openProgram PhPostDefunc imports source.input.mod) proof opened
    _ | Left err = Left err
    _ | Right p = Right (Revised (p, MkDefuncStats 0 0 0 0)
       (alreadyClosed source idle (openedGraph PhPostDefunc imports source.input.mod opened)))
  _ | False = do
    (graph, stats) <- runST (\s => do
      Right (m, families, needed, calls) <- collectPlan {s} source.input | Left err => pure (Left err)
      ifST (isNil families) (ifST (isNil m.closures) (pure (Right (m, MkDefuncStats 0 0 0 0))) (pure (Left ErrResidualClosures))) $ do
        let sites = concatMap (\f => map (f,) f.sites) families
            layouts = map (\f => (f.sumId, map (map fst . capParams) f.sites)) families
        table <- newSTTable (length families)
        forEachST families (\fam => insertST table fam.closId fam)
        Right (owners, lifted) <- liftClosures (m, sites) | Left err => pure (Left err)
        workers <- mapListST (\fam => dispatchClosure fam) needed
        Right sums <- mapCheckedST (closeSum (Dispatch table)) (m.sums ++ layouts) | Left err => pure (Left err)
        Right fs <- mapCheckedST (rewriteBody table) (owners ++ lifted ++ workers) | Left err => pure (Left err)
        let typed = MkUIRModule m.roots m.nextFn sums [] fs
        pure (Right (typed, MkDefuncStats (length sites) calls (length layouts) (length needed))))
    program <- openProgram PhPostDefunc imports graph
    Right (Revised (program, stats))
