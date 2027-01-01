-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure, total closure defunctionalization lowering (`PhPreDefunc -> PhPostDefunc`)
||| backed by rank-2 `Linear.ST` flat O(1) tables, bitsets, and growable vectors.
|||
||| Coordinates dead-capture pruning, closure-family collection, deepest-first
||| lambda lifting (`Defunc.Lift`), dispatcher synthesis and type closing.
module UOp.Pass.Defunc

import Data.List
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import public UOp.Pass.Defunc.Collect
import UOp.Pass.Defunc.Lift
import UOp.Pass.STTables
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

-- A lifted family supplies new declarations, never new public roots or
-- a second closure environment. Delays and functions use the same image.
public export
record ClosedImage where
  constructor ClosedRows
  end : Bound UOp.Id.Functions
  shapes : List (Nat, List (List Ty))
  rows : List FnGraph

public export
installClosed : UIRModule -> ClosedImage -> UIRModule
installClosed m r = MkUIRModule m.roots r.end r.shapes [] r.rows

public export
ClosureReport : Type
ClosureReport = (DefuncStats, List (String, String))

-- A dispatcher with a single destination has the same source owner as
-- its lifted body. No one declaration can speak for a switch over many.
origin : (DispatchKind Functions, ResolvedFamily) -> Maybe (String, String)
origin (_, family) = case family.sites of
  [site] => Just (family.dispatchName, site.liftedName)
  _ => Nothing

export
liftFunctions : {default False keepOrigins : Bool} -> VerifiedModule PhPreDefunc imports -> Either VerifyError (ClosedImage, ClosureReport)
liftFunctions {keepOrigins} input = runST (\s => do
      Right (m, families, needed, calls) <- collectPlan {s} input | Left err => pure (Left err)
      ifST (isNil families) (ifST (isNil m.closures) (pure (Right (ClosedRows m.nextFn m.sums m.fns, MkDefuncStats 0 0 0 0, []))) (pure (Left ErrResidualClosures))) $ do
        let sites = concatMap (\f => map (f,) f.sites) families
            layouts = map (\f => (f.sumId, map (map fst . capParams) f.sites)) families
        table <- newSTTable (length families)
        forEachST families (\fam => insertST table fam.closId fam)
        Right (owners, lifted) <- liftClosures (m, sites) | Left err => pure (Left err)
        workers <- mapListST (\fam => dispatchClosure fam) needed
        Right sums <- mapCheckedST (closeSum (Dispatch table)) (m.sums ++ layouts) | Left err => pure (Left err)
        Right fs <- mapCheckedST (rewriteBody table) (owners ++ lifted ++ workers) | Left err => pure (Left err)
        let typed = ClosedRows m.nextFn sums fs
        let stats = MkDefuncStats (length sites) calls (length layouts) (length needed)
        pure (Right (typed, stats, if keepOrigins then mapMaybe origin needed else [])))
