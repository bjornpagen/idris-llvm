-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The settling pass computes call permissions on the post-split graph.
module UOp.Pass.Rewrite

import Data.List
import Data.Maybe
import Data.SortedMap
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Body
import UOp.Pass.Inline.Fold
import UOp.Pass.Inline.Graph
import UOp.Pass.OptNotes
import public UOp.Pass.Rewrite.Body
import public UOp.Pass.Rewrite.Split
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

public export
record FoldedBody where
  constructor MkFoldedBody
  graph : FnGraph
  changed : Bool

installOps : (f : FnGraph) -> Maybe (SpineEdit f) -> FnGraph
installOps f Nothing = f
installOps f (Just edit) = let (ns, rs) = editedOps edit in withGraphBody ns rs f

export
foldLocalST : LocalFold () -> FnGraph -> ST s (Either RewriteError FoldedBody)
foldLocalST choice f = map (map (\e => MkFoldedBody (installOps f e) (isJust e))) (localEditsST choice f)

addRewriteStats : RewriteStats -> RewriteStats -> RewriteStats
addRewriteStats a b = MkRewriteStats (a.folded + b.folded) (a.csed + b.csed)
  (a.guardsEliminated + b.guardsEliminated) (a.switchesFolded + b.switchesFolded) (a.dced + b.dced)

rewriteBodies : List Nat -> ConstructorRows -> (FnGraph -> Maybe FnGraph) -> STRef s RewriteStats ->
                UIRModule -> ST s (Either RewriteError (List FnGraph))
rewriteBodies plain rows headProjection stats m = mapCheckedST (visit (rewritePermissions m)) m.fns
  where
    visit : CallPermissions ShareAndDiscard -> FnGraph -> ST s (Either RewriteError FnGraph)
    visit facts f = case headProjection f of
      Just g => do
        modifySTRef stats (addRewriteStats (MkRewriteStats 1 0 0 0 1))
        pure (Right g)
      Nothing => do
        Right (edit, raw) <- optimizeOpsST plain facts rows f
          | Left err => pure (Left err)
        let (g, dced) = dceAndCompact facts (installOps f edit)
        modifySTRef stats (addRewriteStats ({ dced := dced } raw))
        if raw == zeroRewriteStats && dced == 0 then pure (Right f) else
          case sameSignatureDec g f of
            Yes _ => pure (Right g)
            No _ => pure (Left (ErrInvalidSplitPlan f.fnId))

applySplits : (m : UIRModule) -> SplitPlan m -> ST s (List FnGraph, ScalarSplitStats)
applySplits m plan = do
  calls <- newSTRef (the Nat 0)
  rows <- mapListST (rewriteSplitFn calls) m.fns
  pure (rows, splitStatsFor plan !(readSTRef calls))
  where
    expandArgs : STRef s (Bound Definitions) -> STMap UOpId s (List UOpId) -> List BlockArg -> List ParamSplit -> ST s (List BlockArg)
    expandArgs nRef pMap (a :: as) (SplitParam _ fTys :: ps) = do
      let newAs = freshArgs !(readSTRef nRef) (map (\t => (t, a.argMode)) fTys)
      writeSTRef nRef (spanning (.argId) !(readSTRef nRef) newAs); insertST pMap a.argId (map argId newAs)
      map (newAs ++) (expandArgs nRef pMap as ps)
    expandArgs nRef pMap (a :: as) (KeepParam :: ps) = map (a ::) (expandArgs nRef pMap as ps)
    expandArgs _ _ as _ = pure as
    rewriteSplitFn : STRef s Nat -> FnGraph -> ST s FnGraph
    rewriteSplitFn callsRef fg = do
      let myPlan = splitAtFn plan fg.fnId
          hasCall = any (\n => maybe False (isJust . splitAtFn plan . (.callee)) (directCall n)) fg.nodes
      if isNothing myPlan && not hasCall then pure fg else do
        let cap0 = definitionCapacity fg
            rCap = regionCapacity fg
        nextRef <- newSTRef cap0
        nm <- loadNodeTblST fg.nodes
        rm <- loadRgnTblST fg.regions
        rVis <- newSTBitSet rCap
        paramMap <- newSTTable cap0
        subst <- newSTTable cap0
        repls <- newSTTable cap0
        added <- newSTVec 16
        rootArgs' <- case (myPlan, fastRootRegion fg) of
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
        pure (compactInline ({ nodes := baseN ++ extraN, regions := rgns' } fg))

export
data Simplified : (0 hw : HwTarget) -> (0 cfg : OptNotesConfig) -> (0 input : UIRModule) -> Type where
  Done : (out : UIRModule) -> RewriteStats -> ScalarSplitStats -> List OptNote ->
         (0 pinned : out.roots = input.roots) -> Simplified hw cfg input

export (.simplified) : Simplified hw cfg input -> UIRModule
(.simplified) (Done m _ _ _ _) = m
export (.rewriteStats) : Simplified hw cfg input -> RewriteStats
(.rewriteStats) (Done _ r _ _ _) = r
export (.splitStats) : Simplified hw cfg input -> ScalarSplitStats
(.splitStats) (Done _ _ s _ _) = s
export (.splitNotes) : Simplified hw cfg input -> List OptNote
(.splitNotes) (Done _ _ _ ns _) = ns

export
0 simplifiedRoots : (r : Simplified hw cfg input) -> r.simplified.roots = input.roots
simplifiedRoots (Done _ _ _ _ pinned) = pinned

export
rewriteRows : (hw : HwTarget) -> (cfg : OptNotesConfig) -> (src : UIRModule) ->
              List Nat -> (FnGraph -> Maybe FnGraph) -> Either RewriteError (Simplified hw cfg src)
rewriteRows hw cfg src plain headProjection = runST $ \s => do
  let rows = constructorRows src.sums
  stats <- newSTRef {s} zeroRewriteStats
  let build : List FnGraph -> UIRModule
      build fs = MkUIRModule src.roots src.nextFn src.sums src.closures fs
      visit = rewriteBodies plain rows headProjection stats
  Right bodies <- visit src | Left err => pure (Left err)
  notes <- newOptNoteLog cfg
  let prepared = build bodies
  Right (final, counts) <- case !(planSplits prepared notes) of
    Nothing => pure (Right (bodies, MkScalarSplitStats 0 0))
    Just plan => do
      (fs, counts) <- applySplits prepared plan
      map (map (, counts)) (visit (build fs))
    | Left err => pure (Left err)
  pure (Right (Done (build final) !(readSTRef stats) counts !(readOptNotesST notes) Refl))
