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

rewriteBodies : Maybe (STSet FnId s) -> List Nat -> ConstructorRows -> STRef s RewriteStats ->
                (m : UIRModule) -> ST s (Either RewriteError (BodyRevision (\_ => ()) m.fns))
rewriteBodies dirtyOnly plain rows stats m =
  let facts = rewritePermissions m
  in map (either Left Right) $
       editBodies' m.fns (visit facts)
  where
    visit : CallPermissions ShareAndDiscard -> (f : FnGraph) ->
            ST s (Either RewriteError (BodyAction (\_ => ()) f))
    visit facts f = do
      skip <- case dirtyOnly of
        Nothing => pure False
        Just dirty => map not (testBitST dirty f.fnId)
      if skip then pure (Right (Preserve ())) else do
        Right (edit, raw) <- optimizeOpsST plain facts rows f
          | Left err => pure (Left err)
        let (g, dced) = dceAndCompact facts (installOps f edit)
        modifySTRef stats (addRewriteStats ({ dced := dced } raw))
        if raw == zeroRewriteStats && dced == 0
          then pure (Right (Preserve ()))
          else case sameSignatureDec g f of
                 Yes ok => pure (Right (Recheck g ok))
                 No _ => pure (Left (ErrInvalidSplitPlan f.fnId))

    editBodies' : (source : List FnGraph) ->
                  ((f : FnGraph) -> ST s (Either RewriteError (BodyAction (\_ => ()) f))) ->
                  ST s (Either RewriteError (BodyRevision (\_ => ()) source))
    editBodies' source step = walk source [] [] (\_, _, rest => rest)
      where
        walk : (fs, out, todo : List FnGraph) ->
               (0 resume : (xs, ys : List FnGraph) -> BodyEdits (\_ => ()) fs xs ys ->
                 BodyEdits (\_ => ()) source (reverseOnto xs out) (reverseOnto ys todo)) ->
               ST s (Either RewriteError (BodyRevision (\_ => ()) source))
        walk [] out todo resume =
          pure (Right (Revised (reverse out) (reverse todo) (resume [] [] Unedited)))
        walk (f :: fs) out todo resume = do
          Right action <- step f | Left err => pure (Left err)
          case action of
            Preserve ok => walk fs (f :: out) todo
              (\xs, ys, rest => resume (f :: xs) ys (RetainedBody ok rest))
            Recheck g sig => walk fs (g :: out) (g :: todo)
              (\xs, ys, rest => resume (g :: xs) (g :: ys) (ReplacedBody sig rest))

applySplits : (m : UIRModule) -> SplitPlan m -> ST s (List FnGraph, ScalarSplitStats, STSet FnId s)
applySplits m plan = do
  calls <- newSTRef (the Nat 0)
  dirty <- newSTBitSet m.nextFn
  rows <- mapListST (rewriteSplitFn calls dirty) m.fns
  pure (rows, splitStatsFor plan !(readSTRef calls), dirty)
  where
    expandArgs : STRef s (Bound Definitions) -> STMap UOpId s (List UOpId) -> List BlockArg -> List ParamSplit -> ST s (List BlockArg)
    expandArgs nRef pMap (a :: as) (SplitParam _ fTys :: ps) = do
      let newAs = freshArgs !(readSTRef nRef) (map (\t => (t, a.argMode)) fTys)
      writeSTRef nRef (spanning (.argId) !(readSTRef nRef) newAs); insertST pMap a.argId (map argId newAs)
      map (newAs ++) (expandArgs nRef pMap as ps)
    expandArgs nRef pMap (a :: as) (KeepParam :: ps) = map (a ::) (expandArgs nRef pMap as ps)
    expandArgs _ _ as _ = pure as
    rewriteSplitFn : STRef s Nat -> STSet FnId s -> FnGraph -> ST s FnGraph
    rewriteSplitFn callsRef dirty fg = do
      let myPlan = splitAtFn plan fg.fnId
          hasCall = any (\n => maybe False (isJust . splitAtFn plan . (.callee)) (directCall n)) fg.nodes
      if isNothing myPlan && not hasCall then pure fg else do
        setBitST dirty fg.fnId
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

public export
data SimplifiedBody : (0 input : UIRModule) -> Type where
  SameSigs  : (out : UIRModule) -> (rev : BodyRevision (\_ => ()) input.fns) ->
              (0 eq : out = revisedModule input rev) -> SimplifiedBody input
  SplitSigs : (out : UIRModule) -> (0 pinned : out.roots = input.roots) -> SimplifiedBody input

export
data Simplified : (0 hw : HwTarget) -> (0 cfg : OptNotesConfig) -> (0 input : UIRModule) -> Type where
  Done : SimplifiedBody input -> RewriteStats -> ScalarSplitStats -> List OptNote -> Simplified hw cfg input

export
simplifiedBody : Simplified hw cfg input -> SimplifiedBody input
simplifiedBody (Done b _ _ _) = b

export (.simplified) : Simplified hw cfg input -> UIRModule
(.simplified) (Done (SameSigs out _ _) _ _ _) = out
(.simplified) (Done (SplitSigs out _) _ _ _) = out
export (.rewriteStats) : Simplified hw cfg input -> RewriteStats
(.rewriteStats) (Done _ r _ _) = r
export (.splitStats) : Simplified hw cfg input -> ScalarSplitStats
(.splitStats) (Done _ _ s _) = s
export (.splitNotes) : Simplified hw cfg input -> List OptNote
(.splitNotes) (Done _ _ _ ns) = ns

export
0 simplifiedRoots : {0 input : UIRModule} -> (r : Simplified hw cfg input) -> r.simplified.roots = input.roots
simplifiedRoots {input = MkUIRModule _ _ _ _ _} (Done (SameSigs _ _ eq) _ _ _) = cong (.roots) eq
simplifiedRoots (Done (SplitSigs _ pinned) _ _ _) = pinned

export
checkSimplified : {0 imports : RustRegistry} -> (m : UIRModule) ->
                  (lk : LinkedProof PhPostArrays imports m) ->
                  (done : Simplified hw cfg m) ->
                  Either VerifyError (LinkedProof PhPostArrays imports done.simplified)
checkSimplified m lk (Done (SameSigs _ rev eq) _ _ _) =
  map (replace {p = \x => LinkedProof PhPostArrays imports x} (sym eq))
      (checkRevision PhPostArrays imports m lk rev)
checkSimplified _ _ (Done (SplitSigs out _) _ _ _) =
  checkLinked PhPostArrays imports out

export
rewriteRows : (hw : HwTarget) -> (cfg : OptNotesConfig) -> (src : UIRModule) ->
              List Nat -> Either RewriteError (Simplified hw cfg src)
rewriteRows hw cfg src plain = runST $ \s => do
  let rows = constructorRows src.sums
  stats <- newSTRef {s} zeroRewriteStats
  let build : List FnGraph -> UIRModule
      build fs = MkUIRModule src.roots src.nextFn src.sums src.closures fs
      visit = rewriteBodies plain rows stats
  Right rev1 <- visit Nothing src | Left err => pure (Left err)
  notes <- newOptNoteLog cfg
  let prepared = revisedModule src rev1
  case !(planSplits prepared notes) of
    Nothing => pure (Right (Done (SameSigs prepared rev1 Refl) !(readSTRef stats) (MkScalarSplitStats 0 0) !(readOptNotesST notes)))
    Just plan => do
      (fs, counts, dirty) <- applySplits prepared plan
      Right rev2 <- visit (Just dirty) (build fs) | Left err => pure (Left err)
      pure (Right (Done (SplitSigs (revisedModule (build fs) rev2) Refl) !(readSTRef stats) counts !(readOptNotesST notes)))
