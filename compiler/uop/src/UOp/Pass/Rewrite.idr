-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scoped UOp rewrite pass backed by `Linear.ST` (`STNatMap`, `STBitSet`,
||| `STVec`, and flat `48x48` `STDbm` with O(1) snapshot/rollback):
||| algebraic/constant folding, scoped CSE with memory-barrier eviction,
||| Miné DBM guard elimination, constant switch folding, string-concat
||| flattening, constructor eta, reachability DCE, and cold-branch `OpCon` sinking.
module UOp.Pass.Rewrite

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import UOp.Wire
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.TargetProofs
import UOp.Pass.Aegraph
import UOp.Pass.InlineUtil
import UOp.Pass.STTables
import public UOp.Pass.Zone
import public UOp.Pass.RewritePure
import public UOp.Pass.Dce

%hide Prelude.(>>)
%default total

-- Rewrite statistics

public export
record RewriteStats where
  constructor MkRewriteStats
  folded, csed, guardsEliminated, switchesFolded, dced : Nat

public export
Eq RewriteStats where
  a == b = a.folded == b.folded && a.csed == b.csed && a.guardsEliminated == b.guardsEliminated
        && a.switchesFolded == b.switchesFolded && a.dced == b.dced

public export
Show RewriteStats where
  show s = "RewriteStats{folded=" ++ show s.folded ++ ", csed=" ++ show s.csed
        ++ ", guards=" ++ show s.guardsEliminated ++ ", switches=" ++ show s.switchesFolded
        ++ ", dced=" ++ show s.dced ++ "}"

public export zeroRewriteStats : RewriteStats; zeroRewriteStats = MkRewriteStats 0 0 0 0 0

public export
addRewriteStats : RewriteStats -> RewriteStats -> RewriteStats
addRewriteStats a b = MkRewriteStats
  (a.folded + b.folded) (a.csed + b.csed) (a.guardsEliminated + b.guardsEliminated)
  (a.switchesFolded + b.switchesFolded) (a.dced + b.dced)

-- Mutable `Linear.ST` rewriter state & dense helpers

record RwST (0 s : Type) where
  constructor MkRwST
  hw : HwTarget
  tenv : TypeEnv; nodes : STNatMap s UOpNode; args : STNatMap s BlockArg; rgns : STNatMap s RegionNode
  rgnCap : Nat; nextId : STRef s UOpId; aliases : STNatMap s UOpId
  keepBinding : STBitSet s; pureDone : STNatMap s ()
  foldedRef, csedRef, guardsRef, switchesRef : STRef s Nat

resolveSt : RwST s -> UOpId -> ST s UOpId
resolveSt st u = do n <- readSTRef st.nextId; resolveAliasST (S n) st.aliases u

setAliasSt : RwST s -> UOpId -> UOpId -> ST s ()
setAliasSt st from to = whenST (from /= to) (insertNatMap st.aliases from to)

allocConstSt : RwST s -> RegionId -> ConstVal -> ST s UOpId
allocConstSt st home cv = do
  cid <- readSTRef st.nextId; writeSTRef st.nextId (S cid)
  insertNatMap st.nodes cid (mkConstNode cid home cv)
  pure cid

recordFactsSt : RwST s -> STDbm s -> UOpId -> ST s ()
recordFactsSt st dbm u = do pF <- map S (readSTRef st.nextId); recordScalarFactsST pF st.nodes st.aliases u dbm

foldToAliasST : RwST s -> STDbm s -> UOpId -> UOpId -> ST s UOpId
foldToAliasST st dbm u targetRaw = do
  target <- resolveSt st targetRaw
  setAliasSt st u target; insertNatMap st.pureDone u (); modifySTRef st.foldedRef S
  recordFactsSt st dbm target; pure target

foldToConstST : RwST s -> STDbm s -> RegionId -> UOpId -> ConstVal -> ST s UOpId
foldToConstST st dbm home u cv = do
  cid <- allocConstSt st home cv
  setAliasSt st u cid; insertNatMap st.pureDone u (); insertNatMap st.pureDone cid ()
  modifySTRef st.foldedRef S; recordFactsSt st dbm cid; pure cid

-- Dominance-safe scope helpers & O(1) depth-2 snapshot for `RewritePure`

dominatingScopesFor : RegionId -> ScopeStack -> ScopeStack
dominatingScopesFor _ [] = []
dominatingScopesFor target (l :: ls) =
  if l.rgnId == target then l :: ls else if l.isolated then [] else dominatingScopesFor target ls

updateScopeLayer : RegionId -> (ScopeLayer -> ScopeLayer) -> ScopeStack -> ScopeStack
updateScopeLayer _ _ [] = []
updateScopeLayer target f (l :: ls) =
  if l.rgnId == target then f l :: ls
  else if l.isolated then l :: ls else l :: updateScopeLayer target f ls

collectConstValsST : RwST s -> List UOpId -> ST s (Maybe (List ConstVal))
collectConstValsST _ [] = pure (Just [])
collectConstValsST st (u :: us) = do
  Just nd <- lookupNatMap st.nodes u | Nothing => pure Nothing
  case nd.instr of
    InstConst cv => map (map (cv ::)) (collectConstValsST st us)
    _            => pure Nothing

tryFoldExtCallST : RwST s -> UOpNode -> ST s (Maybe ConstVal)
tryFoldExtCallST st nd =
  case nd.instr of
    InstExtCall extId extNm =>
      case resolveBuiltinSym extId extNm of
        Nothing => pure Nothing
        Just bs => map (>>= foldBuiltinExtCallWithTy bs nd.ty) (collectConstValsST st nd.src)
    _ => pure Nothing

-- Unified CSE lookup/insertion + pure DAG resolution

cseOrKeepST : RegionId -> UOpNode -> Bool -> ScopeStack -> STDbm s -> RwST s -> ST s (Bool, UOpId, ScopeStack)
cseOrKeepST layerR nd doFacts sc dbm st =
  let u = nd.nodeId
      keepSelf : ScopeStack -> ST s (Bool, UOpId, ScopeStack)
      keepSelf sc' = do whenST doFacts (recordFactsSt st dbm u); insertNatMap st.pureDone u (); pure (True, u, sc')
  in case lookupCse (dominatingScopesFor layerR sc) nd of
          Just hit =>
            ifST (hit == u) (keepSelf sc) (do
              setAliasSt st u hit; insertNatMap st.pureDone u (); modifySTRef st.csedRef S; pure (False, hit, sc))
          Nothing =>
            keepSelf (updateScopeLayer layerR (insertCseLayer nd) sc)

-- The scalar planner uses only an operand and its immediate inputs.
-- Preserve the old comparison edge until a remainder rewrite has been
-- considered together with its use. Block arguments have types, no opcode.
simplifyST : RwST s -> ScopeStack -> UOpNode -> UOpNode -> ST s SimplifyOutcome
simplifyST st sc original n =
  if isNil n.src then pure SimpNone else do
    defs <- newSTRef (the (List (UOpId, Either Ty UOpNode)) [])
    aliases <- newSTRef (zip original.src n.src)
    let capture : UOpId -> ST s (Maybe UOpNode)
        capture u = do
          m <- lookupNatMap st.nodes u
          case m of
            Just v => modifySTRef defs ((u,Right v) ::)
            Nothing => do
              a <- lookupNatMap st.args u
              whenJustST a (\arg => modifySTRef defs ((u,Left arg.argTy) ::))
          pure m
    forEachST (if original.src == n.src then n.src else original.src ++ n.src) $ \u => do
      Just v <- capture u | Nothing => pure ()
      whenST (floatingRecipe v) $ forEachST v.src $ \x => do
        y <- resolveSt st x
        modifySTRef aliases ((x,y) ::)
        _ <- capture x
        whenST (x /= y) (map (const ()) (capture y))
    ds <- readSTRef defs
    pairs <- readSTRef aliases
    let get : UOpId -> Maybe UOpNode
        get u = case lookup u ds of Just (Right v) => Just v; _ => Nothing
        ty : UOpId -> Maybe Ty
        ty u = map (either id (.ty)) (lookup u ds)
        resolve = \u => fromMaybe u (lookup u pairs)
    case trySimplifyPureWith ty get resolve sc n of
      SimpNone => pure (maybe SimpNone SimpRecipe (selectScalar st.hw ty get resolve original n))
      simple => pure simple

-- No second graph, synthetic argument nodes, or speculative fresh IDs.
-- The same scope used by ordinary expressions owns every selected node.
materialize : RwST s -> RegionId -> STDbm s -> ScopeStack -> PureKey -> ST s (UOpId, ScopeStack)
materialize st home dbm sc key = do
  u <- readSTRef st.nextId
  let v = recipeNode u home key
  case lookupCse (dominatingScopesFor home sc) v of
    Just hit => pure (hit,sc)
    Nothing => do
      writeSTRef st.nextId (S u)
      insertNatMap st.nodes u v
      insertNatMap st.pureDone u ()
      recordFactsSt st dbm u
      pure (u,updateScopeLayer home (insertCseLayer v) sc)

mutual
  install : RwST s -> RegionId -> STDbm s -> ScopeStack -> PeepExpr -> ST s (UOpId, ScopeStack)
  install st _ _ sc (PVar u) = do v <- resolveSt st u; pure (v,sc)
  install st h db sc (PConst _ c) = materialize st h db sc (PKConst c)
  install st h db sc (PCast op ty x) = do
    (u,next) <- install st h db sc x
    materialize st h db next (PKCast op ty u)
  install st h db sc (PAlu op ty xs) = do
    (us,next) <- installList st h db sc xs
    materialize st h db next (PKAlu op ty us)

  installList : RwST s -> RegionId -> STDbm s -> ScopeStack -> List PeepExpr -> ST s (List UOpId, ScopeStack)
  installList _ _ _ sc [] = pure ([],sc)
  installList st h db sc (x :: xs) = do
    (u,next) <- install st h db sc x
    (us,out) <- installList st h db next xs
    pure (u :: us,out)

mutual
  resolvePureST : Nat -> ScopeStack -> STDbm s -> UOpId -> RwST s -> ST s (UOpId, ScopeStack)
  resolvePureST Z sc _ u st = do ru <- resolveSt st u; pure (ru, sc)
  resolvePureST (S fuel) sc dbm rawU st = do
    u <- resolveSt st rawU
    done <- containsNatMap st.pureDone u
    ifST done
      (do ms <- lookupVarDbm dbm u; whenST (isNothing ms) (recordFactsSt st dbm u); pure (u, sc))
      (do Just nd <- lookupNatMap st.nodes u | Nothing => pure (u, sc)
          ifST (not (floatingRecipe nd)) (pure (u, sc)) (do
            (rSrc, sc1) <- resolvePureListST fuel sc dbm nd.src st
            let nd1 = withNodeSrc nd rSrc; domSc = dominatingScopesFor nd1.home sc1
            insertNatMap st.nodes u nd1
            simp <- simplifyST st domSc nd nd1
            case simp of
              SimpAlias targetRaw => do target <- foldToAliasST st dbm u targetRaw; pure (target, sc1)
              SimpConst cv      => do cid <- foldToConstST st dbm nd1.home u cv; pure (cid, sc1)
              SimpRewriteNode newInstr newSrc {ok} {arity} {contextual} => do
                (Remapped rSrc2 same, sc2) <- resolvePureListST fuel sc1 dbm newSrc st
                let nd2 = (mkPureNode nd1.nodeId nd1.ty nd1.home rSrc2 newInstr {ok}
                            {arity = rewrite same in arity} {result = rewrite contextual in Refl}).node
                insertNatMap st.nodes u nd2; insertNatMap st.pureDone u (); modifySTRef st.foldedRef S
                recordFactsSt st dbm u
                let sc3 = updateScopeLayer nd2.home (insertCseLayer nd2) sc2
                pure (u, sc3)
              SimpNone => do
                (_, resId, sc2) <- cseOrKeepST nd1.home nd1 True sc1 dbm st
                pure (resId, sc2)
              SimpRecipe plan => do
                (v,sc2) <- install st nd1.home dbm sc1 plan
                out <- foldToAliasST st dbm u v
                pure (out,sc2)))

  resolvePureListST : Nat -> ScopeStack -> STDbm s -> (xs : List UOpId) -> RwST s -> ST s (Remap xs, ScopeStack)
  resolvePureListST _ sc _ [] _ = pure (sameSrc [], sc)
  resolvePureListST fuel sc dbm (u :: us) st = do
    (u1, sc1) <- resolvePureST fuel sc dbm u st
    (Remapped us1 same, sc2) <- resolvePureListST fuel sc1 dbm us st
    pure (Remapped (u1 :: us1) (cong S same), sc2)

-- `SymStrConcat` flattening, constructor eta, and switch folding helpers

export
strConcat : UOpNode -> Maybe (Nat, String)
strConcat nd =
  case nd.instr of
    InstExtCall sid nm => if resolveBuiltinSym sid nm == Just SymStrConcat then Just (sid, nm) else Nothing
    _                  => Nothing

flattenAndMergeStrsST : RwST s -> RegionId -> List UOpId -> ST s (List UOpId)
flattenAndMergeStrsST st home us = do
  flat <- newSTVec (length us)
  forEachST us (\u => do
    mnd <- lookupNatMap st.nodes u
    case mnd of
      Just nd =>
        case nd.instr of
          InstConst (CStr "") => pure ()
          _ =>
            ifST (isJust (strConcat nd))
              (forEachST nd.src (\x => do _ <- pushSTVec flat x; pure ()))
              (do _ <- pushSTVec flat u; pure ())
      Nothing => do _ <- pushSTVec flat u; pure ())
  fList <- toListSTVec flat; out <- newSTVec (length fList)
  accRef <- newSTRef (the (Maybe (UOpId, String)) Nothing)
  forEachST fList (\u => do
    mnd <- lookupNatMap st.nodes u
    case map (.instr) mnd of
      Just (InstConst (CStr s)) => do
        cur <- readSTRef accRef
        case cur of
          Nothing => writeSTRef accRef (Just (u, s))
          Just (_, sPrev) => do cid <- allocConstSt st home (CStr (sPrev ++ s)); writeSTRef accRef (Just (cid, sPrev ++ s))
      _ => do
        cur <- readSTRef accRef; whenJustST cur (\(uid, _) => do _ <- pushSTVec out uid; writeSTRef accRef Nothing)
        _ <- pushSTVec out u; pure ())
  cur <- readSTRef accRef; whenJustST cur (\(uid, _) => do _ <- pushSTVec out uid; pure ())
  toListSTVec out

checkConEtaST : RwST s -> UOpNode -> ST s (Maybe UOpId)
checkConEtaST st nd = do
  let InstCon sid cid FreshCell = nd.instr | _ => pure Nothing
  isRst <- testBitST st.keepBinding nd.nodeId
  ifST isRst (pure Nothing) (do
    Just base <- matchFields sid cid 0 Nothing nd.src | Nothing => pure Nothing
    let Just fs = lookupCtorFields st.tenv sid cid | Nothing => pure Nothing
    ifST (null fs || length nd.src /= length fs) (pure Nothing) (do
      Just ty <- lookupValueTyST st.nodes st.args base | Nothing => pure Nothing
      holed <- map (maybe False (\b => case b.instr of InstCon _ _ (OpenFields _ _) => True; _ => False)) (lookupNatMap st.nodes base)
      pure (if ty == nd.ty && not holed then Just base else Nothing)))
  where
    matchFields : Nat -> Nat -> Nat -> Maybe UOpId -> List UOpId -> ST s (Maybe UOpId)
    matchFields _ _ _ base [] = pure base
    matchFields sid cid idx base (f :: fs) = do
      rf <- resolveSt st f
      Just fnd <- lookupNatMap st.nodes rf | Nothing => pure Nothing
      case (fnd.instr, fnd.src) of
        (InstField fsid fcid fidx, [cellRaw]) =>
          ifST (fsid /= sid || fcid /= cid || fidx /= idx) (pure Nothing) (do
            cell <- resolveSt st cellRaw
            case base of
              Nothing => do rC <- testBitST st.keepBinding cell
                            ifST rC (pure Nothing) (matchFields sid cid (S idx) (Just cell) fs)
              Just b  => ifST (b == cell) (matchFields sid cid (S idx) (Just b) fs) (pure Nothing))
        _ => pure Nothing

rehomeArmIntoST : RegionId -> RegionId -> RwST s -> ST s ()
rehomeArmIntoST armR curR st = do
  nLim <- readSTRef st.nextId
  forRangeST 0 nLim (\uid => do
    mnd <- lookupNatMap st.nodes uid; whenJustST mnd (\nd => whenST (nd.home == armR) (insertNatMap st.nodes uid (rehomeNode curR nd))))
  forRangeST 0 st.rgnCap (\rid => do
    mrn <- lookupNatMap st.rgns rid; whenJustST mrn (\rn => whenST (rn.parent == Just armR) (insertNatMap st.rgns rid (reparentRegion (Just curR) rn))))

finalizeRgnST : RegionId -> List SpineItem -> UOpId -> RwST s -> ST s ()
finalizeRgnST rid rev term st = do
  Just rn <- lookupNatMap st.rgns rid | Nothing => pure ()
  insertNatMap st.rgns rid (withSpine ({term := term} rn) (reverse rev))

-- Scoped forward region walk with O(1) `STDbm` scope rollback

mutual
  rewriteHeapReadST : RegionId -> UOpId -> UOpNode -> ScopeStack -> STDbm s -> RwST s -> ST s (Maybe UOpId, ScopeStack)
  rewriteHeapReadST curR sid nd sc dbm st = do
    simp <- simplifyST st sc nd nd
    case simp of
      SimpAlias targetRaw => do _ <- foldToAliasST st dbm sid targetRaw; pure (Nothing, sc)
      SimpConst cv      => do _ <- foldToConstST st dbm curR sid cv; pure (Nothing, sc)
      _ => do (kept, _, sc1) <- cseOrKeepST curR nd True sc dbm st; pure (if kept then Just sid else Nothing, sc1)

  rewriteStmtST : Nat -> RegionId -> UOpId -> ScopeStack -> STDbm s -> RwST s -> ST s (Maybe UOpId, ScopeStack)
  rewriteStmtST rgnFuel curR sid sc dbm st = do
    Just nd <- lookupNatMap st.nodes sid | Nothing => pure (Nothing, sc)
    pFuel <- map S (readSTRef st.nextId)
    (rSrc, sc1) <- resolvePureListST pFuel sc dbm nd.src st
    let nd1 = withNodeSrc nd rSrc
    insertNatMap st.nodes sid nd1
    case nd1.op of
      OpField => rewriteHeapReadST curR sid nd1 sc1 dbm st
      OpTag => rewriteHeapReadST curR sid nd1 sc1 dbm st
      OpArrayIndex => rewriteHeapReadST curR sid nd1 sc1 dbm st
      OpGuard =>
        case nd1.instr of
          InstGuard kind _ _ => do
            Just check <- pure (guardCondition kind nd1.src) | Nothing => pure (Just sid, sc1)
            used <- testBitST st.keepBinding sid
            red <- ifST used (pure False) (checkGuardRedundantST pFuel st.nodes st.aliases check dbm)
            ifST red (do setAliasSt st sid (fst check); modifySTRef st.guardsRef S; pure (Nothing, sc1))
                     (do recordGuardFactsST sid check dbm; pure (Just sid, sc1))
          _ => pure (Just sid, sc1)
      OpExtCall => case strConcat nd1 of
        Just (id, name) => do
          flat1 <- flattenAndMergeStrsST st curR nd1.src
          case flat1 of
            []       => do cid <- allocConstSt st curR (CStr ""); setAliasSt st sid cid; modifySTRef st.foldedRef S; pure (Nothing, sc1)
            [single] => do setAliasSt st sid single; modifySTRef st.foldedRef S; pure (Nothing, sc1)
            _ => ifST (flat1 == nd1.src) (pure (Just sid, sc1))
                   (do insertNatMap st.nodes sid (mkStmtNode nd1.nodeId nd1.ty nd1.home flat1 (InstExtCall id name)).node
                       modifySTRef st.foldedRef S; pure (Just sid, sc1))
        Nothing => do
          mcv <- tryFoldExtCallST st nd1
          case mcv of
            Just cv => do _ <- foldToConstST st dbm curR sid cv; pure (Nothing, sc1)
            Nothing =>
              ifST (isPureExtNode nd1)
                (do (kept, _, sc2) <- cseOrKeepST curR nd1 False sc1 dbm st; pure (if kept then Just sid else Nothing, sc2))
                (pure (Just sid, if instInvalidatesHeapReads nd1.instr then barrierHeapReads sc1 else sc1))
      OpCon => do
        mEta <- checkConEtaST st nd1
        case mEta of
          Just base => do setAliasSt st sid base; modifySTRef st.foldedRef S; pure (Nothing, sc1)
          Nothing => do
            isRst <- testBitST st.keepBinding sid
            let sc2 = if isRst then sc1
                      else case nd1.instr of
                        InstCon sId cId hm => updateScopeLayer curR (\l => { cons := insertOptMap sid (MkConInfo sid sId cId (UOp.Op.holeMask hm) nd1.src) l.cons } l) sc1
                        _ => sc1
            pure (Just sid, sc2)
      _ => do
        forEachST (childRegionsOfNode nd1) $ \childR => do
          Just child <- lookupNatMap st.rgns childR | Nothing => pure ()
          let iso = isIsolatedKind child.kind
          withChildRegionZoneST iso dbm (\cDbm =>
            rewriteRegionST rgnFuel childR (if iso then [] else barrierHeapReads sc1) cDbm st)
        recordFactsSt st dbm sid
        pure (Just sid, if instInvalidatesHeapReads nd1.instr then barrierHeapReads sc1 else sc1)

  rewriteRegionTailST : Nat -> RegionId -> List SpineItem -> List SpineItem -> UOpId -> ScopeStack -> STDbm s -> RwST s -> ST s ()
  rewriteRegionTailST Z curR rev rest termId _ _ st = finalizeRgnST curR (reverseOnto rev rest) termId st
  rewriteRegionTailST (S fuel) curR rev (Execute u :: rest) termId sc dbm st = do
    (kept, next) <- rewriteStmtST fuel curR u sc dbm st
    rewriteRegionTailST (S fuel) curR (maybe rev (\v => Execute v :: rev) kept) rest termId next dbm st
  rewriteRegionTailST (S fuel) curR rev (Declare child :: rest) termId sc dbm st = do
    withDbmScope dbm (rewriteRegionST fuel child (barrierHeapReads sc) dbm st)
    rewriteRegionTailST (S fuel) curR (Declare child :: rev) rest termId sc dbm st
  rewriteRegionTailST (S rgnFuel) curR keptRev1 [] termId sc1 dbm st = do
    Just tn <- lookupNatMap st.nodes termId | Nothing => pure ()
    pFuel <- map S (readSTRef st.nextId)
    (rSrc, sc2) <- resolvePureListST pFuel sc1 dbm tn.src st
    let tn1 = withNodeSrc tn rSrc
    insertNatMap st.nodes termId tn1
    case (tn1.instr, tn1.src) of
      (InstSwitch arms defR, [scrut]) => do
        msn <- lookupNatMap st.nodes scrut
        case msn >>= switchConstKey of
          Just k => do
            let targetArm = dispatch k arms defR
            Just armRn <- lookupNatMap st.rgns targetArm | Nothing => finalizeRgnST curR keptRev1 termId st
            Right body <- pure (orderedSpine armRn) | Left _ => finalizeRgnST curR keptRev1 termId st
            ifST (not (null armRn.args)) (finalizeRgnST curR keptRev1 termId st) (do
              modifySTRef st.switchesRef S; rehomeArmIntoST targetArm curR st
              rewriteRegionTailST rgnFuel curR keptRev1 body armRn.term sc2 dbm st)
          Nothing => do
            finalizeRgnST curR keptRev1 termId st
            ty <- lookupValueTyST st.nodes st.args scrut
            let scrutIsBool = ty == Just TBool
            forEachST (switchEntries arms defR) (\(armR, fact) => do
              pF <- map S (readSTRef st.nextId)
              withSwitchEntryST pF st.nodes st.aliases dbm scrut scrutIsBool fact (rewriteRegionST rgnFuel armR sc2 dbm st))
      _ => finalizeRgnST curR keptRev1 termId st

  rewriteRegionST : Nat -> RegionId -> ScopeStack -> STDbm s -> RwST s -> ST s ()
  rewriteRegionST Z _ _ _ _ = pure ()
  rewriteRegionST (S rgnFuel) curR sc dbm st = do
    Just rn <- lookupNatMap st.rgns curR | Nothing => pure ()
    Right body <- pure (orderedSpine rn) | Left _ => pure ()
    rewriteRegionTailST (S rgnFuel) curR [] body rn.term (pushScopeLayer curR (isIsolatedKind rn.kind) sc) dbm st

-- Public entry points

rewriteFnWithPermissions : HwTarget -> TypeEnv -> CallPermissions -> FnGraph -> (FnGraph, RewriteStats)
rewriteFnWithPermissions hw tenv permit fg =
  let nCap = definitionCapacity fg
      rCap = regionCapacity fg
      (fg1, stRaw) = runST (\s => do
        nodes <- newSTNatMap {s} nCap; rgns <- newSTNatMap rCap; aliases <- newSTNatMap nCap; pDone <- newSTNatMap nCap
        keep <- newSTBitSet nCap; nextRef <- newSTRef nCap
        fRef <- newSTRef (the Nat 0); cRef <- newSTRef (the Nat 0); gRef <- newSTRef (the Nat 0); sRef <- newSTRef (the Nat 0)
        forEachST fg.nodes (\nd => do
          insertNatMap nodes nd.nodeId nd
          -- A reset observes constructor identity. Rust slices observe the
          -- checked binder of their extent, not just its integer value.
          case (nd.instr, nd.src) of
            (InstReset _, x :: _) => setBitST keep x
            (InstExtCall sid _, us) => whenST (sid == rustImportId) (forEachST us (setBitST keep))
            _ => pure ())
        forEachST fg.regions (\rn => insertNatMap rgns rn.rgnId rn)
        args <- argumentTableST nCap fg.regions
        let st = MkRwST hw tenv nodes args rgns rCap nextRef aliases keep pDone fRef cRef gRef sRef
        dbm <- newSTDbm
        rewriteRegionST (S (S (length fg.regions))) fg.root [] dbm st
        rawNodes <- valuesNatMap nodes
        nodes' <- mapListST (\nd => do ss <- remapSrcM (resolveSt st) nd.src; pure (withNodeSrc nd ss)) rawNodes
        rgns' <- valuesNatMap rgns
        fC <- readSTRef fRef; cC <- readSTRef cRef; gC <- readSTRef gRef; sC <- readSTRef sRef
        pure (withGraphBody nodes' rgns' fg, MkRewriteStats fC cC gC sC 0))
      (fg2, dcedCnt) = dceAndCompactFn permit fg1
  in (sinkConToUses fg2, { dced := dcedCnt } stRaw)

public export
moduleTypeEnv : UIRModule -> TypeEnv
moduleTypeEnv m = MkTypeEnv (map (\(sid, cs) => MkSumMeta sid cs False) m.sums)

||| A function is traversed once with immutable callee permissions.
export
rewriteModuleWithStats : HwTarget -> UIRModule -> (UIRModule, RewriteStats)
rewriteModuleWithStats hw m =
  let tenv = moduleTypeEnv m; permit = callPermissions m.fns
      (fnsRev, st) = foldl (\(acc, s), fg =>
        let (f1, s1) = rewriteFnWithPermissions hw tenv permit fg
        in (f1 :: acc, addRewriteStats s s1)) ([], zeroRewriteStats) m.fns
  in ({ fns := reverse fnsRev } m, st)
