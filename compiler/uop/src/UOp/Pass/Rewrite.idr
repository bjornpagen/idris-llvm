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
import Data.SortedMap
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import UOp.Wire
import UOp.Op
import UOp.Typed
import UOp.Types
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
  tenv : TypeEnv; nodes : STNatMap s UOpNode; rgns : STNatMap s RegionNode
  rgnCap : Nat; nextId : STRef s UOpId; aliases : STNatMap s UOpId
  resetTargets : STBitSet s; pureDone : STNatMap s ()
  foldedRef, csedRef, guardsRef, switchesRef : STRef s Nat

mapListST : (a -> ST s b) -> List a -> ST s (List b)
mapListST _ [] = pure []
mapListST f xs = do
  acc <- newSTRef (the (List b) [])
  forEachST xs (\x => do y <- f x; modifySTRef acc (y ::))
  map reverse (readSTRef acc)

resolveSt : RwST s -> UOpId -> ST s UOpId
resolveSt st u = do n <- readSTRef st.nextId; resolveAliasST (S n) st.aliases u

setAliasSt : RwST s -> UOpId -> UOpId -> ST s ()
setAliasSt st from to = whenST (from /= to) (insertNatMap st.aliases from to)

allocConstSt : RwST s -> RegionId -> Ty -> ConstVal -> ST s UOpId
allocConstSt st home ty cv = do
  cid <- readSTRef st.nextId; writeSTRef st.nextId (S cid)
  insertNatMap st.nodes cid (MkUOpNode cid OpConst 0 ty home [] (ArgConst cv))
  pure cid

recordFactsSt : RwST s -> STDbm s -> UOpId -> ST s ()
recordFactsSt st dbm u = do pF <- map S (readSTRef st.nextId); recordScalarFactsST pF st.nodes st.aliases u dbm

foldToAliasST : RwST s -> STDbm s -> UOpId -> UOpId -> ST s UOpId
foldToAliasST st dbm u targetRaw = do
  target <- resolveSt st targetRaw
  setAliasSt st u target; insertNatMap st.pureDone u (); modifySTRef st.foldedRef S
  recordFactsSt st dbm target; pure target

foldToConstST : RwST s -> STDbm s -> RegionId -> UOpId -> Ty -> ConstVal -> ST s UOpId
foldToConstST st dbm home u ty cv = do
  cid <- allocConstSt st home ty cv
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

isPureExtNode : UOpNode -> Bool
isPureExtNode nd =
  case (nd.op, nd.arg) of
    (OpExtCall, ArgExtSym sid nm) => maybe False (extCanHashCons . builtinExtSym) (resolveBuiltinSym sid nm)
    _ => False

collectConstValsST : RwST s -> List UOpId -> ST s (Maybe (List ConstVal))
collectConstValsST _ [] = pure (Just [])
collectConstValsST st (u :: us) = do
  Just (MkUOpNode _ OpConst _ _ _ _ (ArgConst cv)) <- lookupNatMap st.nodes u | _ => pure Nothing
  map (map (cv ::)) (collectConstValsST st us)

tryFoldExtCallST : RwST s -> UOpNode -> ST s (Maybe ConstVal)
tryFoldExtCallST st nd =
  case nd.arg of
    ArgExtSym extId extNm =>
      case resolveBuiltinSym extId extNm of
        Nothing => pure Nothing
        Just bs => map (>>= foldBuiltinExtCallWithTy bs nd.ty) (collectConstValsST st nd.src)
    _ => pure Nothing

assocGet : List (UOpId, a) -> UOpId -> Maybe a
assocGet [] _ = Nothing
assocGet ((k, v) :: rest) u = if k == u then Just v else assocGet rest u

simplifyPureST : RwST s -> ScopeStack -> UOpNode -> ST s SimplifyOutcome
simplifyPureST st sc nd = do
  let needSub = nd.op == OpCast || nd.op == OpWhere || (nd.op == OpAlu && case nd.src of [_] => True; _ => False)
      needSubNode = nd.op == OpCast
  locN <- newSTRef (the (List (UOpId, UOpNode)) []); locA <- newSTRef (the (List (UOpId, UOpId)) [])
  forEachST nd.src (\sId => do
    msn <- lookupNatMap st.nodes sId
    whenJustST msn (\sn => do
      modifySTRef locN ((sId, sn) ::)
      whenST needSub (forEachST sn.src (\t => do
        rt <- resolveSt st t; modifySTRef locA ((t, rt) ::)
        whenST needSubNode (do mrn <- lookupNatMap st.nodes rt; whenJustST mrn (\rn => modifySTRef locN ((rt, rn) ::)))))))
  ns <- readSTRef locN; als <- readSTRef locA
  pure (trySimplifyPureWith (assocGet ns) (\u => fromMaybe u (assocGet als u)) sc nd)

-- Unified CSE lookup/insertion + pure DAG resolution

cseOrKeepST : RegionId -> UOpNode -> Bool -> ScopeStack -> STDbm s -> RwST s -> ST s (Bool, UOpId, ScopeStack)
cseOrKeepST layerR nd doFacts sc dbm st =
  let u = nd.nodeId
      keepSelf : ScopeStack -> ST s (Bool, UOpId, ScopeStack)
      keepSelf sc' = do whenST doFacts (recordFactsSt st dbm u); insertNatMap st.pureDone u (); pure (True, u, sc')
  in ifST (nd.flags /= 0) (keepSelf sc)
       (case lookupCse (dominatingScopesFor layerR sc) nd.op nd.ty nd.src nd.arg of
          Just hit =>
            ifST (hit == u) (keepSelf sc) (do
              setAliasSt st u hit; insertNatMap st.pureDone u (); modifySTRef st.csedRef S; pure (False, hit, sc))
          Nothing =>
            keepSelf (updateScopeLayer layerR (insertCseLayer (MkCseEntry nd.op nd.ty nd.src nd.arg u)) sc))

mutual
  resolvePureST : Nat -> ScopeStack -> STDbm s -> UOpId -> RwST s -> ST s (UOpId, ScopeStack)
  resolvePureST Z sc _ u st = do ru <- resolveSt st u; pure (ru, sc)
  resolvePureST (S fuel) sc dbm rawU st = do
    u <- resolveSt st rawU
    done <- containsNatMap st.pureDone u
    ifST done
      (do ms <- lookupVarDbm dbm u; whenST (isNothing ms) (recordFactsSt st dbm u); pure (u, sc))
      (do Just nd <- lookupNatMap st.nodes u | Nothing => pure (u, sc)
          ifST (opRole nd.op /= RolePure && not (isPureExtNode nd)) (pure (u, sc)) (do
            (rSrc, sc1) <- resolvePureListST fuel sc dbm nd.src st
            let nd1 = { src := rSrc } nd; domSc = dominatingScopesFor nd1.home sc1
            insertNatMap st.nodes u nd1
            simp <- ifST (isPureExtNode nd1)
                      (map (maybe SimpNone (SimpConst nd1.ty)) (tryFoldExtCallST st nd1))
                      (simplifyPureST st domSc nd1)
            case simp of
              SimpAlias targetRaw => do target <- foldToAliasST st dbm u targetRaw; pure (target, sc1)
              SimpConst ty cv     => do cid <- foldToConstST st dbm nd1.home u ty cv; pure (cid, sc1)
              SimpRewriteNode newOp newSrc newArg => do
                (rSrc2, sc2) <- resolvePureListST fuel sc1 dbm newSrc st
                let nd2 = { op := newOp, src := rSrc2, arg := newArg } nd1
                insertNatMap st.nodes u nd2; insertNatMap st.pureDone u (); modifySTRef st.foldedRef S
                recordFactsSt st dbm u
                let sc3 = if nd2.flags == 0
                            then updateScopeLayer nd2.home (insertCseLayer (MkCseEntry nd2.op nd2.ty nd2.src nd2.arg u)) sc2
                            else sc2
                pure (u, sc3)
              SimpNone => do (_, resId, sc2) <- cseOrKeepST nd1.home nd1 True sc1 dbm st; pure (resId, sc2)))

  resolvePureListST : Nat -> ScopeStack -> STDbm s -> List UOpId -> RwST s -> ST s (List UOpId, ScopeStack)
  resolvePureListST _ sc _ [] _ = pure ([], sc)
  resolvePureListST fuel sc dbm (u :: us) st = do
    (u1, sc1) <- resolvePureST fuel sc dbm u st; (us1, sc2) <- resolvePureListST fuel sc1 dbm us st
    pure (u1 :: us1, sc2)

-- `SymStrConcat` flattening, constructor eta, and switch folding helpers

isStrConcatNode : UOpNode -> Bool
isStrConcatNode nd =
  nd.op == OpExtCall && case nd.arg of
    ArgExtSym sid nm => resolveBuiltinSym sid nm == Just SymStrConcat
    _                => False

flattenAndMergeStrsST : RwST s -> RegionId -> List UOpId -> ST s (List UOpId)
flattenAndMergeStrsST st home us = do
  flat <- newSTVec (length us)
  forEachST us (\u => do
    mnd <- lookupNatMap st.nodes u
    case mnd of
      Just (MkUOpNode _ OpConst _ _ _ _ (ArgConst (CStr ""))) => pure ()
      Just nd =>
        ifST (isStrConcatNode nd)
          (forEachST nd.src (\x => do _ <- pushSTVec flat x; pure ()))
          (do _ <- pushSTVec flat u; pure ())
      Nothing => do _ <- pushSTVec flat u; pure ())
  fList <- toListSTVec flat; out <- newSTVec (length fList)
  accRef <- newSTRef (the (Maybe (UOpId, String)) Nothing)
  forEachST fList (\u => do
    mnd <- lookupNatMap st.nodes u
    case mnd of
      Just (MkUOpNode _ OpConst _ _ _ _ (ArgConst (CStr s))) => do
        cur <- readSTRef accRef
        case cur of
          Nothing => writeSTRef accRef (Just (u, s))
          Just (_, sPrev) => do cid <- allocConstSt st home TStr (CStr (sPrev ++ s)); writeSTRef accRef (Just (cid, sPrev ++ s))
      _ => do
        cur <- readSTRef accRef; whenJustST cur (\(uid, _) => do _ <- pushSTVec out uid; writeSTRef accRef Nothing)
        _ <- pushSTVec out u; pure ())
  cur <- readSTRef accRef; whenJustST cur (\(uid, _) => do _ <- pushSTVec out uid; pure ())
  toListSTVec out

checkConEtaST : RwST s -> UOpNode -> ST s (Maybe UOpId)
checkConEtaST st nd = do
  let ArgCon sid cid 0 = nd.arg | _ => pure Nothing
  isRst <- testBitST st.resetTargets nd.nodeId
  ifST (nd.flags /= 0 || isRst) (pure Nothing) (do
    let Just fs = lookupCtorFields st.tenv sid cid | Nothing => pure Nothing
    ifST (null fs || length nd.src /= length fs) (pure Nothing) (do
      Just base <- matchFields sid cid 0 Nothing nd.src | Nothing => pure Nothing
      Just bnd <- lookupNatMap st.nodes base | Nothing => pure Nothing
      let holed = case (bnd.op, bnd.arg) of (OpCon, ArgCon _ _ bm) => bm /= 0; _ => False
      pure (if bnd.ty == nd.ty && not holed then Just base else Nothing)))
  where
    matchFields : Nat -> Nat -> Nat -> Maybe UOpId -> List UOpId -> ST s (Maybe UOpId)
    matchFields _ _ _ base [] = pure base
    matchFields sid cid idx base (f :: fs) = do
      rf <- resolveSt st f
      Just (MkUOpNode _ OpField _ _ _ [cellRaw] (ArgField fsid fcid fidx)) <- lookupNatMap st.nodes rf | _ => pure Nothing
      ifST (fsid /= sid || fcid /= cid || fidx /= idx) (pure Nothing) (do
        cell <- resolveSt st cellRaw
        case base of
          Nothing => do rC <- testBitST st.resetTargets cell
                        ifST rC (pure Nothing) (matchFields sid cid (S idx) (Just cell) fs)
          Just b  => ifST (b == cell) (matchFields sid cid (S idx) (Just b) fs) (pure Nothing))

switchConstKeyST : RwST s -> UOpId -> ST s (Maybe Integer)
switchConstKeyST st u = do
  mnd <- lookupNatMap st.nodes u
  pure (case mnd of
    Just (MkUOpNode _ OpConst _ _ _ _ (ArgConst (CBits w s raw))) => Just (interpBits w s raw)
    Just (MkUOpNode _ OpConst _ _ _ _ (ArgConst (CBool b)))       => Just (if b then 1 else 0)
    Just (MkUOpNode _ OpConst _ _ _ _ (ArgConst (CChar c)))       => Just (cast (ord c))
    _ => Nothing)

lookupSwitchTarget : Integer -> List (Integer, RegionId) -> RegionId -> RegionId
lookupSwitchTarget _ [] defR = defR
lookupSwitchTarget k ((ak, ar) :: rest) defR = if k == ak then ar else lookupSwitchTarget k rest defR

rehomeArmIntoST : RegionId -> RegionId -> RwST s -> ST s ()
rehomeArmIntoST armR curR st = do
  nLim <- readSTRef st.nextId
  forRangeST 0 nLim (\uid => do
    mnd <- lookupNatMap st.nodes uid; whenJustST mnd (\nd => whenST (nd.home == armR) (insertNatMap st.nodes uid ({ home := curR } nd))))
  forRangeST 0 st.rgnCap (\rid => do
    mrn <- lookupNatMap st.rgns rid; whenJustST mrn (\rn => whenST (rn.parent == Just armR) (insertNatMap st.rgns rid ({ parent := Just curR } rn))))

stmtChildRegions : UOpNode -> List (RegionId, Bool)
stmtChildRegions nd =
  case (nd.op, nd.arg) of
    (OpJoin, ArgRegion r) => [(r, False)]; (OpLoop, ArgRegion r) => [(r, False)]
    (OpLambda, ArgLambda _ r) => [(r, True)]; (OpMemoDelay, ArgMemoDelay _ r) => [(r, True)]
    (OpArrayBuild, ArgArrayBuild _ r) => [(r, False)]; (OpRange, ArgRange _ r) => [(r, False)]
    (OpReduce, ArgReduce _ r) => [(r, False)]; (OpArrayUpdate, ArgArrayUpdate r) => [(r, True)]
    _ => []

finalizeRgnST : RegionId -> List UOpId -> UOpId -> RwST s -> ST s ()
finalizeRgnST rid kRev tId st = do
  mrn <- lookupNatMap st.rgns rid
  whenJustST mrn (\rn => insertNatMap st.rgns rid ({ stmts := reverse kRev, term := tId } rn))

-- Scoped forward region walk with O(1) `STDbm` scope rollback

mutual
  rewriteHeapReadST : RegionId -> UOpId -> UOpNode -> ScopeStack -> STDbm s -> RwST s -> ST s (Maybe UOpId, ScopeStack)
  rewriteHeapReadST curR sid nd sc dbm st = do
    simp <- simplifyPureST st sc nd
    case simp of
      SimpAlias targetRaw => do _ <- foldToAliasST st dbm sid targetRaw; pure (Nothing, sc)
      SimpConst ty cv     => do _ <- foldToConstST st dbm curR sid ty cv; pure (Nothing, sc)
      _ => do (kept, _, sc1) <- cseOrKeepST curR nd True sc dbm st; pure (if kept then Just sid else Nothing, sc1)

  rewriteStmtST : Nat -> RegionId -> UOpId -> ScopeStack -> STDbm s -> RwST s -> ST s (Maybe UOpId, ScopeStack)
  rewriteStmtST rgnFuel curR sid sc dbm st = do
    Just nd <- lookupNatMap st.nodes sid | Nothing => pure (Nothing, sc)
    pFuel <- map S (readSTRef st.nextId)
    (rSrc, sc1) <- resolvePureListST pFuel sc dbm nd.src st
    let nd1 = { src := rSrc } nd
    insertNatMap st.nodes sid nd1
    case nd1.op of
      OpField => rewriteHeapReadST curR sid nd1 sc1 dbm st
      OpTag => rewriteHeapReadST curR sid nd1 sc1 dbm st
      OpArrayIndex => rewriteHeapReadST curR sid nd1 sc1 dbm st
      OpGuard =>
        case (nd1.arg, nd1.src) of
          (ArgGuard _ _ _, v :: _) => do
            red <- checkGuardRedundantST pFuel st.nodes st.aliases nd1 dbm
            ifST red (do setAliasSt st sid v; modifySTRef st.guardsRef S; pure (Nothing, sc1))
                     (do recordGuardFactsST nd1 dbm; pure (Just sid, sc1))
          _ => pure (Just sid, sc1)
      OpExtCall =>
        ifST (isStrConcatNode nd1) (do
          flat1 <- flattenAndMergeStrsST st curR nd1.src
          case flat1 of
            []       => do cid <- allocConstSt st curR TStr (CStr ""); setAliasSt st sid cid; modifySTRef st.foldedRef S; pure (Nothing, sc1)
            [single] => do setAliasSt st sid single; modifySTRef st.foldedRef S; pure (Nothing, sc1)
            _ => ifST (flat1 == nd1.src) (pure (Just sid, sc1))
                   (do insertNatMap st.nodes sid ({ src := flat1 } nd1); modifySTRef st.foldedRef S; pure (Just sid, sc1))) (do
          mcv <- tryFoldExtCallST st nd1
          case mcv of
            Just cv => do _ <- foldToConstST st dbm curR sid nd1.ty cv; pure (Nothing, sc1)
            Nothing =>
              ifST (isPureExtNode nd1 && nd1.flags == 0)
                (do (kept, _, sc2) <- cseOrKeepST curR nd1 False sc1 dbm st; pure (if kept then Just sid else Nothing, sc2))
                (pure (Just sid, if nodeIsMemoryBarrier nd1 then barrierHeapReads sc1 else sc1)))
      OpCon => do
        mEta <- checkConEtaST st nd1
        case mEta of
          Just base => do setAliasSt st sid base; modifySTRef st.foldedRef S; pure (Nothing, sc1)
          Nothing => do
            isRst <- testBitST st.resetTargets sid
            let sc2 = if isRst then sc1
                      else case nd1.arg of
                        ArgCon sId cId hm => updateScopeLayer curR (\l => { cons := insertOptMap sid (MkConInfo sid sId cId hm nd1.src) l.cons } l) sc1
                        _ => sc1
            pure (Just sid, sc2)
      _ => do
        forEachST (stmtChildRegions nd1) (\(childR, isIso) =>
          withChildRegionZoneST isIso dbm (\cDbm =>
            rewriteRegionST rgnFuel childR (if isIso then [] else barrierHeapReads sc1) cDbm st))
        recordFactsSt st dbm sid
        pure (Just sid, if nodeIsMemoryBarrier nd1 then barrierHeapReads sc1 else sc1)

  rewriteStmtListST : Nat -> RegionId -> List UOpId -> ScopeStack -> STDbm s -> RwST s -> ST s (List UOpId, ScopeStack)
  rewriteStmtListST _ _ [] sc _ _ = pure ([], sc)
  rewriteStmtListST rgnFuel curR (s :: ss) sc dbm st = do
    (kept, sc1) <- rewriteStmtST rgnFuel curR s sc dbm st
    (rest, sc2) <- rewriteStmtListST rgnFuel curR ss sc1 dbm st
    pure (maybe rest (:: rest) kept, sc2)

  rewriteRegionTailST : Nat -> RegionId -> List UOpId -> List UOpId -> UOpId -> ScopeStack -> STDbm s -> RwST s -> ST s ()
  rewriteRegionTailST Z curR keptRev _ termId _ _ st = finalizeRgnST curR keptRev termId st
  rewriteRegionTailST (S rgnFuel) curR keptRev pendingStmts termId sc dbm st = do
    (newKept, sc1) <- rewriteStmtListST rgnFuel curR pendingStmts sc dbm st
    let keptRev1 = reverse newKept ++ keptRev
    Just tn <- lookupNatMap st.nodes termId | Nothing => pure ()
    pFuel <- map S (readSTRef st.nextId)
    (rSrc, sc2) <- resolvePureListST pFuel sc1 dbm tn.src st
    let tn1 = { src := rSrc } tn
    insertNatMap st.nodes termId tn1
    case (tn1.op, tn1.arg, tn1.src) of
      (OpSwitch, ArgSwitch arms defR, [scrut]) => do
        mk <- switchConstKeyST st scrut
        case mk of
          Just k => do
            let targetArm = lookupSwitchTarget k arms defR
            Just armRn <- lookupNatMap st.rgns targetArm | Nothing => finalizeRgnST curR keptRev1 termId st
            ifST (not (null armRn.params)) (finalizeRgnST curR keptRev1 termId st) (do
              modifySTRef st.switchesRef S; rehomeArmIntoST targetArm curR st
              rewriteRegionTailST rgnFuel curR keptRev1 armRn.stmts armRn.term sc2 dbm st)
          Nothing => do
            finalizeRgnST curR keptRev1 termId st
            msn <- lookupNatMap st.nodes scrut
            let scrutIsBool = case msn of Just sn => sn.ty == TBool; Nothing => False
            pF <- map S (readSTRef st.nextId)
            forEachST arms (\(key, armR) =>
              withSwitchArmZoneST pF st.nodes st.aliases dbm scrut scrutIsBool key (rewriteRegionST rgnFuel armR sc2 dbm st))
            pF2 <- map S (readSTRef st.nextId)
            withSwitchDefaultZoneST pF2 st.nodes st.aliases dbm scrut scrutIsBool arms (rewriteRegionST rgnFuel defR sc2 dbm st)
      (OpWait, ArgWait resR canR, _) => do
        finalizeRgnST curR keptRev1 termId st
        let scB = barrierHeapReads sc2
        withDbmScope dbm (rewriteRegionST rgnFuel resR scB dbm st)
        withDbmScope dbm (rewriteRegionST rgnFuel canR scB dbm st)
      _ => finalizeRgnST curR keptRev1 termId st

  rewriteRegionST : Nat -> RegionId -> ScopeStack -> STDbm s -> RwST s -> ST s ()
  rewriteRegionST Z _ _ _ _ = pure ()
  rewriteRegionST (S rgnFuel) curR sc dbm st = do
    Just rn <- lookupNatMap st.rgns curR | Nothing => pure ()
    rewriteRegionTailST (S rgnFuel) curR [] rn.stmts rn.term (pushScopeLayer curR (isIsolatedRgnKind rn.kind) sc) dbm st

-- Public entry points

public export
rewriteFnWithEffects : TypeEnv -> (String -> Effects) -> (String -> Bool) -> FnGraph -> (FnGraph, RewriteStats)
rewriteFnWithEffects tenv fnEff fnWrites fg =
  let nCap = foldl (\m, n => max m (S n.nodeId)) 0 fg.nodes
      rCap = foldl (\m, r => max m (S r.rgnId)) (S fg.root) fg.regions
      (fg1, stRaw) = runST (\s => do
        nodes <- newSTNatMap {s} nCap; rgns <- newSTNatMap rCap; aliases <- newSTNatMap nCap; pDone <- newSTNatMap nCap
        rsts <- newSTBitSet nCap; nextRef <- newSTRef nCap
        fRef <- newSTRef (the Nat 0); cRef <- newSTRef (the Nat 0); gRef <- newSTRef (the Nat 0); sRef <- newSTRef (the Nat 0)
        forEachST fg.nodes (\nd => do
          insertNatMap nodes nd.nodeId nd
          case (nd.op, nd.src) of (OpReset, x :: _) => setBitST rsts x; _ => pure ())
        forEachST fg.regions (\rn => insertNatMap rgns rn.rgnId rn)
        let st = MkRwST tenv nodes rgns rCap nextRef aliases rsts pDone fRef cRef gRef sRef
        dbm <- newSTDbm
        rewriteRegionST (S (S (length fg.regions))) fg.root [] dbm st
        rawNodes <- valuesNatMap nodes
        nodes' <- mapListST (\nd => do ss <- mapListST (resolveSt st) nd.src; pure ({ src := ss } nd)) rawNodes
        rgns' <- valuesNatMap rgns
        fC <- readSTRef fRef; cC <- readSTRef cRef; gC <- readSTRef gRef; sC <- readSTRef sRef
        pure (MkFnGraph fg.fnName fg.params fg.retTy fg.root nodes' rgns', MkRewriteStats fC cC gC sC 0))
      (fg2, dcedCnt) = dceAndCompactFn tenv fnEff fnWrites fg1
  in (sinkConToUses fg2, { dced := dcedCnt } stRaw)

public export
rewriteFn : TypeEnv -> FnGraph -> (FnGraph, RewriteStats)
rewriteFn tenv fg =
  let effMap = computeFnEffectsMap tenv [fg]; wrMap = computeFnWritesMemMap [fg]
  in rewriteFnWithEffects tenv (\nm => fromMaybe pureEff (lookup nm effMap)) (\nm => fromMaybe True (lookup nm wrMap)) fg

public export
moduleTypeEnv : UIRModule -> TypeEnv
moduleTypeEnv m = MkTypeEnv (map (\(sid, cs) => MkSumMeta sid cs False) m.sums) []

public export
rewriteModuleWithStats : UIRModule -> (UIRModule, RewriteStats)
rewriteModuleWithStats m =
  let tenv = moduleTypeEnv m; effMap = computeFnEffectsMap tenv m.fns; wrMap = computeFnWritesMemMap m.fns
      fnEff = \nm => fromMaybe pureEff (lookup nm effMap); fnWr = \nm => fromMaybe True (lookup nm wrMap)
      (fnsRev, st) = foldl (\(acc, s), fg => let (f1, s1) = rewriteFnWithEffects tenv fnEff fnWr fg in (f1 :: acc, addRewriteStats s s1)) ([], zeroRewriteStats) m.fns
  in ({ fns := reverse fnsRev } m, st)

public export
rewriteModule : UIRModule -> UIRModule
rewriteModule m = Builtin.fst (rewriteModuleWithStats m)
