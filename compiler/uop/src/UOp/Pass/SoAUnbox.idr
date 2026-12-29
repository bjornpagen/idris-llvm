-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Split non-escaping arrays of flat products into scalar columns before fusion.
||| R1: cloning/peeling fails closed (`Nothing`) on bound exhaustion; never
||| returns an out-of-scope source id.
module UOp.Pass.SoAUnbox

import Control.WellFounded
import Data.Nat
import Data.Bits
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Pass.Body
import UOp.Pass.Inline.Util
import UOp.Pass.Inline.Graph
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.TargetProofs
import public UOp.Pass.SoAUnbox.Types
import UOp.Pass.SoAUnbox.Plan

%hide Prelude.(>>)
%default total

record RwST (0 s : Type) where
  constructor MkRwST
  nextNode : STRef s (Bound Definitions); nextRgn : STRef s (Bound Regions)
  newNodes : STVec s UOpNode; newRgns : STVec s RegionNode
  stmtRepls : STMap UOpId s (List UOpId); substMap : STMap UOpId s UOpId
  deadNodes : STSet UOpId s; deadRgns : STSet RegionId s; peeledCons : STVec s UOpId

initRwST : STGraphIndex s -> ST s (RwST s)
initRwST gi = pure (MkRwST !(newSTRef gi.nodeCap) !(newSTRef gi.rgnCap) !(newSTVec 32) !(newSTVec 8)
  !(newSTNatMap gi.nodeCap) !(newSTNatMap gi.nodeCap) !(newSTBitSet gi.nodeCap) !(newSTBitSet gi.rgnCap) !(newSTVec 8))

pushRw : RwST s -> CheckedNode role -> ST s UOpId
pushRw rw cn = ignore (pushSTVec rw.newNodes cn.node) >> pure cn.node.nodeId

rwPure : RwST s -> (ty : Ty) -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
         {auto 0 ok : opRole (instructionOp ins) = RolePure} -> {auto 0 arity : Fits ins xs} -> {auto 0 result : Concludes ins ty} -> ST s UOpId
rwPure rw ty home srcs ins {ok} = allotST rw.nextNode >>= \nid => pushRw rw (mkPureNode nid ty home srcs ins {ok})

rwStmt : RwST s -> (ty : Ty) -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
         {auto 0 ok : opRole (instructionOp ins) = RoleStmt} -> {auto 0 arity : Fits ins xs} -> {auto 0 result : Concludes ins ty} -> ST s UOpId
rwStmt rw ty home srcs ins {ok} = allotST rw.nextNode >>= \nid => pushRw rw (mkStmtNode nid ty home srcs ins {ok})

rwTerm : RwST s -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
         {auto 0 ok : opRole (instructionOp ins) = RoleTerm} -> {auto 0 arity : Fits ins xs} -> ST s UOpId
rwTerm rw home srcs ins {ok} = allotST rw.nextNode >>= \nid => pushRw rw (mkTermNode nid home srcs ins {ok})

emitStepChainST : RegionId -> UOpId -> List (Nat, Nat, Ty) -> STVec s UOpId -> RwST s -> ST s UOpId
emitStepChainST _ curId [] _ _ = pure curId
emitStepChainST home curId ((sid, fidx, resTy) :: rest) extraFields rw = do
  fId <- rwStmt rw resTy home [curId] (InstField sid 0 fidx)
  ignore (pushSTVec extraFields fId)
  emitStepChainST home fId rest extraFields rw

emitDepOps : RwST s -> STMap UOpId s UOpId -> RegionId -> DepOps s UOpId
emitDepOps rw cmap newR = MkDepOps
  (\u => map Just (lookupNatMapOr cmap u u))
  (\_, cid => map Just (rwPure rw (TInt W32 Unsigned) newR [] (InstConst (CBits W32 Unsigned (cast cid)))))
  (\nd, (Mapped newSrcs same) => do
    newId <- allotST rw.nextNode
    ignore (pushSTVec rw.newNodes (relabelNode newId newR nd (Remapped newSrcs same)))
    pure (Just newId))

bindColumnsST : STMap UOpId s (Slots UOpId) -> RwST s -> UOpId -> List UOpId -> ST s ()
bindColumnsST rows rw u ids = insertNatMap rows u (slotsOf ids) >> insertNatMap rw.stmtRepls u ids >> setBitST rw.deadNodes u

emitColumnsST : STGraphIndex s -> SoAPlan -> STMap UOpId s (Slots UOpId) -> RwST s -> ST s (Maybe (List UOpId))
emitColumnsST gi plan rows rw = case plan.arrKind of
  AKBuild rank layout body exts exact resultId _ => do
    let cols = plan.product.columns
    colIds <- mapStrictST (\c => do
      colR <- allotST rw.nextRgn
      cmap <- newSTNatMap gi.nodeCap
      cVis <- newSTBitSet gi.nodeCap
      args <- mapListST (traverseBlockArg (\u => allotST rw.nextNode >>= \fr => insertNatMap cmap u fr >> pure fr)) body.args
      bodyStart <- readSTRef rw.nextNode
      extraFields <- newSTVec 8
      let projOps : ProjOps s UOpId
          projOps = MkProjOps
            (\v => map Just (lookupNatMapOr cmap v v))
            (\lTy, c', t', e' => map Just (rwPure rw lTy colR [c', t', e'] InstWhere))
            (\b', steps => map Just (emitStepChainST colR b' steps extraFields rw))
            (\_, r => pure (Just r))
      Just [leafId] <- emitProjColsST gi (BodyScope body.rgnId) resultId plan.product [c] cmap cVis (emitDepOps rw cmap colR) projOps
        | _ => pure Nothing
      seen <- newSTBitSet !(readSTRef rw.nextNode)
      bStmts <- newSTVec (length body.stmts)
      forEachST body.stmts (\s => whenJustST !(lookupNatMap cmap s) (\m =>
        whenST (not (within bodyStart m)) (unlessST !(testBitST seen m) (setBitST seen m >> ignore (pushSTVec bStmts m)))))
      termId <- rwTerm rw colR [leafId] InstReturn
      ignore (pushSTVec rw.newRgns (MkRegionNode colR (Just plan.homeRgn) RgnArrayBody args [] (!(toListSTVec bStmts) ++ !(toListSTVec extraFields)) termId))
      map Just (rwStmt rw (columnTy layout c.scalarTy) plan.homeRgn exts (InstArrayBuild rank colR) {arity = exact})) cols
    case colIds of
      Nothing => pure Nothing
      Just cids => do
        forEachST !(lookupNatMapOr gi.rgnNodesMap body.rgnId []) (\bn => setBitST rw.deadNodes bn.nodeId)
        setBitST rw.deadRgns body.rgnId
        bindColumnsST rows rw plan.rootId cids
        okViews <- allListST (\vi => do
          parentCols <- lookupNatMapOr rw.stmtRepls vi.parentArr []
          case zipExact cols parentCols of
            Nothing => pure False
            Just pairs => do
              ids <- mapListST (\(c, p) => rwStmt rw (TArray vi.outRank c.scalarTy) vi.home (p :: vi.tailSrcs) (InstArrayView vi.outRank) {arity = vi.exact}) pairs
              bindColumnsST rows rw vi.viewId ids
              pure True) plan.views
        if okViews then pure (Just cids) else pure Nothing

rewriteAllReadsST : List SoAColumn -> STMap UOpId s (Slots UOpId) -> List ElemReadInfo -> RwST s -> ST s (Maybe Nat)
rewriteAllReadsST cols rows rs rw = do
  let meta = slotsOf cols
  readMap <- newSTNatMap (length cols)
  okRef <- newSTRef True
  cnt <- foldListST (\count, ri => do
    row <- lookupNatMap rows ri.arrOrViewId
    rev <- foldListST (\acc, lp => do
      False <- containsNatMap readMap lp.colIdx | True => pure acc
      Just cArr <- pure (row >>= slotAt lp.colIdx) | Nothing => writeSTRef okRef False >> pure acc
      Just cMeta <- pure (slotAt lp.colIdx meta) | Nothing => writeSTRef okRef False >> pure acc
      rid <- ifST ri.isLoad (rwStmt rw cMeta.scalarTy ri.home (cArr :: ri.idxSrcs) InstLoad {result = Refl})
                            (rwStmt rw cMeta.scalarTy ri.home (cArr :: ri.idxSrcs) InstArrayIndex {result = Refl})
      insertNatMap readMap lp.colIdx rid; pure (rid :: acc)) [] ri.leaves
    insertNatMap rw.stmtRepls ri.readId (reverse rev)
    forEachST ri.leaves (\lp => do
      nr <- lookupNatMapOr readMap lp.colIdx lp.projNodeId
      insertNatMap rw.substMap lp.projNodeId nr; insertNatMap rw.stmtRepls lp.projNodeId []; setBitST rw.deadNodes lp.projNodeId)
    forEachST ri.leaves (\lp => deleteNatMap readMap lp.colIdx)
    forEachST ri.deadFields (\df => insertNatMap rw.stmtRepls df [] >> setBitST rw.deadNodes df)
    setBitST rw.deadNodes ri.readId; pure (count + length ri.leaves)) 0 rs
  ifST !(readSTRef okRef) (pure (Just cnt)) (pure Nothing)

rewriteAllStoresST : STGraphIndex s -> FlatProduct -> List UOpId -> List StoreInfo -> RwST s -> ST s Bool
rewriteAllStoresST gi fp rootCols ss rw = allListST (\si => do
  exF <- newSTVec 8
  depMemo <- newSTNatMap gi.nodeCap
  depVis <- newSTBitSet gi.nodeCap
  let depOps : DepOps s UOpId
      depOps = MkDepOps (pure . Just) (\_, _ => pure Nothing) (\_, _ => pure Nothing)
      projOps : ProjOps s UOpId
      projOps = MkProjOps
        (pure . Just)
        (\_, _, _, _ => pure Nothing)
        (\b', steps => map Just (emitStepChainST si.home b' steps exF rw))
        (\conId, ch => ignore (pushSTVec rw.peeledCons conId) >> pure (Just ch))
  Just leafIds <- emitProjColsST gi StoreScope si.valId fp fp.columns depMemo depVis depOps projOps
    | Nothing => pure False
  case zipExact leafIds rootCols of
    Nothing => pure False
    Just zipped => do
      siL <- mapListST (\(leafId, cArr) => rwStmt rw TUnit si.home [cArr, si.idxId, leafId] InstStore) zipped
      case siL of [] => pure (); u :: _ => insertNatMap rw.substMap si.storeId u
      insertNatMap rw.stmtRepls si.storeId (!(toListSTVec exF) ++ siL)
      setBitST rw.deadNodes si.storeId
      pure True) ss

rewritePerColOpST : List UOpId -> List a -> (a -> UOpId) -> (a -> UOpId -> ST s UOpId) -> RwST s -> ST s ()
rewritePerColOpST rootCols xs getId emitOne rw = forEachST xs (\x => do
  idL <- mapListST (emitOne x) rootCols
  insertNatMap rw.stmtRepls (getId x) idL; setBitST rw.deadNodes (getId x))

pruneDeadPeeledConsST : Bound Definitions -> List UOpId -> FnGraph -> ST s FnGraph
pruneDeadPeeledConsST _ [] fg = pure fg
pruneDeadPeeledConsST nCap peeled fg0 = do
  useCnt <- newSTIdTable nCap (the Nat 0)
  nodeTbl <- newSTNatMap nCap
  candSet <- newSTBitSet nCap
  seeds <- newSTVec 8
  forEachST fg0.nodes (\nd => insertNatMap nodeTbl nd.nodeId nd >> forEachST nd.src (\u => modifyIdTable useCnt u S))
  forEachST peeled (\u => setBitST candSet u >> whenST (within nCap u && !(map (fromMaybe 0) (readIdTable useCnt u)) == 0) (ignore (pushSTVec seeds u)))
  Right dead <- visitOnceCheckedST nCap !(toListSTVec seeds) (\u => case !(lookupNatMap nodeTbl u) of
    Nothing => pure []
    Just nd => do
      next <- newSTVec 4
      forEachST nd.src (\s => modifyIdTable useCnt s pred >>
        whenST (within nCap s && !(map (fromMaybe 0) (readIdTable useCnt s)) == 0 && !(testBitST candSet s)) (ignore (pushSTVec next s)))
      toListSTVec next)
    | Left _ => pure fg0
  ns <- filterListST (map not . memberVisited dead . (.nodeId)) fg0.nodes
  rs <- mapListST (\rn => map (retainBindings rn) (filterListST (map not . memberVisited dead) rn.stmts)) fg0.regions
  pure ({ nodes := ns, regions := rs } fg0)

applySoABatchST : FnGraph -> STGraphIndex s -> List SoAPlan -> ST s (Maybe (FnGraph, SoAStats))
applySoABatchST fg gi plans = do
  rw <- initRwST gi; arrCols <- newSTNatMap gi.nodeCap
  Right stats <- foldListST (\acc, plan => case acc of
    Left _ => pure (Left ())
    Right (pCnt, cCnt, rCnt, dCnt) => do
      Just rootCols <- emitColumnsST gi plan arrCols rw | Nothing => pure (Left ())
      Just readsRw <- rewriteAllReadsST plan.product.columns arrCols plan.reads rw | Nothing => pure (Left ())
      True <- rewriteAllStoresST gi plan.product rootCols plan.stores rw | False => pure (Left ())
      rewritePerColOpST rootCols plan.drops (.dropId) (\dr, c => rwStmt rw TUnit dr.home [c] (InstDrop dr.dropKind)) rw
      rewritePerColOpST rootCols plan.dups (.dupId) (\dp, c => rwStmt rw TUnit dp.home [c] InstDup) rw
      pure (Right (S pCnt, cCnt + length rootCols, rCnt + readsRw, dCnt + length plan.drops)))
    (Right (the Nat 0, the Nat 0, the Nat 0, the Nat 0)) plans
    | Left _ => pure Nothing
  newN <- toListSTVec rw.newNodes; newR <- toListSTVec rw.newRgns; peeled <- toListSTVec rw.peeledCons
  cap <- readSTRef rw.nextNode
  vis <- newSTBitSet cap
  okRef <- newSTRef True
  allNVec <- newSTVec (length fg.nodes + length newN)
  let alive = map not . testBitST rw.deadNodes
      push : UOpNode -> ST s ()
      push nd = do
        Right ss <- resolveRemapCapST cap rw.substMap vis alive nd.src
          | Left _ => writeSTRef okRef False
        ignore (pushSTVec allNVec (withNodeSrc nd ss))
  forEachST fg.nodes (\nd => unlessST !(testBitST rw.deadNodes nd.nodeId) (push nd))
  forEachST newN push
  True <- readSTRef okRef | False => pure Nothing
  allRVec <- newSTVec (length fg.regions + length newR)
  forEachST fg.regions (\rn => unlessST !(testBitST rw.deadRgns rn.rgnId) (expandStmtsST (\u => lookupNatMapOr rw.stmtRepls u [u]) rn >>= ignore . pushSTVec allRVec))
  forEachST newR (ignore . pushSTVec allRVec)
  fgClean <- pruneDeadPeeledConsST !(readSTRef rw.nextNode) peeled ({ nodes := !(toListSTVec allNVec), regions := !(toListSTVec allRVec) } fg)
  let (pCnt, cCnt, rCnt, dCnt) = stats
  pure (Just (fgClean, MkSoAStats pCnt cCnt rCnt dCnt 0))

-- Splitting may grow the node list. Only aggregate builds can be split,
-- and every new column has a scalar element, so this measure must fall.
products : FnGraph -> Nat
products fg = count productBuild fg.nodes
  where
    aggregate : Ty -> Bool
    aggregate (TSum _) = True
    aggregate (TProd _) = True
    aggregate _ = False

    productBuild : UOpNode -> Bool
    productBuild n = n.op == OpArrayBuild && case n.ty of
      TArray _ t => aggregate t
      TLArray _ t => aggregate t
      _ => False

unbox : LayoutTable -> List (Nat, List (List Ty)) -> STRef s SoAStats ->
        (f : FnGraph) -> ST s (Either VerifyError (BodyAction (\_ => ()) f))
unbox place sums stats f = case firstCandidate sums f.nodes of
  Nothing => pure (Right (Preserve ()))
  Just c => go f Refl (Preserve ()) c (sizeAccessible (products f))
  where
    go : (fg : FnGraph) -> (0 same : graphSignature fg = graphSignature f) ->
         BodyAction (\_ => ()) f -> Candidate -> (0 acc : Accessible LT (products fg)) ->
         ST s (Either VerifyError (BodyAction (\_ => ()) f))
    go fg same done c (Access rec) = do
      gi <- buildGraphIndexST fg
      (plans@(_ :: _), _) <- findDisjointSoAPlansST (Just place) sums gi c
        | ([], n) => do
            modifySTRef stats (\st => { candidatesDeclined $= (+ n) } st)
            pure (Right done)
      Just (g, delta) <- applySoABatchST fg gi plans
        | Nothing => do
            modifySTRef stats (\st => { candidatesDeclined $= S } st)
            pure (Right done)
      Yes sig <- pure (sameSignatureDec g fg)
        | No _ => pure (Left (ErrInFunction f.fnName (ErrBadRootRegion g.root)))
      Yes smaller <- pure (isLTE (S (products g)) (products fg))
        | No _ => pure (Left (ErrInFunction f.fnName (ErrBadRootRegion g.root)))
      modifySTRef stats (addSoAStats delta)
      let 0 kept = trans sig same
          next = Recheck {stable = \_ => ()} g kept
      case firstCandidate sums g.nodes of
        Nothing => pure (Right next)
        Just more => go g kept next more (rec (products g) smaller)

export
unboxColumns : HwTarget -> (m : UIRModule) ->
               Either VerifyError (BodyRevision (\_ => ()) m.fns, SoAStats)
unboxColumns hw m = runST (\s => do
  stats <- newSTRef {s} zeroSoAStats
  Right rows <- editBodies m.fns (unbox (computeLayouts m hw) m.sums stats)
    | Left err => pure (Left err)
  pure (Right (rows, !(readSTRef stats))))
