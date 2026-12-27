-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat O(1) `Linear.ST` graph indexing, candidate discovery, body cleanliness
||| verification, and escape-verified `SoAPlan` parser for `UOp.Pass.SoAUnbox`.
module UOp.Pass.SoAUnboxPlan

import Data.Bits
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Pass.InlineGraph
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.TargetProofs
import public UOp.Pass.SoAUnboxTypes

%hide Prelude.(>>)
%default total

data Inputs : Type where
  FromNode : (i : Instruction) -> (xs : List UOpId) -> (0 exact : Fits i xs) -> Inputs

inputs : UOpNode -> Inputs
inputs n = FromNode n.instr n.src (fixedArity n)

public export
data Columns : Nat -> Type where
  IndexedColumns : Columns rank
  LinearColumns : Columns 1

export
columnTy : {rank : Nat} -> Columns rank -> Ty -> Ty
columnTy IndexedColumns ty = TArray rank ty
columnTy LinearColumns ty = TLArray 1 ty

public export
data ProjScope : Type where
  BodyScope  : RegionId -> ProjScope
  StoreScope : RegionId -> ProjScope

public export
data ProjError : Type where
  ErrProjCycle       : UOpId -> List Nat -> ProjError
  ErrProjInvalidPath : List Nat -> ProjError
  ErrProjUnclonable  : UOpId -> ProjError
  ErrProjNonSumField : UOpId -> ProjError

public export
Eq ProjError where
  ErrProjCycle u1 p1 == ErrProjCycle u2 p2 = u1 == u2 && p1 == p2
  ErrProjInvalidPath p1 == ErrProjInvalidPath p2 = p1 == p2
  ErrProjUnclonable u1 == ErrProjUnclonable u2 = u1 == u2
  ErrProjNonSumField u1 == ErrProjNonSumField u2 = u1 == u2
  _ == _ = False

public export
Show ProjError where
  show (ErrProjCycle u p) = "projection cycle at " ++ show u ++ " path=" ++ show p
  show (ErrProjInvalidPath p) = "invalid projection path " ++ show p
  show (ErrProjUnclonable u) = "unclonable dependency at " ++ show u
  show (ErrProjNonSumField u) = "non-sum field step at " ++ show u

public export
data ProjNode : Type where
  PCloneDep     : UOpId -> ProjNode
  PWhere        : UOpId -> (condIdx : Nat) -> (thenIdx : Nat) -> (elseIdx : Nat) -> Ty -> ProjNode
  PFieldChain   : (baseIdx : Nat) -> List (Nat, Nat, Ty) -> Ty -> ProjNode
  PPeelStoreCon : (conId : UOpId) -> (childIdx : Nat) -> ProjNode

public export
record ProjDag where
  constructor MkProjDag
  nodes      : List ProjNode
  colRoots   : List (SoAColumn, Nat)
  visitCount : Nat
  stateCount : Nat

public export
data ArrayKind : Type where
  AKBuild : (rank : Nat) -> Columns rank -> RegionNode -> UOpId -> (exts : List UOpId) ->
            (0 exact : rank = length exts) -> ProjDag -> ArrayKind

isLinearKind : ArrayKind -> Bool
isLinearKind (AKBuild _ LinearColumns _ _ _ _ _) = True
isLinearKind (AKBuild _ IndexedColumns _ _ _ _ _) = False

columnShape : (rank : Nat) -> Ty -> Maybe (Columns rank, Ty)
columnShape 1 (TLArray 1 t) = Just (LinearColumns, t)
columnShape n (TArray k t) = guard (n == k) $> (IndexedColumns, t)
columnShape _ _ = Nothing

public export
record ViewInfo where
  constructor MkViewInfo
  viewId    : UOpId
  parentArr : UOpId
  outRank   : Nat
  home      : RegionId
  tailSrcs  : List UOpId
  0 exact   : S (S (outRank + outRank)) = S (length tailSrcs)

public export
record LeafProjection where
  constructor MkLeafProjection
  projNodeId : UOpId
  colIdx     : Nat
  scalarTy   : Ty

public export
record ElemReadInfo where
  constructor MkElemReadInfo
  readId      : UOpId
  arrOrViewId : UOpId
  isLoad      : Bool
  home        : RegionId
  idxSrcs     : List UOpId
  leaves      : List LeafProjection
  deadFields  : List UOpId

public export
record StoreInfo where
  constructor MkStoreInfo
  storeId  : UOpId
  home     : RegionId
  idxId    : UOpId
  valId    : UOpId
  storeDag : ProjDag

public export
record DropInfo where
  constructor MkDropInfo
  dropId   : UOpId
  home     : RegionId
  dropKind : DropKind

public export
record DupInfo where
  constructor MkDupInfo
  dupId : UOpId
  home  : RegionId

public export
record SoAPlan where
  constructor MkSoAPlan
  rootId  : UOpId
  homeRgn : RegionId
  arrKind : ArrayKind
  product : FlatProduct
  views   : List ViewInfo
  reads   : List ElemReadInfo
  stores  : List StoreInfo
  drops   : List DropInfo
  dups    : List DupInfo

public export
record STGraphIndex (0 s : Type) where
  constructor MkSTGraphIndex
  nodeCap     : Bound Definitions
  rgnCap      : Bound Regions
  nodeMap     : STMap UOpId s UOpNode
  rgnMap      : STMap RegionId s RegionNode
  useMap      : STMap UOpId s (List UOpId)
  childMap    : STMap RegionId s (List RegionId)
  rgnNodesMap : STMap RegionId s (List UOpNode)
  argMap      : STMap UOpId s BlockArg

-- Reuse `InlineGraph` table builders (zero duplicate graph indexing loops).
export
buildGraphIndexST : FnGraph -> ST s (STGraphIndex s)
buildGraphIndexST fg = do
  let nCap = definitionCapacity fg
      rCap = regionCapacity fg
  nm <- loadNodeTblST fg.nodes
  rm <- loadRgnTblST fg.regions
  cm <- buildChildRgnTblST False fg.regions
  rnm <- buildNodesByRgnTblST fg.nodes rCap
  um <- newSTNatMap nCap
  args <- argumentTableST nCap fg.regions
  forEachST fg.nodes (\nd => forEachST nd.src (\u => modifyNatMap um u (\row => case row of
    Just users@(v :: _) => if v == nd.nodeId then row else Just (nd.nodeId :: users)
    _ => Just [nd.nodeId])))
  pure (MkSTGraphIndex nCap rCap nm rm um cm rnm args)

pathUsesOnlySums : List Nat -> FlatTree -> Bool
pathUsesOnlySums [] _ = True
pathUsesOnlySums (f :: fs) (FTSum _ ts) = maybe False (pathUsesOnlySums fs . snd) (stepFieldList 0 f ts)
pathUsesOnlySums _ _ = False

argumentPathST : STGraphIndex s -> UOpId -> List Nat -> FlatTree -> ST s Bool
argumentPathST gi u path tree = do
  Just a <- lookupNatMap gi.argMap u | Nothing => pure False
  pure (a.argTy == flatTreeTy tree && pathUsesOnlySums path tree)

canCloneWithoutConST : STGraphIndex s -> RegionId -> STWorklist UOpId s VisitOnce -> UOpId -> ST s Bool
canCloneWithoutConST gi bodyR wl startId = do
  okRef <- newSTRef True
  let enq = \v => ifST (within gi.nodeCap v) (ignore (pushWorklist wl v)) (writeSTRef okRef False)
  enq startId
  drainVisitOnce wl (\u => do
    True <- readSTRef okRef | False => pure ()
    Just nd <- lookupNatMap gi.nodeMap u | Nothing => containsNatMap gi.argMap u >>= writeSTRef okRef
    whenST (nd.home == bodyR) (case (nd.instr, nd.src) of
      (InstField sid 0 fidx, [base]) => do
        Just con <- lookupNatMap gi.nodeMap base | Nothing => enq base
        let InstCon tag 0 FreshCell = con.instr | _ => enq base
        ifST (sid == tag) (maybe (writeSTRef okRef False) enq (listNth fidx con.src)) (enq base)
      (InstTag, [base]) => do
        Just con <- lookupNatMap gi.nodeMap base | Nothing => enq base
        case con.instr of
          InstCon _ _ FreshCell => pure ()
          _ => enq base
      _ => ifST (floatingRecipe nd) (forEachST nd.src enq) (writeSTRef okRef False)))
  readSTRef okRef

-- HQ 07:23 UTC: Single shared, memoized, typed projection DAG builder.
-- Eliminates exponential re-walks on correlated `InstWhere` diamonds,
-- eliminates fuel-zero fallback to unresolved sources, and fails closed on
-- cycles, invalid paths, and non-sum field steps.
record DagBuildST (0 s : Type) where
  constructor MkDagBuildST
  gi       : STGraphIndex s
  scope    : ProjScope
  suffixes : List (List Nat)
  nSuffix  : Nat
  memo     : STMap Nat s Nat
  visiting : STBitSet s
  outNodes : STVec s ProjNode
  visits   : STRef s Nat
  states   : STRef s Nat

dagNodePush : DagBuildST s -> ProjNode -> ST s Nat
dagNodePush st pn = do
  idx <- lenSTVec st.outNodes
  ignore (pushSTVec st.outNodes pn)
  pure idx

dagKeyOf : DagBuildST s -> UOpId -> List Nat -> Maybe Nat
dagKeyOf st u path = map (\si => u.ordinal * st.nSuffix + si) (findSuffixIdx st.suffixes path)

emitChainFromBase : DagBuildST s -> UOpId -> List Nat -> FlatTree -> ST s (Either ProjError Nat)
emitChainFromBase st u path tree = case checkFieldPath tree path of
  Nothing => pure (Left (ErrProjInvalidPath path))
  Just (leafTy ** fp) => case fieldPathSumSteps fp of
    Nothing => pure (Left (ErrProjNonSumField u))
    Just steps => do
      baseIdx <- dagNodePush st (PCloneDep u)
      if isNil steps
        then pure (Right baseIdx)
        else map Right (dagNodePush st (PFieldChain baseIdx steps leafTy))

buildNodeProjST : DagBuildST s -> Nat -> UOpId -> List Nat -> FlatTree -> ST s (Either ProjError Nat)
buildNodeProjST _ Z u path _ = pure (Left (ErrProjCycle u path))
buildNodeProjST st (S fuel) u path tree = do
  let Just key = dagKeyOf st u path | Nothing => pure (Left (ErrProjInvalidPath path))
  Nothing <- lookupNatMap st.memo key | Just hit => pure (Right hit)
  False <- testBitST st.visiting key | True => pure (Left (ErrProjCycle u path))
  setBitST st.visiting key
  modifySTRef st.visits S
  res <- expand u path tree
  clearBitST st.visiting key
  case res of
    Left err => pure (Left err)
    Right dagIdx => do
      insertNatMap st.memo key dagIdx
      modifySTRef st.states S
      pure (Right dagIdx)
  where
    leafTyOf : FlatTree -> List Nat -> Maybe Ty
    leafTyOf ft p = map DPair.fst (checkFieldPath ft p)

    expand : UOpId -> List Nat -> FlatTree -> ST s (Either ProjError Nat)
    expand u [] tree = case st.scope of
      StoreScope _ => do
        Just ty <- lookupValueTyST st.gi.nodeMap st.gi.argMap u | Nothing => pure (Left (ErrProjUnclonable u))
        if ty == flatTreeTy tree
          then map Right (dagNodePush st (PCloneDep u))
          else pure (Left (ErrProjInvalidPath []))
      BodyScope r => do
        wl <- newVisitWorklist st.gi.nodeCap
        True <- canCloneWithoutConST st.gi r wl u | False => pure (Left (ErrProjUnclonable u))
        map Right (dagNodePush st (PCloneDep u))
    expand u p@(f :: rest) tree = do
      mnd <- lookupNatMap st.gi.nodeMap u
      case mnd of
        Nothing => case st.scope of
          StoreScope _ => emitChainFromBase st u p tree
          BodyScope r => do
            True <- argumentPathST st.gi u p tree | False => pure (Left (ErrProjInvalidPath p))
            emitChainFromBase st u p tree
        Just nd => case (nd.instr, nd.src, st.scope) of
          (InstCon sid 0 FreshCell, args, sc) => case tree of
            FTSum tag ts =>
              if sid /= tag
                then pure (Left (ErrProjInvalidPath p))
                else case (listNth f args, stepFieldList 0 f ts) of
                  (Just childId, Just (_, sub)) => do
                    Right childDag <- buildNodeProjST st fuel childId rest sub | Left err => pure (Left err)
                    case sc of
                      StoreScope _ => map Right (dagNodePush st (PPeelStoreCon nd.nodeId childDag))
                      BodyScope _ => pure (Right childDag)
                  _ => pure (Left (ErrProjInvalidPath p))
            _ => pure (Left (ErrProjInvalidPath p))
          (_, _, StoreScope _) =>
            if pathUsesOnlySums p tree
              then emitChainFromBase st u p tree
              else pure (Left (ErrProjNonSumField u))
          (InstWhere, [condId, tId, eId], BodyScope r) =>
            if nd.home /= r
              then if pathUsesOnlySums p tree
                     then do
                       wl <- newVisitWorklist st.gi.nodeCap
                       True <- canCloneWithoutConST st.gi r wl u | False => pure (Left (ErrProjUnclonable u))
                       emitChainFromBase st u p tree
                     else pure (Left (ErrProjNonSumField u))
              else do
                wl <- newVisitWorklist st.gi.nodeCap
                True <- canCloneWithoutConST st.gi r wl condId | False => pure (Left (ErrProjUnclonable condId))
                let Just lTy = leafTyOf tree p | Nothing => pure (Left (ErrProjInvalidPath p))
                condDag <- dagNodePush st (PCloneDep condId)
                Right tDag <- buildNodeProjST st fuel tId p tree | Left err => pure (Left err)
                Right eDag <- buildNodeProjST st fuel eId p tree | Left err => pure (Left err)
                map Right (dagNodePush st (PWhere nd.nodeId condDag tDag eDag lTy))
          (InstField sid 0 idx, [baseId], BodyScope r) => do
            mbase <- lookupNatMap st.gi.nodeMap baseId
            case mbase of
              Just bnd => case bnd.instr of
                InstCon tag 0 FreshCell =>
                  if sid == tag
                    then case listNth idx bnd.src of
                      Just childId => buildNodeProjST st fuel childId p tree
                      Nothing => pure (Left (ErrProjInvalidPath p))
                    else fallbackBody r
                _ => fallbackBody r
              Nothing => fallbackBody r
          (_, _, BodyScope r) => fallbackBody r
      where
        fallbackBody : RegionId -> ST s (Either ProjError Nat)
        fallbackBody r =
          if pathUsesOnlySums p tree
            then do
              wl <- newVisitWorklist st.gi.nodeCap
              True <- canCloneWithoutConST st.gi r wl u | False => pure (Left (ErrProjUnclonable u))
              emitChainFromBase st u p tree
            else pure (Left (ErrProjNonSumField u))

export
buildProjDagST : STGraphIndex s -> ProjScope -> UOpId -> FlatProduct -> ST s (Either ProjError ProjDag)
buildProjDagST gi scope rootId fp = do
  let suffixes = treePathSuffixes fp.tree
      nSuf = max 1 (length suffixes)
      stateCap = (S gi.nodeCap.size) * nSuf
  memo <- newSTNatMap stateCap
  vis <- newSTBitSet stateCap
  out <- newSTVec 32
  visits <- newSTRef (the Nat 0)
  states <- newSTRef (the Nat 0)
  let st = MkDagBuildST gi scope suffixes nSuf memo vis out visits states
      fuel = S stateCap
  goCols st fuel fp.columns []
  where
    goCols : DagBuildST s -> Nat -> List SoAColumn -> List (SoAColumn, Nat) -> ST s (Either ProjError ProjDag)
    goCols st _ [] acc = do
      ns <- toListSTVec st.outNodes
      vs <- readSTRef st.visits
      ss <- readSTRef st.states
      pure (Right (MkProjDag ns (reverse acc) vs ss))
    goCols st fuel (c :: cs) acc = do
      Right rIdx <- buildNodeProjST st fuel rootId c.fieldPath fp.tree | Left err => pure (Left err)
      goCols st fuel cs ((c, rIdx) :: acc)

-- Restrict `InstField _ 0 _` inside `ArrayBuild` bodies to local `InstCon _ 0 FreshCell` in same region.
bodyNodeCleanST : STGraphIndex s -> RegionId -> UOpId -> UOpId -> UOpNode -> ST s Bool
bodyNodeCleanST gi bodyR rootId termId bn =
  if elem rootId bn.src then pure False
  else if bn.nodeId == termId || floatingRecipe bn then pure True
  else case (bn.instr, bn.src) of
    (InstCon _ 0 FreshCell, _) => pure True
    (InstTag, _) => pure True
    (InstWhere, _) => pure True
    (InstField sid 0 _, [base]) => do
      Just bnd <- lookupNatMap gi.nodeMap base | Nothing => pure False
      pure $ bnd.home == bodyR && case bnd.instr of
        InstCon sid' 0 FreshCell => sid == sid'
        _ => False
    _ => pure False

export
extentLiteral : UOpNode -> Maybe Integer
extentLiteral nd = case nd.instr of
  InstConst (CBits W64 Signed raw) => Just (interpBits W64 Signed raw)
  _ => Nothing

export
literalExtentST : STMap UOpId s UOpNode -> UOpId -> ST s (Maybe Integer)
literalExtentST nodes u = map (>>= extentLiteral) (lookupNatMap nodes u)

export
fitsExtentsST : (UOpId -> ST s (Maybe Integer)) -> Integer -> List UOpId -> ST s Bool
fitsExtentsST _ capacity [] = pure (capacity > 0)
fitsExtentsST upper capacity (u :: us) = do
  Just k <- upper u | Nothing => pure False
  if k < 0 then pure False
    else if k == 0 then pure True
    else if k > capacity then pure False
    else fitsExtentsST upper (capacity `div` k) us

-- Reuse A6's target-exact `Layout.flatProductElemStride` (no local duplicate).
preservesExtentST : {rank : Nat} -> Maybe LayoutTable -> STGraphIndex s -> Columns rank -> Ty -> Ty ->
                    List UOpId -> List SoAColumn -> ST s Bool
preservesExtentST _ _ _ _ _ _ [] = pure False
preservesExtentST place gi layout arr el exts (c :: cs) = do
  let original = allocationLimit (arrayHeaderBytes arr) (flatProductElemStride place el)
      first = limit c
      capacity = foldl (\n, col => min n (limit col)) (min original first) cs
  ifST (first == original && capacity == original)
       (pure True)
       (fitsExtentsST (literalExtentST gi.nodeMap) capacity exts)
  where
    limit : SoAColumn -> Integer
    limit col = allocationLimit (arrayHeaderBytes (columnTy layout col.scalarTy)) (tySize col.scalarTy)

visitUsers : STGraphIndex s -> STRef s Bool -> UOpId -> (UOpId -> UOpNode -> ST s ()) -> ST s ()
visitUsers gi okRef sourceId visit = forEachST !(lookupNatMapOr gi.useMap sourceId []) (\u => do
  True <- readSTRef okRef | False => pure ()
  Just node <- lookupNatMap gi.nodeMap u | Nothing => writeSTRef okRef False
  visit u node)

checkElemUsesST : STGraphIndex s -> UOpId -> FlatTree -> ST s (Maybe (List LeafProjection, List UOpId))
checkElemUsesST gi elemId rootTree = do
  work <- newSTVec 16
  ls <- newSTVec 8
  ds <- newSTVec 8
  okRef <- newSTRef True
  ignore (pushSTVec work (elemId, the Nat 0, rootTree))
  whileFuelST (S gi.nodeCap.size) (do
    True <- readSTRef okRef | False => pure False
    Just (curId, curBase, curTree) <- popSTVec work | Nothing => pure False
    visitUsers gi okRef curId (\uId, nd => do
      let (InstField sid 0 fidx, [srcId], FTSum tag _) = (nd.instr, nd.src, curTree) | _ => writeSTRef okRef False
      ifST (srcId /= curId || sid /= tag) (writeSTRef okRef False) (case stepFlatField curBase fidx curTree of
        Just (ProjLeaf colIdx sTy _) => ignore (pushSTVec ls (MkLeafProjection uId colIdx sTy))
        Just (ProjSub nextBase subT) => ignore (pushSTVec work (uId, nextBase, subT)) >> ignore (pushSTVec ds uId)
        Nothing => writeSTRef okRef False))
    pure True)
  ok <- readSTRef okRef
  rem <- lenSTVec work
  ifST (ok && rem == 0 && !(lenSTVec ls) > 0)
    (pure (Just (!(toListSTVec ls), !(toListSTVec ds))))
    (pure Nothing)

checkCandidateST : STGraphIndex s -> UOpNode -> ArrayKind -> FlatProduct -> ST s (Maybe SoAPlan)
checkCandidateST gi rootNd arrKind fp = do
  vis <- newSTBitSet gi.nodeCap
  setBitST vis rootNd.nodeId
  work <- newSTVec 16
  ignore (pushSTVec work rootNd.nodeId)
  qHead <- newSTRef (the Nat 0)
  views <- newSTVec 8
  reads <- newSTVec 16
  stores <- newSTVec 8
  drops <- newSTVec 4
  dups <- newSTVec 4
  okRef <- newSTRef True
  let cap1 = S gi.nodeCap.size
  whileFuelST cap1 (do
    ok <- readSTRef okRef
    h <- readSTRef qHead
    len <- lenSTVec work
    ifST (not ok || h >= len) (pure False) (do
      writeSTRef qHead (S h)
      Just arr <- readSTVec work h | Nothing => pure False
      visitUsers gi okRef arr (\u, nd => do
        let reject = writeSTRef okRef False
            atRoot = \base => base == arr && arr == rootNd.nodeId
            readAt = \load, idxs => do
              Just (ls, ds) <- checkElemUsesST gi u fp.tree | Nothing => reject
              ignore (pushSTVec reads (MkElemReadInfo u arr load nd.home idxs ls ds))
        case inputs nd of
          FromNode (InstArrayView rank) (base :: off :: rest) exact =>
            ifST (base == arr && not (isLinearKind arrKind) && not (elem arr (off :: rest))) (do
              False <- testBitST vis u | True => pure ()
              setBitST vis u
              ignore (pushSTVec views (MkViewInfo u arr rank nd.home (off :: rest) exact))
              ignore (pushSTVec work u)) reject
          FromNode InstArrayIndex (base :: idxs) _ =>
            ifST (base == arr && not (isLinearKind arrKind) && not (elem arr idxs)) (readAt False idxs) reject
          FromNode InstLoad [base, idx] _ =>
            ifST (base == arr && isLinearKind arrKind && idx /= arr) (readAt True [idx]) reject
          FromNode InstStore [base, idx, val] _ =>
            ifST (atRoot base && isLinearKind arrKind && idx /= arr && val /= arr) (do
              Right sDag <- buildProjDagST gi (StoreScope nd.home) val fp | Left _ => reject
              ignore (pushSTVec stores (MkStoreInfo u nd.home idx val sDag))) reject
          FromNode (InstDrop dk) [base] _ =>
            ifST (atRoot base && dk /= DropToken && dk /= DropMaybeToken) (ignore (pushSTVec drops (MkDropInfo u nd.home dk))) reject
          FromNode InstDup [base] _ =>
            ifST (atRoot base) (ignore (pushSTVec dups (MkDupInfo u nd.home))) reject
          _ => reject)
      pure True))
  ok <- readSTRef okRef
  h <- readSTRef qHead
  len <- lenSTVec work
  ifST (ok && h == len && !(lenSTVec reads) > 0)
    (pure (Just (MkSoAPlan rootNd.nodeId rootNd.home arrKind fp
      !(toListSTVec views) !(toListSTVec reads) !(toListSTVec stores) !(toListSTVec drops) !(toListSTVec dups))))
    (pure Nothing)

export
data Candidate : Type where
  Build : UOpNode -> (rank : Nat) -> Columns rank -> RegionId -> (exts : List UOpId) ->
          (0 exact : rank = length exts) -> FlatProduct -> List UOpNode -> Candidate

candidate : List (Nat, List (List Ty)) -> UOpNode -> List UOpNode -> Maybe Candidate
candidate sums nd ns = do
  let FromNode (InstArrayBuild rank body) exts exact = inputs nd | _ => Nothing
  (columns, ty) <- columnShape rank nd.ty
  fp <- classifyFlatProduct sums ty
  pure (Build nd rank columns body exts exact fp ns)

export
firstCandidate : List (Nat, List (List Ty)) -> List UOpNode -> Maybe Candidate
firstCandidate _ [] = Nothing
firstCandidate sums (n :: ns) = candidate sums n ns <|> firstCandidate sums ns

tryPlan : Maybe LayoutTable -> STGraphIndex s -> Candidate -> ST s (Maybe SoAPlan)
tryPlan place gi (Build nd rank columns bodyR exts exact fp _) = do
  True <- preservesExtentST place gi columns nd.ty fp.rootTy exts fp.columns | False => pure Nothing
  Just body <- lookupNatMap gi.rgnMap bodyR | Nothing => pure Nothing
  True <- pure (body.kind == RgnArrayBody && body.parent == Just nd.home && length body.args == rank) | False => pure Nothing
  [] <- lookupNatMapOr gi.childMap bodyR [] | _ => pure Nothing
  Just term <- lookupNatMap gi.nodeMap body.term | Nothing => pure Nothing
  let (InstReturn, [result]) = (term.instr, term.src) | _ => pure Nothing
  True <- allListST (bodyNodeCleanST gi bodyR nd.nodeId body.term) !(lookupNatMapOr gi.rgnNodesMap bodyR []) | False => pure Nothing
  Right bDag <- buildProjDagST gi (BodyScope bodyR) result fp | Left _ => pure Nothing
  checkCandidateST gi nd (AKBuild rank columns body result exts exact bDag) fp

export
findFirstSoAPlanST : Maybe LayoutTable -> List (Nat, List (List Ty)) -> STGraphIndex s -> Candidate -> ST s (Maybe SoAPlan, Nat)
findFirstSoAPlanST place sums gi c@(Build _ _ _ _ _ _ _ rest) = do
  Nothing <- tryPlan place gi c | Just plan => pure (Just plan, 0)
  scan 1 rest
  where
    scan : Nat -> List UOpNode -> ST s (Maybe SoAPlan, Nat)
    scan n [] = pure (Nothing, n)
    scan n (x :: xs) = do
      let Just next = candidate sums x xs | Nothing => scan n xs
      Nothing <- tryPlan place gi next | Just plan => pure (Just plan, 0)
      scan (S n) xs
