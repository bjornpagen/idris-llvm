-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat O(1) `Linear.ST` graph indexing, candidate discovery, body cleanliness
||| verification, and escape-verified `SoAPlan` parser for `UOp.Pass.SoAUnbox`.
module UOp.Pass.SoAUnbox.Plan

import Data.Bits
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Pass.Inline.Graph
import UOp.Pass.Layout
import UOp.Pass.STTables
import public UOp.Pass.SoAUnbox.Types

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

data ProjScope = BodyScope RegionId | StoreScope

data ProjError : Type where
  ErrProjCycle       : UOpId -> List Nat -> ProjError
  ErrProjInvalidPath : List Nat -> ProjError
  ErrProjUnclonable  : UOpId -> ProjError
  ErrProjNonSumField : UOpId -> ProjError

public export
data ProjNode : Type where
  PCloneDep     : UOpId -> ProjNode
  PWhere        : (condIdx : Nat) -> (thenIdx : Nat) -> (elseIdx : Nat) -> Ty -> ProjNode
  PFieldChain   : (baseIdx : Nat) -> List (Nat, Nat, Ty) -> ProjNode
  PPeelStoreCon : (conId : UOpId) -> (childIdx : Nat) -> ProjNode

public export
record ProjDag where
  constructor MkProjDag
  nodes      : Slots ProjNode
  colRoots   : List Nat
  cloneDeps  : List UOpId
  peeledCons : List UOpId

public export
data ArrayKind : Type where
  AKBuild : (rank : Nat) -> Columns rank -> RegionNode -> (exts : List UOpId) ->
            (0 exact : rank = length exts) -> ProjDag -> ArrayKind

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

canCloneWithoutConST : STGraphIndex s -> RegionId -> UOpId -> ST s Bool
canCloneWithoutConST gi bodyR startId = do
  okRef <- newSTRef True
  res <- visitOnceCheckedST gi.nodeCap [startId] (\u => do
    True <- readSTRef okRef | False => pure []
    Just nd <- lookupNatMap gi.nodeMap u | Nothing => containsNatMap gi.argMap u >>= writeSTRef okRef >> pure []
    if nd.home /= bodyR then pure [] else case (nd.instr, nd.src) of
      (InstField sid 0 fidx, [base]) => do
        Just con <- lookupNatMap gi.nodeMap base | Nothing => pure [base]
        let InstCon tag 0 FreshCell = con.instr | _ => pure [base]
        if sid == tag
          then case listNth fidx con.src of
            Just x => pure [x]
            Nothing => writeSTRef okRef False >> pure []
          else pure [base]
      (InstTag, [base]) => do
        Just con <- lookupNatMap gi.nodeMap base | Nothing => pure [base]
        case con.instr of
          InstCon _ _ FreshCell => pure []
          _ => pure [base]
      _ => if floatingRecipe nd then pure nd.src else writeSTRef okRef False >> pure [])
  case res of
    Left _ => pure False
    Right _ => readSTRef okRef

-- Share projections on correlated `InstWhere` diamonds. The memo key pairs
-- a source node with a suffix of a field path, even when the path is empty.
record DagBuildST (0 s : Type) where
  constructor MkDagBuildST
  gi         : STGraphIndex s
  scope      : ProjScope
  suffixes   : List (List Nat)
  nSuffix    : Nat
  memo       : STMap Nat s Nat
  visiting   : STBitSet s
  outNodes   : STVec s ProjNode
  cloneDeps  : STVec s UOpId
  peeledCons : STVec s UOpId

dagKeyOf : DagBuildST s -> UOpId -> List Nat -> Maybe Nat
dagKeyOf st u path = map (\si => u.ordinal * st.nSuffix + si) (findSuffixIdx st.suffixes path)

pushCloneNode : DagBuildST s -> UOpId -> ST s Nat
pushCloneNode st u = do
  ignore (pushSTVec st.cloneDeps u)
  pushSTVec st.outNodes (PCloneDep u)

emitChainFromBase : DagBuildST s -> UOpId -> List Nat -> FlatTree -> ST s (Either ProjError Nat)
emitChainFromBase st u path tree = case checkFieldPath tree path of
  Nothing => pure (Left (ErrProjInvalidPath path))
  Just (_ ** fp) => case fieldPathSumSteps fp of
    Nothing => pure (Left (ErrProjNonSumField u))
    Just steps => do
      baseIdx <- pushCloneNode st u
      if isNil steps
        then pure (Right baseIdx)
        else map Right (pushSTVec st.outNodes (PFieldChain baseIdx steps))

buildNodeProjST : DagBuildST s -> Nat -> UOpId -> List Nat -> FlatTree -> ST s (Either ProjError Nat)
buildNodeProjST _ Z u path _ = pure (Left (ErrProjCycle u path))
buildNodeProjST st (S fuel) u path tree = do
  let Just key = dagKeyOf st u path | Nothing => pure (Left (ErrProjInvalidPath path))
  Nothing <- lookupNatMap st.memo key | Just hit => pure (Right hit)
  False <- testBitST st.visiting key | True => pure (Left (ErrProjCycle u path))
  setBitST st.visiting key
  res <- expand u path tree
  clearBitST st.visiting key
  case res of
    Left err => pure (Left err)
    Right dagIdx => do
      insertNatMap st.memo key dagIdx
      pure (Right dagIdx)
  where
    leafTyOf : FlatTree -> List Nat -> Maybe Ty
    leafTyOf ft p = map DPair.fst (checkFieldPath ft p)

    expand : UOpId -> List Nat -> FlatTree -> ST s (Either ProjError Nat)
    expand u [] tree = case st.scope of
      StoreScope => do
        Just ty <- lookupValueTyST st.gi.nodeMap st.gi.argMap u | Nothing => pure (Left (ErrProjUnclonable u))
        if ty == flatTreeTy tree
          then map Right (pushCloneNode st u)
          else pure (Left (ErrProjInvalidPath []))
      BodyScope r => do
        True <- canCloneWithoutConST st.gi r u | False => pure (Left (ErrProjUnclonable u))
        map Right (pushCloneNode st u)
    expand u p@(f :: rest) tree = do
      mnd <- lookupNatMap st.gi.nodeMap u
      case mnd of
        Nothing => case st.scope of
          StoreScope => emitChainFromBase st u p tree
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
                      StoreScope => do
                        ignore (pushSTVec st.peeledCons nd.nodeId)
                        map Right (pushSTVec st.outNodes (PPeelStoreCon nd.nodeId childDag))
                      BodyScope _ => pure (Right childDag)
                  _ => pure (Left (ErrProjInvalidPath p))
            _ => pure (Left (ErrProjInvalidPath p))
          (_, _, StoreScope) =>
            if pathUsesOnlySums p tree
              then emitChainFromBase st u p tree
              else pure (Left (ErrProjNonSumField u))
          (InstWhere, [condId, tId, eId], BodyScope r) =>
            if nd.home /= r
              then fallbackBody r
              else do
                True <- canCloneWithoutConST st.gi r condId | False => pure (Left (ErrProjUnclonable condId))
                let Just lTy = leafTyOf tree p | Nothing => pure (Left (ErrProjInvalidPath p))
                condDag <- pushCloneNode st condId
                Right tDag <- buildNodeProjST st fuel tId p tree | Left err => pure (Left err)
                Right eDag <- buildNodeProjST st fuel eId p tree | Left err => pure (Left err)
                map Right (pushSTVec st.outNodes (PWhere condDag tDag eDag lTy))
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
              True <- canCloneWithoutConST st.gi r u | False => pure (Left (ErrProjUnclonable u))
              emitChainFromBase st u p tree
            else pure (Left (ErrProjNonSumField u))

buildProjDagST : STGraphIndex s -> ProjScope -> UOpId -> FlatProduct -> ST s (Either ProjError ProjDag)
buildProjDagST gi scope rootId fp = do
  let suffixes = treePathSuffixes fp.tree
      nSuf = max 1 (length suffixes)
      stateCap = (S gi.nodeCap.size) * nSuf
  memo <- newSTNatMap stateCap
  vis <- newSTBitSet stateCap
  out <- newSTVec 32
  cDeps <- newSTVec 8
  pCons <- newSTVec 8
  let st = MkDagBuildST gi scope suffixes nSuf memo vis out cDeps pCons
      fuel = S stateCap
  goCols st fuel fp.columns []
  where
    goCols : DagBuildST s -> Nat -> List SoAColumn -> List Nat -> ST s (Either ProjError ProjDag)
    goCols st _ [] acc = do
      ns <- toListSTVec st.outNodes
      cd <- toListSTVec st.cloneDeps
      pc <- toListSTVec st.peeledCons
      pure (Right (MkProjDag (slotsOf ns) (reverse acc) cd pc))
    goCols st fuel (c :: cs) acc = do
      Right rIdx <- buildNodeProjST st fuel rootId c.fieldPath fp.tree | Left err => pure (Left err)
      goCols st fuel cs (rIdx :: acc)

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

-- A zero extension preserves the source bits regardless of its signedness.
-- Bound each axis before checking the product against both layouts.
extentUpperST : STGraphIndex s -> UOpId -> ST s (Maybe Integer)
extentUpperST gi u = do
  Just nd <- lookupNatMap gi.nodeMap u | Nothing => pure Nothing
  case (nd.instr, nd.src, nd.ty) of
    (InstCast CastZExt, [x], TInt W64 Signed) => do
      Just (TInt w _) <- lookupValueTyST gi.nodeMap gi.argMap x | _ => pure Nothing
      pure (Just (widthMod w - 1))
    _ => pure (extentLiteralVal nd)

preservesExtentST : {rank : Nat} -> Maybe LayoutTable -> STGraphIndex s -> Columns rank -> Ty -> Ty ->
                    List UOpId -> List SoAColumn -> ST s Bool
preservesExtentST _ _ _ _ _ _ [] = pure False
preservesExtentST place gi layout arr el exts (c :: cs) = do
  let original = allocationLimit (arrayHeaderBytes arr) (flatProductElemStride place el)
      first = limit c
      capacity = foldl (\n, col => min n (limit col)) (min original first) cs
  ifST (first == original && capacity == original)
       (pure True)
       (fitsExtentsM (extentUpperST gi) capacity exts)
  where
    limit : SoAColumn -> Integer
    limit col = allocationLimit (arrayHeaderBytes (columnTy layout col.scalarTy)) (tySize col.scalarTy)

visitUsers : STGraphIndex s -> STRef s Bool -> UOpId -> (UOpId -> UOpNode -> ST s ()) -> ST s ()
visitUsers gi okRef sourceId visit = forEachST !(lookupNatMapOr gi.useMap sourceId []) (\u => do
  True <- readSTRef okRef | False => pure ()
  Just node <- lookupNatMap gi.nodeMap u | Nothing => writeSTRef okRef False
  visit u node)

record CheckScratch (0 s : Type) where
  constructor MkCheckScratch
  elemStates : STMap UOpId s (Nat, FlatTree)
  elemVis    : STSet UOpId s
  viewVis    : STSet UOpId s

newCheckScratchST : Bound Definitions -> ST s (CheckScratch s)
newCheckScratchST cap =
  MkCheckScratch <$> newSTNatMap cap <*> newSTBitSet cap <*> newSTBitSet cap

checkElemUsesST : STGraphIndex s -> CheckScratch s -> UOpId -> FlatTree -> ST s (Maybe (List LeafProjection, List UOpId))
checkElemUsesST gi sc elemId rootTree = do
  if not (within gi.nodeCap elemId) then pure Nothing else do
    insertNatMap sc.elemStates elemId (the Nat 0, rootTree)
    setBitST sc.elemVis elemId
    ls <- newSTVec 8
    ds <- newSTVec 8
    okRef <- newSTRef True
    touched <- walk (S gi.nodeCap.size) [elemId] [elemId] ls ds okRef
    forEachST touched (\u => deleteNatMap sc.elemStates u >> clearBitST sc.elemVis u)
    ok <- readSTRef okRef
    ifST (ok && !(lenSTVec ls) > 0)
      (pure (Just (!(toListSTVec ls), !(toListSTVec ds))))
      (pure Nothing)
  where
    walk : Nat -> List UOpId -> List UOpId -> STVec s LeafProjection -> STVec s UOpId ->
           STRef s Bool -> ST s (List UOpId)
    walk Z _ touched _ _ okRef = writeSTRef okRef False >> pure touched
    walk _ [] touched _ _ _ = pure touched
    walk (S fuel) (curId :: rest) touched ls ds okRef = do
      True <- readSTRef okRef | False => pure touched
      Just (curBase, curTree) <- lookupNatMap sc.elemStates curId
        | Nothing => writeSTRef okRef False >> pure touched
      nextRef <- newSTRef rest
      touchedRef <- newSTRef touched
      visitUsers gi okRef curId (\uId, nd => do
        let (InstField sid 0 fidx, [srcId], FTSum tag _) = (nd.instr, nd.src, curTree)
          | _ => writeSTRef okRef False
        ifST (srcId /= curId || sid /= tag) (writeSTRef okRef False) (case stepFlatField curBase fidx curTree of
          Just (ProjLeaf colIdx _ _) => ignore (pushSTVec ls (MkLeafProjection uId colIdx))
          Just (ProjSub nextBase subT) => do
            if not (within gi.nodeCap uId) then writeSTRef okRef False else do
              False <- testBitST sc.elemVis uId | True => writeSTRef okRef False
              setBitST sc.elemVis uId
              insertNatMap sc.elemStates uId (nextBase, subT)
              ignore (pushSTVec ds uId)
              modifySTRef touchedRef (uId ::)
              modifySTRef nextRef (uId ::)
          Nothing => writeSTRef okRef False))
      walk fuel !(readSTRef nextRef) !(readSTRef touchedRef) ls ds okRef

RawStore : Type
RawStore = (UOpId, RegionId, UOpId, UOpId)

checkCandidateUsesST : STGraphIndex s -> CheckScratch s -> UOpNode -> Bool -> FlatProduct ->
                       ST s (Maybe (List ViewInfo, List ElemReadInfo, List RawStore, List DropInfo, List DupInfo))
checkCandidateUsesST gi sc rootNd isLinear fp = do
  if not (within gi.nodeCap rootNd.nodeId) then pure Nothing else do
    setBitST sc.viewVis rootNd.nodeId
    views <- newSTVec 8
    reads <- newSTVec 16
    stores <- newSTVec 8
    drops <- newSTVec 4
    dups <- newSTVec 4
    okRef <- newSTRef True
    touched <- walk (S gi.nodeCap.size) [rootNd.nodeId] [rootNd.nodeId] views reads stores drops dups okRef
    forEachST touched (clearBitST sc.viewVis)
    ok <- readSTRef okRef
    ifST (ok && !(lenSTVec reads) > 0)
      (pure (Just (!(toListSTVec views), !(toListSTVec reads), !(toListSTVec stores),
                   !(toListSTVec drops), !(toListSTVec dups))))
      (pure Nothing)
  where
    walk : Nat -> List UOpId -> List UOpId ->
           STVec s ViewInfo -> STVec s ElemReadInfo -> STVec s RawStore ->
           STVec s DropInfo -> STVec s DupInfo -> STRef s Bool -> ST s (List UOpId)
    walk Z _ touched _ _ _ _ _ okRef = writeSTRef okRef False >> pure touched
    walk _ [] touched _ _ _ _ _ _ = pure touched
    walk (S fuel) (arr :: rest) touched views reads stores drops dups okRef = do
      True <- readSTRef okRef | False => pure touched
      nextRef <- newSTRef rest
      touchedRef <- newSTRef touched
      visitUsers gi okRef arr (\u, nd => do
        let reject = writeSTRef okRef False
            atRoot = \base => base == arr && arr == rootNd.nodeId
            readAt = \load, idxs => do
              Just (ls, ds) <- checkElemUsesST gi sc u fp.tree | Nothing => reject
              ignore (pushSTVec reads (MkElemReadInfo u arr load nd.home idxs ls ds))
        case inputs nd of
          FromNode (InstArrayView rank) (base :: off :: tailS) exact =>
            ifST (base == arr && not isLinear && not (elem arr (off :: tailS))) (do
              if not (within gi.nodeCap u) then reject else do
                False <- testBitST sc.viewVis u | True => pure ()
                setBitST sc.viewVis u
                ignore (pushSTVec views (MkViewInfo u arr rank nd.home (off :: tailS) exact))
                modifySTRef touchedRef (u ::)
                modifySTRef nextRef (u ::)) reject
          FromNode InstArrayIndex (base :: idxs) _ =>
            ifST (base == arr && not isLinear && not (elem arr idxs)) (readAt False idxs) reject
          FromNode InstLoad [base, idx] _ =>
            ifST (base == arr && isLinear && idx /= arr) (readAt True [idx]) reject
          FromNode InstStore [base, idx, val] _ =>
            ifST (atRoot base && isLinear && idx /= arr && val /= arr)
              (ignore (pushSTVec stores (u, nd.home, idx, val))) reject
          FromNode (InstDrop dk) [base] _ =>
            ifST (atRoot base && dk /= DropToken && dk /= DropMaybeToken)
              (ignore (pushSTVec drops (MkDropInfo u nd.home dk))) reject
          FromNode InstDup [base] _ =>
            ifST (atRoot base) (ignore (pushSTVec dups (MkDupInfo u nd.home))) reject
          _ => reject)
      walk fuel !(readSTRef nextRef) !(readSTRef touchedRef) views reads stores drops dups okRef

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

tryPlan : Maybe LayoutTable -> STGraphIndex s -> CheckScratch s -> Candidate -> ST s (Maybe SoAPlan)
tryPlan place gi sc (Build nd rank columns bodyR exts exact fp _) = do
  True <- preservesExtentST place gi columns nd.ty fp.rootTy exts fp.columns | False => pure Nothing
  Just body <- lookupNatMap gi.rgnMap bodyR | Nothing => pure Nothing
  True <- pure (body.kind == RgnArrayBody && body.parent == Just nd.home && length body.args == rank) | False => pure Nothing
  [] <- lookupNatMapOr gi.childMap bodyR [] | _ => pure Nothing
  Just term <- lookupNatMap gi.nodeMap body.term | Nothing => pure Nothing
  let (InstReturn, [result]) = (term.instr, term.src) | _ => pure Nothing
  True <- allListST (bodyNodeCleanST gi bodyR nd.nodeId body.term) !(lookupNatMapOr gi.rgnNodesMap bodyR []) | False => pure Nothing
  -- Escape check MUST precede buildProjDagST so escaping arrays never allocate projection DAGs.
  let isLin = case columns of LinearColumns => True; IndexedColumns => False
  Just (views, reads, rawStores, drops, dups) <- checkCandidateUsesST gi sc nd isLin fp | Nothing => pure Nothing
  Right bDag <- buildProjDagST gi (BodyScope bodyR) result fp | Left _ => pure Nothing
  Just stores <- mapStrictST (\(sid, home, idxId, valId) => do
    Right sDag <- buildProjDagST gi StoreScope valId fp | Left _ => pure Nothing
    pure (Just (MkStoreInfo sid home idxId sDag))) rawStores | Nothing => pure Nothing
  pure (Just (MkSoAPlan nd.nodeId nd.home (AKBuild rank columns body exts exact bDag) fp views reads stores drops dups))

planFootprintST : STGraphIndex s -> SoAPlan -> ST s (RegionId, List UOpId, List UOpId)
planFootprintST gi plan = do
  let AKBuild _ _ body exts _ bDag = plan.arrKind
  bodyNodes <- lookupNatMapOr gi.rgnNodesMap body.rgnId []
  let writes = plan.rootId
            :: map (.nodeId) bodyNodes
            ++ map (.viewId) plan.views
            ++ concatMap (\r => r.readId :: map (.projNodeId) r.leaves ++ r.deadFields) plan.reads
            ++ concatMap (\st => st.storeId :: st.storeDag.peeledCons) plan.stores
            ++ map (.dropId) plan.drops
            ++ map (.dupId) plan.dups
      reads = exts
           ++ concatMap (.src) bodyNodes
           ++ bDag.cloneDeps
           ++ concatMap (.tailSrcs) plan.views
           ++ concatMap (.idxSrcs) plan.reads
           ++ concatMap (\st => st.idxId :: st.storeDag.cloneDeps) plan.stores
  pure (body.rgnId, writes, reads)

export
findDisjointSoAPlansST : Maybe LayoutTable -> List (Nat, List (List Ty)) -> STGraphIndex s -> Candidate -> ST s (List SoAPlan, Nat)
findDisjointSoAPlansST place sums gi c@(Build _ _ _ _ _ _ _ rest) = do
  sc <- newCheckScratchST gi.nodeCap
  claimedRgns <- newSTBitSet gi.rgnCap
  claimedWrite <- newSTBitSet gi.nodeCap
  claimedRead <- newSTBitSet gi.nodeCap
  let tryClaim : SoAPlan -> ST s Bool
      tryClaim plan = do
        (bodyR, writes, reads) <- planFootprintST gi plan
        let hasR = within gi.rgnCap bodyR
        rBusy <- ifST hasR (testBitST claimedRgns bodyR) (pure True)
        wBusy <- anyListST (\u => ifST (within gi.nodeCap u)
                                    (ifST !(testBitST claimedWrite u) (pure True) (testBitST claimedRead u))
                                    (pure False)) writes
        rdBusy <- anyListST (\u => ifST (within gi.nodeCap u) (testBitST claimedWrite u) (pure False)) reads
        if rBusy || wBusy || rdBusy then pure False else do
          setBitST claimedRgns bodyR
          forEachST writes (\u => whenST (within gi.nodeCap u) (setBitST claimedWrite u))
          forEachST reads (\u => whenST (within gi.nodeCap u) (setBitST claimedRead u))
          pure True
      scan : List SoAPlan -> Nat -> List UOpNode -> ST s (List SoAPlan, Nat)
      scan acc declined [] = pure (reverse acc, declined)
      scan acc declined (x :: xs) = case candidate sums x xs of
        Nothing => scan acc declined xs
        Just next => case !(tryPlan place gi sc next) of
          Nothing => scan acc (S declined) xs
          Just plan => ifST !(tryClaim plan) (scan (plan :: acc) declined xs) (scan acc declined xs)
  case !(tryPlan place gi sc c) of
    Nothing => scan [] 1 rest
    Just plan => ifST !(tryClaim plan) (scan [plan] 0 rest) (scan [] 0 rest)
