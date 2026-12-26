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
import UOp.Op
import UOp.Types
import UOp.Pass.ArraysFuse
import UOp.Pass.Layout
import UOp.Pass.STTables
import public UOp.Pass.SoAUnboxTypes

%hide Prelude.(>>)
%default total

-- 1. Parsed Rewrite Plan Representations

-- Keep the node's existing count proof when decomposing its operands.
data Inputs : Type where
  FromNode : (i : Instruction) -> (xs : List UOpId) -> (0 exact : Fits i xs) -> Inputs

inputs : UOpNode -> Inputs
inputs n = FromNode n.instr n.src (fixedArity n)

-- Products have no zero-filled allocation. Both layouts take their
-- coordinates and initial values from a checked builder.
public export
data Columns : Nat -> Type where
  IndexedColumns : Columns rank
  LinearColumns : Columns 1

export
columnTy : {rank : Nat} -> Columns rank -> Ty -> Ty
columnTy IndexedColumns ty = TArray rank ty
columnTy LinearColumns ty = TLArray 1 ty

public export
data ArrayKind : Type where
  AKBuild : (rank : Nat) -> Columns rank -> RegionNode -> UOpId -> (exts : List UOpId) ->
            (0 exact : rank = length exts) -> ArrayKind

isLinearKind : ArrayKind -> Bool
isLinearKind (AKBuild _ LinearColumns _ _ _ _) = True
isLinearKind (AKBuild _ IndexedColumns _ _ _ _) = False

columnShape : (rank : Nat) -> Ty -> Maybe (Columns rank, Ty)
columnShape 1 (TLArray 1 t) = Just (LinearColumns, t)
columnShape n (TArray k t) = guard (n == k) $> (IndexedColumns, t)
columnShape _ _ = Nothing

public export
record ViewInfo where
  constructor MkViewInfo
  viewId, parentArr : UOpId; outRank : Nat; home : RegionId; tailSrcs : List UOpId
  0 exact : S (S (outRank + outRank)) = S (length tailSrcs)

public export
record LeafProjection where
  constructor MkLeafProjection
  projNodeId : UOpId; colIdx : Nat; scalarTy : Ty

public export
record ElemReadInfo where
  constructor MkElemReadInfo
  readId, arrOrViewId : UOpId; isLoad : Bool; home : RegionId; idxSrcs : List UOpId
  leaves : List LeafProjection; deadFields : List UOpId

public export
record StoreInfo where
  constructor MkStoreInfo
  storeId : UOpId; home : RegionId; idxId, valId : UOpId

public export
record DropInfo where
  constructor MkDropInfo
  dropId : UOpId; home : RegionId; dropKind : DropKind

public export
record DupInfo where
  constructor MkDupInfo
  dupId : UOpId; home : RegionId

||| Parsed, escape-verified SoA transformation plan for one AoS root array.
public export
record SoAPlan where
  constructor MkSoAPlan
  rootId  : UOpId; homeRgn : RegionId; arrKind : ArrayKind; product : FlatProduct
  views   : List ViewInfo; reads : List ElemReadInfo; stores : List StoreInfo
  drops   : List DropInfo; dups : List DupInfo

-- 2. Flat `Linear.ST` Graph Index

public export
record STGraphIndex (0 s : Type) where
  constructor MkSTGraphIndex
  nodeCap         : Bound Definitions
  rgnCap          : Bound Regions
  nodeMap         : STMap UOpId s UOpNode
  rgnMap          : STMap RegionId s RegionNode
  useMap          : STMap UOpId s (List UOpId)
  childMap        : STMap RegionId s (List RegionId)
  rgnNodesMap     : STMap RegionId s (List UOpNode)
  argMap          : STMap UOpId s BlockArg

dedupIds : List UOpId -> List UOpId
dedupIds [] = []
dedupIds (x :: xs) = if elem x xs then dedupIds xs else x :: dedupIds xs

public export
buildGraphIndexST : FnGraph -> ST s (STGraphIndex s)
buildGraphIndexST fg = do
  let nCap = definitionCapacity fg
      rCap = regionCapacity fg
  nm <- newSTNatMap nCap; rm <- newSTNatMap rCap
  um <- newSTNatMap nCap; cm <- newSTNatMap rCap
  rnm <- newSTNatMap rCap; args <- argumentTableST nCap fg.regions
  forEachST fg.nodes (\nd => do
    insertNatMap nm nd.nodeId nd
    consNatMap rnm nd.home nd
    forEachST (dedupIds nd.src) (\u => consNatMap um u nd.nodeId))
  forEachST fg.regions (\rn => do
    insertNatMap rm rn.rgnId rn
    whenJustST rn.parent (\p => consNatMap cm p rn.rgnId))
  pure (MkSTGraphIndex nCap rCap nm rm um cm rnm args)

-- 3. Candidate Discovery, Body Cleanliness & Escape Analysis

pathUsesOnlySums : List Nat -> FlatTree -> Bool
pathUsesOnlySums []        _            = True
pathUsesOnlySums (f :: fs) (FTSum _ ts) = maybe False (\(_, sub) => pathUsesOnlySums fs sub) (stepFieldList 0 f ts)
pathUsesOnlySums _         _            = False

-- A structural argument has no instruction to peel. Its type must
-- establish the same product before the slicer emits a field chain.
argumentPathST : STGraphIndex s -> UOpId -> List Nat -> FlatTree -> ST s Bool
argumentPathST gi u path tree = do
  Just a <- lookupNatMap gi.argMap u | Nothing => pure False
  pure (a.argTy == flatTreeTy tree && pathUsesOnlySums path tree)

||| Verify that cloning `startId` inside `bodyR` reaches zero un-eliminated `OpCon`
||| nodes (simplifying `OpField(OpCon)` and `OpTag(OpCon)` on the fly).
canCloneWithoutConST : STGraphIndex s -> RegionId -> UOpId -> ST s Bool
canCloneWithoutConST gi bodyR startId = do
  wl <- newVisitWorklist gi.nodeCap; okRef <- newSTRef True
  let enq : UOpId -> ST s ()
      enq v = ifST (within gi.nodeCap v) (do _ <- pushWorklist wl v; pure ()) (writeSTRef okRef False)
  enq startId
  drainVisitOnce wl (\u => do
    ok <- readSTRef okRef
    whenST ok (do
      mnd <- lookupNatMap gi.nodeMap u
      case mnd of
        Nothing => do known <- containsNatMap gi.argMap u; unlessST known (writeSTRef okRef False)
        Just nd => whenST (nd.home == bodyR) (case (nd.instr, nd.src) of
          (InstField sid 0 fidx, [baseId]) => do
            mbnd <- lookupNatMap gi.nodeMap baseId
            case mbnd of
              Nothing => enq baseId
              Just bnd => case bnd.instr of
                InstCon sid' 0 FreshCell =>
                  ifST (sid == sid') (maybe (writeSTRef okRef False) enq (listNth fidx bnd.src)) (enq baseId)
                _ => enq baseId
          (InstTag, [baseId]) => do
            mbnd <- lookupNatMap gi.nodeMap baseId
            case mbnd of
              Nothing => enq baseId
              Just bnd => case bnd.instr of InstCon _ _ FreshCell => pure (); _ => enq baseId
          _ => ifST (floatingRecipe nd) (forEachST nd.src enq) (writeSTRef okRef False))))
  readSTRef okRef

||| Verify that leaf path `path` resolves from `curId` inside `bodyR` with zero
||| surviving `OpCon` nodes in the sliced column body.
canResolveBodyPathST : STGraphIndex s -> RegionId -> Nat -> UOpId -> List Nat -> FlatTree -> ST s Bool
canResolveBodyPathST _ _ Z _ _ _ = pure False
canResolveBodyPathST gi bodyR (S fuel) curId [] _ = canCloneWithoutConST gi bodyR curId
canResolveBodyPathST gi bodyR (S fuel) curId path@(f :: rest) curTree = do
  mnd <- lookupNatMap gi.nodeMap curId
  case mnd of
    Nothing => argumentPathST gi curId path curTree
    Just nd => case (nd.instr, nd.src) of
      (InstCon sid 0 FreshCell, args) => case curTree of
        FTSum sid' ts => ifST (sid == sid')
          (case (listNth f args, stepFieldList 0 f ts) of
            (Just childId, Just (_, subT)) => canResolveBodyPathST gi bodyR fuel childId rest subT
            _ => pure False)
          (pure False)
        _ => pure False
      (InstWhere, [condId, tId, eId]) =>
        ifST (nd.home == bodyR)
          (do cOk <- canCloneWithoutConST gi bodyR condId
              ifST (not cOk) (pure False) (do
                tOk <- canResolveBodyPathST gi bodyR fuel tId path curTree
                ifST (not tOk) (pure False) (canResolveBodyPathST gi bodyR fuel eId path curTree)))
          (pure (pathUsesOnlySums path curTree))
      (InstField sid 0 f0, [baseId]) => do
        mbnd <- lookupNatMap gi.nodeMap baseId
        case mbnd of
          Nothing => project
          Just bnd => case bnd.instr of
            InstCon sid' 0 FreshCell =>
              ifST (sid == sid')
                (maybe (pure False) (\fArg => canResolveBodyPathST gi bodyR fuel fArg path curTree) (listNth f0 bnd.src))
                project
            _ => project
      _ => project
  where
    project : ST s Bool
    project = ifST (pathUsesOnlySums path curTree) (canCloneWithoutConST gi bodyR curId) (pure False)

canResolveStorePathST : STGraphIndex s -> Nat -> UOpId -> List Nat -> FlatTree -> ST s Bool
canResolveStorePathST _ Z _ _ _ = pure False
canResolveStorePathST gi (S _) u [] tree = do
  ty <- lookupValueTyST gi.nodeMap gi.argMap u
  pure (ty == Just (flatTreeTy tree))
canResolveStorePathST gi (S fuel) curId path@(f :: rest) curTree = do
  mnd <- lookupNatMap gi.nodeMap curId
  case mnd of
    Nothing => argumentPathST gi curId path curTree
    Just nd => case (nd.instr, nd.src) of
      (InstCon sid 0 FreshCell, args) => case curTree of
        FTSum sid' ts => ifST (sid == sid')
          (case (listNth f args, stepFieldList 0 f ts) of
            (Just childId, Just (_, subT)) => canResolveStorePathST gi fuel childId rest subT
            _ => pure False)
          (pure False)
        _ => pure False
      _ => pure (pathUsesOnlySums path curTree)

allST : (a -> ST s Bool) -> List a -> ST s Bool
allST _ [] = pure True
allST p (x :: xs) = do b <- p x; ifST b (allST p xs) (pure False)

bodyNodeClean : UOpId -> UOpId -> UOpNode -> Bool
bodyNodeClean rootId termId bn =
  not (elem rootId bn.src) &&
  (bn.nodeId == termId || floatingRecipe bn || case bn.instr of
    InstCon _ 0 FreshCell => True
    InstField _ 0 _ => True
    InstTag => True
    InstWhere => True
    _ => False)

-- The first column must fail at the original extent before any body
-- executes. If its header or stride admits a larger count, require a
-- proven fit. A later column may never introduce a tighter limit.
preservesExtentST : {rank : Nat} -> STGraphIndex s -> Columns rank -> Ty -> Ty ->
                    List UOpId -> List SoAColumn -> ST s Bool
preservesExtentST _ _ _ _ _ [] = pure False
preservesExtentST gi layout arr el exts (c :: cs) = do
  let original = allocationLimit (arrayHeaderBytes arr) (tySize el)
      first = limit c
      capacity = foldl (\n, col => min n (limit col)) original (c :: cs)
  ifST (first == original && capacity == original) (pure True)
       (fitsExtentsST (literalExtentST gi.nodeMap) capacity exts)
  where
    limit : SoAColumn -> Integer
    limit col = allocationLimit (arrayHeaderBytes (columnTy layout col.scalarTy)) (tySize col.scalarTy)

classifyRootCandidateST : List (Nat, List (List Ty)) -> STGraphIndex s -> UOpNode -> ST s (Maybe (ArrayKind, FlatProduct))
classifyRootCandidateST sums gi nd = do
  let FromNode (InstArrayBuild rank bodyR) exts exact = inputs nd | _ => pure Nothing
  let Just (columns, ty) = columnShape rank nd.ty | _ => pure Nothing
  let Just fp = classifyFlatProduct sums ty | _ => pure Nothing
  True <- preservesExtentST gi columns nd.ty ty exts fp.columns | False => pure Nothing
  Just body <- lookupNatMap gi.rgnMap bodyR | Nothing => pure Nothing
  True <- pure (body.kind == RgnArrayBody && body.parent == Just nd.home && length body.args == rank)
    | False => pure Nothing
  [] <- lookupNatMapOr gi.childMap bodyR [] | _ => pure Nothing
  Just term <- lookupNatMap gi.nodeMap body.term | Nothing => pure Nothing
  let (InstReturn, [result]) = (term.instr, term.src) | _ => pure Nothing
  nodes <- lookupNatMapOr gi.rgnNodesMap bodyR []
  True <- pure (all (bodyNodeClean nd.nodeId body.term) nodes) | False => pure Nothing
  let fits = \col => canResolveBodyPathST gi bodyR (S gi.nodeCap.size) result col.fieldPath fp.tree
  ok <- allST fits fp.columns
  pure (guard ok $> (AKBuild rank columns body result exts exact, fp))

public export isRawFlatProductArrayNode : List (Nat, List (List Ty)) -> UOpNode -> Bool
isRawFlatProductArrayNode sums nd = case nd.instr of
  InstArrayBuild rank _ => isJust (columnShape rank nd.ty >>= classifyFlatProduct sums . snd)
  _ => False

checkElemUsesST : STGraphIndex s -> UOpId -> FlatTree -> ST s (Maybe (List LeafProjection, List UOpId))
checkElemUsesST gi elemId rootTree = do
  work <- newSTVec 16; ls <- newSTVec 8; ds <- newSTVec 8; okRef <- newSTRef True
  _ <- pushSTVec work (elemId, the Nat 0, rootTree)
  whileFuelST (S gi.nodeCap.size) (do
    ok <- readSTRef okRef
    ifST (not ok) (pure False) (do
      mw <- popSTVec work
      case mw of
        Nothing => pure False
        Just (curId, curBase, curTree) => do
          users <- lookupNatMapOr gi.useMap curId []
          forEachST users (\uId => do
            ok1 <- readSTRef okRef
            whenST ok1 (do
              mfNd <- lookupNatMap gi.nodeMap uId
              case mfNd of
                Nothing => writeSTRef okRef False
                Just fNd => case (fNd.instr, fNd.src, curTree) of
                  (InstField sid 0 fidx, [srcId], FTSum sid' _) =>
                    ifST (srcId /= curId || sid /= sid') (writeSTRef okRef False) (case stepFlatField curBase fidx curTree of
                      Just (ProjLeaf colIdx sTy _) => do _ <- pushSTVec ls (MkLeafProjection uId colIdx sTy); pure ()
                      Just (ProjSub nextBase subT) => do _ <- pushSTVec work (uId, nextBase, subT); _ <- pushSTVec ds uId; pure ()
                      Nothing => writeSTRef okRef False)
                  _ => writeSTRef okRef False))
          pure True))
  ok <- readSTRef okRef; rem <- lenSTVec work
  ifST (ok && rem == 0 && !(lenSTVec ls) > 0) (do lList <- toListSTVec ls; dList <- toListSTVec ds; pure (Just (lList, dList))) (pure Nothing)

checkCandidateST : STGraphIndex s -> UOpNode -> ArrayKind -> FlatProduct -> ST s (Maybe SoAPlan)
checkCandidateST gi rootNd arrKind fp = do
  vis <- newSTBitSet gi.nodeCap; setBitST vis rootNd.nodeId
  work <- newSTVec 16; _ <- pushSTVec work rootNd.nodeId; qHead <- newSTRef (the Nat 0)
  views <- newSTVec 8; reads <- newSTVec 16; stores <- newSTVec 8
  drops <- newSTVec 4; dups <- newSTVec 4; okRef <- newSTRef True
  let cap1 = S gi.nodeCap.size
  whileFuelST cap1 (do
    ok <- readSTRef okRef; h <- readSTRef qHead; len <- lenSTVec work
    ifST (not ok || h >= len) (pure False) (do
      writeSTRef qHead (S h); mCur <- readSTVec work h
      case mCur of
        Nothing => pure False
        Just curArrId => do
          users <- lookupNatMapOr gi.useMap curArrId []
          forEachST users (\uId => do
            ok1 <- readSTRef okRef
            whenST ok1 (do
              muNd <- lookupNatMap gi.nodeMap uId
              case muNd of
                Nothing => writeSTRef okRef False
                Just uNd => case inputs uNd of
                  FromNode (InstArrayView outRk) (base :: off :: tailRest) exact =>
                    ifST (base == curArrId && not (isLinearKind arrKind) && not (elem curArrId (off :: tailRest)))
                      (do seen <- testBitST vis uId
                          unlessST seen (do setBitST vis uId; _ <- pushSTVec views (MkViewInfo uId curArrId outRk uNd.home (off :: tailRest) exact); _ <- pushSTVec work uId; pure ()))
                      (writeSTRef okRef False)
                  FromNode InstArrayIndex (base :: idxs) _ =>
                    ifST (base == curArrId && not (isLinearKind arrKind) && not (elem curArrId idxs))
                      (do mu <- checkElemUsesST gi uId fp.tree
                          case mu of Nothing => writeSTRef okRef False; Just (ls, ds) => do _ <- pushSTVec reads (MkElemReadInfo uId curArrId False uNd.home idxs ls ds); pure ())
                      (writeSTRef okRef False)
                  FromNode InstLoad [base, idx] _ =>
                    ifST (base == curArrId && isLinearKind arrKind && idx /= curArrId)
                      (do mu <- checkElemUsesST gi uId fp.tree
                          case mu of Nothing => writeSTRef okRef False; Just (ls, ds) => do _ <- pushSTVec reads (MkElemReadInfo uId curArrId True uNd.home [idx] ls ds); pure ())
                      (writeSTRef okRef False)
                  FromNode InstStore [base, idx, val] _ =>
                    ifST (base == curArrId && curArrId == rootNd.nodeId && isLinearKind arrKind && idx /= curArrId && val /= curArrId)
                      (do sOk <- allST (\col => canResolveStorePathST gi cap1 val col.fieldPath fp.tree) fp.columns
                          ifST sOk (do _ <- pushSTVec stores (MkStoreInfo uId uNd.home idx val); pure ()) (writeSTRef okRef False))
                      (writeSTRef okRef False)
                  FromNode (InstDrop dk) [base] _ =>
                    ifST (base == curArrId && curArrId == rootNd.nodeId && dk /= DropToken && dk /= DropMaybeToken)
                      (do _ <- pushSTVec drops (MkDropInfo uId uNd.home dk); pure ()) (writeSTRef okRef False)
                  FromNode InstDup [base] _ =>
                    ifST (base == curArrId && curArrId == rootNd.nodeId)
                      (do _ <- pushSTVec dups (MkDupInfo uId uNd.home); pure ()) (writeSTRef okRef False)
                  _ => writeSTRef okRef False))
          pure True))
  ok <- readSTRef okRef; h <- readSTRef qHead; len <- lenSTVec work
  ifST (ok && h == len)
    (do vs <- toListSTVec views; rs <- toListSTVec reads; ss <- toListSTVec stores
        dr <- toListSTVec drops; dp <- toListSTVec dups
        pure (Just (MkSoAPlan rootNd.nodeId rootNd.home arrKind fp vs rs ss dr dp)))
    (pure Nothing)

||| Locate the first SoA-eligible candidate array in `fg`, or count declined flat-product arrays.
public export
findFirstSoAPlanST : List (Nat, List (List Ty)) -> FnGraph -> STGraphIndex s -> ST s (Maybe SoAPlan, Nat)
findFirstSoAPlanST sums fg gi = scan fg.nodes
  where
    scan : List UOpNode -> ST s (Maybe SoAPlan, Nat)
    scan [] = pure (Nothing, length (filter (isRawFlatProductArrayNode sums) fg.nodes))
    scan (nd :: ns) = do
      mc <- classifyRootCandidateST sums gi nd
      case mc of
        Nothing => scan ns
        Just (ak, fp) => do
          mp <- checkCandidateST gi nd ak fp
          case mp of Just plan => pure (Just plan, 0); Nothing => scan ns
