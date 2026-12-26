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

export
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
    -- All occurrences in one instruction share the current row head.
    forEachST nd.src (\u => modifyNatMap um u (\row => case row of
      Just users@(v :: _) => if v == nd.nodeId then row else Just (nd.nodeId :: users)
      _ => Just [nd.nodeId])))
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

-- Clonability depends on the definition and the body, never the column.
-- One worklist belongs to one candidate. Failure ends its entire scan.
canCloneWithoutConST : STGraphIndex s -> RegionId -> STWorklist UOpId s VisitOnce -> UOpId -> ST s Bool
canCloneWithoutConST gi bodyR wl startId = do
  okRef <- newSTRef True
  let enq : UOpId -> ST s ()
      enq v = ifST (within gi.nodeCap v) (do _ <- pushWorklist wl v; pure ()) (writeSTRef okRef False)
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
        case con.instr of InstCon _ _ FreshCell => pure (); _ => enq base
      _ => ifST (floatingRecipe nd) (forEachST nd.src enq) (writeSTRef okRef False)))
  readSTRef okRef

-- Stores consume existing values. A sliced builder must also be able
-- to clone each required recipe without retaining a boxed constructor.
data Source : (0 s : Type) -> Type where
  Stored : Source s
  Sliced : RegionId -> STWorklist UOpId s VisitOnce -> Source s

resolvePath : STGraphIndex s -> Source s -> Nat -> UOpId -> List Nat -> FlatTree -> ST s Bool
resolvePath _ _ Z _ _ _ = pure False
resolvePath gi Stored (S _) u [] tree = map (== Just (flatTreeTy tree)) (lookupValueTyST gi.nodeMap gi.argMap u)
resolvePath gi (Sliced r wl) (S _) u [] _ = canCloneWithoutConST gi r wl u
resolvePath gi source (S fuel) u path@(f :: rest) tree = do
  Just nd <- lookupNatMap gi.nodeMap u | Nothing => argumentPathST gi u path tree
  case (nd.instr, nd.src, source) of
    (InstCon sid 0 FreshCell, args, _) => do
      let FTSum tag ts = tree | _ => pure False
      True <- pure (sid == tag) | False => pure False
      let (Just v, Just (_, sub)) = (listNth f args, stepFieldList 0 f ts) | _ => pure False
      resolvePath gi source fuel v rest sub
    (_, _, Stored) => pure (pathUsesOnlySums path tree)
    (InstWhere, [cond, t, e], Sliced r wl) => do
      True <- pure (nd.home == r) | False => pure (pathUsesOnlySums path tree)
      True <- canCloneWithoutConST gi r wl cond | False => pure False
      True <- resolvePath gi source fuel t path tree | False => pure False
      resolvePath gi source fuel e path tree
    (InstField sid 0 idx, [base], Sliced r wl) => do
      Just con <- lookupNatMap gi.nodeMap base | Nothing => project r wl
      let InstCon tag 0 FreshCell = con.instr | _ => project r wl
      True <- pure (sid == tag) | False => project r wl
      let Just child = listNth idx con.src | Nothing => pure False
      resolvePath gi source fuel child path tree
    (_, _, Sliced r wl) => project r wl
  where
    project : RegionId -> STWorklist UOpId s VisitOnce -> ST s Bool
    project r wl = ifST (pathUsesOnlySums path tree) (canCloneWithoutConST gi r wl u) (pure False)

bodyNodeClean : UOpId -> UOpId -> UOpNode -> Bool
bodyNodeClean rootId termId bn =
  not (elem rootId bn.src) &&
  (bn.nodeId == termId || floatingRecipe bn || case bn.instr of
    InstCon _ 0 FreshCell => True
    InstField _ 0 _ => True
    InstTag => True
    InstWhere => True
    _ => False)

export
extentLiteral : UOpNode -> Maybe Integer
extentLiteral nd = case nd.instr of
  InstConst (CBits W64 Signed raw) => Just (interpBits W64 Signed raw)
  _ => Nothing

export
literalExtentST : STMap UOpId s UOpNode -> UOpId -> ST s (Maybe Integer)
literalExtentST nodes u = map (>>= extentLiteral) (lookupNatMap nodes u)

-- An empty axis suppresses allocation of the remaining suffix.
export
fitsExtentsST : (UOpId -> ST s (Maybe Integer)) -> Integer -> List UOpId -> ST s Bool
fitsExtentsST _ capacity [] = pure (capacity > 0)
fitsExtentsST upper capacity (u :: us) = do
  Just k <- upper u | Nothing => pure False
  if k <= 0 then pure True
    else if k > capacity then pure False else fitsExtentsST upper (capacity `div` k) us

-- The first column must fail at the original extent before any body
-- executes. If its header or stride admits a larger count, require a
-- proven fit. A later column may never introduce a tighter limit.
preservesExtentST : {rank : Nat} -> STGraphIndex s -> Columns rank -> Ty -> Ty ->
                    List UOpId -> List SoAColumn -> ST s Bool
preservesExtentST _ _ _ _ _ [] = pure False
preservesExtentST gi layout arr el exts (c :: cs) = do
  let original = allocationLimit (arrayHeaderBytes arr) (tySize el)
      first = limit c
      capacity = foldl (\n, col => min n (limit col)) (min original first) cs
  ifST (first == original && capacity == original) (pure True)
       (fitsExtentsST (literalExtentST gi.nodeMap) capacity exts)
  where
    limit : SoAColumn -> Integer
    limit col = allocationLimit (arrayHeaderBytes (columnTy layout col.scalarTy)) (tySize col.scalarTy)

visitUsers : STGraphIndex s -> STRef s Bool -> UOpId -> (UOpId -> UOpNode -> ST s ()) -> ST s ()
visitUsers gi okRef sourceId visit = do
  users <- lookupNatMapOr gi.useMap sourceId []
  forEachST users (\u => do
    True <- readSTRef okRef | False => pure ()
    Just node <- lookupNatMap gi.nodeMap u | Nothing => writeSTRef okRef False
    visit u node)

checkElemUsesST : STGraphIndex s -> UOpId -> FlatTree -> ST s (Maybe (List LeafProjection, List UOpId))
checkElemUsesST gi elemId rootTree = do
  work <- newSTVec 16; ls <- newSTVec 8; ds <- newSTVec 8; okRef <- newSTRef True
  _ <- pushSTVec work (elemId, the Nat 0, rootTree)
  whileFuelST (S gi.nodeCap.size) (do
    True <- readSTRef okRef | False => pure False
    Just (curId, curBase, curTree) <- popSTVec work | Nothing => pure False
    visitUsers gi okRef curId (\uId, nd => do
      let (InstField sid 0 fidx, [srcId], FTSum tag _) = (nd.instr, nd.src, curTree) | _ => writeSTRef okRef False
      ifST (srcId /= curId || sid /= tag) (writeSTRef okRef False) (case stepFlatField curBase fidx curTree of
        Just (ProjLeaf colIdx sTy _) => ignore (pushSTVec ls (MkLeafProjection uId colIdx sTy))
        Just (ProjSub nextBase subT) => do
          _ <- pushSTVec work (uId, nextBase, subT)
          ignore (pushSTVec ds uId)
        Nothing => writeSTRef okRef False))
    pure True)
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
      writeSTRef qHead (S h)
      Just arr <- readSTVec work h | Nothing => pure False
      visitUsers gi okRef arr (\u, nd => do
        let reject = writeSTRef okRef False
            atRoot = \base => base == arr && arr == rootNd.nodeId
            readAt : Bool -> List UOpId -> ST s ()
            readAt load idxs = do
              Just (ls, ds) <- checkElemUsesST gi u fp.tree | Nothing => reject
              ignore (pushSTVec reads (MkElemReadInfo u arr load nd.home idxs ls ds))
        case inputs nd of
          FromNode (InstArrayView rank) (base :: off :: rest) exact =>
            ifST (base == arr && not (isLinearKind arrKind) && not (elem arr (off :: rest))) (do
              False <- testBitST vis u | True => pure ()
              setBitST vis u
              _ <- pushSTVec views (MkViewInfo u arr rank nd.home (off :: rest) exact)
              ignore (pushSTVec work u)) reject
          FromNode InstArrayIndex (base :: idxs) _ =>
            ifST (base == arr && not (isLinearKind arrKind) && not (elem arr idxs)) (readAt False idxs) reject
          FromNode InstLoad [base, idx] _ =>
            ifST (base == arr && isLinearKind arrKind && idx /= arr) (readAt True [idx]) reject
          FromNode InstStore [base, idx, val] _ =>
            ifST (atRoot base && isLinearKind arrKind && idx /= arr && val /= arr) (do
              True <- allListST (\col => resolvePath gi Stored cap1 val col.fieldPath fp.tree) fp.columns | False => reject
              ignore (pushSTVec stores (MkStoreInfo u nd.home idx val))) reject
          FromNode (InstDrop dk) [base] _ =>
            ifST (atRoot base && dk /= DropToken && dk /= DropMaybeToken)
                 (ignore (pushSTVec drops (MkDropInfo u nd.home dk))) reject
          FromNode InstDup [base] _ => ifST (atRoot base) (ignore (pushSTVec dups (MkDupInfo u nd.home))) reject
          _ => reject)
      pure True))
  ok <- readSTRef okRef; h <- readSTRef qHead; len <- lenSTVec work
  ifST (ok && h == len)
    (do vs <- toListSTVec views; rs <- toListSTVec reads; ss <- toListSTVec stores
        dr <- toListSTVec drops; dp <- toListSTVec dups
        pure (Just (MkSoAPlan rootNd.nodeId rootNd.home arrKind fp vs rs ss dr dp)))
    (pure Nothing)

-- Stop the cheap scan at the first flat product. The worker resumes
-- there with its parsed tree and counts declines without a second pass.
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
firstCandidate sums (n :: ns) = case candidate sums n ns of
  Just c => Just c
  Nothing => firstCandidate sums ns

tryPlan : STGraphIndex s -> Candidate -> ST s (Maybe SoAPlan)
tryPlan gi (Build nd rank columns bodyR exts exact fp _) = do
  True <- preservesExtentST gi columns nd.ty fp.rootTy exts fp.columns | False => pure Nothing
  Just body <- lookupNatMap gi.rgnMap bodyR | Nothing => pure Nothing
  True <- pure (body.kind == RgnArrayBody && body.parent == Just nd.home && length body.args == rank)
    | False => pure Nothing
  [] <- lookupNatMapOr gi.childMap bodyR [] | _ => pure Nothing
  Just term <- lookupNatMap gi.nodeMap body.term | Nothing => pure Nothing
  let (InstReturn, [result]) = (term.instr, term.src) | _ => pure Nothing
  nodes <- lookupNatMapOr gi.rgnNodesMap bodyR []
  True <- pure (all (bodyNodeClean nd.nodeId body.term) nodes) | False => pure Nothing
  wl <- newVisitWorklist gi.nodeCap
  let fits = \col => resolvePath gi (Sliced bodyR wl) (S gi.nodeCap.size) result col.fieldPath fp.tree
  True <- allListST fits fp.columns | False => pure Nothing
  checkCandidateST gi nd (AKBuild rank columns body result exts exact) fp

export
findFirstSoAPlanST : List (Nat, List (List Ty)) -> STGraphIndex s -> Candidate -> ST s (Maybe SoAPlan, Nat)
findFirstSoAPlanST sums gi c@(Build _ _ _ _ _ _ _ rest) = do
  Nothing <- tryPlan gi c | Just plan => pure (Just plan, 0)
  scan 1 rest
  where
    scan : Nat -> List UOpNode -> ST s (Maybe SoAPlan, Nat)
    scan n [] = pure (Nothing, n)
    scan n (x :: xs) = do
      let Just next = candidate sums x xs | Nothing => scan n xs
      Nothing <- tryPlan gi next | Just plan => pure (Just plan, 0)
      scan (S n) xs
