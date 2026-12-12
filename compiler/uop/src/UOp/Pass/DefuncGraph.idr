-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat `Linear.ST` graph compaction, region ancestry queries, and O(1)
||| closure-type / region-ID remapping primitives for `UOp.Pass.Defunc`.
module UOp.Pass.DefuncGraph

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.DefuncTypes
import public UOp.Pass.InlineUtil
import public UOp.Pass.RewritePure
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

public export
isValueSubRegion : RegionKind -> Bool
isValueSubRegion RgnLambda     = True
isValueSubRegion RgnMemo       = True
isValueSubRegion RgnArrayBody  = True
isValueSubRegion RgnRangeBody  = True
isValueSubRegion RgnReduceBody = True
isValueSubRegion RgnUpdateBody = True
isValueSubRegion _             = False

public export
zipPairs : List a -> List b -> List (a, b)
zipPairs [] _ = []
zipPairs _ [] = []
zipPairs (x :: xs) (y :: ys) = (x, y) :: zipPairs xs ys

public export
takeNat : Nat -> List a -> List a
takeNat Z     _         = []
takeNat _     []        = []
takeNat (S k) (x :: xs) = x :: takeNat k xs

public export
dropNat : Nat -> List a -> List a
dropNat Z     xs        = xs
dropNat _     []        = []
dropNat (S k) (_ :: xs) = dropNat k xs

public export
indexFrom : Nat -> List a -> List (Nat, a)
indexFrom _ []        = []
indexFrom i (x :: xs) = (i, x) :: indexFrom (S i) xs

public export
maxNodeCap : List UOpNode -> Nat
maxNodeCap = foldl (\m, nd => max m (S nd.nodeId)) 0

public export
maxRgnCap : List RegionNode -> Nat
maxRgnCap = foldl (\m, rn => max m (S rn.rgnId)) 0

public export
requireRemapST : STRef s (Maybe String) -> String -> STTable s Nat -> Nat -> ST s Nat
requireRemapST errRef kind tbl x = do
  mv <- lookupST tbl x
  case mv of
    Just y  => pure y
    Nothing => do
      prev <- readSTRef errRef
      whenST (isNothing prev)
        (writeSTRef errRef (Just ("stale " ++ kind ++ " handle #" ++ show x ++ " after remapping")))
      pure x

public export
loadNodeTableST : List UOpNode -> ST s (STTable s UOpNode)
loadNodeTableST nds = do
  tbl <- newSTTable (maxNodeCap nds)
  forEachST nds (\nd => insertST tbl nd.nodeId nd)
  pure tbl

public export
loadRgnTableST : List RegionNode -> ST s (STTable s RegionNode)
loadRgnTableST rgns = do
  tbl <- newSTTable (maxRgnCap rgns)
  forEachST rgns (\rn => insertST tbl rn.rgnId rn)
  pure tbl

mutual
  public export
  rewriteClosureTyST : STTable s Nat -> Ty -> ST s Ty
  rewriteClosureTyST c2s t =
    ifST (not (tyHasClosure t)) (pure t) $
      case t of
        TClosure cid => do ms <- lookupST c2s cid; pure (case ms of Just sid => TSum sid; Nothing => TClosure cid)
        TProd xs     => do xs' <- rewriteClosureTyListST c2s xs; pure (TProd xs')
        TArray r a   => do a' <- rewriteClosureTyST c2s a; pure (TArray r a')
        TLArray r a  => do a' <- rewriteClosureTyST c2s a; pure (TLArray r a')
        TIORef a     => do a' <- rewriteClosureTyST c2s a; pure (TIORef a')
        TIOArray a   => do a' <- rewriteClosureTyST c2s a; pure (TIOArray a')
        TMemo a      => do a' <- rewriteClosureTyST c2s a; pure (TMemo a')
        THolePtr a   => do a' <- rewriteClosureTyST c2s a; pure (THolePtr a')
        TVec n a     => do a' <- rewriteClosureTyST c2s a; pure (TVec n a')
        other        => pure other

  public export
  rewriteClosureTyListST : STTable s Nat -> List Ty -> ST s (List Ty)
  rewriteClosureTyListST _ [] = pure []
  rewriteClosureTyListST c2s (t :: ts) = do
    t' <- rewriteClosureTyST c2s t
    ts' <- rewriteClosureTyListST c2s ts
    pure (t' :: ts')

public export
regionDepthST : Nat -> STTable s RegionNode -> RegionId -> ST s Nat
regionDepthST limit rm start = do
  mr <- lookupST rm start
  case mr of
    Nothing => pure 0
    Just rn => do
      curRef <- newSTRef rn.parent
      accRef <- newSTRef (the Nat 0)
      whileFuelST limit (do
        mp <- readSTRef curRef
        case mp of
          Nothing => pure False
          Just p  => do
            modifySTRef accRef S
            mpn <- lookupST rm p
            case mpn of
              Nothing => do writeSTRef curRef Nothing; pure False
              Just pn => do writeSTRef curRef pn.parent; pure True)
      readSTRef accRef

public export
isFnReturningRegionST : Nat -> RegionId -> STTable s RegionNode -> RegionId -> ST s Bool
isFnReturningRegionST limit rootR rm start = do
  curRef <- newSTRef (Just start)
  resRef <- newSTRef False
  whileFuelST limit (do
    mr <- readSTRef curRef
    case mr of
      Nothing => pure False
      Just r  => do
        mrn <- lookupST rm r
        case mrn of
          Nothing => do writeSTRef curRef Nothing; pure False
          Just rn =>
            ifST (isValueSubRegion rn.kind)
              (do writeSTRef curRef Nothing; pure False)
              (ifST (r == rootR)
                (do writeSTRef resRef True; writeSTRef curRef Nothing; pure False)
                (do writeSTRef curRef rn.parent; pure (isJust rn.parent))))
  readSTRef resRef

public export
inSameValueBodyST : Nat -> STTable s RegionNode -> RegionId -> RegionId -> ST s Bool
inSameValueBodyST limit rm bodyRgn start = do
  curRef <- newSTRef (Just start)
  resRef <- newSTRef False
  whileFuelST limit (do
    mr <- readSTRef curRef
    case mr of
      Nothing => pure False
      Just cur =>
        ifST (cur == bodyRgn)
          (do writeSTRef resRef True; writeSTRef curRef Nothing; pure False)
          (do mrn <- lookupST rm cur
              case mrn of
                Nothing => do writeSTRef curRef Nothing; pure False
                Just cr =>
                  ifST (isValueSubRegion cr.kind)
                    (do writeSTRef curRef Nothing; pure False)
                    (do writeSTRef curRef cr.parent; pure (isJust cr.parent))))
  readSTRef resRef

-- Domain-specific node rewrite helpers & checked `FnBuildST` graph builder

||| Rewrite a lifted `OpLambda` into its closure-sum constructor (`CAtom` for
||| zero-capture lambdas, `InstCon` for capturing lambdas), keeping `nd.ty`
||| as `TClosure cid` until global type rewriting.
public export
retargetLambdaToClosureCtor : Nat -> Nat -> Bool -> UOpNode -> UOpNode
retargetLambdaToClosureCtor sumId ctorId isZeroCap nd =
  if isZeroCap
    then rewriteNodeInstr (InstConst (CAtom sumId ctorId)) [] nd
    else rewriteNodeInstr (InstCon sumId ctorId 0) nd.src nd

||| Rewrite an `OpApply` node into a direct call to its closure family's dispatcher.
public export
rewriteApplyToCall : Nat -> String -> UOpNode -> UOpNode
rewriteApplyToCall dispIdx dispName nd =
  rewriteNodeInstr (InstCall dispIdx dispName) nd.src nd

||| Promote an `OpReturn` terminator into an `OpTailCall` to the dispatcher.
public export
promoteReturnToTailCall : Nat -> String -> List UOpId -> UOpNode -> UOpNode
promoteReturnToTailCall dispIdx dispName args nd =
  (mkTermNode nd.nodeId nd.flags TUnit nd.home args (InstTailCall dispIdx dispName)).node

||| Renumber a surviving `OpParam` slot while preserving its exact `OwnershipMode`.
public export
renumberParamSlot : Nat -> UOpNode -> UOpNode
renumberParamSlot idx nd =
  case nd.instr of
    InstParam _ m => rewriteNodeInstr (InstParam idx m) nd.src nd
    _             => nd

||| Update a capture-bearing `OpLambda` or `OpMemoDelay` after dead-capture pruning.
public export
pruneCaptureNode : List UOpId -> UOpNode -> UOpNode
pruneCaptureNode liveSrc nd =
  -- A captured suspension stays per-allocation even when its last field dies.
  let ins = case nd.instr of
              InstMemoDelay caf r => InstMemoDelay (caf && isNil nd.src) r
              other => other
  in rewriteNodeInstr ins liveSrc nd

||| Terminator node handle minted exclusively by terminator emitters on `FnBuildST`,
||| making non-terminator region terminators unrepresentable during synthesis.
export
data TermId : Type where
  MkTermId : UOpId -> TermId

export
record FnBuildST (0 s : Type) where
  constructor MkFnBuildST
  fnName   : String
  fnParams : List (Ty, OwnershipMode)
  fnRetTy  : Ty
  nextN    : STRef s UOpId
  nextR    : STRef s RegionId
  nodesVec : STVec s UOpNode
  rgnsVec  : STVec s RegionNode

export
newFnBuildST : String -> List (Ty, OwnershipMode) -> Ty -> ST s (FnBuildST s)
newFnBuildST nm ps rt = do
  nn <- newSTRef (the UOpId 0)
  nr <- newSTRef (the RegionId 1)
  nv <- newSTVec 16
  rv <- newSTVec 8
  pure (MkFnBuildST nm ps rt nn nr nv rv)

export
allocRegionIdST : FnBuildST s -> ST s RegionId
allocRegionIdST b = do
  rid <- readSTRef b.nextR
  writeSTRef b.nextR (S rid)
  pure rid

allocNodeIdST : FnBuildST s -> ST s UOpId
allocNodeIdST b = do
  nid <- readSTRef b.nextN
  writeSTRef b.nextN (S nid)
  pure nid

pushCheckedNodeST : FnBuildST s -> CheckedNode role -> ST s UOpId
pushCheckedNodeST b cn = do
  _ <- pushSTVec b.nodesVec cn.node
  pure cn.node.nodeId

export
emitParamST : FnBuildST s -> RegionId -> Nat -> Ty -> OwnershipMode -> ST s UOpId
emitParamST b h slot t m = do
  nid <- allocNodeIdST b
  pushCheckedNodeST b (mkParamNode nid t h slot m)

export
emitFieldST : FnBuildST s -> RegionId -> Nat -> Nat -> Nat -> Ty -> UOpId -> ST s UOpId
emitFieldST b h sid cid fidx fty cell = do
  nid <- allocNodeIdST b
  pushCheckedNodeST b (mkPureNode nid 0 fty h [cell] (InstField sid cid fidx))

export
emitTagST : FnBuildST s -> RegionId -> UOpId -> ST s UOpId
emitTagST b h cell = do
  nid <- allocNodeIdST b
  pushCheckedNodeST b (mkPureNode nid 0 (TInt W32 Unsigned) h [cell] InstTag)

export
emitTailCallTermST : FnBuildST s -> RegionId -> Nat -> String -> List UOpId -> ST s TermId
emitTailCallTermST b h fnIdx fnNm args = do
  nid <- allocNodeIdST b
  map MkTermId (pushCheckedNodeST b (mkTermNode nid 0 TUnit h args (InstTailCall fnIdx fnNm)))

export
emitSwitchTermST : FnBuildST s -> RegionId -> UOpId -> List (Integer, RegionId) -> RegionId -> ST s TermId
emitSwitchTermST b h scrut arms defR = do
  nid <- allocNodeIdST b
  map MkTermId (pushCheckedNodeST b (mkTermNode nid 0 TUnit h [scrut] (InstSwitch arms defR)))

export
emitCrashTermST : FnBuildST s -> RegionId -> CrashCause -> Loc -> ST s TermId
emitCrashTermST b h cause loc = do
  nid <- allocNodeIdST b
  map MkTermId (pushCheckedNodeST b (mkTermNode nid 0 TUnit h [] (InstCrash cause loc)))

export
emitUnreachableTermST : FnBuildST s -> RegionId -> ST s TermId
emitUnreachableTermST b h = do
  nid <- allocNodeIdST b
  map MkTermId (pushCheckedNodeST b (mkTermNode nid 0 TUnit h [] (InstUnreachable True)))

export
addRootRegionST : FnBuildST s -> RegionId -> List UOpId -> List UOpId -> TermId -> ST s ()
addRootRegionST b rid ps ss (MkTermId tm) = do
  _ <- pushSTVec b.rgnsVec (mkRootRegion rid ps ss tm)
  pure ()

export
addChildRegionST : FnBuildST s -> RegionId -> RegionId -> RegionKind ->
                   List UOpId -> List UOpId -> TermId -> ST s ()
addChildRegionST b rid par knd ps ss (MkTermId tm) = do
  _ <- pushSTVec b.rgnsVec (mkChildRegion rid par knd ps ss tm)
  pure ()

export
finishFnBuildST : FnBuildST s -> RegionId -> ST s FnGraph
finishFnBuildST b rootR = do
  nds <- toListSTVec b.nodesVec
  rgs <- toListSTVec b.rgnsVec
  pure (MkFnGraph b.fnName b.fnParams b.fnRetTy rootR nds rgs)

||| Remap a single node's ID, home region, operand IDs, and instruction child
||| regions while checking every handle against `nMap`/`rMap`.
public export
remapNodeCheckedST : STRef s (Maybe String) -> STTable s Nat -> STTable s Nat ->
                     UOpId -> UOpNode -> ST s UOpNode
remapNodeCheckedST errRef nMap rMap newId nd = do
  let reqN = requireRemapST errRef "node" nMap
      reqR = requireRemapST errRef "region" rMap
  h'    <- reqR nd.home
  ss'   <- mapListST reqN nd.src
  instr <- traverseInstrRegions reqR nd.instr
  pure (MkUOpNode newId nd.flags nd.ty h' ss' instr)

||| Remap a single region's ID, parent, surviving params, surviving statements,
||| and terminator while checking every handle against `nMap`/`rMap`.
public export
remapRegionCheckedST : STRef s (Maybe String) -> STTable s Nat -> STTable s Nat ->
                       RegionId -> Maybe RegionId -> RegionKind ->
                       (UOpId -> ST s Bool) -> (UOpId -> ST s Bool) ->
                       RegionNode -> ST s RegionNode
remapRegionCheckedST errRef nMap rMap newId par' knd' skipParam skipStmt rn = do
  let reqN = requireRemapST errRef "node" nMap
  psAcc <- newSTRef (the (List UOpId) [])
  forEachST rn.params (\u => do
    sk <- skipParam u
    unlessST sk (do u' <- reqN u; modifySTRef psAcc (u' ::)))
  stAcc <- newSTRef (the (List UOpId) [])
  forEachST rn.stmts (\u => do
    sk <- skipStmt u
    unlessST sk (do u' <- reqN u; modifySTRef stAcc (u' ::)))
  tm' <- reqN rn.term
  psRev <- readSTRef psAcc
  stRev <- readSTRef stAcc
  pure (MkRegionNode newId par' knd' (reverse psRev) (reverse stRev) tm')

||| Compact surviving nodes and regions densely (`0..N'-1`, `0..R'-1`) while
||| verifying that no surviving node, region, instruction, or root references
||| a removed/stale node or region handle.
public export
compactFnGraphCheckedST : FnGraph -> STBitSet s -> STBitSet s -> ST s (Either String FnGraph)
compactFnGraphCheckedST fg rmNodeBits rmRgnBits = do
  rMap <- newSTTable (maxRgnCap fg.regions)
  nMap <- newSTTable (maxNodeCap fg.nodes)
  errRef <- newSTRef (the (Maybe String) Nothing)
  keptRgns <- newSTVec (length fg.regions)
  keptNodes <- newSTVec (length fg.nodes)
  nextR <- newSTRef (the Nat 0)
  nextN <- newSTRef (the Nat 0)
  forEachST fg.regions (\rn => do
    rm <- testBitST rmRgnBits rn.rgnId
    unlessST rm (do
      nid <- readSTRef nextR; insertST rMap rn.rgnId nid
      _ <- pushSTVec keptRgns (nid, rn); writeSTRef nextR (S nid)))
  forEachST fg.nodes (\nd => do
    rm <- testBitST rmNodeBits nd.nodeId
    unlessST rm (do
      nid <- readSTRef nextN; insertST nMap nd.nodeId nid
      _ <- pushSTVec keptNodes (nid, nd); writeSTRef nextN (S nid)))
  kNodes <- toListSTVec keptNodes
  kRgns  <- toListSTVec keptRgns
  let reqR = requireRemapST errRef "region" rMap
      isRm = testBitST rmNodeBits
  outNodes <- newSTVec (length kNodes)
  forEachST kNodes (\(newId, nd) => do
    nd' <- remapNodeCheckedST errRef nMap rMap newId nd
    _ <- pushSTVec outNodes nd'; pure ())
  outRgns <- newSTVec (length kRgns)
  forEachST kRgns (\(newId, rn) => do
    p' <- case rn.parent of
            Nothing => pure Nothing
            Just p  => map Just (reqR p)
    rn' <- remapRegionCheckedST errRef nMap rMap newId p' rn.kind isRm isRm rn
    _ <- pushSTVec outRgns rn'
    pure ())
  newRoot <- reqR fg.root
  mErr <- readSTRef errRef
  case mErr of
    Just err => pure (Left ("compactFnGraph(" ++ fg.fnName ++ "): " ++ err))
    Nothing  => do
      nsOut <- toListSTVec outNodes
      rsOut <- toListSTVec outRgns
      pure (Right (MkFnGraph fg.fnName fg.params fg.retTy newRoot nsOut rsOut))
