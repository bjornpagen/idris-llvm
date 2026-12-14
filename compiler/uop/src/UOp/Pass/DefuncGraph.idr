-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat `Linear.ST` graph compaction, region ancestry queries, and O(1)
||| closure-type / region-ID remapping primitives for `UOp.Pass.Defunc`.
module UOp.Pass.DefuncGraph

import Data.DPair
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.DefuncTypes
import public UOp.Pass.InlineGraph
import public UOp.Pass.RewritePure
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

public export
indexFrom : Nat -> List a -> List (Nat, a)
indexFrom _ []        = []
indexFrom i (x :: xs) = (i, x) :: indexFrom (S i) xs

-- Both conversions run this traversal. A successful return carries
-- the postcondition of the actual table lookup, not of a model map.
public export
data Closing : Type -> CloseStage -> Type where
  Dispatch : STTable s ResolvedFamily -> Closing s Functions
  Suspend : (Ty -> ST s Nat) -> Closing s Suspensions

Closed : CloseStage -> Type
Closed k = Subset Ty (\t => closedTy k t = True)

mutual
  convert : Closing s k -> Ty -> ST s (Maybe (Closed k))
  convert (Dispatch families) (TClosure cid) = do
    Just fam <- lookupST families cid | _ => pure Nothing
    pure (Just (Element (TSum fam.sumId) Refl))
  convert (Suspend _) (TClosure _) = pure Nothing
  convert env@(Dispatch _) (TMemo t) = do
    Just (Element a ok) <- convert env t | _ => pure Nothing
    pure (Just (Element (TMemo a) ok))
  convert env@(Suspend family) (TMemo t) = do
    Just (Element a _) <- convert env t | _ => pure Nothing
    sid <- family a
    pure (Just (Element (TIORef (TSum sid)) Refl))
  convert env (TProd ts) = do
    Just (Element xs ok) <- convertList env ts | _ => pure Nothing
    pure (Just (Element (TProd xs) ok))
  convert env (TArray r t) = do
    Just (Element a ok) <- convert env t | _ => pure Nothing
    pure (Just (Element (TArray r a) ok))
  convert env (TLArray r t) = do
    Just (Element a ok) <- convert env t | _ => pure Nothing
    pure (Just (Element (TLArray r a) ok))
  convert env (TIORef t) = do
    Just (Element a ok) <- convert env t | _ => pure Nothing
    pure (Just (Element (TIORef a) ok))
  convert env (TIOArray t) = do
    Just (Element a ok) <- convert env t | _ => pure Nothing
    pure (Just (Element (TIOArray a) ok))
  convert env (TVec n t) = do
    Just (Element a ok) <- convert env t | _ => pure Nothing
    pure (Just (Element (TVec n a) ok))
  convert env (THolePtr t) = do
    Just (Element a ok) <- convert env t | _ => pure Nothing
    pure (Just (Element (THolePtr a) ok))
  convert _ t@TUnit = pure (Just (Element t Refl))
  convert _ t@TBool = pure (Just (Element t Refl))
  convert _ t@(TInt _ _) = pure (Just (Element t Refl))
  convert _ t@TF64 = pure (Just (Element t Refl))
  convert _ t@TChar = pure (Just (Element t Refl))
  convert _ t@TBig = pure (Just (Element t Refl))
  convert _ t@TStr = pure (Just (Element t Refl))
  convert _ t@TBuilder = pure (Just (Element t Refl))
  convert _ t@THandle = pure (Just (Element t Refl))
  convert _ t@(TSum _) = pure (Just (Element t Refl))
  convert _ t@TBuffer = pure (Just (Element t Refl))
  convert _ t@TReuseTok = pure (Just (Element t Refl))
  convert _ t@(TForeign _) = pure (Just (Element t Refl))
  convert _ t@TF32 = pure (Just (Element t Refl))
  convert _ t@TF16 = pure (Just (Element t Refl))
  convert _ t@TBF16 = pure (Just (Element t Refl))
  convert _ t@TF8E4M3 = pure (Just (Element t Refl))
  convert _ t@TF8E5M2 = pure (Just (Element t Refl))
  convert _ t@(TPacked4 _) = pure (Just (Element t Refl))

  convertList : Closing s k -> List Ty ->
                ST s (Maybe (Subset (List Ty) (\ts => closedTys k ts = True)))
  convertList env [] = pure (Just (Element [] Refl))
  convertList env (t :: ts) = do
    Just (Element a ok) <- convert env t | _ => pure Nothing
    Just (Element rest good) <- convertList env ts | _ => pure Nothing
    pure (Just (Element (a :: rest) (rewrite ok in good)))

export
closeType : Closing s k -> Ty -> ST s (Maybe Ty)
closeType env ty = do
  Just (Element t _) <- convert env ty | _ => pure Nothing
  pure (Just t)

export
closeRegions : Closing s k -> List RegionNode -> ST s (Maybe (List RegionNode))
closeRegions env = mapStrictST (\r => do
  Just args <- mapStrictST (\a => do
    Just t <- closeType env a.argTy | _ => pure Nothing
    pure (Just ({argTy := t} a))) r.args | _ => pure Nothing
  pure (Just ({args := args} r)))

export
closeSum : Closing s k -> (Nat, List (List Ty)) -> ST s (Maybe (Nat, List (List Ty)))
closeSum env (sid, cs) = do
  Just rows <- mapStrictST (\fields => do
    Just (Element ts _) <- convertList env fields | _ => pure Nothing
    pure (Just ts)) cs | _ => pure Nothing
  pure (Just (sid,rows))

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
            ifST (isValueSubRgnKind rn.kind)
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
                  ifST (isValueSubRgnKind cr.kind)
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
    else rewriteNodeInstr (InstCon sumId ctorId FreshCell) nd.src nd

||| Rewrite an `OpApply` node into a direct call to its closure family's dispatcher.
public export
rewriteApplyToCall : Nat -> String -> UOpNode -> UOpNode
rewriteApplyToCall dispIdx dispName nd =
  rewriteNodeInstr (InstCall dispIdx dispName) nd.src nd

||| Promote an `OpReturn` terminator into an `OpTailCall` to the dispatcher.
public export
promoteReturnToTailCall : Nat -> String -> List UOpId -> UOpNode -> UOpNode
promoteReturnToTailCall dispIdx dispName args nd =
  (mkTermNode nd.nodeId TUnit nd.home args (InstTailCall dispIdx dispName)).node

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
  fnRetTy  : Ty
  nextN    : STRef s UOpId
  nextR    : STRef s RegionId
  nodesVec : STVec s UOpNode
  rgnsVec  : STVec s RegionNode

export
newFnBuildST : String -> Ty -> ST s (FnBuildST s)
newFnBuildST nm rt = do
  nn <- newSTRef (the UOpId 0)
  nr <- newSTRef (the RegionId 1)
  nv <- newSTVec 16
  rv <- newSTVec 8
  pure (MkFnBuildST nm rt nn nr nv rv)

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
emitArgST : FnBuildST s -> (Ty, OwnershipMode) -> ST s BlockArg
emitArgST b (t, m) = do
  nid <- allocNodeIdST b
  pure (MkBlockArg nid t m)

export
emitFieldST : FnBuildST s -> RegionId -> Nat -> Nat -> Nat -> Ty -> UOpId -> ST s UOpId
emitFieldST b h sid cid fidx fty cell = do
  nid <- allocNodeIdST b
  pushCheckedNodeST b (mkStmtNode nid fty h [cell] (InstField sid cid fidx))

export
emitTagST : FnBuildST s -> RegionId -> UOpId -> ST s UOpId
emitTagST b h cell = do
  nid <- allocNodeIdST b
  pushCheckedNodeST b (mkStmtNode nid (TInt W32 Unsigned) h [cell] InstTag)

export
emitTailCallTermST : FnBuildST s -> RegionId -> Nat -> String -> List UOpId -> ST s TermId
emitTailCallTermST b h fnIdx fnNm args = do
  nid <- allocNodeIdST b
  map MkTermId (pushCheckedNodeST b (mkTermNode nid TUnit h args (InstTailCall fnIdx fnNm)))

export
emitSwitchTermST : FnBuildST s -> RegionId -> UOpId -> List (Integer, RegionId) -> RegionId -> ST s TermId
emitSwitchTermST b h scrut arms defR = do
  nid <- allocNodeIdST b
  map MkTermId (pushCheckedNodeST b (mkTermNode nid TUnit h [scrut] (InstSwitch arms defR)))

export
emitCrashTermST : FnBuildST s -> RegionId -> CrashCause -> Loc -> ST s TermId
emitCrashTermST b h cause loc = do
  nid <- allocNodeIdST b
  map MkTermId (pushCheckedNodeST b (mkTermNode nid TUnit h [] (InstCrash cause loc)))

export
addRootRegionST : FnBuildST s -> RegionId -> List BlockArg -> List UOpId -> TermId -> ST s ()
addRootRegionST b rid ps ss (MkTermId tm) = do
  _ <- pushSTVec b.rgnsVec (MkRegionNode rid Nothing RgnFnBody ps [] ss tm)
  pure ()

export
addChildRegionST : FnBuildST s -> RegionId -> RegionId -> RegionKind ->
                   List BlockArg -> List UOpId -> TermId -> ST s ()
addChildRegionST b rid par knd ps ss (MkTermId tm) = do
  _ <- pushSTVec b.rgnsVec (MkRegionNode rid (Just par) knd ps [] ss tm)
  pure ()

export
finishFnBuildST : FnBuildST s -> RegionId -> ST s FnGraph
finishFnBuildST b rootR = do
  nds <- toListSTVec b.nodesVec
  rgs <- toListSTVec b.rgnsVec
  pure (MkFnGraph b.fnName b.fnRetTy rootR nds rgs)

export
numberValueST : STRef s Nat -> STTable s Nat -> UOpId -> ST s ()
numberValueST next tbl old = do
  i <- readSTRef next
  insertST tbl old i
  writeSTRef next (S i)

||| Compact surviving nodes and regions densely (`0..N'-1`, `0..R'-1`) while
||| verifying that no surviving node, region, instruction, or root references
||| a removed/stale node or region handle.
public export
compactFnGraphCheckedST : FnGraph -> STBitSet s -> STBitSet s ->
                          (UOpId -> ST s Bool) -> ST s (Either String FnGraph)
compactFnGraphCheckedST fg rmNodeBits rmRgnBits unschedule = do
  let ds = definitionsOf fg
  nodes <- rankLive defId ds (idExtent defId ds 0) keep
  regions <- rankLive (.rgnId) fg.regions (idExtent (.rgnId) fg.regions 0)
                      (\r => map not (testBitST rmRgnBits r.rgnId))
  Just out <- packGraphST fg nodes regions (expandStmtsST retain)
    | Nothing => pure (Left ("compactFnGraph(" ++ fg.fnName ++ "): stale reference to removed definition or region"))
  pure (Right out)
  where
    keep : Definition -> ST s Bool
    keep (Argument r _) = map not (testBitST rmRgnBits r)
    keep (Result n) = map not (testBitST rmNodeBits n.nodeId)

    retain : UOpId -> ST s (List UOpId)
    retain u = do
      False <- testBitST rmNodeBits u | _ => pure []
      skip <- unschedule u
      pure (if skip then [] else [u])
