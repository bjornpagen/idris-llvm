-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat `Linear.ST` graph compaction, region ancestry queries, and O(1)
||| closure-type / region-ID remapping primitives for `UOp.Pass.Defunc`.
module UOp.Pass.Defunc.Graph

import Data.DPair
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Defunc.Types
import public UOp.Pass.Inline.Graph
import public UOp.Pass.Rewrite.Pure
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

public export
data Closing : Type -> CloseStage -> Type where
  Dispatch : STTable s ResolvedFamily -> Closing s Functions
  Suspend : (Ty -> ST s Nat) -> Closing s Suspensions

Closed : CloseStage -> Type
Closed k = Subset Ty (\t => closedTy k t = True)

mutual
  convert : Closing s k -> Ty -> ST s (Maybe (Closed k))
  convert (Dispatch families) (TClosure cid) =
    map (map (\fam => Element (TSum fam.sumId) Refl)) (lookupST families cid)
  convert (Suspend _) (TClosure _) = pure Nothing
  convert env@(Dispatch _) (TMemo t) =
    map (map (\(Element a ok) => Element (TMemo a) ok)) (convert env t)
  convert env@(Suspend family) (TMemo t) = do
    Just (Element a _) <- convert env t | _ => pure Nothing
    map (\sid => Just (Element (TIORef (TSum sid)) Refl)) (family a)
  convert env (TProd ts) = map (map (\(Element xs ok) => Element (TProd xs) ok)) (convertList env ts)
  convert env (TArray r t) = map (map (\(Element a ok) => Element (TArray r a) ok)) (convert env t)
  convert env (TLArray r t) = map (map (\(Element a ok) => Element (TLArray r a) ok)) (convert env t)
  convert env (TIORef t) = map (map (\(Element a ok) => Element (TIORef a) ok)) (convert env t)
  convert env (TIOArray t) = map (map (\(Element a ok) => Element (TIOArray a) ok)) (convert env t)
  convert env (TVec n t) = map (map (\(Element a ok) => Element (TVec n a) ok)) (convert env t)
  convert env (THolePtr t) = map (map (\(Element a ok) => Element (THolePtr a) ok)) (convert env t)
  convert _ t = pure $ case t of
    TUnit => Just (Element t Refl)
    TBool => Just (Element t Refl)
    TInt _ _ => Just (Element t Refl)
    TF64 => Just (Element t Refl)
    TChar => Just (Element t Refl)
    TBig => Just (Element t Refl)
    TStr => Just (Element t Refl)
    TBuilder => Just (Element t Refl)
    TSum _ => Just (Element t Refl)
    TBuffer => Just (Element t Refl)
    TReuseTok => Just (Element t Refl)
    TF32 => Just (Element t Refl)
    TF16 => Just (Element t Refl)
    TBF16 => Just (Element t Refl)
    TF8E4M3 => Just (Element t Refl)
    TF8E5M2 => Just (Element t Refl)
    TPacked4 _ => Just (Element t Refl)
    TFin _ => Just (Element t Refl)
    _ => Nothing

  convertList : Closing s k -> List Ty -> ST s (Maybe (Subset (List Ty) (\ts => closedTys k ts = True)))
  convertList _ [] = pure (Just (Element [] Refl))
  convertList env (t :: ts) = do
    Just (Element a ok) <- convert env t | _ => pure Nothing
    Just (Element rest good) <- convertList env ts | _ => pure Nothing
    pure (Just (Element (a :: rest) (rewrite ok in good)))

export
closeType : Closing s k -> Ty -> ST s (Either VerifyError Ty)
closeType env ty = map (maybe (Left (ErrOpenType ty)) (Right . fst)) (convert env ty)

export
closeRegions : Closing s k -> List RegionNode -> ST s (Either VerifyError (List RegionNode))
closeRegions env = mapCheckedST (\r => map (map (\args => { args := args } r))
  (mapCheckedST (\a => map (map (\t => { argTy := t } a)) (closeType env a.argTy)) r.args))

export
closeSum : Closing s k -> (Nat, List (List Ty)) -> ST s (Either VerifyError (Nat, List (List Ty)))
closeSum env (sid, cs) = map (map (sid,)) (mapCheckedST (\fields =>
  map (maybe (Left (ErrOpenType (TSum sid))) (Right . fst)) (convertList env fields)) cs)

export
regionDepthST : Nat -> STMap RegionId s RegionNode -> RegionId -> RegionId -> ST s (Either VerifyError Nat)
regionDepthST limit rm root = walk limit 0
  where
    walk : Nat -> Nat -> RegionId -> ST s (Either VerifyError Nat)
    walk Z _ r = pure (Left (ErrCyclicRegionTree r))
    walk (S fuel) depth r = do
      Just row <- lookupST rm r | Nothing => pure (Left (ErrMissingRegion r))
      case row.parent of
        Nothing => pure (if r == root && row.kind == RgnFnBody then Right depth else Left (ErrOrphanRegion r))
        Just parent => walk fuel (S depth) parent

public export
retargetLambdaToClosureCtor : Nat -> Nat -> Bool -> UOpNode -> UOpNode
retargetLambdaToClosureCtor sumId ctorId isZeroCap nd =
  if isZeroCap
    then recipeNode nd.nodeId nd.home (PKConst (CAtom sumId ctorId))
    else (mkStmtNode nd.nodeId (TSum sumId) nd.home nd.src (InstCon sumId ctorId FreshCell)).node

export
rewriteApplyToCall : FnId -> List UOpId -> UOpNode -> UOpNode
rewriteApplyToCall callee inputs nd =
  (mkStmtNode nd.nodeId nd.ty nd.home inputs (InstCall callee)).node

public export
pruneCaptureNode : List UOpId -> UOpNode -> UOpNode
pruneCaptureNode liveSrc nd = case nd.instr of
  InstMemoDelay caf r =>
    (mkStmtNode nd.nodeId nd.ty nd.home liveSrc (InstMemoDelay (caf && isNil nd.src) r)).node
  InstLambda cid r =>
    (mkStmtNode nd.nodeId (TClosure cid) nd.home liveSrc (InstLambda cid r)).node
  _ => nd

export
data TermId : Type where
  MkTermId : UOpId -> TermId

export
record FnBuildST (0 s : Type) where
  constructor MkFnBuildST
  fnId : FnId
  fnName : String
  fnRetTy : Ty
  nextN : STRef s (Bound Definitions)
  nextR : STRef s (Bound Regions)
  nodesVec : STVec s UOpNode
  rgnsVec : STVec s RegionNode

export
newFnBuildST : FnId -> String -> Ty -> ST s (FnBuildST s)
newFnBuildST fn nm rt =
  pure (MkFnBuildST fn nm rt !(newSTRef emptyBound) !(newSTRef (snd (allot emptyBound))) !(newSTVec 16) !(newSTVec 8))

export
allocRegionIdST : FnBuildST s -> ST s RegionId
allocRegionIdST b = allotST b.nextR

pushCn : FnBuildST s -> CheckedNode role -> ST s UOpId
pushCn b cn = do
  ignore (pushSTVec b.nodesVec cn.node)
  pure cn.node.nodeId

export
emitArgST : FnBuildST s -> (Ty, OwnershipMode) -> ST s BlockArg
emitArgST b (t, m) = map (\nid => MkBlockArg nid t m) (allotST b.nextN)

export
emitFieldST : FnBuildST s -> RegionId -> Nat -> Nat -> Nat -> Ty -> UOpId -> ST s UOpId
emitFieldST b h sid cid fidx fty cell =
  allotST b.nextN >>= \nid => pushCn b (mkStmtNode nid fty h [cell] (InstField sid cid fidx))

export
emitTagST : FnBuildST s -> RegionId -> UOpId -> ST s UOpId
emitTagST b h cell =
  allotST b.nextN >>= \nid => pushCn b (mkStmtNode nid (TInt W32 Unsigned) h [cell] InstTag)

export
emitTailCallTermST : FnBuildST s -> RegionId -> FnId -> List UOpId -> ST s TermId
emitTailCallTermST b h fn args =
  allotST b.nextN >>= \nid => map MkTermId (pushCn b (mkTermNode nid h args (InstTailCall fn)))

export
emitSwitchTermST : FnBuildST s -> RegionId -> UOpId -> List (Integer, RegionId) -> RegionId -> ST s TermId
emitSwitchTermST b h scrut arms defR =
  allotST b.nextN >>= \nid => map MkTermId (pushCn b (mkTermNode nid h [scrut] (InstSwitch arms defR)))

export
emitCrashTermST : FnBuildST s -> RegionId -> CrashCause -> Loc -> ST s TermId
emitCrashTermST b h cause loc =
  allotST b.nextN >>= \nid => map MkTermId (pushCn b (mkTermNode nid h [] (InstCrash cause loc)))

export
addRootRegionST : FnBuildST s -> RegionId -> List BlockArg -> List UOpId -> TermId -> ST s ()
addRootRegionST b rid ps ss (MkTermId tm) =
  ignore (pushSTVec b.rgnsVec (MkRegionNode rid Nothing RgnFnBody ps [] ss tm))

export
addChildRegionST : FnBuildST s -> RegionId -> RegionId -> RegionKind -> List BlockArg -> List UOpId -> TermId -> ST s ()
addChildRegionST b rid par knd ps ss (MkTermId tm) =
  ignore (pushSTVec b.rgnsVec (MkRegionNode rid (Just par) knd ps [] ss tm))

export
finishFnBuildST : FnBuildST s -> RegionId -> ST s FnGraph
finishFnBuildST b rootR =
  pure (MkFnGraph b.fnId b.fnName b.fnRetTy rootR !(toListSTVec b.nodesVec) !(toListSTVec b.rgnsVec))

public export
compactFnGraphCheckedST : FnGraph -> STSet UOpId s -> STSet RegionId s ->
                          (UOpId -> ST s Bool) -> ST s (Either VerifyError FnGraph)
compactFnGraphCheckedST fg rmNodeBits rmRgnBits unschedule = do
  let ds = definitionsOf fg
      keepDef : Definition -> ST s Bool
      keepDef (Argument r _) = map not (testBitST rmRgnBits r)
      keepDef (Result n) = map not (testBitST rmNodeBits n.nodeId)
      retain : UOpId -> ST s (List UOpId)
      retain u = do
        False <- testBitST rmNodeBits u | _ => pure []
        skip <- unschedule u
        pure (if skip then [] else [u])
  nodes <- rankLive defId ds (idExtent defId ds emptyBound) keepDef
  regions <- rankLive (.rgnId) fg.regions (idExtent (.rgnId) fg.regions emptyBound)
                      (map not . testBitST rmRgnBits . (.rgnId))
  packGraphST fg nodes regions (expandStmtsST retain)
