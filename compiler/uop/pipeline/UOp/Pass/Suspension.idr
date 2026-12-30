-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Close remaining delays over ordinary payload sums. A force invokes
||| a named dispatcher so its entire evaluation, including installation
||| of the result, participates in ordinary ownership and frame planning.
module UOp.Pass.Suspension

import Data.List
import Data.Maybe
import Data.Vect
import Linear.ST
import UOp.DisplayName
import UOp.Effects
import UOp.Props
import UOp.Pass.Graph
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Defunc
import UOp.Pass.Defunc.Collect
import UOp.Pass.Defunc.Lift
import UOp.Pass.STTables
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- The reference has stable identity. Its one payload is either the
-- black hole, the cached answer, or one of the closed environments.
record Family (0 s : Type) where
  constructor Group
  sid : Nat
  answer : Ty
  force, resume : FnId
  sites : STVec s LambdaSite

public export
data Evaluation = EvaluateNow | OnFirstForce

-- A force cannot be removed from eager code. Inside a closed delayed
-- computation every force still runs when demanded, including re-entry
-- into the running cell. Propagate observable operations through all callees.
export
blocksSharing : Evaluation -> FnGraph -> Bool
blocksSharing whenRun fg = anyList blocks fg.nodes
  where
    blocks : UOpNode -> Bool
    blocks nd = case nd.instr of
      InstCall _ => False
      InstTailCall _ => False
      InstMemoForce _ => case whenRun of EvaluateNow => True; OnFirstForce => False
      InstIsUnique => True
      InstLoad => True
      InstExtCall (BuiltinCall bs) =>
        not (canEliminate (builtinExtSym bs).effects) || elem bs (the (List BuiltinSym)
          [ SymHandleFileTimeAtimeSec, SymHandleFileTimeAtimeNsec
          , SymHandleFileTimeMtimeSec, SymHandleFileTimeMtimeNsec
          , SymHandleFileTimeCtimeSec, SymHandleFileTimeCtimeNsec
          , SymHandleHoldsString, SymStrFreeze
          , SymStrPutS, SymStrPutC, SymStrPutI, SymStrPutU, SymStrPutD, SymStrPutB ])
      _ => nodeMustKeep nd

record Registry (0 s : Type) where
  constructor RegistryOf
  base : Nat
  groups : STRef s (List (Family s))
  supply : STRef s (Bound Functions)
  staticCells : Maybe (Declarations, VisitedView FnId s)

-- Only a nullary definition can own a static site. A locally closed
-- expression inside an applied function still gets a fresh cell.
staticSite : Registry s -> FnGraph -> Bool -> Ty -> ST s Bool
staticSite reg fg licensed ty = case reg.staticCells of
  Nothing => pure False
  Just (ix, blocked) =>
    if licensed then pure True
    else if maybe False null fg.rootArgs && immutableResultTy ix ty
            then map not (memberVisited blocked fg.fnId)
            else pure False

forceName : Nat -> String
forceName sid = "__idris_force_" ++ show sid

intern : Registry s -> Ty -> ST s (Family s)
intern reg ty = do
  rows <- readSTRef reg.groups
  Nothing <- pure (find (\f => f.answer == ty) rows) | Just f => pure f
  let sid = case rows of [] => reg.base; f :: _ => S f.sid
  fs <- newSTVec 4
  force <- allotST reg.supply
  resume <- allotST reg.supply
  let f = Group sid ty force resume fs
  writeSTRef reg.groups (f :: rows)
  pure f

closing : Registry s -> Closing s Suspensions
closing reg = Suspend (\ty => map (.sid) (intern reg ty))

-- Closed state-machine tag for lazy suspensions (replaces raw 0/1/2+ sentinels).
public export
data SuspensionTag = TagRunning | TagCached | TagThunk Nat

public export
suspTagCode : SuspensionTag -> Nat
suspTagCode TagRunning     = 0
suspTagCode TagCached      = 1
suspTagCode (TagThunk idx) = 2 + idx

tagTy : Ty
tagTy = TInt W32 Unsigned

record Rewrite (0 s : Type) where
  constructor Editing
  number : Nat
  source : FnId
  root : RegionId
  regions : STMap RegionId s RegionNode
  limit : Nat
  fresh : STRef s (Bound Definitions)
  before : STMap UOpId s (List UOpId)
  extra : STVec s UOpNode

-- Read and guard at the original force so black holes retain the exact
-- failure location. The loaded payload stays owned across the busy store.
replace : Registry s -> FnGraph -> Rewrite s -> UOpNode -> ST s (Either VerifyError UOpNode)
replace reg fg edit n = do
  let u = n.nodeId
      h = n.home
  case (n.instr, n.ty, n.src) of
    (InstMemoDelay caf r, TMemo a, caps) => do
      Just body <- lookupST edit.regions r | Nothing => pure (Left (ErrMissingRegion r))
      True <- pure (length body.args == length caps) | False => pure (Left (ErrTypeMismatch u (TCRRegionArgMismatch r)))
      -- Forbid smuggling Unique or strictly-linear captures into shared mutable TIORef (Bug #11).
      False <- pure (any (\arg => classifyCapture (arg.argTy, arg.argMode) == LinearCap) body.args)
        | True => pure (Left (ErrOpenType (TMemo a)))
      Right ty <- closeType (closing reg) a | Left err => pure (Left err)
      family <- intern reg ty
      let sid = family.sid
      cid <- map (suspTagCode . TagThunk) (lenSTVec family.sites)
      Right depth <- regionDepthST edit.limit edit.regions edit.root r | Left err => pure (Left err)
      let name = suspensionPrefix ++ show edit.number ++ "_" ++ show u
      fn <- allotST reg.supply
      _ <- pushSTVec family.sites (MkLambdaSite edit.source sid depth cid u r fn name (map argSpec body.args))
      v <- allotST edit.fresh
      ifST (isNil caps) (do
        _ <- pushSTVec edit.extra (mkPureNode v (TSum sid) h [] (InstConst (CAtom sid cid))).node
        pure ()) (do
        _ <- pushSTVec edit.extra (mkStmtNode v (TSum sid) h caps (InstCon sid cid FreshCell)).node
        insertST edit.before u [v])
      let cell : (k : AllocKind) -> {auto 0 one : allocArity k = 1} -> UOpNode
          cell k {one} = (mkStmtNode u (TIORef (TSum sid)) h [v] (InstAlloc k) {arity = one}).node
      shared <- ifST (isNil caps) (staticSite reg fg caf a) (pure False)
      pure (Right (if shared then cell AllocCaf else cell AllocIORef))
    (InstMemoForce loc, a, [ref]) => do
      Right ty <- closeType (closing reg) a | Left err => pure (Left err)
      family <- intern reg ty
      v <- allotST edit.fresh
      t <- allotST edit.fresh
      g <- allotST edit.fresh
      _ <- pushSTVec edit.extra (mkStmtNode v (TSum family.sid) h [ref] InstLoad).node
      _ <- pushSTVec edit.extra (mkStmtNode t tagTy h [v] InstTag).node
      _ <- pushSTVec edit.extra (mkStmtNode g tagTy h [t] (InstGuard GuardNonZero CrashSuspensionForcedItself loc)).node
      insertST edit.before u [v,t,g]
      pure (Right (mkStmtNode u ty h [ref,v] (InstCall family.force)).node)
    _ => map (map (\ty => withNodeTyAndSrc ty n (sameSrc n.src))) (closeType (closing reg) n.ty)

-- Number even the closed slots: lifted labels use the source ordinal,
-- whereas the owning binder can have a gap. A failure stops the suffix.
prepare : Registry s -> Nat -> (fns : List FnGraph) ->
          ST s (Either VerifyError (outFns : List FnGraph ** (DeltaRow fns outFns, List FnId)))
prepare reg startIdx origFns = go startIdx origFns (\ys, d, chg => (ys ** (d, chg)))
  where
    closeBody : Nat -> FnGraph -> ST s (Either VerifyError FnGraph)
    closeBody i f = do
      let env = closing reg
      Right ret <- closeType env f.retTy | Left err => pure (Left err)
      Right rows <- closeRegions env f.regions | Left err => pure (Left err)
      let cap = definitionCapacity f
      edit <- pure (Editing i f.fnId f.root !(loadRgnTblST rows) (length rows)
                            !(newSTRef cap) !(newSTTable cap) !(newSTVec 8))
      Right ns <- mapCheckedST (replace reg f edit) f.nodes | Left err => pure (Left err)
      added <- toListSTVec edit.extra
      rs <- mapListST (expandStmtsST (\u => do
        Just xs <- lookupST edit.before u | _ => pure [u]
        pure (xs ++ [u]))) rows
      pure (Right (MkFnGraph f.fnId f.fnName ret f.root (ns ++ added) rs))

    go : Nat -> (rem : List FnGraph) ->
         ((ys : List FnGraph) -> DeltaRow rem ys -> List FnId ->
          (outFns : List FnGraph ** (DeltaRow origFns outFns, List FnId))) ->
         ST s (Either VerifyError (outFns : List FnGraph ** (DeltaRow origFns outFns, List FnId)))
    go _ [] resume = pure (Right (resume [] DeltaNil []))
    go i (f :: fs) resume =
      if allClosed Suspensions f then
        go (S i) fs (\ys, d, chg => resume (f :: ys) (DeltaKeep d) chg)
      else do
        Right g <- closeBody i f | Left err => pure (Left (ErrInFunction f.fnName err))
        if graphSignature g == graphSignature f
          then go (S i) fs (\ys, d, chg => resume (g :: ys) (DeltaReplace d) chg)
          else go (S i) fs (\ys, d, chg => resume (g :: ys) (DeltaReplace d) (f.fnId :: chg))

-- The entry takes the payload that was read. Cache hits do no writes.
-- On a miss, install Running before the evaluator can observe this cell
-- again. The two stores and the non-tail evaluation are ordinary IR.
entryPoint : Family s -> FnGraph
entryPoint f =
  let state = TSum f.sid
      answer = f.answer
      [cell, held, tag, branch, cached, hit, running, enter, value, filled, leave, miss] = fst (allotAll 12 emptyBound)
      [entry, cachedArm, runArm] = fst (allotAll 3 emptyBound)
      args = [MkBlockArg cell (TIORef state) Borrow, MkBlockArg held state Owned]
      nodes = [ (mkStmtNode tag tagTy entry [held] InstTag).node
              , (mkTermNode branch entry [tag] (InstSwitch [(cast (suspTagCode TagCached),cachedArm)] runArm)).node
              , (mkStmtNode cached answer cachedArm [held] (InstField f.sid (suspTagCode TagCached) 0)).node
              , (mkTermNode hit cachedArm [cached] InstReturn).node
              , (mkPureNode running (TSum f.sid) runArm [] (InstConst (CAtom f.sid (suspTagCode TagRunning)))).node
              , (mkStmtNode enter TUnit runArm [cell,running] InstStore).node
              , (mkStmtNode value answer runArm [held] (InstCall f.resume)).node
              , (mkStmtNode filled (TSum f.sid) runArm [value] (InstCon f.sid (suspTagCode TagCached) FreshCell)).node
              , (mkStmtNode leave TUnit runArm [cell,filled] InstStore).node
              , (mkTermNode miss runArm [value] InstReturn).node ]
      blocks = [ MkRegionNode entry Nothing RgnFnBody args [] [tag] branch
               , MkRegionNode cachedArm (Just entry) RgnSwitchArm [] [] [cached] hit
               , MkRegionNode runArm (Just entry) RgnSwitchArm [] [] [enter,value,filled,leave] miss ]
  in MkFnGraph f.force (forceName f.sid) answer entry nodes blocks

public export
record ClosedSuspensions (0 input : UIRModule) where
  constructor MkClosedSuspensions
  image       : ClosedImage
  sumsChanged : Bool
  addedSums   : SumRows
  delta       : DeltaRow input.fns image.rows
  changedSigs : List FnId

public export
data SuspensionResult : (0 m : UIRModule) -> Type where
  NoSuspensions  : (0 closed : m.closures = []) -> SuspensionResult m
  ClosedDelaysTo : ClosedSuspensions m -> SuspensionResult m

alreadyClosed : (m : UIRModule) -> Either VerifyError (SuspensionResult m)
alreadyClosed m with (m.closures) proof closed
  _ | [] = Right (NoSuspensions closed)
  _ | _ :: _ = Left ErrResidualClosures

export
closeSuspensions : HwTarget -> (m : UIRModule) -> LinkedProof PhPostArrays imports m ->
                   Either VerifyError (SuspensionResult m)
closeSuspensions hw m checked = runST (\s => do
  let top = foldl (\k, (i,_) => max k (S i)) 0 m.sums
  groups <- newSTRef {s} []
  supply <- newSTRef m.nextFn
  let closedSite = \n => n.op == OpMemoDelay && isNil n.src
  sites <- ifST (hwBackend hw /= BackendWasm64 && anyList (anyList closedSite . (.nodes)) m.fns)
    (do blocked <- carriersST (blocksSharing OnFirstForce) m !(callEdgesST m)
        pure (Just (linkedDeclarations checked, blocked))) (pure Nothing)
  let reg = RegistryOf top groups supply sites
  sumsChangedRef <- newSTRef False
  Right sums <- mapCheckedST (\row@(_, cs) =>
    ifST (allList (closedTys Suspensions) cs)
      (pure (Right row))
      (do Right out <- closeSum (closing reg) row | Left err => pure (Left err)
          writeSTRef sumsChangedRef True
          pure (Right out))) m.sums | Left err => pure (Left err)
  Right (closedFns ** (prepDelta, chg)) <- prepare reg 0 m.fns | Left err => pure (Left err)
  families <- readSTRef groups
  -- Every conversion of a memo registers a family, including types in sums.
  False <- pure (isNil families)
    | True => pure (alreadyClosed m)
  -- Evaluation is a zero-argument closure call. Its lift and dispatcher
  -- consume the same family, including the reserved Running/Cached tags.
  entries <- mapReverseST (\f => do
    arms <- toListSTVec f.sites
    pure (f, MkResolvedFamily f.sid f.sid f.resume ("__idris_resume_" ++ show f.sid) (MkClosSig [] f.answer) arms)) families
  let sites = concatMap (\(_, fam) => map (fam,) fam.sites) entries
  Right (fs ** (liftDelta, impl)) <- liftDelays (MkUIRModule m.roots m.nextFn sums m.closures closedFns, sites) | Left err => pure (Left err)
  helpers <- mapListST (\(f, fam) => do
    body <- dispatchDelay fam
    let shapes = map (map fst . capParams) fam.sites
    pure ((f.sid, [] :: [f.answer] :: shapes), the (List FnGraph) [entryPoint f, body])) entries
  sup <- readSTRef supply
  sumsChg <- readSTRef sumsChangedRef
  let addedSums = map fst helpers
      extra = concatMap snd helpers ++ impl
      delta = appendDelta {extra} (composeDelta prepDelta liftDelta)
  pure (Right (ClosedDelaysTo (MkClosedSuspensions (ClosedRows sup (sums ++ addedSums) (fs ++ extra)) sumsChg addedSums delta chg))))
