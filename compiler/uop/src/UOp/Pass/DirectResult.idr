-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Transfer a result to its sole consumer, retaining the producer's ownership obligations.
module UOp.Pass.DirectResult

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Body
import UOp.Pass.Carrier
import public UOp.Pass.DirectResult.Transfer
import UOp.Pass.ExpandReuse
import UOp.Pass.Fold.Plan
import UOp.Pass.FrameCycles
import UOp.Pass.Layout
import UOp.Pass.Tail
import UOp.Proofs.Eval
import UOp.Typed
import UOp.Types

%default total

checkDistinctFns : List FnGraph -> Either DirectError ()
checkDistinctFns = go SS.empty
  where
    go : SS.SortedSet FnId -> List FnGraph -> Either DirectError ()
    go _ [] = Right ()
    go seen (f :: fs) =
      if SS.contains f.fnId seen then Left (LostWorker f.fnName)
      else go (SS.insert f.fnId seen) fs

checkDirectTransfers : (before, after : UIRModule) -> List DirectTransferStep -> Either DirectError ()
checkDirectTransfers before after steps = do
  checkDistinctFns before.fns
  checkDistinctFns after.fns
  wm <- foldlM addWorker SM.empty steps
  traverse_ (checkRoot wm) (forget before.roots)
  traverse_ (checkRoot wm) (forget after.roots)
  (bFns, obs) <- foldlM (scanBefore wm) (SM.empty, SM.empty) before.fns
  (aFns, tails) <- foldlM (scanAfter wm) (SM.empty, SM.empty) after.fns
  traverse_ (checkStep bFns aFns obs tails) steps
  where
    addWorker : SM.SortedMap FnId DirectTransferStep -> DirectTransferStep ->
                Either DirectError (SM.SortedMap FnId DirectTransferStep)
    addWorker wm st =
      if st.callerId == st.workerId then Left (LostIncoming (st.callerName ++ " == " ++ st.workerName))
      else if isJust (SM.lookup st.workerId wm) then Left (LostIncoming st.workerName)
      else Right (SM.insert st.workerId st wm)

    checkRoot : SM.SortedMap FnId DirectTransferStep -> FnId -> Either DirectError ()
    checkRoot wm r = when (isJust (SM.lookup r wm)) (Left (LostWorker ("root#" ++ show r)))

    insertFirst : FnId -> v -> SM.SortedMap FnId v -> SM.SortedMap FnId v
    insertFirst k v m = if isJust (SM.lookup k m) then m else SM.insert k v m

    scanBefore : SM.SortedMap FnId DirectTransferStep ->
                 (SM.SortedMap FnId FnGraph, SM.SortedMap FnId (FnGraph, UOpNode)) -> FnGraph ->
                 Either DirectError (SM.SortedMap FnId FnGraph, SM.SortedMap FnId (FnGraph, UOpNode))
    scanBefore wm (fns, obs) fg = do
      let fns' = if isJust (SM.lookup fg.fnId wm) then insertFirst fg.fnId fg fns else fns
      obs' <- foldlM (\acc, nd => case directCall nd of
        Nothing => Right acc
        Just ct => case SM.lookup ct.callee wm of
          Nothing => Right acc
          Just st =>
            if fg.fnId == st.workerId && ct.kind == TailCall then Right acc
            else if fg.fnId == st.callerId && nd.nodeId == st.beforeSite && ct.kind == DirectCall
              then Right (insertFirst ct.callee (fg, nd) acc)
              else Left (LostIncoming fg.fnName)) obs fg.nodes
      Right (fns', obs')

    scanAfter : SM.SortedMap FnId DirectTransferStep ->
                (SM.SortedMap FnId FnGraph, SM.SortedMap FnId (FnGraph, UOpNode)) -> FnGraph ->
                Either DirectError (SM.SortedMap FnId FnGraph, SM.SortedMap FnId (FnGraph, UOpNode))
    scanAfter wm (fns, tails) fg = do
      let mSelf = SM.lookup fg.fnId wm
          fns' = if isJust mSelf then insertFirst fg.fnId fg fns else fns
      tails' <- foldlM (\acc, nd => do
        case mSelf of
          Just st => when (nodeAllocatesSum st.sid nd.instr) (Left (RebuiltSum fg.fnName st.sid))
          Nothing => Right ()
        case directCall nd of
          Nothing => Right acc
          Just ct => case SM.lookup ct.callee wm of
            Nothing => Right acc
            Just st =>
              if ct.kind /= TailCall then Left (LostTail fg.fnName (show ct.callee))
              else if fg.fnId == st.callerId && nd.nodeId == st.afterSite
                then Right (insertFirst ct.callee (fg, nd) acc)
                else Right acc) tails fg.nodes
      Right (fns', tails')

    checkStep : SM.SortedMap FnId FnGraph -> SM.SortedMap FnId FnGraph ->
                SM.SortedMap FnId (FnGraph, UOpNode) -> SM.SortedMap FnId (FnGraph, UOpNode) ->
                DirectTransferStep -> Either DirectError ()
    checkStep bFns aFns obs tails st = do
      Just wb <- pure (SM.lookup st.workerId bFns) | Nothing => Left (LostWorker st.workerName)
      Just wa <- pure (SM.lookup st.workerId aFns) | Nothing => Left (LostWorker st.workerName)
      Just (cb, _) <- pure (SM.lookup st.workerId obs) | Nothing => Left (LostIncoming st.callerName)
      Just (ca, _) <- pure (SM.lookup st.workerId tails) | Nothing => Left (LostTail st.callerName st.workerName)
      case (ca.rootArgs, cb.rootArgs) of
        (Just xs, Just ys) => unless (map argSpec xs == map argSpec ys) (Left (LostResult ca.fnName cb.retTy ca.retTy))
        (Nothing, _) => Left (BrokenTransfer (ErrInFunction ca.fnName (ErrMissingRegion ca.root)))
        (_, Nothing) => Left (BrokenTransfer (ErrInFunction cb.fnName (ErrMissingRegion cb.root)))
      unless (ca.retTy == cb.retTy) (Left (LostResult st.callerName cb.retTy ca.retTy))
      unless (wb.retTy == TSum st.sid) (Left (LostResult st.workerName (TSum st.sid) wb.retTy))
      unless (wa.retTy == cb.retTy) (Left (LostResult st.workerName cb.retTy wa.retTy))
      when (wa.retTy == TSum st.sid) (Left (RebuiltSum st.workerName st.sid))

public export
record RoutePlan (0 before : UIRModule) where
  constructor MkRoutePlan
  selected    : Demands
  obligations : Footprint
  foldSynth   : Maybe (FoldSynthesis before)
  transfers   : List DirectTransferStep
  0 sameRoots : (demandProgram selected).roots = before.roots

routes : (calls : PromotedCalls imports) ->
         Either DirectError (Maybe (RoutePlan (demandProgram (originalCalls calls))))
routes calls = do
  Just fs <- pure (synthesizeFolds calls)
    | Nothing => map (map (\r => MkRoutePlan r.selected r.obligations Nothing r.steps r.sameRoots)) (routeDirect (originalCalls calls))
  let 0 same = trans (cong (.roots) (callsGraph fs.afterMod)) fs.sameRoots
      laws : Footprint -> Footprint
      laws initial = foldl (\acc, (f, ty, form) => SM.insert f.fnId (f.fnName, ObserveAs ty form) acc) initial fs.observed
  routed <- routeDirect (observeCalls fs.afterMod)
  case routed of
    Nothing => pure (Just (MkRoutePlan (observeCalls fs.afterMod) (laws SM.empty) (Just fs) [] same))
    Just r => pure (Just (MkRoutePlan r.selected (laws r.obligations) (Just fs) r.steps (trans r.sameRoots same)))

export
data DirectReturns : (0 src : Subject hw imports) -> (0 calls : PromotedCalls imports) -> (0 selected : Demands) -> Type where
  Idle : (0 idle : routes calls = Right Nothing) -> DirectReturns src calls (originalCalls calls)
  Routed : {0 calls : PromotedCalls imports} -> {0 src : Subject hw imports} ->
    (0 plan : RoutePlan (demandProgram (originalCalls calls))) ->
    (laws : Footprint) -> (0 same : laws = plan.obligations) ->
    (0 exact : routes calls = Right (Just plan)) ->
    (0 ok : LinkedProof PhPostArrays imports (demandProgram plan.selected)) ->
    (0 certified : checkDirectTransfers (maybe (demandProgram (originalCalls calls)) (.afterMod) plan.foldSynth)
                                        (demandProgram plan.selected) plan.transfers = Right ()) ->
    DirectReturns src calls plan.selected

export
0 directReturnsOk : {0 src : Subject hw imports} -> {0 calls : PromotedCalls imports} ->
                    DirectReturns src calls selected -> LinkedProof PhPostArrays imports (demandProgram selected)
directReturnsOk {calls} (Idle _) = promotedCallsOk calls
directReturnsOk (Routed _ _ _ _ ok _) = ok

export
0 directRoots : DirectReturns src calls selected ->
                (demandProgram selected).roots = (demandProgram (originalCalls calls)).roots
directRoots (Idle _) = Refl
directRoots (Routed plan _ _ _ _ _) = plan.sameRoots

footprint : DirectReturns src calls selected -> Footprint
footprint (Idle _) = SM.empty
footprint (Routed _ laws _ _ _ _) = laws

export isDirectTransfer : DirectReturns src calls selected -> FnId -> Bool
isDirectTransfer returns fn = case SM.lookup fn (footprint returns) of
  Just (_, TransferFields _) => True
  _ => False

export
routeResults : (imports : RustRegistry) -> (0 src : Subject hw imports) -> (calls : PromotedCalls imports) ->
               Either DirectError (d : Demands ** DirectReturns src calls d)
routeResults imports src calls with (routes calls) proof exact
  _ | Left err = Left err
  _ | Right Nothing = Right (originalCalls calls ** Idle exact)
  _ | Right (Just plan) = do
    ok <- mapFst BrokenTransfer (checkLinked PhPostArrays imports (demandProgram plan.selected))
    let before = maybe (demandProgram (originalCalls calls)) (.afterMod) plan.foldSynth
        after = demandProgram plan.selected
    case checkDirectTransfers before after plan.transfers of
      Left err => Left err
      Right () => Right (plan.selected ** Routed plan plan.obligations Refl exact ok Refl)

export
auditReturns : {0 table : LayoutTable} -> {0 sigs : Callees} ->
  {0 original : UIRModule} -> {0 credits : Counted table sigs original} ->
  {0 src : Subject hw imports} -> {0 calls : PromotedCalls imports} -> {0 selected : Demands} ->
  DirectReturns src calls selected -> (m : UIRModule) -> FrameLoans table sigs original credits m -> Either DirectError ()
auditReturns returns m loans =
  if null promised then Right () else do
    let wrappers = mapMaybe sentinel (activations loans)
        callers = SS.fromList (map (.caller) wrappers)
        seen = SM.fromList [(g.fnId, g) | g <- m.fns, SS.contains g.fnId callers || isJust (SM.lookup g.fnId promised)]
        entries = SM.fromList (mapMaybe (entry seen) wrappers)
    reached <- runST (\s => do
      incoming <- newSTRef {s} (Right SS.empty)
      forEachST m.fns (\f => forEachCallST f (\callee, tail =>
        modifySTRef incoming (\state => state >>= visit entries f callee tail)))
      readSTRef incoming)
    traverse_ (check seen reached) (SM.toList promised)
  where
    promised : Footprint
    promised = footprint returns

    -- Only the sentinel's actual call identifies the worker behind a scalar wrapper.
    sentinel : Activation table -> Maybe (Activation table)
    sentinel a = do
      Sentinel _ <- pure a.continuation | _ => Nothing
      (_, ObserveAs _ ScalarWorker) <- SM.lookup a.original promised | _ => Nothing
      pure a
    entry : SM.SortedMap FnId FnGraph -> Activation table -> Maybe (FnId, FnId)
    entry seen a = do
      wrapper <- SM.lookup a.caller seen
      InstCall target <- map (.instr) (find (\n => n.nodeId == a.site) wrapper.nodes) | _ => Nothing
      pure (target, a.original)

    visit : SM.SortedMap FnId FnId -> FnGraph -> FnId -> Bool -> SS.SortedSet FnId -> Either DirectError (SS.SortedSet FnId)
    visit entries f callee tail acc = let owner = f.fnId in case SM.lookup callee promised of
      Nothing => Right $ case SM.lookup callee entries of
        Just outer => if tail && owner /= outer && owner /= callee then SS.insert outer acc else acc
        Nothing => acc
      Just (name, law) => do
        case law of
          TransferFields _ => unless tail (Left (LostTail f.fnName name))
          ObserveAs _ _ => Right ()
        Right (if owner == callee then acc else SS.insert callee acc)

    check : SM.SortedMap FnId FnGraph -> SS.SortedSet FnId -> (FnId, String, ReturnLaw) -> Either DirectError ()
    check seen reached (fn, name, law) = do
      Just g <- pure (SM.lookup fn seen) | Nothing => Left (LostWorker name)
      unless (SS.contains fn reached) (Left (LostIncoming name))
      case law of
        ObserveAs ty form => do
          when (g.retTy /= ty) (Left (LostResult name ty g.retTy))
          case form of
            ScalarWorker => Right ()
            ClosedLoop => unless (isClosedLoop g) (Left (LostLoop name))
        TransferFields sid =>
          when (g.retTy == TSum sid || any (allocatesResultCell sid) g.nodes) (Left (RebuiltSum name sid))
