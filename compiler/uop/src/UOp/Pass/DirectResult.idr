-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Transfer a result to its sole consumer, retaining the producer's ownership obligations.
module UOp.Pass.DirectResult

import Data.DPair
import Data.List
import Data.List.Quantifiers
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
import public UOp.Pass.DirectResult.Certificate
import UOp.Pass.ExpandReuse
import UOp.Pass.Fold.Plan
import UOp.Pass.FrameCycles
import UOp.Pass.Layout
import UOp.Pass.Tail
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

public export
record RoutePlan (0 before : UIRModule) where
  constructor MkRoutePlan
  selected    : Demands
  obligations : Footprint
  foldSynth   : Maybe (FoldSynthesis before)
  transfers   : List DirectTransferStep
  0 sameRoots : (demandProgram selected).roots = before.roots
  0 stepInOut : All (StepInBounds (maybe before (.afterMod) foldSynth) (demandProgram selected)) transfers

routes : (calls : PromotedCalls imports) ->
         Either DirectError (Maybe (RoutePlan (demandProgram (originalCalls calls))))
routes calls = do
  Just fs <- pure (synthesizeFolds calls)
    | Nothing => map (map (\r => MkRoutePlan r.selected r.obligations Nothing r.steps r.sameRoots r.stepInOut)) (routeDirect (originalCalls calls))
  let 0 same = trans (cong (.roots) (callsGraph fs.afterMod)) fs.sameRoots
      laws : Footprint -> Footprint
      laws initial = foldl (\acc, (f, ty, form) => SM.insert f.fnId (f.fnName, ObserveAs ty form) acc) initial fs.observed
  routed <- routeDirect (observeCalls fs.afterMod)
  case routed of
    Nothing => pure (Just (MkRoutePlan (observeCalls fs.afterMod) (laws SM.empty) (Just fs) [] same []))
    Just r => pure (Just (MkRoutePlan r.selected (laws r.obligations) (Just fs) r.steps (trans r.sameRoots same)
                         (replace {p = \m => All (StepInBounds m (demandProgram r.selected)) r.steps}
                                  (callsGraph fs.afterMod) r.stepInOut)))

export
data DirectReturns : (0 src : Subject hw imports) -> (0 calls : PromotedCalls imports) -> (0 selected : Demands) -> Type where
  Idle : (0 idle : routes calls = Right Nothing) -> DirectReturns src calls (originalCalls calls)
  Routed : {0 calls : PromotedCalls imports} -> {0 src : Subject hw imports} ->
    (0 plan : RoutePlan (demandProgram (originalCalls calls))) ->
    (laws : Footprint) -> (0 same : laws = plan.obligations) ->
    (0 exact : routes calls = Right (Just plan)) ->
    (0 ok : LinkedProof PhPostArrays imports (demandProgram plan.selected)) ->
    (0 batch : DirectTransferBatch (maybe (demandProgram (originalCalls calls)) (.afterMod) plan.foldSynth)
                                   (demandProgram plan.selected) plan.transfers) ->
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
    Element () batch <- certifyDirectTransfers (maybe (demandProgram (originalCalls calls)) (.afterMod) plan.foldSynth)
                                              (demandProgram plan.selected) plan.transfers plan.stepInOut
    Right (plan.selected ** Routed plan plan.obligations Refl exact ok batch)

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
