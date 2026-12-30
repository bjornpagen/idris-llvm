-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Body

import Data.DPair
import Decidable.Equality
import UOp.ExtSym
import UOp.Types
import Linear.ST
import UOp.Arena
import UOp.Module
import UOp.Op
import UOp.TargetProofs

%hide Prelude.(>>)
%default total

-- The same passes may be observed on a linked graph. Only the exact
-- frontend issuance indexes an emission image, even for identical bodies.
public export
data OriginFor : (0 hw : HwTarget) -> {0 imports : RustRegistry} ->
                 (0 graph : VerifiedModule PhPreDefunc imports) ->
                 (0 image : ImageKind) -> (0 improve : Bool) -> (0 label : String) -> Type where
  Produced : {0 issuer : VerifiedModule PhPreDefunc imports -> ImageKind -> Bool -> String -> Type} ->
             (0 receipt : issuer graph image improve label) ->
             OriginFor hw graph image improve label
  Inspection : OriginFor hw graph image True label

public export
record PassInput (0 hw : HwTarget) (0 imports : RustRegistry) where
  constructor PlanInput
  input : VerifiedModule PhPreDefunc imports
  product : ImageKind
  improve : Bool
  origin : String
  0 issued : OriginFor hw input product improve origin

public export
data Verdict : (0 stable, task : Type) -> Type where
  Reuse : (0 why : stable) -> Verdict stable task
  Run : task -> Verdict stable task

export
planned : (job : Maybe a) -> Verdict (job = Nothing) a
planned Nothing = Reuse Refl
planned (Just work) = Run work

-- A retained row proves why it can skip the residual check. A replaced row
-- must carry a closed lawful derivation (`BodyLaw ph f g`) over the exact
-- old and new bodies — never signature equality alone. Raw constructors private.
export
data BodyAction : (0 ph : Phase) -> (0 stable : FnGraph -> Type) -> (0 input : FnGraph) -> Type where
  Preserve : (0 ok : stable f) -> BodyAction ph stable f
  Replace  : (g : FnGraph) -> (0 law : BodyLaw ph f g) -> BodyAction ph stable f

export
preserveBody : (0 ok : stable f) -> BodyAction ph stable f
preserveBody = Preserve

export
replaceBody : (g : FnGraph) -> (0 law : BodyLaw ph f g) -> BodyAction ph stable f
replaceBody = Replace

export
decEqParams : (xs, ys : List (Ty, OwnershipMode)) -> Dec (xs = ys)
decEqParams = decEqParamList

public export
sameSignatureDec : (a, b : FnGraph) -> Dec (graphSignature a = graphSignature b)
sameSignatureDec a b = decEqFnSig (graphSignature a) (graphSignature b)

||| Sole checked body walker: edits every verified body inside a `LinkedProof`
||| directly, preserving unchanged rows without re-checking them and requiring
||| a `BodyLaw ph` for every replacement. Result aligns directly with `m.fns`.
export
editCheckedBodies : {0 ph : Phase} -> {0 imports : RustRegistry} -> {0 m : UIRModule} ->
                    {0 err : Type} -> {0 stable : FnGraph -> Type} ->
                    (lp : LinkedProof ph imports m) ->
                    ((cb : CheckedBody ph (linkedDeclarations lp)) ->
                       ST s (Either err (BodyAction ph stable (checkedGraph cb)))) ->
                    ST s (Either err (BodyRevision ph stable m.fns))
editCheckedBodies lp visit =
  replace {p = \fs => ST s (Either err (BodyRevision ph stable fs))} (linkedBodiesGraphs lp)
      (walk (linkedBodies lp) [] [] (\_, _, rest => rest))
  where
    walk : (cbs : List (CheckedBody ph (linkedDeclarations lp))) -> (out, todo : List FnGraph) ->
           (resume : (xs, ys : List FnGraph) -> BodyEdits ph stable (map UOp.Arena.Body.checkedGraph cbs) xs ys ->
             BodyEdits ph stable (map UOp.Arena.Body.checkedGraph (linkedBodies lp)) (reverseOnto xs out) (reverseOnto ys todo)) ->
           ST s (Either err (BodyRevision ph stable (map UOp.Arena.Body.checkedGraph (linkedBodies lp))))
    walk [] out todo resume =
      pure (Right (sealRevision (reverse out) (reverse todo) (resume [] [] emptyEdits)))
    walk (cb :: cbs) out todo resume = do
      Right action <- visit cb | Left e => pure (Left e)
      case action of
        Preserve ok => walk cbs (checkedGraph cb :: out) todo
          (\xs, ys, rest => resume (checkedGraph cb :: xs) ys (retainEdit ok rest))
        Replace g law => walk cbs (g :: out) (g :: todo)
          (\xs, ys, rest => resume (g :: xs) (g :: ys) (replaceEdit law rest))

||| Sole shared batched add-zero editor for CPU rewrites (05) and GPU
||| proposals (08), reporting exact input-edge visit and body-rebuild metrics
||| separately from output node count. Untouched bodies (`[]`) are retained
||| without re-check or graph copy; touched bodies validate all requests in
||| O(k) against `cb`, apply ONE graph replacement per touched body, and
||| sparse-verify via `checkRevision`.
export
editAddZeroBatchMeasured :
  {0 imports : RustRegistry} ->
  (ph : Phase) -> (m : UIRModule) -> (lp : LinkedProof ph imports m) ->
  (requestsFor : CheckedBody ph (linkedDeclarations lp) -> List AddZeroRequest) ->
  Either VerifyError (rev : BodyRevision ph (\_ => ()) m.fns ** (LinkedProof ph imports (revisedModule m rev), BatchEditMetrics))
editAddZeroBatchMeasured ph m lp requestsFor = do
  (rev, metrics) <- runST $ \s => do
    mRef <- newSTRef {s} emptyBatchMetrics
    res <- editCheckedBodies {s} lp (\cb => case requestsFor cb of
      [] => pure (Right (preserveBody ()))
      reqs => case admitAddZeroBatchMeasured cb reqs of
        Left err => pure (Left (ErrInFunction (checkedGraph cb).fnName err))
        Right measured => do
          modifySTRef mRef (addBatchMetrics measured.metrics)
          pure (Right (replaceBody measured.edit.after measured.edit.law)))
    case res of
      Left err => pure (Left err)
      Right rev => do
        tot <- readSTRef mRef
        pure (Right (rev, tot))
  lp' <- checkRevision ph imports m lp rev
  Right (rev ** (lp', metrics))

||| Sole shared batched add-zero editor for CPU rewrites (05) and GPU
||| proposals (08). Delegates directly to `editAddZeroBatchMeasured`.
export
editAddZeroBatch :
  {0 imports : RustRegistry} ->
  (ph : Phase) -> (m : UIRModule) -> (lp : LinkedProof ph imports m) ->
  (requestsFor : CheckedBody ph (linkedDeclarations lp) -> List AddZeroRequest) ->
  Either VerifyError (rev : BodyRevision ph (\_ => ()) m.fns ** LinkedProof ph imports (revisedModule m rev))
editAddZeroBatch ph m lp requestsFor = do
  (rev ** (lp', _)) <- editAddZeroBatchMeasured ph m lp requestsFor
  Right (rev ** lp')

export
0 moduleEta : (m : UIRModule) -> MkUIRModule m.roots m.nextFn m.sums m.closures m.fns = m
moduleEta (MkUIRModule _ _ _ _ _) = Refl

-- Shape-changing workers propose one replacement per body. The delta
-- identifies untouched definitions. Only the producing stage and its
-- linkage check together can admit that proposal to a revision.
public export
record RowEdits (0 before : List FnGraph) where
  constructor RevisedRows
  functions : List FnGraph
  changes : DeltaRow before functions

export
editRowsST : (FnGraph -> ST s (Either VerifyError (Maybe FnGraph))) ->
             (fs : List FnGraph) -> ST s (Either VerifyError (RowEdits fs))
editRowsST _ [] = pure (Right (RevisedRows [] DeltaNil))
editRowsST edit (f :: fs) = do
  Right next <- edit f | Left err => pure (Left err)
  Right (RevisedRows ys ds) <- editRowsST edit fs | Left err => pure (Left err)
  pure $ Right $ case next of
    Nothing => RevisedRows (f :: ys) (DeltaKeep ds)
    Just g => RevisedRows (g :: ys) (DeltaReplace ds)
