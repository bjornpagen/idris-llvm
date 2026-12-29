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

-- The optimizer consumes precisely the verified graph and the choices
-- visible to passes. Permission to emit stays with the source issuer.
public export
record Subject (0 hw : HwTarget) (0 imports : RustRegistry) where
  constructor Optimize
  input : VerifiedModule PhPreDefunc imports
  product : ImageKind
  improve : Bool
  origin : String

public export
data Verdict : (0 stable, task : Type) -> Type where
  Reuse : (0 why : stable) -> Verdict stable task
  Run : task -> Verdict stable task

export
planned : (job : Maybe a) -> Verdict (job = Nothing) a
planned Nothing = Reuse Refl
planned (Just work) = Run work

-- A retained row proves why it can skip the residual check. A changed
-- row must include its exact output in that check, in source order.
public export
data BodyAction : (0 stable : FnGraph -> Type) -> (0 input : FnGraph) -> Type where
  Preserve : (0 ok : stable f) -> BodyAction stable f
  Recheck : (g : FnGraph) -> (0 sig : graphSignature g = graphSignature f) -> BodyAction stable f

export
editBodies : {0 err : Type} -> (source : List FnGraph) ->
             ((f : FnGraph) -> ST s (Either err (BodyAction stable f))) ->
             ST s (Either err (BodyRevision stable source))
editBodies source visit = walk source [] [] (\_, _, rest => rest)
  where
    walk : (fs, out, todo : List FnGraph) ->
           (resume : (xs, ys : List FnGraph) -> BodyEdits stable fs xs ys ->
             BodyEdits stable source (reverseOnto xs out) (reverseOnto ys todo)) ->
           ST s (Either err (BodyRevision stable source))
    walk [] out todo resume =
      pure (Right (Revised (reverse out) (reverse todo) (resume [] [] Unedited)))
    walk (f :: fs) out todo resume = do
      Right action <- visit f | Left err => pure (Left err)
      case action of
        Preserve ok => walk fs (f :: out) todo
          (\xs, ys, rest => resume (f :: xs) ys (RetainedBody ok rest))
        Recheck g sig => walk fs (g :: out) (g :: todo)
          (\xs, ys, rest => resume (g :: xs) (g :: ys) (ReplacedBody sig rest))

export
decEqParams : (xs, ys : List (Ty, OwnershipMode)) -> Dec (xs = ys)
decEqParams [] [] = Yes Refl
decEqParams [] (_ :: _) = No (\case Refl impossible)
decEqParams (_ :: _) [] = No (\case Refl impossible)
decEqParams ((t1, m1) :: xs) ((t2, m2) :: ys) =
  case decEqTy t1 t2 of
    No bad => No (\case Refl => bad Refl)
    Yes Refl => case decEq m1 m2 of
      No bad => No (\case Refl => bad Refl)
      Yes Refl => case decEqParams xs ys of
        No bad => No (\case Refl => bad Refl)
        Yes Refl => Yes Refl

public export
sameSignatureDec : (a, b : FnGraph) -> Dec (graphSignature a = graphSignature b)
sameSignatureDec a b =
  case decEq a.fnId b.fnId of
    No bad => No (\eq => bad (cong (.fnId) eq))
    Yes idEq => case decEqParams a.params b.params of
      No bad => No (\eq => bad (cong (.params) eq))
      Yes psEq => case decEqTy a.retTy b.retTy of
        No bad => No (\eq => bad (cong (.retTy) eq))
        Yes retEq => Yes (irrelevantEq (mkEq idEq psEq retEq))
  where
    0 mkEq : {0 s1, s2 : FnSig} -> s1.fnId = s2.fnId -> s1.params = s2.params -> s1.retTy = s2.retTy -> s1 = s2
    mkEq {s1 = MkFnSig _ _ _} {s2 = MkFnSig _ _ _} Refl Refl Refl = Refl

-- Decide once per original function. A selected worker may inspect a
-- site and decline, but cannot install a change under a different ABI.
export
selectBodies : {0 stable, task : FnGraph -> Type} -> (m : UIRModule) ->
               ((f : FnGraph) -> ST s (Verdict (stable f) (task f))) ->
               ((f : FnGraph) -> task f -> ST s (Maybe FnGraph)) ->
               ST s (Either VerifyError (BodyRevision (\f => Verdict (stable f) (task f)) m.fns))
selectBodies m decide worker = editBodies m.fns $ \f => do
  case !(decide f) of
    Reuse why => pure (Right (Preserve (Reuse why)))
    Run job => do
      Just g <- worker f job | Nothing => pure (Right (Preserve (Run job)))
      pure $ case sameSignatureDec g f of
        Yes ok => Right (Recheck g ok)
        No _ => Left (ErrInFunction f.fnName (ErrBadRootRegion g.root))

||| Edit every verified body inside a `LinkedProof` directly, preserving
||| unchanged rows without re-checking them. Result aligns directly with `m.fns`.
export
editCheckedBodies : {0 ph : Phase} -> {0 imports : RustRegistry} -> {0 m : UIRModule} ->
                    (lp : LinkedProof ph imports m) ->
                    ((cb : CheckedBody ph (linkedDeclarations lp)) ->
                       ST s (Either VerifyError (BodyAction stable (checkedGraph cb)))) ->
                    ST s (Either VerifyError (BodyRevision stable m.fns))
editCheckedBodies lp visit =
  replace {p = \fs => ST s (Either VerifyError (BodyRevision stable fs))} (linkedBodiesGraphs lp)
      (walk (linkedBodies lp) [] [] (\_, _, rest => rest))
  where
    walk : (cbs : List (CheckedBody ph (linkedDeclarations lp))) -> (out, todo : List FnGraph) ->
           (resume : (xs, ys : List FnGraph) -> BodyEdits stable (map UOp.Arena.checkedGraph cbs) xs ys ->
             BodyEdits stable (map UOp.Arena.checkedGraph (linkedBodies lp)) (reverseOnto xs out) (reverseOnto ys todo)) ->
           ST s (Either VerifyError (BodyRevision stable (map UOp.Arena.checkedGraph (linkedBodies lp))))
    walk [] out todo resume =
      pure (Right (Revised (reverse out) (reverse todo) (resume [] [] Unedited)))
    walk (cb :: cbs) out todo resume = do
      Right action <- visit cb | Left err => pure (Left err)
      case action of
        Preserve ok => walk cbs (checkedGraph cb :: out) todo
          (\xs, ys, rest => resume (checkedGraph cb :: xs) ys (RetainedBody ok rest))
        Recheck g sig => walk cbs (g :: out) (g :: todo)
          (\xs, ys, rest => resume (g :: xs) (g :: ys) (ReplacedBody sig rest))
