-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Post-array settling pass combining rewriting, scalar argument splitting, and
||| permission-gated DCE.
module UOp.Pass.Rewrite

import Data.DPair
import Data.List
import Data.Maybe
import Data.SortedMap
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Graph
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import public UOp.Pass.Rewrite.Body
import UOp.Pass.STTables
import UOp.Pass.Sweep
import UOp.Props
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

addRewriteStats : RewriteStats -> RewriteStats -> RewriteStats
addRewriteStats a b = MkRewriteStats (a.folded + b.folded) (a.csed + b.csed)
  (a.guardsEliminated + b.guardsEliminated) (a.switchesFolded + b.switchesFolded) (a.dced + b.dced)

finishDce : {0 hw : HwTarget} -> {0 layoutSrc, source : UIRModule} ->
            {plain : List Nat} -> (0 plainEq : plain = plainAt Nothing hw layoutSrc) ->
            {facts : CallPermissions ShareAndDiscard} -> (0 factsEq : facts = rewritePermissions source) ->
            {rows : ConstructorRows} -> (0 rowsEq : rows = constructorRows source.sums) ->
            (f : FnGraph) -> (edit : Maybe (SpineEdit (SpineOptimize plain facts rows) f)) ->
            (g : FnGraph ** (Nat, Subset () (\_ => RewriteRow hw layoutSrc source f g)))
finishDce plainEq factsEq rowsEq f edit = finish (dceAndCompact facts (installOps f edit).graph) Refl where
  finish : (res : (FnGraph, Nat)) -> (0 exact : dceAndCompact facts (installOps f edit).graph = res) ->
           (g : FnGraph ** (Nat, Subset () (\_ => RewriteRow hw layoutSrc source f g)))
  finish (g, dced) exact = (g ** (dced, Element () (rwSpine plainEq factsEq rowsEq edit (sym (cong fst exact)))))

record RewrittenRound (0 hw : HwTarget) (0 layoutSrc, source : UIRModule) (0 before : List FnGraph) where
  constructor MkRewrittenRound
  outFns : List FnGraph
  delta : DeltaRow before outFns
  0 rows : RewriteRows hw layoutSrc source before outFns
  dirtyFn : List FnId

rewriteBodies : {0 hw : HwTarget} -> {0 layoutSrc, source : UIRModule} ->
                Maybe (Bound Functions, STSet FnId s, CallPermissions ShareAndDiscard) ->
                (facts : CallPermissions ShareAndDiscard) -> (0 factsEq : facts = rewritePermissions source) ->
                (plain : List Nat) -> (0 plainEq : plain = plainAt Nothing hw layoutSrc) ->
                SS.SortedSet Nat ->
                (rows : ConstructorRows) -> (0 rowsEq : rows = constructorRows source.sums) ->
                STRef s RewriteStats -> (origFns : List FnGraph) -> ST s (Either RewriteError (RewrittenRound hw layoutSrc source origFns))
rewriteBodies prior facts factsEq plain plainEq plainSet rows rowsEq stats origFns =
  go origFns (\ys, d, rs, dirty => MkRewrittenRound ys d rs dirty)
  where
    go : (fs : List FnGraph) ->
         ((ys : List FnGraph) -> DeltaRow fs ys -> (0 rs : RewriteRows hw layoutSrc source fs ys) ->
          List FnId -> RewrittenRound hw layoutSrc source origFns) ->
         ST s (Either RewriteError (RewrittenRound hw layoutSrc source origFns))
    go [] resume = pure (Right (resume [] DeltaNil Nil2 []))
    go (f :: fs) resume = do
      skip <- case prior of
        Nothing => pure False
        Just (cap, dirty, prevFacts) =>
          if not (within cap f.fnId) then pure False
          else map (\m => not m && all (\n => maybe True (samePermission prevFacts facts . (.callee)) (directCall n)) f.nodes) (testBitST dirty f.fnId)
      if skip
        then go fs (\ys, d, rs, dirty => resume (f :: ys) (DeltaKeep d) (Cons2 rwKeep rs) dirty)
        else do
          Right (edit, raw) <- optimizeOpsWithSetST plain plainSet facts rows f | Left err => pure (Left err)
          let (g ** (dced, Element () rwRow)) = finishDce {hw} {layoutSrc} {source} plainEq factsEq rowsEq f edit
          modifySTRef stats (addRewriteStats ({ dced := dced } raw))
          if raw == zeroRewriteStats && dced == 0
            then go fs (\ys, d, rs, dirty => resume (f :: ys) (DeltaKeep d) (Cons2 rwKeep rs) dirty)
            else go fs (\ys, d, rs, dirty => resume (g :: ys) (DeltaReplace d) (Cons2 rwRow rs) (f.fnId :: dirty))

public export
data SimplifyError = SimplifyRewrite RewriteError | SimplifyVerify VerifyError
public export
Show SimplifyError where
  show (SimplifyRewrite e) = show e
  show (SimplifyVerify e) = show e

export
data SimplifiedBody : (0 imports : RustRegistry) -> (0 hw : HwTarget) -> (0 ph : Phase) -> (0 input : UIRModule) -> Type where
  SingleRound : {0 outFns : List FnGraph} -> (out : UIRModule) -> (ok : LinkedProof PhPostArrays imports out) ->
                (0 outEq : out = MkUIRModule input.roots input.nextFn input.sums input.closures outFns) ->
                (0 rows : RewriteRows hw input input input.fns outFns) -> SimplifiedBody imports hw PhPostArrays input
  SplitRounds : {0 mid1Fns, outFns : List FnGraph} -> {0 mid2 : UIRModule} ->
                (mid1 : UIRModule) -> (ok1 : LinkedProof PhPostArrays imports mid1) ->
                (0 mid1Eq : mid1 = MkUIRModule input.roots input.nextFn input.sums input.closures mid1Fns) ->
                (0 rows1 : RewriteRows hw input input input.fns mid1Fns) ->
                (0 exec : SplitExecution mid1 mid2) -> (ok2 : LinkedProof PhPostArrays imports mid2) ->
                (out : UIRModule) -> (ok3 : LinkedProof PhPostArrays imports out) ->
                (0 outEq : out = MkUIRModule mid2.roots mid2.nextFn mid2.sums mid2.closures outFns) ->
                (0 rows2 : RewriteRows hw input mid2 mid2.fns outFns) -> SimplifiedBody imports hw PhPostArrays input

export
data Simplified : (0 imports : RustRegistry) -> (0 hw : HwTarget) -> (0 cfg : OptNotesConfig) -> (0 ph : Phase) -> (0 input : UIRModule) -> Type where
  Done : (body : SimplifiedBody imports hw ph input) -> RewriteStats -> ScalarSplitStats -> List OptNote -> Simplified imports hw cfg ph input

export (.simplified) : Simplified imports hw cfg ph input -> UIRModule
(.simplified) (Done (SingleRound out _ _ _) _ _ _) = out
(.simplified) (Done (SplitRounds _ _ _ _ _ _ out _ _ _) _ _ _) = out
export (.linked) : (s : Simplified imports hw cfg ph input) -> LinkedProof ph imports s.simplified
(.linked) (Done (SingleRound _ ok _ _) _ _ _) = ok
(.linked) (Done (SplitRounds _ _ _ _ _ _ _ ok _ _) _ _ _) = ok
export (.rewriteStats) : Simplified imports hw cfg ph input -> RewriteStats
(.rewriteStats) (Done _ r _ _) = r
export (.splitStats) : Simplified imports hw cfg ph input -> ScalarSplitStats
(.splitStats) (Done _ _ s _) = s
export (.splitNotes) : Simplified imports hw cfg ph input -> List OptNote
(.splitNotes) (Done _ _ _ ns) = ns

export 0 installSimplified : {0 hw : HwTarget} -> {0 imports : RustRegistry} -> {0 cfg : OptNotesConfig} -> {0 ph : Phase} ->
                           {0 m : UIRModule} -> {0 src : PassInput hw imports} -> (0 lk : LinkedProof ph imports m) ->
                           (s : Simplified imports hw cfg ph m) -> Revision src Nothing Nothing ph ph m s.simplified
installSimplified lk (Done (SingleRound _ ok Refl rows) _ _ _) = admitRewriteRound Refl lk ok rows
installSimplified lk (Done (SplitRounds _ ok1 Refl rows1 exec ok2 _ ok3 Refl rows2) _ _ _) =
  compose (compose (admitRewriteRound Refl lk ok1 rows1) (admitSplitPass exec ok1 ok2))
          (admitRewriteRound (sym (cong (.sums) (splitShape exec))) ok2 ok3 rows2)

simplifyWith : {0 imports : RustRegistry} -> (hw : HwTarget) -> (cfg : OptNotesConfig) -> (m : UIRModule) ->
               (lk : LinkedProof PhPostArrays imports m) ->
               (facts1 : CallPermissions ShareAndDiscard) -> (0 hFacts1 : facts1 = rewritePermissions m) ->
               (plain : List Nat) -> (0 hPlain : plain = plainAt Nothing hw m) ->
               (rows : ConstructorRows) -> (0 hRows : rows = constructorRows m.sums) ->
               Either SimplifyError (Simplified imports hw cfg PhPostArrays m)
simplifyWith hw cfg (MkUIRModule roots next sums clos orig) lk facts1 hFacts1 plain hPlain rows hRows = runST $ \s => do
  stats <- newSTRef {s} zeroRewriteStats
  let plainSet = SS.fromList plain
  Right r1 <- rewriteBodies {hw} {layoutSrc = MkUIRModule roots next sums clos orig} {source = MkUIRModule roots next sums clos orig} Nothing
                facts1 hFacts1 plain hPlain plainSet rows hRows stats orig
    | Left err => pure (Left (SimplifyRewrite err))
  Right ok1 <- pure (checkSameSpaceDelta (UpgradeRefl PhPostArrays) imports (MkUIRModule roots next sums clos orig) lk r1.outFns r1.delta)
    | Left err => pure (Left (SimplifyVerify err))
  notes <- newOptNoteLog cfg
  case !(runSplitsST (MkUIRModule roots next sums clos r1.outFns) notes) of
    Nothing => pure (Right (UOp.Pass.Rewrite.Done (SingleRound (MkUIRModule roots next sums clos r1.outFns) ok1 Refl r1.rows) !(readSTRef stats) (MkScalarSplitStats 0 0) !(readOptNotesST notes)))
    Just (SplitRows mid2 exec) => do
      Right ok2 <- pure (checkSplit imports (MkUIRModule roots next sums clos r1.outFns) ok1 mid2 exec) | Left err => pure (Left (SimplifyVerify err))
      dirty <- newSTBitSet next
      forEachST (splitDirtyFns exec ++ r1.dirtyFn) (\fi => whenST (within next fi) (setBitST dirty fi))
      Right r2 <- rewriteBodies {hw} {layoutSrc = MkUIRModule roots next sums clos orig} {source = mid2}
                    (Just (next, dirty, facts1))
                    (rewritePermissions mid2) Refl
                    plain hPlain plainSet
                    rows (trans hRows (sym (cong (\x => constructorRows x.sums) (splitShape exec)))) stats mid2.fns
        | Left err => pure (Left (SimplifyRewrite err))
      Right ok3 <- pure (checkSameSpaceDelta (UpgradeRefl PhPostArrays) imports mid2 ok2 r2.outFns r2.delta)
        | Left err => pure (Left (SimplifyVerify err))
      pure (Right (UOp.Pass.Rewrite.Done (SplitRounds (MkUIRModule roots next sums clos r1.outFns) ok1 Refl r1.rows exec ok2 (MkUIRModule mid2.roots mid2.nextFn mid2.sums mid2.closures r2.outFns) ok3 Refl r2.rows)
                        !(readSTRef stats) (splitStats exec) !(readOptNotesST notes)))

export
simplifyAfterArrays : {0 imports : RustRegistry} -> (hw : HwTarget) -> (cfg : OptNotesConfig) -> (m : UIRModule) ->
                      (lk : LinkedProof PhPostArrays imports m) -> Either SimplifyError (Simplified imports hw cfg PhPostArrays m)
simplifyAfterArrays hw cfg m lk =
  simplifyWith hw cfg m lk
    (rewritePermissions m) Refl
    (plainAt Nothing hw m) Refl
    (constructorRows m.sums) Refl
