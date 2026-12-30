-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Fuse checked pull producers into their consumers without changing iteration
||| order, accumulator, or arithmetic contract. Delegates single-source pull
||| classification, bounded iteration, and phase completion to `UOp.Pass.Sweep`.
module UOp.Pass.ArraysFuse

import Control.WellFounded
import Data.DPair
import Data.List
import Data.List.Quantifiers
import Data.Nat
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass
import UOp.Pass.Inline.Util
import UOp.Pass.Sweep
import UOp.Types

%hide Prelude.(>>)
%default total

public export
record ArraysStats where
  constructor MkArraysStats
  arrayBuildsLowered, larrayMovesVerified : Nat

public export
Eq ArraysStats where
  a == b = a.arrayBuildsLowered == b.arrayBuildsLowered && a.larrayMovesVerified == b.larrayMovesVerified

public export
Show ArraysStats where
  show s = "ArraysStats{builds=" ++ show s.arrayBuildsLowered ++ ", larrayMoves=" ++ show s.larrayMovesVerified ++ "}"

0 opEqBoolTrue : {0 o : Op} -> o = OpArrayBuild -> (o == OpArrayBuild) = True
opEqBoolTrue Refl = Refl

0 noBuildsIn : {0 fg : FnGraph} -> (0 ns : List UOpNode) -> (0 z : count (\nd => nd.op == OpArrayBuild) ns = Z) ->
               All (\nd => nd.op = OpArrayBuild -> (why : ArrayResidualReason ** classifyPull fg nd = MustKeepPull why)) ns
noBuildsIn [] _ = []
noBuildsIn (nd :: ns) z with (nd.op == OpArrayBuild) proof eq
  _ | True  = absurd z
  _ | False = (\opEq => absurd (trans (sym eq) (opEqBoolTrue opEq))) :: noBuildsIn ns z

-- One round can discharge many builds. Reuse its exact count so a finished
-- graph never needs another index just to establish that nothing remains.
lower : {0 plain : List Nat} -> STRef s ArraysStats ->
        (f : FnGraph) -> ST s (Either PullLookupError (ArrayFnDone plain f))
lower stats f = fuseAll f (countBuilds f) Refl (sizeAccessible (countBuilds f))
  where
    fuseAll : (cur : FnGraph) -> (live : Nat) -> (0 exact : countBuilds cur = live) ->
              (0 acc : Accessible LT (countBuilds cur)) ->
              ST s (Either PullLookupError (ArrayFnDone plain cur))
    fuseAll cur Z exact _ = pure (Right (FnDoneSame (noBuildsIn cur.nodes exact, mutationSites cur.nodes)))
    fuseAll cur (S k) exact (Access rec) = fusePullRoundST {plain} cur (S k) exact >>= \case
      NoPullCandidates complete => pure (Right (FnDoneSame complete))
      FuseStepFailed err => pure (Left err)
      FusedPullStep next Refl rule fusedCount remaining counted lt => do
        modifySTRef stats (\st => MkArraysStats (st.arrayBuildsLowered + fusedCount) st.larrayMovesVerified)
        Right rest <- fuseAll next remaining counted (rec (countBuilds next) lt) | Left err => pure (Left err)
        pure (Right (chainFnDone next {eqG = Refl} rule rest))

export
runArraysPassWithStats : {0 imports : RustRegistry} ->
  (0 src : PassInput hw imports) -> (before : UIRModule) ->
  (linked : LinkedProof PhPostDefunc imports before) ->
  Either (Either PullLookupError VerifyError)
    (Change {a=(out : UIRModule ** (LinkedProof PhPostArrays imports out, ArraysStats))}
      src Nothing Nothing PhPostDefunc PhPostArrays before DPair.fst)
runArraysPassWithStats src before linked = runST (\s => do
  IsFalse _ <- pure (decideBool (arraysIdle before))
    | IsTrue idle => pure $ case checkSameSpaceDelta UpgradeArrays imports before linked before.fns (identityDelta before.fns) of
        Left err => Left (Right err)
        Right raw => let ok = replace {p = \m => LinkedProof PhPostArrays imports m} (moduleEta before) raw in
          Right (Revised (before ** (ok, MkArraysStats 0 0))
                                    (noArrayWork before linked idle))
  stats <- newSTRef {s} (MkArraysStats 0 0)
  Right done <- sweepArraysST src before linked (lower stats) | Left err => pure (Left (Left err))
  st <- readSTRef stats
  pure $ case checkSwept UpgradeArrays before linked done of
    Left err => Left (Right err)
    Right (out ** Element ok ev) => Right (Revised (out ** (ok, st)) ev))
