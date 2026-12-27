-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Fuse checked pull producers into their consumers without changing iteration
||| order, accumulator, or arithmetic contract. Delegates single-source pull
||| classification, bounded iteration, and phase completion to `UOp.Pass.Sweep`.
module UOp.Pass.ArraysFuse

import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass
import UOp.Pass.InlineUtil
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

0 countBuildsZeroEq : (0 _ : LTE n Z) -> n = Z
countBuildsZeroEq LTEZero = Refl

0 opEqBoolTrue : {0 o : Op} -> o = OpArrayBuild -> (o == OpArrayBuild) = True
opEqBoolTrue Refl = Refl

0 noBuildsIn : {0 fg : FnGraph} -> (0 ns : List UOpNode) -> (0 z : count (\nd => nd.op == OpArrayBuild) ns = Z) ->
               All (\nd => nd.op = OpArrayBuild -> (why : ArrayResidualReason ** classifyPull fg nd = MustKeepPull why)) ns
noBuildsIn [] _ = []
noBuildsIn (nd :: ns) z with (nd.op == OpArrayBuild) proof eq
  _ | True  = absurd z
  _ | False = (\opEq => absurd (trans (sym eq) (opEqBoolTrue opEq))) :: noBuildsIn ns z

0 shiftMut : {0 x : UOpId} -> {0 ms : List UOpId} ->
             All (\n => isArrayMutation n = True -> Elem n.nodeId ms) xs ->
             All (\n => isArrayMutation n = True -> Elem n.nodeId (x :: ms)) xs
shiftMut [] = []
shiftMut (p :: ps) = (\eq => There (p eq)) :: shiftMut ps

collectMuts : (ns : List UOpNode) -> (ms : List UOpId ** Subset () (\_ => All (\nd => isArrayMutation nd = True -> Elem nd.nodeId ms) ns))
collectMuts [] = ([] ** Element () [])
collectMuts (nd :: ns) =
  let (ms ** Element () rest) = collectMuts ns
  in case decideBool (isArrayMutation nd) of
       IsTrue _  => (nd.nodeId :: ms ** Element () ((\_ => Here) :: shiftMut rest))
       IsFalse f => (ms ** Element () ((\t => absurd (trans (sym f) t)) :: rest))

-- Bounded by exact initial live `OpArrayBuild` count: when budget hits `Z`,
-- `bound` proves `countBuilds cur = Z` with zero runtime proof allocation.
-- Every productive step strictly shrinks `countBuilds cur` (`PullStep`).
lower : {0 plain : List Nat} -> STRef s ArraysStats -> STRef s EditDeltas ->
        (f : FnGraph) -> ST s (Either PullLookupError (ArrayFnDone plain f))
lower stats deltasRef f = fuseAll (countBuilds f) f reflexive
  where
    fuseAll : (budget : Nat) -> (cur : FnGraph) -> (0 bound : LTE (countBuilds cur) budget) ->
              ST s (Either PullLookupError (ArrayFnDone plain cur))
    fuseAll Z cur bound =
      let (muts ** Element () mutOk) = collectMuts cur.nodes
      in pure (Right (FnDoneSame muts (noBuildsIn cur.nodes (countBuildsZeroEq bound), mutOk)))
    fuseAll (S k) cur bound = fusePullRoundST {plain} cur >>= \case
      NoPullCandidates muts complete => pure (Right (FnDoneSame muts complete))
      FuseStepFailed err => pure (Left err)
      FusedPullStep next rule fusedCount deltas lt => do
        modifySTRef stats (\st => MkArraysStats (st.arrayBuildsLowered + fusedCount) st.larrayMovesVerified)
        modifySTRef deltasRef (`addDeltas` deltas)
        Right rest <- fuseAll k next (fromLteSucc (transitive lt bound)) | Left err => pure (Left err)
        pure (Right (chainFnDone next {eqG = Refl} rule rest))

export
runArraysPassWithStats : (0 src : SourceGraph hw imports) -> (before : UIRModule) ->
  (0 linked : LinkedProof PhPostDefunc imports before) ->
  Either PullLookupError
    (Change {a=(UIRModule, ArraysStats)} src Nothing Nothing PhPostDefunc PhPostArrays before Builtin.fst)
runArraysPassWithStats src before linked = runST (\s => do
  IsFalse _ <- pure (decideBool (allList (isNothing . arrayWork) before.fns))
    | IsTrue idle => pure (Right (Revised (before, MkArraysStats 0 0) (noArrayWork before linked idle)))
  stats <- newSTRef {s} (MkArraysStats 0 0)
  deltasRef <- newSTRef {s} zeroDeltas
  Right done <- sweepArraysST src before linked (lower stats deltasRef) | Left err => pure (Left err)
  st <- readSTRef stats
  pure (Right (withCompletedArrays done (\out, rev => Revised {graph = Builtin.fst} (out, st) rev))))
