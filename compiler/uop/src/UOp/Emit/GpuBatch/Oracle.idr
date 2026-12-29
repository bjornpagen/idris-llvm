-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Independent pure CPU reference oracle, O(|gpu| + |oracle|) canonical merge
||| comparator, and crossover accounting for `UOp.Emit.GpuBatch`.
||| Lives strictly in `idris-llvm-uop.ipkg` (test/verification package only) so
||| production `idris-llvm-device` and `idris-array-device` cannot depend on it.
module UOp.Emit.GpuBatch.Oracle

import Array as Arr
import Data.List
import Data.Maybe
import UOp.Emit.GpuBatch
import UOp.Types

%default total

||| Independent pure mathematical CPU reference oracle over the exact same
||| dense `Arr.Vector` algebra and per-function span boundaries (structurally total O(N)).
export
referenceAddZeroBatch : ColumnBatch -> List AddZeroProposal
referenceAddZeroBatch batch = go 0 batch.defCount []
  where
    inSpan : FnSpan -> Nat -> Bool
    inSpan sp i = i >= sp.startRow && i < sp.endRow

    go : Nat -> Nat -> List AddZeroProposal -> List AddZeroProposal
    go _ Z acc = reverse acc
    go r (S left) acc =
      let next = fromMaybe acc $ do
            MkRowEntry rmFn rmDef sp <- vecAt r batch.rowMeta
            guard (r >= sp.startRow && r < sp.nodeEnd && rmFn == sp.fnId)
            op <- vecAt r batch.opTag
            w  <- vecAt r batch.intWidth
            guard (op == 1 && w > 0)
            lRaw <- vecAt r batch.lhsRow
            rRaw <- vecAt r batch.rhsRow
            guard (lRaw >= 0 && rRaw >= 0)
            let lr : Nat = cast lRaw
                rr : Nat = cast rRaw
                trySide = \cand, surv, code => do
                  guard (inSpan sp cand && inSpan sp surv)
                  cz <- vecAt cand batch.isZeroInt
                  cw <- vecAt cand batch.intWidth
                  guard (cz == 1 && cw == w)
                  MkRowEntry sFn sDef _ <- vecAt surv batch.rowMeta
                  guard (sFn == sp.fnId)
                  pure (MkAddZeroProposal batch.revisionId sp.fnId r rmDef sDef code :: acc)
            trySide rr lr 1 <|> trySide lr rr 2
      in go (S r) left next

public export
record ProposalDiff where
  constructor MkProposalDiff
  falsePositives : List AddZeroProposal
  omissions      : List AddZeroProposal

checkCanon : Maybe Nat -> Nat -> Either BatchError ()
checkCanon Nothing _ = Right ()
checkCanon (Just prev) cur =
  if cur == prev then Left (BatchDuplicateRow cur)
  else if cur < prev then Left (BatchNonCanonicalRow prev cur)
  else Right ()

drainG : Maybe Nat -> List AddZeroProposal -> List AddZeroProposal -> List AddZeroProposal ->
         Either BatchError ProposalDiff
drainG _ [] fpRev omRev = Right (MkProposalDiff (reverse fpRev) (reverse omRev))
drainG prev (g :: gs) fpRev omRev = do
  checkCanon prev g.row
  drainG (Just g.row) gs (g :: fpRev) omRev

drainO : Maybe Nat -> List AddZeroProposal -> List AddZeroProposal -> List AddZeroProposal ->
         Either BatchError ProposalDiff
drainO _ [] fpRev omRev = Right (MkProposalDiff (reverse fpRev) (reverse omRev))
drainO prev (o :: os) fpRev omRev = do
  checkCanon prev o.row
  drainO (Just o.row) os fpRev (o :: omRev)

mergeValidated : (g : AddZeroProposal) -> (gs : List AddZeroProposal) ->
                 (o : AddZeroProposal) -> (os : List AddZeroProposal) ->
                 List AddZeroProposal -> List AddZeroProposal ->
                 Either BatchError ProposalDiff
mergeValidated g gs o os fpRev omRev = case compare g.row o.row of
  LT => case gs of
    [] => drainO (Just o.row) os (g :: fpRev) (o :: omRev)
    g' :: gs' => do
      checkCanon (Just g.row) g'.row
      mergeValidated g' gs' o os (g :: fpRev) omRev
  GT => case os of
    [] => drainG (Just g.row) gs (g :: fpRev) (o :: omRev)
    o' :: os' => do
      checkCanon (Just o.row) o'.row
      mergeValidated g gs o' os' fpRev (o :: omRev)
  EQ =>
    let (fp', om') = if g == o then (fpRev, omRev) else (g :: fpRev, o :: omRev)
    in case (gs, os) of
         ([], []) => Right (MkProposalDiff (reverse fp') (reverse om'))
         ([], o' :: os') => drainO (Just o.row) (o' :: os') fp' om'
         (g' :: gs', []) => drainG (Just g.row) (g' :: gs') fp' om'
         (g' :: gs', o' :: os') => do
           checkCanon (Just g.row) g'.row
           checkCanon (Just o.row) o'.row
           mergeValidated g' gs' o' os' fp' om'

||| Single-pass O(|gpu| + |oracle|) canonical merge comparator.
||| Rejects duplicate rows (`BatchDuplicateRow`) and non-increasing rows
||| (`BatchNonCanonicalRow`) on either stream.
export
compareProposals : (gpu, oracle : List AddZeroProposal) -> Either BatchError ProposalDiff
compareProposals [] os = drainO Nothing os [] []
compareProposals gs [] = drainG Nothing gs [] []
compareProposals (g :: gs) (o :: os) = mergeValidated g gs o os [] []

||| Verify GPU proposals match the independent CPU reference oracle exactly
||| in a single O(|gpu| + |oracle|) canonical merge.
export
verifyCanonicalProposals : (gpu, oracle : List AddZeroProposal) -> Either BatchError ()
verifyCanonicalProposals gpu oracle = do
  diff <- compareProposals gpu oracle
  case (diff.falsePositives, diff.omissions) of
    ([], []) => Right ()
    (fp :: _, _) => Left (BatchProposalMismatch fp.row (length diff.falsePositives) (length diff.omissions))
    ([], om :: _) => Left (BatchProposalMismatch om.row 0 (length diff.omissions))

||| End-to-end M2 Max crossover accounting separating cold compile from resident
||| amortized dispatch across N / 2N / 4N scaled batches.
public export
record CrossoverSample where
  constructor MkCrossoverSample
  rowCount         : Nat
  coldCompile      : Bool
  extractUs        : Double
  h2dUs            : Double
  compileOrCacheUs : Double
  dispatchUs       : Double
  gpuUs            : Double
  d2hUs            : Double
  decodeValidateUs : Double
  cpuOracleUs      : Double

export
totalGpuWallUs : CrossoverSample -> Double
totalGpuWallUs s =
  s.extractUs + s.h2dUs + s.compileOrCacheUs + s.dispatchUs + s.gpuUs + s.d2hUs + s.decodeValidateUs

export
gpuBeatsCpu : CrossoverSample -> Bool
gpuBeatsCpu s = totalGpuWallUs s < s.cpuOracleUs
