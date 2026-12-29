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
import UOp.Id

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

mergeValidated : (gpu, oracle : List AddZeroProposal) ->
                 (lastG, lastO : Maybe Nat) ->
                 List AddZeroProposal -> List AddZeroProposal -> Either BatchError ProposalDiff
mergeValidated [] [] _ _ fp om = Right (MkProposalDiff (reverse fp) (reverse om))
mergeValidated (g :: gs) [] pg po fp om = do
  checkCanon pg g.row
  mergeValidated gs [] (Just g.row) po (g :: fp) om
mergeValidated [] (o :: os) pg po fp om = do
  checkCanon po o.row
  mergeValidated [] os pg (Just o.row) fp (o :: om)
mergeValidated gpu@(g :: gs) oracle@(o :: os) pg po fp om = do
  checkCanon pg g.row
  checkCanon po o.row
  case compare g.row o.row of
    LT => mergeValidated gs oracle (Just g.row) po (g :: fp) om
    GT => mergeValidated gpu os pg (Just o.row) fp (o :: om)
    EQ => if g == o then mergeValidated gs os (Just g.row) (Just o.row) fp om
                    else mergeValidated gs os (Just g.row) (Just o.row) (g :: fp) (o :: om)

||| Single-pass O(|gpu| + |oracle|) canonical merge comparator.
||| Rejects duplicate rows (`BatchDuplicateRow`) and non-increasing rows
||| (`BatchNonCanonicalRow`) on either stream.
export
compareProposals : (gpu, oracle : List AddZeroProposal) -> Either BatchError ProposalDiff
compareProposals gpu oracle = mergeValidated gpu oracle Nothing Nothing [] []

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
