-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Negative compile-time QTT test #1: mutating `raw : MutableIndices n` after
||| `freezeAndValidate` / `withFrozenIndices` has consumed it MUST be rejected
||| by the Idris 2 typechecker.
module NegMutateAfterFreeze

import ValidatedIndices

%default total

badMutateAfterFreeze : (rows : Nat) -> (1 raw : MutableIndices n) -> IO ()
badMutateAfterFreeze rows raw =
  withFrozenIndices rows raw
    (\_, raw' => discardMutable raw')
    (\snap =>
      writeMutableIndex raw 0 99 (\raw2 =>
        discardMutableAndFrozen raw2 snap))
