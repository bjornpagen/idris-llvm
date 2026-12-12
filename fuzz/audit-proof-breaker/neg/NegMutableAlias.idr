-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Negative Attack 2.1: Attempt to create a mutable alias to the underlying
||| `MutableIndices` passed into `withFrozenIndices` by using the linear
||| `(1 raw : MutableIndices 4)` variable twice — once to freeze & validate,
||| and once to mutate slot 0 to 999999 after freezing.
||| MUST BE REJECTED by Idris 2's QTT linearity checker!
module NegMutableAlias

import ValidatedIndices

%default total

badMutableAliasViaWithFrozen : (1 raw : MutableIndices 4) -> IO ()
badMutableAliasViaWithFrozen raw =
  withFrozenIndices 10 raw
    (\_, rawErr => discardMutable rawErr)
    (\snap =>
      writeMutableIndex raw 0 999999 (\raw1 =>
        discardMutableAndFrozen raw1 snap))
