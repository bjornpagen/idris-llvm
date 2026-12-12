-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Negative Attack 2.2: Freeze & validate indices via `withFrozenIndices`, call
||| `thaw` to mutate element 0 to an out-of-bounds value (999999), and then
||| attempt to reuse the old `FrozenIndices` witness.
||| MUST BE REJECTED by Idris 2's QTT linearity checker!
module NegReuseAfterThaw

import ValidatedIndices

%default total

badReuseAfterThaw : (1 raw : MutableIndices 4) -> IO ()
badReuseAfterThaw raw =
  withFrozenIndices 10 raw
    (\_, rawErr => discardMutable rawErr)
    (\snap =>
      let mut = thaw snap
      in writeMutableIndex mut 0 999999 (\mut1 =>
           discardMutableThen mut1 $
           readFrozenIndex snap 0 (\snap1, _ => discardFrozen snap1)))
