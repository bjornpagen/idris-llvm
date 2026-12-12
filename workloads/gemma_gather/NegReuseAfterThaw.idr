-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Negative compile-time QTT test #2: reusing `snap : FrozenIndices rows n`
||| after `thaw snap` has linearly consumed the validation proof MUST be
||| rejected by the Idris 2 typechecker.
module NegReuseAfterThaw

import ValidatedIndices

%default total

badReuseAfterThaw : (1 snap : FrozenIndices rows n) -> (MutableIndices n, MutableIndices n)
badReuseAfterThaw snap = (thaw snap, thaw snap)
