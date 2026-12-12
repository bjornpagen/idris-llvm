-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Negative Attack 2.5 (Regression for Exploit V2): Attempt to escape the
||| rank-2 scoped `ReadOnlyIndices s rows n` handle out of `withFrozenReadOnly`
||| so it could be read after `thaw` + mutation.
||| MUST BE REJECTED by Idris 2's rank-2 skolem escape checker!
module NegEscapeReadOnly

import ValidatedIndices

%default total

badEscapeReadOnly : (1 snap : FrozenIndices 10 4) -> IO (ReadOnlyIndices () 10 4)
badEscapeReadOnly snap =
  withFrozenReadOnly snap
    (\s, ro, _, _ => pure {f = IO} ro)
    (\snap1, leaked => discardFrozenThen snap1 (pure {f = IO} leaked))
