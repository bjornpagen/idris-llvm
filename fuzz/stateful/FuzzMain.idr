-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Unified CLI runner for the Lane 5 stateful `Machine`, hostile `UIR\x01`/
||| `UIRM\x01` wire + `UOp.Arena`, and deterministic `Interleave` suites.
module FuzzMain

import FuzzInterleave
import FuzzST
import FuzzWire
import Test.Search
import Test.Search.Golden

main : IO ()
main = runProperties (stProperties ++ wireProperties ++ interleaveProperties)
