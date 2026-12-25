-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module FuzzMain

import FuzzST
import Test.Search.Golden

main : IO ()
main = runProperties stProperties
