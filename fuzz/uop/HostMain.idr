-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The pure properties of the middle end and its codec, then the native one.
module HostMain

import FuzzUOp.Native
import FuzzUOp.Props
import Test.Search
import Test.Search.Golden

main : IO ()
main = runProperties (pureProperties ++ [nativeProperty])
