-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Standalone `Test.Search.Golden` CLI entrypoint for the whole-program
||| Idris 2 model-oracle & primitive semantics generative fuzzer.
module HostMain

import FuzzWhole.Props
import Test.Search
import Test.Search.Golden

export
main : IO ()
main = runProperties
  [ wholePrimitivesProperty
  , wholeAdtProperty
  , wholeSTProperty
  ]
