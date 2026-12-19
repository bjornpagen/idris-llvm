-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Standalone `Test.Search.Golden` CLI entrypoint for the `Core.ParallelCheck`
||| generative fuzzing suite.
module HostMain

import FuzzChecker.ParallelProp
import Test.Search
import Test.Search.Golden

export
main : IO ()
main = runProperties
  [ parallelWavesProperty
  ]
