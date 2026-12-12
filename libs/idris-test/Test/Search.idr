-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Umbrella module re-exporting the pure two-host search & property testing
||| core (`Finite`, `Random`, `Tape`, `Gen`, `Swarm`, `Features`, `Mutate`,
||| `Shrink`, `Oracle`, `Machine`, `Interleave`, `Property`).
|||
||| For upstream `Test.Golden` CLI and mixed-suite integration, also import
||| `Test.Search.Golden`.
module Test.Search

import public Test.Search.Finite
import public Test.Search.Random
import public Test.Search.Tape
import public Test.Search.Gen
import public Test.Search.Swarm
import public Test.Search.Features
import public Test.Search.Mutate
import public Test.Search.Shrink
import public Test.Search.Oracle
import public Test.Search.Machine
import public Test.Search.Interleave
import public Test.Search.Property

%default total
