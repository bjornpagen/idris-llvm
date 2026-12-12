-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Public numerical ML operations, typed strided matrix views, explicit
||| arithmetic contracts, and immutable input bindings built directly over
||| `Array` and `Array.Core`.
module Array.ML

import public Array.ML.Contract
import public Array.ML.View
import public Array.ML.Ops
import public Array.ML.Session

%default total
