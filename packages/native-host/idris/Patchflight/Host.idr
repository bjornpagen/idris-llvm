-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typed Idris 2 entrypoint for the separately verified Patchflight Tokio Host
||| Component (`patchflight/host-abi/v1`, matching `contracts/host-abi.v1.json`).
|||
||| Re-exports `Patchflight.Host.Core`, `Patchflight.Host.DbPlan` (T11 linear
||| single-exchange database plans), and `Patchflight.Host.SqsBatch` (SQS
||| Standard batch ops <= 10) so `--host-package packages/native-host/dist`
||| exposes the full typed host surface in one verified binding package.
module Patchflight.Host

import public Patchflight.Host.Core
import public Patchflight.Host.DbPlan
import public Patchflight.Host.SqsBatch
