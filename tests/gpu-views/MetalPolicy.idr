-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module MetalPolicy

import Array.Gpu

%default total

schedule : PlanRequest (ProfMetal MetalM2)
schedule = ReqElement
