-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
module Core.Identity

%default total

||| The number that names this checker in every module it checks: another
||| checker reads none of them. Staging the sources for a build adds its value,
||| which follows from their bytes. A checker built without that is refused.
export
ttcVersion : Int
