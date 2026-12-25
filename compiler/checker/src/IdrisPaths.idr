-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
module IdrisPaths

%default total

-- The release and commit of Idris the checker derives from. There is no
-- install prefix: whoever drives the checker passes one.
export
idrisVersion : ((Nat,Nat,Nat), String)
idrisVersion = ((0,8,0), "1c630e67c")
