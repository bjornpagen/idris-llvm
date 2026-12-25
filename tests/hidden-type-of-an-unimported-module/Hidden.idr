-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Hidden

import Indexed

%default total

public export
Held : Nat -> Type
Held n = Holds (next n)
