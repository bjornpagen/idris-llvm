-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Between

import Hidden
import Indexed

%default total

public export
Three : Type
Three = Held 2

public export
three : Three
three = Box 3 Refl
