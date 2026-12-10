-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- The role a constructor plays in a `Nat`-like type, its zero or its
-- successor: one of the constructor's flags, which elaboration decides and
-- a TTC keeps, read where a type is taken as a natural (the checker's
-- literals, the frontend's numerals). The module holds no expression to
-- compile, since the frontend reads checked TT.
module Core.CompileExpr

%default total

public export
data ConInfo = ZERO -- zero of a nat-like type
             | SUCC -- successor of a nat-like type

export
Show ConInfo where
  show ZERO = "[zero]"
  show SUCC = "[succ]"

export
Eq ConInfo where
  ZERO == ZERO = True
  SUCC == SUCC = True
  _ == _ = False
