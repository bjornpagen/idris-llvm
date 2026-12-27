-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Read-only lookup helpers for tests. All unchecked step installers are retired.
module UOp.Pass.Pipeline.Steps

import Data.List
import UOp.Arena
import UOp.Check

%default total

public export
findFn : String -> UIRModule -> Tested FnGraph
findFn nm m = maybe (Left (Broken ("missing function " ++ nm))) Right (find (\fg => fg.fnName == nm) m.fns)

export
(.entryName) : UIRModule -> String
(.entryName) m = maybe "no entry" (.fnName) (find (\fg => fg.fnId == m.entry) m.fns)
