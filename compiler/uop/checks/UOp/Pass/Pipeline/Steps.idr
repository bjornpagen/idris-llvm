-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Observe checked subjects. Local stage probes return data for the evaluator,
||| never a revision, a source authorization or an emission image.
module UOp.Pass.Pipeline.Steps

import Data.List
import UOp.Arena
import UOp.Check
import UOp.ExtSym
import UOp.Op
import UOp.Wire

%default total

export
entryGraph : UIRModule -> Tested FnGraph
entryGraph m = maybe (Left (Broken ("missing entry " ++ show m.entry))) Right (find (\fg => fg.fnId == m.entry) m.fns)

export
roundTrip : String -> Phase -> UIRModule -> Tested (UIRModule, String)
roundTrip label ph m = do
  (written, _) <- assertOk (label ++ " numbering") (numbered m)
  decoded <- assertOk (label ++ " decode") (decodeModule (encodeModule written))
  _ <- assertOk (label ++ " linkage") (checkLinked ph noImports decoded)
  msg <- assertEq label True (decoded == written)
  Right (decoded, msg)
