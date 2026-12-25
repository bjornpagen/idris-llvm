-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Libraries.Text.PrettyPrint.Prettyprinter.Util

import Data.String
import Libraries.Text.PrettyPrint.Prettyprinter.Doc

%default total

||| Optionally annotate a document
export
annotateM : Maybe ann -> Doc ann -> Doc ann
annotateM = maybe id annotate

||| The words of a text, on one line and a space apart.
export
reflow : String -> Doc ann
reflow = pretty0 . unwords . words
