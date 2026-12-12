-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady, University of St Andrews
-- Copyright (c) 2026 Bjorn Pagen

||| JSON values and complete-document parsing.
module Language.JSON

import public Language.JSON.Data
import public Text.Bounded
import Language.JSON.Parser

%default total

||| Read one JSON document, including any surrounding JSON whitespace.
export
parse : String -> Maybe JSON
parse = parseDocument
