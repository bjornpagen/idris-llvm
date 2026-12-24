-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module TestReports

import Contractions
import System

main : IO ()
main = do
  _ :: dir :: args <- getArgs | _ => exitFailure
  verifyReports dir args
