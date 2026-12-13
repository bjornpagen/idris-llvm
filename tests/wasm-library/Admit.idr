-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Admit

%default total

export
admit : Bool -> String -> String -> Either String String
admit enabled wanted login =
  if enabled && wanted == login then Right login else Left wanted
