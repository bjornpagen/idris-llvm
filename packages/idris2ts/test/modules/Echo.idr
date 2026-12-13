-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Echo

%default total

||| Keep the complete text, including NUL and non-BMP scalars.
export
echo : String -> String
echo text = text
