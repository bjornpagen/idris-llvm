-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
-- The process the program runs in, by its id: built by the stock Idris and
-- started through its launcher, the program prints the id of its own
-- process, which is the one its caller started only if the launcher
-- replaced itself with the program.
module Main

import System

main : IO ()
main = getPID >>= printLn
