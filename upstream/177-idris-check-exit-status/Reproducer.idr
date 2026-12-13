-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| upstream/177-idris-check-exit-status's reproducer: a module importing
||| one that does not exist. `idris2 --check Reproducer.idr` reports
||| "Module Missing.Module not found" and, pinned, exits 0: the driver chose
||| the status by whether the first error had a source line, and the error
||| a missing import's TTC gives has none, as a missing input file's has
||| none. Patched, a command line that loads, compiles or runs something
||| exits 1 when loading the file or any step it asked for failed.
||| `idris2 --check NoSuchFile.idr` and `idris2 -o x Reproducer.idr` exit 1
||| too.
module Main

import Missing.Module

main : IO ()
main = pure ()
