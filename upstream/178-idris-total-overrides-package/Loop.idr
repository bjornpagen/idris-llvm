-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| upstream/178-idris-total-overrides-package's reproducer: a package whose
||| options do not ask for totality, holding a function that does not
||| terminate. Pinned, `idris2 --total --build loop.ipkg` refused --total
||| as an option a package's options override, printed so, built nothing
||| and exited 0; and `idris2 --total --check` of a module reused an
||| import's TTC built under a weaker totality requirement, unless the
||| import was the main file. Patched, --total overrides a package's
||| options, the build reports `loop` as not total and exits 1, a refused
||| option exits 1, and every module built from source is built again when
||| its TTC was checked under a weaker requirement than the session's.
module Loop

export
loop : Nat -> Nat
loop n = loop n
