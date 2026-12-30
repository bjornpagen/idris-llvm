-- expect-stdout: checked\n
module Main

-- Erased proofs, each covering: `Marker.mappedDrops`, `Contracts.
-- mappedContracts` (fourteen constructors against ten) and
-- `CaseBlock.erasedReduces`, whose case block's scrutinee fixes the
-- intermediate term its environment binds first. The tree an erased
-- definition's coverage is checked by takes first the arguments a run
-- keeps. Split on the indices first, an index ends at values no clause
-- has with the arguments that determine it unsplit, a case nothing
-- refutes: so the pinned Idris reports each not covering, naming only
-- impossible cases, and walks `mappedContracts`'s nested defaults past
-- minutes. Checking the modules this one imports is the test; the program
-- only runs.
-- The stock Idris is patched for it (upstream/110-coverage-erased-index-
-- first); the type checker has the change as its own code, and this test
-- checks it.

import Prelude
import Marker
import Contracts
import CaseBlock

main : IO ()
main = putStrLn "checked"
