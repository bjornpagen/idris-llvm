-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Self

import Language.JSON
import System

%default total

||| Exercise the installed parser. The bootstrap compares the printed
||| revision with the one it independently selected from the lock file.
main : IO ()
main = do
  [_, contents] <- getArgs | _ => exitFailure
  Just (JString revision) <- pure (parse contents >>= lookup "llvm" >>= lookup "revision")
    | _ => die "missing LLVM revision in toolchain lock"
  putStrLn revision
