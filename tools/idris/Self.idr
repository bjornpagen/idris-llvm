-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Self

import Language.JSON
import System

%default total

||| Exercise the installed parser and check its result against the revision
||| the bootstrap independently selected from the lock file.
export
checkRevision : String -> String -> Either String String
checkRevision contents expected = do
  Just (JString actual) <- pure (parse contents >>= lookup "llvm" >>= lookup "revision")
    | _ => Left "missing LLVM revision in toolchain lock"
  if actual == expected then Right actual else Left "incorrect LLVM revision"

main : IO ()
main = do
  [_, contents, expected] <- getArgs | _ => exitFailure
  either die putStrLn (checkRevision contents expected)
