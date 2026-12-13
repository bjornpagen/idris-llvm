-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Manifest

import Language.JSON
import System

%default total

export
stockCommand : IO (List String)
stockCommand = do
  Just root <- getEnv "IDRIS_LLVM_ROOT" | Nothing => die "missing IDRIS_LLVM_ROOT"
  Just timeout <- getEnv "IDRIS_LLVM_TIMEOUT" | Nothing => die "missing IDRIS_LLVM_TIMEOUT"
  pure [timeout, "300", root ++ "/.toolchain/idris2/bin/idris2", "--quiet"]

-- The pinned compiler resolves the package grammar, including multiline fields.
export
covering
packageInfo : String -> IO JSON
packageInfo path = do
  command <- stockCommand
  (text, 0) <- System.Escaped.run (command ++ ["--dump-ipkg-json", path])
    | (out, status) => die (path ++ ": package reader failed (" ++ show status ++ ")\n" ++ out)
  Just (JObject fields) <- pure (Language.JSON.parse text)
    | _ => die (path ++ ": expected a package object from --dump-ipkg-json")
  pure (JObject fields)
