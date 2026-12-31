-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Manifest

import Data.List
import Language.JSON
import System

%default total

export
dependency : JSON -> IO String
dependency (JObject [(name,_)]) = pure name
dependency _ = die "invalid package dependency"

export
location : String -> String
location "prelude" = ".toolchain/idris2/src/libs/prelude"
location "base" = ".toolchain/idris2/src/libs/base"
location "typecomb" = "third_party/typecomb/idris"
location "idris-llvm-checker" = "compiler/checker"
location "idris-llvm-foundation" = "compiler/uop"
location "idris-llvm-pipeline" = "compiler/uop"
location "idris-llvm-uop" = "compiler/uop"
location "idris-llvm-emit" = "compiler/uop"
location "idris-llvm-device" = "compiler/uop"
location "idris-llvm-front" = "compiler/front"
location lib = "libs/" ++ lib

export
manifest : String -> String
manifest name = location name ++ "/" ++ name ++ ".ipkg"

packageReader : IO (List String)
packageReader = do
  Nothing <- getEnv "IDRIS_LLVM_COMPILER"
    | Just compiler => timed [compiler]
  mScheme <- getEnv "IDRIS_BAZEL_SCHEME"
  mSo <- getEnv "IDRIS_BAZEL_IDRIS2_SO"
  case (mScheme, mSo) of
    (Just scheme, Just so) => do
      -- On macOS the command shell clears inherited loader paths.
      let (_, '/' :: dir) = break (== '/') (reverse (unpack so))
        | _ => die "missing directory in IDRIS_BAZEL_IDRIS2_SO"
      let app = pack (reverse dir)
      pure ["env", "LD_LIBRARY_PATH=" ++ app, "DYLD_LIBRARY_PATH=" ++ app,
            scheme, "--program", so, "--quiet"]
    _ => do
      Just root <- getEnv "IDRIS_LLVM_ROOT" | Nothing => die "missing IDRIS_LLVM_ROOT"
      timed [root ++ "/.toolchain/idris2/bin/idris2", "--quiet"]
  where
    timed : List String -> IO (List String)
    timed argv = do
      Just timeout <- getEnv "IDRIS_LLVM_TIMEOUT" | Nothing => die "missing IDRIS_LLVM_TIMEOUT"
      pure (timeout :: "300" :: argv)

-- Read the same manifest projection during bootstrap and native builds.
export
covering
packageInfo : String -> IO JSON
packageInfo path = do
  command <- packageReader
  (text, 0) <- System.Escaped.run (command ++ ["--dump-ipkg-json", path])
    | (out, status) => die (path ++ ": package reader failed (" ++ show status ++ ")\n" ++ out)
  Just (JObject fields) <- pure (Language.JSON.parse text)
    | _ => die (path ++ ": expected a package object from --dump-ipkg-json")
  pure (JObject fields)
