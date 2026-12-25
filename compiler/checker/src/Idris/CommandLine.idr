-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Idris.CommandLine

import Core.Options

import Data.Maybe
import Libraries.Utils.String

%default total

||| The options a package's `opts` field may give, which is where the
||| checker reads options: the frontend parses its own command line.
public export
data CLOpt
  =
   ||| Don't implicitly import Prelude
  NoPrelude |
   ||| Set source directory
  SourceDir String |
   ||| Set build directory
  BuildDir String |
   ||| Set output directory
  OutputDir String |
   ||| Set the log level globally
  Logging LogLevel |
   ||| Add a package as a dependency
  PkgPath String |
  IgnoreMissingIPKG |
  Timing (Maybe Nat) |
   ||| Treat warnings as errors
  WarningsAsErrors |
   ||| Do not print shadowing warnings
  IgnoreShadowingWarnings |
   ||| Turn on %default total globally
  Total

||| An option by itself, or one that takes an argument: how an error shows
||| the argument, and what a value of it means, or what it should have been.
data Option = Alone CLOpt | Taking String (String -> Either String CLOpt)

checkNat : Integer -> Maybe Nat
checkNat n = toMaybe (n >= 0) (integerToNat n)

timing : String -> Either String CLOpt
timing "auto" = Right (Timing Nothing)
timing x = case parseSigned x >>= checkNat of
  Just n => Right (Timing (Just n))
  Nothing => Left "Nat or \"auto\""

logging : String -> Either String CLOpt
logging x = case parseLogLevel x of
  Just level => Right (Logging level)
  Nothing => Left "LogLevel"

option : String -> Maybe Option
option "--no-prelude" = Just (Alone NoPrelude)
option "--package" = Just (Taking "<package>" (\p => Right (PkgPath p)))
option "-p" = Just (Taking "<package>" (\p => Right (PkgPath p)))
option "--source-dir" = Just (Taking "<dir>" (\d => Right (SourceDir d)))
option "--build-dir" = Just (Taking "<dir>" (\d => Right (BuildDir d)))
option "--output-dir" = Just (Taking "<dir>" (\d => Right (OutputDir d)))
option "--total" = Just (Alone Total)
option "-Werror" = Just (Alone WarningsAsErrors)
option "-Wno-shadowing" = Just (Alone IgnoreShadowingWarnings)
option "--ignore-missing-ipkg" = Just (Alone IgnoreMissingIPKG)
option "--timing" = Just (Taking "<level>" timing)
option "--log" = Just (Taking "<log level>" logging)
option _ = Nothing

export
getOpts : List String -> Either String (List CLOpt)
getOpts [] = Right []
getOpts (flag :: args) = case option flag of
  -- A package's options are flags and their arguments, and name no file.
  Nothing => Left "Unknown flag \{flag}"
  Just (Alone opt) => map (opt ::) (getOpts args)
  Just (Taking shown meaning) => case args of
    [] => Left "Missing required argument \{shown} for flag \{flag}"
    x :: rest => case meaning x of
      Left expected => Left "Expected \{expected} argument \{show x} for flag \{flag}"
      Right opt => map (opt ::) (getOpts rest)
