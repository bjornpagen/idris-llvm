-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Idris.REPL.Opts

import Idris.Syntax

import Typecomb.Core.Cursor

%default total

namespace VerbosityLvl
  public export
  data VerbosityLvl =
   ||| Suppress all message output to `stdout`.
   NoneLvl |
   ||| Keep only errors.
   ErrorLvl |
   ||| Keep everything.
   InfoLvl

-- The state that decides how messages are printed.
public export
record REPLOpts where
  constructor MkREPLOpts
  verbosity : VerbosityLvl
  currentElabSource : Maybe SourceBuf

export
defaultOpts : VerbosityLvl -> REPLOpts
defaultOpts verbosity
    = MkREPLOpts
        { verbosity = verbosity
        , currentElabSource = Nothing
        }

export
data ROpts : Type where

export
setCurrentElabSource : {auto o : Ref ROpts REPLOpts} ->
                       SourceBuf -> Core ()
setCurrentElabSource src = update ROpts { currentElabSource := Just src }

export
getCurrentElabSource : {auto o : Ref ROpts REPLOpts} ->
                       Core String
getCurrentElabSource = maybe (pure "") (\sb => coreLift (sliceUtf8IO sb 0 (sourceLen sb))) . currentElabSource =<< get ROpts
