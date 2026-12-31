-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Idris.Syntax.Pragmas

import Core.FC
import Core.Name.Ident
import Parser.Lexer.Pragma

%default total

||| A pragma a module writes, and where.
public export
record PragmaUse where
  constructor MkPragmaUse
  kind : KwPragma
  loc : FC

%prefix_record_projections off

||| A name that casts, crashes or asserts past what the checker proves.
public export
namesHatch : String -> Bool
namesHatch name = name `elem` ["prim__believe_me", "believe_me", "prim__crash", "idris_crash",
                               "assert_total", "assert_smaller", "assert_linear"]

||| What a module's source spells, as the lexer gave it to the parser: each
||| escape hatch a name, or the last part of a namespaced name, spells, where
||| it is first spelled; and each hole, where it is written. Elaboration can
||| erase both, so a checked module keeps them.
public export
record SourceSpelling where
  constructor MkSourceSpelling
  hatches : List (Ident, FC)
  holes : List (Ident, FC)

%prefix_record_projections on

public export
data LangExt
  = ElabReflection
