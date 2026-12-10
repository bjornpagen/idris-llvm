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

||| What a module's source spells, as the lexer gave it to the parser: each
||| identifier a name, or the last part of a namespaced name, spells, once,
||| in the order first spelled; and each hole, where it is written. A
||| checked module keeps it, so that a reader of what the source spells
||| (an escape hatch, which elaboration can erase) reads it there and lexes
||| nothing.
public export
record SourceSpelling where
  constructor MkSourceSpelling
  identifiers : List Ident
  holes : List (Ident, FC)

%prefix_record_projections on

public export
data LangExt
  = ElabReflection

export
Show LangExt where
  show ElabReflection = "ElabReflection"

export
Eq LangExt where
  ElabReflection == ElabReflection = True
