-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module Parser.Package

import public Parser.Lexer.Package
import public Parser.Rule.Package
import public Parser.Support

import Core.Core
import Core.FC
import System.File

%default total

export
runParser : (fname : String) -> (str : String) -> Rule ty -> Either Error ty
runParser fname str p =
  case lex str of
    Left err => Left (fromLexError4 (PhysicalPkgSrc fname) err)
    Right toks =>
      case p toks of
        PkgOk _ val     => Right val
        PkgErr _ errs   => Left (fromParsingErrors (PhysicalPkgSrc fname) errs)

export
covering
parseFile : (fname : String) -> Rule ty -> IO (Either Error ty)
parseFile fname p =
  do Right str <- readFile fname
         | Left err => pure (Left (FileErr fname err))
     pure (runParser fname str p)
