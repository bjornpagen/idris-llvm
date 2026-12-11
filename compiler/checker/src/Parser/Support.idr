-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module Parser.Support

import public Parser.Lexer.Tape
import public Parser.Cursor
import Libraries.Data.String.Extra
import Libraries.Text.Bounded
import Libraries.Text.PrettyPrint.Prettyprinter

import Core.TT
import Core.Core
import Parser.Unlit
import public Parser.Support.Escaping

%default total

export
fromLitError : OriginDesc -> LiterateError -> Error
fromLitError origin (MkLitErr l c _) = LitFail (MkFC origin (l, c) (l, c + 1))

export
fromLexError : OriginDesc -> (StopReason, Int, Int) -> Error
fromLexError origin (ComposeNotClosing begin end, _, _)
    = LexFail (MkFC origin begin end) "Bracket is not properly closed."
fromLexError origin (_, l, c)
    = LexFail (MkFC origin (l, c) (l, c + 1)) "Can't recognise token."

export
fromLexError4 : OriginDesc -> (StopReason, Int, Int, String) -> Error
fromLexError4 origin (r, l, c, _) = fromLexError origin (r, l, c)

export
fromParsingErrors : OriginDesc -> List1 ParsingError -> Error
fromParsingErrors origin = ParseFail . (map fromError)
  where
    fromError : ParsingError -> (FC, String)
    fromError (Error msg Nothing)
        = (MkFC origin (0, 0) (0, 0), msg +> '.')
    fromError (Error msg (Just t))
        = let start = startBounds t; end = endBounds t in
            let fc = if start == end
                      then MkFC origin start (mapSnd (+1) start)
                      else MkFC origin start end
            in (fc, msg +> '.')

export
getCharLit : String -> Maybe Char
getCharLit str
   = do e <- unescape 0 str
        case unpack e of
             [c] => Just c
             [] => Just '\0000' -- parsed the NULL character that terminated the string!
             _ => Nothing
