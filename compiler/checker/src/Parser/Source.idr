-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Parser.Source

import public Parser.Lexer.Source
import public Parser.Rule.Source
import public Parser.Unlit

import Core.Context
import Core.Core
import Core.Name
import Core.FC

import Idris.Syntax.Pragmas
import Idris.Syntax.Tree

import Libraries.Data.IntMap

%default total

lexSource : (origin : OriginDesc) ->
            Maybe LiterateStyle -> Lexer -> String ->
            Either Error (List (Located ()), List (Located RawToken))
lexSource origin lit reject str
    = do str <- mapFst (fromLitError origin) $ unlit lit str
         mapFst (fromLexError origin) $ lexTo reject str

||| The tokens, the identifiers they spell interned: text becomes an
||| identifier here, where a source enters the compiler, so no rule of the
||| grammar interns.
internTokens : {auto c : Ref Ctxt Defs} ->
               List (Located RawToken) -> Core (List (Located Token))
internTokens toks
    = do defs <- get Ctxt
         Core.traverse (internToken defs.gamma.idents) toks
  where
    internToken : Ref Interned Idents -> Located RawToken -> Core (Located Token)
    internToken ids tok
        = do val <- traverseIdents @{Applicative.CORE} (internWith ids) tok.val
             pure (MkLocated val tok.bounds)

||| What the tokens of a source of `origin` spell (`SourceSpelling`): those
||| before them, `seen` and `spelt` (last first), and `holes` (last first).
spellingOf : OriginDesc -> (seen : IntMap ()) -> (spelt : List Ident) -> (holes : List (Ident, FC)) ->
             List (Located Token) -> SourceSpelling
spellingOf origin seen spelt holes [] = MkSourceSpelling (reverse spelt) (reverse holes)
spellingOf origin seen spelt holes (tok :: toks)
    = case tok.val of
           Ident i => spelling i
           DotSepIdent _ i => spelling i
           HoleIdent h => let b = tok.bounds in
                              spellingOf origin seen spelt
                                         ((h, MkFC origin (b.startLine, b.startCol) (b.endLine, b.endCol)) :: holes) toks
           _ => spellingOf origin seen spelt holes toks
  where
    spelling : Ident -> SourceSpelling
    spelling i = case lookup (identId i) seen of
                      Just () => spellingOf origin seen spelt holes toks
                      Nothing => spellingOf origin (insert (identId i) () seen) (i :: spelt) holes toks

-- The parse tree a grammar made is frozen and read here, once the parse is
-- done, so the syntax a parse gives is made once, of what it kept.
parseTokens : {0 e : Bool} -> (origin : OriginDesc) ->
              ({0 n : Nat} -> BRule n False e (Read ty)) ->
              Tokens Token ->
              Either Error (List Warning, List PragmaUse, ty)
parseTokens origin p toks
    = do (st, ws, reader) <- mapFst (fromParsingErrors origin) $ parseWith parsing p toks
         let (uses, tree) = madeBy st
         let Just frozen = frozenTree tree
             | Nothing => Left (InternalError "A parse tree has a child that is none of its nodes")
         let Just parsed = reader frozen
             | Nothing => Left (InternalError "A parse tree decodes to no syntax")
         let ws = ws <&> \ (mb, warn) =>
                    let mkFC = \ b => MkFC origin (startBounds b) (endBounds b)
                    in ParserWarning (maybe EmptyFC mkFC mb) warn
         pure (ws, uses, parsed)

||| A source parsed: its warnings, the pragmas it writes, what its tokens
||| spell and what `p` reads of it.
export
runParserTo : {auto c : Ref Ctxt Defs} -> {0 e : Bool} ->
              (origin : OriginDesc) ->
              Maybe LiterateStyle -> Lexer ->
              String -> ({0 n : Nat} -> BRule n False e (Read ty)) ->
              Core (Either Error (List Warning, List PragmaUse, SourceSpelling, ty))
runParserTo origin lit reject str p
    = case lexSource origin lit reject str of
           Left err => pure (Left err)
           Right (_, toks) =>
             case refusedIn toks of
                  Just err => pure (Left err)
                  Nothing =>
                    do itoks <- internTokens toks
                       pure $ do (ws, uses, parsed) <- parseTokens origin p (columns itoks)
                                 pure (ws, uses, spellingOf origin empty [] [] itoks, parsed)
  where
    -- The first pragma the checker refuses that the tokens write, refused
    -- where it is written: the checker cannot go on past one, so a source
    -- that writes one is refused before it is parsed, and no rule of the
    -- grammar reads one.
    refusedIn : List (Located RawToken) -> Maybe Error
    refusedIn [] = Nothing
    refusedIn (tok :: toks) = case tok.val of
      Pragma k => case refusedPragma k of
        Just why => let b = tok.bounds in
                        Just (Unsupported (MkFC origin (b.startLine, b.startCol) (b.endLine, b.endCol))
                                          (RefusedPragma k why))
        Nothing => refusedIn toks
      _ => refusedIn toks

export
runParser : {auto c : Ref Ctxt Defs} -> {0 e : Bool} ->
            (origin : OriginDesc) -> Maybe LiterateStyle -> String ->
            ({0 n : Nat} -> BRule n False e (Read ty)) ->
            Core (Either Error (List Warning, List PragmaUse, SourceSpelling, ty))
runParser origin lit = runParserTo origin lit (pred $ const False)
