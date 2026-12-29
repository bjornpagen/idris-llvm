-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Non-recursive expression hierarchy (`simplerExpr` -> `simpleExpr` ->
||| `appExpr` -> `opExpr` -> `expr` -> `typeExpr`).
module Idris.Parser.Expr

import Array
import Data.So
import Parser.Rule.Source
import Idris.Parser.Common
import Idris.Parser.ExprAtom

%default total

%hide Core.Core.(>>)
%hide Core.Core.(>>=)
%hide Core.Core.pure
%hide Core.Core.(<*>)
%hide Core.Core.traverse
%hide Core.Core.map

data ParenEnclosure = DottedExpr | QuotedExpr

-- Indexed by body type so body parser, closer, and AST constructor cannot disagree.
data ExprEnclosure : Type -> Type where
  EncParen : ParenEnclosure -> ExprEnclosure PTerm
  EncName  : ExprEnclosure Name
  EncDecl  : ExprEnclosure (List1 PDecl)

enclosureCloser : {0 a : Type} -> ExprEnclosure a -> Reserved
enclosureCloser (EncParen _) = SymParenClose
enclosureCloser EncName      = SymBraceClose
enclosureCloser EncDecl      = SymBracketClose

buildEnclosure : {0 a : Type} -> ExprEnclosure a -> FC -> a -> PTerm
buildEnclosure (EncParen DottedExpr) fc tm = PDotted fc tm
buildEnclosure (EncParen QuotedExpr) fc tm = PQuote fc tm
buildEnclosure EncName               fc nm = PQuoteName fc nm
buildEnclosure EncDecl               fc ds = PQuoteDecl fc (collectDefs (forget ds))

parseEnclosureBody : {0 bound, rem, r1 : Nat} -> {0 a : Type} -> ExprEnclosure a ->
                     IndentInfo -> PRead -> Rec bound -> (0 le : LTE rem bound) ->
                     (0 lt1 : Step True r1 rem) -> PState r1 -> IO (PRes True r1 a)
parseEnclosureBody (EncParen _) indents env rec le lt1 s1 = callType rec env (transitive (stepLt lt1) le) pdef indents s1
parseEnclosureBody EncName _ env _ _ _ s1 = parseName env s1
parseEnclosureBody EncDecl _ env rec le lt1 s1 =
  parseNonEmptyBlock env rec.acc (transitive (stepLte lt1) le) s1
    (\ind, leStep, s' => callDecl rec env (ltLe leStep (transitive (stepLt lt1) le)) ind s')

parseEnclosure : {0 a : Type} -> ExprEnclosure a -> IndentInfo -> PRead ->
                 {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseEnclosure enc indents env rec le st =
  located env st (buildEnclosure enc) $
    andThen StepSame (stepToken env st) $ \lt, st, _ =>
    andThen lt (parseEnclosureBody enc indents env rec le lt st) $ \lt, st, body =>
    andThen lt (expectSym (enclosureCloser enc) env st) $ \lt, st, _ =>
    pure (DOk lt st body)

parseBracketedEntry : IndentInfo -> PRead ->
                      {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseBracketedEntry indents env rec le st =
  andThen StepSame (stepTokenWithBounds env st) $ \lt, st, start =>
  andThen lt (parseBracketedExpr start indents env rec (transitive (stepLt lt) le) st) $ \lt, st, e =>
  pure (DOk lt st e)

parseSimplerNonTilde : IndentInfo -> PRead ->
                       {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseSimplerNonTilde indents env rec le st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_IDENT then do
      t1 <- tapeTagIO env.tape (pos + 1)
      if t1 == TOK_SYM_AT then
        -- `x@expr`
        located env st (\fc, (x, e) => PAs fc x.fc x.val e) $
          andThen StepSame (withFC env st (parseUserName env)) $ \lt, st, x =>
          andThen lt (expectSym SymAt env st) $ \lt, st, _ =>
          andThen lt (callSimple rec env (transitive (stepLt lt) le) indents st) $ \lt, st, e =>
          pure (DOk lt st (x, e))
        else if t1 == TOK_SYM_DOT_IDIOM then parseIdiomExpr indents env rec le st
        else parseAtom env st
    else if t == TOK_DOT_SEP then do
      t1 <- tapeTagIO env.tape (pos + 1)
      if t1 == TOK_SYM_DOT_IDIOM then parseIdiomExpr indents env rec le st
        else parseAtom env st
    else if t == TOK_SYM_IDIOM then parseIdiomExpr indents env rec le st
    else if t == TOK_SYM_PAREN then do
      -- `(op)` is an atom. Anything else is bracketed, `(reserved)` tried as an atom first.
      t1 <- tapeTagIO env.tape (pos + 1)
      t2 <- tapeTagIO env.tape (pos + 2)
      let singleTok = t2 == TOK_SYM_PAREN_CLOSE && t1 /= TOK_SYM_PAREN_CLOSE
      if singleTok && (t1 == TOK_SYMBOL || t1 == TOK_DOT_IDENT) then
        parseAtom env st
        else if singleTok && isReservedTag t1 then
          altIO st (parseAtom env) (parseBracketedEntry indents env rec le)
        else parseBracketedEntry indents env rec le st
    else if t == TOK_STR_BEGIN_SINGLE then parseSinglelineStr pdef indents env rec le st
    else if t == TOK_STR_BEGIN_MULTI then parseMultilineStr pdef indents env rec le st
    else if t == TOK_SYM_BRACE || t == TOK_KW_RECORD then parseRecordUpdate indents env rec le st
    else if t == TOK_SYM_SNOC_BRACKET then
      andThen StepSame (stepTokenWithBounds env st) $ \lt, st, start =>
      andThen lt (parseSnocListExpr start indents env rec (transitive (stepLt lt) le) st) $ \lt, st, e =>
      pure (DOk lt st e)
    else if t == TOK_SYM_BRACKET || t == TOK_SYM_LIST_BRACKET then
      andThen StepSame (stepTokenWithBounds env st) $ \lt, st, start =>
      andThen lt (parseListExpr start indents env rec (transitive (stepLt lt) le) st) $ \lt, st, e =>
      pure (DOk lt st e)
    else if t == TOK_SYM_DOT_PAREN then parseEnclosure (EncParen DottedExpr) indents env rec le st
    else if t == TOK_SYM_QUOTE_PAREN then parseEnclosure (EncParen QuotedExpr) indents env rec le st
    else if t == TOK_SYM_QUOTE_BRACE then parseEnclosure EncName indents env rec le st
    else if t == TOK_SYM_QUOTE_BRACKET then parseEnclosure EncDecl indents env rec le st
    else if t == TOK_SYM_BANG then
      located env st (\fc, e => PBang (virtualiseFC fc) e) $
        andThen StepSame (stepToken env st) $ \lt, st, _ =>
        andThen lt (callSimple rec env (transitive (stepLt lt) le) indents st) $ \lt, st, e =>
        pure (DOk lt st e)
    else if t == TOK_PRAGMA then do
      ax <- tapeAuxIO env.tape pos
      if cast ax == pragmaTag KwLogging then
        located env st (\fc, (lvl, e) => PUnifyLog fc lvl e) $
          andThen StepSame (parsePragma KwLogging env st) $ \lt, st, _ =>
          andThen lt (optMaybeIO st (parseSimpleStr env)) $ \lt, st, mTopic =>
          andThen lt (parseIntLit env st) $ \lt, st, lvl =>
          andThen lt (callExpr rec env (transitive (stepLt lt) le) pdef indents st) $ \lt, st, e =>
          pure (DOk lt st (mkLogLevel' (map (split ('.' ==)) mTopic) (integerToNat lvl), e))
        else parseAtom env st
    else if t == TOK_SYM_BACKSLASH then
      withWarn TrailingLambda env st (parseLam indents env rec le)
    else parseAtom env st

export
parseSimplerExpr : IndentInfo -> PRead ->
                   {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseSimplerExpr indents env rec le st = go (stepAccLe rec.acc le) le st
  where
    go : {0 cur : Nat} -> (0 _ : Accessible LT cur) -> (0 leC : LTE cur bound) -> PState cur -> IO (PRes True cur PTerm)
    go (Access recG) leC s = do
      t <- tapeTagIO env.tape (dsPos s)
      if t == TOK_SYM_TILDE then
        located env s PUnquote $
          andThen StepSame (stepToken env s) $ \lt, s, _ =>
          andThen lt (go (recG _ (stepLt lt)) (transitive (stepLte lt) leC) s) $ \lt, s, e =>
          pure (DOk lt s e)
        else parseSimplerNonTilde indents env rec leC s

export
parseSimpleExpr : IndentInfo -> PRead ->
                  {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseSimpleExpr indents env rec le st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_DBG_LOC || t == TOK_DBG_FILE || t == TOK_DBG_LINE || t == TOK_DBG_COL then
    parseDebugString env st
    else if t == TOK_DOT_IDENT then
      located env st (\fc, ps => PPostfixAppPartial fc (map (\p => (p.fc, p.val)) (forget ps))) $
        someIO rec.acc le st (\_, s' => withFC env s' (parsePostfixProj env))
    else
      let sPos = dsPos st in
      andThen StepSame (parseSimplerExpr indents env rec le st) $ \lt1, st, root => do
      t2 <- tapeTagIO env.tape (dsPos st)
      if t2 /= TOK_DOT_IDENT then pure (DOk lt1 st root)
        else
          andThen lt1 (manyIO rec.acc (transitive (stepLte lt1) le) st
                         (\_, s' => withFC env s' (parsePostfixProj env))) $ \lt2, st, projs =>
          case projs of
            [] => pure (DOk lt2 st root)
            _  => do
              fc <- spanFCIO env sPos (dsPos st)
              pure (DOk lt2 st (PPostfixApp fc root (map (\p => (p.fc, p.val)) projs)))

||| One of the words `Lazy`, `Inf`, `Delay` and `Force`, which the caller has
||| seen, and its one argument; `msg` is what a second argument is told.
export
parseLazy : String -> (FC -> PTerm -> PTerm) -> IndentInfo -> PRead ->
            {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseLazy msg mk indents env rec le st =
  located env st mk $
    andThen StepSame (stepToken env st) $ \lt, st, _ =>
    andThen lt (parseSimpleExpr indents env rec (lteSuccLeft (transitive (stepLt lt) le)) st) $ \lt, st, tm =>
    andThen lt (mustFailBecause msg env st (\s3 =>
                  andCheck (checkContinue indents env s3) $ \s4 =>
                  parseSimpleExpr indents env rec (lteSuccLeft (transitive (stepLt lt) le)) s4)) $ \lt, st, _ =>
    pure (DOk lt st tm)

export
parseBraceArgs : IndentInfo -> PRead ->
                 {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem (List ArgType))
parseBraceArgs indents env rec le st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_SYM_AT_BRACE then
    andThen StepSame (stepToken env st) $ \lt, st, _ =>
    mustWorkIO $
      andThen lt (callType rec env (transitive (stepLt lt) le) pdef indents (dsCommit st)) $ \lt, st, tm =>
      andThen lt (expectSym SymBraceClose env st) $ \lt, st, _ =>
      pure (DOk lt st [UnnamedAutoArg tm])
    else
      andThen StepSame (withBounds env st (expectSym SymBrace env)) $ \lt, st, start =>
      andThen lt (mustWorkIO (parseBraceBody lt start st)) $ \lt, st, res =>
      pure (DOk lt st res)
  where
    parseNamedItem : {0 r : Nat} -> {0 b : Nat} -> Rec b -> (0 _ : LTE r b) -> PState r -> IO (PRes True r ArgType)
    parseNamedItem rec' le' s =
      andThen StepSame (withFC env s (\s0 => mapRes (\i => UN (Basic i)) (parseSimpleNamedArg env s0))) $ \lt, s, x => do
      t2 <- tapeTagIO env.tape (dsPos s)
      if t2 == TOK_SYM_EQUALS then
        andThen lt (stepToken env s) $ \lt, s, _ =>
        andThen lt (callType rec' env (transitive (stepLt lt) le') pdef indents s) $ \lt, s, tm =>
        pure (DOk lt s (NamedArg x.val tm))
        else pure (DOk lt s (NamedArg x.val (PRef x.fc x.val)))

    parseBraceBody : {0 r1 : Nat} -> (0 _ : Step True r1 rem) -> WithBounds () ->
                     PState r1 -> IO (PRes True r1 (List ArgType))
    parseBraceBody lt1 start s1 =
      andThen StepSame (sepByIO rec.acc (transitive (stepLte lt1) le) s1 (expectSym SymComma env)
                          (\leStep, sCb => parseNamedItem rec (lteSuccLeft (ltLe leStep (transitive (stepLt lt1) le))) sCb)) $ \le0, s, list =>
      andThen le0 (optWithIO [] s (\s' =>
        if isCons list then
          andThen StepSame (expectSym SymComma env s') $ \lt3, s', _ =>
          andThen lt3 (withFC env s' (expectSym SymUnderscore env)) $ \lt3, s', x =>
          pure (DOk lt3 s' [NamedArg (UN Underscore) (PImplicit x.fc)])
          else failMsg "non-empty list required" env s')) $ \le0, s, matchAny =>
      andThen le0 (withBounds env s (expectSym SymBraceClose env)) $ \lt, s, end =>
      if isNil list then
        pure (DOk lt s (NamedArg (UN Underscore) (PImplicit (boundToFC env.origin (mergeBounds start end))) :: list))
        else pure (DOk lt s (matchAny ++ list))

export
parseArgExpr : ParseOpts -> IndentInfo -> PRead ->
               {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem (List ArgType))
parseArgExpr q indents env rec le st = do
  let pos = dsPos st
  ok <- canContinue indents env pos
  if not ok then failExp ExpUnexpectedEOF env st
    else do
      t <- tapeTagIO env.tape pos
      if t == TOK_SYM_BRACE then
        -- Could be record update `{ x := 1 }` (simpleExpr!) OR named arg `{ x = 1 }` / `{ x }` (braceArgs)!
        altIO st
          (\s => mapRes (\arg => [UnnamedExpArg arg]) (parseSimpleExpr indents env rec le s))
          (parseBraceArgs indents env rec le)
        else if t == TOK_SYM_AT_BRACE then parseBraceArgs indents env rec le st
        else if t == TOK_SYM_BAR then
          if withOK q then
            andThen StepSame (stepToken env st) $ \lt, st, _ =>
            andThen lt (callExpr rec env (transitive (stepLt lt) le) ({ withOK := False } q) indents st) $ \lt, st, arg =>
            pure (DOk lt st [WithArg arg])
            else failMsg "| not allowed here" env st
        else mapRes (\arg => [UnnamedExpArg arg]) (parseSimpleExpr indents env rec le st)

-- Can a token start an argument? Asked first, so that no application ends in a failed parse.
isArgStartByte : TokTag -> Bool
isArgStartByte t =
     (t >= TOK_IDENT && t <= TOK_STR_BEGIN_MULTI && t /= TOK_SYMBOL)
  || t == TOK_PRAGMA
  || (t >= TOK_DBG_LOC && t <= TOK_DBG_COL)
  || t == TOK_KW_RECORD
  || t == TOK_SYM_TILDE
  || t == TOK_SYM_PAREN
  || t == TOK_SYM_DOT_PAREN
  || t == TOK_SYM_QUOTE_PAREN
  || t == TOK_SYM_QUOTE_BRACE
  || t == TOK_SYM_QUOTE_BRACKET
  || t == TOK_SYM_BRACKET
  || t == TOK_SYM_LIST_BRACKET
  || t == TOK_SYM_SNOC_BRACKET
  || t == TOK_SYM_IDIOM
  || t == TOK_SYM_BRACE
  || t == TOK_SYM_AT_BRACE
  || t == TOK_SYM_BANG
  || t == TOK_SYM_BACKSLASH
  || t == TOK_SYM_UNDERSCORE
  || t == TOK_SYM_QUESTION

%inline
canStartArg : Bool -> TokTag -> Bool
canStartArg allowBar t = (allowBar && t == TOK_SYM_BAR) || isArgStartByte t

export
parseSimpleApp : ParseOpts -> IndentInfo -> PRead ->
                 {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseSimpleApp q indents env rec le st =
  let sPos = dsPos st in
  andThen StepSame (parseSimpleExpr indents env rec le st) $ \lt1, st, f => do
  let p1 = dsPos st
  t1 <- tapeTagIO env.tape p1
  if not (canStartArg (withOK q) t1) then pure (DOk lt1 st f)
    else do
      ok1 <- canContinue indents env p1
      if not ok1 then pure (DOk lt1 st f)
        else
          let 0 le1 = transitive (stepLte lt1) le in
          andThen lt1 (manyWhileIO rec.acc le1 st
                         (\p => do
                           t <- tapeTagIO env.tape p
                           if canStartArg (withOK q) t then canContinue indents env p else pure False)
                         (\leStep, s' => parseArgExpr q indents env rec (transitive leStep le1) s')) $ \lt2, st, argss =>
          case argss of
            [] => pure (DOk lt2 st f)
            _  => do
              fc <- spanFCIO env sPos (dsPos st)
              pure (DOk lt2 st (applyArgs fc f argss))

export
parsePrefixOp : IndentInfo -> PRead ->
                {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parsePrefixOp indents env rec le st =
  located env st (\fc, (op, arg) => PPrefixOp fc op arg) $
    andThen StepSame (withFC env st (parseIOperator env)) $ \lt, st, op =>
    andThen lt (callExpr rec env (transitive (stepLt lt) le) pdef indents st) $ \lt, st, arg =>
    pure (DOk lt st (op, arg))

export
parseAppExpr : ParseOpts -> IndentInfo -> PRead ->
               {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseAppExpr q indents env rec le st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_KW_CASE then parseCase indents env rec le st
    else if t == TOK_KW_DO then parseDoBlock indents env rec le st
    else if t == TOK_SYM_BACKSLASH then parseLam indents env rec le st
    else if t == TOK_KW_IF then parseIf indents env rec le st
    else if t == TOK_KW_WITH then parseWith indents env rec le st
    else if t == TOK_SYMBOL || t == TOK_SYM_BACKQUOTE then parsePrefixOp indents env rec le st
    else if t == TOK_PRAGMA then do
      ax <- tapeAuxIO env.tape pos
      if isFnDirectOptPragma (cast ax) then
        altIO st (parseCase indents env rec le) (parseSimpleApp q indents env rec le)
        else fallback
    else if t == TOK_IDENT then do
      ax <- tapeAuxIO env.tape pos
      case knownOf (tapeIdent env ax) of
        Just KLazy  => parseLazy "Lazy only takes one argument" (\fc, x => PDelayed fc LLazy x) indents env rec le st
        Just KInf   => parseLazy "Inf only takes one argument" (\fc, x => PDelayed fc LInf x) indents env rec le st
        Just KDelay => parseLazy "Delay only takes one argument" PDelay indents env rec le st
        Just KForce => parseLazy "Force only takes one argument" PForce indents env rec le st
        _           => parseSimpleApp q indents env rec le st
    else if t == TOK_DOT_SEP then do
      ax <- tapeAuxIO env.tape pos
      if snd (tapeDotSep env ax) == known Kdo then parseDoBlock indents env rec le st
        else fallback
    else fallback
  where
    fallback : IO (PRes True rem PTerm)
    fallback =
      altIO st
        (parseSimpleApp q indents env rec le)
        (failMsg "Expected 'case', 'if', 'do', application or operator expression" env)

export
parseOpExprBase : ParseOpts -> IndentInfo -> PRead ->
                  {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseOpExprBase q indents env rec le st =
  let sPos = dsPos st in
  andThen StepSame (parseAppExpr q indents env rec le st) $ \lt1, st1, lVal => do
  let p2 = dsPos st1
  ok <- canContinue indents env p2
  if not ok then pure (DOk lt1 st1 lVal)
    else do
      t2 <- tapeTagIO env.tape p2
      if eqOK q && t2 == TOK_SYM_EQUALS then
        andThen lt1 (alt0IO {c1 = True} {c2 = False} st1
          (\s =>
            andThen StepSame (stepToken env s) $ \ltEq, s, _ =>
            andThen ltEq (callOpBase rec env (transitive (stepLt (stepAdd lt1 ltEq)) le) q indents s) $ \ltR, s, r => do
              fc  <- spanFCIO env sPos (dsPos s)
              lFC <- spanFCIO env sPos p2
              pure (DOk ltR s (POp fc (MkFCVal lFC (NoBinder lVal))
                                   (MkFCVal (virtualiseFC fc) (OpSymbols (knownUN KEquals))) r)))
          (\s => pure (DOk StepSame s lVal))) $ \lt, st, v =>
        pure (DOk lt st v)
        else if t2 == TOK_SYMBOL || t2 == TOK_SYM_BACKQUOTE then
          andThen lt1 (alt0IO {c1 = True} {c2 = False} st1
            (\s =>
              andThen StepSame (withFC env s (parseIOperator env)) $ \ltOp, s, op =>
              let 0 ltAll = stepAdd lt1 ltOp
                  rhsCall = case op.val of
                              OpSymbols nm => case knownRoot nm of
                                Just KDollar => callType rec env (transitive (stepLt ltAll) le) q indents s
                                _            => callExpr rec env (transitive (stepLt ltAll) le) q indents s
                              Backticked _ => callExpr rec env (transitive (stepLt ltAll) le) q indents s
              in andThen ltOp rhsCall $ \ltE, s, rhs => do
                fc  <- spanFCIO env sPos (dsPos s)
                lFC <- spanFCIO env sPos p2
                pure (DOk ltE s (POp fc (MkFCVal lFC (NoBinder lVal)) op rhs)))
            (\s => pure (DOk StepSame s lVal))) $ \lt, st, v =>
          pure (DOk lt st v)
        else pure (DOk lt1 st1 lVal)

%inline
isParenOpen : TokTag -> Bool
isParenOpen t = t == TOK_SYM_PAREN || t == TOK_SYM_DOT_PAREN || t == TOK_SYM_QUOTE_PAREN

-- Shared zero-alloc flat-array paren scanner: returns the index immediately
-- after the matching `)` for an open paren at `start - 1`, or `Nothing`.
scanCloseParen : TokenTape -> (i : Int) -> (depth : Int) -> (fuel : Nat) -> IO (Maybe Int)
scanCloseParen _ _ _ Z = pure Nothing
scanCloseParen tape i depth (S fuel) = do
  t <- tapeTagIO tape i
  if isParenOpen t then scanCloseParen tape (i + 1) (depth + 1) fuel
    else if t == TOK_SYM_PAREN_CLOSE then
      if depth == 1 then pure (Just (i + 1))
        else if depth > 1 then scanCloseParen tape (i + 1) (depth - 1) fuel
        else pure Nothing
    else if t == TOK_END_INPUT then pure Nothing
    else scanCloseParen tape (i + 1) depth fuel

-- Zero-alloc flat-array lookahead: can `(` at `pos` possibly start an
-- autobind operator `(pat : ty <- e) op rhs` or `(pat <- e) op rhs`?
-- Requires `:` or `<-` at paren-depth 1 AND `TOK_SYMBOL`/`TOK_SYM_BACKQUOTE`
-- immediately after the matching `)`. Eliminates 3^k paren backtracking!
hasAutobindShape : PRead -> Int -> IO Bool
hasAutobindShape env pos =
  let start = pos + 1
      cnt   = env.tape.count
      fuel  = if start < cnt then cast (cnt - start) else Z
  in go start 1 False fuel
  where
    go : Int -> Int -> Bool -> Nat -> IO Bool
    go _ _ _ Z = pure False
    go i depth sawSep (S fuel) = do
      t <- tapeTagIO env.tape i
      if isParenOpen t then go (i + 1) (depth + 1) sawSep fuel
        else if t == TOK_SYM_PAREN_CLOSE then
          if depth == 1 && sawSep then do
              tNext <- tapeTagIO env.tape (i + 1)
              pure (tNext == TOK_SYMBOL || tNext == TOK_SYM_BACKQUOTE)
            else if depth > 1 then go (i + 1) (depth - 1) sawSep fuel
            else pure False
        else if t == TOK_END_INPUT then pure False
        else go (i + 1) depth (sawSep || (depth == 1 && (t == TOK_SYM_COLON || t == TOK_SYM_LEFT_ARROW))) fuel

-- Zero-alloc flat-array lookahead: can `(` at `pos` possibly start an
-- explicit pi binder `(rig? x, y : ty) -> scope`?
-- Checks optional multiplicity + comma-separated idents + `:` + matching `)`
-- followed by `->` or `=>`. Eliminates exponential backtracking on `(`!
hasExplicitPiShape : PRead -> Int -> IO Bool
hasExplicitPiShape env pos = do
  let p1 = pos + 1
  t1 <- tapeTagIO env.tape p1
  let p2 = if t1 == TOK_INT then p1 + 1 else p1
  t2 <- tapeTagIO env.tape p2
  if t2 /= TOK_IDENT && t2 /= TOK_SYM_UNDERSCORE then pure False
    else
      let p3   = p2 + 1
          cnt  = env.tape.count
          fuel = if p3 < cnt then cast (cnt - p3) else Z
      in skipNames p3 fuel
  where
    skipNames : Int -> Nat -> IO Bool
    skipNames _ Z = pure False
    skipNames i (S fuel) = do
      t <- tapeTagIO env.tape i
      if t == TOK_SYM_COLON then do
          Just after <- scanCloseParen env.tape (i + 1) 1 fuel | Nothing => pure False
          tNext <- tapeTagIO env.tape after
          pure (tNext == TOK_SYM_ARROW || tNext == TOK_SYM_FAT_ARROW)
        else if t == TOK_SYM_COMMA then do
          tN <- tapeTagIO env.tape (i + 1)
          if tN == TOK_IDENT || tN == TOK_SYM_UNDERSCORE then
            case fuel of
              S fuel' => skipNames (i + 2) fuel'
              Z       => pure False
            else pure False
        else pure False

export
parseOpExpr : ParseOpts -> IndentInfo -> PRead ->
              {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseOpExpr q indents env rec le st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_SYM_PAREN then do
      ok <- hasAutobindShape env pos
      if ok then altIO st (parseAutobindOp q indents env rec le) (parseOpExprBase q indents env rec le)
        else parseOpExprBase q indents env rec le st
    else parseOpExprBase q indents env rec le st

export
parseExpr : ParseOpts -> IndentInfo -> PRead ->
            {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseExpr q indents env rec le st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_KW_LET then parseLet indents env rec le st
    else if t == TOK_KW_REWRITE then parseRewrite indents env rec le st
    else parseOpExpr q indents env rec le st

export
parseTypeExprPlain : ParseOpts -> IndentInfo -> PRead ->
                     {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseTypeExprPlain q indents env rec le st =
  let sPos = dsPos st in
  andThen StepSame (parseExpr q indents env rec le st) $ \lt1, st, argVal => do
  let p2 = dsPos st
  t2 <- tapeTagIO env.tape p2
  if t2 == TOK_SYM_ARROW || t2 == TOK_SYM_FAT_ARROW then do
      ok <- canContinue indents env p2
      if ok then
        andThen lt1 (parseBindSymbol env st) $ \lt, st, bd =>
        andThen lt (mustWorkIO (callType rec env (transitive (stepLt lt) le) q indents st)) $ \lt, st, scVal => do
          fc <- spanFCIO env sPos (dsPos st)
          pure (DOk lt st (PPi fc top bd Nothing argVal scVal))
        else pure (DOk lt1 st argVal)
    else pure (DOk lt1 st argVal)

export
parseTypeExpr : ParseOpts -> IndentInfo -> PRead ->
                {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseTypeExpr q indents env rec le st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_KW_FORALL then parseForall indents env rec le st
    else if t == TOK_SYM_BACKSLASH then parseLam indents env rec le st
    else if t == TOK_SYM_BRACE then do
      t1 <- tapeTagIO env.tape (pos + 1)
      let form = if t1 == TOK_KW_AUTO then AutoPi
                   else if t1 == TOK_KW_DEFAULT then DefaultPi
                   else ImplicitPi
      altIO st (parsePiForm form indents env rec le) (parseTypeExprPlain q indents env rec le)
    else if t == TOK_SYM_PAREN then do
      ok <- hasExplicitPiShape env pos
      if ok then altIO st (parsePiForm ExplicitPi indents env rec le) (parseTypeExprPlain q indents env rec le)
        else parseTypeExprPlain q indents env rec le st
    else parseTypeExprPlain q indents env rec le st
