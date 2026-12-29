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

parseEnclosure : {0 a : Type} -> ExprEnclosure a -> IndentInfo -> LeRule True PTerm
parseEnclosure enc indents =
  gLocated (buildEnclosure enc) $ P.do
    gStep
    body <- parseBody enc
    gSym (enclosureCloser enc)
    P.pure body
  where
    parseBody : {0 b : Type} -> ExprEnclosure b -> LtRule True b
    parseBody (EncParen _) = gType pdef indents
    parseBody EncName      = gLift parseName
    parseBody EncDecl      = gNonEmptyBlock gDecl

parseBracketedEntry : IndentInfo -> LeRule True PTerm
parseBracketedEntry indents = P.do
  start <- gStepBounds
  parseBracketedExpr start indents

parseSimplerNonTilde : IndentInfo -> LeRule True PTerm
parseSimplerNonTilde indents = P.do
  pos <- gPos
  t <- gPeekTag
  if t == TOK_IDENT then P.do
      t1 <- gPeekTagAt (pos + 1)
      if t1 == TOK_SYM_AT then
        gLocated (\fc, (x, e) => PAs fc x.fc x.val e) $ P.do
          x <- gWithFC (gLift parseUserName)
          gSym SymAt
          e <- gSimple indents
          P.pure (x, e)
        else if t1 == TOK_SYM_DOT_IDIOM then parseIdiomExpr indents
        else gLift parseAtom
    else if t == TOK_DOT_SEP then P.do
      t1 <- gPeekTagAt (pos + 1)
      if t1 == TOK_SYM_DOT_IDIOM then parseIdiomExpr indents else gLift parseAtom
    else if t == TOK_SYM_IDIOM then parseIdiomExpr indents
    else if t == TOK_SYM_PAREN then P.do
      t1 <- gPeekTagAt (pos + 1)
      t2 <- gPeekTagAt (pos + 2)
      let singleTok = t2 == TOK_SYM_PAREN_CLOSE && t1 /= TOK_SYM_PAREN_CLOSE
      if singleTok && (t1 == TOK_SYMBOL || t1 == TOK_DOT_IDENT) then gLift parseAtom
        else if singleTok && isReservedTag t1 then gAlt (gLift parseAtom) (parseBracketedEntry indents)
        else parseBracketedEntry indents
    else if t == TOK_STR_BEGIN_SINGLE then parseSinglelineStr pdef indents
    else if t == TOK_STR_BEGIN_MULTI then parseMultilineStr pdef indents
    else if t == TOK_SYM_BRACE || t == TOK_KW_RECORD then parseRecordUpdate indents
    else if t == TOK_SYM_SNOC_BRACKET then P.do
      start <- gStepBounds
      parseSnocListExpr start indents
    else if t == TOK_SYM_BRACKET || t == TOK_SYM_LIST_BRACKET then P.do
      start <- gStepBounds
      parseListExpr start indents
    else if t == TOK_SYM_DOT_PAREN then parseEnclosure (EncParen DottedExpr) indents
    else if t == TOK_SYM_QUOTE_PAREN then parseEnclosure (EncParen QuotedExpr) indents
    else if t == TOK_SYM_QUOTE_BRACE then parseEnclosure EncName indents
    else if t == TOK_SYM_QUOTE_BRACKET then parseEnclosure EncDecl indents
    else if t == TOK_SYM_BANG then
      gLocated (\fc, e => PBang (virtualiseFC fc) e) $ P.do
        gStep
        gSimple indents
    else if t == TOK_PRAGMA then P.do
      ax <- gPeek (\env, p => tapeAuxIO env.tape p)
      if cast ax == pragmaTag KwLogging then
        gLocated (\fc, (lvl, e) => PUnifyLog fc lvl e) $ P.do
          gPragma KwLogging
          mTopic <- gOptMaybe (gLift parseSimpleStr)
          lvl <- gLift parseIntLit
          e <- gExpr pdef indents
          P.pure (mkLogLevel' (map (split ('.' ==)) mTopic) (integerToNat lvl), e)
        else gLift parseAtom
    else if t == TOK_SYM_BACKSLASH then gWarn TrailingLambda (parseLam indents)
    else gLift parseAtom

export
parseSimplerExpr : IndentInfo -> LeRule True PTerm
parseSimplerExpr indents env rec le st = go (stepAccLe rec.acc (stepLte le)) le st
  where
    go : {0 cur : Nat} -> (0 _ : Accessible LT cur) -> (0 leC : Step False cur bound) -> PState cur -> IO (PRes True cur PTerm)
    go (Access recG) leC s = Prelude.do
      t <- tapeTagIO env.tape (dsPos s)
      if t == TOK_SYM_TILDE then
        located env s PUnquote $
          andThen StepSame (stepToken env s) $ \lt, s, _ =>
          andThen lt (go (recG _ (stepLt lt)) (stepWeaken (stepRel lt leC)) s) $ \lt, s, e =>
          Prelude.pure (DOk lt s e)
        else parseSimplerNonTilde indents env rec leC s

export
parseSimpleExpr : IndentInfo -> LeRule True PTerm
parseSimpleExpr indents = P.do
  t <- gPeekTag
  if t == TOK_DBG_LOC || t == TOK_DBG_FILE || t == TOK_DBG_LINE || t == TOK_DBG_COL then
    gLift parseDebugString
    else if t == TOK_DOT_IDENT then
      gLocated (\fc, ps => PPostfixAppPartial fc (map (\p => (p.fc, p.val)) (forget ps)))
               (gSome (gWithFC (gLift parsePostfixProj)))
    else P.do
      sPos <- gPos
      root <- gLe (parseSimplerExpr indents)
      t2 <- gPeekTag
      if t2 /= TOK_DOT_IDENT then P.pure root
        else P.do
          projs <- gMany (gWithFC (gLift parsePostfixProj))
          case projs of
            [] => P.pure root
            _  => P.do
              fc <- gSpanFC sPos
              P.pure (PPostfixApp fc root (map (\p => (p.fc, p.val)) projs))

||| One of `Lazy`, `Inf`, `Delay`, or `Force` (already peeked) and its single argument.
export
parseLazy : String -> (FC -> PTerm -> PTerm) -> IndentInfo -> LeRule True PTerm
parseLazy msg mk indents =
  gLocated mk $ P.do
    gStep
    tm <- gLe (parseSimpleExpr indents)
    gMustFailBecause msg $ P.do
      gCheck (checkContinue indents)
      gLe (parseSimpleExpr indents)
    P.pure tm

export
parseBraceArgs : IndentInfo -> LeRule True (List ArgType)
parseBraceArgs indents = P.do
  t <- gPeekTag
  if t == TOK_SYM_AT_BRACE then P.do
      gStep
      gMustWork $ P.do
        gCommit
        tm <- gType pdef indents
        gSym SymBraceClose
        P.pure [UnnamedAutoArg tm]
    else P.do
      start <- gWithBounds (gSym SymBrace)
      gMustWork (parseBraceBody start)
  where
    parseNamedItem : LtRule True ArgType
    parseNamedItem = P.do
      x <- gWithFC (gMap (\i => UN (Basic i)) (gLift parseSimpleNamedArg))
      t2 <- gPeekTag
      if t2 == TOK_SYM_EQUALS then gWeaken $ P.do
          gStep
          tm <- gType pdef indents
          P.pure (NamedArg x.val tm)
        else P.pure (NamedArg x.val (PRef x.fc x.val))

    parseBraceBody : WithBounds () -> LtRule True (List ArgType)
    parseBraceBody start = P.do
      list <- gSepBy SymComma parseNamedItem
      matchAny <- gOpt [] $
        if isCons list then P.do
            gSym SymComma
            x <- gWithFC (gSym SymUnderscore)
            P.pure [NamedArg (UN Underscore) (PImplicit x.fc)]
          else gFail "non-empty list required"
      end <- gWithBounds (gSym SymBraceClose)
      orig <- gOrigin
      if isNil list then
        P.pure (NamedArg (UN Underscore) (PImplicit (boundToFC orig (mergeBounds start end))) :: list)
        else P.pure (matchAny ++ list)

export
parseArgExpr : ParseOpts -> IndentInfo -> LeRule True (List ArgType)
parseArgExpr q indents = P.do
  pos <- gPos
  ok <- gPeek (\env, p => canContinue indents env p)
  if not ok then gFailExp ExpUnexpectedEOF
    else P.do
      t <- gPeekTag
      if t == TOK_SYM_BRACE then
        gAlt (gMap (\arg => [UnnamedExpArg arg]) (gLe (parseSimpleExpr indents)))
             (gLe (parseBraceArgs indents))
        else if t == TOK_SYM_AT_BRACE then gLe (parseBraceArgs indents)
        else if t == TOK_SYM_BAR then
          if withOK q then P.do
              gStep
              arg <- gExpr ({ withOK := False } q) indents
              P.pure [WithArg arg]
            else gFail "| not allowed here"
        else gMap (\arg => [UnnamedExpArg arg]) (gLe (parseSimpleExpr indents))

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
parseSimpleApp : ParseOpts -> IndentInfo -> LeRule True PTerm
parseSimpleApp q indents = P.do
  sPos <- gPos
  f <- gLe (parseSimpleExpr indents)
  p1 <- gPos
  t1 <- gPeekTagAt p1
  if not (canStartArg (withOK q) t1) then P.pure f
    else P.do
      ok1 <- gPeek (\env, p => canContinue indents env p)
      if not ok1 then P.pure f
        else P.do
          argss <- gManyWhile (\env, p => Prelude.do
                                t <- tapeTagIO env.tape p
                                if canStartArg (withOK q) t then canContinue indents env p else Prelude.pure False)
                              (gLe (parseArgExpr q indents))
          case argss of
            [] => P.pure f
            _  => P.do
              fc <- gSpanFC sPos
              P.pure (applyArgs fc f argss)

export
parsePrefixOp : IndentInfo -> LeRule True PTerm
parsePrefixOp indents =
  gLocated (\fc, (op, arg) => PPrefixOp fc op arg) $ P.do
    op <- gWithFC (gLift parseIOperator)
    arg <- gExpr pdef indents
    P.pure (op, arg)

export
parseAppExpr : ParseOpts -> IndentInfo -> LeRule True PTerm
parseAppExpr q indents = P.do
  pos <- gPos
  t <- gPeekTag
  if t == TOK_KW_CASE then parseCase indents
    else if t == TOK_KW_DO then parseDoBlock indents
    else if t == TOK_SYM_BACKSLASH then parseLam indents
    else if t == TOK_KW_IF then parseIf indents
    else if t == TOK_KW_WITH then parseWith indents
    else if t == TOK_SYMBOL || t == TOK_SYM_BACKQUOTE then parsePrefixOp indents
    else if t == TOK_PRAGMA then P.do
      ax <- gPeek (\env, p => tapeAuxIO env.tape p)
      if isFnDirectOptPragma (cast ax) then gAlt (parseCase indents) (parseSimpleApp q indents)
        else fallback
    else if t == TOK_IDENT then P.do
      ident <- gPeek (\env, p => Prelude.do ax <- tapeAuxIO env.tape p; Prelude.pure (tapeIdent env ax))
      case knownOf ident of
        Just KLazy  => parseLazy "Lazy only takes one argument" (\fc, x => PDelayed fc LLazy x) indents
        Just KInf   => parseLazy "Inf only takes one argument" (\fc, x => PDelayed fc LInf x) indents
        Just KDelay => parseLazy "Delay only takes one argument" PDelay indents
        Just KForce => parseLazy "Force only takes one argument" PForce indents
        _           => parseSimpleApp q indents
    else if t == TOK_DOT_SEP then P.do
      leaf <- gPeek (\env, p => Prelude.do ax <- tapeAuxIO env.tape p; Prelude.pure (snd (tapeDotSep env ax)))
      if leaf == known Kdo then parseDoBlock indents else fallback
    else fallback
  where
    fallback : LeRule True PTerm
    fallback = gAlt (parseSimpleApp q indents) (gFail "Expected 'case', 'if', 'do', application or operator expression")

export
parseOpExprBase : ParseOpts -> IndentInfo -> LeRule True PTerm
parseOpExprBase q indents = P.do
  sPos <- gPos
  lVal <- gLe (parseAppExpr q indents)
  p2 <- gPos
  ok <- gPeek (\env, p => canContinue indents env p)
  if not ok then P.pure lVal
    else P.do
      t2 <- gPeekTagAt p2
      if eqOK q && t2 == TOK_SYM_EQUALS then
        tryInfixOp sPos p2 lVal $ P.do
          gStep
          rhs <- gOpBase q indents
          fc <- gSpanFC sPos
          P.pure (MkFCVal (virtualiseFC fc) (OpSymbols (knownUN KEquals)), rhs)
        else if t2 == TOK_SYMBOL || t2 == TOK_SYM_BACKQUOTE then
          tryInfixOp sPos p2 lVal $ P.do
            op <- gWithFC (gLift parseIOperator)
            rhs <- case op.val of
                     OpSymbols nm => case knownRoot nm of
                       Just KDollar => gType q indents
                       _            => gExpr q indents
                     Backticked _ => gExpr q indents
            P.pure (op, rhs)
        else P.pure lVal
  where
    tryInfixOp : Int -> Int -> PTerm -> LtRule True (WithFC OpStr, PTerm) -> LtRule False PTerm
    tryInfixOp sPos p2 lVal body =
      gAlt0 (P.do
              (op, rhs) <- body
              fc <- gSpanFC sPos
              lFC <- gPeek (\env, _ => spanFCIO env sPos p2)
              P.pure (POp fc (MkFCVal lFC (NoBinder lVal)) op rhs))
            (P.pure lVal)

%inline
isParenOpen : TokTag -> Bool
isParenOpen t = t == TOK_SYM_PAREN || t == TOK_SYM_DOT_PAREN || t == TOK_SYM_QUOTE_PAREN

-- Shared zero-alloc flat-array paren scanner: returns the index immediately
-- after the matching `)` when `trackSep` is False or a depth-1 `:`/`<-` was seen.
scanParenTail : TokenTape -> (trackSep : Bool) -> (i, depth : Int) -> (sawSep : Bool) -> (fuel : Nat) -> IO (Maybe Int)
scanParenTail _ _ _ _ _ Z = Prelude.pure Nothing
scanParenTail tape trackSep i depth sawSep (S fuel) = Prelude.do
  t <- tapeTagIO tape i
  if isParenOpen t then scanParenTail tape trackSep (i + 1) (depth + 1) sawSep fuel
    else if t == TOK_SYM_PAREN_CLOSE then
      if depth == 1 then Prelude.pure (if not trackSep || sawSep then Just (i + 1) else Nothing)
        else if depth > 1 then scanParenTail tape trackSep (i + 1) (depth - 1) sawSep fuel
        else Prelude.pure Nothing
    else if t == TOK_END_INPUT then Prelude.pure Nothing
    else scanParenTail tape trackSep (i + 1) depth
           (sawSep || (trackSep && depth == 1 && (t == TOK_SYM_COLON || t == TOK_SYM_LEFT_ARROW))) fuel

hasAutobindShape : PRead -> Int -> IO Bool
hasAutobindShape env pos = Prelude.do
  let start = pos + 1
      cnt   = env.tape.count
      fuel  = if start < cnt then cast (cnt - start) else Z
  Just after <- scanParenTail env.tape True start 1 False fuel | Nothing => Prelude.pure False
  tNext <- tapeTagIO env.tape after
  Prelude.pure (tNext == TOK_SYMBOL || tNext == TOK_SYM_BACKQUOTE)

hasExplicitPiShape : PRead -> Int -> IO Bool
hasExplicitPiShape env pos = Prelude.do
  let p1 = pos + 1
  t1 <- tapeTagIO env.tape p1
  let p2 = if t1 == TOK_INT then p1 + 1 else p1
  t2 <- tapeTagIO env.tape p2
  if t2 /= TOK_IDENT && t2 /= TOK_SYM_UNDERSCORE then Prelude.pure False
    else
      let p3   = p2 + 1
          cnt  = env.tape.count
          fuel = if p3 < cnt then cast (cnt - p3) else Z
      in skipNames p3 fuel
  where
    skipNames : Int -> Nat -> IO Bool
    skipNames _ Z = Prelude.pure False
    skipNames i (S fuel) = Prelude.do
      t <- tapeTagIO env.tape i
      if t == TOK_SYM_COLON then Prelude.do
          Just after <- scanParenTail env.tape False (i + 1) 1 False fuel | Nothing => Prelude.pure False
          tNext <- tapeTagIO env.tape after
          Prelude.pure (tNext == TOK_SYM_ARROW || tNext == TOK_SYM_FAT_ARROW)
        else if t == TOK_SYM_COMMA then Prelude.do
          tN <- tapeTagIO env.tape (i + 1)
          if tN == TOK_IDENT || tN == TOK_SYM_UNDERSCORE then
            case fuel of
              S fuel' => skipNames (i + 2) fuel'
              Z       => Prelude.pure False
            else Prelude.pure False
        else Prelude.pure False

export
parseOpExpr : ParseOpts -> IndentInfo -> LeRule True PTerm
parseOpExpr q indents = P.do
  t <- gPeekTag
  if t == TOK_SYM_PAREN then P.do
      ok <- gPeek hasAutobindShape
      if ok then gAlt (parseAutobindOp q indents) (parseOpExprBase q indents)
        else parseOpExprBase q indents
    else parseOpExprBase q indents

export
parseExpr : ParseOpts -> IndentInfo -> LeRule True PTerm
parseExpr q indents = P.do
  t <- gPeekTag
  if t == TOK_KW_LET then parseLet indents
    else if t == TOK_KW_REWRITE then parseRewrite indents
    else parseOpExpr q indents

parseTypeExprPlain : ParseOpts -> IndentInfo -> LeRule True PTerm
parseTypeExprPlain q indents = P.do
  sPos <- gPos
  argVal <- gLe (parseExpr q indents)
  p2 <- gPos
  t2 <- gPeekTagAt p2
  if t2 == TOK_SYM_ARROW || t2 == TOK_SYM_FAT_ARROW then P.do
      ok <- gPeek (\env, p => canContinue indents env p)
      if ok then gWeaken $ P.do
          bd <- gLift parseBindSymbol
          scVal <- gMustWork (gType q indents)
          fc <- gSpanFC sPos
          P.pure (PPi fc top bd Nothing argVal scVal)
        else P.pure argVal
    else P.pure argVal

export
parseTypeExpr : ParseOpts -> IndentInfo -> LeRule True PTerm
parseTypeExpr q indents = P.do
  pos <- gPos
  t <- gPeekTag
  if t == TOK_KW_FORALL then parseForall indents
    else if t == TOK_SYM_BACKSLASH then parseLam indents
    else if t == TOK_SYM_BRACE then P.do
      t1 <- gPeekTagAt (pos + 1)
      let form = if t1 == TOK_KW_AUTO then AutoPi
                   else if t1 == TOK_KW_DEFAULT then DefaultPi
                   else ImplicitPi
      gAlt (parsePiForm form indents) (parseTypeExprPlain q indents)
    else if t == TOK_SYM_PAREN then P.do
      ok <- gPeek hasExplicitPiShape
      if ok then gAlt (parsePiForm ExplicitPi indents) (parseTypeExprPlain q indents)
        else parseTypeExprPlain q indents
    else parseTypeExprPlain q indents
