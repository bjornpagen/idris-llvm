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

parseBracketedEntry : IndentInfo -> LeRule True PTerm
parseBracketedEntry indents = P.do
  start <- gStep
  parseBracketedExpr start indents

parseSimplerNonTilde : IndentInfo -> LeRule True PTerm
parseSimplerNonTilde indents = P.do
  pos <- gPos
  t <- gPeekTag
  if t == TOK_IDENT then P.do
      t1 <- gPeekTagAt (pos + 1)
      if t1 == tagOf SymAt then
        gLocated (\fc, (x, e) => PAs fc x.fc x.val e) $ P.do
          x <- gWithFC (gLift parseUserName)
          gTok SymAt
          e <- gSimple indents
          P.pure (x, e)
        else if t1 == tagOf SymDotIdiom then parseIdiomExpr indents
        else gLift parseAtom
    else if t == TOK_DOT_SEP then P.do
      t1 <- gPeekTagAt (pos + 1)
      if t1 == tagOf SymDotIdiom then parseIdiomExpr indents else gLift parseAtom
    else if t == tagOf SymIdiom then parseIdiomExpr indents
    else if t == tagOf SymParen then P.do
      t1 <- gPeekTagAt (pos + 1)
      t2 <- gPeekTagAt (pos + 2)
      let singleTok = t2 == tagOf SymParenClose && t1 /= tagOf SymParenClose
      if singleTok && (t1 == TOK_SYMBOL || t1 == TOK_DOT_IDENT) then gLift parseAtom
        else if singleTok && isSymbolTag t1 then gAlt (gLift parseAtom) (parseBracketedEntry indents)
        else parseBracketedEntry indents
    else if t == TOK_STR_BEGIN_SINGLE then parseSinglelineStr pdef indents
    else if t == TOK_STR_BEGIN_MULTI then parseMultilineStr pdef indents
    else if t == tagOf SymBrace || t == tagOf KwRecord then parseRecordUpdate indents
    else if t == tagOf SymSnocBracket then P.do
      start <- gStep
      parseSnocListExpr start indents
    else if t == tagOf SymBracket || t == tagOf SymListBracket then P.do
      start <- gStep
      parseListExpr start indents
    else if t == tagOf SymDotParen then gLocated PDotted (gEnclosed SymDotParen SymParenClose (gType pdef indents))
    else if t == tagOf SymQuoteParen then gLocated PQuote (gEnclosed SymQuoteParen SymParenClose (gType pdef indents))
    else if t == tagOf SymQuoteBrace then gLocated PQuoteName (gEnclosed SymQuoteBrace SymBraceClose (gLift parseName))
    else if t == tagOf SymQuoteBracket then
      gLocated (\fc, ds => PQuoteDecl fc (collectDefs (forget ds)))
               (gEnclosed SymQuoteBracket SymBracketClose (gNonEmptyBlock gDecl))
    else if t == tagOf SymBang then
      gLocated (\fc, e => PBang (virtualiseFC fc) e) $ P.do
        gStep
        gSimple indents
    else if t == TOK_PRAGMA then P.do
      mk <- gPeek pragmaHere
      if mk == Just KwLogging then
        gLocated (\fc, (lvl, e) => PUnifyLog fc lvl e) $ P.do
          gPragma KwLogging
          mTopic <- gOptMaybe (gLift parseSimpleStr)
          lvl <- gLift parseIntLit
          e <- gExpr pdef indents
          P.pure (mkLogLevel' (map (split ('.' ==)) mTopic) (integerToNat lvl), e)
        else gLift parseAtom
    else if t == tagOf SymBackslash then gWarn TrailingLambda (parseLam indents)
    else gLift parseAtom

export
parseSimplerExpr : IndentInfo -> LeRule True PTerm
parseSimplerExpr indents env rec le st = go (stepAccLe rec.acc (stepLte le)) le st
  where
    go : {0 cur : Nat} -> (0 _ : Accessible LT cur) -> (0 leC : Step False cur bound) -> PState cur -> IO (PRes True cur PTerm)
    go (Access recG) leC s = Prelude.do
      t <- tapeTagIO env.tape (dsPos s)
      if t == tagOf SymTilde then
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
  if t == tagOf SymAtBrace then P.do
      gStep
      gMustWork $ P.do
        gCommit
        tm <- gType pdef indents
        gTok SymBraceClose
        P.pure [UnnamedAutoArg tm]
    else P.do
      start <- gPos
      gTok SymBrace
      gMustWork (parseBraceBody start)
  where
    parseNamedItem : LtRule True ArgType
    parseNamedItem = P.do
      x <- gWithFC (gMap (\i => UN (Basic i)) parseSimpleNamedArg)
      t2 <- gPeekTag
      if t2 == tagOf SymEquals then gWeaken $ P.do
          gStep
          tm <- gType pdef indents
          P.pure (NamedArg x.val tm)
        else P.pure (NamedArg x.val (PRef x.fc x.val))

    parseBraceBody : (start : Int) -> LtRule True (List ArgType)
    parseBraceBody start = P.do
      list <- gSepBy SymComma parseNamedItem
      matchAny <- gOpt [] $
        if isCons list then P.do
            gTok SymComma
            x <- gWithFC (gTok SymUnderscore)
            P.pure [NamedArg (UN Underscore) (PImplicit x.fc)]
          else gFail "non-empty list required"
      gTok SymBraceClose
      fc <- gSpanFC start
      P.pure (if isNil list then [NamedArg (UN Underscore) (PImplicit fc)] else matchAny ++ list)

export
parseArgExpr : ParseOpts -> IndentInfo -> LeRule True (List ArgType)
parseArgExpr q indents = P.do
  pos <- gPos
  ok <- gPeek (\env, p => canContinue indents env p)
  if not ok then gFailExp ExpUnexpectedEOF
    else P.do
      t <- gPeekTag
      if t == tagOf SymBrace then
        gAlt (gMap (\arg => [UnnamedExpArg arg]) (gLe (parseSimpleExpr indents)))
             (gLe (parseBraceArgs indents))
        else if t == tagOf SymAtBrace then gLe (parseBraceArgs indents)
        else if t == tagOf SymBar then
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
  || t == tagOf KwRecord
  || t == tagOf SymTilde
  || t == tagOf SymParen
  || t == tagOf SymDotParen
  || t == tagOf SymQuoteParen
  || t == tagOf SymQuoteBrace
  || t == tagOf SymQuoteBracket
  || t == tagOf SymBracket
  || t == tagOf SymListBracket
  || t == tagOf SymSnocBracket
  || t == tagOf SymIdiom
  || t == tagOf SymBrace
  || t == tagOf SymAtBrace
  || t == tagOf SymBang
  || t == tagOf SymBackslash
  || t == tagOf SymUnderscore
  || t == tagOf SymQuestion

%inline
canStartArg : Bool -> TokTag -> Bool
canStartArg allowBar t = (allowBar && t == tagOf SymBar) || isArgStartByte t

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
    op <- gWithFC parseIOperator
    arg <- gExpr pdef indents
    P.pure (op, arg)

export
parseAppExpr : ParseOpts -> IndentInfo -> LeRule True PTerm
parseAppExpr q indents = P.do
  pos <- gPos
  t <- gPeekTag
  if t == tagOf KwCase then parseCase indents
    else if t == tagOf KwDo then parseDoBlock indents
    else if t == tagOf SymBackslash then parseLam indents
    else if t == tagOf KwIf then parseIf indents
    else if t == tagOf KwWith then parseWith indents
    else if t == TOK_SYMBOL || t == tagOf SymBackquote then parsePrefixOp indents
    else if t == TOK_PRAGMA then P.do
      mk <- gPeek pragmaHere
      if maybe False isFnDirectOptPragma mk then gAlt (parseCase indents) (parseSimpleApp q indents)
        else fallback
    else if t == TOK_IDENT then P.do
      word <- gPeek knownAt
      case word of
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
      if eqOK q && t2 == tagOf SymEquals then
        tryInfixOp sPos p2 lVal $ P.do
          gStep
          rhs <- gOpBase q indents
          fc <- gSpanFC sPos
          P.pure (MkFCVal (virtualiseFC fc) (OpSymbols (knownUN KEquals)), rhs)
        else if t2 == TOK_SYMBOL || t2 == tagOf SymBackquote then
          tryInfixOp sPos p2 lVal $ P.do
            op <- gWithFC parseIOperator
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
isParenOpen t = t == tagOf SymParen || t == tagOf SymDotParen || t == tagOf SymQuoteParen

hasAutobindShape : PRead -> Int -> IO Bool
hasAutobindShape env pos = Prelude.do
  end <- partnerIO env.tape pos
  after <- tapeTagIO env.tape (end + 1)
  if after /= TOK_SYMBOL && after /= tagOf SymBackquote then Prelude.pure False
    else groupHasIO env.tape isParenOpen (\t => t == tagOf SymColon || t == tagOf SymLeftArrow) pos

hasExplicitPiShape : PRead -> Int -> IO Bool
hasExplicitPiShape env pos = Prelude.do
    end <- partnerIO env.tape pos
    after <- tapeTagIO env.tape (end + 1)
    if after /= tagOf SymArrow && after /= tagOf SymFatArrow then Prelude.pure False else Prelude.do
      t <- tapeTagIO env.tape (pos + 1)
      names (cast (end - pos)) (if t == TOK_INT then pos + 2 else pos + 1)
  where
    -- Names with commas between them, and a colon.
    names : (left : Nat) -> Int -> IO Bool
    names Z _ = Prelude.pure False
    names (S left) i = Prelude.do
      name <- tapeTagIO env.tape i
      t <- tapeTagIO env.tape (i + 1)
      if name /= TOK_IDENT && name /= tagOf SymUnderscore then Prelude.pure False
        else if t == tagOf SymComma then names left (i + 2)
        else Prelude.pure (t == tagOf SymColon)

export
parseOpExpr : ParseOpts -> IndentInfo -> LeRule True PTerm
parseOpExpr q indents = P.do
  t <- gPeekTag
  if t == tagOf SymParen then P.do
      ok <- gPeek hasAutobindShape
      if ok then gAlt (parseAutobindOp q indents) (parseOpExprBase q indents)
        else parseOpExprBase q indents
    else parseOpExprBase q indents

export
parseExpr : ParseOpts -> IndentInfo -> LeRule True PTerm
parseExpr q indents = P.do
  t <- gPeekTag
  if t == tagOf KwLet then parseLet indents
    else if t == tagOf KwRewrite then parseRewrite indents
    else parseOpExpr q indents

parseTypeExprPlain : ParseOpts -> IndentInfo -> LeRule True PTerm
parseTypeExprPlain q indents = P.do
  sPos <- gPos
  argVal <- gLe (parseExpr q indents)
  p2 <- gPos
  t2 <- gPeekTagAt p2
  if t2 == tagOf SymArrow || t2 == tagOf SymFatArrow then P.do
      ok <- gPeek (\env, p => canContinue indents env p)
      if ok then gWeaken $ P.do
          bd <- parseBindSymbol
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
  if t == tagOf KwForall then parseForall indents
    else if t == tagOf SymBackslash then parseLam indents
    else if t == tagOf SymBrace then P.do
      t1 <- gPeekTagAt (pos + 1)
      let form = if t1 == tagOf KwAuto then AutoPi
                   else if t1 == tagOf KwDefault then DefaultPi
                   else ImplicitPi
      gAlt (parsePiForm form indents) (parseTypeExprPlain q indents)
    else if t == tagOf SymParen then P.do
      ok <- gPeek hasExplicitPiShape
      if ok then gAlt (parsePiForm ExplicitPi indents) (parseTypeExprPlain q indents)
        else parseTypeExprPlain q indents
    else parseTypeExprPlain q indents
