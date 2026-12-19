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

parseSimplerNonTilde : IndentInfo -> PRead ->
                       {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseSimplerNonTilde indents env rec le st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_IDENT then do
      t1 <- tapeTagIO env.tape (pos + 1)
      if t1 == TOK_SYM_AT then
        -- `x@expr`
        case !(withBounds env st (\s =>
               case !(withBounds env s (parseUserName env)) of
                 DErr s1 sev es => pure (DErr s1 sev es)
                 DOk lt1 s1 x =>
                   case !(expectSym SymAt env s1) of
                     DErr s2 sev es => pure (DErr s2 sev es)
                     DOk lt2 s2 () =>
                       let 0 lt12 = stepAdd lt1 lt2 in
                       case !(callSimple rec env (transitive (stepLt lt12) le) indents s2) of
                         DOk lt3 s3 e => pure (DOk (stepAdd lt12 lt3) s3 (x, e))
                         DErr s3 sev es => pure (DErr s3 sev es))) of
          DErr st1 sev es => pure (DErr st1 sev es)
          DOk lt st1 b =>
            let (x, e) = b.val in
            pure (DOk lt st1 (PAs (boundToFC env.origin b) (boundToFC env.origin x) x.val e))
        else if t1 == TOK_SYM_DOT_IDIOM then
          parseIdiomExpr indents env rec le st
        else parseAtom env st
    else if t == TOK_DOT_SEP then do
      t1 <- tapeTagIO env.tape (pos + 1)
      if t1 == TOK_SYM_DOT_IDIOM
        then parseIdiomExpr indents env rec le st
        else parseAtom env st
    else if t == TOK_SYM_IDIOM then
      parseIdiomExpr indents env rec le st
    else if t == TOK_SYM_PAREN then do
      -- Fast-path `(op)` (`opNonNS`) when `pos+2` is `)` and `pos+1` is `TOK_SYMBOL`/`TOK_DOT_IDENT`;
      -- otherwise go straight to `bracketedExpr` (falling back through `atom` on `(reserved)` only if needed).
      t1 <- tapeTagIO env.tape (pos + 1)
      t2 <- tapeTagIO env.tape (pos + 2)
      if t2 == TOK_SYM_PAREN_CLOSE && t1 /= TOK_SYM_PAREN_CLOSE && (t1 == TOK_SYMBOL || t1 == TOK_DOT_IDENT) then
        parseAtom env st
        else if t2 == TOK_SYM_PAREN_CLOSE && t1 /= TOK_SYM_PAREN_CLOSE && isReservedTag t1 then
          alt st (parseAtom env)
            (\s =>
              case !(stepTokenWithBounds env s) of
                DErr s1 sev es => pure (DErr s1 sev es)
                DOk lt1 s1 start =>
                  case !(parseBracketedExpr start indents env rec (transitive (stepLt lt1) le) s1) of
                    DOk lt2 s2 e => pure (DOk (stepAdd lt1 lt2) s2 e)
                    DErr s2 sev es => pure (DErr s2 sev es))
        else
          case !(stepTokenWithBounds env st) of
            DErr s1 sev es => pure (DErr s1 sev es)
            DOk lt1 s1 start =>
              case !(parseBracketedExpr start indents env rec (transitive (stepLt lt1) le) s1) of
                DOk lt2 s2 e => pure (DOk (stepAdd lt1 lt2) s2 e)
                DErr s2 sev es => pure (DErr s2 sev es)
    else if t == TOK_STR_BEGIN_SINGLE then
      parseSinglelineStr pdef indents env rec le st
    else if t == TOK_STR_BEGIN_MULTI then
      parseMultilineStr pdef indents env rec le st
    else if t == TOK_SYM_BRACE || t == TOK_KW_RECORD then
      parseRecordUpdate indents env rec le st
    else if t == TOK_SYM_SNOC_BRACKET then
      case !(stepTokenWithBounds env st) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt1 st1 start =>
          case !(parseSnocListExpr start indents env rec (transitive (stepLt lt1) le) st1) of
            DOk lt2 st2 e => pure (DOk (stepAdd lt1 lt2) st2 e)
            DErr st2 sev es => pure (DErr st2 sev es)
    else if t == TOK_SYM_BRACKET || t == TOK_SYM_LIST_BRACKET then
      case !(stepTokenWithBounds env st) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt1 st1 start =>
          case !(parseListExpr start indents env rec (transitive (stepLt lt1) le) st1) of
            DOk lt2 st2 e => pure (DOk (stepAdd lt1 lt2) st2 e)
            DErr st2 sev es => pure (DErr st2 sev es)
    else if t == TOK_SYM_DOT_PAREN then
      case !(withBounds env st (\s =>
             case !(stepToken env s) of
               DErr s1 sev es => pure (DErr s1 sev es)
               DOk lt1 s1 _ =>
                 case !(callType rec env (transitive (stepLt lt1) le) pdef indents s1) of
                   DErr s2 sev es => pure (DErr s2 sev es)
                   DOk lt2 s2 tm =>
                     case !(expectSym SymParenClose env s2) of
                       DOk lt3 s3 () => pure (DOk (stepAdd (stepAdd lt1 lt2) lt3) s3 tm)
                       DErr s3 sev es => pure (DErr s3 sev es))) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt st1 b => pure (DOk lt st1 (PDotted (boundToFC env.origin b) b.val))
    else if t == TOK_SYM_QUOTE_PAREN then
      case !(withBounds env st (\s =>
             case !(stepToken env s) of
               DErr s1 sev es => pure (DErr s1 sev es)
               DOk lt1 s1 _ =>
                 case !(callType rec env (transitive (stepLt lt1) le) pdef indents s1) of
                   DErr s2 sev es => pure (DErr s2 sev es)
                   DOk lt2 s2 tm =>
                     case !(expectSym SymParenClose env s2) of
                       DOk lt3 s3 () => pure (DOk (stepAdd (stepAdd lt1 lt2) lt3) s3 tm)
                       DErr s3 sev es => pure (DErr s3 sev es))) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt st1 b => pure (DOk lt st1 (PQuote (boundToFC env.origin b) b.val))
    else if t == TOK_SYM_QUOTE_BRACE then
      case !(withBounds env st (\s =>
             case !(stepToken env s) of
               DErr s1 sev es => pure (DErr s1 sev es)
               DOk lt1 s1 _ =>
                 case !(parseName env s1) of
                   DErr s2 sev es => pure (DErr s2 sev es)
                   DOk lt2 s2 nm =>
                     case !(expectSym SymBraceClose env s2) of
                       DOk lt3 s3 () => pure (DOk (stepAdd (stepAdd lt1 lt2) lt3) s3 nm)
                       DErr s3 sev es => pure (DErr s3 sev es))) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt st1 b => pure (DOk lt st1 (PQuoteName (boundToFC env.origin b) b.val))
    else if t == TOK_SYM_QUOTE_BRACKET then
      case !(withBounds env st (\s =>
             case !(stepToken env s) of
               DErr s1 sev es => pure (DErr s1 sev es)
               DOk lt1 s1 _ =>
                 case !(parseNonEmptyBlock env rec.acc (transitive (stepLte lt1) le) s1
                          (\ind, leStep, s' => callDecl rec env (ltLe leStep (transitive (stepLt lt1) le)) ind s')) of
                   DErr s2 sev es => pure (DErr s2 sev es)
                   DOk lt2 s2 ts =>
                     case !(expectSym SymBracketClose env s2) of
                       DOk lt3 s3 () => pure (DOk (stepAdd (stepAdd lt1 lt2) lt3) s3 ts)
                       DErr s3 sev es => pure (DErr s3 sev es))) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt st1 b => pure (DOk lt st1 (PQuoteDecl (boundToFC env.origin b) (collectDefs (forget b.val))))
    else if t == TOK_SYM_BANG then
      case !(withBounds env st (\s =>
             case !(stepToken env s) of
               DErr s1 sev es => pure (DErr s1 sev es)
               DOk lt1 s1 _ =>
                 case !(callSimple rec env (transitive (stepLt lt1) le) indents s1) of
                   DOk lt2 s2 e => pure (DOk (stepAdd lt1 lt2) s2 e)
                   DErr s2 sev es => pure (DErr s2 sev es))) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt st1 b => pure (DOk lt st1 (PBang (virtualiseFC $ boundToFC env.origin b) b.val))
    else if t == TOK_PRAGMA then do
      ax <- tapeAuxIO env.tape pos
      if cast ax == pragmaTag KwLogging then
        case !(withBounds env st (\s =>
               case !(parsePragma KwLogging env s) of
                 DErr s1 sev es => pure (DErr s1 sev es)
                 DOk lt1 s1 () =>
                   case !(optMaybe s1 (parseSimpleStr env)) of
                     DErr s2 sev es => pure (DErr s2 sev es)
                     DOk le2 s2 mTopic =>
                       case !(parseIntLit env s2) of
                         DErr s3 sev es => pure (DErr s3 sev es)
                         DOk lt3 s3 lvl =>
                           let 0 lt123 = stepAdd (stepAdd lt1 le2) lt3
                               topic = map (split ('.' ==)) mTopic
                           in case !(callExpr rec env (transitive (stepLt lt123) le) pdef indents s3) of
                                DOk lt4 s4 e => pure (DOk (stepAdd lt123 lt4) s4 (mkLogLevel' topic (integerToNat lvl), e))
                                DErr s4 sev es => pure (DErr s4 sev es))) of
          DErr st1 sev es => pure (DErr st1 sev es)
          DOk lt st1 b =>
            let (lvl, e) = b.val in
            pure (DOk lt st1 (PUnifyLog (boundToFC env.origin b) lvl e))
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
        case !(withBounds env s (\s1 =>
               case !(stepToken env s1) of
                 DErr s2 sev es => pure (DErr s2 sev es)
                 DOk lt1 s2 _ =>
                   case !(go (recG _ (stepLt lt1)) (transitive (stepLte lt1) leC) s2) of
                     DOk lt2 s3 e => pure (DOk (stepAdd lt1 lt2) s3 e)
                     DErr s3 sev es => pure (DErr s3 sev es))) of
          DErr s1 sev es => pure (DErr s1 sev es)
          DOk lt s1 b => pure (DOk lt s1 (PUnquote (boundToFC env.origin b) b.val))
        else parseSimplerNonTilde indents env rec leC s

export
parseSimpleExpr : IndentInfo -> PRead ->
                  {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseSimpleExpr indents env rec le st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_DBG_LOC || t == TOK_DBG_FILE || t == TOK_DBG_LINE || t == TOK_DBG_COL then
    parseDebugString env st
    else if t == TOK_DOT_IDENT then
      case !(withBounds env st (\s =>
             case !(parseSome rec.acc le s (\_, s' => withBounds env s' (parsePostfixProj env))) of
               DOk lt s1 ps => pure (DOk lt s1 (forget ps))
               DErr s1 sev es => pure (DErr s1 sev es))) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt st1 b =>
          let projs = map (\p => (boundToFC env.origin p, p.val)) b.val in
          pure (DOk lt st1 (PPostfixAppPartial (boundToFC env.origin b) projs))
    else do
      let sPos = dsPos st
      case !(parseSimplerExpr indents env rec le st) of
        DErr s1 sev es => pure (DErr s1 sev es)
        DOk lt1 s1 root => do
          t2 <- tapeTagIO env.tape (dsPos s1)
          if t2 /= TOK_DOT_IDENT then pure (DOk lt1 s1 root)
            else
              case !(parseMany rec.acc (transitive (stepLte lt1) le) s1 (\_, s' => do p0 <- pure (dsPos s'); r <- parsePostfixProj env s'; finishBounds env p0 r)) of
                DErr s3 sev es => pure (DErr s3 sev es)
                DOk le2 s3 projs =>
                  case projs of
                    [] => pure (DOk (stepAdd lt1 le2) s3 root)
                    _  => do
                      fc <- spanFCIO env sPos (dsPos s3)
                      let ps = map (\p => (boundToFC env.origin p, p.val)) projs
                      pure (DOk (stepAdd lt1 le2) s3 (PPostfixApp fc root ps))


export
parseLazy : IndentInfo -> PRead ->
            {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseLazy indents env rec le st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t /= TOK_IDENT then failExp (ExpKnown KLazy) env st
    else do
      ax <- tapeAuxIO env.tape pos
      let i = tapeIdent env ax
      if i == known KLazy then runLazy "Lazy only takes one argument" (\fc, x => PDelayed fc LLazy x) st
        else if i == known KInf then runLazy "Inf only takes one argument" (\fc, x => PDelayed fc LInf x) st
        else if i == known KDelay then runLazy "Delay only takes one argument" PDelay st
        else if i == known KForce then runLazy "Force only takes one argument" PForce st
        else failExp (ExpKnown KLazy) env st
  where
    runLazy : String -> (FC -> PTerm -> PTerm) -> PState rem -> IO (PRes True rem PTerm)
    runLazy msg mk s =
      case !(withBounds env s (\s0 =>
             case !(stepToken env s0) of
               DErr s1 sev es => pure (DErr s1 sev es)
               DOk lt1 s1 _ =>
                 case !(parseSimpleExpr indents env rec (lteSuccLeft (transitive (stepLt lt1) le)) s1) of
                   DErr s2 sev es => pure (DErr s2 sev es)
                   DOk lt2 s2 tm =>
                     let 0 lt12 = stepAdd lt1 lt2 in
                     case !(mustFailBecause msg env s2 (\s3 =>
                            case !(checkContinue indents env s3) of
                              DCErr s4 sev es => pure (DErr s4 sev es)
                              DCOk s4 => parseSimpleExpr indents env rec (lteSuccLeft (transitive (stepLt lt12) le)) s4)) of
                       DOk le3 s3 () => pure (DOk (stepAdd lt12 le3) s3 tm)
                       DErr s3 sev es => pure (DErr s3 sev es))) of
        DErr s1 sev es => pure (DErr s1 sev es)
        DOk lt s1 tm => pure (DOk lt s1 (mk (boundToFC env.origin tm) tm.val))


export
parseBraceArgs : IndentInfo -> PRead ->
                 {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem (List ArgType))
parseBraceArgs indents env rec le st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_SYM_AT_BRACE then
    case !(stepToken env st) of
      DErr st1 sev es => pure (DErr st1 sev es)
      DOk lt1 st1 _ =>
        mustWorkIO $
          case !(callType rec env (transitive (stepLt lt1) le) pdef indents (commitSt st1)) of
            DErr st2 sev es => pure (DErr st2 sev es)
            DOk lt2 st2 tm =>
              case !(expectSym SymBraceClose env st2) of
                DErr st3 sev es => pure (DErr st3 sev es)
                DOk lt3 st3 () =>
                  pure (DOk (stepAdd (stepAdd lt1 lt2) lt3)
                            st3 [UnnamedAutoArg tm])
    else
      case !(withBounds env st (expectSym SymBrace env)) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt1 st1 start =>
          case !(mustWorkIO (parseBraceBody lt1 start st1)) of
            DOk le2 st2 res => pure (DOk (stepAdd lt1 le2) st2 res)
            DErr st2 sev es => pure (DErr st2 sev es)
  where
    parseNamedItem : {0 r : Nat} -> {0 b : Nat} -> Rec b -> (0 _ : LTE r b) -> PState r -> IO (PRes True r ArgType)
    parseNamedItem rec' le' s =
      case !(withBounds env s (\s0 =>
             case !(parseSimpleNamedArg env s0) of
               DOk lt s1 i => pure (DOk lt s1 (UN (Basic i)))
               DErr s1 sev es => pure (DErr s1 sev es))) of
        DErr s1 sev es => pure (DErr s1 sev es)
        DOk lt1 s1 x => do
          let fc = boundToFC env.origin x
          t2 <- tapeTagIO env.tape (dsPos s1)
          if t2 == TOK_SYM_EQUALS then
            case !(stepToken env s1) of
              DErr s3 sev es => pure (DErr s3 sev es)
              DOk lt2 s3 _ =>
                let 0 lt12 = stepAdd lt1 lt2 in
                case !(callType rec' env (transitive (stepLt lt12) le') pdef indents s3) of
                  DOk lt3 s4 tm => pure (DOk (stepAdd lt12 lt3) s4 (NamedArg x.val tm))
                  DErr s4 sev es => pure (DErr s4 sev es)
            else
              pure (DOk lt1 s1 (NamedArg x.val (PRef fc x.val)))

    parseBraceBody : {0 r1 : Nat} -> (0 _ : Step True r1 rem) -> WithBounds () ->
                     PState r1 -> IO (PRes False r1 (List ArgType))
    parseBraceBody lt1 start s1 =
      case !(parseSepBy rec.acc (transitive (stepLte lt1) le) s1 (expectSym SymComma env)
               (\leStep, sCb => parseNamedItem rec (lteSuccLeft (ltLe leStep (transitive (stepLt lt1) le))) sCb)) of
        DErr s2 sev es => pure (DErr s2 sev es)
        DOk le2 s2 list =>
          case !(optWith [] s2 (\s' =>
                 if isCons list then
                   case !(expectSym SymComma env s') of
                     DErr s3 sev es => pure (DErr s3 sev es)
                     DOk lt3 s3 () =>
                       case !(withBounds env s3 (expectSym SymUnderscore env)) of
                         DErr s4 sev es => pure (DErr s4 sev es)
                         DOk lt4 s4 x =>
                           pure (DOk (stepAdd lt3 lt4) s4 [NamedArg (UN Underscore) (PImplicit (boundToFC env.origin x))])
                   else failMsg "non-empty list required" env s')) of
            DErr s3 sev es => pure (DErr s3 sev es)
            DOk le3 s3 matchAny =>
              case !(withBounds env s3 (expectSym SymBraceClose env)) of
                DErr s4 sev es => pure (DErr s4 sev es)
                DOk lt4 s4 end =>
                  let 0 leAll = stepAdd (stepAdd le2 le3) (stepWeaken lt4) in
                  if isNil list then
                    pure (DOk leAll s4 (NamedArg (UN Underscore) (PImplicit (boundToFC env.origin (mergeBounds start end))) :: list))
                    else pure (DOk leAll s4 (matchAny ++ list))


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
        alt st
          (\s => case !(parseSimpleExpr indents env rec le s) of
                   DOk lt s1 arg => pure (DOk lt s1 [UnnamedExpArg arg])
                   DErr s1 sev es => pure (DErr s1 sev es))
          (parseBraceArgs indents env rec le)
        else if t == TOK_SYM_AT_BRACE then
          parseBraceArgs indents env rec le st
        else if t == TOK_SYM_BAR then
          if withOK q then
            case !(stepToken env st) of
              DErr st1 sev es => pure (DErr st1 sev es)
              DOk lt1 st1 _ =>
                case !(callExpr rec env (transitive (stepLt lt1) le) ({ withOK := False } q) indents st1) of
                  DOk lt2 st2 arg => pure (DOk (stepAdd lt1 lt2) st2 [WithArg arg])
                  DErr st2 sev es => pure (DErr st2 sev es)
            else failMsg "| not allowed here" env st
        else
          case !(parseSimpleExpr indents env rec le st) of
            DOk lt st1 arg => pure (DOk lt st1 [UnnamedExpArg arg])
            DErr st1 sev es => pure (DErr st1 sev es)


-- 128-byte O(1) lookup table: can `TokTag` possibly start `simpleExpr` or `braceArgs`?
-- Eliminates `saveMark` + failed `parseArgExpr` + `restoreMark` at the end of EVERY function application!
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
canStartArg allowBar t =
  (allowBar && t == TOK_SYM_BAR) || isArgStartByte t

export
parseSimpleApp : ParseOpts -> IndentInfo -> PRead ->
                 {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseSimpleApp q indents env rec le st = do
  let sPos = dsPos st
  case !(parseSimpleExpr indents env rec le st) of
    DErr s1 sev es => pure (DErr s1 sev es)
    DOk lt1 s1 f => do
      let p1 = dsPos s1
      t1 <- tapeTagIO env.tape p1
      if not (canStartArg (withOK q) t1) then pure (DOk lt1 s1 f)
        else do
          ok1 <- canContinue indents env p1
          if not ok1 then pure (DOk lt1 s1 f)
            else
              let 0 le1 = transitive (stepLte lt1) le in
              case !(parseManyWhile rec.acc le1 s1
                       (\p => do
                         t <- tapeTagIO env.tape p
                         if canStartArg (withOK q) t then canContinue indents env p
                           else pure False)
                       (\leStep, s' => parseArgExpr q indents env rec (transitive leStep le1) s')) of
                DErr s2 sev es => pure (DErr s2 sev es)
                DOk le2 s2 argss =>
                  case argss of
                    [] => pure (DOk (stepAdd lt1 le2) s2 f)
                    _  => do
                      fc <- spanFCIO env sPos (dsPos s2)
                      pure (DOk (stepAdd lt1 le2) s2 (applyArgs fc f (concat argss)))


export
parsePrefixOp : IndentInfo -> PRead ->
                {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parsePrefixOp indents env rec le st =
  case !(withFC env st (\s =>
         case !(withFC env s (parseIOperator env)) of
           DErr s1 sev es => pure (DErr s1 sev es)
           DOk lt1 s1 op =>
             case !(callExpr rec env (transitive (stepLt lt1) le) pdef indents s1) of
               DErr s2 sev es => pure (DErr s2 sev es)
               DOk lt2 s2 arg => pure (DOk (stepAdd lt1 lt2) s2 (op, arg)))) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt st1 b =>
      let (op, arg) = b.val in
      pure (DOk lt st1 (PPrefixOp b.fc op arg))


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
    else if t == TOK_SYMBOL || t == TOK_SYM_BACKQUOTE then
      parsePrefixOp indents env rec le st
    else if t == TOK_PRAGMA then do
      ax <- tapeAuxIO env.tape pos
      if isFnDirectOptPragma (cast ax) then
        alt st (parseCase indents env rec le) (parseSimpleApp q indents env rec le)
        else fallback
    else if t == TOK_IDENT then do
      ax <- tapeAuxIO env.tape pos
      let i = tapeIdent env ax
      if i == known KLazy || i == known KInf || i == known KDelay || i == known KForce then
        parseLazy indents env rec le st
        else parseSimpleApp q indents env rec le st
    else if t == TOK_DOT_SEP then do
      ax <- tapeAuxIO env.tape pos
      if snd (tapeDotSep env ax) == known Kdo then
        parseDoBlock indents env rec le st
        else fallback
    else fallback
  where
    fallback : IO (PRes True rem PTerm)
    fallback =
      alt st
        (parseSimpleApp q indents env rec le)
        (failMsg "Expected 'case', 'if', 'do', application or operator expression" env)


export
parseOpExprBase : ParseOpts -> IndentInfo -> PRead ->
                  {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseOpExprBase q indents env rec le st = do
  let sPos = dsPos st
  case !(parseAppExpr q indents env rec le st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 lVal => do
      let p2 = dsPos st1
      ok <- canContinue indents env p2
      if not ok then pure (DOk lt1 st1 lVal)
        else do
          t2 <- tapeTagIO env.tape p2
          if eqOK q && t2 == TOK_SYM_EQUALS then do
            rOpt <- alt0 {c1 = True} {c2 = False} st1
              (\s =>
                case !(stepToken env s) of
                  DErr s1 sev es => pure (DErr s1 sev es)
                  DOk ltEq s1 _ =>
                    let 0 ltAll = stepAdd lt1 ltEq in
                    case !(callOpBase rec env (transitive (stepLt ltAll) le) q indents s1) of
                      DErr s2 sev es => pure (DErr s2 sev es)
                      DOk ltR s2 r => do
                        fc   <- spanFCIO env sPos (dsPos s2)
                        lFC  <- spanFCIO env sPos p2
                        let opFC = virtualiseFC fc
                        pure (DOk (stepAdd ltEq ltR) s2
                                (POp fc (MkFCVal lFC (NoBinder lVal))
                                     (MkFCVal opFC (OpSymbols (knownUN KEquals))) r)))
              (\s => pure (DOk StepSame s lVal))
            case rOpt of
              DOk leS s v => pure (DOk (stepAdd lt1 leS) s v)
              DErr s sev es => pure (DErr s sev es)
            else if t2 == TOK_SYMBOL || t2 == TOK_SYM_BACKQUOTE then do
              rOpt <- alt0 {c1 = True} {c2 = False} st1
                (\s => do
                  let opPos = dsPos s
                  case !(parseIOperator env s) of
                    DErr s1 sev es => pure (DErr s1 sev es)
                    DOk ltOp s1 opVal => do
                      opFC <- spanFCIO env opPos (dsPos s1)
                      let op = MkFCVal opFC opVal
                          0 ltAll = stepAdd lt1 ltOp
                          root = case opVal of
                                   OpSymbols nm => knownRoot nm
                                   Backticked _ => Nothing
                      rhsRes <- case root of
                                  Just KDollar => callType rec env (transitive (stepLt ltAll) le) q indents s1
                                  _            => callExpr rec env (transitive (stepLt ltAll) le) q indents s1
                      case rhsRes of
                        DErr s2 sev es => pure (DErr s2 sev es)
                        DOk ltE s2 rhs => do
                          fc  <- spanFCIO env sPos (dsPos s2)
                          lFC <- spanFCIO env sPos p2
                          pure (DOk (stepAdd ltOp ltE) s2 (POp fc (MkFCVal lFC (NoBinder lVal)) op rhs)))
                (\s => pure (DOk StepSame s lVal))
              case rOpt of
                DOk leS s v => pure (DOk (stepAdd lt1 leS) s v)
                DErr s sev es => pure (DErr s sev es)
            else pure (DOk lt1 st1 lVal)


-- Zero-alloc flat-array lookahead: can `(` at `pos` possibly start an
-- autobind operator `(pat : ty <- e) op rhs` or `(pat <- e) op rhs`?
-- Requires `:` or `<-` at paren-depth 1 AND `TOK_SYMBOL`/`TOK_SYM_BACKQUOTE`
-- immediately after the matching `)`. Eliminates 3^k paren backtracking!
hasAutobindShape : PRead -> Int -> IO Bool
hasAutobindShape env pos =
  let start = pos + 1
      cnt   = env.tape.count
      fuel : Nat
      fuel  = if start < cnt then cast (cnt - start) else Z
  in go start 1 False fuel
  where
    go : Int -> Int -> Bool -> Nat -> IO Bool
    go _ _ _ Z = pure False
    go i depth sawSep (S fuel) = do
      t <- tapeTagIO env.tape i
      if t == TOK_SYM_PAREN || t == TOK_SYM_DOT_PAREN || t == TOK_SYM_QUOTE_PAREN then
        go (i + 1) (depth + 1) sawSep fuel
        else if t == TOK_SYM_PAREN_CLOSE then
          if depth == 1 && sawSep then do
              tNext <- tapeTagIO env.tape (i + 1)
              pure (tNext == TOK_SYMBOL || tNext == TOK_SYM_BACKQUOTE)
            else if depth > 1 then go (i + 1) (depth - 1) sawSep fuel
            else pure False
        else if t == TOK_END_INPUT then pure False
        else
          let sep' = sawSep || (depth == 1 && (t == TOK_SYM_COLON || t == TOK_SYM_LEFT_ARROW)) in
          go (i + 1) depth sep' fuel

-- Zero-alloc flat-array lookahead: can `(` at `pos` possibly start an
-- explicit pi binder `(rig? x, y : ty) -> scope`?
-- Checks optional multiplicity + comma-separated idents + `:` + matching `)`
-- followed by `->` or `=>`. Eliminates exponential backtracking on `(`!
hasExplicitPiShape : PRead -> Int -> IO Bool
hasExplicitPiShape env pos = do
  let p1 = pos + 1
  t1 <- tapeTagIO env.tape p1
  let p2 = if t1 == TOK_SMALL_INT || t1 == TOK_BIG_INT then p1 + 1 else p1
  t2 <- tapeTagIO env.tape p2
  if t2 /= TOK_IDENT && t2 /= TOK_SYM_UNDERSCORE then pure False
    else
      let p3   = p2 + 1
          cnt  = env.tape.count
          fuel : Nat
          fuel = if p3 < cnt then cast (cnt - p3) else Z
      in skipNames p3 fuel
  where
    skipToClose : Int -> Int -> Nat -> IO Bool
    skipToClose _ _ Z = pure False
    skipToClose i depth (S fuel) = do
      t <- tapeTagIO env.tape i
      if t == TOK_SYM_PAREN || t == TOK_SYM_DOT_PAREN || t == TOK_SYM_QUOTE_PAREN then
        skipToClose (i + 1) (depth + 1) fuel
        else if t == TOK_SYM_PAREN_CLOSE then
          if depth == 1 then do
              tNext <- tapeTagIO env.tape (i + 1)
              pure (tNext == TOK_SYM_ARROW || tNext == TOK_SYM_FAT_ARROW)
            else if depth > 1 then skipToClose (i + 1) (depth - 1) fuel
            else pure False
        else if t == TOK_END_INPUT then pure False
        else skipToClose (i + 1) depth fuel

    skipNames : Int -> Nat -> IO Bool
    skipNames _ Z = pure False
    skipNames i (S fuel) = do
      t <- tapeTagIO env.tape i
      if t == TOK_SYM_COLON then skipToClose (i + 1) 1 fuel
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
      if ok then
        alt st (parseAutobindOp q indents env rec le) (parseOpExprBase q indents env rec le)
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
parseTypeExprPlain q indents env rec le st = do
  let sPos = dsPos st
  case !(parseExpr q indents env rec le st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 argVal => do
      let p2 = dsPos st1
      t2 <- tapeTagIO env.tape p2
      if t2 == TOK_SYM_ARROW || t2 == TOK_SYM_FAT_ARROW then do
          ok <- canContinue indents env p2
          if ok then
            case !(parseBindSymbol env st1) of
              DErr st3 sev es => pure (DErr st3 sev es)
              DOk lt2 st3 bd =>
                let 0 lt12 = stepAdd lt1 lt2 in
                case mustWorkRes !(callType rec env (transitive (stepLt lt12) le) q indents st3) of
                  DErr st4 sev es => pure (DErr st4 sev es)
                  DOk lt3 st4 scVal => do
                    fc <- spanFCIO env sPos (dsPos st4)
                    pure (DOk (stepAdd lt12 lt3) st4 (PPi fc top bd Nothing argVal scVal))
            else pure (DOk lt1 st1 argVal)
        else pure (DOk lt1 st1 argVal)


export
parseTypeExpr : ParseOpts -> IndentInfo -> PRead ->
                {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseTypeExpr q indents env rec le st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_KW_FORALL then
    parseForall indents env rec le st
    else if t == TOK_SYM_BACKSLASH then
      parseLam indents env rec le st
    else if t == TOK_SYM_BRACE then do
      t1 <- tapeTagIO env.tape (pos + 1)
      alt st
        (\s => if t1 == TOK_KW_AUTO then parseAutoImplicitPi indents env rec le s
                 else if t1 == TOK_KW_DEFAULT then parseDefaultImplicitPi indents env rec le s
                 else parseImplicitPi indents env rec le s)
        (\s => parseTypeExprPlain q indents env rec le s)
    else if t == TOK_SYM_PAREN then do
      ok <- hasExplicitPiShape env pos
      if ok then
        alt st
          (parseExplicitPi indents env rec le)
          (parseTypeExprPlain q indents env rec le)
        else parseTypeExprPlain q indents env rec le st
    else
      parseTypeExprPlain q indents env rec le st
