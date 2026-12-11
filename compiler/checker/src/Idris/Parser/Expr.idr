-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Non-recursive expression hierarchy (`simplerExpr` -> `simpleExpr` ->
||| `appExpr` -> `opExpr` -> `expr` -> `typeExpr`).
module Idris.Parser.Expr

import Array
import Data.So
import Idris.Parser.Common
import Idris.Parser.ExprAtom

%default total

%hide Core.Core.(>>)
%hide Core.Core.(>>=)
%hide Core.Core.pure
%hide Core.Core.(<*>)
%hide Core.Core.traverse
%hide Core.Core.map

parseSimplerNonTilde : IndentInfo -> {n : Nat} -> PRead n ->
                       {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) -> (1 _ : PState n rem) -> PRes n True rem (Id FTerm)
parseSimplerNonTilde indents env rec le st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_IDENT then
        let t1 = tapeTag env.tape (S pos) in
        if t1 == TOK_SYM_AT then
          -- `x@expr`
          case withBounds env st0 (\s =>
                 case withBounds env s (parseUserName env) of
                   PErr s1 sev es => PErr s1 sev es
                   POk lt1 s1 x =>
                     case expectSym SymAt env s1 of
                       PErr s2 sev es => PErr s2 sev es
                       POk lt2 s2 () =>
                         let 0 lt12 = stepAdd lt1 lt2 in
                         case callSimple rec env ((transitive (stepLt lt12) le)) indents s2 of
                              POk lt3 s3 e => POk (stepAdd lt12 lt3) s3 (x, e)
                              PErr s3 sev es => PErr s3 sev es) of
            PErr st1 sev es => PErr st1 sev es
            POk lt st1 b =>
              let (x, e) = b.val in
              case pushAst (TmAs (boundToFC env.origin b) (boundToFC env.origin x) x.val e) st1 of
                nid # st2 => POk lt st2 nid
        else if t1 == TOK_SYM_DOT_IDIOM then
          parseIdiomExpr indents env rec le st0
        else parseAtom env st0
      else if t == TOK_DOT_SEP then
        if tapeTag env.tape (S pos) == TOK_SYM_DOT_IDIOM
          then parseIdiomExpr indents env rec le st0
          else parseAtom env st0
      else if t == TOK_SYM_IDIOM then
        parseIdiomExpr indents env rec le st0
      else if t == TOK_SYM_PAREN then
        -- Fast-path `(op)` (`opNonNS`) when `pos+2` is `)` and `pos+1` is `TOK_SYMBOL`/`TOK_DOT_IDENT`;
        -- otherwise go straight to `bracketedExpr` (falling back through `atom` on `(reserved)` only if needed).
        let t1 = tapeTag env.tape (S pos)
            t2 = tapeTag env.tape (S (S pos))
        in if t2 == TOK_SYM_PAREN_CLOSE && t1 /= TOK_SYM_PAREN_CLOSE && (t1 == TOK_SYMBOL || t1 == TOK_DOT_IDENT) then
             parseAtom env st0
           else if t2 == TOK_SYM_PAREN_CLOSE && t1 /= TOK_SYM_PAREN_CLOSE && isReservedTag t1 then
             alt st0 (parseAtom env)
               (\s =>
                 case withBounds env s (stepToken env) of
                   PErr s1 sev es => PErr s1 sev es
                   POk lt1 s1 start =>
                     case parseBracketedExpr start indents env rec ((transitive (stepLt lt1) le)) s1 of
                       POk lt2 s2 e => POk (stepAdd lt1 lt2) s2 e
                       PErr s2 sev es => PErr s2 sev es)
           else
             case withBounds env st0 (stepToken env) of
               PErr s1 sev es => PErr s1 sev es
               POk lt1 s1 start =>
                 case parseBracketedExpr start indents env rec ((transitive (stepLt lt1) le)) s1 of
                   POk lt2 s2 e => POk (stepAdd lt1 lt2) s2 e
                   PErr s2 sev es => PErr s2 sev es
      else if t == TOK_STR_BEGIN_SINGLE then
        parseSinglelineStr pdef indents env rec le st0
      else if t == TOK_STR_BEGIN_MULTI then
        parseMultilineStr pdef indents env rec le st0
      else if t == TOK_SYM_BRACE || t == TOK_KW_RECORD then
        parseRecordUpdate indents env rec le st0
      else if t == TOK_SYM_SNOC_BRACKET then
        case withBounds env st0 (stepToken env) of
          PErr st1 sev es => PErr st1 sev es
          POk lt1 st1 start =>
            case parseSnocListExpr start indents env rec ((transitive (stepLt lt1) le)) st1 of
              POk lt2 st2 e => POk (stepAdd lt1 lt2) st2 e
              PErr st2 sev es => PErr st2 sev es
      else if t == TOK_SYM_BRACKET || t == TOK_SYM_LIST_BRACKET then
        case withBounds env st0 (stepToken env) of
          PErr st1 sev es => PErr st1 sev es
          POk lt1 st1 start =>
            case parseListExpr start indents env rec ((transitive (stepLt lt1) le)) st1 of
              POk lt2 st2 e => POk (stepAdd lt1 lt2) st2 e
              PErr st2 sev es => PErr st2 sev es
      else if t == TOK_SYM_DOT_PAREN then
        case withBounds env st0 (\s =>
               case stepToken env s of
                 PErr s1 sev es => PErr s1 sev es
                 POk lt1 s1 _ =>
                   case callType rec env ((transitive (stepLt lt1) le)) pdef indents s1 of
                     PErr s2 sev es => PErr s2 sev es
                     POk lt2 s2 tm =>
                       case expectSym SymParenClose env s2 of
                         POk lt3 s3 () => POk (stepAdd (stepAdd lt1 lt2) lt3) s3 tm
                         PErr s3 sev es => PErr s3 sev es) of
          PErr st1 sev es => PErr st1 sev es
          POk lt st1 b =>
            case pushAst (TmDotted (boundToFC env.origin b) b.val) st1 of
              nid # st2 => POk lt st2 nid
      else if t == TOK_SYM_QUOTE_PAREN then
        case withBounds env st0 (\s =>
               case stepToken env s of
                 PErr s1 sev es => PErr s1 sev es
                 POk lt1 s1 _ =>
                   case callType rec env ((transitive (stepLt lt1) le)) pdef indents s1 of
                     PErr s2 sev es => PErr s2 sev es
                     POk lt2 s2 tm =>
                       case expectSym SymParenClose env s2 of
                         POk lt3 s3 () => POk (stepAdd (stepAdd lt1 lt2) lt3) s3 tm
                         PErr s3 sev es => PErr s3 sev es) of
          PErr st1 sev es => PErr st1 sev es
          POk lt st1 b =>
            case pushAst (TmQuote (boundToFC env.origin b) b.val) st1 of
              nid # st2 => POk lt st2 nid
      else if t == TOK_SYM_QUOTE_BRACE then
        case withBounds env st0 (\s =>
               case stepToken env s of
                 PErr s1 sev es => PErr s1 sev es
                 POk lt1 s1 _ =>
                   case parseName env s1 of
                     PErr s2 sev es => PErr s2 sev es
                     POk lt2 s2 nm =>
                       case expectSym SymBraceClose env s2 of
                         POk lt3 s3 () => POk (stepAdd (stepAdd lt1 lt2) lt3) s3 nm
                         PErr s3 sev es => PErr s3 sev es) of
          PErr st1 sev es => PErr st1 sev es
          POk lt st1 b =>
            case pushAst (TmQuoteName (boundToFC env.origin b) b.val) st1 of
              nid # st2 => POk lt st2 nid
      else if t == TOK_SYM_QUOTE_BRACKET then
        case withBounds env st0 (\s =>
               case stepToken env s of
                 PErr s1 sev es => PErr s1 sev es
                 POk lt1 s1 _ =>
                   case parseNonEmptyBlock env rec.acc (transitive (stepLte lt1) le) s1 (\ind, leStep, s' => callDecl rec env ((ltLe leStep (transitive (stepLt lt1) le))) ind s') of
                     PErr s2 sev es => PErr s2 sev es
                     POk lt2 s2 ts =>
                       case expectSym SymBracketClose env s2 of
                         POk lt3 s3 () => POk (stepAdd (stepAdd lt1 lt2) lt3) s3 ts
                         PErr s3 sev es => PErr s3 sev es) of
          PErr st1 sev es => PErr st1 sev es
          POk lt st1 b =>
            case pushAst (TmQuoteDecl (boundToFC env.origin b) (forget b.val)) st1 of
              nid # st2 => POk lt st2 nid
      else if t == TOK_SYM_BANG then
        case withBounds env st0 (\s =>
               case stepToken env s of
                 PErr s1 sev es => PErr s1 sev es
                 POk lt1 s1 _ =>
                   case callSimple rec env ((transitive (stepLt lt1) le)) indents s1 of
                     POk lt2 s2 e => POk (stepAdd lt1 lt2) s2 e
                     PErr s2 sev es => PErr s2 sev es) of
          PErr st1 sev es => PErr st1 sev es
          POk lt st1 b =>
            case pushAst (TmBang (virtualiseFC $ boundToFC env.origin b) b.val) st1 of
              nid # st2 => POk lt st2 nid
      else if t == TOK_PRAGMA && cast (tapeAux env.tape pos) == pragmaTag KwLogging then
        case withBounds env st0 (\s =>
               case parsePragma KwLogging env s of
                 PErr s1 sev es => PErr s1 sev es
                 POk lt1 s1 () =>
                   case optMaybe s1 (parseSimpleStr env) of
                     PErr s2 sev es => PErr s2 sev es
                     POk le2 s2 mTopic =>
                       case parseIntLit env s2 of
                         PErr s3 sev es => PErr s3 sev es
                         POk lt3 s3 lvl =>
                           let 0 lt123 = stepAdd (stepAdd lt1 le2) lt3
                               topic = map (split ('.' ==)) mTopic
                           in case callExpr rec env ((transitive (stepLt lt123) le)) pdef indents s3 of
                                POk lt4 s4 e => POk (stepAdd lt123 lt4) s4 (mkLogLevel' topic (integerToNat lvl), e)
                                PErr s4 sev es => PErr s4 sev es) of
          PErr st1 sev es => PErr st1 sev es
          POk lt st1 b =>
            let (lvl, e) = b.val in
            case pushAst (TmUnifyLog (boundToFC env.origin b) lvl e) st1 of
              nid # st2 => POk lt st2 nid
      else if t == TOK_SYM_BACKSLASH then
        withWarn TrailingLambda env st0 (parseLam indents env rec le)
      else parseAtom env st0


export
parseSimplerExpr : IndentInfo -> {n : Nat} -> PRead n ->
                   {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) -> (1 _ : PState n rem) -> PRes n True rem (Id FTerm)
parseSimplerExpr indents env rec le st = go (stepAccLe rec.acc le) le st
  where
    go : {0 cur : Nat} -> (0 _ : Accessible LT cur) -> (0 leC : LTE cur bound) -> (1 _ : PState n cur) -> PRes n True cur (Id FTerm)
    go (Access recG) leC s =
      case getPos s of
        pos # s0 =>
          if tapeTag env.tape pos == TOK_SYM_TILDE then
            case withBounds env s0 (\s1 =>
                   case stepToken env s1 of
                     PErr s2 sev es => PErr s2 sev es
                     POk lt1 s2 _ =>
                       case go (recG _ (stepLt lt1)) (transitive (stepLte lt1) leC) s2 of
                         POk lt2 s3 e => POk (stepAdd lt1 lt2) s3 e
                         PErr s3 sev es => PErr s3 sev es) of
              PErr s1 sev es => PErr s1 sev es
              POk lt s1 b =>
                case pushAst (TmUnquote (boundToFC env.origin b) b.val) s1 of
                  nid # s2 => POk lt s2 nid
          else parseSimplerNonTilde indents env rec leC s0

export
parseSimpleExpr : IndentInfo -> {n : Nat} -> PRead n ->
                  {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) -> (1 _ : PState n rem) -> PRes n True rem (Id FTerm)
parseSimpleExpr indents env rec le st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_DBG_LOC || t == TOK_DBG_FILE || t == TOK_DBG_LINE || t == TOK_DBG_COL then
        parseDebugString env st0
      else if t == TOK_DOT_IDENT then
        case withBounds env st0 (\s =>
               case parseSome rec.acc le s (\_, s' => withBounds env s' (parsePostfixProj env)) of
                 POk lt s1 ps => POk lt s1 (forget ps)
                 PErr s1 sev es => PErr s1 sev es) of
          PErr st1 sev es => PErr st1 sev es
          POk lt st1 b =>
            let projs = map (\p => (boundToFC env.origin p, p.val)) b.val in
            case pushAst (TmPostfixAppPartial (boundToFC env.origin b) projs) st1 of
              nid # st2 => POk lt st2 nid
      else
        case withBounds env st0 (\s =>
               case parseSimplerExpr indents env rec le s of
                 PErr s1 sev es => PErr s1 sev es
                 POk lt1 s1 root =>
                   case getPos s1 of
                     p2 # s2 =>
                       if tapeTag env.tape p2 /= TOK_DOT_IDENT then POk lt1 s2 (root, the (List (WithBounds Name)) [])
                       else
                         case parseMany rec.acc (transitive (stepLte lt1) le) s2 (\_, s' => withBounds env s' (parsePostfixProj env)) of
                           POk le2 s3 projs => POk (stepAdd lt1 le2) s3 (root, projs)
                           PErr s3 sev es => PErr s3 sev es) of
          PErr st1 sev es => PErr st1 sev es
          POk lt st1 b =>
            let (root, projs) = b.val in
            case projs of
              [] => POk lt st1 root
              _  =>
                let ps = map (\p => (boundToFC env.origin p, p.val)) projs in
                case pushAst (TmPostfixApp (boundToFC env.origin b) root ps) st1 of
                  nid # st2 => POk lt st2 nid


export
parseLazy : IndentInfo -> {n : Nat} -> PRead n ->
            {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) -> (1 _ : PState n rem) -> PRes n True rem (Id FTerm)
parseLazy indents env rec le st =
  case getPos st of
    pos # st0 =>
      let i = tapeIdent env.tape (tapeAux env.tape pos) in
      if i == known KLazy then runLazy "Lazy only takes one argument" (\fc, x => TmDelayed fc LLazy x) st0
      else if i == known KInf then runLazy "Inf only takes one argument" (\fc, x => TmDelayed fc LInf x) st0
      else if i == known KDelay then runLazy "Delay only takes one argument" TmDelay st0
      else if i == known KForce then runLazy "Force only takes one argument" TmForce st0
      else failExp (ExpKnown KLazy) env st0
  where
    runLazy : String -> (FC -> Id FTerm -> NodeOf Id) -> (1 _ : PState n rem) -> PRes n True rem (Id FTerm)
    runLazy msg mk s =
      case withBounds env s (\s0 =>
             case stepToken env s0 of
               PErr s1 sev es => PErr s1 sev es
               POk lt1 s1 _ =>
                 case parseSimpleExpr indents env rec (lteSuccLeft ((transitive (stepLt lt1) le))) s1 of
                   PErr s2 sev es => PErr s2 sev es
                   POk lt2 s2 tm =>
                     let 0 lt12 = stepAdd lt1 lt2 in
                     case mustFailBecause msg env s2 (\s3 =>
                            case checkContinue indents env s3 of
                              CErr s4 sev es => PErr s4 sev es
                              COk s4 => parseSimpleExpr indents env rec (lteSuccLeft ((transitive (stepLt lt12) le))) s4) of
                       POk le3 s3 () => POk (stepAdd lt12 le3) s3 tm
                       PErr s3 sev es => PErr s3 sev es) of
        PErr s1 sev es => PErr s1 sev es
        POk lt s1 tm =>
          case pushAst (mk (boundToFC env.origin tm) tm.val) s1 of
            nid # s2 => POk lt s2 nid


export
parseBraceArgs : IndentInfo -> {n : Nat} -> PRead n ->
                 {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) -> (1 _ : PState n rem) -> PRes n True rem (List ArgType)
parseBraceArgs indents env rec le st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_SYM_AT_BRACE then
        case stepToken env st0 of
          PErr st1 sev es => PErr st1 sev es
          POk lt1 st1 _ =>
            case callType rec env ((transitive (stepLt lt1) le)) pdef indents st1 of
              PErr st2 sev es => PErr st2 sev es
              POk lt2 st2 tm =>
                case expectSym SymBraceClose env st2 of
                  PErr st3 sev es => PErr st3 sev es
                  POk lt3 st3 () =>
                    POk (stepAdd (stepAdd lt1 lt2) lt3)
                        st3 [UnnamedAutoArg tm]
      else
        case withBounds env st0 (expectSym SymBrace env) of
          PErr st1 sev es => PErr st1 sev es
          POk lt1 st1 start =>
            case mustWorkRes (parseBraceBody lt1 start st1) of
              POk le2 st2 res => POk (stepAdd lt1 le2) st2 res
              PErr st2 sev es => PErr st2 sev es
  where
    parseNamedItem : {0 r : Nat} -> {0 b : Nat} -> Rec n b -> (0 _ : LTE r b) -> (1 _ : PState n r) -> PRes n True r ArgType
    parseNamedItem rec' le' s =
      case withBounds env s (\s0 =>
             case parseSimpleNamedArg env s0 of
               POk lt s1 i => POk lt s1 (UN (Basic i))
               PErr s1 sev es => PErr s1 sev es) of
        PErr s1 sev es => PErr s1 sev es
        POk lt1 s1 x =>
          let fc = boundToFC env.origin x in
          case getPos s1 of
            p2 # s2 =>
              if tapeTag env.tape p2 == TOK_SYM_EQUALS then
                case stepToken env s2 of
                  PErr s3 sev es => PErr s3 sev es
                  POk lt2 s3 _ =>
                    let 0 lt12 = stepAdd lt1 lt2 in
                    case callType rec' env ((transitive (stepLt lt12) le')) pdef indents s3 of
                      POk lt3 s4 tm => POk (stepAdd lt12 lt3) s4 (NamedArg x.val tm)
                      PErr s4 sev es => PErr s4 sev es
              else
                case pushAst (TmRef fc x.val) s2 of
                  nid # s3 => POk lt1 s3 (NamedArg x.val nid)

    parseBraceBody : {0 r1 : Nat} -> (0 _ : Step True r1 rem) -> WithBounds () ->
                     (1 _ : PState n r1) -> PRes n False r1 (List ArgType)
    parseBraceBody lt1 start s1 =
      case parseSepBy rec.acc (transitive (stepLte lt1) le) s1 (expectSym SymComma env) (\leStep, sCb => parseNamedItem rec (lteSuccLeft ((ltLe leStep (transitive (stepLt lt1) le)))) sCb) of
        PErr s2 sev es => PErr s2 sev es
        POk le2 s2 list =>
          case optWith [] s2 (\s' =>
                 if isCons list then
                   case expectSym SymComma env s' of
                     PErr s3 sev es => PErr s3 sev es
                     POk lt3 s3 () =>
                       case withBounds env s3 (expectSym SymUnderscore env) of
                         PErr s4 sev es => PErr s4 sev es
                         POk lt4 s4 x =>
                           case pushAstImplicit (boundToFC env.origin x) s4 of
                             u # s5 => POk (stepAdd lt3 lt4) s5 [NamedArg (UN Underscore) u]
                 else failMsg "non-empty list required" env s') of
            PErr s3 sev es => PErr s3 sev es
            POk le3 s3 matchAny =>
              case withBounds env s3 (expectSym SymBraceClose env) of
                PErr s4 sev es => PErr s4 sev es
                POk lt4 s4 end =>
                  let 0 leAll = stepAdd (stepAdd le2 le3) (stepWeaken lt4) in
                  if isNil list then
                    case pushAstImplicit (boundToFC env.origin (mergeBounds start end)) s4 of
                      u # s5 => POk leAll s5 (NamedArg (UN Underscore) u :: list)
                  else POk leAll s4 (matchAny ++ list)


export
parseArgExpr : ParseOpts -> IndentInfo -> {n : Nat} -> PRead n ->
               {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) -> (1 _ : PState n rem) -> PRes n True rem (List ArgType)
parseArgExpr q indents env rec le st =
  case getPos st of
    pos # st0 =>
      if not (canContinue indents env pos) then failExp ExpUnexpectedEOF env st0
      else
        let t = tapeTag env.tape pos in
        if t == TOK_SYM_BRACE then
          -- Could be record update `{ x := 1 }` (simpleExpr!) OR named arg `{ x = 1 }` / `{ x }` (braceArgs)!
          alt st0
            (\s => case parseSimpleExpr indents env rec le s of
                     POk lt s1 arg => POk lt s1 [UnnamedExpArg arg]
                     PErr s1 sev es => PErr s1 sev es)
            (parseBraceArgs indents env rec le)
        else if t == TOK_SYM_AT_BRACE then
          parseBraceArgs indents env rec le st0
        else if t == TOK_SYM_BAR then
          if withOK q then
            case stepToken env st0 of
              PErr st1 sev es => PErr st1 sev es
              POk lt1 st1 _ =>
                case callExpr rec env ((transitive (stepLt lt1) le)) ({ withOK := False } q) indents st1 of
                  POk lt2 st2 arg => POk (stepAdd lt1 lt2) st2 [WithArg arg]
                  PErr st2 sev es => PErr st2 sev es
          else failMsg "| not allowed here" env st0
        else
          case parseSimpleExpr indents env rec le st0 of
            POk lt st1 arg => POk lt st1 [UnnamedExpArg arg]
            PErr st1 sev es => PErr st1 sev es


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

argStartTable : Vector 128 Bool
argStartTable = tabulate [<128] (\[<f] => isArgStartByte (cast (finToNat f)))

%inline
canStartArg : Bool -> TokTag -> Bool
canStartArg allowBar t =
  if allowBar && t == TOK_SYM_BAR then True
  else
    let k : Nat = cast t in
    case choose (k < 128) of
      Left lt => index1 argStartTable (natToFinLt k @{lt})
      Right _ => False

export
parseSimpleApp : ParseOpts -> IndentInfo -> {n : Nat} -> PRead n ->
                 {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) -> (1 _ : PState n rem) -> PRes n True rem (Id FTerm)
parseSimpleApp q indents env rec le st =
  case withBounds env st (\s =>
         case parseSimpleExpr indents env rec le s of
           PErr s1 sev es => PErr s1 sev es
           POk lt1 s1 f =>
             case goArgs (stepAcc rec.acc (transitive (stepLt lt1) le)) (transitive (stepLte lt1) le) [<] s1 of
               PErr s2 sev es => PErr s2 sev es
               POk le2 s2 argss => POk (stepAdd lt1 le2) s2 (f, argss)) of
    PErr st1 sev es => PErr st1 sev es
    POk lt st1 b =>
      let (f, argss) = b.val in
      case argss of
        [] => POk lt st1 f
        _  =>
          case pushApplied (boundToFC env.origin b) f (concat argss) st1 of
            nid # st2 => POk lt st2 nid
  where
    goArgs : {0 cur : Nat} -> (0 _ : Accessible LT cur) -> (0 leC : LTE cur bound) ->
             SnocList (List ArgType) -> (1 _ : PState n cur) -> PRes n False cur (List (List ArgType))
    goArgs (Access recG) leC acc s =
      case getPos s of
        p # s0 =>
          if not (canContinue indents env p) || not (canStartArg (withOK q) (tapeTag env.tape p)) then
            POk StepSame s0 (acc <>> [])
          else
            case saveMark s0 of
              m # s1 =>
                case parseArgExpr q indents env rec leC s1 of
                  POk ltA s2 a =>
                    case goArgs (recG _ (stepLt ltA)) (transitive (stepLte ltA) leC) (acc :< a) (leaveMark m s2) of
                      POk leR s3 as => POk (stepWeaken (stepAdd ltA leR)) s3 as
                      PErr s3 sev es => PErr s3 sev es
                  PErr (MkPS p1 i1 Open ast1 ps1 ws1) Recoverable _ =>
                    POk StepSame (leaveMark m (restoreMark m (MkPS p1 i1 Open ast1 ps1 ws1))) (acc <>> [])
                  PErr s2 sev es =>
                    PErr (leaveMark m s2) sev es


export
parsePrefixOp : IndentInfo -> {n : Nat} -> PRead n ->
                {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) -> (1 _ : PState n rem) -> PRes n True rem (Id FTerm)
parsePrefixOp indents env rec le st =
  case withFC env st (\s =>
         case withFC env s (parseIOperator env) of
           PErr s1 sev es => PErr s1 sev es
           POk lt1 s1 op =>
             case callExpr rec env ((transitive (stepLt lt1) le)) pdef indents s1 of
               PErr s2 sev es => PErr s2 sev es
               POk lt2 s2 arg => POk (stepAdd lt1 lt2) s2 (op, arg)) of
    PErr st1 sev es => PErr st1 sev es
    POk lt st1 b =>
      let (op, arg) = b.val in
      case pushAst (TmPrefixOp b.fc op arg) st1 of
        nid # st2 => POk lt st2 nid


export
parseAppExpr : ParseOpts -> IndentInfo -> {n : Nat} -> PRead n ->
               {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) -> (1 _ : PState n rem) -> PRes n True rem (Id FTerm)
parseAppExpr q indents env rec le st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_KW_CASE then parseCase indents env rec le st0
      else if t == TOK_KW_DO then parseDoBlock indents env rec le st0
      else if t == TOK_SYM_BACKSLASH then parseLam indents env rec le st0
      else if t == TOK_KW_IF then parseIf indents env rec le st0
      else if t == TOK_KW_WITH then parseWith indents env rec le st0
      else if t == TOK_SYMBOL || t == TOK_SYM_BACKQUOTE then
        parsePrefixOp indents env rec le st0
      else if t == TOK_PRAGMA && isFnDirectOptPragma (cast (tapeAux env.tape pos)) then
        alt st0 (parseCase indents env rec le) (parseSimpleApp q indents env rec le)
      else if t == TOK_IDENT then
        let i = tapeIdent env.tape (tapeAux env.tape pos) in
        if i == known KLazy || i == known KInf || i == known KDelay || i == known KForce then
          parseLazy indents env rec le st0
        else parseSimpleApp q indents env rec le st0
      else if t == TOK_DOT_SEP && snd (tapeDotSep env.tape (tapeAux env.tape pos)) == known Kdo then
        parseDoBlock indents env rec le st0
      else
        alt st0
          (parseSimpleApp q indents env rec le)
          (failMsg "Expected 'case', 'if', 'do', application or operator expression" env)


export
parseOpExprBase : ParseOpts -> IndentInfo -> {n : Nat} -> PRead n ->
                  {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) -> (1 _ : PState n rem) -> PRes n True rem (Id FTerm)
parseOpExprBase q indents env rec le st =
  case withBounds env st (parseAppExpr q indents env rec le) of
    PErr st1 sev es => PErr st1 sev es
    POk lt1 st1 l =>
      case getPos st1 of
        p2 # st2 =>
          if not (canContinue indents env p2) then POk lt1 st2 l.val
          else
            let t2 = tapeTag env.tape p2 in
            if eqOK q && t2 == TOK_SYM_EQUALS then
              finishStep lt1 $ alt0 {c1 = True} {c2 = False} st2
                (\s =>
                  case withBounds env s (\s0 =>
                         case stepToken env s0 of
                           PErr s1 sev es => PErr s1 sev es
                           POk ltEq s1 _ =>
                             let 0 ltAll = stepAdd lt1 ltEq in
                             case callOpBase rec env ((transitive (stepLt ltAll) le)) q indents s1 of
                               POk ltR s2 r => POk (stepAdd ltEq ltR) s2 r
                               PErr s2 sev es => PErr s2 sev es) of
                    PErr s1 sev es => PErr s1 sev es
                    POk ltRhs s1 rhs =>
                      let fc = boundToFC env.origin (mergeBounds l rhs)
                          opFC = virtualiseFC fc
                      in case pushAst (TmOp fc (MkFCVal (boundToFC env.origin l) (NoBinder l.val))
                                            (MkFCVal opFC (OpSymbols (knownUN KEquals))) rhs.val) s1 of
                           nid # s2 => POk ltRhs s2 nid)
                (\s => POk StepSame s l.val)
            else if t2 == TOK_SYMBOL || t2 == TOK_SYM_BACKQUOTE then
              finishStep lt1 $ alt0 {c1 = True} {c2 = False} st2
                (\s =>
                  case withBounds env s (\s0 =>
                         case withFC env s0 (parseIOperator env) of
                           PErr s1 sev es => PErr s1 sev es
                           POk ltOp s1 op =>
                             let 0 ltAll = stepAdd lt1 ltOp
                                 root = case op.val of
                                          OpSymbols nm => knownRoot nm
                                          Backticked _ => Nothing
                             in case root of
                                  Just KDollar =>
                                    case callType rec env ((transitive (stepLt ltAll) le)) q indents s1 of
                                      POk ltE s2 e => POk (stepAdd ltOp ltE) s2 (op, e)
                                      PErr s2 sev es => PErr s2 sev es
                                  _ =>
                                    case callExpr rec env ((transitive (stepLt ltAll) le)) q indents s1 of
                                      POk ltE s2 e => POk (stepAdd ltOp ltE) s2 (op, e)
                                      PErr s2 sev es => PErr s2 sev es) of
                    PErr s1 sev es => PErr s1 sev es
                    POk ltB s1 b =>
                      let (op, rhs) = b.val
                          fc = boundToFC env.origin (mergeBounds l b)
                      in case pushAst (TmOp fc (MkFCVal (boundToFC env.origin l) (NoBinder l.val)) op rhs) s1 of
                           nid # s2 => POk ltB s2 nid)
                (\s => POk StepSame s l.val)
            else POk lt1 st2 l.val
  where
    finishStep : {0 r1 : Nat} -> (0 _ : Step True r1 rem) -> (1 _ : PRes n False r1 (Id FTerm)) -> PRes n True rem (Id FTerm)
    finishStep lt1 (POk le s v) = POk (stepAdd lt1 le) s v
    finishStep _   (PErr s sev es) = PErr s sev es


-- Zero-alloc flat-array lookahead: can `(` at `pos` possibly start an
-- autobind operator `(pat : ty <- e) op rhs` or `(pat <- e) op rhs`?
-- Requires `:` or `<-` at paren-depth 1 AND `TOK_SYMBOL`/`TOK_SYM_BACKQUOTE`
-- immediately after the matching `)`. Eliminates 3^k paren backtracking!
hasAutobindShape : {n : Nat} -> PRead n -> Nat -> Bool
hasAutobindShape {n} env pos = go (S pos) 1 False (minus n (S pos))
  where
    go : Nat -> Nat -> Bool -> Nat -> Bool
    go _ _ _ Z = False
    go i depth sawSep (S fuel) =
      let t = tapeTag env.tape i in
      if t == TOK_SYM_PAREN || t == TOK_SYM_DOT_PAREN || t == TOK_SYM_QUOTE_PAREN then
        go (S i) (S depth) sawSep fuel
      else if t == TOK_SYM_PAREN_CLOSE then
        case depth of
          S Z =>
            if not sawSep then False
            else
              let tNext = tapeTag env.tape (S i) in
              tNext == TOK_SYMBOL || tNext == TOK_SYM_BACKQUOTE
          S d => go (S i) d sawSep fuel
          Z   => False
      else if t == TOK_END_INPUT then False
      else
        let sep' = sawSep || (depth == 1 && (t == TOK_SYM_COLON || t == TOK_SYM_LEFT_ARROW)) in
        go (S i) depth sep' fuel

-- Zero-alloc flat-array lookahead: can `(` at `pos` possibly start an
-- explicit pi binder `(rig? x, y : ty) -> scope`?
-- Checks optional multiplicity + comma-separated idents + `:` + matching `)`
-- followed by `->` or `=>`. Eliminates exponential backtracking on `(`!
hasExplicitPiShape : {n : Nat} -> PRead n -> Nat -> Bool
hasExplicitPiShape {n} env pos =
  let p1 = S pos
      t1 = tapeTag env.tape p1
      p2 = if t1 == TOK_SMALL_INT || t1 == TOK_BIG_INT then S p1 else p1
      t2 = tapeTag env.tape p2
  in if t2 /= TOK_IDENT && t2 /= TOK_SYM_UNDERSCORE then False
     else skipNames (S p2) (minus n (S p2))
  where
    skipToClose : Nat -> Nat -> Nat -> Bool
    skipToClose _ _ Z = False
    skipToClose i depth (S fuel) =
      let t = tapeTag env.tape i in
      if t == TOK_SYM_PAREN || t == TOK_SYM_DOT_PAREN || t == TOK_SYM_QUOTE_PAREN then
        skipToClose (S i) (S depth) fuel
      else if t == TOK_SYM_PAREN_CLOSE then
        case depth of
          S Z =>
            let tNext = tapeTag env.tape (S i) in
            tNext == TOK_SYM_ARROW || tNext == TOK_SYM_FAT_ARROW
          S d => skipToClose (S i) d fuel
          Z   => False
      else if t == TOK_END_INPUT then False
      else skipToClose (S i) depth fuel

    skipNames : Nat -> Nat -> Bool
    skipNames _ Z = False
    skipNames i (S fuel) =
      let t = tapeTag env.tape i in
      if t == TOK_SYM_COLON then skipToClose (S i) 1 fuel
      else if t == TOK_SYM_COMMA then
        let tN = tapeTag env.tape (S i) in
        if tN == TOK_IDENT || tN == TOK_SYM_UNDERSCORE then
          case fuel of
            S fuel' => skipNames (S (S i)) fuel'
            Z       => False
        else False
      else False

export
parseOpExpr : ParseOpts -> IndentInfo -> {n : Nat} -> PRead n ->
              {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) -> (1 _ : PState n rem) -> PRes n True rem (Id FTerm)
parseOpExpr q indents env rec le st =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos == TOK_SYM_PAREN && hasAutobindShape env pos then
        alt st0 (parseAutobindOp q indents env rec le) (parseOpExprBase q indents env rec le)
      else parseOpExprBase q indents env rec le st0


export
parseExpr : ParseOpts -> IndentInfo -> {n : Nat} -> PRead n ->
            {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) -> (1 _ : PState n rem) -> PRes n True rem (Id FTerm)
parseExpr q indents env rec le st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_KW_LET then parseLet indents env rec le st0
      else if t == TOK_KW_REWRITE then parseRewrite indents env rec le st0
      else parseOpExpr q indents env rec le st0


export
parseTypeExprPlain : ParseOpts -> IndentInfo -> {n : Nat} -> PRead n ->
                     {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) -> (1 _ : PState n rem) -> PRes n True rem (Id FTerm)
parseTypeExprPlain q indents env rec le st =
  case withBounds env st (parseExpr q indents env rec le) of
    PErr st1 sev es => PErr st1 sev es
    POk lt1 st1 argB =>
      case getPos st1 of
        p2 # st2 =>
          let t2 = tapeTag env.tape p2 in
          if canContinue indents env p2 && (t2 == TOK_SYM_ARROW || t2 == TOK_SYM_FAT_ARROW) then
            case parseBindSymbol env st2 of
              PErr st3 sev es => PErr st3 sev es
              POk lt2 st3 bd =>
                let 0 lt12 = stepAdd lt1 lt2 in
                case mustWorkRes (withBounds env st3 (callType rec env ((transitive (stepLt lt12) le)) q indents)) of
                  PErr st4 sev es => PErr st4 sev es
                  POk lt3 st4 scB =>
                    let fc = boundToFC env.origin (mergeBounds argB scB) in
                    case pushAst (TmPi fc top bd Nothing argB.val scB.val) st4 of
                      nid # st5 => POk (stepAdd lt12 lt3) st5 nid
          else POk lt1 st2 argB.val


export
parseTypeExpr : ParseOpts -> IndentInfo -> {n : Nat} -> PRead n ->
                {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) -> (1 _ : PState n rem) -> PRes n True rem (Id FTerm)
parseTypeExpr q indents env rec le st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_KW_FORALL then
        parseForall indents env rec le st0
      else if t == TOK_SYM_BACKSLASH then
        parseLam indents env rec le st0
      else if t == TOK_SYM_BRACE then
        let t1 = tapeTag env.tape (S pos) in
        alt st0
          (\s => if t1 == TOK_KW_AUTO then parseAutoImplicitPi indents env rec le s
                 else if t1 == TOK_KW_DEFAULT then parseDefaultImplicitPi indents env rec le s
                 else parseImplicitPi indents env rec le s)
          (\s => parseTypeExprPlain q indents env rec le s)
      else if t == TOK_SYM_PAREN && hasExplicitPiShape env pos then
        alt st0
          (parseExplicitPi indents env rec le)
          (parseTypeExprPlain q indents env rec le)
      else
        parseTypeExprPlain q indents env rec le st0


