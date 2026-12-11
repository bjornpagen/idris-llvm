-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Direct-style terminal and lexical rules over flat `TokenTape` (`Parser.Cursor`).
|||
||| Zero `Grammar` closures, zero `List Char`, zero eager error-string
||| concatenation: every terminal inspects a 1-byte `TokTag` directly in `TokenTape`.
module Parser.Rule.Source

import public Parser.Cursor
import public Parser.Lexer.Pragma
import public Parser.Lexer.Reserved
import public Parser.Lexer.Tape
import public Parser.Support

import Array
import Control.WellFounded
import Core.FC
import Core.Name
import Core.WithData
import Data.List
import Data.List1
import Data.Nat
import Data.String
import Idris.Syntax
import Idris.Syntax.Tree
import Libraries.Text.Bounded
import Linear.Bytes
import Linear.Notation
import Parser.Lexer.Tables

%default total

%hide Core.Core.(>>)
%hide Core.Core.(>>=)

------------------------------------------------------------------------------
-- Primitive terminals (1-byte TokTag dispatch, zero Grammar closures)
------------------------------------------------------------------------------

export
parseDebugInfo : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem (DebugInfo, Bounds)
parseDebugInfo env st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_DBG_LOC then go DebugLoc pos st0
      else if t == TOK_DBG_FILE then go DebugFile pos st0
      else if t == TOK_DBG_LINE then go DebugLine pos st0
      else if t == TOK_DBG_COL then go DebugCol pos st0
      else failExp ExpDebugInfo env st0
  where
    go : DebugInfo -> Nat -> (1 _ : PState n rem) -> PRes n True rem (DebugInfo, Bounds)
    go di pos s =
      case stepToken env s of
        POk lt s1 _ => POk lt s1 (di, tapeBoundsAt env.tape pos)
        PErr s1 sev es => PErr s1 sev es

export
parseConstant : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Constant
parseConstant env st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_SMALL_INT then
        let v = smallIntVal (tapeAux env.tape pos) in
        case stepToken env st0 of
          POk lt st1 _ => POk lt st1 (BI v)
          PErr st1 sev es => PErr st1 sev es
      else if t == TOK_BIG_INT then
        let v = tapeBigInt env.tape (tapeAux env.tape pos) in
        case stepToken env st0 of
          POk lt st1 _ => POk lt st1 (BI v)
          PErr st1 sev es => PErr st1 sev es
      else if t == TOK_DOUBLE then
        let v = tapeDouble env.tape (tapeAux env.tape pos) in
        case stepToken env st0 of
          POk lt st1 _ => POk lt st1 (Db v)
          PErr st1 sev es => PErr st1 sev es
      else if t == TOK_CHAR then
        let raw = tapePayloadText env.tape pos in
        case getCharLit raw of
          Just c =>
            case stepToken env st0 of
              POk lt st1 _ => POk lt st1 (Ch c)
              PErr st1 sev es => PErr st1 sev es
          Nothing => failExp ExpConstant env st0
      else if t == TOK_IDENT then
        let i = tapeIdent env.tape (tapeAux env.tape pos) in
        case isConstantType (UN (Basic i)) of
          Just WorldType => failExp ExpConstant env st0
          Just c =>
            case stepToken env st0 of
              POk lt st1 _ => POk lt st1 (PrT c)
              PErr st1 sev es => PErr st1 sev es
          Nothing => failExp ExpConstant env st0
      else failExp ExpConstant env st0

parseDocLine : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem String
parseDocLine env st =
  case expectTag TOK_DOC_COMMENT ExpDoc env st of
    POk lt st1 pos => POk lt st1 (tapePayloadText env.tape pos)
    PErr st1 sev es => PErr st1 sev es

export
parseOptDocumentation : {n : Nat} -> {0 bound, rem : Nat} -> PRead n ->
                        (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
                        (1 _ : PState n rem) -> PRes n False rem String
parseOptDocumentation env acc le st =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos /= TOK_DOC_COMMENT then POk StepSame st0 ""
      else
        case parseSome acc le st0 (\_, s => parseDocLine env s) of
          POk sp st1 ds => POk (stepWeaken sp) st1 (unlines (forget ds))
          PErr st1 sev es => PErr st1 sev es

export
parseIntLit : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Integer
parseIntLit env st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_SMALL_INT then
        let v = smallIntVal (tapeAux env.tape pos) in
        case stepToken env st0 of
          POk lt st1 _ => POk lt st1 v
          PErr st1 sev es => PErr st1 sev es
      else if t == TOK_BIG_INT then
        let v = tapeBigInt env.tape (tapeAux env.tape pos) in
        case stepToken env st0 of
          POk lt st1 _ => POk lt st1 v
          PErr st1 sev es => PErr st1 sev es
      else failExp ExpInt env st0

||| Split a UTF-8 byte slice `[off .. off + len)` by line wraps (`\n`, `\r\n`, `\r`),
||| preserving line endings — exact match with old `strLitLines`, zero `List Char`.
splitLinesBytes : SourceBytes -> (off, len : Nat) -> List1 String
splitLinesBytes sb@(MkSourceBytes n src _) off len = go [<] off off len
  where
    emitDone : SnocList String -> String -> List1 String
    emitDone [<] last = last ::: []
    emitDone (xs :< x) last =
      case xs <>> [x] of
        [] => last ::: []
        (h :: t) => h ::: (t ++ [last])

    go : SnocList String -> (segStart, cur, rem : Nat) -> List1 String
    go acc segStart cur Z =
      emitDone acc (sliceUtf8 sb (cast segStart) (cast (minus cur segStart)))
    go acc segStart cur (S r) =
      let b = peekByte src cur in
      if b == 10 then -- '\n'
        let nxt = S cur
            seg = sliceUtf8 sb (cast segStart) (cast (minus nxt segStart))
        in go (acc :< seg) nxt nxt r
      else if b == 13 then -- '\r' or '\r\n'
        if r > 0 && peekByte src (S cur) == 10 then
          case r of
            Z =>
              let nxt = S cur
                  seg = sliceUtf8 sb (cast segStart) (cast (minus nxt segStart))
              in go (acc :< seg) nxt nxt Z
            S r' =>
              let nxt = S (S cur)
                  seg = sliceUtf8 sb (cast segStart) (cast (minus nxt segStart))
              in go (acc :< seg) nxt nxt r'
        else
          let nxt = S cur
              seg = sliceUtf8 sb (cast segStart) (cast (minus nxt segStart))
          in go (acc :< seg) nxt nxt r
      else go acc segStart (S cur) r

export
parseStrLitLines : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem (List1 String)
parseStrLitLines env st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_STR_RAW || t == TOK_STR_ESC then
        let off = cast {to = Nat} (tapeByteOff env.tape pos)
            len = cast {to = Nat} (tapeAux env.tape pos)
            ls = splitLinesBytes env.tape.src off len
        in case stepToken env st0 of
             POk lt st1 _ => POk lt st1 ls
             PErr st1 sev es => PErr st1 sev es
      else failExp ExpStr env st0

parseSimpleStrLit : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem String
parseSimpleStrLit env st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_STR_RAW then
        let s = tapePayloadText env.tape pos in
        case stepToken env st0 of
          POk lt st1 _ => POk lt st1 s
          PErr st1 sev es => PErr st1 sev es
      else if t == TOK_STR_ESC then
        case unescape 0 (tapePayloadText env.tape pos) of
          Just s =>
            case stepToken env st0 of
              POk lt st1 _ => POk lt st1 s
              PErr st1 sev es => PErr st1 sev es
          Nothing => failExp ExpStr env st0
      else failExp ExpStr env st0

export
parseStrBegin : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Nat
parseStrBegin env st =
  case expectTag TOK_STR_BEGIN_SINGLE ExpStrBegin env st of
    POk lt st1 pos => POk lt st1 (cast (tapeAux env.tape pos))
    PErr st1 sev es => PErr st1 sev es

export
parseMultilineBegin : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Nat
parseMultilineBegin env st =
  case expectTag TOK_STR_BEGIN_MULTI ExpMultiStrBegin env st of
    POk lt st1 pos => POk lt st1 (cast (tapeAux env.tape pos))
    PErr st1 sev es => PErr st1 sev es

export
parseStrEnd : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem ()
parseStrEnd env st =
  case expectTag TOK_STR_END ExpStrEnd env st of
    POk lt st1 _ => POk lt st1 ()
    PErr st1 sev es => PErr st1 sev es

export
parseInterpBegin : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem ()
parseInterpBegin env st =
  case expectTag TOK_INTERP_BEGIN ExpInterpBegin env st of
    POk lt st1 _ => POk lt st1 ()
    PErr st1 sev es => PErr st1 sev es

export
parseInterpEnd : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem ()
parseInterpEnd env st =
  case expectTag TOK_INTERP_END ExpInterpEnd env st of
    POk lt st1 _ => POk lt st1 ()
    PErr st1 sev es => PErr st1 sev es

export
parseSimpleStr : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem String
parseSimpleStr env st =
  case parseStrBegin env st of
    PErr st1 sev es => PErr st1 sev es
    POk lt1 st1 _ =>
      case optWith "" st1 (parseSimpleStrLit env) of
        PErr st2 sev es => PErr st2 sev es
        POk le2 st2 s =>
          case parseStrEnd env st2 of
            POk lt3 st3 () =>
              POk (stepAdd (stepAdd lt1 le2) lt3) st3 s
            PErr st3 sev es => PErr st3 sev es

export
parseSimpleMultiStr : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem String
parseSimpleMultiStr env st =
  case parseMultilineBegin env st of
    PErr st1 sev es => PErr st1 sev es
    POk lt1 st1 _ =>
      case optWith "" st1 (parseSimpleStrLit env) of
        PErr st2 sev es => PErr st2 sev es
        POk le2 st2 s =>
          case parseStrEnd env st2 of
            POk lt3 st3 () =>
              POk (stepAdd (stepAdd lt1 le2) lt3) st3 s
            PErr st3 sev es => PErr st3 sev es

export
parsePostfixProj : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Name
parsePostfixProj env st =
  case expectTag TOK_DOT_IDENT ExpDotIdent env st of
    POk lt st1 pos => POk lt st1 (UN (Field (tapeIdent env.tape (tapeAux env.tape pos))))
    PErr st1 sev es => PErr st1 sev es

export %inline
parseExactSymbol : Known -> {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem ()
parseExactSymbol req env st =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos == TOK_SYMBOL && tapeIdent env.tape (tapeAux env.tape pos) == known req then
        case stepToken env st0 of
          POk lt st1 _ => POk lt st1 ()
          PErr st1 sev es => PErr st1 sev es
      else failExp (ExpKnownSym req) env st0

export
parseAnyKeyword : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Keyword
parseAnyKeyword env st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if isKeywordTag t then
        case keywordAt (t - tokKwBase) of
          Just k =>
            case stepToken env st0 of
              POk lt st1 _ => POk lt st1 k
              PErr st1 sev es => PErr st1 sev es
          Nothing => failExp ExpAnyKw env st0
      else failExp ExpAnyKw env st0

export %inline
parseExactIdent : Known -> {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem ()
parseExactIdent req env st =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos == TOK_IDENT && tapeIdent env.tape (tapeAux env.tape pos) == known req then
        case stepToken env st0 of
          POk lt st1 _ => POk lt st1 ()
          PErr st1 sev es => PErr st1 sev es
      else failExp (ExpKnown req) env st0

export
parsePragma : KwPragma -> {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem ()
parsePragma kw env st =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos == TOK_PRAGMA && cast (tapeAux env.tape pos) == pragmaTag kw then
        case stepToken env st0 of
          POk lt st1 _ =>
            let fc = tokFC env pos in
            POk lt (pushPragma (MkPragmaUse kw fc) st1) ()
          PErr st1 sev es => PErr st1 sev es
      else failExp (ExpPragma kw) env st0

export
parseCGDirective : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem ()
parseCGDirective env st =
  case expectTag TOK_CG_DIRECTIVE ExpCGDir env st of
    POk lt st1 _ => POk lt st1 ()
    PErr st1 sev es => PErr st1 sev es

export
parseBuiltinType : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem BuiltinType
parseBuiltinType env st =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos == TOK_IDENT then
        let i = tapeIdent env.tape (tapeAux env.tape pos) in
        if i == known KNatural then stepVal BuiltinNatural st0
        else if i == known KNaturalToInteger then stepVal NaturalToInteger st0
        else if i == known KIntegerToNatural then stepVal IntegerToNatural st0
        else failExp (ExpKnown KNatural) env st0
      else failExp (ExpKnown KNatural) env st0
  where
    stepVal : BuiltinType -> (1 _ : PState n rem) -> PRes n True rem BuiltinType
    stepVal bt s = case stepToken env s of
      POk lt s1 _ => POk lt s1 bt
      PErr s1 sev es => PErr s1 sev es

export
parseUnqualOpName : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Ident
parseUnqualOpName env st =
  case expectTag TOK_SYMBOL ExpOp env st of
    POk lt st1 pos => POk lt st1 (tapeIdent env.tape (tapeAux env.tape pos))
    PErr st1 sev es => PErr st1 sev es

export %inline
parseOperator : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Name
parseOperator env st =
  case parseUnqualOpName env st of
    POk lt st1 i => POk lt st1 (UN (Basic i))
    PErr st1 sev es => PErr st1 sev es

export %inline
parseIdentPart : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Ident
parseIdentPart env st =
  case expectTag TOK_IDENT ExpIdent env st of
    POk lt st1 pos => POk lt st1 (tapeIdent env.tape (tapeAux env.tape pos))
    PErr st1 sev es => PErr st1 sev es

export %inline
parseUnqualifiedName : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Ident
parseUnqualifiedName = parseIdentPart

export %inline
parseUserName : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Name
parseUserName env st =
  case parseIdentPart env st of
    POk lt st1 i => POk lt st1 (UN (Basic i))
    PErr st1 sev es => PErr st1 sev es

export
parseHoleName : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Ident
parseHoleName env st =
  case expectTag TOK_HOLE ExpHole env st of
    POk lt st1 pos => POk lt st1 (tapeIdent env.tape (tapeAux env.tape pos))
    PErr st1 sev es => PErr st1 sev es

export
parseNamespacedIdent : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem (Maybe Namespace, Ident)
parseNamespacedIdent env st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_DOT_SEP then
        let (ns, i) = tapeDotSep env.tape (tapeAux env.tape pos) in
        case stepToken env st0 of
          POk lt st1 _ => POk lt st1 (Just ns, i)
          PErr st1 sev es => PErr st1 sev es
      else if t == TOK_IDENT then
        let i = tapeIdent env.tape (tapeAux env.tape pos) in
        case stepToken env st0 of
          POk lt st1 _ => POk lt st1 (Nothing, i)
          PErr st1 sev es => PErr st1 sev es
      else failExp ExpNamespaced env st0

export
parseNamespaceId : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Namespace
parseNamespaceId env st =
  case withBounds env st (parseNamespacedIdent env) of
    PErr st1 sev es => PErr st1 sev es
    POk lt st1 nsid =>
      let (mns, i) = nsid.val in
      case identClass i of
        Upper => POk lt st1 (mkNestedNamespace mns i)
        _     => failAt nsid.bounds (ExpNeedCap i) st1

export
parseNamespacedSymbol : Reserved -> Reserved -> {n : Nat} -> PRead n ->
                        (1 _ : PState n rem) -> PRes n True rem (Maybe Namespace)
parseNamespacedSymbol plain dotted env st =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos == reservedTokTag plain then
        case stepToken env st0 of
          POk lt st1 _ => POk lt st1 Nothing
          PErr st1 sev es => PErr st1 sev es
      else
        case parseNamespaceId env st0 of
          PErr st1 sev es => PErr st1 sev es
          POk lt1 st1 ns =>
            case expectSym dotted env st1 of
              POk lt2 st2 () => POk (stepAdd lt1 lt2) st2 (Just ns)
              PErr st2 sev es => PErr st2 sev es

export
parseModuleIdent : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem ModuleIdent
parseModuleIdent env st =
  case parseNamespaceId env st of
    POk lt st1 ns => POk lt st1 (nsAsModuleIdent ns)
    PErr st1 sev es => PErr st1 sev es

export
isReservedName : Ident -> Bool
isReservedName i = case knownOf i of
  Just KType    => True
  Just KInt     => True
  Just KInt8    => True
  Just KInt16   => True
  Just KInt32   => True
  Just KInt64   => True
  Just KInteger => True
  Just KBits8   => True
  Just KBits16  => True
  Just KBits32  => True
  Just KBits64  => True
  Just KString  => True
  Just KChar    => True
  Just KDouble  => True
  Just KLazy    => True
  Just KInf     => True
  Just KForce   => True
  Just KDelay   => True
  _             => False

export
parseAnyReservedIdent : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem (WithBounds Ident)
parseAnyReservedIdent env st =
  case withBounds env st (parseIdentPart env) of
    PErr st1 sev es => PErr st1 sev es
    POk lt st1 wb =>
      if isReservedName wb.val
        then POk lt st1 wb
        else failAt wb.bounds ExpReservedIdent st1

export
parseOpNonNS : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Name
parseOpNonNS env st =
  case expectSym SymParen env st of
    PErr st1 sev es => PErr st1 sev es
    POk lt1 st1 () =>
      case getPos st1 of
        pos # st2 =>
          let t = tapeTag env.tape pos
              loc = tapeBounds env.tape pos
          in if t == TOK_SYMBOL then
               let nm = UN (Basic (tapeIdent env.tape (tapeAux env.tape pos))) in
               finishOp lt1 nm st2
             else if t == TOK_DOT_IDENT then
               let nm = UN (Field (tapeIdent env.tape (tapeAux env.tape pos))) in
               finishOp lt1 nm st2
             else if isReservedTag t then
               case reservedAt (t - tokSymBase) of
                 Just r =>
                   case stepToken env st2 of
                     POk _ st3 _ => failAt loc (ExpCantUseReserved r) st3
                     PErr st3 sev es => PErr st3 sev es
                 Nothing => failExp ExpOp env st2
             else failExp ExpOp env st2
  where
    finishOp : {0 r1 : Nat} -> (0 _ : Step True r1 rem) -> Name -> (1 _ : PState n r1) -> PRes n True rem Name
    finishOp lt1 nm s =
      case stepToken env s of
        PErr s1 sev es => PErr s1 sev es
        POk lt2 s1 _ =>
          case expectSym SymParenClose env s1 of
            POk lt3 s2 () =>
              POk (stepAdd (stepAdd lt1 lt2) lt3) s2 nm
            PErr s2 sev es => PErr s2 sev es

parseNameWithCapital : Bool -> {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Name
parseNameWithCapital cap env st =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos == TOK_SYM_PAREN then
        parseOpNonNS env st0
      else
        case withBounds env st0 (parseNamespacedIdent env) of
          PErr st1 sev es => PErr st1 sev es
          POk lt1 st1 nsx =>
            case getPos st1 of
              p2 # st2 =>
                let (mns, i) = nsx.val in
                if tapeTag env.tape p2 == TOK_SYM_DOT_PAREN then
                  case identClass i of
                    Upper =>
                      let ns = mkNestedNamespace mns i in
                      case stepToken env st2 of
                        PErr st3 sev es => PErr st3 sev es
                        POk lt2 st3 _ =>
                          case alt st3 (parseOperator env) (parsePostfixProj env) of
                            PErr st4 sev es => PErr st4 sev es
                            POk lt3 st4 nm =>
                              case expectSym SymParenClose env st4 of
                                POk lt4 st5 () =>
                                  POk (stepAdd (stepAdd (stepAdd lt1 lt2) lt3) lt4) st5 (NS ns nm)
                                PErr st5 sev es => PErr st5 sev es
                    _ => failAt nsx.bounds (ExpNeedCap i) st2
                else
                  if cap && identClass i /= Upper then
                    failAt nsx.bounds (ExpNeedCap i) st2
                  else if isReservedName i then
                    failAt nsx.bounds (ExpCantUseReservedName i) st2
                  else
                    POk lt1 st2 (mkNamespacedName mns (Basic i))

export %inline
parseName : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Name
parseName = parseNameWithCapital False

export %inline
parseCapName : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Name
parseCapName = parseNameWithCapital True

parseCapIdent : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Ident
parseCapIdent env st =
  case withBounds env st (parseIdentPart env) of
    PErr st1 sev es => PErr st1 sev es
    POk lt st1 wb =>
      if identClass wb.val /= Upper then failAt wb.bounds (ExpNeedCap wb.val) st1
      else if isReservedName wb.val then failAt wb.bounds (ExpCantUseReservedName wb.val) st1
      else POk lt st1 wb.val

export
parseDataConName : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Name
parseDataConName env st =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos == TOK_SYM_PAREN then parseOpNonNS env st0
      else case parseCapIdent env st0 of
             POk lt st1 i => POk lt st1 (UN (Basic i))
             PErr st1 sev es => PErr st1 sev es

export %inline
parseDataTypeName : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Name
parseDataTypeName = parseCapName

export
parseFixityNS : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem HidingDirective
parseFixityNS env st =
  case withBounds env st (parseNamespacedIdent env) of
    PErr st1 sev es => PErr st1 sev es
    POk lt1 st1 nsPfx =>
      let (mns, i) = nsPfx.val in
      case checkFx (knownOf i) of
        Nothing => failAt nsPfx.bounds (ExpMsg "") st1
        Just fx =>
          case expectSym SymDotParen env st1 of
            PErr st2 sev es => PErr st2 sev es
            POk lt2 st2 () =>
              case parseUnqualOpName env st2 of
                PErr st3 sev es => PErr st3 sev es
                POk lt3 st3 op =>
                  case expectSym SymParenClose env st3 of
                    PErr st4 sev es => PErr st4 sev es
                    POk lt4 st4 () =>
                      POk (stepAdd (stepAdd (stepAdd lt1 lt2) lt3) lt4) st4
                             (HideFixity fx (NS (mkNestedNamespace mns i) (UN (Basic op))))
  where
    checkFx : Maybe Known -> Maybe Fixity
    checkFx (Just Kinfixl) = Just InfixL
    checkFx (Just Kinfixr) = Just InfixR
    checkFx (Just Kinfix)  = Just Infix
    checkFx (Just Kprefix) = Just Prefix
    checkFx _              = Nothing
