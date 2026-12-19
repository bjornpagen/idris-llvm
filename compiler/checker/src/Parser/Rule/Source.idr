-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Direct-style Idris 2 terminal decoders over `Typecomb.Core.Cursor.TokenTape`
||| and `Typecomb.Direct`.
module Parser.Rule.Source

import public Parser.Source

import Control.WellFounded
import Core.FC
import Core.Name
import Core.WithData
import Data.List
import Data.List1
import Data.Nat
import Data.String
import Idris.Syntax
import Libraries.Text.Bounded

%default total

%hide Core.Core.(>>)
%hide Core.Core.(>>=)

------------------------------------------------------------------------------
-- Primitive Terminals (1-Byte TokTag Dispatch over Typecomb TokenTape)
------------------------------------------------------------------------------

export
parseDebugInfo : PRead -> PState rem -> IO (PRes True rem (DebugInfo, Bounds))
parseDebugInfo env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_DBG_LOC then go DebugLoc pos
    else if t == TOK_DBG_FILE then go DebugFile pos
    else if t == TOK_DBG_LINE then go DebugLine pos
    else if t == TOK_DBG_COL then go DebugCol pos
    else failExp ExpDebugInfo env st
  where
    go : DebugInfo -> Int -> IO (PRes True rem (DebugInfo, Bounds))
    go di pos =
      case !(stepToken env st) of
        DOk lt s1 _ => do
          b <- tapeBoundsAtIO env.tape pos
          pure (DOk lt s1 (di, b))
        DErr s1 sev es => pure (DErr s1 sev es)

export
parseConstant : PRead -> PState rem -> IO (PRes True rem Constant)
parseConstant env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_SMALL_INT
    then do
      ax <- tapeAuxIO env.tape pos
      let v = smallIntVal ax
      case !(stepToken env st) of
        DOk lt st1 _ => pure (DOk lt st1 (BI v))
        DErr st1 sev es => pure (DErr st1 sev es)
    else if t == TOK_BIG_INT
      then do
        ax <- tapeAuxIO env.tape pos
        let v = tapeBigInt env ax
        case !(stepToken env st) of
          DOk lt st1 _ => pure (DOk lt st1 (BI v))
          DErr st1 sev es => pure (DErr st1 sev es)
    else if t == TOK_DOUBLE
      then do
        ax <- tapeAuxIO env.tape pos
        let v = tapeDouble env ax
        case !(stepToken env st) of
          DOk lt st1 _ => pure (DOk lt st1 (Db v))
          DErr st1 sev es => pure (DErr st1 sev es)
    else if t == TOK_CHAR
      then do
        raw <- tapeSliceIO env.tape pos
        case getCharLit raw of
          Just c =>
            case !(stepToken env st) of
              DOk lt st1 _ => pure (DOk lt st1 (Ch c))
              DErr st1 sev es => pure (DErr st1 sev es)
          Nothing => failExp ExpConstant env st
    else if t == TOK_IDENT
      then do
        ax <- tapeAuxIO env.tape pos
        let i = tapeIdent env ax
        case isConstantType (UN (Basic i)) of
          Just WorldType => failExp ExpConstant env st
          Just c =>
            case !(stepToken env st) of
              DOk lt st1 _ => pure (DOk lt st1 (PrT c))
              DErr st1 sev es => pure (DErr st1 sev es)
          Nothing => failExp ExpConstant env st
    else failExp ExpConstant env st

parseDocLine : PRead -> PState rem -> IO (PRes True rem String)
parseDocLine env st =
  case !(expectTag TOK_DOC_COMMENT ExpDoc env st) of
    DOk lt st1 pos => do
      s <- tapeSliceIO env.tape pos
      pure (DOk lt st1 s)
    DErr st1 sev es => pure (DErr st1 sev es)

export
parseOptDocumentation : {0 bound, rem : Nat} -> PRead ->
                        (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
                        PState rem -> IO (PRes False rem String)
parseOptDocumentation env acc le st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t /= TOK_DOC_COMMENT then pure (DOk StepSame st "")
    else
      case !(parseSome acc le st (\_, s => parseDocLine env s)) of
        DOk sp st1 ds => pure (DOk (stepWeaken sp) st1 (unlines (forget ds)))
        DErr st1 sev es => pure (DErr st1 sev es)

export
parseIntLit : PRead -> PState rem -> IO (PRes True rem Integer)
parseIntLit env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_SMALL_INT
    then do
      ax <- tapeAuxIO env.tape pos
      let v = smallIntVal ax
      case !(stepToken env st) of
        DOk lt st1 _ => pure (DOk lt st1 v)
        DErr st1 sev es => pure (DErr st1 sev es)
    else if t == TOK_BIG_INT
      then do
        ax <- tapeAuxIO env.tape pos
        let v = tapeBigInt env ax
        case !(stepToken env st) of
          DOk lt st1 _ => pure (DOk lt st1 v)
          DErr st1 sev es => pure (DErr st1 sev es)
    else failExp ExpInt env st

||| Split a UTF-8 byte slice `[off .. off + len)` in `SourceBuf` by line wraps
||| (`\n`, `\r\n`, `\r`), preserving line endings.
splitLinesBufIO : SourceBuf -> (off, len : Int) -> IO (List1 String)
splitLinesBufIO src off len = go [<] off off (if len > 0 then cast len else Z)
  where
    emitDone : SnocList String -> String -> List1 String
    emitDone [<] last = last ::: []
    emitDone (xs :< x) last =
      case xs <>> [x] of
        [] => last ::: []
        (h :: t) => h ::: (t ++ [last])

    go : SnocList String -> (segStart, cur : Int) -> (rem : Nat) -> IO (List1 String)
    go acc segStart cur Z = do
      last <- sliceUtf8IO src segStart cur
      pure (emitDone acc last)
    go acc segStart cur (S r) = do
      b <- byteAtIO src cur
      if b == 10
        then do
          let nxt = cur + 1
          seg <- sliceUtf8IO src segStart nxt
          go (acc :< seg) nxt nxt r
        else if b == 13
          then do
            isCrLf <- if r > 0
                        then do
                          b1 <- byteAtIO src (cur + 1)
                          pure (b1 == 10)
                        else pure False
            if isCrLf
              then
                case r of
                  Z => do
                    let nxt = cur + 1
                    seg <- sliceUtf8IO src segStart nxt
                    go (acc :< seg) nxt nxt Z
                  S r' => do
                    let nxt = cur + 2
                    seg <- sliceUtf8IO src segStart nxt
                    go (acc :< seg) nxt nxt r'
              else do
                let nxt = cur + 1
                seg <- sliceUtf8IO src segStart nxt
                go (acc :< seg) nxt nxt r
        else go acc segStart (cur + 1) r

export
parseStrLitLines : PRead -> PState rem -> IO (PRes True rem (List1 String))
parseStrLitLines env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_STR_RAW || t == TOK_STR_ESC
    then do
      off <- tapeOffIO env.tape pos
      len <- tapeLenIO env.tape pos
      ls  <- splitLinesBufIO env.tape.src off len
      case !(stepToken env st) of
        DOk lt st1 _ => pure (DOk lt st1 ls)
        DErr st1 sev es => pure (DErr st1 sev es)
    else failExp ExpStr env st

parseSimpleStrLit : PRead -> PState rem -> IO (PRes True rem String)
parseSimpleStrLit env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_STR_RAW
    then do
      s <- tapeSliceIO env.tape pos
      case !(stepToken env st) of
        DOk lt st1 _ => pure (DOk lt st1 s)
        DErr st1 sev es => pure (DErr st1 sev es)
    else if t == TOK_STR_ESC
      then do
        raw <- tapeSliceIO env.tape pos
        case unescape 0 raw of
          Just s =>
            case !(stepToken env st) of
              DOk lt st1 _ => pure (DOk lt st1 s)
              DErr st1 sev es => pure (DErr st1 sev es)
          Nothing => failExp ExpStr env st
    else failExp ExpStr env st

export
parseStrBegin : PRead -> PState rem -> IO (PRes True rem Nat)
parseStrBegin env st =
  case !(expectTag TOK_STR_BEGIN_SINGLE ExpStrBegin env st) of
    DOk lt st1 pos => do
      ax <- tapeAuxIO env.tape pos
      pure (DOk lt st1 (cast ax))
    DErr st1 sev es => pure (DErr st1 sev es)

export
parseMultilineBegin : PRead -> PState rem -> IO (PRes True rem Nat)
parseMultilineBegin env st =
  case !(expectTag TOK_STR_BEGIN_MULTI ExpMultiStrBegin env st) of
    DOk lt st1 pos => do
      ax <- tapeAuxIO env.tape pos
      pure (DOk lt st1 (cast ax))
    DErr st1 sev es => pure (DErr st1 sev es)

export
parseStrEnd : PRead -> PState rem -> IO (PRes True rem ())
parseStrEnd env st =
  case !(expectTag TOK_STR_END ExpStrEnd env st) of
    DOk lt st1 _ => pure (DOk lt st1 ())
    DErr st1 sev es => pure (DErr st1 sev es)

export
parseInterpBegin : PRead -> PState rem -> IO (PRes True rem ())
parseInterpBegin env st =
  case !(expectTag TOK_INTERP_BEGIN ExpInterpBegin env st) of
    DOk lt st1 _ => pure (DOk lt st1 ())
    DErr st1 sev es => pure (DErr st1 sev es)

export
parseInterpEnd : PRead -> PState rem -> IO (PRes True rem ())
parseInterpEnd env st =
  case !(expectTag TOK_INTERP_END ExpInterpEnd env st) of
    DOk lt st1 _ => pure (DOk lt st1 ())
    DErr st1 sev es => pure (DErr st1 sev es)

export
parseSimpleStr : PRead -> PState rem -> IO (PRes True rem String)
parseSimpleStr env st =
  case !(parseStrBegin env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 _ =>
      case !(optWith "" st1 (parseSimpleStrLit env)) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk le2 st2 s =>
          case !(parseStrEnd env st2) of
            DOk lt3 st3 () => pure (DOk (stepAdd (stepAdd lt1 le2) lt3) st3 s)
            DErr st3 sev es => pure (DErr st3 sev es)

export
parseSimpleMultiStr : PRead -> PState rem -> IO (PRes True rem String)
parseSimpleMultiStr env st =
  case !(parseMultilineBegin env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 _ =>
      case !(optWith "" st1 (parseSimpleStrLit env)) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk le2 st2 s =>
          case !(parseStrEnd env st2) of
            DOk lt3 st3 () => pure (DOk (stepAdd (stepAdd lt1 le2) lt3) st3 s)
            DErr st3 sev es => pure (DErr st3 sev es)

export
parsePostfixProj : PRead -> PState rem -> IO (PRes True rem Name)
parsePostfixProj env st =
  case !(expectTag TOK_DOT_IDENT ExpDotIdent env st) of
    DOk lt st1 pos => do
      ax <- tapeAuxIO env.tape pos
      pure (DOk lt st1 (UN (Field (tapeIdent env ax))))
    DErr st1 sev es => pure (DErr st1 sev es)

export %inline
parseExactSymbol : Known -> PRead -> PState rem -> IO (PRes True rem ())
parseExactSymbol req env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_SYMBOL
    then do
      ax <- tapeAuxIO env.tape pos
      if tapeIdent env ax == known req
        then
          case !(stepToken env st) of
            DOk lt st1 _ => pure (DOk lt st1 ())
            DErr st1 sev es => pure (DErr st1 sev es)
        else failExp (ExpKnownSym req) env st
    else failExp (ExpKnownSym req) env st

export %inline
parseExactIdent : Known -> PRead -> PState rem -> IO (PRes True rem ())
parseExactIdent req env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_IDENT
    then do
      ax <- tapeAuxIO env.tape pos
      if tapeIdent env ax == known req
        then
          case !(stepToken env st) of
            DOk lt st1 _ => pure (DOk lt st1 ())
            DErr st1 sev es => pure (DErr st1 sev es)
        else failExp (ExpKnown req) env st
    else failExp (ExpKnown req) env st

export
parsePragma : KwPragma -> PRead -> PState rem -> IO (PRes True rem ())
parsePragma kw env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_PRAGMA
    then do
      ax <- tapeAuxIO env.tape pos
      if cast ax == pragmaTag kw
        then
          case !(stepToken env st) of
            DOk lt st1 _ => do
              fc <- tokFCIO env pos
              pure (DOk lt (pushPragma (MkPragmaUse kw fc) st1) ())
            DErr st1 sev es => pure (DErr st1 sev es)
        else failExp (ExpPragma kw) env st
    else failExp (ExpPragma kw) env st

export
parseCGDirective : PRead -> PState rem -> IO (PRes True rem ())
parseCGDirective env st =
  case !(expectTag TOK_CG_DIRECTIVE ExpCGDir env st) of
    DOk lt st1 _ => pure (DOk lt st1 ())
    DErr st1 sev es => pure (DErr st1 sev es)

export
parseBuiltinType : PRead -> PState rem -> IO (PRes True rem BuiltinType)
parseBuiltinType env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_IDENT
    then do
      ax <- tapeAuxIO env.tape pos
      let i = tapeIdent env ax
      if i == known KNatural then stepVal BuiltinNatural
        else if i == known KNaturalToInteger then stepVal NaturalToInteger
        else if i == known KIntegerToNatural then stepVal IntegerToNatural
        else failExp (ExpKnown KNatural) env st
    else failExp (ExpKnown KNatural) env st
  where
    stepVal : BuiltinType -> IO (PRes True rem BuiltinType)
    stepVal bt = case !(stepToken env st) of
      DOk lt s1 _ => pure (DOk lt s1 bt)
      DErr s1 sev es => pure (DErr s1 sev es)

export
parseUnqualOpName : PRead -> PState rem -> IO (PRes True rem Ident)
parseUnqualOpName env st =
  case !(expectTag TOK_SYMBOL ExpOp env st) of
    DOk lt st1 pos => do
      ax <- tapeAuxIO env.tape pos
      pure (DOk lt st1 (tapeIdent env ax))
    DErr st1 sev es => pure (DErr st1 sev es)

export %inline
parseOperator : PRead -> PState rem -> IO (PRes True rem Name)
parseOperator env st =
  case !(parseUnqualOpName env st) of
    DOk lt st1 i => pure (DOk lt st1 (UN (Basic i)))
    DErr st1 sev es => pure (DErr st1 sev es)

export %inline
parseIdentPart : PRead -> PState rem -> IO (PRes True rem Ident)
parseIdentPart env st =
  case !(expectTag TOK_IDENT ExpIdent env st) of
    DOk lt st1 pos => do
      ax <- tapeAuxIO env.tape pos
      pure (DOk lt st1 (tapeIdent env ax))
    DErr st1 sev es => pure (DErr st1 sev es)

export %inline
parseUnqualifiedName : PRead -> PState rem -> IO (PRes True rem Ident)
parseUnqualifiedName env st = parseIdentPart env st

export %inline
parseUserName : PRead -> PState rem -> IO (PRes True rem Name)
parseUserName env st =
  case !(parseIdentPart env st) of
    DOk lt st1 i => pure (DOk lt st1 (UN (Basic i)))
    DErr st1 sev es => pure (DErr st1 sev es)

export
parseHoleName : PRead -> PState rem -> IO (PRes True rem Ident)
parseHoleName env st =
  case !(expectTag TOK_HOLE ExpHole env st) of
    DOk lt st1 pos => do
      ax <- tapeAuxIO env.tape pos
      pure (DOk lt st1 (tapeIdent env ax))
    DErr st1 sev es => pure (DErr st1 sev es)

export
parseNamespacedIdent : PRead -> PState rem -> IO (PRes True rem (Maybe Namespace, Ident))
parseNamespacedIdent env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_DOT_SEP
    then do
      ax <- tapeAuxIO env.tape pos
      let (ns, i) = tapeDotSep env ax
      case !(stepToken env st) of
        DOk lt st1 _ => pure (DOk lt st1 (Just ns, i))
        DErr st1 sev es => pure (DErr st1 sev es)
    else if t == TOK_IDENT
      then do
        ax <- tapeAuxIO env.tape pos
        let i = tapeIdent env ax
        case !(stepToken env st) of
          DOk lt st1 _ => pure (DOk lt st1 (Nothing, i))
          DErr st1 sev es => pure (DErr st1 sev es)
    else failExp ExpNamespaced env st

export
parseNamespaceId : PRead -> PState rem -> IO (PRes True rem Namespace)
parseNamespaceId env st =
  case !(withBounds env st (parseNamespacedIdent env)) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt st1 nsid =>
      let (mns, i) = nsid.val in
      case identClass i of
        Upper => pure (DOk lt st1 (mkNestedNamespace mns i))
        _     => failAt nsid.bounds (ExpNeedCap i) st1

export
parseNamespacedSymbol : Reserved -> Reserved -> PRead ->
                        PState rem -> IO (PRes True rem (Maybe Namespace))
parseNamespacedSymbol plain dotted env st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == reservedTokTag plain then
    case !(stepToken env st) of
      DOk lt st1 _ => pure (DOk lt st1 Nothing)
      DErr st1 sev es => pure (DErr st1 sev es)
    else
      case !(parseNamespaceId env st) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt1 st1 ns =>
          case !(expectSym dotted env st1) of
            DOk lt2 st2 () => pure (DOk (stepAdd lt1 lt2) st2 (Just ns))
            DErr st2 sev es => pure (DErr st2 sev es)

export
parseModuleIdent : PRead -> PState rem -> IO (PRes True rem ModuleIdent)
parseModuleIdent env st =
  case !(parseNamespaceId env st) of
    DOk lt st1 ns => pure (DOk lt st1 (nsAsModuleIdent ns))
    DErr st1 sev es => pure (DErr st1 sev es)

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
parseOpNonNS : PRead -> PState rem -> IO (PRes True rem Name)
parseOpNonNS env st =
  case !(expectSym SymParen env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 () => do
      let pos = dsPos st1
      t <- tapeTagIO env.tape pos
      if t == TOK_SYMBOL
        then do
          ax <- tapeAuxIO env.tape pos
          finishOp lt1 (UN (Basic (tapeIdent env ax))) st1
        else if t == TOK_DOT_IDENT
          then do
            ax <- tapeAuxIO env.tape pos
            finishOp lt1 (UN (Field (tapeIdent env ax))) st1
        else if isReservedTag t
          then
            case reservedAt (t - tokSymBase) of
              Just r => do
                loc <- tapeBoundsIO env.tape pos
                case !(stepToken env st1) of
                  DOk _ st3 _ => failAt loc (ExpCantUseReserved r) st3
                  DErr st3 sev es => pure (DErr st3 sev es)
              Nothing => failExp ExpOp env st1
        else failExp ExpOp env st1
  where
    finishOp : {0 r1 : Nat} -> (0 _ : Step True r1 rem) -> Name -> PState r1 -> IO (PRes True rem Name)
    finishOp lt1 nm s =
      case !(stepToken env s) of
        DErr s1 sev es => pure (DErr s1 sev es)
        DOk lt2 s1 _ =>
          case !(expectSym SymParenClose env s1) of
            DOk lt3 s2 () => pure (DOk (stepAdd (stepAdd lt1 lt2) lt3) s2 nm)
            DErr s2 sev es => pure (DErr s2 sev es)

parseNameWithCapital : Bool -> PRead -> PState rem -> IO (PRes True rem Name)
parseNameWithCapital cap env st = do
  t0 <- tapeTagIO env.tape (dsPos st)
  if t0 == TOK_SYM_PAREN then parseOpNonNS env st
    else
      case !(withBounds env st (parseNamespacedIdent env)) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt1 st1 nsx => do
          let (mns, i) = nsx.val
          t2 <- tapeTagIO env.tape (dsPos st1)
          if t2 == TOK_SYM_DOT_PAREN then
            case identClass i of
              Upper =>
                let ns = mkNestedNamespace mns i in
                case !(stepToken env st1) of
                  DErr st3 sev es => pure (DErr st3 sev es)
                  DOk lt2 st3 _ =>
                    case !(alt st3 (parseOperator env) (parsePostfixProj env)) of
                      DErr st4 sev es => pure (DErr st4 sev es)
                      DOk lt3 st4 nm =>
                        case !(expectSym SymParenClose env st4) of
                          DOk lt4 st5 () =>
                            pure (DOk (stepAdd (stepAdd (stepAdd lt1 lt2) lt3) lt4) st5 (NS ns nm))
                          DErr st5 sev es => pure (DErr st5 sev es)
              _ => failAt nsx.bounds (ExpNeedCap i) st1
            else if cap && identClass i /= Upper then
              failAt nsx.bounds (ExpNeedCap i) st1
            else if isReservedName i then
              failAt nsx.bounds (ExpCantUseReservedName i) st1
            else
              pure (DOk lt1 st1 (mkNamespacedName mns (Basic i)))

export %inline
parseName : PRead -> PState rem -> IO (PRes True rem Name)
parseName env st = parseNameWithCapital False env st

export %inline
parseCapName : PRead -> PState rem -> IO (PRes True rem Name)
parseCapName env st = parseNameWithCapital True env st

parseCapIdent : PRead -> PState rem -> IO (PRes True rem Ident)
parseCapIdent env st =
  case !(withBounds env st (parseIdentPart env)) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt st1 wb =>
      if identClass wb.val /= Upper then failAt wb.bounds (ExpNeedCap wb.val) st1
      else if isReservedName wb.val then failAt wb.bounds (ExpCantUseReservedName wb.val) st1
      else pure (DOk lt st1 wb.val)

export
parseDataConName : PRead -> PState rem -> IO (PRes True rem Name)
parseDataConName env st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_SYM_PAREN then parseOpNonNS env st
    else case !(parseCapIdent env st) of
           DOk lt st1 i => pure (DOk lt st1 (UN (Basic i)))
           DErr st1 sev es => pure (DErr st1 sev es)

export %inline
parseDataTypeName : PRead -> PState rem -> IO (PRes True rem Name)
parseDataTypeName env st = parseCapName env st

export
parseFixityNS : PRead -> PState rem -> IO (PRes True rem HidingDirective)
parseFixityNS env st =
  case !(withBounds env st (parseNamespacedIdent env)) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 nsPfx =>
      let (mns, i) = nsPfx.val in
      case checkFx (knownOf i) of
        Nothing => failAt nsPfx.bounds (ExpMsg "") st1
        Just fx =>
          case !(expectSym SymDotParen env st1) of
            DErr st2 sev es => pure (DErr st2 sev es)
            DOk lt2 st2 () =>
              case !(parseUnqualOpName env st2) of
                DErr st3 sev es => pure (DErr st3 sev es)
                DOk lt3 st3 op =>
                  case !(expectSym SymParenClose env st3) of
                    DErr st4 sev es => pure (DErr st4 sev es)
                    DOk lt4 st4 () =>
                      pure (DOk (stepAdd (stepAdd (stepAdd lt1 lt2) lt3) lt4) st4
                                (HideFixity fx (NS (mkNestedNamespace mns i) (UN (Basic op)))))
  where
    checkFx : Maybe Known -> Maybe Fixity
    checkFx (Just Kinfixl) = Just InfixL
    checkFx (Just Kinfixr) = Just InfixR
    checkFx (Just Kinfix)  = Just Infix
    checkFx (Just Kprefix) = Just Prefix
    checkFx _              = Nothing
