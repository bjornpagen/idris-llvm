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
parseConstant : PRead -> PState rem -> IO (PRes True rem Constant)
parseConstant env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_INT then do
      v <- tapeIntIO env.tape pos
      tokenAs (BI v) env st
    else if t == TOK_DOUBLE then do
      raw <- tapeSliceIO env.tape pos
      tokenAs (Db (cast raw)) env st
    else if t == TOK_CHAR then do
      raw <- tapeSliceIO env.tape pos
      case getCharLit raw of
        Just c  => tokenAs (Ch c) env st
        Nothing => failExp ExpConstant env st
    else if t == TOK_IDENT then do
      ax <- tapeAuxIO env.tape pos
      case isConstantType (UN (Basic (tapeIdent env ax))) of
        Just WorldType => failExp ExpConstant env st
        Just c         => tokenAs (PrT c) env st
        Nothing        => failExp ExpConstant env st
    else failExp ExpConstant env st

parseDocLine : PRead -> PState rem -> IO (PRes True rem String)
parseDocLine env st =
  andThen StepSame (expectTag TOK_DOC_COMMENT ExpDoc env st) $ \lt, st, pos => do
    s <- tapeSliceIO env.tape pos
    pure (DOk lt st s)

export
parseOptDocumentation : {0 bound, rem : Nat} -> PRead ->
                        (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
                        PState rem -> IO (PRes False rem String)
parseOptDocumentation env acc le st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t /= TOK_DOC_COMMENT then pure (DOk StepSame st "")
    else
      andThen StepSame (parseSome acc le st (\_, s => parseDocLine env s)) $ \lt, st, ds =>
      pure (DOk (stepWeaken lt) st (unlines (forget ds)))

export
parseIntLit : PRead -> PState rem -> IO (PRes True rem Integer)
parseIntLit env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_INT then do
      v <- tapeIntIO env.tape pos
      tokenAs v env st
    else failExp ExpInt env st

||| Split a UTF-8 byte slice `[off .. off + len)` in `SourceBuf` by line wraps
||| (`\n`, `\r\n`, `\r`), preserving line endings. Read from its end, each line
||| goes on the front of the lines after it.
splitLinesBufIO : SourceBuf -> (off, len : Int) -> IO (List1 String)
splitLinesBufIO src off len = go [] end end 0 (if len > 0 then cast len else Z)
  where
    end : Int
    end = off + len

    -- `next` is the byte at `cur`, 0 at the slice's end: a `\r` before a
    -- `\n` ends no line, the `\n` does.
    go : List String -> (segEnd, cur : Int) -> (next : Bits8) -> (rem : Nat) -> IO (List1 String)
    go after segEnd cur _ Z = do
      first <- sliceUtf8IO src cur segEnd
      pure (first ::: after)
    go after segEnd cur next (S r) = do
      b <- byteAtIO src (cur - 1)
      if b == 10 || (b == 13 && next /= 10)
        then do
          line <- sliceUtf8IO src cur segEnd
          go (line :: after) cur (cur - 1) b r
        else go after segEnd (cur - 1) b r

export
parseStrLitLines : PRead -> PState rem -> IO (PRes True rem (List1 String))
parseStrLitLines env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_STR_RAW || t == TOK_STR_ESC then do
      off <- tapeOffIO env.tape pos
      len <- tapeLenIO env.tape pos
      ls  <- splitLinesBufIO env.tape.src off len
      tokenAs ls env st
    else failExp ExpStr env st

parseSimpleStrLit : PRead -> PState rem -> IO (PRes True rem String)
parseSimpleStrLit env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_STR_RAW then do
      s <- tapeSliceIO env.tape pos
      tokenAs s env st
    else if t == TOK_STR_ESC then do
      raw <- tapeSliceIO env.tape pos
      case unescape 0 raw of
        Just s  => tokenAs s env st
        Nothing => failExp ExpStr env st
    else failExp ExpStr env st

%inline
parseTagAux : TokTag -> Expected -> PRead -> PState rem -> IO (PRes True rem Nat)
parseTagAux tok err env st =
  andThen StepSame (expectTag tok err env st) $ \lt, st, pos => do
    ax <- tapeAuxIO env.tape pos
    pure (DOk lt st (cast ax))

export
parseStrBegin : PRead -> PState rem -> IO (PRes True rem Nat)
parseStrBegin env st = parseTagAux TOK_STR_BEGIN_SINGLE ExpStrBegin env st

export
parseMultilineBegin : PRead -> PState rem -> IO (PRes True rem Nat)
parseMultilineBegin env st = parseTagAux TOK_STR_BEGIN_MULTI ExpMultiStrBegin env st

export
parseStrEnd : PRead -> PState rem -> IO (PRes True rem ())
parseStrEnd env st = mapRes (const ()) (expectTag TOK_STR_END ExpStrEnd env st)

export
parseInterpBegin : PRead -> PState rem -> IO (PRes True rem ())
parseInterpBegin env st = mapRes (const ()) (expectTag TOK_INTERP_BEGIN ExpInterpBegin env st)

export
parseInterpEnd : PRead -> PState rem -> IO (PRes True rem ())
parseInterpEnd env st = mapRes (const ()) (expectTag TOK_INTERP_END ExpInterpEnd env st)

%inline
parseSimpleStrWith : (PRead -> PState rem -> IO (PRes True rem Nat)) ->
                     PRead -> PState rem -> IO (PRes True rem String)
parseSimpleStrWith begin env st =
  andThen StepSame (begin env st) $ \lt, st, _ =>
  andThen lt (optWith "" st (parseSimpleStrLit env)) $ \lt, st, s =>
  andThen lt (parseStrEnd env st) $ \lt, st, _ =>
  pure (DOk lt st s)

export
parseSimpleStr : PRead -> PState rem -> IO (PRes True rem String)
parseSimpleStr env st = parseSimpleStrWith parseStrBegin env st

export
parseSimpleMultiStr : PRead -> PState rem -> IO (PRes True rem String)
parseSimpleMultiStr env st = parseSimpleStrWith parseMultilineBegin env st

export
parsePostfixProj : PRead -> PState rem -> IO (PRes True rem Name)
parsePostfixProj env st =
  andThen StepSame (expectTag TOK_DOT_IDENT ExpDotIdent env st) $ \lt, st, pos => do
    ax <- tapeAuxIO env.tape pos
    pure (DOk lt st (UN (Field (tapeIdent env ax))))

%inline
parseExactKnown : TokTag -> (Known -> Expected) -> Known -> PRead -> PState rem -> IO (PRes True rem ())
parseExactKnown tok mkErr req env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == tok then do
      ax <- tapeAuxIO env.tape pos
      if tapeIdent env ax == known req then tokenAs () env st
        else failExp (mkErr req) env st
    else failExp (mkErr req) env st

export %inline
parseExactSymbol : Known -> PRead -> PState rem -> IO (PRes True rem ())
parseExactSymbol req env st = parseExactKnown TOK_SYMBOL ExpKnownSym req env st

export %inline
parseExactIdent : Known -> PRead -> PState rem -> IO (PRes True rem ())
parseExactIdent req env st = parseExactKnown TOK_IDENT ExpKnown req env st

export
parsePragma : KwPragma -> PRead -> PState rem -> IO (PRes True rem ())
parsePragma kw env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_PRAGMA then do
      ax <- tapeAuxIO env.tape pos
      if cast ax == pragmaTag kw then
        andThen StepSame (stepToken env st) $ \lt, st, _ => do
          fc <- tokFCIO env pos
          pure (DOk lt (pushPragma (MkPragmaUse kw fc) st) ())
        else failExp (ExpPragma kw) env st
    else failExp (ExpPragma kw) env st

export
parseCGDirective : PRead -> PState rem -> IO (PRes True rem ())
parseCGDirective env st = mapRes (const ()) (expectTag TOK_CG_DIRECTIVE ExpCGDir env st)

export
parseBuiltinType : PRead -> PState rem -> IO (PRes True rem BuiltinType)
parseBuiltinType env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_IDENT then do
      ax <- tapeAuxIO env.tape pos
      let i = tapeIdent env ax
      if i == known KNatural then tokenAs BuiltinNatural env st
        else if i == known KNaturalToInteger then tokenAs NaturalToInteger env st
        else if i == known KIntegerToNatural then tokenAs IntegerToNatural env st
        else failExp (ExpKnown KNatural) env st
    else failExp (ExpKnown KNatural) env st

%inline
parseTagIdent : TokTag -> Expected -> PRead -> PState rem -> IO (PRes True rem Ident)
parseTagIdent tok err env st =
  andThen StepSame (expectTag tok err env st) $ \lt, st, pos => do
    ax <- tapeAuxIO env.tape pos
    pure (DOk lt st (tapeIdent env ax))

export
parseUnqualOpName : PRead -> PState rem -> IO (PRes True rem Ident)
parseUnqualOpName env st = parseTagIdent TOK_SYMBOL ExpOp env st

export %inline
parseOperator : PRead -> PState rem -> IO (PRes True rem Name)
parseOperator env st = mapRes (\i => UN (Basic i)) (parseUnqualOpName env st)

export %inline
parseIdentPart : PRead -> PState rem -> IO (PRes True rem Ident)
parseIdentPart env st = parseTagIdent TOK_IDENT ExpIdent env st

export %inline
parseUnqualifiedName : PRead -> PState rem -> IO (PRes True rem Ident)
parseUnqualifiedName env st = parseIdentPart env st

export %inline
parseUserName : PRead -> PState rem -> IO (PRes True rem Name)
parseUserName env st = mapRes (\i => UN (Basic i)) (parseIdentPart env st)

export
parseNamespacedIdent : PRead -> PState rem -> IO (PRes True rem (Maybe Namespace, Ident))
parseNamespacedIdent env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_DOT_SEP then do
      ax <- tapeAuxIO env.tape pos
      let (ns, i) = tapeDotSep env ax
      tokenAs (Just ns, i) env st
    else if t == TOK_IDENT then do
      ax <- tapeAuxIO env.tape pos
      tokenAs (Nothing, tapeIdent env ax) env st
    else failExp ExpNamespaced env st

export
parseNamespaceId : PRead -> PState rem -> IO (PRes True rem Namespace)
parseNamespaceId env st =
  andThen StepSame (withBounds env st (parseNamespacedIdent env)) $ \lt, st, nsid =>
  let (mns, i) = nsid.val in
  case identClass i of
    Upper => pure (DOk lt st (mkNestedNamespace mns i))
    _     => failAt nsid.bounds (ExpNeedCap i) st

export
parseNamespacedSymbol : Reserved -> Reserved -> PRead ->
                        PState rem -> IO (PRes True rem (Maybe Namespace))
parseNamespacedSymbol plain dotted env st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == reservedTokTag plain then tokenAs Nothing env st
    else
      andThen StepSame (parseNamespaceId env st) $ \lt, st, ns =>
      andThen lt (expectSym dotted env st) $ \lt, st, _ =>
      pure (DOk lt st (Just ns))

export
parseModuleIdent : PRead -> PState rem -> IO (PRes True rem ModuleIdent)
parseModuleIdent env st = mapRes nsAsModuleIdent (parseNamespaceId env st)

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

||| An operator or a projection between `opening` and `)`.
parseOpNonNS : (opening : Reserved) -> PRead -> PState rem -> IO (PRes True rem Name)
parseOpNonNS opening env st =
  andThen StepSame (expectSym opening env st) $ \lt, st, _ => do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_SYMBOL || t == TOK_DOT_IDENT then do
      ax <- tapeAuxIO env.tape pos
      let nm = UN (if t == TOK_SYMBOL then Basic (tapeIdent env ax) else Field (tapeIdent env ax))
      andThen lt (stepToken env st) $ \lt, st, _ =>
        andThen lt (expectSym SymParenClose env st) $ \lt, st, _ =>
          pure (DOk lt st nm)
    else if isReservedTag t then do
      s <- tapeSliceIO env.tape pos
      loc <- tapeBoundsIO env.tape pos
      andThen lt (stepToken env st) $ \_, st, _ => failAt loc (ExpCantUseReserved s) st
    else failExp ExpOp env st

parseNameWithCapital : Bool -> PRead -> PState rem -> IO (PRes True rem Name)
parseNameWithCapital cap env st = do
  t0 <- tapeTagIO env.tape (dsPos st)
  if t0 == TOK_SYM_PAREN then parseOpNonNS SymParen env st
    else
      andThen StepSame (withBounds env st (parseNamespacedIdent env)) $ \lt, st, nsx => do
      let (mns, i) = nsx.val
      t2 <- tapeTagIO env.tape (dsPos st)
      t3 <- tapeTagIO env.tape (dsPos st + 1)
      t4 <- tapeTagIO env.tape (dsPos st + 2)
      -- `Foo.(+)` or `Foo.(.f)`; any other `.(` opens the dotted argument after the name, as in `Foo .(x)`
      if t2 == TOK_SYM_DOT_PAREN && (t3 == TOK_SYMBOL || t3 == TOK_DOT_IDENT)
           && t4 == TOK_SYM_PAREN_CLOSE && identClass i == Upper then
        andThen lt (parseOpNonNS SymDotParen env st) $ \lt, st, nm =>
        pure (DOk lt st (NS (mkNestedNamespace mns i) nm))
        else if cap && identClass i /= Upper then failAt nsx.bounds (ExpNeedCap i) st
        else if isReservedName i then failAt nsx.bounds (ExpCantUseReservedName i) st
        else pure (DOk lt st (mkNamespacedName mns (Basic i)))

export %inline
parseName : PRead -> PState rem -> IO (PRes True rem Name)
parseName env st = parseNameWithCapital False env st

export %inline
parseCapName : PRead -> PState rem -> IO (PRes True rem Name)
parseCapName env st = parseNameWithCapital True env st

parseCapIdent : PRead -> PState rem -> IO (PRes True rem Ident)
parseCapIdent env st =
  andThen StepSame (withBounds env st (parseIdentPart env)) $ \lt, st, wb =>
  if identClass wb.val /= Upper then failAt wb.bounds (ExpNeedCap wb.val) st
    else if isReservedName wb.val then failAt wb.bounds (ExpCantUseReservedName wb.val) st
    else pure (DOk lt st wb.val)

export
parseDataConName : PRead -> PState rem -> IO (PRes True rem Name)
parseDataConName env st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_SYM_PAREN then parseOpNonNS SymParen env st
    else mapRes (\i => UN (Basic i)) (parseCapIdent env st)

export %inline
parseDataTypeName : PRead -> PState rem -> IO (PRes True rem Name)
parseDataTypeName env st = parseCapName env st

export
parseFixityNS : PRead -> PState rem -> IO (PRes True rem HidingDirective)
parseFixityNS env st =
  andThen StepSame (withBounds env st (parseNamespacedIdent env)) $ \lt, st, nsPfx =>
  let (mns, i) = nsPfx.val in
  case checkFx (knownOf i) of
    Nothing => failAt nsPfx.bounds (ExpMsg "") st
    Just fx =>
      andThen lt (expectSym SymDotParen env st) $ \lt, st, _ =>
      andThen lt (parseUnqualOpName env st) $ \lt, st, op =>
      andThen lt (expectSym SymParenClose env st) $ \lt, st, _ =>
      pure (DOk lt st (HideFixity fx (NS (mkNestedNamespace mns i) (UN (Basic op)))))
  where
    checkFx : Maybe Known -> Maybe Fixity
    checkFx (Just Kinfixl) = Just InfixL
    checkFx (Just Kinfixr) = Just InfixR
    checkFx (Just Kinfix)  = Just Infix
    checkFx (Just Kprefix) = Just Prefix
    checkFx _              = Nothing
