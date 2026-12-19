-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Idris 2 source ingestion pipeline and cursor/layout adapter built directly
||| on `Typecomb.Core.Cursor`, `Typecomb.Direct`, `Typecomb.Layout`, and
||| `Parser.Lex`:
|||   unlit -> SWAR `Parser.Lex` (`TokenTape`) -> single-pass zero-copy
|||   `internBytes` (`mapTapeAuxIO`) -> direct-style `Typecomb.Direct` parse ->
|||   post-parse live `SourceSpelling` (excluding discarded `PFail` blocks).
module Parser.Source

import public Typecomb.Core.Cursor
import public Typecomb.Direct
import public Typecomb.Layout
import public Parser.Lex
import public Parser.Unlit
import public Parser.Warning
import public Parser.Lexer.Pragma
import public Parser.Lexer.Reserved

import Array
import Control.WellFounded
import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.Name.Ident
import Core.TT
import Core.WithData
import Data.Bits
import Data.Bool
import Data.Buffer
import Data.List
import public Data.List1
import Data.Nat
import Data.Nat.Order.Properties
import Data.So
import Data.String
import Idris.Syntax
import Idris.Syntax.Pragmas
import Libraries.Data.IntMap
import Libraries.Text.Bounded
import Parser.Lexer.Tables
import public Parser.Support.Escaping

%default total

------------------------------------------------------------------------------
-- Errors & Persistent Rollback Side-Log (`IdrisLog`)
------------------------------------------------------------------------------

public export
data ParsingError = Error String (Maybe Bounds)

public export
ParsingWarnings : Type
ParsingWarnings = List (Maybe Bounds, ParseWarning)

public export
data Expected
  = ExpMsg String
  | ExpEndOfInput
  | ExpSym Reserved
  | ExpKw Keyword
  | ExpKnown Known
  | ExpKnownSym Known
  | ExpPragma KwPragma
  | ExpIdent
  | ExpOp
  | ExpConstant
  | ExpInt
  | ExpStr
  | ExpStrBegin
  | ExpMultiStrBegin
  | ExpStrEnd
  | ExpInterpBegin
  | ExpInterpEnd
  | ExpDoc
  | ExpDotIdent
  | ExpHole
  | ExpNamespaced
  | ExpDebugInfo
  | ExpCGDir
  | ExpNotEndOfBlock
  | ExpInvalidIndent
  | ExpUnexpectedEOF
  | ExpCantUseReserved Reserved
  | ExpCantUseReservedName Ident
  | ExpNeedCap Ident
  | ExpMustContinue (Maybe String)

public export
record PError where
  constructor MkPError
  expected : Expected
  errLoc   : Maybe Bounds

export
renderExpected : Expected -> String
renderExpected (ExpMsg s)                 = s
renderExpected ExpEndOfInput              = "End of input"
renderExpected (ExpSym r)                 = "Expected '" ++ reservedText r ++ "'"
renderExpected (ExpKw k)                  = "Expected '" ++ keywordText k ++ "'"
renderExpected (ExpKnown k)               = "Expected " ++ spelling k
renderExpected (ExpKnownSym k)            = "Expected '" ++ spelling k ++ "'"
renderExpected (ExpPragma k)              = "Expected pragma " ++ spelling k
renderExpected ExpIdent                   = "Expected name"
renderExpected ExpOp                      = "Expected operator"
renderExpected ExpConstant                = "Expected constant"
renderExpected ExpInt                     = "Expected integer literal"
renderExpected ExpStr                     = "Expected string literal"
renderExpected ExpStrBegin                = "Expected string begin"
renderExpected ExpMultiStrBegin           = "Expected multiline string begin"
renderExpected ExpStrEnd                  = "Expected string end"
renderExpected ExpInterpBegin             = "Expected string interp begin"
renderExpected ExpInterpEnd               = "Expected string interp end"
renderExpected ExpDoc                     = "Expected documentation comment"
renderExpected ExpDotIdent                = "Expected dot+identifier"
renderExpected ExpHole                    = "Expected hole name"
renderExpected ExpNamespaced              = "Expected namespaced name"
renderExpected ExpDebugInfo               = "Expected a magic debug info directive"
renderExpected ExpCGDir                   = "Expected CG directive"
renderExpected ExpNotEndOfBlock           = "Not the end of a block entry"
renderExpected ExpInvalidIndent           = "Invalid indentation"
renderExpected ExpUnexpectedEOF           = "Unexpected end of expression"
renderExpected (ExpCantUseReserved r)     = "Can't use reserved symbol " ++ reservedText r
renderExpected (ExpCantUseReservedName i) = "Can't use reserved name " ++ i.text
renderExpected (ExpNeedCap i)             = "Expected a capitalised identifier, got: " ++ i.text
renderExpected (ExpMustContinue Nothing)  = "Unexpected end of expression"
renderExpected (ExpMustContinue (Just s)) = "Expected '" ++ s ++ "'"

export
renderPError : PError -> ParsingError
renderPError (MkPError e l) = Error (renderExpected e) l

public export
record IdrisLog where
  constructor MkIdrisLog
  warns : SnocList (Maybe Bounds, ParseWarning)
  prags : SnocList PragmaUse

public export
emptyIdrisLog : IdrisLog
emptyIdrisLog = MkIdrisLog [<] [<]

public export
PState : (0 rem : Nat) -> Type
PState rem = DirectState IdrisLog rem

public export
PRes : (0 c : Bool) -> (0 rem : Nat) -> Type -> Type
PRes c rem a = DirectRes c rem IdrisLog PError a

public export
PCheck : (0 rem : Nat) -> Type
PCheck rem = DirectCheck rem IdrisLog PError

------------------------------------------------------------------------------
-- Read-Only Parse Environment (`PRead`) & Pool/Bounds Accessors
------------------------------------------------------------------------------

||| Read-only parse environment wrapping `Typecomb.Core.Cursor.TokenTape`
||| alongside the interned identifier and numeric overflow pools.
public export
record PRead where
  constructor MkPRead
  tape        : TokenTape
  origin      : OriginDesc
  layoutCfg   : LayoutConfig PError
  identCount  : Nat
  identPool   : Vector identCount Ident
  dotSepCount : Nat
  dotSepPool  : Vector dotSepCount (Namespace, Ident)
  biCount     : Nat
  bigIntPool  : Vector biCount Integer
  dbCount     : Nat
  doublePool  : Vector dbCount Double

public export %inline
lcBounds : Bits64 -> Bits64 -> Bounds
lcBounds s e = MkBounds (unpackLine s) (unpackCol s) (unpackLine e) (unpackCol e)

public export %inline
tapeIdent : PRead -> Bits32 -> Ident
tapeIdent env idx = case choose (cast idx < env.identCount) of
  Left lt => index1 env.identPool (natToFinLt (cast idx) @{lt})
  Right _ => known KType

public export %inline
tapeDotSep : PRead -> Bits32 -> (Namespace, Ident)
tapeDotSep env idx = case choose (cast idx < env.dotSepCount) of
  Left lt => index1 env.dotSepPool (natToFinLt (cast idx) @{lt})
  Right _ => (emptyNS, known KType)

public export %inline
tapeBigInt : PRead -> Bits32 -> Integer
tapeBigInt env idx = case choose (cast idx < env.biCount) of
  Left lt => index1 env.bigIntPool (natToFinLt (cast idx) @{lt})
  Right _ => 0

public export %inline
tapeDouble : PRead -> Bits32 -> Double
tapeDouble env idx = case choose (cast idx < env.dbCount) of
  Left lt => index1 env.doublePool (natToFinLt (cast idx) @{lt})
  Right _ => 0.0

export %inline
tapeBoundsAtIO : TokenTape -> Int -> IO Bounds
tapeBoundsAtIO t pos = do
  s <- tapeStartLCIO t pos
  e <- tapeEndLCIO t pos
  pure (lcBounds s e)

export %inline
tapeBoundsIO : TokenTape -> Int -> IO (Maybe Bounds)
tapeBoundsIO t pos =
  if pos <= t.count
    then do
      b <- tapeBoundsAtIO t pos
      pure (Just b)
    else pure Nothing

export %inline
spanBoundsIO : PRead -> (startPos, endPos : Int) -> IO (Maybe Bounds)
spanBoundsIO env sPos ePos =
  if sPos < ePos then do
    s <- tapeStartLCIO env.tape sPos
    e <- tapeEndLCIO env.tape (ePos - 1)
    pure (Just (lcBounds s e))
  else pure Nothing

export %inline
spanWithBoundsIO : PRead -> (startPos, endPos : Int) -> a -> IO (WithBounds a)
spanWithBoundsIO env sPos ePos v =
  if sPos < ePos then do
    s <- tapeStartLCIO env.tape sPos
    e <- tapeEndLCIO env.tape (ePos - 1)
    pure (Relevant v (lcBounds s e))
  else pure (Irrelevant v)

export %inline
spanFCIO : PRead -> (startPos, endPos : Int) -> IO FC
spanFCIO env sPos ePos =
  if sPos < ePos then do
    s <- tapeStartLCIO env.tape sPos
    e <- tapeEndLCIO env.tape (ePos - 1)
    pure (MkFC env.origin (unpackPos s) (unpackPos e))
  else pure EmptyFC

export %inline
tokFCIO : PRead -> Int -> IO FC
tokFCIO env pos = do
  s <- tapeStartLCIO env.tape pos
  e <- tapeEndLCIO env.tape pos
  pure (MkFC env.origin (unpackPos s) (unpackPos e))

------------------------------------------------------------------------------
-- Thin Combinator Adapters over `Typecomb.Direct` & `Typecomb.Layout`
------------------------------------------------------------------------------

export %inline
commitSt : PState rem -> PState rem
commitSt = dsCommit

export %inline
pushPragma : PragmaUse -> PState rem -> PState rem
pushPragma u = dsUpdateLog (\l => { prags $= (:< u) } l)

export %inline
pushWarn : Maybe Bounds -> ParseWarning -> PState rem -> PState rem
pushWarn mb w = dsUpdateLog (\l => { warns $= (:< (mb, w)) } l)

export %inline
failExp : {0 r, rem : Nat} -> Expected -> PRead -> PState r -> IO (PRes c rem a)
failExp e env st = do
  loc <- tapeBoundsIO env.tape (dsPos st)
  pure (DErr st Recoverable (MkPError e loc ::: []))

export %inline
failAt : {0 r, rem : Nat} -> Maybe Bounds -> Expected -> PState r -> IO (PRes c rem a)
failAt loc e st = pure (DErr st Recoverable (MkPError e loc ::: []))

export %inline
fatalExp : {0 r, rem : Nat} -> Expected -> PRead -> PState r -> IO (PRes c rem a)
fatalExp e env st = do
  loc <- tapeBoundsIO env.tape (dsPos st)
  pure (DErr st Fatal (MkPError e loc ::: []))

export %inline
fatalAt : {0 r, rem : Nat} -> Maybe Bounds -> Expected -> PRead -> PState r -> IO (PRes c rem a)
fatalAt (Just b) e _   st = pure (DErr st Fatal (MkPError e (Just b) ::: []))
fatalAt Nothing  e env st = fatalExp e env st

export %inline
failMsg : {0 r, rem : Nat} -> String -> PRead -> PState r -> IO (PRes c rem a)
failMsg s env st = failExp (ExpMsg s) env st

export %inline
fatalMsg : {0 r, rem : Nat} -> String -> PRead -> PState r -> IO (PRes c rem a)
fatalMsg s env st = fatalExp (ExpMsg s) env st

export %inline
failLocMsg : {0 r, rem : Nat} -> Maybe Bounds -> String -> PRead -> PState r -> IO (PRes c rem a)
failLocMsg (Just b) s _   st = failAt (Just b) (ExpMsg s) st
failLocMsg Nothing  s env st = failExp (ExpMsg s) env st

export %inline
fatalLocMsg : {0 r, rem : Nat} -> Maybe Bounds -> String -> PRead -> PState r -> IO (PRes c rem a)
fatalLocMsg loc s env st = fatalAt loc (ExpMsg s) env st

export %inline
mustWorkIO : IO (PRes c rem a) -> IO (PRes c rem a)
mustWorkIO act = do
  r <- act
  pure (mustWorkRes r)

export %inline
tryIO : IO (PRes c rem a) -> IO (PRes c rem a)
tryIO act = do
  r <- act
  pure (tryRes r)

eofErr : PError
eofErr = MkPError ExpEndOfInput Nothing

export %inline
stepToken : PRead -> PState rem -> IO (PRes True rem Int)
stepToken _ st = pure (stepTok eofErr st)

export %inline
stepTokenWithBounds : PRead -> PState rem -> IO (PRes True rem (WithBounds Int))
stepTokenWithBounds env st =
  case stepTok eofErr st of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt st1 pos => do
      b <- tapeBoundsAtIO env.tape pos
      pure (DOk lt st1 (Relevant pos b))

export %inline
finishBounds : {0 c : Bool} -> PRead -> (sPos : Int) -> PRes c rem a -> IO (PRes c rem (WithBounds a))
finishBounds env sPos (DOk sp st1 v) = do
  wb <- spanWithBoundsIO env sPos (dsPos st1) v
  pure (DOk sp st1 wb)
finishBounds _ _ (DErr st1 sev es) = pure (DErr st1 sev es)

export %inline
finishFC : {0 c : Bool} -> PRead -> (sPos : Int) -> PRes c rem a -> IO (PRes c rem (WithFC a))
finishFC env sPos (DOk sp st1 v) = do
  fc <- spanFCIO env sPos (dsPos st1)
  pure (DOk sp st1 (MkFCVal fc v))
finishFC _ _ (DErr st1 sev es) = pure (DErr st1 sev es)

export %inline
expectTag : TokTag -> Expected -> PRead -> PState rem -> IO (PRes True rem Int)
expectTag want err env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == want
    then pure (stepTok eofErr st)
    else failExp err env st

export %inline
expectSym : Reserved -> PRead -> PState rem -> IO (PRes True rem ())
expectSym r env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == reservedTokTag r
    then pure $ case stepTok eofErr st of
           DOk step st' _ => DOk step st' ()
           DErr st' sev es => DErr st' sev es
    else failExp (ExpSym r) env st

export %inline
expectKw : Keyword -> PRead -> PState rem -> IO (PRes True rem ())
expectKw k env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == keywordTokTag k
    then pure $ case stepTok eofErr st of
           DOk step st' _ => DOk step st' ()
           DErr st' sev es => DErr st' sev es
    else failExp (ExpKw k) env st

export %inline
alt0 : {0 c1, c2 : Bool} ->
       PState rem ->
       (PState rem -> IO (PRes c1 rem a)) ->
       (PState rem -> IO (PRes c2 rem a)) ->
       IO (PRes (c1 && c2) rem a)
alt0 st f g = alt0IO st f g

export %inline
alt : PState rem ->
      (PState rem -> IO (PRes True rem a)) ->
      (PState rem -> IO (PRes True rem a)) ->
      IO (PRes True rem a)
alt st f g = altIO st f g

export %inline
optWith : a -> PState rem -> (PState rem -> IO (PRes True rem a)) -> IO (PRes False rem a)
optWith d st f = optWithIO d st f

export %inline
optMaybe : PState rem -> (PState rem -> IO (PRes True rem a)) -> IO (PRes False rem (Maybe a))
optMaybe st f = optMaybeIO st f

export %inline
altEither : PState rem ->
            (PState rem -> IO (PRes True rem a)) ->
            (PState rem -> IO (PRes True rem b)) ->
            IO (PRes True rem (Either a b))
altEither st f g = altEitherIO st f g

export %inline
withBounds0 : {0 c : Bool} -> PRead -> PState rem ->
              (PState rem -> IO (PRes c rem a)) -> IO (PRes c rem (WithBounds a))
withBounds0 env st f =
  let sPos = dsPos st in
  case !(f st) of
    DOk sp st1 v => do
      wb <- spanWithBoundsIO env sPos (dsPos st1) v
      pure (DOk sp st1 wb)
    DErr st1 sev es => pure (DErr st1 sev es)

export %inline
withBounds : PRead -> PState rem ->
             (PState rem -> IO (PRes True rem a)) -> IO (PRes True rem (WithBounds a))
withBounds env st f = withBounds0 {c = True} env st f

export %inline
withFC0 : {0 c : Bool} -> PRead -> PState rem ->
          (PState rem -> IO (PRes c rem a)) -> IO (PRes c rem (WithFC a))
withFC0 env st f =
  let sPos = dsPos st in
  case !(f st) of
    DOk sp st1 v => do
      fc <- spanFCIO env sPos (dsPos st1)
      pure (DOk sp st1 (MkFCVal fc v))
    DErr st1 sev es => pure (DErr st1 sev es)

export %inline
withFC : PRead -> PState rem ->
         (PState rem -> IO (PRes True rem a)) -> IO (PRes True rem (WithFC a))
withFC env st f = withFC0 {c = True} env st f

export %inline
withWarn0 : {0 c : Bool} -> ParseWarning -> PRead -> PState rem ->
            (PState rem -> IO (PRes c rem a)) -> IO (PRes c rem a)
withWarn0 warn env st f =
  let sPos = dsPos st in
  case !(f st) of
    DOk sp st1 v => do
      mb <- spanBoundsIO env sPos (dsPos st1)
      pure (DOk sp (pushWarn mb warn st1) v)
    DErr st1 sev es => pure (DErr st1 sev es)

export %inline
withWarn : ParseWarning -> PRead -> PState rem ->
           (PState rem -> IO (PRes True rem a)) -> IO (PRes True rem a)
withWarn w env st f = withWarn0 {c = True} w env st f

export %inline
mustWorkBecause0 : {0 c : Bool} -> Maybe Bounds -> String -> PRead ->
                   PState rem -> (PState rem -> IO (PRes c rem a)) -> IO (PRes c rem a)
mustWorkBecause0 {c} loc msg env st f =
  rewrite sym (andSameNeutral c) in
  alt0 st f (fatalLocMsg loc msg env)

export %inline
mustWorkBecause : Maybe Bounds -> String -> PRead ->
                  PState rem -> (PState rem -> IO (PRes True rem a)) -> IO (PRes True rem a)
mustWorkBecause loc msg env st f = mustWorkBecause0 {c = True} loc msg env st f

export %inline
mustFailBecause : String -> PRead -> PState rem ->
                  (PState rem -> IO (PRes True rem a)) -> IO (PRes False rem ())
mustFailBecause msg env st f =
  alt0 {c1 = False} {c2 = False} st
    (\s => case !(withBounds env s f) of
             DOk _ s' wb =>
               case wb.bounds of
                 Just b  => pure (DErr s' Fatal (MkPError (ExpMsg msg) (Just b) ::: []))
                 Nothing => do
                   mb <- tapeBoundsIO env.tape (dsPos s')
                   pure (DErr s' Fatal (MkPError (ExpMsg msg) mb ::: []))
             DErr s' sev es => pure (DErr s' sev es))
    (\s => pure (DOk StepSame s ()))

export %inline
parseMany : {0 bound, rem : Nat} ->
            (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
            PState rem ->
            ({0 r : Nat} -> (0 leStep : LTE r rem) -> PState r -> IO (PRes True r a)) ->
            IO (PRes False rem (List a))
parseMany acc le st item = manyIO acc le st item

export %inline
parseManyWhile : {0 bound, rem : Nat} ->
                 (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
                 PState rem ->
                 (canStart : Int -> IO Bool) ->
                 ({0 r : Nat} -> (0 leStep : LTE r rem) -> PState r -> IO (PRes True r a)) ->
                 IO (PRes False rem (List a))
parseManyWhile acc le st canStart item = manyWhileIO acc le st canStart item

export %inline
parseSome : {0 bound, rem : Nat} ->
            (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
            PState rem ->
            ({0 r : Nat} -> (0 leStep : LTE r rem) -> PState r -> IO (PRes True r a)) ->
            IO (PRes True rem (List1 a))
parseSome acc le st item = someIO acc le st item

export %inline
parseSepBy1 : {0 bound, rem : Nat} ->
              (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
              PState rem ->
              ({0 r : Nat} -> PState r -> IO (PRes True r s)) ->
              ({0 r : Nat} -> (0 leStep : LTE r rem) -> PState r -> IO (PRes True r a)) ->
              IO (PRes True rem (List1 a))
parseSepBy1 acc le st sep item = sepBy1IO acc le st sep item

export %inline
parseSepBy : {0 bound, rem : Nat} ->
             (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
             PState rem ->
             ({0 r : Nat} -> PState r -> IO (PRes True r s)) ->
             ({0 r : Nat} -> (0 leStep : LTE r rem) -> PState r -> IO (PRes True r a)) ->
             IO (PRes False rem (List a))
parseSepBy acc le st sep item = sepByIO acc le st sep item

------------------------------------------------------------------------------
-- Idris 2 Layout Configuration over `Typecomb.Layout`
------------------------------------------------------------------------------

public export %inline
isTerminatorTag : TokTag -> Bool
isTerminatorTag t =
     t == TOK_END_INPUT
  || t == TOK_SYM_COMMA
  || t == TOK_SYM_BRACKET_CLOSE
  || t == TOK_SYM_SEMICOLON
  || t == TOK_SYM_BRACE_CLOSE
  || t == TOK_SYM_PAREN_CLOSE
  || t == TOK_SYM_BAR
  || t == TOK_SYM_STAR_STAR
  || t == TOK_KW_IN
  || t == TOK_KW_THEN
  || t == TOK_KW_ELSE
  || t == TOK_KW_WHERE
  || t == TOK_INTERP_END

mkIdrisLayoutCfg : TokenTape -> LayoutConfig PError
mkIdrisLayoutCfg tape = MkLayoutConfig
  { lBraceTag       = TOK_SYM_BRACE
  , rBraceTag       = TOK_SYM_BRACE_CLOSE
  , semiTag         = TOK_SYM_SEMICOLON
  , isTermTag       = isTerminatorTag
  , errEof          = MkPError ExpEndOfInput Nothing
  , errExpectedEoi  = \pos => do loc <- tapeBoundsIO tape pos; pure (MkPError (ExpMsg "Expected end of input") loc)
  , errEndOfBlock   = \pos => do loc <- tapeBoundsIO tape pos; pure (MkPError (ExpMsg "End of block") loc)
  , errInvalidInd   = \pos => do loc <- tapeBoundsIO tape pos; pure (MkPError ExpInvalidIndent loc)
  , errNotEndBlock  = \pos => do loc <- tapeBoundsIO tape pos; pure (MkPError ExpNotEndOfBlock loc)
  , errExpectRBrace = \pos => do loc <- tapeBoundsIO tape pos; pure (MkPError (ExpSym SymBraceClose) loc)
  , errNeedNonEmpty = \pos => do loc <- tapeBoundsIO tape pos; pure (MkPError (ExpMsg "Expected an indented non-empty block") loc)
  }

export %inline
idrisLayoutCfg : PRead -> LayoutConfig PError
idrisLayoutCfg env = env.layoutCfg

export %inline
canContinue : Int -> PRead -> Int -> IO Bool
canContinue indent env pos = do
  t <- tapeTagIO env.tape pos
  if t == TOK_END_INPUT || t == TOK_KW_WHERE
    then pure False
    else do
      col <- tapeStartColIO env.tape pos
      pure (col > indent)

export %inline
isAtEnd : Int -> PRead -> Int -> IO Bool
isAtEnd indent env pos = do
  t <- tapeTagIO env.tape pos
  if isTerminatorTag t
    then pure True
    else do
      col <- tapeStartColIO env.tape pos
      pure (col <= indent)

export %inline
isAtEndIndent : Int -> PRead -> Int -> IO Bool
isAtEndIndent indent env pos = isAtEndIndentIO indent env.tape pos

export %inline
checkEOI : PRead -> PState rem -> IO (PCheck rem)
checkEOI env st = checkEOIIO env.layoutCfg env.tape st

export %inline
checkContinue : Int -> PRead -> PState rem -> IO (PCheck rem)
checkContinue indent env st = do
  let pos = dsPos st
  ok <- canContinue indent env pos
  if ok then pure (DCOk st)
    else do
      loc <- tapeBoundsIO env.tape pos
      pure (DCErr st Recoverable (MkPError ExpUnexpectedEOF loc ::: []))

export
mustContinue : Int -> Maybe String -> PRead -> PState rem -> IO (PCheck rem)
mustContinue indent mreq env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_END_INPUT
    then do
      loc <- tapeBoundsIO env.tape pos
      pure (DCErr st Fatal (MkPError (ExpMustContinue mreq) loc ::: []))
    else if t == TOK_KW_WHERE
      then do
        -- Match exact error location on token after `where`!
        loc <- tapeBoundsIO env.tape (pos + 1)
        pure (DCErr st Fatal (MkPError (ExpMustContinue mreq) loc ::: []))
      else do
        col <- tapeStartColIO env.tape pos
        if col <= indent
          then do
            loc <- tapeBoundsIO env.tape pos
            pure (DCErr st Fatal (MkPError (ExpMustContinue mreq) loc ::: []))
          else pure (DCOk st)

export %inline
checkAtEnd : Int -> PRead -> PState rem -> IO (PCheck rem)
checkAtEnd indent env st = checkAtEndIO env.layoutCfg indent env.tape st

export %inline
checkAtEndIndent : Int -> PRead -> PState rem -> IO (PCheck rem)
checkAtEndIndent indent env st = checkAtEndIndentIO env.layoutCfg indent env.tape st

export %inline
parseBlockEntries : {0 bound, rem : Nat} -> ValidIndent -> PRead ->
                    (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
                    PState rem ->
                    ({0 r : Nat} -> IndentInfo -> (0 leStep : LTE r rem) -> PState r -> IO (PRes True r a)) ->
                    IO (PRes False rem (List a))
parseBlockEntries v env acc le st item = parseBlockEntriesIO env.layoutCfg v env.tape acc le st item

export %inline
parseBlock : {0 bound, rem : Nat} -> PRead ->
             (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
             PState rem ->
             ({0 r : Nat} -> IndentInfo -> (0 leStep : LTE r rem) -> PState r -> IO (PRes True r a)) ->
             IO (PRes False rem (List a))
parseBlock env acc le st item = parseBlockIO env.layoutCfg env.tape acc le st item

export %inline
parseBlockAfter : {0 bound, rem : Nat} -> Int -> PRead ->
                  (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
                  PState rem ->
                  ({0 r : Nat} -> IndentInfo -> (0 leStep : LTE r rem) -> PState r -> IO (PRes True r a)) ->
                  IO (PRes False rem (List a))
parseBlockAfter mincol env acc le st item = parseBlockAfterIO env.layoutCfg mincol env.tape acc le st item

export %inline
parseNonEmptyBlock : {0 bound, rem : Nat} -> PRead ->
                     (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
                     PState rem ->
                     ({0 r : Nat} -> IndentInfo -> (0 leStep : LTE r rem) -> PState r -> IO (PRes True r a)) ->
                     IO (PRes True rem (List1 a))
parseNonEmptyBlock env acc le st item = parseNonEmptyBlockIO env.layoutCfg env.tape acc le st item

export %inline
parseNonEmptyBlockAfter : {0 bound, rem : Nat} -> Int -> PRead ->
                          (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
                          PState rem ->
                          ({0 r : Nat} -> IndentInfo -> (0 leStep : LTE r rem) -> PState r -> IO (PRes True r a)) ->
                          IO (PRes True rem (List1 a))
parseNonEmptyBlockAfter mincol env acc le st item = parseNonEmptyBlockAfterIO env.layoutCfg mincol env.tape acc le st item

export %inline
parseBlockWithOptHeaderAfter :
    {0 bound, rem : Nat} -> Int -> PRead ->
    (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
    PState rem ->
    ({0 r : Nat} -> IndentInfo -> (0 leStep : LTE r rem) -> PState r -> IO (PRes True r hd)) ->
    ({0 r : Nat} -> IndentInfo -> (0 leStep : LTE r rem) -> PState r -> IO (PRes True r a)) ->
    IO (PRes False rem (Maybe hd, List a))
parseBlockWithOptHeaderAfter mincol env acc le st hd item = parseBlockWithOptHeaderAfterIO env.layoutCfg mincol env.tape acc le st hd item

------------------------------------------------------------------------------
-- Error Conversion Helpers (formerly Parser.Support)
------------------------------------------------------------------------------

export
fromLitError : OriginDesc -> LiterateError -> Error
fromLitError origin (MkLitErr l c _) = LitFail (MkFC origin (l, c) (l, c + 1))

export
fromLexError : OriginDesc -> StopReason -> Error
fromLexError origin (ComposeNotClosing begin end)
    = LexFail (MkFC origin begin end) "Bracket is not properly closed."
fromLexError origin (NoRuleApply l c)
    = LexFail (MkFC origin (l, c) (l, c + 1)) "Can't recognise token."

export
fromParsingErrors : OriginDesc -> List1 ParsingError -> Error
fromParsingErrors origin = ParseFail . map fromError
  where
    fromError : ParsingError -> (FC, String)
    fromError (Error msg Nothing)
        = (MkFC origin (0, 0) (0, 0), msg ++ ".")
    fromError (Error msg (Just t))
        = let start = startBounds t; end = endBounds t
              fc = if start == end
                     then MkFC origin start (mapSnd (+1) start)
                     else MkFC origin start end
          in (fc, msg ++ ".")

export
getCharLit : String -> Maybe Char
getCharLit str
   = case strUncons (unescapeString 0 str) of
       Just (c, rest) => if rest == "" then Just c else Nothing
       Nothing => Just '\0000'

------------------------------------------------------------------------------
-- Fast 1-Byte Scan for Refused Pragmas & Zero-Copy Interning (`mapTapeAuxIO`)
------------------------------------------------------------------------------

data ScanFuel : Type where
  SFZ0 : ScanFuel
  SFS0 : ScanFuel -> ScanFuel

mkScFuel : Nat -> ScanFuel
mkScFuel Z = SFZ0
mkScFuel (S k) = SFS0 (mkScFuel k)

scFuel256 : ScanFuel
scFuel256 = mkScFuel 256

mkScRamp : Nat -> ScanFuel -> List ScanFuel
mkScRamp Z _ = []
mkScRamp (S k) f = f :: mkScRamp k (SFS0 f)

scRamp22 : List ScanFuel
scRamp22 = mkScRamp 22 SFZ0

record InternAcc where
  constructor MkInternAcc
  iIdx    : Int
  idents  : Idents
  dirty   : Bool
  hasFail : Bool
  idCount : Int
  idList  : SnocList Ident
  dsCount : Int
  dsList  : SnocList (Namespace, Ident)

internSegIO : SourceBuf -> (off, len : Int) -> Idents -> Bool -> IO (Ident, Idents, Bool)
internSegIO src off len tbl dirty = do
  (i, mt) <- internBytes (sourceBuffer src) off len tbl
  case mt of
    Nothing => pure (i, tbl, dirty)
    Just t' => pure (i, t', True)

internDotSepIO : SourceBuf -> (off, len : Int) -> Idents -> Bool ->
                 IO ((Namespace, Ident), Idents, Bool)
internDotSepIO src off len tbl0 dirty0 = go [<] off off (cast (if len > 0 then len else 0)) tbl0 dirty0
  where
    go : SnocList Ident -> (segStart, cur : Int) -> (rem : Nat) -> Idents -> Bool ->
         IO ((Namespace, Ident), Idents, Bool)
    go segs segStart cur Z tbl dirty = do
      (lastId, tbl', dirty') <- internSegIO src segStart (cur - segStart) tbl dirty
      pure ((nsOf (segs <>> []), lastId), tbl', dirty')
    go segs segStart cur (S r) tbl dirty = do
      b <- byteAtIO src cur
      if b == 46
        then do
          (segId, tbl', dirty') <- internSegIO src segStart (cur - segStart) tbl dirty
          go (segs :< segId) (cur + 1) (cur + 1) r tbl' dirty'
        else go segs segStart (cur + 1) r tbl dirty

-- Single fused pass over freshly-lexed `TokenTape`: checks refused pragmas,
-- records `TOK_KW_FAILING`, and interns identifiers/dot-seps in place into
-- `tape.aux` (zero `IORef`, zero closure per token, zero extra buffer copy).
internTapeIO : OriginDesc -> RawIdrisTape -> Idents ->
               IO (Either Error (PRead, Idents, Bool, Bool))
internTapeIO origin raw tbl0 = do
  res <- go scRamp22 (MkInternAcc 0 tbl0 False False 0 [<] 0 [<])
  case res of
    Left err => pure (Left err)
    Right acc =>
      let idList = acc.idList <>> []
          dsList = acc.dsList <>> []
          env = MkPRead raw.tape origin (mkIdrisLayoutCfg raw.tape)
                        (length idList) (fromList idList)
                        (length dsList) (fromList dsList)
                        raw.biCount raw.bigIntPool raw.dbCount raw.doublePool
      in pure (Right (env, acc.idents, acc.dirty, acc.hasFail))
  where
    tape : TokenTape
    tape = raw.tape

    cnt : Int
    cnt = tape.count

    leaf : ScanFuel -> InternAcc -> IO (Either (Either Error InternAcc) InternAcc)
    leaf SFZ0 acc = pure (Right acc)
    leaf (SFS0 k) acc@(MkInternAcc i tbl dirty hf idCnt idLs dsCnt dsLs) =
      if i >= cnt then pure (Left (Right acc))
      else do
        tag <- tapeTagIO tape i
        if tag == TOK_IDENT || tag == TOK_HOLE || tag == TOK_DOT_IDENT || tag == TOK_SYMBOL
          then do
            off  <- tapeOffIO tape i
            blen <- tapeLenIO tape i
            (ident, tbl', dirty') <- internSegIO tape.src off blen tbl dirty
            setBits32 tape.aux (prim__shl_Int i 2) (cast idCnt)
            leaf k (MkInternAcc (i + 1) tbl' dirty' hf (idCnt + 1) (idLs :< ident) dsCnt dsLs)
          else if tag == TOK_DOT_SEP
            then do
              off  <- tapeOffIO tape i
              blen <- tapeLenIO tape i
              (pair, tbl', dirty') <- internDotSepIO tape.src off blen tbl dirty
              setBits32 tape.aux (prim__shl_Int i 2) (cast dsCnt)
              leaf k (MkInternAcc (i + 1) tbl' dirty' hf idCnt idLs (dsCnt + 1) (dsLs :< pair))
          else if tag == TOK_PRAGMA
            then do
              ax <- tapeAuxIO tape i
              case pragmaAt (cast ax) of
                Just kw =>
                  case refusedPragma kw of
                    Just why => do
                      b <- tapeBoundsAtIO tape i
                      pure (Left (Left (Unsupported (MkFC origin (startBounds b) (endBounds b)) (RefusedPragma kw why))))
                    Nothing => leaf k (MkInternAcc (i + 1) tbl dirty hf idCnt idLs dsCnt dsLs)
                Nothing => leaf k (MkInternAcc (i + 1) tbl dirty hf idCnt idLs dsCnt dsLs)
          else if tag == TOK_KW_FAILING
            then leaf k (MkInternAcc (i + 1) tbl dirty True idCnt idLs dsCnt dsLs)
          else leaf k (MkInternAcc (i + 1) tbl dirty hf idCnt idLs dsCnt dsLs)

    bin : ScanFuel -> InternAcc -> IO (Either (Either Error InternAcc) InternAcc)
    bin SFZ0 acc = leaf scFuel256 acc
    bin (SFS0 k) acc =
      case !(bin k acc) of
        Left done => pure (Left done)
        Right a1  => bin k a1

    go : List ScanFuel -> InternAcc -> IO (Either Error InternAcc)
    go [] acc = pure (Right acc)
    go (f :: fs) acc =
      case !(bin f acc) of
        Left done => pure done
        Right a1  => go fs a1

------------------------------------------------------------------------------
-- Post-Parse Live `SourceSpelling` (Excludes Discarded `PFail` Blocks)
------------------------------------------------------------------------------

record FailSpan where
  constructor MkFailSpan
  startLC : Bits64
  endLC   : Bits64

fcSpan : FC -> Maybe FailSpan
fcSpan (MkFC _ (sl, sc) (el, ec))        = Just (MkFailSpan (packLC sl sc) (packLC el ec))
fcSpan (MkVirtualFC _ (sl, sc) (el, ec)) = Just (MkFailSpan (packLC sl sc) (packLC el ec))
fcSpan EmptyFC                           = Nothing

spanContains : Bits64 -> Bits64 -> FailSpan -> Bool
spanContains ts te sp = ts >= sp.startLC && te <= sp.endLC

dropPassed : Bits64 -> List FailSpan -> List FailSpan
dropPassed _ [] = []
dropPassed ts rest@(sp :: xs) =
  if ts >= sp.endLC then dropPassed ts xs else rest

mergeSpans : List FailSpan -> List FailSpan
mergeSpans [] = []
mergeSpans (x :: xs) = go x xs
  where
    go : FailSpan -> List FailSpan -> List FailSpan
    go cur [] = [cur]
    go cur (y :: ys) =
      if y.startLC <= cur.endLC
        then go (MkFailSpan cur.startLC (max cur.endLC y.endLC)) ys
        else cur :: go y ys

normalizeSpans : List FailSpan -> List FailSpan
normalizeSpans []  = []
normalizeSpans [x] = [x]
normalizeSpans xs  = mergeSpans (sortBy (\a, b => compare a.startLC b.startLC) xs)

pragmaInSpans : List FailSpan -> PragmaUse -> Bool
pragmaInSpans [] _ = False
pragmaInSpans sps u = case fcSpan u.loc of
  Nothing => False
  Just p  => any (spanContains p.startLC p.endLC) sps

mutual
  failDecls : List PDecl -> SnocList FailSpan -> SnocList FailSpan
  failDecls [] acc = acc
  failDecls (MkFCVal fc d :: ds) acc = failDecls ds (failDecl fc d acc)

  failMaybeDecls : Maybe (List PDecl) -> SnocList FailSpan -> SnocList FailSpan
  failMaybeDecls Nothing   acc = acc
  failMaybeDecls (Just ds) acc = failDecls ds acc

  failDecl : FC -> PDeclNoFC -> SnocList FailSpan -> SnocList FailSpan
  failDecl fc (PFail _ _) acc = case fcSpan fc of
    Just sp => acc :< sp
    Nothing => acc
  failDecl _ (PClaim (MkPClaim _ _ opts (MkFCVal _ (MkPTy _ _ ty)))) acc =
    failTerm ty (failFnOpts opts acc)
  failDecl _ (PDef cls) acc = failClauses cls acc
  failDecl _ (PData _ _ _ (MkPData _ _ mty _ cons)) acc =
    failTyDecls cons (failMaybeTerm mty acc)
  failDecl _ (PData _ _ _ (MkPLater _ _ ty)) acc = failTerm ty acc
  failDecl _ (PParameters (Left pbs) ds) acc =
    failDecls ds (failPlainBinders1 pbs acc)
  failDecl _ (PParameters (Right bs) ds) acc =
    failDecls ds (failBinders1 bs acc)
  failDecl _ (PUsing us ds) acc = failDecls ds (failNamedTerms us acc)
  failDecl _ (PInterface _ cs _ _ ps _ _ ds) acc =
    failDecls ds (failMultiBinders ps (failNamedTerms cs acc))
  failDecl _ (PImplementation _ opts _ is cs _ ts _ _ mds) acc =
    failMaybeDecls mds (failTerms ts (failNamedTerms cs (failImplicits is (failFnOpts opts acc))))
  failDecl _ (PRecord _ _ _ (MkPRecord _ ps _ _ fs)) acc =
    failFields fs (failBinders ps acc)
  failDecl _ (PRecord _ _ _ (MkPRecordLater _ ps)) acc = failBinders ps acc
  failDecl _ (PMutual ds) acc = failDecls ds acc
  failDecl _ (PFixity _) acc = acc
  failDecl _ (PNamespace _ ds) acc = failDecls ds acc
  failDecl _ (PTransform _ a b) acc = failTerm b (failTerm a acc)
  failDecl _ (PDirective _) acc = acc
  failDecl _ (PBuiltin _ _) acc = acc

  failClauses : List PClause -> SnocList FailSpan -> SnocList FailSpan
  failClauses [] acc = acc
  failClauses (MkPatClause _ lhs rhs wh :: cs) acc =
    failClauses cs (failDecls wh (failTerm rhs (failTerm lhs acc)))
  failClauses (MkWithClause _ lhs wps _ sub :: cs) acc =
    failClauses cs (failClauses sub (failWithProbs1 wps (failTerm lhs acc)))
  failClauses (MkImpossible _ lhs :: cs) acc =
    failClauses cs (failTerm lhs acc)

  failWithProbs1 : List1 PWithProblem -> SnocList FailSpan -> SnocList FailSpan
  failWithProbs1 (MkPWithProblem _ t _ ::: ws) acc = failWithProbs ws (failTerm t acc)

  failWithProbs : List PWithProblem -> SnocList FailSpan -> SnocList FailSpan
  failWithProbs [] acc = acc
  failWithProbs (MkPWithProblem _ t _ :: ws) acc = failWithProbs ws (failTerm t acc)

  failPiInfo : PiInfo PTerm -> SnocList FailSpan -> SnocList FailSpan
  failPiInfo (DefImplicit t) acc = failTerm t acc
  failPiInfo _               acc = acc

  failBinder : PBinder -> SnocList FailSpan -> SnocList FailSpan
  failBinder (MkPBinder info (MkBasicMultiBinder _ _ ty)) acc = failTerm ty (failPiInfo info acc)

  failBinders : List PBinder -> SnocList FailSpan -> SnocList FailSpan
  failBinders [] acc = acc
  failBinders (b :: bs) acc = failBinders bs (failBinder b acc)

  failBinders1 : List1 PBinder -> SnocList FailSpan -> SnocList FailSpan
  failBinders1 (b ::: bs) acc = failBinders bs (failBinder b acc)

  failPlainBinders : List PlainBinder -> SnocList FailSpan -> SnocList FailSpan
  failPlainBinders [] acc = acc
  failPlainBinders (MkWithName _ ty :: bs) acc = failPlainBinders bs (failTerm ty acc)

  failPlainBinders1 : List1 PlainBinder -> SnocList FailSpan -> SnocList FailSpan
  failPlainBinders1 (MkWithName _ ty ::: bs) acc = failPlainBinders bs (failTerm ty acc)

  failMultiBinders : List BasicMultiBinder -> SnocList FailSpan -> SnocList FailSpan
  failMultiBinders [] acc = acc
  failMultiBinders (MkBasicMultiBinder _ _ ty :: bs) acc = failMultiBinders bs (failTerm ty acc)

  failImplicits : List (WithFCRigName (PiBindData PTerm)) -> SnocList FailSpan -> SnocList FailSpan
  failImplicits [] acc = acc
  failImplicits (MkWithFCRigName _ _ _ (MkPiBindData info ty) :: is) acc =
    failImplicits is (failTerm ty (failPiInfo info acc))

  failFields : List PField -> SnocList FailSpan -> SnocList FailSpan
  failFields [] acc = acc
  failFields (MkWithFCDocRigNames _ _ _ _ (MkPiBindData info ty) :: fs) acc =
    failFields fs (failTerm ty (failPiInfo info acc))

  failTyDecls : List PTypeDecl -> SnocList FailSpan -> SnocList FailSpan
  failTyDecls [] acc = acc
  failTyDecls (MkFCVal _ (MkPTy _ _ ty) :: ts) acc = failTyDecls ts (failTerm ty acc)

  failFnOpts : List PFnOpt -> SnocList FailSpan -> SnocList FailSpan
  failFnOpts [] acc = acc
  failFnOpts (IFnOpt _ :: os) acc = failFnOpts os acc
  failFnOpts (PForeign ts :: os) acc = failFnOpts os (failTerms ts acc)

  failMaybeTerm : Maybe PTerm -> SnocList FailSpan -> SnocList FailSpan
  failMaybeTerm Nothing  acc = acc
  failMaybeTerm (Just t) acc = failTerm t acc

  failTerms : List PTerm -> SnocList FailSpan -> SnocList FailSpan
  failTerms [] acc = acc
  failTerms (t :: ts) acc = failTerms ts (failTerm t acc)

  failNamedTerms : List (Maybe Name, PTerm) -> SnocList FailSpan -> SnocList FailSpan
  failNamedTerms [] acc = acc
  failNamedTerms ((_, t) :: ts) acc = failNamedTerms ts (failTerm t acc)

  failLocatedTerms : List (FC, PTerm) -> SnocList FailSpan -> SnocList FailSpan
  failLocatedTerms [] acc = acc
  failLocatedTerms ((_, t) :: ts) acc = failLocatedTerms ts (failTerm t acc)

  failLocatedSnoc : SnocList (FC, PTerm) -> SnocList FailSpan -> SnocList FailSpan
  failLocatedSnoc [<] acc = acc
  failLocatedSnoc (ts :< (_, t)) acc = failTerm t (failLocatedSnoc ts acc)

  failUpdates : List PFieldUpdate -> SnocList FailSpan -> SnocList FailSpan
  failUpdates [] acc = acc
  failUpdates (PSetField _ t :: us) acc = failUpdates us (failTerm t acc)
  failUpdates (PSetFieldApp _ t :: us) acc = failUpdates us (failTerm t acc)

  failStrs : List PStr -> SnocList FailSpan -> SnocList FailSpan
  failStrs [] acc = acc
  failStrs (StrLiteral _ _ :: ss) acc = failStrs ss acc
  failStrs (StrInterp _ t :: ss) acc = failStrs ss (failTerm t acc)

  failStrLines : List (List PStr) -> SnocList FailSpan -> SnocList FailSpan
  failStrLines [] acc = acc
  failStrLines (l :: ls) acc = failStrLines ls (failStrs l acc)

  failDos : List PDo -> SnocList FailSpan -> SnocList FailSpan
  failDos [] acc = acc
  failDos (DoExp _ t :: ds) acc = failDos ds (failTerm t acc)
  failDos (DoBind _ _ _ _ mty t :: ds) acc = failDos ds (failTerm t (failMaybeTerm mty acc))
  failDos (DoBindPat _ p mty t cs :: ds) acc =
    failDos ds (failClauses cs (failTerm t (failMaybeTerm mty (failTerm p acc))))
  failDos (DoLet _ _ _ _ ty val :: ds) acc = failDos ds (failTerm val (failTerm ty acc))
  failDos (DoLetPat _ p ty val cs :: ds) acc =
    failDos ds (failClauses cs (failTerm val (failTerm ty (failTerm p acc))))
  failDos (DoLetLocal _ decls :: ds) acc = failDos ds (failDecls decls acc)
  failDos (DoRewrite _ t :: ds) acc = failDos ds (failTerm t acc)

  failOpLHS : OperatorLHSInfo PTerm -> SnocList FailSpan -> SnocList FailSpan
  failOpLHS (NoBinder a) acc = failTerm a acc
  failOpLHS (BindType a b) acc = failTerm b (failTerm a acc)
  failOpLHS (BindExpr a b) acc = failTerm b (failTerm a acc)
  failOpLHS (BindExplicitType a b c) acc = failTerm c (failTerm b (failTerm a acc))

  failTerm : PTerm -> SnocList FailSpan -> SnocList FailSpan
  failTerm (PRef {}) acc = acc
  failTerm (NewPi (MkFCVal _ (MkPBinderScope b sc))) acc = failTerm sc (failBinder b acc)
  failTerm (Forall (MkFCVal _ (_, t))) acc = failTerm t acc
  failTerm (PPi _ _ info _ a r) acc = failTerm r (failTerm a (failPiInfo info acc))
  failTerm (PLam _ _ info p a sc) acc = failTerm sc (failTerm a (failTerm p (failPiInfo info acc)))
  failTerm (PLet _ _ p ty val sc alts) acc =
    failClauses alts (failTerm sc (failTerm val (failTerm ty (failTerm p acc))))
  failTerm (PCase _ opts sc cls) acc = failClauses cls (failTerm sc (failFnOpts opts acc))
  failTerm (PLocal _ ds sc) acc = failTerm sc (failDecls ds acc)
  failTerm (PUpdate _ us) acc = failUpdates us acc
  failTerm (PApp _ f a) acc = failTerm a (failTerm f acc)
  failTerm (PWithApp _ f a) acc = failTerm a (failTerm f acc)
  failTerm (PNamedApp _ f _ a) acc = failTerm a (failTerm f acc)
  failTerm (PAutoApp _ f a) acc = failTerm a (failTerm f acc)
  failTerm (PDelayed _ _ t) acc = failTerm t acc
  failTerm (PDelay _ t) acc = failTerm t acc
  failTerm (PForce _ t) acc = failTerm t acc
  failTerm (PSearch {}) acc = acc
  failTerm (PPrimVal {}) acc = acc
  failTerm (PQuote _ t) acc = failTerm t acc
  failTerm (PQuoteName {}) acc = acc
  failTerm (PQuoteDecl _ ds) acc = failDecls ds acc
  failTerm (PUnquote _ t) acc = failTerm t acc
  failTerm (PHole {}) acc = acc
  failTerm (PType {}) acc = acc
  failTerm (PAs _ _ _ p) acc = failTerm p acc
  failTerm (PDotted _ t) acc = failTerm t acc
  failTerm (PImplicit {}) acc = acc
  failTerm (PInfer {}) acc = acc
  failTerm (POp _ (MkFCVal _ lhs) _ rhs) acc = failTerm rhs (failOpLHS lhs acc)
  failTerm (PPrefixOp _ _ t) acc = failTerm t acc
  failTerm (PSectionL _ _ t) acc = failTerm t acc
  failTerm (PSectionR _ t _) acc = failTerm t acc
  failTerm (PEq _ a b) acc = failTerm b (failTerm a acc)
  failTerm (PBracketed _ t) acc = failTerm t acc
  failTerm (PString _ _ ss) acc = failStrs ss acc
  failTerm (PMultiline _ _ _ ls) acc = failStrLines ls acc
  failTerm (PDoBlock _ _ ds) acc = failDos ds acc
  failTerm (PBang _ t) acc = failTerm t acc
  failTerm (PIdiom _ _ t) acc = failTerm t acc
  failTerm (PList _ _ xs) acc = failLocatedTerms xs acc
  failTerm (PSnocList _ _ xs) acc = failLocatedSnoc xs acc
  failTerm (PPair _ a b) acc = failTerm b (failTerm a acc)
  failTerm (PDPair _ _ a b c) acc = failTerm c (failTerm b (failTerm a acc))
  failTerm (PUnit {}) acc = acc
  failTerm (PIfThenElse _ c t e) acc = failTerm e (failTerm t (failTerm c acc))
  failTerm (PComprehension _ t ds) acc = failDos ds (failTerm t acc)
  failTerm (PRewrite _ a b) acc = failTerm b (failTerm a acc)
  failTerm (PRange _ a mb c) acc = failTerm c (failMaybeTerm mb (failTerm a acc))
  failTerm (PRangeStream _ a mb) acc = failMaybeTerm mb (failTerm a acc)
  failTerm (PPostfixApp _ t _) acc = failTerm t acc
  failTerm (PPostfixAppPartial {}) acc = acc
  failTerm (PUnifyLog _ _ t) acc = failTerm t acc
  failTerm (PWithUnambigNames _ _ t) acc = failTerm t acc

moduleFailSpans : Module -> List FailSpan
moduleFailSpans mod = normalizeSpans (failDecls mod.decls [<] <>> [])

record SpellAcc where
  constructor MkSpellAcc
  spPos   : Int
  spSeen  : IntMap ()
  spSpelt : SnocList Ident
  spHoles : SnocList (Ident, FC)
  spSpans : List FailSpan

spellTapeIO : PRead -> List FailSpan -> IO SourceSpelling
spellTapeIO env spans0 = go scRamp22 (MkSpellAcc 0 empty [<] [<] spans0)
  where
    cnt : Int
    cnt = env.tape.count

    recordIdent : Ident -> IntMap () -> SnocList Ident -> (IntMap (), SnocList Ident)
    recordIdent i seen spelt =
      case lookup (identId i) seen of
        Just () => (seen, spelt)
        Nothing => (insert (identId i) () seen, spelt :< i)

    leaf : ScanFuel -> SpellAcc -> IO (Either SourceSpelling SpellAcc)
    leaf SFZ0 acc = pure (Right acc)
    leaf (SFS0 k) (MkSpellAcc i seen spelt holes spans) =
      if i >= cnt then pure (Left (MkSourceSpelling (spelt <>> []) (holes <>> [])))
      else do
        tag <- tapeTagIO env.tape i
        if tag == TOK_IDENT || tag == TOK_HOLE || tag == TOK_DOT_SEP
          then do
            ts <- tapeStartLCIO env.tape i
            te <- tapeEndLCIO env.tape i
            let spans' = dropPassed ts spans
                skip   = case spans' of
                           []        => False
                           (sp :: _) => spanContains ts te sp
            if skip
              then leaf k (MkSpellAcc (i + 1) seen spelt holes spans')
              else do
                ax <- tapeAuxIO env.tape i
                if tag == TOK_IDENT
                  then
                    let (seen', spelt') = recordIdent (tapeIdent env ax) seen spelt in
                    leaf k (MkSpellAcc (i + 1) seen' spelt' holes spans')
                  else if tag == TOK_HOLE
                    then
                      let h  = tapeIdent env ax
                          fc = MkFC env.origin (unpackPos ts) (unpackPos te)
                      in leaf k (MkSpellAcc (i + 1) seen spelt (holes :< (h, fc)) spans')
                    else
                      let lastId = snd (tapeDotSep env ax)
                          (seen', spelt') = recordIdent lastId seen spelt
                      in leaf k (MkSpellAcc (i + 1) seen' spelt' holes spans')
          else leaf k (MkSpellAcc (i + 1) seen spelt holes spans)

    bin : ScanFuel -> SpellAcc -> IO (Either SourceSpelling SpellAcc)
    bin SFZ0 acc = leaf scFuel256 acc
    bin (SFS0 k) acc =
      case !(bin k acc) of
        Left done => pure (Left done)
        Right a1  => bin k a1

    go : List ScanFuel -> SpellAcc -> IO SourceSpelling
    go [] acc = pure (MkSourceSpelling (acc.spSpelt <>> []) (acc.spHoles <>> []))
    go (f :: fs) acc =
      case !(bin f acc) of
        Left done => pure done
        Right a1  => go fs a1

------------------------------------------------------------------------------
-- Public Parser Entry Points (`runParserBytes` + `runParserTo` + `runParser`)
------------------------------------------------------------------------------

runRawTapeWith : {auto c : Ref Ctxt Defs} -> {0 e : Bool} ->
                 (origin : OriginDesc) -> RawIdrisTape ->
                 (ty -> List FailSpan) ->
                 ({0 rem : Nat} -> PRead -> (0 acc : Accessible LT rem) -> PState rem -> IO (PRes e rem ty)) ->
                 Core (Either Error (List Warning, List PragmaUse, SourceSpelling, ty))
runRawTapeWith origin raw failSpansOf rule = do
  defs <- get Ctxt
  let idsRef = defs.gamma.idents
  tbl0 <- get Interned @{idsRef}
  Right (env, tbl', dirty, hasFail) <-
    coreResult (\w => case toPrim (internTapeIO origin raw tbl0) w of MkIORes r w' => MkIORes (Right r) w')
    | Left err => pure (Left err)
  when dirty (put Interned @{idsRef} tbl')
  parsedRes <-
    coreResult (\w => case toPrim (runDirectIO env.tape emptyIdrisLog (\acc, st => rule env acc st)) w of
                        MkIORes r w' => MkIORes (Right r) w')
  case parsedRes of
    Left errs =>
      pure (Left (fromParsingErrors origin (map renderPError errs)))
    Right (lg, parsed) => do
      let spans    = if hasFail then failSpansOf parsed else []
          uses     = lg.prags <>> []
          liveUses = if isNil spans then uses else filter (not . pragmaInSpans spans) uses
      spelling <-
        coreResult (\w => case toPrim (spellTapeIO env spans) w of MkIORes r w' => MkIORes (Right r) w')
      let ws    = lg.warns <>> []
          warns = ws <&> \(mb, warn) =>
                    let mkFC = \b => MkFC origin (startBounds b) (endBounds b)
                    in ParserWarning (maybe EmptyFC mkFC mb) warn
      pure (Right (warns, liveUses, spelling, parsed))

||| Lex and parse a module directly from a sentinel-padded `SourceBuf` (zero
||| extra disk reads or byte copies on non-literate `.idr` files!).
export
runParserBytes : {auto c : Ref Ctxt Defs} -> {0 e : Bool} ->
                 (origin : OriginDesc) ->
                 Maybe LiterateStyle ->
                 (stopOnColon : Bool) ->
                 SourceBuf ->
                 ({0 rem : Nat} -> PRead -> (0 acc : Accessible LT rem) -> PState rem -> IO (PRes e rem Module)) ->
                 Core (Either Error (List Warning, List PragmaUse, SourceSpelling, Module))
runParserBytes origin Nothing stopOnColon src rule = do
  Right raw <-
    coreResult (\w => case toPrim (lexSourceBufIO stopOnColon src) w of MkIORes r w' => MkIORes (Right r) w')
    | Left err => pure (Left (fromLexError origin err))
  runRawTapeWith origin raw moduleFailSpans rule
runParserBytes origin (Just lit) stopOnColon src rule = do
  str <-
    coreResult (\w => case toPrim (sliceUtf8IO src 0 (sourceLen src)) w of MkIORes r w' => MkIORes (Right r) w')
  case unlit (Just lit) str of
    Left err => pure (Left (fromLitError origin err))
    Right code => do
      Right raw <-
        coreResult (\w => case toPrim (lexStringIO stopOnColon code) w of MkIORes r w' => MkIORes (Right r) w')
        | Left err => pure (Left (fromLexError origin err))
      runRawTapeWith origin raw moduleFailSpans rule

||| Lex and parse from a `String`, optionally stopping at the first top-level `':'`.
export
runParserTo : {auto c : Ref Ctxt Defs} -> {0 e : Bool} ->
              (origin : OriginDesc) ->
              Maybe LiterateStyle ->
              (stopOnColon : Bool) ->
              String ->
              ({0 rem : Nat} -> PRead -> (0 acc : Accessible LT rem) -> PState rem -> IO (PRes e rem ty)) ->
              Core (Either Error (List Warning, List PragmaUse, SourceSpelling, ty))
runParserTo origin lit stopOnColon str rule =
  case unlit lit str of
    Left err => pure (Left (fromLitError origin err))
    Right code => do
      Right raw <-
        coreResult (\w => case toPrim (lexStringIO stopOnColon code) w of MkIORes r w' => MkIORes (Right r) w')
        | Left err => pure (Left (fromLexError origin err))
      runRawTapeWith origin raw (const []) rule

export
runParser : {auto c : Ref Ctxt Defs} -> {0 e : Bool} ->
            (origin : OriginDesc) -> Maybe LiterateStyle -> String ->
            ({0 rem : Nat} -> PRead -> (0 acc : Accessible LT rem) -> PState rem -> IO (PRes e rem ty)) ->
            Core (Either Error (List Warning, List PragmaUse, SourceSpelling, ty))
runParser origin lit = runParserTo origin lit False
