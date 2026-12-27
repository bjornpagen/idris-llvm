-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Idris 2 source ingestion pipeline and cursor/layout adapter built directly
||| on `Typecomb.Core.Cursor`, `Typecomb.Direct`, `Typecomb.Layout`, and
||| `Parser.Lex`:
|||   unlit -> SWAR `Parser.Lex` (`TokenTape`) -> single-pass zero-copy
|||   `internBytes` (`internTapeIO`) -> direct-style `Typecomb.Direct` parse ->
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
import public Parser.Support.Escaping

%default total

------------------------------------------------------------------------------
-- Errors & Persistent Rollback Side-Log (`IdrisLog`)
------------------------------------------------------------------------------

public export
data ParsingError = Error String (Maybe Bounds)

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
  | ExpNamespaced
  | ExpDebugInfo
  | ExpCGDir
  | ExpNotEndOfBlock
  | ExpInvalidIndent
  | ExpUnexpectedEOF
  | ExpCantUseReserved String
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
renderExpected ExpNamespaced              = "Expected namespaced name"
renderExpected ExpDebugInfo               = "Expected a magic debug info directive"
renderExpected ExpCGDir                   = "Expected CG directive"
renderExpected ExpNotEndOfBlock           = "Not the end of a block entry"
renderExpected ExpInvalidIndent           = "Invalid indentation"
renderExpected ExpUnexpectedEOF           = "Unexpected end of expression"
renderExpected (ExpCantUseReserved s)     = "Can't use reserved symbol " ++ s
renderExpected (ExpCantUseReservedName i) = "Can't use reserved name " ++ i.text
renderExpected (ExpNeedCap i)             = "Expected a capitalised identifier, got: " ++ i.text
renderExpected (ExpMustContinue Nothing)  = "Unexpected end of expression"
renderExpected (ExpMustContinue (Just s)) = "Expected '" ++ s ++ "'"

export
renderPError : PError -> ParsingError
renderPError (MkPError e l) = Error (renderExpected e) l

public export
record FailSpan where
  constructor MkFailSpan
  startLC : Bits64
  endLC   : Bits64

fcSpan : FC -> Maybe FailSpan
fcSpan (MkFC _ (sl, sc) (el, ec))        = Just (MkFailSpan (packLC sl sc) (packLC el ec))
fcSpan (MkVirtualFC _ (sl, sc) (el, ec)) = Just (MkFailSpan (packLC sl sc) (packLC el ec))
fcSpan EmptyFC                           = Nothing

-- Accepted `PFail` blocks complete in tree post-order: an enclosing block finishes
-- after its nested blocks (`sp.startLC <= prev.startLC`), subsuming them in
-- amortized O(1) while keeping `failSpans` sorted and disjoint with no sort pass.
pushFailSpan : FailSpan -> SnocList FailSpan -> SnocList FailSpan
pushFailSpan sp [<] = [< sp]
pushFailSpan sp (rest :< prev) =
  if sp.startLC <= prev.startLC
    then pushFailSpan (MkFailSpan sp.startLC (max prev.endLC sp.endLC)) rest
  else if sp.startLC <= prev.endLC
    then rest :< MkFailSpan prev.startLC (max prev.endLC sp.endLC)
  else (rest :< prev) :< sp

public export
record IdrisLog where
  constructor MkIdrisLog
  warns     : SnocList (Maybe Bounds, ParseWarning)
  prags     : SnocList PragmaUse
  failSpans : SnocList FailSpan

public export
emptyIdrisLog : IdrisLog
emptyIdrisLog = MkIdrisLog [<] [<] [<]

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
||| alongside the interned identifier pools.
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

export %inline
listHasCompBarIO : PRead -> Int -> IO Bool
listHasCompBarIO env openPos = do
  ax <- tapeAuxIO env.tape openPos
  pure (ax /= 0)

||| The integer a `TOK_INT` writes. A radix other than ten has a prefix of two bytes.
export
tapeIntIO : TokenTape -> Int -> IO Integer
tapeIntIO tape pos = do
  radix <- tapeAuxIO tape pos
  off   <- tapeOffIO tape pos
  len   <- tapeLenIO tape pos
  parseRadixIntIO tape.src (if radix == 10 then off else off + 2) (off + len) (cast radix)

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
pushFailFC : FC -> PState rem -> PState rem
pushFailFC fc st = case fcSpan fc of
  Nothing => st
  Just sp => dsUpdateLog (\l => { failSpans $= pushFailSpan sp } l) st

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
expectTag : TokTag -> Expected -> PRead -> PState rem -> IO (PRes True rem Int)
expectTag want err env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == want
    then pure (stepTok eofErr st)
    else failExp err env st

------------------------------------------------------------------------------
-- Typed Sequencing Primitives (Sole Authority for All Parser Modules)
------------------------------------------------------------------------------

||| Sequence a parser step after already-proven progress `seen`.
||| Shadowing `st` with each new state ensures straight-line productions read
||| the latest cursor exactly once; `DErr` propagates unchanged.
export %inline
andThen : {0 c0, c1 : Bool} -> {0 mid, rem : Nat} -> (0 seen : Step c0 mid rem) -> IO (PRes c1 mid a) ->
          ({0 r : Nat} -> (0 _ : Step (c0 || c1) r rem) -> PState r -> a -> IO (PRes c rem b)) ->
          IO (PRes c rem b)
andThen seen act rest = case !act of
  DOk step st v => rest (stepAdd seen step) st v
  DErr st sev es => pure (DErr st sev es)

||| Sequence a zero-token layout/cursor check; `DCErr` propagates unchanged.
export %inline
andCheck : IO (PCheck mid) -> (PState mid -> IO (PRes c rem b)) -> IO (PRes c rem b)
andCheck act rest = case !act of
  DCOk st => rest st
  DCErr st sev es => pure (DErr st sev es)

export %inline
mapRes : (a -> b) -> IO (PRes c rem a) -> IO (PRes c rem b)
mapRes f act = case !act of
  DOk step st v => pure (DOk step st (f v))
  DErr st sev es => pure (DErr st sev es)

||| Build a located AST value from the span consumed by `act` starting at `st`.
export %inline
located : PRead -> PState rem -> (FC -> a -> b) -> IO (PRes c rem a) -> IO (PRes c rem b)
located env st mk act =
  let start = dsPos st in
  case !act of
    DOk step st1 v => do
      fc <- spanFCIO env start (dsPos st1)
      pure (DOk step st1 (mk fc v))
    DErr st1 sev es => pure (DErr st1 sev es)

||| Consume one already-matched token as value `v`.
export %inline
tokenAs : a -> PRead -> PState rem -> IO (PRes True rem a)
tokenAs v env st = mapRes (const v) (stepToken env st)

export %inline
stepTokenWithBounds : PRead -> PState rem -> IO (PRes True rem (WithBounds Int))
stepTokenWithBounds env st =
  andThen StepSame (stepToken env st) $ \lt, st1, pos => do
    b <- tapeBoundsAtIO env.tape pos
    pure (DOk lt st1 (Relevant pos b))

export %inline
expectSym : Reserved -> PRead -> PState rem -> IO (PRes True rem ())
expectSym r env st = mapRes (const ()) (expectTag (reservedTokTag r) (ExpSym r) env st)

export %inline
expectKw : Keyword -> PRead -> PState rem -> IO (PRes True rem ())
expectKw k env st = mapRes (const ()) (expectTag (keywordTokTag k) (ExpKw k) env st)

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
withFC : PRead -> PState rem ->
         (PState rem -> IO (PRes True rem a)) -> IO (PRes True rem (WithFC a))
withFC env st f = located env st MkFCVal (f st)

export %inline
withWarn : ParseWarning -> PRead -> PState rem ->
           (PState rem -> IO (PRes True rem a)) -> IO (PRes True rem a)
withWarn warn env st f =
  let sPos = dsPos st in
  andThen StepSame (f st) $ \sp, st1, v => do
    mb <- spanBoundsIO env sPos (dsPos st1)
    pure (DOk sp (pushWarn mb warn st1) v)

export %inline
mustWorkBecause : Maybe Bounds -> String -> PRead ->
                  PState rem -> (PState rem -> IO (PRes True rem a)) -> IO (PRes True rem a)
mustWorkBecause loc msg env st f = alt st f (fatalLocMsg loc msg env)

export %inline
mustFailBecause : String -> PRead -> PState rem ->
                  (PState rem -> IO (PRes True rem a)) -> IO (PRes False rem ())
mustFailBecause msg env st f =
  alt0 {c1 = False} {c2 = False} st
    (\s => andThen StepSame (withBounds env s f) $ \_, s', wb => fatalLocMsg wb.bounds msg env s')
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
-- Error Conversion Helpers
------------------------------------------------------------------------------

export
fromLexError : OriginDesc -> StopReason -> Error
fromLexError origin (ComposeNotClosing begin end)
    = LexFail (MkFC origin begin end) "Bracket is not properly closed."
fromLexError origin (NoRuleApply l c)
    = LexFail (MkFC origin (l, c) (l, c + 1)) "Can't recognise token."
fromLexError origin (NotUtf8 l c)
    = LexFail (MkFC origin (l, c) (l, c + 1)) "The file is not valid UTF-8 here."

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
-- Fast 1-Byte Scan for Refused Pragmas & Zero-Copy Interning (`internTapeIO`)
------------------------------------------------------------------------------

data CompFrame = ListOpen Int | OtherOpen

record InternAcc where
  constructor MkInternAcc
  iIdx    : Int
  idents  : Idents
  dirty   : Bool
  idCount : Int
  idList  : SnocList Ident
  dsCount : Int
  dsList  : SnocList (Namespace, Ident)
  compStk : List CompFrame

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
-- interns identifiers/dot-seps into `tape.aux`, and marks each `[`/`[>` opener
-- whose top-level body contains `|` in its unused `tape.aux` slot (zero extra
-- token passes, zero allocation outside `[`/`[>`). The session's table grows in
-- place, so a refusal gives back what was interned before it: those ids are taken.
internTapeIO : OriginDesc -> TokenTape -> Idents -> IO (InternAcc, Either Error PRead)
internTapeIO origin tape tbl0 = do
  (acc, refusal) <- go (cast tape.count) (MkInternAcc 0 tbl0 False 0 [<] 0 [<] [])
  let idList = acc.idList <>> []
      dsList = acc.dsList <>> []
      env = MkPRead tape origin (mkIdrisLayoutCfg tape)
                    (length idList) (fromList idList)
                    (length dsList) (fromList dsList)
  pure (acc, maybe (Right env) Left refusal)
  where
    go : Nat -> InternAcc -> IO (InternAcc, Maybe Error)
    go Z acc = pure (acc, Nothing)
    go (S k) acc@(MkInternAcc i tbl dirty idCnt idLs dsCnt dsLs stk) = do
        let next : List CompFrame -> IO (InternAcc, Maybe Error)
            next s = go k (MkInternAcc (i + 1) tbl dirty idCnt idLs dsCnt dsLs s)
        tag <- tapeTagIO tape i
        if tag == TOK_IDENT || tag == TOK_HOLE || tag == TOK_DOT_IDENT || tag == TOK_SYMBOL
          then do
            off  <- tapeOffIO tape i
            blen <- tapeLenIO tape i
            (ident, tbl', dirty') <- internSegIO tape.src off blen tbl dirty
            setBits32 tape.aux (prim__shl_Int i 2) (cast idCnt)
            go k (MkInternAcc (i + 1) tbl' dirty' (idCnt + 1) (idLs :< ident) dsCnt dsLs stk)
          else if tag == TOK_DOT_SEP
            then do
              off  <- tapeOffIO tape i
              blen <- tapeLenIO tape i
              (pair, tbl', dirty') <- internDotSepIO tape.src off blen tbl dirty
              setBits32 tape.aux (prim__shl_Int i 2) (cast dsCnt)
              go k (MkInternAcc (i + 1) tbl' dirty' idCnt idLs (dsCnt + 1) (dsLs :< pair) stk)
          else if tag == TOK_PRAGMA
            then do
              ax <- tapeAuxIO tape i
              case pragmaAt (cast ax) of
                Just kw => case refusedPragma kw of
                  Just why => do
                    b <- tapeBoundsAtIO tape i
                    pure (acc, Just (Unsupported (MkFC origin (startBounds b) (endBounds b)) (RefusedPragma kw why)))
                  Nothing => next stk
                Nothing => next stk
          else if tag == TOK_SYM_BRACKET || tag == TOK_SYM_LIST_BRACKET
            then do
              setBits32 tape.aux (prim__shl_Int i 2) 0
              next (ListOpen i :: stk)
          else case stk of
            [] => next []
            (top :: rest) =>
              if tag == TOK_SYM_BAR then
                case top of
                  ListOpen openPos => do
                    setBits32 tape.aux (prim__shl_Int openPos 2) 1
                    next (OtherOpen :: rest)
                  OtherOpen => next stk
                else if tag == TOK_SYM_BRACKET_CLOSE || tag == TOK_SYM_PAREN_CLOSE || tag == TOK_SYM_BRACE_CLOSE then
                  next rest
                else if tag >= TOK_SYM_DOT_PAREN && tag <= TOK_SYM_QUOTE_BRACKET
                     && tag /= TOK_SYM_DOT_IDIOM && tag /= TOK_SYM_IDIOM then
                  next (OtherOpen :: stk)
                else if tag == TOK_END_INPUT then
                  next []
                else next stk

------------------------------------------------------------------------------
-- Post-Parse Live Pragmas & `SourceSpelling` (Excludes Recorded `PFail` Spans)
------------------------------------------------------------------------------

spanContains : Bits64 -> Bits64 -> FailSpan -> Bool
spanContains ts te sp = ts >= sp.startLC && te <= sp.endLC

dropPassed : Bits64 -> List FailSpan -> List FailSpan
dropPassed _ [] = []
dropPassed ts rest@(sp :: xs) =
  if ts >= sp.endLC then dropPassed ts xs else rest

-- Both `spans` (outermost `PFail` intervals) and `uses` (`parsePragma` tokens on
-- the accepted cursor) are monotonically ordered, so one linear sweep suffices.
filterLivePragmas : List FailSpan -> List PragmaUse -> List PragmaUse
filterLivePragmas [] uses = uses
filterLivePragmas sps uses = go sps uses [<]
  where
    go : List FailSpan -> List PragmaUse -> SnocList PragmaUse -> List PragmaUse
    go _ [] acc = acc <>> []
    go [] rest acc = acc <>> rest
    go cur (u :: us) acc = case fcSpan u.loc of
      Nothing => go cur us (acc :< u)
      Just p  =>
        let cur' = dropPassed p.startLC cur in
        case cur' of
          (sp :: _) =>
            if spanContains p.startLC p.endLC sp
              then go cur' us acc
              else go cur' us (acc :< u)
          [] => acc <>> (u :: us)

record SpellAcc where
  constructor MkSpellAcc
  spPos   : Int
  spSeen  : IntMap ()
  spSpelt : SnocList Ident
  spHoles : SnocList (Ident, FC)
  spSpans : List FailSpan

spellTapeIO : PRead -> List FailSpan -> IO SourceSpelling
spellTapeIO env spans0 = go (cast env.tape.count) (MkSpellAcc 0 empty [<] [<] spans0)
  where
    recordIdent : Ident -> IntMap () -> SnocList Ident -> (IntMap (), SnocList Ident)
    recordIdent i seen spelt =
      case lookup (identId i) seen of
        Just () => (seen, spelt)
        Nothing => (insert (identId i) () seen, spelt :< i)

    go : Nat -> SpellAcc -> IO SourceSpelling
    go Z acc = pure (MkSourceSpelling (acc.spSpelt <>> []) (acc.spHoles <>> []))
    go (S k) (MkSpellAcc i seen spelt holes spans) = do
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
              then go k (MkSpellAcc (i + 1) seen spelt holes spans')
              else do
                ax <- tapeAuxIO env.tape i
                if tag == TOK_IDENT
                  then
                    let (seen', spelt') = recordIdent (tapeIdent env ax) seen spelt in
                    go k (MkSpellAcc (i + 1) seen' spelt' holes spans')
                  else if tag == TOK_HOLE
                    then
                      let h  = tapeIdent env ax
                          fc = MkFC env.origin (unpackPos ts) (unpackPos te)
                      in go k (MkSpellAcc (i + 1) seen spelt (holes :< (h, fc)) spans')
                    else
                      let lastId = snd (tapeDotSep env ax)
                          (seen', spelt') = recordIdent lastId seen spelt
                      in go k (MkSpellAcc (i + 1) seen' spelt' holes spans')
          else go k (MkSpellAcc (i + 1) seen spelt holes spans)

------------------------------------------------------------------------------
-- Public Parser Entry Point (`runParserBytes`)
------------------------------------------------------------------------------

runRawTapeWith : {auto c : Ref Ctxt Defs} -> {0 e : Bool} ->
                 (origin : OriginDesc) -> TokenTape ->
                 ({0 rem : Nat} -> PRead -> (0 acc : Accessible LT rem) -> PState rem -> IO (PRes e rem Module)) ->
                 Core (Either Error (List Warning, List PragmaUse, SourceSpelling, Module))
runRawTapeWith origin raw rule = do
  defs <- get Ctxt
  let idsRef = defs.gamma.idents
  tbl0 <- get Interned @{idsRef}
  (MkInternAcc _ tbl' dirty _ _ _ _ _, tokens) <-
    coreResult (\w => case toPrim (internTapeIO origin raw tbl0) w of MkIORes r w' => MkIORes (Right r) w')
  when dirty (put Interned @{idsRef} tbl')
  Right env <- pure tokens
    | Left err => pure (Left err)
  parsedRes <-
    coreResult (\w => case toPrim (runDirectIO env.tape emptyIdrisLog (\acc, st => rule env acc st)) w of
                        MkIORes r w' => MkIORes (Right r) w')
  case parsedRes of
    Left errs =>
      pure (Left (fromParsingErrors origin (map renderPError errs)))
    Right (lg, parsed) => do
      let spans    = lg.failSpans <>> []
          liveUses = filterLivePragmas spans (lg.prags <>> [])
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
runParserBytes origin lit stopOnColon src rule = do
  Right () <- (if stopOnColon then pure (Right ()) else coreLift (checkUtf8IO src))
    | Left err => pure (Left (fromLexError origin err))
  let codeOf = \style => sliceUtf8IO src 0 (sourceLen src) >>= sourceFromString . extractCode style
  Right raw <- coreLift (maybe (pure src) codeOf lit >>= lexSourceBufIO stopOnColon)
    | Left err => pure (Left (fromLexError origin err))
  runRawTapeWith origin raw rule
