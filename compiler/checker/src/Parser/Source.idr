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
import public Parser.Lexer.Pragma
import public Parser.Lexer.Reserved

import Array
import Control.WellFounded
import Data.Bits
import Data.Bool
import Data.Buffer
import public Data.List1
import Data.Nat
import Data.Nat.Order.Properties
import Data.Singleton
import Data.So
import Data.String
import Idris.Syntax
import Libraries.Data.IntMap
import Libraries.Text.Bounded
import Linear.Bytes
import Linear.Notation
import Linear.Vec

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
  | ExpTok Reserved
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

public export
record PError where
  constructor MkPError
  expected : Expected
  errLoc   : Maybe Bounds

renderExpected : Expected -> String
renderExpected (ExpMsg s)                 = s
renderExpected ExpEndOfInput              = "End of input"
renderExpected (ExpTok r)                 = "Expected '" ++ reservedText r ++ "'"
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

%inline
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

||| The token that closes the bracket opened here.
export %inline
partnerIO : TokenTape -> Int -> IO Int
partnerIO tape opener = cast <$> tapeAuxIO tape opener

||| What `look` answers for the first token from `start` on that it answers for;
||| the groups that `skips` names are passed over whole.
export
findFromIO : TokenTape -> (skips : TokTag -> Bool) -> (look : TokTag -> Int -> IO (Maybe Bool)) -> (start : Int) -> IO Bool
findFromIO tape skips look start = go (cast (tape.count - start)) start
  where
    go : (left : Nat) -> Int -> IO Bool
    go Z _ = pure False
    go (S left) i = do
      t <- tapeTagIO tape i
      Nothing <- look t i | Just found => pure found
      end <- if skips t then partnerIO tape i else pure i
      go left (end + 1)

||| Whether a wanted token stands in the group opened here, outside the groups in
||| it that `skips` names.
export
groupHasIO : TokenTape -> (skips, wanted : TokTag -> Bool) -> (opener : Int) -> IO Bool
groupHasIO tape skips wanted opener = do
  end <- partnerIO tape opener
  findFromIO tape skips
    (\t, i => pure (if i == end then Just False else if wanted t then Just True else Nothing)) (opener + 1)

export
isGroupOpen : TokTag -> Bool
isGroupOpen t = t >= tagOf SymDotParen && t <= tagOf SymQuoteBracket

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

%inline
errExp : {0 r, rem : Nat} -> Severity -> Expected -> PRead -> PState r -> IO (PRes c rem a)
errExp sev e env st = do
  loc <- tapeBoundsIO env.tape (dsPos st)
  pure (DErr st sev (MkPError e loc ::: []))

export %inline
failExp : {0 r, rem : Nat} -> Expected -> PRead -> PState r -> IO (PRes c rem a)
failExp = errExp Recoverable

export %inline
failAt : {0 r, rem : Nat} -> Maybe Bounds -> Expected -> PState r -> IO (PRes c rem a)
failAt loc e st = pure (DErr st Recoverable (MkPError e loc ::: []))

%inline
fatalExp : {0 r, rem : Nat} -> Expected -> PRead -> PState r -> IO (PRes c rem a)
fatalExp = errExp Fatal

%inline
fatalAt : {0 r, rem : Nat} -> Maybe Bounds -> Expected -> PRead -> PState r -> IO (PRes c rem a)
fatalAt (Just b) e _   st = pure (DErr st Fatal (MkPError e (Just b) ::: []))
fatalAt Nothing  e env st = fatalExp e env st

export %inline
failMsg : {0 r, rem : Nat} -> String -> PRead -> PState r -> IO (PRes c rem a)
failMsg s = errExp Recoverable (ExpMsg s)

export %inline
fatalLocMsg : {0 r, rem : Nat} -> Maybe Bounds -> String -> PRead -> PState r -> IO (PRes c rem a)
fatalLocMsg loc s env st = fatalAt loc (ExpMsg s) env st

export %inline
mustWorkIO : IO (PRes c rem a) -> IO (PRes c rem a)
mustWorkIO act = mustWorkRes <$> act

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
expectTok : Reserved -> PRead -> PState rem -> IO (PRes True rem ())
expectTok r env st = mapRes (const ()) (expectTag (tagOf r) (ExpTok r) env st)

export %inline
withBounds : PRead -> PState rem ->
             (PState rem -> IO (PRes True rem a)) -> IO (PRes True rem (WithBounds a))
withBounds env st f =
  let sPos = dsPos st in
  andThen StepSame (f st) $ \step, st, v => do
    mb <- spanBoundsIO env sPos (dsPos st)
    pure (DOk step st (maybe (Irrelevant v) (Relevant v) mb))

export %inline
withFC : PRead -> PState rem ->
         (PState rem -> IO (PRes True rem a)) -> IO (PRes True rem (WithFC a))
withFC env st f = located env st MkFCVal (f st)

------------------------------------------------------------------------------
-- Idris 2 Layout Configuration over `Typecomb.Layout`
------------------------------------------------------------------------------

%inline
isTerminatorTag : TokTag -> Bool
isTerminatorTag t =
     t == TOK_END_INPUT
  || t == tagOf SymComma
  || t == tagOf SymBracketClose
  || t == tagOf SymSemicolon
  || t == tagOf SymBraceClose
  || t == tagOf SymParenClose
  || t == tagOf SymBar
  || t == tagOf SymStarStar
  || t == tagOf KwIn
  || t == tagOf KwThen
  || t == tagOf KwElse
  || t == tagOf KwWhere
  || t == TOK_INTERP_END

mkIdrisLayoutCfg : TokenTape -> LayoutConfig PError
mkIdrisLayoutCfg tape = MkLayoutConfig
  { lBraceTag       = tagOf SymBrace
  , rBraceTag       = tagOf SymBraceClose
  , semiTag         = tagOf SymSemicolon
  , isTermTag       = isTerminatorTag
  , errEof          = MkPError ExpEndOfInput Nothing
  , errExpectedEoi  = \pos => do loc <- tapeBoundsIO tape pos; pure (MkPError (ExpMsg "Expected end of input") loc)
  , errEndOfBlock   = \pos => do loc <- tapeBoundsIO tape pos; pure (MkPError (ExpMsg "End of block") loc)
  , errInvalidInd   = \pos => do loc <- tapeBoundsIO tape pos; pure (MkPError ExpInvalidIndent loc)
  , errNotEndBlock  = \pos => do loc <- tapeBoundsIO tape pos; pure (MkPError ExpNotEndOfBlock loc)
  , errExpectRBrace = \pos => do loc <- tapeBoundsIO tape pos; pure (MkPError (ExpTok SymBraceClose) loc)
  , errNeedNonEmpty = \pos => do loc <- tapeBoundsIO tape pos; pure (MkPError (ExpMsg "Expected an indented non-empty block") loc)
  }

export %inline
canContinue : Int -> PRead -> Int -> IO Bool
canContinue indent env pos = do
  t <- tapeTagIO env.tape pos
  if t == TOK_END_INPUT || t == tagOf KwWhere
    then pure False
    else do
      col <- tapeStartColIO env.tape pos
      pure (col > indent)

export %inline
isAtEnd : Int -> PRead -> Int -> IO Bool
isAtEnd indent env pos = isAtEndIO env.layoutCfg indent env.tape pos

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

||| The token here goes on with the block, or else `missing` was expected.
export
mustContinue : Int -> Expected -> PRead -> PState rem -> IO (PCheck rem)
mustContinue indent missing env st = do
  let pos = dsPos st
  ok <- canContinue indent env pos
  if ok then pure (DCOk st) else do
    t <- tapeTagIO env.tape pos
    -- A `where` ends the rule: the place is the token after it.
    loc <- tapeBoundsIO env.tape (if t == tagOf KwWhere then pos + 1 else pos)
    pure (DCErr st Fatal (MkPError missing loc ::: []))

export %inline
checkAtEnd : Int -> PRead -> PState rem -> IO (PCheck rem)
checkAtEnd indent env st = checkAtEndIO env.layoutCfg indent env.tape st

export %inline
checkAtEndIndent : Int -> PRead -> PState rem -> IO (PCheck rem)
checkAtEndIndent indent env st = checkAtEndIndentIO env.layoutCfg indent env.tape st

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

------------------------------------------------------------------------------
-- String & Character Escapes, over UTF-8 Bytes
------------------------------------------------------------------------------

||| Safe byte read at offset `p` in `Vector n Bits8`, returning `0` at/past EOF.
%inline
peekByte : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Bits8
peekByte {n} src p = case choose (p < n) of
  Left below => index1 src (natToFinLt p @{below})
  Right _    => 0

||| True iff bytes at `p` start with `k` copies of byte `ch`.
matchRepeat : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Bits8 -> (k : Nat) -> Bool
matchRepeat _ _ _ Z = True
matchRepeat {n} src p ch (S k) =
  p < n && peekByte src p == ch && matchRepeat src (S p) ch k

||| Bytes being written, whatever their number.
data ByteBuf : Type where
  MkBB : {0 k : Nat} -> (1 vec : Vec k Bits8) -> ByteBuf

pushB : Bits8 -> (1 _ : ByteBuf) -> ByteBuf
pushB b (MkBB v) = MkBB (push v b)

freezeBB : (1 _ : ByteBuf) -> !* String
freezeBB (MkBB v) =
  case Linear.Vec.size v of
    Val _ # v' => case Linear.Vec.freeze v' of
      MkBang arr => MkBang (bytesToString arr)

||| Encode a code point `Int` with the exact same validity rule as `cast {from=Int} {to=Char}`
||| (surrogates and out-of-range values map to `'\0'`).
pushCodePoint : Int -> (1 _ : ByteBuf) -> ByteBuf
pushCodePoint cp bb =
  if cp < 0 || (cp >= 0xD800 && cp <= 0xDFFF) || cp > 0x10FFFF then
    pushB 0 bb
  else if cp <= 0x7F then
    pushB (cast cp) bb
  else if cp <= 0x7FF then
    let b0 : Bits8 = 0xC0 .|. cast (shiftR cp 6)
        b1 : Bits8 = 0x80 .|. cast (cp .&. 0x3F)
    in pushB b1 (pushB b0 bb)
  else if cp <= 0xFFFF then
    let b0 : Bits8 = 0xE0 .|. cast (shiftR cp 12)
        b1 : Bits8 = 0x80 .|. cast ((shiftR cp 6) .&. 0x3F)
        b2 : Bits8 = 0x80 .|. cast (cp .&. 0x3F)
    in pushB b2 (pushB b1 (pushB b0 bb))
  else
    let b0 : Bits8 = 0xF0 .|. cast (shiftR cp 18)
        b1 : Bits8 = 0x80 .|. cast ((shiftR cp 12) .&. 0x3F)
        b2 : Bits8 = 0x80 .|. cast ((shiftR cp 6) .&. 0x3F)
        b3 : Bits8 = 0x80 .|. cast (cp .&. 0x3F)
    in pushB b3 (pushB b2 (pushB b1 (pushB b0 bb)))

||| True iff `src` contains any `'\\'` (0x5C) byte.
hasBackslash : {n : Nat} -> Vector n Bits8 -> (p, rem : Nat) -> Bool
hasBackslash _ _ Z = False
hasBackslash src p (S r) = peekByte src p == 92 || hasBackslash src (S p) r

scanRadix : {n : Nat} -> Int -> (Bits8 -> Bool) -> Vector n Bits8 -> (p, rem : Nat) -> Int -> (Nat, Int)
scanRadix _ _ _ p Z acc = (p, acc)
scanRadix base ok src p (S r) acc =
  let b = peekByte src p in
  if ok b then scanRadix base ok src (S p) r (acc * base + cast (hexVal b)) else (p, acc)

||| Total escape decoder returning the decoded `String` directly (no dead `Nothing`).
export
unescapeString : Nat -> String -> String
unescapeString hashtag x =
  let MkSourceBytes n src _ = utf8Bytes x in
  if not (hasBackslash src 0 n)
    then x
    else
      let MkBang out =
            withCapacity n (the Bits8 0) (\v =>
              loop src 0 n (MkBB v) (wellFounded n))
      in out
  where
    loop : {n : Nat} -> Vector n Bits8 -> (p, rem : Nat) -> (1 _ : ByteBuf) ->
           (0 _ : Accessible LT rem) -> !* String
    loop _ _ Z bb _ = freezeBB bb
    loop {n} src p (S r) bb (Access rec) =
      let jumpTo : (nxt : Nat) -> (1 _ : ByteBuf) -> !* String
          jumpTo nxt bb' =
            let delta = minus nxt (S p)
            in loop src nxt (minus r delta) bb'
                 (rec (minus r delta) (LTESucc (minusLTE delta r)))
          b = peekByte src p
      in if b /= 92 then
           loop src (S p) r (pushB b bb) (rec r reflexive)
         else if not (matchRepeat src (S p) 35 hashtag) then
           loop src (S p) r (pushB 92 bb) (rec r reflexive)
         else
           let body = p + S hashtag in
           if body >= n then freezeBB bb
           else
             let b1 = peekByte src body in
             case b1 of
               92  => jumpTo (S body) (pushB 92 bb) -- '\\'
               10  => jumpTo (S body) bb            -- '\n'
               38  => jumpTo (S body) bb            -- '&'
               97  => jumpTo (S body) (pushB 7 bb)  -- 'a'
               98  => jumpTo (S body) (pushB 8 bb)  -- 'b'
               102 => jumpTo (S body) (pushB 12 bb) -- 'f'
               110 => jumpTo (S body) (pushB 10 bb) -- 'n'
               114 => jumpTo (S body) (pushB 13 bb) -- 'r'
               116 => jumpTo (S body) (pushB 9 bb)  -- 't'
               118 => jumpTo (S body) (pushB 11 bb) -- 'v'
               39  => jumpTo (S body) (pushB 39 bb) -- '\''
               34  => jumpTo (S body) (pushB 34 bb) -- '"'
               120 => -- 'x'
                 let (endH, val) = scanRadix 16 isAsciiHex src (S body) (minus n (S body)) 0 in
                 if endH == S body
                   then jumpTo (S body) bb
                   else jumpTo endH (pushCodePoint val bb)
               111 => -- 'o'
                 let (endO, val) = scanRadix 8 isAsciiOct src (S body) (minus n (S body)) 0 in
                 if endO == S body
                   then jumpTo (S body) bb
                   else jumpTo endO (pushCodePoint val bb)
               _ =>
                 if isAsciiDigit b1 then
                   let (endD, val) = scanRadix 10 isAsciiDigit src body (minus n body) 0 in
                   jumpTo endD (pushCodePoint val bb)
                 else
                   case controlEscape b1 (peekByte src (S body)) (peekByte src (body + 2)) of
                     Just (len, c) => jumpTo (body + len) (pushB c bb)
                     Nothing       => jumpTo body bb

export
getCharLit : String -> Maybe Char
getCharLit str
   = case strUncons (unescapeString 0 str) of
       Just (c, rest) => if rest == "" then Just c else Nothing
       Nothing => Just '\0000'

------------------------------------------------------------------------------
-- Fast 1-Byte Scan for Refused Pragmas & Zero-Copy Interning (`internTapeIO`)
------------------------------------------------------------------------------

record InternAcc where
  constructor MkInternAcc
  iIdx    : Int
  idents  : Idents
  dirty   : Bool
  idCount : Int
  idList  : SnocList Ident
  dsCount : Int
  dsList  : SnocList (Namespace, Ident)
  openers : List Int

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
-- interns identifiers/dot-seps into `tape.aux`, and writes the index of the token
-- that closes a bracket into the unused `tape.aux` slot of the one that opens it:
-- the lexer has refused a bracket that nothing closes, and gives no closing token
-- where another bracket is open. The session's table grows in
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
        let next : List Int -> IO (InternAcc, Maybe Error)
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
          else if isGroupOpen tag || tag == TOK_INTERP_BEGIN then next (i :: stk)
          else if (tag >= tagOf SymParenClose && tag <= tagOf SymBracketClose) || tag == TOK_INTERP_END
            then case stk of
              []             => next []
              opener :: rest => do
                setBits32 tape.aux (prim__shl_Int opener 2) (cast i)
                next rest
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
  spHatches : SnocList (Ident, FC)
  spHoles : SnocList (Ident, FC)
  spSpans : List FailSpan

spellTapeIO : PRead -> List FailSpan -> IO SourceSpelling
spellTapeIO env spans0 = go (cast env.tape.count) (MkSpellAcc 0 empty [<] [<] spans0)
  where
    place : Bits64 -> Bits64 -> FC
    place ts te = MkFC env.origin (unpackPos ts) (unpackPos te)

    recordIdent : Ident -> Lazy FC -> IntMap () -> SnocList (Ident, FC) -> (IntMap (), SnocList (Ident, FC))
    recordIdent i fc seen hatches =
      case lookup (identId i) seen of
        Just () => (seen, hatches)
        Nothing => (insert (identId i) () seen, if namesHatch i.text then hatches :< (i, fc) else hatches)

    go : Nat -> SpellAcc -> IO SourceSpelling
    go Z acc = pure (MkSourceSpelling (acc.spHatches <>> []) (acc.spHoles <>> []))
    go (S k) (MkSpellAcc i seen hatches holes spans) = do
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
              then go k (MkSpellAcc (i + 1) seen hatches holes spans')
              else do
                ax <- tapeAuxIO env.tape i
                if tag == TOK_IDENT
                  then
                    let (seen', hatches') = recordIdent (tapeIdent env ax) (place ts te) seen hatches in
                    go k (MkSpellAcc (i + 1) seen' hatches' holes spans')
                  else if tag == TOK_HOLE
                    then go k (MkSpellAcc (i + 1) seen hatches (holes :< (tapeIdent env ax, place ts te)) spans')
                    else
                      let lastId = snd (tapeDotSep env ax)
                          (seen', hatches') = recordIdent lastId (place ts te) seen hatches
                      in go k (MkSpellAcc (i + 1) seen' hatches' holes spans')
          else go k (MkSpellAcc (i + 1) seen hatches holes spans)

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
||| extra disk reads or byte copies).
export
runParserBytes : {auto c : Ref Ctxt Defs} -> {0 e : Bool} ->
                 (origin : OriginDesc) ->
                 (stopOnColon : Bool) ->
                 SourceBuf ->
                 ({0 rem : Nat} -> PRead -> (0 acc : Accessible LT rem) -> PState rem -> IO (PRes e rem Module)) ->
                 Core (Either Error (List Warning, List PragmaUse, SourceSpelling, Module))
runParserBytes origin stopOnColon src rule = do
  Right () <- (if stopOnColon then pure (Right ()) else coreLift (checkUtf8IO src))
    | Left err => pure (Left (fromLexError origin err))
  Right raw <- coreLift (lexSourceBufIO stopOnColon src)
    | Left err => pure (Left (fromLexError origin err))
  runRawTapeWith origin raw rule
