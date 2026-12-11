-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Source ingestion pipeline: unlit -> byte-table DFA (`RawTokenTape`) ->
||| single-pass zero-copy `internBytes` (`TokenTape` + `SourceSpelling`) ->
||| direct-style cursor parse (`ParseTree`) -> `child < parent` decode.
module Parser.Source

import public Parser.Cursor
import public Parser.Lexer.DFA
import public Parser.Lexer.Tape
import public Parser.Rule.Source
import public Parser.Unlit

import Array
import Control.WellFounded
import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.Name.Ident
import Data.DPair
import Data.IORef
import Data.Nat
import Data.So
import Idris.Syntax.Pragmas
import Idris.Syntax.Tree
import Libraries.Data.IntMap
import Libraries.Text.Bounded
import Linear.Bytes
import Parser.Lexer.Pragma
import Parser.Lexer.Tables

%default total

------------------------------------------------------------------------------
-- Fast 1-byte scan for refused pragmas (runs before interning: zero side effects)
------------------------------------------------------------------------------

firstRefusedPragma : OriginDesc -> RawTokenTape -> Maybe Error
firstRefusedPragma orig raw = go 0 raw.count
  where
    go : Nat -> Nat -> Maybe Error
    go _ Z = Nothing
    go i (S r) =
      case choose (i < raw.count) of
        Right _ => Nothing
        Left lt =>
          let f = natToFinLt i @{lt} in
          if index1 raw.tags f == TOK_PRAGMA then
            case pragmaAt (cast (index1 raw.aux f)) of
              Just kw =>
                case refusedPragma kw of
                  Just why =>
                    let b = boundsAt raw f
                        fc = MkFC orig (startBounds b) (endBounds b)
                    in Just (Unsupported fc (RefusedPragma kw why))
                  Nothing => go (S i) r
              Nothing => go (S i) r
          else go (S i) r

------------------------------------------------------------------------------
-- Single-pass zero-copy interning (`RawTokenTape` -> `TokenTape` + `SourceSpelling`)
------------------------------------------------------------------------------

record InternAcc where
  constructor MkInternAcc
  idents  : Idents
  dirty   : Bool
  seen    : IntMap ()
  spelt   : List Ident
  holes   : List (Ident, FC)
  idCount : Nat
  idList  : SnocList Ident
  dsCount : Nat
  dsList  : SnocList (Namespace, Ident)

recordSpelling : Ident -> InternAcc -> InternAcc
recordSpelling i acc =
  case lookup (identId i) acc.seen of
    Just () => acc
    Nothing => { seen $= insert (identId i) (), spelt $= (i ::) } acc

internSegIO : SourceBytes -> (off, len : Int) -> Idents -> Bool -> IO (Ident, Idents, Bool)
internSegIO sb off len tbl dirty = do
  (i, mt) <- internBytes sb.buf off len tbl
  case mt of
    Nothing => pure (i, tbl, dirty)
    Just t' => pure (i, t', True)

internDotSepIO : SourceBytes -> (off, len : Nat) -> Idents -> Bool ->
                 IO ((Namespace, Ident), Idents, Bool)
internDotSepIO sb off len tbl0 dirty0 = go [<] off off len tbl0 dirty0
  where
    go : SnocList Ident -> (segStart, cur, rem : Nat) -> Idents -> Bool ->
         IO ((Namespace, Ident), Idents, Bool)
    go segs segStart cur Z tbl dirty = do
      (lastId, tbl', dirty') <- internSegIO sb (cast segStart) (cast (minus cur segStart)) tbl dirty
      pure ((nsOf (segs <>> []), lastId), tbl', dirty')
    go segs segStart cur (S r) tbl dirty =
      if peekByte sb.bytes cur == 46 -- '.'
        then do
          (segId, tbl', dirty') <- internSegIO sb (cast segStart) (cast (minus cur segStart)) tbl dirty
          go (segs :< segId) (S cur) (S cur) r tbl' dirty'
        else go segs segStart (S cur) r tbl dirty

internTapeIO : OriginDesc -> (raw : RawTokenTape) -> Idents ->
               IO (TokenTape raw.count, SourceSpelling, Idents, Bool)
internTapeIO orig raw tbl0 = do
  accRef <- newIORef (MkInternAcc tbl0 False empty [] [] 0 [<] 0 [<])
  auxVec <- tabulateIO [<raw.count] (\[<f] => step accRef f)
  acc <- readIORef accRef
  let idList = acc.idList <>> []
      dsList = acc.dsList <>> []
      tape : TokenTape raw.count =
        MkTokenTape raw.tags auxVec raw.byteOff raw.startLC raw.endLC raw.src
                    (length idList) (fromList idList)
                    (length dsList) (fromList dsList)
                    raw.biCount raw.bigIntPool raw.dbCount raw.doublePool
      spelling = MkSourceSpelling (reverse acc.spelt) (reverse acc.holes)
  pure (tape, spelling, acc.idents, acc.dirty)
  where
    step : IORef InternAcc -> Fin raw.count -> IO Bits32
    step accRef f =
      let tag = index1 raw.tags f
          ax  = index1 raw.aux f
      in if tag == TOK_IDENT then do
           acc <- readIORef accRef
           let off = index1 raw.byteOff f
           (i, tbl', dirty') <- internSegIO raw.src (cast off) (cast ax) acc.idents acc.dirty
           let poolIdx : Bits32 = cast acc.idCount
           writeIORef accRef $ recordSpelling i
             ({ idents := tbl', dirty := dirty'
              , idCount := S acc.idCount
              , idList $= (:< i) } acc)
           pure poolIdx
         else if tag == TOK_HOLE then do
           acc <- readIORef accRef
           let off = index1 raw.byteOff f
           (h, tbl', dirty') <- internSegIO raw.src (cast off) (cast ax) acc.idents acc.dirty
           let poolIdx : Bits32 = cast acc.idCount
               b = boundsAt raw f
               fc = MkFC orig (startBounds b) (endBounds b)
           writeIORef accRef
             ({ idents := tbl', dirty := dirty'
              , holes $= ((h, fc) ::)
              , idCount := S acc.idCount
              , idList $= (:< h) } acc)
           pure poolIdx
         else if tag == TOK_DOT_IDENT || tag == TOK_SYMBOL then do
           acc <- readIORef accRef
           let off = index1 raw.byteOff f
           (i, tbl', dirty') <- internSegIO raw.src (cast off) (cast ax) acc.idents acc.dirty
           let poolIdx : Bits32 = cast acc.idCount
           writeIORef accRef
             ({ idents := tbl', dirty := dirty'
              , idCount := S acc.idCount
              , idList $= (:< i) } acc)
           pure poolIdx
         else if tag == TOK_DOT_SEP then do
           acc <- readIORef accRef
           let off = index1 raw.byteOff f
           ((ns, lastId), tbl', dirty') <- internDotSepIO raw.src (cast off) (cast ax) acc.idents acc.dirty
           let poolIdx : Bits32 = cast acc.dsCount
           writeIORef accRef $ recordSpelling lastId
             ({ idents := tbl', dirty := dirty'
              , dsCount := S acc.dsCount
              , dsList $= (:< (ns, lastId)) } acc)
           pure poolIdx
         else
           pure ax

------------------------------------------------------------------------------
-- Public parser entry points (`runParserBytes` + `runParserTo` + `runParser`)
------------------------------------------------------------------------------

runRawTape : {auto c : Ref Ctxt Defs} -> {0 e : Bool} ->
             (origin : OriginDesc) -> RawTokenTape ->
             ({n : Nat} -> PRead n -> (0 acc : Accessible LT n) -> (1 st : PState n n) -> PRes n e n (ParseTree -> Maybe ty)) ->
             Core (Either Error (List Warning, List PragmaUse, SourceSpelling, ty))
runRawTape origin raw rule =
  case firstRefusedPragma origin raw of
    Just err => pure (Left err)
    Nothing => do
      defs <- get Ctxt
      let idsRef = defs.gamma.idents
      tbl0 <- get Interned @{idsRef}
      (tape, spelling, tbl', dirty) <- coreLift (internTapeIO origin raw tbl0)
      when dirty (put Interned @{idsRef} tbl')
      pure $ do
        (ws, uses, tree, reader) <- mapFst (fromParsingErrors origin) $
          runCursor tape origin (\env, acc, st => rule env acc st)
        let Just parsed = reader tree
          | Nothing => Left (InternalError "A parse tree decodes to no syntax")
        let warns = ws <&> \(mb, warn) =>
                      let mkFC = \b => MkFC origin (startBounds b) (endBounds b)
                      in ParserWarning (maybe EmptyFC mkFC mb) warn
        pure (warns, uses, spelling, parsed)

||| Lex and parse directly from pre-read `SourceBytes` (zero extra disk reads
||| or UTF-8 re-encoding on non-literate `.idr` files!).
export
runParserBytes : {auto c : Ref Ctxt Defs} -> {0 e : Bool} ->
                 (origin : OriginDesc) ->
                 Maybe LiterateStyle ->
                 (stopOnColon : Bool) ->
                 SourceBytes ->
                 ({n : Nat} -> PRead n -> (0 acc : Accessible LT n) -> (1 st : PState n n) -> PRes n e n (ParseTree -> Maybe ty)) ->
                 Core (Either Error (List Warning, List PragmaUse, SourceSpelling, ty))
runParserBytes origin Nothing stopOnColon sb rule =
  case lexSourceBytes stopOnColon sb of
    Left err  => pure (Left (fromLexError origin err))
    Right raw => runRawTape origin raw rule
runParserBytes origin (Just lit) stopOnColon sb rule =
  let str = sliceUtf8 sb 0 (cast sb.len) in
  case unlit (Just lit) str of
    Left err => pure (Left (fromLitError origin err))
    Right code =>
      case lexStringDFA stopOnColon code of
        Left err  => pure (Left (fromLexError origin err))
        Right raw => runRawTape origin raw rule

||| Lex and parse from a `String`, optionally stopping at the first top-level `':'`.
export
runParserTo : {auto c : Ref Ctxt Defs} -> {0 e : Bool} ->
              (origin : OriginDesc) ->
              Maybe LiterateStyle ->
              (stopOnColon : Bool) ->
              String ->
              ({n : Nat} -> PRead n -> (0 acc : Accessible LT n) -> (1 st : PState n n) -> PRes n e n (ParseTree -> Maybe ty)) ->
              Core (Either Error (List Warning, List PragmaUse, SourceSpelling, ty))
runParserTo origin lit stopOnColon str rule =
  case unlit lit str of
    Left err => pure (Left (fromLitError origin err))
    Right code =>
      case lexStringDFA stopOnColon code of
        Left err  => pure (Left (fromLexError origin err))
        Right raw => runRawTape origin raw rule

export
runParser : {auto c : Ref Ctxt Defs} -> {0 e : Bool} ->
            (origin : OriginDesc) -> Maybe LiterateStyle -> String ->
            ({n : Nat} -> PRead n -> (0 acc : Accessible LT n) -> (1 st : PState n n) -> PRes n e n (ParseTree -> Maybe ty)) ->
            Core (Either Error (List Warning, List PragmaUse, SourceSpelling, ty))
runParser origin lit = runParserTo origin lit False
