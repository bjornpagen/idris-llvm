-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Source ingestion pipeline: unlit -> byte-table DFA (`RawTokenTape`) ->
||| single-pass zero-copy `internBytes` (`TokenTape`) ->
||| direct-style typed cursor parse (`ty`) -> post-parse live `SourceSpelling`
||| (excluding discarded `PFail` blocks).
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
import Core.TT
import Core.WithData
import Data.DPair
import Data.IORef
import Data.List
import Data.Nat
import Data.So
import Idris.Syntax
import Idris.Syntax.Pragmas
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
-- Single-pass zero-copy interning (`RawTokenTape` -> `TokenTape`)
------------------------------------------------------------------------------

record InternAcc where
  constructor MkInternAcc
  idents  : Idents
  dirty   : Bool
  idCount : Nat
  idList  : SnocList Ident
  dsCount : Nat
  dsList  : SnocList (Namespace, Ident)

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

internTapeIO : (rawTape : RawTokenTape) -> Idents ->
               IO (TokenTape rawTape.count, Idents, Bool)
internTapeIO rawTape tbl0 = do
  accRef <- newIORef (MkInternAcc tbl0 False 0 [<] 0 [<])
  auxVec <- tabulateIO [<rawTape.count] (\[<f] => step accRef f)
  acc <- readIORef accRef
  let idList = acc.idList <>> []
      dsList = acc.dsList <>> []
      tape : TokenTape rawTape.count =
        MkTokenTape rawTape.tags auxVec rawTape.byteOff rawTape.startLC rawTape.endLC rawTape.src
                    (length idList) (fromList idList)
                    (length dsList) (fromList dsList)
                    rawTape.biCount rawTape.bigIntPool rawTape.dbCount rawTape.doublePool
  pure (tape, acc.idents, acc.dirty)
  where
    step : IORef InternAcc -> Fin rawTape.count -> IO Bits32
    step accRef f =
      let tag = index1 rawTape.tags f
          ax  = index1 rawTape.aux f
      in if tag == TOK_IDENT || tag == TOK_HOLE || tag == TOK_DOT_IDENT || tag == TOK_SYMBOL then do
           acc <- readIORef accRef
           let off = index1 rawTape.byteOff f
           (i, tbl', dirty') <- internSegIO rawTape.src (cast off) (cast ax) acc.idents acc.dirty
           let poolIdx : Bits32 = cast acc.idCount
           writeIORef accRef
             ({ idents := tbl', dirty := dirty'
              , idCount := S acc.idCount
              , idList $= (:< i) } acc)
           pure poolIdx
         else if tag == TOK_DOT_SEP then do
           acc <- readIORef accRef
           let off = index1 rawTape.byteOff f
           ((ns, lastId), tbl', dirty') <- internDotSepIO rawTape.src (cast off) (cast ax) acc.idents acc.dirty
           let poolIdx : Bits32 = cast acc.dsCount
           writeIORef accRef
             ({ idents := tbl', dirty := dirty'
              , dsCount := S acc.dsCount
              , dsList $= (:< (ns, lastId)) } acc)
           pure poolIdx
         else
           pure ax

------------------------------------------------------------------------------
-- Post-parse live `SourceSpelling` (excludes discarded `PFail` blocks)
------------------------------------------------------------------------------

0 idxLt : {i, r, n : Nat} -> i + S r = n -> LT i n
idxLt {i} {r} eq =
  rewrite sym eq in
  rewrite sym (plusSuccRightSucc i r) in
  lteAddRight (S i)

0 stepInv : {i, r, n : Nat} -> i + S r = n -> S i + r = n
stepInv {i} {r} eq = trans (plusSuccRightSucc i r) eq

||| Closed source-position interval `[startLC, endLC]` in packed `(line, col)`
||| coordinates (`packLC`), covering a parsed `PFail` declaration whose content
||| elaborates speculatively and is always rolled back.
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

-- Every `PFail` starts with `TOK_KW_FAILING`, so a module with no such token
-- skips the AST span walk completely.
hasFailingToken : {n : Nat} -> TokenTape n -> Bool
hasFailingToken {n} tape = go 0 n Refl
  where
    go : (i, rem : Nat) -> (0 inv : i + rem = n) -> Bool
    go _ Z _ = False
    go i (S r) inv =
      if index1 tape.tags (natToFinLT i {prf = idxLt inv}) == TOK_KW_FAILING
        then True
        else go (S i) r (stepInv inv)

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

spellTape : {n : Nat} -> OriginDesc -> TokenTape n -> List FailSpan -> SourceSpelling
spellTape {n} orig tape spans0 = go 0 n Refl empty [<] [<] spans0
  where
    recordIdent : Ident -> IntMap () -> SnocList Ident -> (IntMap (), SnocList Ident)
    recordIdent i seen spelt =
      case lookup (identId i) seen of
        Just () => (seen, spelt)
        Nothing => (insert (identId i) () seen, spelt :< i)

    go : (i, rem : Nat) -> (0 inv : i + rem = n) ->
         IntMap () -> SnocList Ident -> SnocList (Ident, FC) -> List FailSpan -> SourceSpelling
    go _ Z _ _ spelt holes _ = MkSourceSpelling (spelt <>> []) (holes <>> [])
    go i (S r) inv seen spelt holes spans =
      let f   = natToFinLT i {prf = idxLt inv}
          tag = index1 tape.tags f
      in if tag == TOK_IDENT || tag == TOK_HOLE || tag == TOK_DOT_SEP then
           let ts     = index1 tape.startLC f
               te     = index1 tape.endLC f
               spans' = dropPassed ts spans
               skip   = case spans' of
                          []        => False
                          (sp :: _) => spanContains ts te sp
           in if skip then
                go (S i) r (stepInv inv) seen spelt holes spans'
              else if tag == TOK_IDENT then
                let (seen', spelt') = recordIdent (tapeIdent tape (index1 tape.aux f)) seen spelt in
                go (S i) r (stepInv inv) seen' spelt' holes spans'
              else if tag == TOK_HOLE then
                let h  = tapeIdent tape (index1 tape.aux f)
                    fc = MkFC orig (unpackPos ts) (unpackPos te)
                in go (S i) r (stepInv inv) seen spelt (holes :< (h, fc)) spans'
              else -- TOK_DOT_SEP
                let lastId = snd (tapeDotSep tape (index1 tape.aux f))
                    (seen', spelt') = recordIdent lastId seen spelt
                in go (S i) r (stepInv inv) seen' spelt' holes spans'
         else
           go (S i) r (stepInv inv) seen spelt holes spans

------------------------------------------------------------------------------
-- Public parser entry points (`runParserBytes` + `runParserTo` + `runParser`)
------------------------------------------------------------------------------

runRawTapeWith : {auto c : Ref Ctxt Defs} -> {0 e : Bool} ->
                 (origin : OriginDesc) -> RawTokenTape ->
                 (ty -> List FailSpan) ->
                 ({n : Nat} -> PRead n -> (0 acc : Accessible LT n) -> (1 st : PState n n) -> PRes n e n ty) ->
                 Core (Either Error (List Warning, List PragmaUse, SourceSpelling, ty))
runRawTapeWith origin raw failSpansOf rule =
  case firstRefusedPragma origin raw of
    Just err => pure (Left err)
    Nothing => do
      defs <- get Ctxt
      let idsRef = defs.gamma.idents
      tbl0 <- get Interned @{idsRef}
      (tape, tbl', dirty) <- coreLift (internTapeIO raw tbl0)
      when dirty (put Interned @{idsRef} tbl')
      pure $ do
        (ws, uses, parsed) <- mapFst (fromParsingErrors origin) $
          runCursor tape origin (\env, acc, st => rule env acc st)
        let spans    = if hasFailingToken tape then failSpansOf parsed else []
            liveUses = if isNil spans then uses else filter (not . pragmaInSpans spans) uses
            spelling = spellTape origin tape spans
            warns    = ws <&> \(mb, warn) =>
                         let mkFC = \b => MkFC origin (startBounds b) (endBounds b)
                         in ParserWarning (maybe EmptyFC mkFC mb) warn
        pure (warns, liveUses, spelling, parsed)

||| Lex and parse a module directly from pre-read `SourceBytes` (zero extra disk
||| reads or UTF-8 re-encoding on non-literate `.idr` files!), collecting
||| `SourceSpelling` and `PragmaUse` only from live (non-`PFail`) source.
export
runParserBytes : {auto c : Ref Ctxt Defs} -> {0 e : Bool} ->
                 (origin : OriginDesc) ->
                 Maybe LiterateStyle ->
                 (stopOnColon : Bool) ->
                 SourceBytes ->
                 ({n : Nat} -> PRead n -> (0 acc : Accessible LT n) -> (1 st : PState n n) -> PRes n e n Module) ->
                 Core (Either Error (List Warning, List PragmaUse, SourceSpelling, Module))
runParserBytes origin Nothing stopOnColon sb rule =
  case lexSourceBytes stopOnColon sb of
    Left err  => pure (Left (fromLexError origin err))
    Right raw => runRawTapeWith origin raw moduleFailSpans rule
runParserBytes origin (Just lit) stopOnColon sb rule =
  let str = sliceUtf8 sb 0 (cast sb.len) in
  case unlit (Just lit) str of
    Left err => pure (Left (fromLitError origin err))
    Right code =>
      case lexStringDFA stopOnColon code of
        Left err  => pure (Left (fromLexError origin err))
        Right raw => runRawTapeWith origin raw moduleFailSpans rule

||| Lex and parse from a `String`, optionally stopping at the first top-level `':'`.
export
runParserTo : {auto c : Ref Ctxt Defs} -> {0 e : Bool} ->
              (origin : OriginDesc) ->
              Maybe LiterateStyle ->
              (stopOnColon : Bool) ->
              String ->
              ({n : Nat} -> PRead n -> (0 acc : Accessible LT n) -> (1 st : PState n n) -> PRes n e n ty) ->
              Core (Either Error (List Warning, List PragmaUse, SourceSpelling, ty))
runParserTo origin lit stopOnColon str rule =
  case unlit lit str of
    Left err => pure (Left (fromLitError origin err))
    Right code =>
      case lexStringDFA stopOnColon code of
        Left err  => pure (Left (fromLexError origin err))
        Right raw => runRawTapeWith origin raw (const []) rule

export
runParser : {auto c : Ref Ctxt Defs} -> {0 e : Bool} ->
            (origin : OriginDesc) -> Maybe LiterateStyle -> String ->
            ({n : Nat} -> PRead n -> (0 acc : Accessible LT n) -> (1 st : PState n n) -> PRes n e n ty) ->
            Core (Either Error (List Warning, List PragmaUse, SourceSpelling, ty))
runParser origin lit = runParserTo origin lit False
