-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Non-recursive delimited/keyword expression parsers (strings, tuples,
||| brackets, lists, binders, pi-types, lam, let, case, if, do, record update).
module Idris.Parser.ExprAtom

import Idris.Parser.Common
import Parser.Rule.Source

%default total

%hide Core.Core.(>>)
%hide Core.Core.(>>=)
%hide Core.Core.pure
%hide Core.Core.(<*>)
%hide Core.Core.traverse
%hide Core.Core.map

isValidPatternVar : Name -> Bool
isValidPatternVar (UN un) = isPatternVariable un
isValidPatternVar _       = False

-- --------------------------------------------------------------------------
-- Shared brace-info helpers (used by both ExprAtom and Decl)
-- --------------------------------------------------------------------------

export
parseDefImplicitField : IndentInfo -> LtRule True (PiInfo PTerm)
parseDefImplicitField indents = P.do
  gKw KwDefault
  gCommit
  tm <- gSimple indents
  P.pure (DefImplicit tm)

||| After the `{` of a binder: `auto`, `default e`, or plain implicit.
||| `commitOpen = False` keeps `{ x := 1 }` record updates backtrackable.
export
parseBraceInfo : (commitOpen : Bool) -> IndentInfo -> LtRule False (PiInfo PTerm)
parseBraceInfo commitOpen indents = P.do
  if commitOpen then gCommit else P.pure ()
  gOpt Implicit $ P.do
    t <- gPeekTag
    if t == TOK_KW_AUTO then gMap (const AutoImplicit) gStep
      else parseDefImplicitField indents

||| `{ auto/default/implicit ... }` body around `body`.
export
bracedWithInfo : (commitOpen : Bool) -> IndentInfo ->
                 (PiInfo PTerm -> LtRule True a) -> AnyRule True a
bracedWithInfo commitOpen indents body =
  gCurly $ P.do
    info <- parseBraceInfo commitOpen indents
    body info

-- --------------------------------------------------------------------------
-- String literals and interpolation
-- --------------------------------------------------------------------------

parseInterpBlock : ParseOpts -> IndentInfo -> LtRule True PTerm
parseInterpBlock q indents = P.do
  gLift parseInterpBegin
  e <- gMustWork (gExpr q indents)
  gMustWork (gLift parseInterpEnd)
  P.pure e

parseStrPieces : ParseOpts -> IndentInfo -> LtRule False (List (WithBounds (Either PTerm (List1 String))))
parseStrPieces q indents =
  gMany (gWithBounds (gAltEither (parseInterpBlock q indents) (gLift parseStrLitLines)))

export
parseSinglelineStr : ParseOpts -> IndentInfo -> LeRule True PTerm
parseSinglelineStr q indents =
  gLocated (\fc, (h, ps) => PString fc h ps) $ P.do
    begin <- gWithBounds (gLift parseStrBegin)
    xs <- parseStrPieces q indents
    orig <- gOrigin
    case traverse (toPStr orig) xs of
      Left err    => gFatalLoc begin.bounds err
      Right pstrs => P.do
        gLift parseStrEnd
        P.pure (begin.val, pstrs)
  where
    toPStr : OriginDesc -> WithBounds (Either PTerm (List1 String)) -> Either String PStr
    toPStr orig x = case x.val of
      Right (str ::: []) => Right (StrLiteral (boundToFC orig x) str)
      Right (_ ::: _)    => Left "Multi-line string is expected to begin with \"\"\""
      Left tm            => Right (StrInterp (boundToFC orig x) tm)

export
parseMultilineStr : ParseOpts -> IndentInfo -> LeRule True PTerm
parseMultilineStr q indents =
  gLocated (\fc, (h, col, ls) => PMultiline fc h (fromInteger $ cast col) ls) $ P.do
    hashtag <- gLift parseMultilineBegin
    xs <- parseStrPieces q indents
    pos <- gPos
    col <- gStartCol pos
    gLift parseStrEnd
    orig <- gOrigin
    P.pure (hashtag, col, toLines orig xs [<] [<])
  where
    toLines : OriginDesc -> List (WithBounds (Either PTerm (List1 String))) ->
              SnocList PStr -> SnocList (List PStr) -> List (List PStr)
    toLines _ [] line accL = accL <>> [line <>> []]
    toLines orig (x :: xs) line accL = case x.val of
      Left tm            => toLines orig xs (line :< StrInterp (boundToFC orig x) tm) accL
      Right (str ::: []) => toLines orig xs (line :< StrLiteral (boundToFC orig x) str) accL
      Right (str ::: strs@(_ :: _)) =>
        let fc = boundToFC orig x in
        toLines orig xs [< StrLiteral fc (last strs)]
          (accL :< (line <>> [StrLiteral fc str]) <>< map (\s' => [StrLiteral fc s']) (init strs))

-- --------------------------------------------------------------------------
-- Dependent pairs, tuples, and parenthesized expressions
-- --------------------------------------------------------------------------

dpairTypeWith :
    {0 bound, rem : Nat} ->
    ({0 r : Nat} -> WithBounds () -> (0 _ : LT r rem) -> (0 _ : LT r bound) -> PState r -> IO (PRes True r PTerm)) ->
    WithBounds t -> IndentInfo -> PRead ->
    Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem PTerm)
dpairTypeWith parseRest start indents env rec lt st =
  andThen StepSame (withBounds env st (\s =>
    andThen StepSame (parseUserName env s) $ \lt1, s, x =>
    andThen lt1 (expectSym SymColon env s) $ \lt1, s, _ =>
    andThen lt1 (rec.call env (ltLe (stepLte lt1) lt) (NTType pdef indents) s) $ \lt1, s, ty =>
    Prelude.pure (DOk lt1 s (x, ty)))) $ \lt1, st, loc =>
  andThen lt1 (withBounds env st (expectSym SymStarStar env)) $ \lt1, st, op =>
  andThen lt1 (withBounds env st (\s =>
    altIO s (parseRest (ignore loc) (stepLt lt1) (ltLe (stepLte lt1) lt))
          (rec.call env (ltLe (stepLte lt1) lt) (NTType pdef indents)))) $ \lt1, st, rest =>
  let (x, ty) = loc.val
      fc = boundToFC env.origin (mergeBounds start rest)
  in Prelude.pure (DOk lt1 st (PDPair fc (boundToFC env.origin op) (PRef (boundToFC env.origin loc) x) ty rest.val))

||| What follows a `**`: `x : ty ** rest`, `e ** rest`, or the last component alone.
parseNestedDpair : WithBounds t -> IndentInfo -> PRead ->
                   {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) ->
                   PState rem -> IO (PRes True rem PTerm)
parseNestedDpair start indents env rec lt st = go (stepAcc rec.acc lt) (ignore start) lt st
  where
    go : {0 cur : Nat} -> (0 _ : Accessible LT cur) -> WithBounds () -> (0 ltC : LT cur bound) ->
         PState cur -> IO (PRes True cur PTerm)
    go (Access recG) stB ltC s =
      altIO s
        (dpairTypeWith (\locB, ltStep, ltR, s' => go (recG _ ltStep) locB ltR s') stB indents env rec ltC)
        (\s0 =>
          andThen StepSame (rec.call env ltC (NTExpr pdef indents) s0) $ \lt1, s1, l => Prelude.do
          t <- tapeTagIO env.tape (dsPos s1)
          -- Before an arrow stands the domain of a type, which `dpairTypeWith` reads as one.
          if t == TOK_SYM_ARROW || t == TOK_SYM_FAT_ARROW then failExp (ExpSym SymParenClose) env s1
            else if t /= TOK_SYM_STAR_STAR then Prelude.pure (DOk lt1 s1 l)
            else
              andThen lt1 (stepTokenWithBounds env s1) $ \lt2, s2, loc =>
              andThen lt2 (withBounds env s2 (go (recG _ (stepLt lt2)) (ignore loc) (ltLe (stepLte lt2) ltC))) $ \lt3, s3, rest =>
              let fc = boundToFC env.origin (mergeBounds stB rest) in
              Prelude.pure (DOk lt3 s3 (PDPair fc (boundToFC env.origin loc) l (PImplicit fc) rest.val)))

parseNonEmptyTuple : WithBounds t -> IndentInfo -> PTerm -> LtRule True PTerm
parseNonEmptyTuple s indents e = P.do
  vals <- gSome $ P.do
    b <- gWithBounds (gSym SymComma)
    mexp <- gOptMaybe (gType pdef indents)
    orig <- gOrigin
    P.pure (boundToFC orig b, mexp)
  gContinueWith indents SymParenClose
  let comps = map mkComp (numbered vals)
      terms = map (either id id . snd) comps
      lefts = e :: init terms
      fcs   = forget (map fst comps)
      pairs = foldr (\(fc, l), acc => PPair fc l acc) (last terms) (zip fcs lefts)
      vars  = mapMaybe (\(fc, c) => MkPair fc <$> getRight c) (forget comps)
  P.pure (foldr (\(fc, v), acc => let vfc = virtualiseFC fc in PLam vfc top Explicit v (PInfer vfc) acc) pairs vars)
  where
    numberedFrom : Int -> List (FC, Maybe PTerm) -> List (FC, Either PTerm Int)
    numberedFrom _ [] = []
    numberedFrom i ((fc, Just c) :: cs) = (fc, Left c) :: numberedFrom i cs
    numberedFrom i ((fc, Nothing) :: cs) = (fc, Right i) :: numberedFrom (i + 1) cs

    numbered : List1 (FC, Maybe PTerm) -> List1 (FC, Either PTerm Int)
    numbered ((fc, Just c) ::: cs) = (fc, Left c) ::: numberedFrom 0 cs
    numbered ((fc, Nothing) ::: cs) = (fc, Right 0) ::: numberedFrom 1 cs

    mkComp : (FC, Either PTerm Int) -> (FC, Either PTerm PTerm)
    mkComp (fc, Left c)  = (fc, Left c)
    mkComp (fc, Right i) = (fc, Right (PRef fc (MN (known K__infixTupleSection) i)))

parseTuple : WithBounds t -> IndentInfo -> PTerm -> LtRule True PTerm
parseTuple s indents e = P.do
  t <- gPeekTag
  if t == TOK_SYM_COMMA then parseNonEmptyTuple s indents e
    else P.do
      end <- gWithBounds (gContinueWith indents SymParenClose)
      orig <- gOrigin
      P.pure (PBracketed (boundToFC orig (mergeBounds s end)) e)

export
parseBracketedExpr : WithBounds t -> IndentInfo -> LtRule True PTerm
parseBracketedExpr s indents = P.do
  pos <- gPos
  t <- gPeekTag
  orig <- gOrigin
  if t == TOK_SYM_PAREN_CLOSE then P.do
      b <- gWithBounds (gContinueWith indents SymParenClose)
      P.pure (PUnit (boundToFC orig (mergeBounds s b)))
    else if t == TOK_SYM_COMMA then P.do
      -- Left tuple section `(, b)`
      lc <- gPeek (\env, p => tapeStartLCIO env.tape p)
      let here = unpackPos lc
          fc = MkFC orig here here
          var = PRef fc (MN (known K__leftTupleSection) 0)
      ts <- parseNonEmptyTuple s indents var
      P.pure (PLam fc top Explicit var (PInfer fc) ts)
    else if t == TOK_SYMBOL || t == TOK_SYM_BACKQUOTE then
      gAlt
        (P.do
          b <- gWithBounds $ P.do
            op <- gWithFC (gLift parseIOperator)
            e <- gExpr pdef indents
            gContinueWith indents SymParenClose
            P.pure (op, e)
          let (op, e) = b.val
          P.pure (PSectionL (boundToFC orig (mergeBounds s b)) op e))
        (parseBracketedGeneral s indents)
    else if t == TOK_DOT_IDENT then
      gAlt
        (P.do
          b <- gWithBounds (gMap forget (gSome (gWithBounds (gLift parsePostfixProj))))
          gSym SymParenClose
          P.pure (PPostfixAppPartial (boundToFC orig b) (map (\p => (boundToFC orig p, p.val)) b.val)))
        (parseBracketedGeneral s indents)
    else if t == TOK_IDENT then P.do
      t1 <- gPeekTagAt (pos + 1)
      if t1 == TOK_SYM_COLON then
        gAlt
          (\env, rec, lt, st =>
            andThen StepSame (dpairTypeWith (\locB, _, ltR, s' => parseNestedDpair locB indents env rec ltR s') s indents env rec (stepLt lt) st) $ \lt1, s3, dp =>
            andThen lt1 (expectSym SymParenClose env s3) $ \lt2, s4, _ =>
            Prelude.pure (DOk lt2 s4 dp))
          (parseBracketedGeneral s indents)
        else parseBracketedGeneral s indents
    else parseBracketedGeneral s indents
  where
    parseBracketedGeneral : WithBounds t -> IndentInfo -> LtRule True PTerm
    parseBracketedGeneral sB ind = P.do
      e <- gType pdef ind
      t2 <- gPeekTag
      orig <- gOrigin
      if t2 == TOK_SYM_STAR_STAR then P.do
          loc <- gStepBounds
          rest <- gWithBounds $ P.do
            r <- (\env, rec, lt, st => parseNestedDpair loc ind env rec (stepLt lt) st)
            gSym SymParenClose
            P.pure r
          let fc = boundToFC orig (mergeBounds sB rest)
          P.pure (PDPair fc (boundToFC orig loc) e (PImplicit fc) rest.val)
        else if t2 == TOK_SYMBOL || t2 == TOK_SYM_BACKQUOTE then P.do
          opB <- gWithBounds $ P.do
            op <- gWithFC (gLift parseIOperator)
            gSym SymParenClose
            P.pure op
          P.pure (PSectionR (boundToFC orig (mergeBounds sB opB)) e opB.val)
        else parseTuple sB ind e

-- --------------------------------------------------------------------------
-- Binders, pi-types, and forall
-- --------------------------------------------------------------------------

parseBindList : IndentInfo -> LtRule True (List (RigCount, WithBounds PTerm, PTerm, PiInfo PTerm))
parseBindList indents = gMap forget (gSepBy1 SymComma parseOne)
  where
    parseBindInner : PiInfo PTerm -> LtRule True (RigCount, WithBounds PTerm, PTerm, PiInfo PTerm)
    parseBindInner icit = P.do
      rig <- gLift parseMultiplicity
      pat <- gWithBounds (gSimple indents)
      t3 <- gPeekTag
      if t3 == TOK_SYM_COLON then gWeaken $ P.do
          gStep
          ty <- gOp pdef indents
          P.pure (rig, pat, ty, icit)
        else P.do
          orig <- gOrigin
          P.pure (rig, pat, PInfer (boundToFC orig pat), icit)

    parseOne : LtRule True (RigCount, WithBounds PTerm, PTerm, PiInfo PTerm)
    parseOne = gAlt (parseBindInner Explicit) (gCurly (parseBindInner Implicit))

export
parsePiBindListName : IndentInfo -> LtRule True (RigCount, List1 (WithFC Name), PTerm)
parsePiBindListName indents = P.do
  rig <- gLift parseMultiplicity
  ns <- gSepBy1 SymComma (gWithFC parseBinderName)
  gSym SymColon
  ty <- gType pdef indents
  gCheck (checkAtEnd indents)
  P.pure (rig, ns, ty)
  where
    parseBinderName : AnyRule True Name
    parseBinderName = P.do
      t <- gPeekTag
      if t == TOK_SYM_UNDERSCORE then gMap (const (UN Underscore)) gStep
        else gLift parseUserName

public export
data PiForm = ExplicitPi | AutoPi | DefaultPi | ImplicitPi

export
parsePiForm : PiForm -> IndentInfo -> LeRule True PTerm
parsePiForm form indents =
  gLocated (\fc, (info, (rig, nms, ty), scope) =>
    NewPi (MkFCVal fc (MkPBinderScope (MkPBinder info (MkBasicMultiBinder rig nms ty)) scope))) $ P.do
      bs <- gWithBounds parseHead
      info <- gMustWorkBecause bs.bounds (arrowErr form) (parseArrow form (fst bs.val))
      scope <- gMustWork (gType pdef indents)
      P.pure (info, snd bs.val, scope)
  where
    arrowErr : PiForm -> String
    arrowErr ExplicitPi = "Cannot return a named argument"
    arrowErr AutoPi     = "Cannot return an auto implicit argument"
    arrowErr DefaultPi  = "Cannot return a default implicit argument"
    arrowErr ImplicitPi = "Cannot return an implicit argument"

    parseArrow : PiForm -> PiInfo PTerm -> AnyRule True (PiInfo PTerm)
    parseArrow ExplicitPi _    = gLift parseBindSymbol
    parseArrow _          info = gMap (const info) (gSym SymArrow)

    parseHead : LeRule True (PiInfo PTerm, (RigCount, List1 (WithFC Name), PTerm))
    parseHead = case form of
      ExplicitPi => gMap (MkPair Explicit) (gParens (parsePiBindListName indents))
      ImplicitPi => gMap (MkPair Implicit) (gCurly (parsePiBindListName indents))
      AutoPi => gCurly $ P.do
        gKw KwAuto
        gCommit
        bs <- parsePiBindListName indents
        P.pure (AutoImplicit, bs)
      DefaultPi => gCurly $ P.do
        tm <- parseDefImplicitField indents
        bs <- parsePiBindListName indents
        P.pure (tm, bs)

export
parseForall : IndentInfo -> LeRule True PTerm
parseForall indents =
  gLocated (\fc, v => Forall (MkFCVal fc v)) $ P.do
    gKw KwForall
    ns <- gSepBy1 SymComma (gWithFC (gLift parseUserName))
    dotLoc <- gPeekBounds
    gMustWorkBecause dotLoc "Expected ',' or '.'" (gLift (parseExactSymbol KDot))
    scope <- gMustWork (gType pdef indents)
    P.pure (ns, scope)

-- --------------------------------------------------------------------------
-- Case alternatives, let, case, if, record updates, rewrite, do, lambdas
-- --------------------------------------------------------------------------

parseCaseAlt : IndentInfo -> LtRule True PClause
parseCaseAlt indents = P.do
  sPos <- gPos
  lhs <- gOp plhs indents
  t2 <- gPeekTag
  if t2 == TOK_SYM_FAT_ARROW then P.do
      gStep
      gCheck (mustContinue indents Nothing)
      rhs <- gType pdef indents
      gCheck (checkAtEnd indents)
      fc <- gSpanFC sPos
      P.pure (MkPatClause fc lhs rhs [])
    else if t2 == TOK_KW_IMPOSSIBLE then P.do
      gStep
      gCheck (checkAtEnd indents)
      fc <- gSpanFC sPos
      P.pure (MkImpossible fc lhs)
    else gFatal "Expected '=>' or 'impossible'"

parsePatAlt : IndentInfo -> LtRule True PClause
parsePatAlt indents = P.do
  gSym SymBar
  parseCaseAlt indents

parseOptType : IndentInfo -> LtRule False (Maybe PTerm)
parseOptType indents = P.do
  t <- gPeekTag
  if t /= TOK_SYM_COLON then P.pure Nothing
    else gWeaken $ P.do
      gStep
      ty <- gType (pnoeq pdef) indents
      P.pure (Just ty)

record LetBinder where
  constructor MkLetBinder
  letUsage     : RigCount
  letPattern   : PTerm
  letBoundType : PTerm
  letBoundTerm : PTerm
  letUnhappy   : List PClause

letGroups : List1 (WithBounds (Either LetBinder (List PDecl))) ->
            List (WithBounds (Either LetBinder (List PDecl)))
letGroups blocks = foldl add [] (reverse (forget blocks))
  where
    add : List (WithBounds (Either LetBinder (List PDecl))) ->
          WithBounds (Either LetBinder (List PDecl)) ->
          List (WithBounds (Either LetBinder (List PDecl)))
    add [] item = [item]
    add (next :: rest) item = case (item.val, next.val) of
      (Right ds, Right later) => (Right (ds ++ later) <$ mergeBounds item next) :: rest
      _ => item :: next :: rest

mkLets : OriginDesc -> List1 (WithBounds (Either LetBinder (List PDecl))) -> PTerm -> PTerm
mkLets origin blocks scope = foldl bind scope (reverse (letGroups blocks))
  where
    bind : PTerm -> WithBounds (Either LetBinder (List PDecl)) -> PTerm
    bind inner item =
      let fc = virtualiseFC (boundToFC origin item) in
      case item.val of
        Left (MkLetBinder rig pat ty val alts) => PLet fc rig pat ty val inner alts
        Right ds => PLocal fc ds inner

mkDoLets : OriginDesc -> List1 (WithBounds (Either LetBinder (List PDecl))) -> List PDo
mkDoLets origin blocks = map act (letGroups blocks)
  where
    letBound : FC -> RigCount -> PTerm -> PTerm -> PTerm -> List PClause -> PDo
    letBound fc rig (PRef fc' (UN un)) ty val [] =
      if isPatternVariable un then DoLet fc fc' (UN un) rig ty val
      else DoLetPat fc (PRef fc' (UN un)) ty val []
    letBound fc rig (PImplicit fc') ty val [] = DoLet fc fc' (UN Underscore) rig ty val
    letBound fc rig pat ty val alts = DoLetPat fc pat ty val alts

    act : WithBounds (Either LetBinder (List PDecl)) -> PDo
    act item =
      let fc = boundToFC origin item in
      case item.val of
        Left (MkLetBinder rig pat ty val alts) => letBound fc rig pat ty val alts
        Right ds => DoLetLocal fc ds

parseLetBlock : IndentInfo -> LtRule True (WithBounds (Either LetBinder (List PDecl)))
parseLetBlock indents = gWithBounds (gAltEither parseLetBinder parseLetDecl)
  where
    parseLetBinder : LtRule True LetBinder
    parseLetBinder = P.do
      sb <- gWithBounds $ P.do
        rig <- gLift parseMultiplicity
        pat <- gExpr plhs indents
        P.pure (rig, pat)
      let (rig, pat) = sb.val
      mty <- parseOptType indents
      gAlt (gSym SymEquals) (gSym SymAssign)
      val <- gType pnowith indents
      alts <- gBlock (\i => parsePatAlt i)
      orig <- gOrigin
      let ty = fromMaybe (PImplicit (virtualiseFC $ boundToFC orig sb)) mty
      P.pure (MkLetBinder rig pat ty val alts)

    parseLetDecl : LtRule True (List PDecl)
    parseLetDecl = gMap (\ds => collectDefs (forget ds)) (gNonEmptyBlock (\ind => gTry (gDecl ind)))

export
parseLet : IndentInfo -> LeRule True PTerm
parseLet indents = P.do
  gKw KwLet
  res <- gNonEmptyBlock (\i => parseLetBlock i)
  gCommitKw indents KwIn
  scope <- gType pdef indents
  orig <- gOrigin
  P.pure (mkLets orig res scope)

export
parseCase : IndentInfo -> LeRule True PTerm
parseCase indents = P.do
  opts <- gMany parseFnDirectOpt
  sPos <- gPos
  gKw KwCase
  scr <- gExpr pdef indents
  gMustWork (gCommitKw indents KwOf)
  alts <- gBlock (\i => parseCaseAlt i)
  fc <- gSpanFC sPos
  P.pure (PCase (virtualiseFC fc) opts scr alts)

export
parseIf : IndentInfo -> LeRule True PTerm
parseIf indents = P.do
  sPos <- gPos
  gKw KwIf
  x <- gExpr pdef indents
  gCommitKw indents KwThen
  th <- gType pdef indents
  gCommitKw indents KwElse
  el <- gType pdef indents
  gCheck (checkAtEnd indents)
  fc <- gSpanFC sPos
  P.pure (PIfThenElse fc x th el)

export
parseRecordUpdate : IndentInfo -> LeRule True PTerm
parseRecordUpdate indents = P.do
  t <- gPeekTag
  if t == TOK_KW_RECORD then
    gWarn OldRecordUpdate $
      gLocated (\fc, us => PUpdate fc (forget us)) $ P.do
        gStep
        gLe (parseUpdBody True)
    else gLocated (\fc, us => PUpdate fc (forget us)) (parseUpdBody False)
  where
    fieldName : Name -> Maybe Ident
    fieldName (UN (Basic s)) = Just s
    fieldName (UN (Field s)) = Just s
    fieldName _              = Nothing

    parseFieldPart : AnyRule True Name -> AnyRule True Ident
    parseFieldPart rule = P.do
      nm <- rule
      case fieldName nm of
        Just i  => P.pure i
        Nothing => gFail "Expected a record field name"

    parseRecFieldCompat : AnyRule True Name
    parseRecFieldCompat = P.do
      t <- gPeekTag
      if t == TOK_DOT_IDENT then gLift parsePostfixProj
        else if t == TOK_SYM_ARROW then P.do gStep; gLift parseName
        else gFailExp ExpDotIdent

    parseUpdField : Bool -> LtRule True PFieldUpdate
    parseUpdField kw = P.do
      hd <- parseFieldPart (gLift parseName)
      tl <- gMany (parseFieldPart parseRecFieldCompat)
      let setSym = if kw then SymEquals else SymAssign
      upd <- gAlt (gMap (const PSetField) (gSym setSym))
                  (gMap (const PSetFieldApp) (gSym SymUpdate))
      val <- gType plhs indents
      P.pure (upd (hd :: tl) val)

    parseUpdBody : Bool -> LeRule True (List1 PFieldUpdate)
    parseUpdBody kw = gCurly (gSepBy1 SymComma (parseUpdField kw))

export
parseRewrite : IndentInfo -> LeRule True PTerm
parseRewrite indents =
  gLocated (\fc, (rule, tm) => PRewrite fc rule tm) $ P.do
    gKw KwRewrite
    rule <- gExpr pdef indents
    gCommitKw indents KwIn
    tm <- gType pdef indents
    P.pure (rule, tm)

parseDoAct : IndentInfo -> LtRule True (List PDo)
parseDoAct indents = P.do
  pos <- gPos
  t <- gPeekTag
  if t == TOK_KW_LET then P.do
      gStep
      res <- gNonEmptyBlock (\i => parseLetBlock i)
      p3 <- gPos
      t3 <- gPeekTagAt p3
      if t3 == TOK_KW_IN then P.do
          b3 <- gPeekBoundsAt p3
          gFatalLoc b3 "Let-in not supported in do block. Did you mean (let ... in ...)?"
        else P.do
          gCheck (checkAtEnd indents)
          orig <- gOrigin
          P.pure (mkDoLets orig res)
    else if t == TOK_KW_REWRITE then P.do
      gStep
      e <- gExpr pdef indents
      gCheck (checkAtEnd indents)
      fc <- gSpanFC pos
      P.pure [DoRewrite fc e]
    else P.do
      canBind <-
        if t == TOK_IDENT || t == TOK_SYM_UNDERSCORE then P.do
            t1 <- gPeekTagAt (pos + 1)
            P.pure (t1 == TOK_SYM_LEFT_ARROW || t1 == TOK_SYM_COLON)
          else if t == TOK_INT then P.do
            t2 <- gPeekTagAt (pos + 2)
            P.pure (t2 == TOK_SYM_LEFT_ARROW || t2 == TOK_SYM_COLON)
          else P.pure False
      if canBind then gAlt parseDoBind (parseDoExpOrPat indents)
        else parseDoExpOrPat indents
  where
    parseDoBind : LtRule True (List PDo)
    parseDoBind = P.do
      sPos <- gPos
      rig <- gLift parseMultiplicity
      nm <- gWithFC $ P.do
        t' <- gPeekTag
        if t' == TOK_SYM_UNDERSCORE then gMap (const (UN Underscore)) gStep else gLift parseName
      if not (isValidPatternVar nm.val) then gFail "Not a pattern variable"
        else gWeaken $ P.do
          mty <- parseOptType indents
          gSym SymLeftArrow
          val <- gExpr pdef indents
          gCheck (checkAtEnd indents)
          fc <- gSpanFC sPos
          P.pure [DoBind fc nm.fc nm.val rig mty val]

    parseDoExpOrPat : IndentInfo -> LtRule True (List PDo)
    parseDoExpOrPat ind = P.do
      sPos <- gPos
      e <- gExpr plhs ind
      atEnd <- gPeek (\env, p => isAtEnd ind env p)
      if atEnd then P.do
          fc <- gSpanFC sPos
          P.pure [DoExp (virtualiseFC fc) e]
        else gWeaken $ P.do
          mty <- parseOptType ind
          gSym SymLeftArrow
          v <- gExpr pnowith ind
          alts <- gBlock (\i => parsePatAlt i)
          gCheck (checkAtEnd ind)
          fc <- gSpanFC sPos
          P.pure [DoBindPat (virtualiseFC fc) e mty v alts]

export
parseDoBlock : IndentInfo -> LeRule True PTerm
parseDoBlock indents =
  gLocated (\fc, (mns, acts) => PDoBlock (virtualiseFC fc) mns (concat acts)) $ P.do
    mns <- parseDoHead
    acts <- gBlock (\i => parseDoAct i)
    P.pure (mns, acts)
  where
    parseDoHead : AnyRule True (Maybe Namespace)
    parseDoHead = P.do
      t <- gPeekTag
      if t == TOK_KW_DO then gMap (const Nothing) gStep
        else P.do
          (mns, i) <- gLift parseNamespacedIdent
          if i == known Kdo then P.pure mns else gFail "Not a namespaced 'do'"

export
parseLam : IndentInfo -> LeRule True PTerm
parseLam indents = P.do
  gSym SymBackslash
  t2 <- gPeekTag
  if t2 == TOK_KW_CASE then P.do
      endCase <- gWithFC gStep
      b <- gWithFC (gMap forget (gNonEmptyBlock (\i => parseCaseAlt i)))
      P.pure (mkLamCase (virtualiseFC endCase.fc) b.fc b.val)
    else
      gAlt
        (P.do
          sPos <- gPos
          lhs <- gWithFC (gOp plhs indents)
          gKw KwImpossible
          fc <- gSpanFC sPos
          P.pure (mkLamCase lhs.fc fc [MkImpossible fc lhs.val]))
        (P.do
          binders <- parseBindList indents
          gCommitSym SymFatArrow
          gCheck (mustContinue indents Nothing)
          scope <- gType pdef indents
          orig <- gOrigin
          P.pure (foldr (\(rig, pat, ty, icit), sc =>
                           PLam (boundToFC orig pat) rig icit pat.val ty sc)
                        scope binders))
  where
    mkLamCase : FC -> FC -> List PClause -> PTerm
    mkLamCase fcCase fc alts =
      let var = PRef fcCase (MN (known Klcase) 0) in
      PLam fcCase top Explicit var (PInfer fcCase) (PCase (virtualiseFC fc) [] var alts)

-- --------------------------------------------------------------------------
-- Lists, ranges, snoc-lists, idioms, with-names, and autobind operators
-- --------------------------------------------------------------------------

parseListRange : WithBounds t -> IndentInfo -> List (WithBounds PTerm) -> LtRule True PTerm
parseListRange s indents xs = P.do
  t <- gPeekTag
  orig <- gOrigin
  if t == TOK_SYM_BRACKET_CLOSE then P.do
      b <- gWithBounds gStep
      finishRange (boundToFC orig (mergeBounds s b)) (\fc, x0, mx1 => PRangeStream fc x0 mx1)
    else P.do
      yB <- gWithBounds $ P.do
        y <- gExpr pdef indents
        gSym SymBracketClose
        P.pure y
      finishRange (boundToFC orig (mergeBounds s yB)) (\fc, x0, mx1 => PRange fc x0 mx1 yB.val)
  where
    finishRange : FC -> (FC -> PTerm -> Maybe PTerm -> PTerm) -> AnyRule False PTerm
    finishRange fc mk = case getInitRange xs of
      Left msg       => gFatal msg
      Right (x0, mx1) => P.pure (mk fc x0 mx1)

export
parseListExpr : WithBounds Int -> IndentInfo -> LtRule True PTerm
parseListExpr s indents = P.do
  t <- gPeekTag
  orig <- gOrigin
  if t == TOK_SYM_BRACKET_CLOSE then P.do
      b <- gWithBounds gStep
      let fc = boundToFC orig (mergeBounds s b)
      P.pure (PList fc fc [])
    else P.do
      hasBar <- gPeek (\env, _ => listHasCompBarIO env s.val)
      if hasBar then
        gAlt
          (P.do
            b <- gWithBounds $ P.do
              ret <- gExpr pnowith indents
              gSym SymBar
              conds <- gSepBy1 SymComma (parseDoAct indents)
              gSym SymBracketClose
              P.pure (ret, conds)
            let (ret, conds) = b.val
            P.pure (PComprehension (boundToFC orig (mergeBounds s b)) ret (concat conds)))
          (parseRegularList s indents)
        else parseRegularList s indents
  where
    parseRegularList : WithBounds Int -> IndentInfo -> LtRule True PTerm
    parseRegularList sB ind = P.do
      xs <- gOpt [] $ P.do
        hd <- gExpr pdef ind
        tl <- gMany $ P.do
          b <- gWithBounds (gSym SymComma)
          x <- gMustWork (gExpr pdef ind)
          P.pure (x <$ b)
        P.pure ((hd <$ sB) :: tl)
      t2 <- gPeekTag
      orig <- gOrigin
      if t2 == TOK_SYM_DOT_DOT then P.do
          gStep
          parseListRange sB ind xs
        else P.do
          b <- gWithBounds (gSym SymBracketClose)
          let fc = boundToFC orig (mergeBounds sB b)
              nilFC = if null xs then fc else boundToFC orig b
              elems = map (\t => (boundToFC orig t, t.val)) xs
          P.pure (PList fc nilFC elems)

export
parseSnocListExpr : WithBounds t -> IndentInfo -> LtRule True PTerm
parseSnocListExpr s indents = P.do
  xs <- gSepBy SymComma $ P.do
    x <- gExpr pdef indents
    fc <- gTokFC
    P.pure (fc, x)
  b <- gWithBounds (gSym SymBracketClose)
  orig <- gOrigin
  let fc = boundToFC orig (mergeBounds s b)
      nilFC = if null xs then fc else boundToFC orig s
  P.pure (PSnocList fc nilFC ([<] <>< xs))

export
parseIdiomExpr : IndentInfo -> LeRule True PTerm
parseIdiomExpr indents =
  gLocated (\fc, (tm, mns) => PIdiom fc mns tm) $ P.do
    mns <- gLift (parseNamespacedSymbol SymIdiom SymDotIdiom)
    tm <- gExpr pdef indents
    gSym SymIdiomClose
    P.pure (tm, mns)

export
parseWith : IndentInfo -> LeRule True PTerm
parseWith indents =
  gLocated (\fc, (ns, rhs) => PWithUnambigNames fc ns rhs) $ P.do
    gKw KwWith
    ns <- parseWithNS
    rhs <- gExpr pdef indents
    P.pure (ns, rhs)
  where
    parseWithNS : LtRule True (List (FC, Name))
    parseWithNS = P.do
      t2 <- gPeekTag
      if t2 == TOK_SYM_BRACKET then
        gBrackets (gMap (\ns => map (\nm => (nm.fc, nm.val)) (forget ns)) (gSepBy1 SymComma (gWithFC (gLift parseName))))
        else gMap (\nm => [(nm.fc, nm.val)]) (gWithFC (gLift parseName))

parseOpBinderTypes : IndentInfo -> WithBounds PTerm -> LtRule True (OperatorLHSInfo PTerm)
parseOpBinderTypes indents boundName = P.do
  t <- gPeekTag
  if t == TOK_SYM_COLON then P.do
      gStep
      ty <- gType pdef indents
      t3 <- gPeekTag
      if t3 == TOK_SYM_LEFT_ARROW then gWeaken $ P.do
          gStep
          e <- gExpr pdef indents
          P.pure (BindExplicitType boundName.val ty e)
        else P.pure (BindType boundName.val ty)
    else if t == TOK_SYM_LEFT_ARROW then P.do
      gStep
      e <- gExpr pdef indents
      P.pure (BindExpr boundName.val e)
    else gFailExp (ExpSym SymColon)

export
parseAutobindOp : ParseOpts -> IndentInfo -> LeRule True PTerm
parseAutobindOp q indents =
  gLocated (\fc, (binder, op, e) => POp fc binder op e) $ P.do
    binder <- gWithFC $ gParens $ P.do
      boundName <- gWithBounds (gExpr plhs indents)
      parseOpBinderTypes indents boundName
    gCheck (checkContinue indents)
    op <- gWithFC (gLift parseIOperator)
    gCommit
    e <- gExpr q indents
    P.pure (binder, op, e)
