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
  gTok KwDefault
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
    if t == tagOf KwAuto then gMap (const AutoImplicit) gStep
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
  gTag TOK_INTERP_BEGIN ExpInterpBegin
  e <- gMustWork (gExpr q indents)
  gMustWork (gTag TOK_INTERP_END ExpInterpEnd)
  P.pure e

parseStrPieces : ParseOpts -> IndentInfo -> LtRule False (List (WithFC (Either PTerm (List1 String))))
parseStrPieces q indents =
  gMany (gWithFC (gAltEither (parseInterpBlock q indents) (gLift parseStrLitLines)))

export
parseSinglelineStr : ParseOpts -> IndentInfo -> LeRule True PTerm
parseSinglelineStr q indents = gSpanned $ P.do
    loc <- gPeekBounds
    hashtag <- gLift parseStrBegin
    xs <- parseStrPieces q indents
    case traverse toPStr xs of
      Left err    => gFatalLoc loc err
      Right pstrs => P.do
        gLift parseStrEnd
        P.pure (\fc => PString fc hashtag pstrs)
  where
    toPStr : WithFC (Either PTerm (List1 String)) -> Either String PStr
    toPStr x = case x.val of
      Right (str ::: []) => Right (StrLiteral x.fc str)
      Right (_ ::: _)    => Left "Multi-line string is expected to begin with \"\"\""
      Left tm            => Right (StrInterp x.fc tm)

export
parseMultilineStr : ParseOpts -> IndentInfo -> LeRule True PTerm
parseMultilineStr q indents = gSpanned $ P.do
    hashtag <- gLift parseMultilineBegin
    xs <- parseStrPieces q indents
    col <- gCol
    gLift parseStrEnd
    P.pure (\fc => PMultiline fc hashtag (fromInteger $ cast col) (toLines xs [<] [<]))
  where
    toLines : List (WithFC (Either PTerm (List1 String))) ->
              SnocList PStr -> SnocList (List PStr) -> List (List PStr)
    toLines [] line accL = accL <>> [line <>> []]
    toLines (x :: xs) line accL = case x.val of
      Left tm            => toLines xs (line :< StrInterp x.fc tm) accL
      Right (str ::: []) => toLines xs (line :< StrLiteral x.fc str) accL
      Right (str ::: strs@(_ :: _)) =>
        toLines xs [< StrLiteral x.fc (last strs)]
          (accL :< (line <>> [StrLiteral x.fc str]) <>< map (\s' => [StrLiteral x.fc s']) (init strs))

-- --------------------------------------------------------------------------
-- Dependent pairs, tuples, and parenthesized expressions
-- --------------------------------------------------------------------------

-- `x : ty ** rest`, in a pair that begins at `start`; `parseRest` is given the
-- place of `x`.
dpairTypeWith :
    {0 bound, rem : Nat} ->
    ({0 r : Nat} -> Int -> (0 _ : LT r rem) -> (0 _ : LT r bound) -> PState r -> IO (PRes True r PTerm)) ->
    (start : Int) -> IndentInfo -> PRead ->
    Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem PTerm)
dpairTypeWith parseRest start indents env rec lt st =
  let here = dsPos st in
  andThen StepSame (withFC env st (\s =>
    andThen StepSame (parseUserName env s) $ \lt1, s, x =>
    andThen lt1 (expectTok SymColon env s) $ \lt1, s, _ =>
    andThen lt1 (rec.call env (ltLe (stepLte lt1) lt) (NTType pdef indents) s) $ \lt1, s, ty =>
    Prelude.pure (DOk lt1 s (x, ty)))) $ \lt1, st, named =>
  andThen lt1 (withFC env st (expectTok SymStarStar env)) $ \lt1, st, op =>
  andThen lt1 (altIO st (parseRest here (stepLt lt1) (ltLe (stepLte lt1) lt))
                        (rec.call env (ltLe (stepLte lt1) lt) (NTType pdef indents))) $ \lt1, st, rest => Prelude.do
  fc <- spanFCIO env start (dsPos st)
  Prelude.pure (DOk lt1 st (PDPair fc op.fc (PRef named.fc (fst named.val)) (snd named.val) rest))

||| What follows a `**`: `x : ty ** rest`, `e ** rest`, or the last component alone.
parseNestedDpair : (start : Int) -> IndentInfo -> PRead ->
                   {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) ->
                   PState rem -> IO (PRes True rem PTerm)
parseNestedDpair start indents env rec lt st = go (stepAcc rec.acc lt) start lt st
  where
    go : {0 cur : Nat} -> (0 _ : Accessible LT cur) -> (start : Int) -> (0 ltC : LT cur bound) ->
         PState cur -> IO (PRes True cur PTerm)
    go (Access recG) start ltC s =
      altIO s
        (dpairTypeWith (\here, ltStep, ltR, s' => go (recG _ ltStep) here ltR s') start indents env rec ltC)
        (\s0 =>
          andThen StepSame (rec.call env ltC (NTExpr pdef indents) s0) $ \lt1, s1, l => Prelude.do
          t <- tapeTagIO env.tape (dsPos s1)
          -- Before an arrow stands the domain of a type, which `dpairTypeWith` reads as one.
          if t == tagOf SymArrow || t == tagOf SymFatArrow then failExp (ExpTok SymParenClose) env s1
            else if t /= tagOf SymStarStar then Prelude.pure (DOk lt1 s1 l)
            else
              andThen lt1 (stepToken env s1) $ \lt2, s2, op =>
              andThen lt2 (go (recG _ (stepLt lt2)) op (ltLe (stepLte lt2) ltC) s2) $ \lt3, s3, rest => Prelude.do
              fc <- spanFCIO env start (dsPos s3)
              opFC <- tokFCIO env op
              Prelude.pure (DOk lt3 s3 (PDPair fc opFC l (PImplicit fc) rest)))

-- The commas after `e` and what stands between them; where nothing does, the
-- tuple is a function of what is missing.
parseNonEmptyTuple : IndentInfo -> PTerm -> LtRule True PTerm
parseNonEmptyTuple indents e = P.do
  comps <- gSome $ P.do
    comma <- gWithFC (gTok SymComma)
    mexp <- gOptMaybe (gType pdef indents)
    P.pure (comma.fc, mexp)
  gContinueWith indents SymParenClose
  let (missing, tm) = pairs 0 e (forget comps)
  P.pure (foldr (\(fc, v), acc => let vfc = virtualiseFC fc in PLam vfc top Explicit v (PInfer vfc) acc) tm missing)
  where
    pairs : Int -> PTerm -> List (FC, Maybe PTerm) -> (List (FC, PTerm), PTerm)
    pairs _ left [] = ([], left)
    pairs i left ((fc, Just t) :: rest) = PPair fc left <$> pairs i t rest
    pairs i left ((fc, Nothing) :: rest) =
      let var = PRef fc (MN (known K__infixTupleSection) i)
          (missing, right) = pairs (i + 1) var rest
      in ((fc, var) :: missing, PPair fc left right)

||| What follows the `(` at `start`.
export
parseBracketedExpr : (start : Int) -> IndentInfo -> LtRule True PTerm
parseBracketedExpr start indents = P.do
  pos <- gPos
  t <- gPeekTag
  if t == tagOf SymParenClose then P.do
      gContinueWith indents SymParenClose
      gMap PUnit (gSpanFC start)
    else if t == tagOf SymComma then P.do
      -- Left tuple section `(, b)`
      fc <- gPeek (\env, p => (\lc => let here = unpackPos lc in MkFC env.origin here here) <$> tapeStartLCIO env.tape p)
      let var = PRef fc (MN (known K__leftTupleSection) 0)
      gMap (PLam fc top Explicit var (PInfer fc)) (parseNonEmptyTuple indents var)
    else if t == TOK_SYMBOL || t == tagOf SymBackquote then
      gAlt
        (P.do
          op <- gWithFC parseIOperator
          e <- gExpr pdef indents
          gContinueWith indents SymParenClose
          fc <- gSpanFC start
          P.pure (PSectionL fc op e))
        general
    else if t == TOK_DOT_IDENT then
      gAlt
        (P.do
          ps <- gWithFC (gSome (gWithFC (gLift parsePostfixProj)))
          gTok SymParenClose
          P.pure (PPostfixAppPartial ps.fc (map (\p => (p.fc, p.val)) (forget ps.val))))
        general
    else if t == TOK_IDENT then P.do
      t1 <- gPeekTagAt (pos + 1)
      if t1 == tagOf SymColon then
        gAlt
          (P.do
            dp <- (\env, rec, lt, st =>
              dpairTypeWith (\here, _, ltR, s' => parseNestedDpair here indents env rec ltR s') start indents env rec (stepLt lt) st)
            gTok SymParenClose
            P.pure dp)
          general
        else general
    else general
  where
    general : LtRule True PTerm
    general = P.do
      e <- gType pdef indents
      t2 <- gPeekTag
      if t2 == tagOf SymStarStar then P.do
          op <- gWithFC gStep
          rest <- (\env, rec, lt, st => parseNestedDpair op.val indents env rec (stepLt lt) st)
          gTok SymParenClose
          fc <- gSpanFC start
          P.pure (PDPair fc op.fc e (PImplicit fc) rest)
        else if t2 == TOK_SYMBOL || t2 == tagOf SymBackquote then P.do
          op <- gWithFC parseIOperator
          gTok SymParenClose
          fc <- gSpanFC start
          P.pure (PSectionR fc e op)
        else if t2 == tagOf SymComma then parseNonEmptyTuple indents e
        else P.do
          gContinueWith indents SymParenClose
          fc <- gSpanFC start
          P.pure (PBracketed fc e)

-- --------------------------------------------------------------------------
-- Binders, pi-types, and forall
-- --------------------------------------------------------------------------

parseBindList : IndentInfo -> LtRule True (List (RigCount, WithFC PTerm, PTerm, PiInfo PTerm))
parseBindList indents = gMap forget (gSepBy1 SymComma parseOne)
  where
    parseBindInner : PiInfo PTerm -> LtRule True (RigCount, WithFC PTerm, PTerm, PiInfo PTerm)
    parseBindInner icit = P.do
      rig <- parseMultiplicity
      pat <- gWithFC (gSimple indents)
      t3 <- gPeekTag
      if t3 == tagOf SymColon then gWeaken $ P.do
          gStep
          ty <- gOp pdef indents
          P.pure (rig, pat, ty, icit)
        else P.pure (rig, pat, PInfer pat.fc, icit)

    parseOne : LtRule True (RigCount, WithFC PTerm, PTerm, PiInfo PTerm)
    parseOne = gAlt (parseBindInner Explicit) (gCurly (parseBindInner Implicit))

export
parsePiBindListName : IndentInfo -> LtRule True BasicMultiBinder
parsePiBindListName indents = P.do
  rig <- parseMultiplicity
  ns <- gSepBy1 SymComma (gWithFC parseBinderName)
  gTok SymColon
  ty <- gType pdef indents
  gCheck (checkAtEnd indents)
  P.pure (MkBasicMultiBinder rig ns ty)
  where
    parseBinderName : AnyRule True Name
    parseBinderName = P.do
      t <- gPeekTag
      if t == tagOf SymUnderscore then gMap (const (UN Underscore)) gStep
        else gLift parseUserName

public export
data PiForm = ExplicitPi | AutoPi | DefaultPi | ImplicitPi

export
parsePiForm : PiForm -> IndentInfo -> LeRule True PTerm
parsePiForm form indents = gSpanned $ P.do
    head <- gWithBounds parseHead
    info <- gMustWorkBecause head.bounds (arrowErr form) (parseArrow form (fst head.val))
    scope <- gMustWork (gType pdef indents)
    P.pure (\fc => NewPi (MkFCVal fc (MkPBinderScope (MkPBinder info (snd head.val)) scope)))
  where
    arrowErr : PiForm -> String
    arrowErr ExplicitPi = "Cannot return a named argument"
    arrowErr AutoPi     = "Cannot return an auto implicit argument"
    arrowErr DefaultPi  = "Cannot return a default implicit argument"
    arrowErr ImplicitPi = "Cannot return an implicit argument"

    parseArrow : PiForm -> PiInfo PTerm -> AnyRule True (PiInfo PTerm)
    parseArrow ExplicitPi _    = parseBindSymbol
    parseArrow _          info = gMap (const info) (gTok SymArrow)

    parseHead : LeRule True (PiInfo PTerm, BasicMultiBinder)
    parseHead = case form of
      ExplicitPi => gMap (MkPair Explicit) (gParens (parsePiBindListName indents))
      ImplicitPi => gMap (MkPair Implicit) (gCurly (parsePiBindListName indents))
      AutoPi => gCurly $ P.do
        gTok KwAuto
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
    gTok KwForall
    ns <- gSepBy1 SymComma (gWithFC (gLift parseUserName))
    dotLoc <- gPeekBounds
    gMustWorkBecause dotLoc "Expected ',' or '.'" (gLift (parseExactSymbol KDot))
    scope <- gMustWork (gType pdef indents)
    P.pure (ns, scope)

-- --------------------------------------------------------------------------
-- Case alternatives, let, case, if, record updates, rewrite, do, lambdas
-- --------------------------------------------------------------------------

parseCaseAlt : IndentInfo -> LtRule True PClause
parseCaseAlt indents = gSpanned $ P.do
  lhs <- gOp plhs indents
  t2 <- gPeekTag
  if t2 == tagOf SymFatArrow then P.do
      gStep
      gCheck (mustContinue indents ExpUnexpectedEOF)
      rhs <- gType pdef indents
      gCheck (checkAtEnd indents)
      P.pure (\fc => MkPatClause fc lhs rhs [])
    else if t2 == tagOf KwImpossible then P.do
      gStep
      gCheck (checkAtEnd indents)
      P.pure (\fc => MkImpossible fc lhs)
    else gFatal "Expected '=>' or 'impossible'"

parsePatAlt : IndentInfo -> LtRule True PClause
parsePatAlt indents = P.do
  gTok SymBar
  parseCaseAlt indents

parseOptType : IndentInfo -> LtRule False (Maybe PTerm)
parseOptType indents = P.do
  t <- gPeekTag
  if t /= tagOf SymColon then P.pure Nothing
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

LetItem : Type
LetItem = WithFC (Either LetBinder (List PDecl))

letGroups : List1 LetItem -> List LetItem
letGroups blocks = foldl add [] (reverse (forget blocks))
  where
    add : List LetItem -> LetItem -> List LetItem
    add [] item = [item]
    add (next :: rest) item = case (item.val, next.val) of
      (Right ds, Right later) => MkFCVal (fromMaybe EmptyFC (mergeFC item.fc next.fc)) (Right (ds ++ later)) :: rest
      _ => item :: next :: rest

mkLets : List1 LetItem -> PTerm -> PTerm
mkLets blocks scope = foldl bind scope (reverse (letGroups blocks))
  where
    bind : PTerm -> LetItem -> PTerm
    bind inner item =
      let fc = virtualiseFC item.fc in
      case item.val of
        Left (MkLetBinder rig pat ty val alts) => PLet fc rig pat ty val inner alts
        Right ds => PLocal fc ds inner

mkDoLets : List1 LetItem -> List PDo
mkDoLets blocks = map act (letGroups blocks)
  where
    letBound : FC -> RigCount -> PTerm -> PTerm -> PTerm -> List PClause -> PDo
    letBound fc rig (PRef fc' (UN un)) ty val [] =
      if isPatternVariable un then DoLet fc fc' (UN un) rig ty val
      else DoLetPat fc (PRef fc' (UN un)) ty val []
    letBound fc rig (PImplicit fc') ty val [] = DoLet fc fc' (UN Underscore) rig ty val
    letBound fc rig pat ty val alts = DoLetPat fc pat ty val alts

    act : LetItem -> PDo
    act item = case item.val of
      Left (MkLetBinder rig pat ty val alts) => letBound item.fc rig pat ty val alts
      Right ds => DoLetLocal item.fc ds

parseLetBlock : IndentInfo -> LtRule True LetItem
parseLetBlock indents = gWithFC (gAltEither parseLetBinder parseLetDecl)
  where
    parseLetBinder : LtRule True LetBinder
    parseLetBinder = P.do
      sb <- gWithFC $ P.do
        rig <- parseMultiplicity
        pat <- gExpr plhs indents
        P.pure (rig, pat)
      let (rig, pat) = sb.val
      mty <- parseOptType indents
      gAlt (gTok SymEquals) (gTok SymAssign)
      val <- gType pnowith indents
      alts <- gBlock (\i => parsePatAlt i)
      let ty = fromMaybe (PImplicit (virtualiseFC sb.fc)) mty
      P.pure (MkLetBinder rig pat ty val alts)

    parseLetDecl : LtRule True (List PDecl)
    parseLetDecl = gMap (\ds => collectDefs (forget ds)) (gNonEmptyBlock (\ind => gTry (gDecl ind)))

export
parseLet : IndentInfo -> LeRule True PTerm
parseLet indents = P.do
  gTok KwLet
  res <- gNonEmptyBlock (\i => parseLetBlock i)
  gCommitKw indents KwIn
  gMap (mkLets res) (gType pdef indents)

export
parseCase : IndentInfo -> LeRule True PTerm
parseCase indents = P.do
  opts <- gMany parseFnDirectOpt
  sPos <- gPos
  gTok KwCase
  scr <- gExpr pdef indents
  gMustWork (gCommitKw indents KwOf)
  alts <- gBlock (\i => parseCaseAlt i)
  fc <- gSpanFC sPos
  P.pure (PCase (virtualiseFC fc) opts scr alts)

export
parseIf : IndentInfo -> LeRule True PTerm
parseIf indents = gSpanned $ P.do
  gTok KwIf
  x <- gExpr pdef indents
  gCommitKw indents KwThen
  th <- gType pdef indents
  gCommitKw indents KwElse
  el <- gType pdef indents
  gCheck (checkAtEnd indents)
  P.pure (\fc => PIfThenElse fc x th el)

export
parseRecordUpdate : IndentInfo -> LeRule True PTerm
parseRecordUpdate indents = P.do
  t <- gPeekTag
  if t == tagOf KwRecord then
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
        else if t == tagOf SymArrow then P.do gStep; gLift parseName
        else gFailExp ExpDotIdent

    parseUpdField : Bool -> LtRule True PFieldUpdate
    parseUpdField kw = P.do
      hd <- parseFieldPart (gLift parseName)
      tl <- gMany (parseFieldPart parseRecFieldCompat)
      let setSym = if kw then SymEquals else SymAssign
      upd <- gAlt (gMap (const PSetField) (gTok setSym))
                  (gMap (const PSetFieldApp) (gTok SymUpdate))
      val <- gType plhs indents
      P.pure (upd (hd :: tl) val)

    parseUpdBody : Bool -> LeRule True (List1 PFieldUpdate)
    parseUpdBody kw = gCurly (gSepBy1 SymComma (parseUpdField kw))

export
parseRewrite : IndentInfo -> LeRule True PTerm
parseRewrite indents =
  gLocated (\fc, (rule, tm) => PRewrite fc rule tm) $ P.do
    gTok KwRewrite
    rule <- gExpr pdef indents
    gCommitKw indents KwIn
    tm <- gType pdef indents
    P.pure (rule, tm)

parseDoAct : IndentInfo -> LtRule True (List PDo)
parseDoAct indents = P.do
  pos <- gPos
  t <- gPeekTag
  if t == tagOf KwLet then P.do
      gStep
      res <- gNonEmptyBlock (\i => parseLetBlock i)
      t3 <- gPeekTag
      if t3 == tagOf KwIn then gFatal "Let-in not supported in do block. Did you mean (let ... in ...)?"
        else P.do
          gCheck (checkAtEnd indents)
          P.pure (mkDoLets res)
    else if t == tagOf KwRewrite then P.do
      gStep
      e <- gExpr pdef indents
      gCheck (checkAtEnd indents)
      fc <- gSpanFC pos
      P.pure [DoRewrite fc e]
    else P.do
      canBind <-
        if t == TOK_IDENT || t == tagOf SymUnderscore then P.do
            t1 <- gPeekTagAt (pos + 1)
            P.pure (t1 == tagOf SymLeftArrow || t1 == tagOf SymColon)
          else if t == TOK_INT then P.do
            t2 <- gPeekTagAt (pos + 2)
            P.pure (t2 == tagOf SymLeftArrow || t2 == tagOf SymColon)
          else P.pure False
      if canBind then gAlt parseDoBind (parseDoExpOrPat indents)
        else parseDoExpOrPat indents
  where
    parseDoBind : LtRule True (List PDo)
    parseDoBind = gSpanned $ P.do
      rig <- parseMultiplicity
      nm <- gWithFC $ P.do
        t' <- gPeekTag
        if t' == tagOf SymUnderscore then gMap (const (UN Underscore)) gStep else gLift parseName
      if not (isValidPatternVar nm.val) then gFail "Not a pattern variable"
        else gWeaken $ P.do
          mty <- parseOptType indents
          gTok SymLeftArrow
          val <- gExpr pdef indents
          gCheck (checkAtEnd indents)
          P.pure (\fc => [DoBind fc nm.fc nm.val rig mty val])

    parseDoExpOrPat : IndentInfo -> LtRule True (List PDo)
    parseDoExpOrPat ind = gSpanned $ P.do
      e <- gExpr plhs ind
      atEnd <- gPeek (\env, p => isAtEnd ind env p)
      if atEnd then P.pure (\fc => [DoExp (virtualiseFC fc) e])
        else gWeaken $ P.do
          mty <- parseOptType ind
          gTok SymLeftArrow
          v <- gExpr pnowith ind
          alts <- gBlock (\i => parsePatAlt i)
          gCheck (checkAtEnd ind)
          P.pure (\fc => [DoBindPat (virtualiseFC fc) e mty v alts])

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
      if t == tagOf KwDo then gMap (const Nothing) gStep
        else P.do
          (mns, i) <- gLift parseNamespacedIdent
          if i == known Kdo then P.pure mns else gFail "Not a namespaced 'do'"

export
parseLam : IndentInfo -> LeRule True PTerm
parseLam indents = P.do
  gTok SymBackslash
  t2 <- gPeekTag
  if t2 == tagOf KwCase then P.do
      endCase <- gWithFC gStep
      b <- gWithFC (gMap forget (gNonEmptyBlock (\i => parseCaseAlt i)))
      P.pure (mkLamCase (virtualiseFC endCase.fc) b.fc b.val)
    else
      gAlt
        (gSpanned $ P.do
          lhs <- gWithFC (gOp plhs indents)
          gTok KwImpossible
          P.pure (\fc => mkLamCase lhs.fc fc [MkImpossible fc lhs.val]))
        (P.do
          binders <- parseBindList indents
          gCommitSym SymFatArrow
          gCheck (mustContinue indents ExpUnexpectedEOF)
          scope <- gType pdef indents
          P.pure (foldr (\(rig, pat, ty, icit), sc => PLam pat.fc rig icit pat.val ty sc) scope binders))
  where
    mkLamCase : FC -> FC -> List PClause -> PTerm
    mkLamCase fcCase fc alts =
      let var = PRef fcCase (MN (known Klcase) 0) in
      PLam fcCase top Explicit var (PInfer fcCase) (PCase (virtualiseFC fc) [] var alts)

-- --------------------------------------------------------------------------
-- Lists, ranges, snoc-lists, idioms, with-names, and autobind operators
-- --------------------------------------------------------------------------

||| What follows the `..` of the list that begins at `start`.
parseListRange : (start : Int) -> IndentInfo -> List (FC, PTerm) -> LtRule True PTerm
parseListRange start indents xs = P.do
  t <- gPeekTag
  if t == tagOf SymBracketClose then P.do
      gStep
      range PRangeStream
    else P.do
      end <- gExpr pdef indents
      gTok SymBracketClose
      range (\fc, x, next => PRange fc x next end)
  where
    range : (FC -> PTerm -> Maybe PTerm -> PTerm) -> AnyRule False PTerm
    range mk = P.do
      fc <- gSpanFC start
      case xs of
        [(_, x)]            => P.pure (mk fc x Nothing)
        [(_, x), (_, next)] => P.pure (mk fc x (Just next))
        _                   => gFatal "Invalid list range syntax"

||| What follows the `[` at `start`.
export
parseListExpr : (start : Int) -> IndentInfo -> LtRule True PTerm
parseListExpr start indents = P.do
  t <- gPeekTag
  if t == tagOf SymBracketClose then P.do
      gStep
      fc <- gSpanFC start
      P.pure (PList fc fc [])
    else P.do
      hasBar <- gPeek (\env, _ => groupHasIO env.tape
        (\t => isGroupOpen t && t /= tagOf SymIdiom && t /= tagOf SymDotIdiom) (== tagOf SymBar) start)
      if hasBar then
        gAlt
          (P.do
            ret <- gExpr pnowith indents
            gTok SymBar
            conds <- gSepBy1 SymComma (parseDoAct indents)
            gTok SymBracketClose
            fc <- gSpanFC start
            P.pure (PComprehension fc ret (concat conds)))
          regular
        else regular
  where
    regular : LtRule True PTerm
    regular = P.do
      opening <- gTokFC start
      xs <- gOpt [] $ P.do
        hd <- gExpr pdef indents
        tl <- gMany $ P.do
          comma <- gWithFC (gTok SymComma)
          x <- gMustWork (gExpr pdef indents)
          P.pure (comma.fc, x)
        P.pure ((opening, hd) :: tl)
      t2 <- gPeekTag
      if t2 == tagOf SymDotDot then P.do
          gStep
          parseListRange start indents xs
        else P.do
          closing <- gWithFC (gTok SymBracketClose)
          fc <- gSpanFC start
          P.pure (PList fc (if null xs then fc else closing.fc) xs)

||| What follows the `[<` at `start`.
export
parseSnocListExpr : (start : Int) -> IndentInfo -> LtRule True PTerm
parseSnocListExpr start indents = P.do
  xs <- gSepBy SymComma $ P.do
    x <- gExpr pdef indents
    fc <- gPos >>= gTokFC
    P.pure (fc, x)
  gTok SymBracketClose
  fc <- gSpanFC start
  opening <- gTokFC start
  P.pure (PSnocList fc (if null xs then fc else opening) ([<] <>< xs))

export
parseIdiomExpr : IndentInfo -> LeRule True PTerm
parseIdiomExpr indents =
  gLocated (\fc, (tm, mns) => PIdiom fc mns tm) $ P.do
    mns <- gLift (parseNamespacedSymbol SymIdiom SymDotIdiom)
    tm <- gExpr pdef indents
    gTok SymIdiomClose
    P.pure (tm, mns)

export
parseWith : IndentInfo -> LeRule True PTerm
parseWith indents =
  gLocated (\fc, (ns, rhs) => PWithUnambigNames fc ns rhs) $ P.do
    gTok KwWith
    ns <- parseWithNS
    rhs <- gExpr pdef indents
    P.pure (ns, rhs)
  where
    parseWithNS : LtRule True (List (FC, Name))
    parseWithNS = P.do
      t2 <- gPeekTag
      if t2 == tagOf SymBracket then
        gBrackets (gMap (\ns => map (\nm => (nm.fc, nm.val)) (forget ns)) (gSepBy1 SymComma (gWithFC (gLift parseName))))
        else gMap (\nm => [(nm.fc, nm.val)]) (gWithFC (gLift parseName))

parseOpBinderTypes : IndentInfo -> PTerm -> LtRule True (OperatorLHSInfo PTerm)
parseOpBinderTypes indents boundName = P.do
  t <- gPeekTag
  if t == tagOf SymColon then P.do
      gStep
      ty <- gType pdef indents
      t3 <- gPeekTag
      if t3 == tagOf SymLeftArrow then gWeaken $ P.do
          gStep
          e <- gExpr pdef indents
          P.pure (BindExplicitType boundName ty e)
        else P.pure (BindType boundName ty)
    else if t == tagOf SymLeftArrow then P.do
      gStep
      e <- gExpr pdef indents
      P.pure (BindExpr boundName e)
    else gFailExp (ExpTok SymColon)

export
parseAutobindOp : ParseOpts -> IndentInfo -> LeRule True PTerm
parseAutobindOp q indents =
  gLocated (\fc, (binder, op, e) => POp fc binder op e) $ P.do
    binder <- gWithFC $ gParens $ P.do
      boundName <- gExpr plhs indents
      parseOpBinderTypes indents boundName
    gCheck (checkContinue indents)
    op <- gWithFC parseIOperator
    gCommit
    e <- gExpr q indents
    P.pure (binder, op, e)
