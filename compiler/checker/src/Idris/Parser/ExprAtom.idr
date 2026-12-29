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

parseInterpBlock : ParseOpts -> IndentInfo -> PRead ->
                   {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseInterpBlock q indents env rec le st =
  andThen StepSame (parseInterpBegin env st) $ \lt, st, _ =>
  andThen lt (mustWorkIO (callExpr rec env (transitive (stepLt lt) le) q indents st)) $ \lt, st, e =>
  andThen lt (mustWorkIO (parseInterpEnd env st)) $ \lt, st, _ =>
  pure (DOk lt st e)

parseStrPieces : ParseOpts -> IndentInfo -> PRead -> {0 bound, rem : Nat} ->
                 Rec bound -> (0 lt : LT rem bound) -> PState rem ->
                 IO (PRes False rem (List (WithBounds (Either PTerm (List1 String)))))
parseStrPieces q indents env rec lt st =
  manyIO rec.acc (lteSuccLeft lt) st (\leStep, s' =>
    withBounds env s' (\s'' =>
      altEitherIO s'' (parseInterpBlock q indents env rec (lteSuccLeft (ltLe leStep lt))) (parseStrLitLines env)))

export
parseSinglelineStr : ParseOpts -> IndentInfo -> PRead ->
                     {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseSinglelineStr q indents env rec le st =
  located env st (\fc, (h, ps) => PString fc h ps) $
    andThen StepSame (withBounds env st (parseStrBegin env)) $ \lt, st, begin =>
    andThen lt (parseStrPieces q indents env rec (transitive (stepLt lt) le) st) $ \lt, st, xs =>
    case traverse toPStr xs of
      Left err    => fatalLocMsg begin.bounds err env st
      Right pstrs =>
        andThen lt (parseStrEnd env st) $ \lt, st, _ =>
        pure (DOk lt st (begin.val, pstrs))
  where
    toPStr : WithBounds (Either PTerm (List1 String)) -> Either String PStr
    toPStr x = case x.val of
      Right (str ::: []) => Right (StrLiteral (boundToFC env.origin x) str)
      Right (_ ::: _)    => Left "Multi-line string is expected to begin with \"\"\""
      Left tm            => Right (StrInterp (boundToFC env.origin x) tm)

export
parseMultilineStr : ParseOpts -> IndentInfo -> PRead ->
                    {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseMultilineStr q indents env rec le st =
  located env st (\fc, (h, col, ls) => PMultiline fc h (fromInteger $ cast col) ls) $
    andThen StepSame (parseMultilineBegin env st) $ \lt, st, hashtag =>
    andThen lt (parseStrPieces q indents env rec (transitive (stepLt lt) le) st) $ \lt, st, xs => do
      col <- tapeStartColIO env.tape (dsPos st)
      andThen lt (parseStrEnd env st) $ \lt, st, _ =>
        pure (DOk lt st (hashtag, col, toLines xs [<] [<]))
  where
    toLines : List (WithBounds (Either PTerm (List1 String))) ->
              SnocList PStr -> SnocList (List PStr) -> List (List PStr)
    toLines [] line accL = accL <>> [line <>> []]
    toLines (x :: xs) line accL = case x.val of
      Left tm            => toLines xs (line :< StrInterp (boundToFC env.origin x) tm) accL
      Right (str ::: []) => toLines xs (line :< StrLiteral (boundToFC env.origin x) str) accL
      Right (str ::: strs@(_ :: _)) =>
        let fc = boundToFC env.origin x in
        toLines xs [< StrLiteral fc (last strs)]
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
    andThen lt1 (callType rec env (ltLe (stepLte lt1) lt) pdef indents s) $ \lt1, s, ty =>
    pure (DOk lt1 s (x, ty)))) $ \lt1, st, loc =>
  andThen lt1 (withBounds env st (expectSym SymStarStar env)) $ \lt1, st, op =>
  andThen lt1 (withBounds env st (\s =>
    altIO s (parseRest (ignore loc) (stepLt lt1) (ltLe (stepLte lt1) lt))
          (callType rec env (ltLe (stepLte lt1) lt) pdef indents))) $ \lt1, st, rest =>
  let (x, ty) = loc.val
      fc = boundToFC env.origin (mergeBounds start rest)
  in pure (DOk lt1 st (PDPair fc (boundToFC env.origin op) (PRef (boundToFC env.origin loc) x) ty rest.val))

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
          andThen StepSame (callExpr rec env ltC pdef indents s0) $ \lt1, s1, l => do
          t <- tapeTagIO env.tape (dsPos s1)
          -- Before an arrow stands the domain of a type, which `dpairTypeWith` reads as one.
          if t == TOK_SYM_ARROW || t == TOK_SYM_FAT_ARROW then failExp (ExpSym SymParenClose) env s1
            else if t /= TOK_SYM_STAR_STAR then pure (DOk lt1 s1 l)
            else
              andThen lt1 (stepTokenWithBounds env s1) $ \lt2, s2, loc =>
              andThen lt2 (withBounds env s2 (go (recG _ (stepLt lt2)) (ignore loc) (ltLe (stepLte lt2) ltC))) $ \lt3, s3, rest =>
              let fc = boundToFC env.origin (mergeBounds stB rest) in
              pure (DOk lt3 s3 (PDPair fc (boundToFC env.origin loc) l (PImplicit fc) rest.val)))

parseNonEmptyTuple : WithBounds t -> IndentInfo -> PTerm -> PRead ->
                     {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseNonEmptyTuple s indents e env rec lt st =
  andThen StepSame (someIO rec.acc (lteSuccLeft lt) st (\leStep, s0 =>
    andThen StepSame (withBounds env s0 (expectSym SymComma env)) $ \lt1, s1, b =>
    andThen lt1 (optMaybeIO s1 (callType rec env (transitive (stepLt lt1) (transitive leStep (lteSuccLeft lt))) pdef indents)) $ \lt2, s2, mexp =>
    pure (DOk lt2 s2 (boundToFC env.origin b, mexp)))) $ \lt1, st, vals =>
  andThen lt1 (continueWith indents SymParenClose env st) $ \lt2, st, _ =>
  let comps = map mkComp (numbered vals)
      terms = map (either id id . snd) comps
      lefts = e :: init terms
      fcs   = forget (map fst comps)
      pairs = foldr (\(fc, l), acc => PPair fc l acc) (last terms) (zip fcs lefts)
      vars  = mapMaybe (\(fc, c) => MkPair fc <$> getRight c) (forget comps)
      res   = foldr (\(fc, v), acc => let vfc = virtualiseFC fc in PLam vfc top Explicit v (PInfer vfc) acc) pairs vars
  in pure (DOk lt2 st res)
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

parseTuple : WithBounds t -> IndentInfo -> PTerm -> PRead ->
             {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseTuple s indents e env rec lt st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_SYM_COMMA then parseNonEmptyTuple s indents e env rec lt st
    else mapRes (\end => PBracketed (boundToFC env.origin (mergeBounds s end)) e)
           (withBounds env st (continueWith indents SymParenClose env))

export
parseBracketedExpr : WithBounds t -> IndentInfo -> PRead ->
                     {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseBracketedExpr s indents env rec lt st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_SYM_PAREN_CLOSE then
    mapRes (\b => PUnit (boundToFC env.origin (mergeBounds s b)))
      (withBounds env st (continueWith indents SymParenClose env))
    else if t == TOK_SYM_COMMA then do
      -- Left tuple section `(, b)`
      lc <- tapeStartLCIO env.tape pos
      let here = unpackPos lc
          fc = MkFC env.origin here here
          var = PRef fc (MN (known K__leftTupleSection) 0)
      mapRes (\ts => PLam fc top Explicit var (PInfer fc) ts)
        (parseNonEmptyTuple s indents var env rec lt st)
    else if t == TOK_SYMBOL || t == TOK_SYM_BACKQUOTE then
      -- The first token decides which alternatives are tried
      altIO st
        -- Left section `(op e)`
        (\s0 =>
          mapRes (\b => let (op, e) = b.val in PSectionL (boundToFC env.origin (mergeBounds s b)) op e) $
            withBounds env s0 (\s1 =>
              andThen StepSame (withFC env s1 (parseIOperator env)) $ \lt1, s2, op =>
              andThen lt1 (callExpr rec env (transitive (stepLt lt1) (lteSuccLeft lt)) pdef indents s2) $ \lt2, s3, e =>
              andThen lt2 (continueWith indents SymParenClose env s3) $ \lt3, s4, _ =>
              pure (DOk lt3 s4 (op, e))))
        (parseBracketedGeneral s indents env rec lt)
    else if t == TOK_DOT_IDENT then
      altIO st
        -- `(.y.z)` postfix projection section
        (\s1 =>
          andThen StepSame (withBounds env s1 (\s2 =>
            mapRes forget (someIO rec.acc (lteSuccLeft lt) s2 (\_, s' => withBounds env s' (parsePostfixProj env))))) $ \lt1, s2, b =>
          andThen lt1 (expectSym SymParenClose env s2) $ \lt2, s3, _ =>
          pure (DOk lt2 s3 (PPostfixAppPartial (boundToFC env.origin b) (map (\p => (boundToFC env.origin p, p.val)) b.val))))
        (parseBracketedGeneral s indents env rec lt)
    else if t == TOK_IDENT then do
      t1 <- tapeTagIO env.tape (pos + 1)
      if t1 == TOK_SYM_COLON then
        altIO st
          -- Dependent pair with type annotation `(x : ty ** rest)`
          (\s2 =>
            andThen StepSame (dpairTypeWith (\locB, _, ltR, s' => parseNestedDpair locB indents env rec ltR s') s indents env rec lt s2) $ \lt1, s3, dp =>
            andThen lt1 (expectSym SymParenClose env s3) $ \lt2, s4, _ =>
            pure (DOk lt2 s4 dp))
          (parseBracketedGeneral s indents env rec lt)
        else parseBracketedGeneral s indents env rec lt st
    else
      parseBracketedGeneral s indents env rec lt st
  where
    parseBracketedGeneral : WithBounds t -> IndentInfo -> PRead ->
                            Rec bound -> (0 _ : LT rem bound) -> PState rem -> IO (PRes True rem PTerm)
    parseBracketedGeneral sB ind env' rec' lt' s2 =
      -- General `(e ** rest)` / `(e op)` / `(e, ...)` / `(e)`
      andThen StepSame (callType rec' env' lt' pdef ind s2) $ \lt1, s3, e => do
      t2 <- tapeTagIO env'.tape (dsPos s3)
      if t2 == TOK_SYM_STAR_STAR then
        andThen lt1 (stepTokenWithBounds env' s3) $ \lt2, s5, loc =>
        andThen lt2 (withBounds env' s5 (\s6 =>
          andThen StepSame (parseNestedDpair loc ind env' rec' (transitive (stepLt lt2) (lteSuccLeft lt')) s6) $ \lt3, s7, r =>
          andThen lt3 (expectSym SymParenClose env' s7) $ \lt4, s8, _ =>
          pure (DOk lt4 s8 r))) $ \lt3, s6, rest =>
        let fc = boundToFC env'.origin (mergeBounds sB rest) in
        pure (DOk lt3 s6 (PDPair fc (boundToFC env'.origin loc) e (PImplicit fc) rest.val))
        else if t2 == TOK_SYMBOL || t2 == TOK_SYM_BACKQUOTE then
          -- Right section `(e op)`
          andThen lt1 (withBounds env' s3 (\s5 =>
            andThen StepSame (withFC env' s5 (parseIOperator env')) $ \ltOp, s6, op =>
            andThen ltOp (expectSym SymParenClose env' s6) $ \ltCl, s7, _ =>
            pure (DOk ltCl s7 op))) $ \lt2, s5, opB =>
          pure (DOk lt2 s5 (PSectionR (boundToFC env'.origin (mergeBounds sB opB)) e opB.val))
        else
          andThen lt1 (parseTuple sB ind e env' rec' (transitive (stepLt lt1) (lteSuccLeft lt')) s3) $ \lt2, s5, tup =>
          pure (DOk lt2 s5 tup)

-- --------------------------------------------------------------------------
-- Binders, pi-types, and forall
-- --------------------------------------------------------------------------

parseBindList : IndentInfo -> PRead ->
                {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem ->
                IO (PRes True rem (List (RigCount, WithBounds PTerm, PTerm, PiInfo PTerm)))
parseBindList indents env rec lt st =
  mapRes forget (sepBy1IO rec.acc (lteSuccLeft lt) st (expectSym SymComma env) (\leStep, sCb => parseOne rec (ltLe leStep lt) sCb))
  where
    parseBindInner : PiInfo PTerm -> {0 r : Nat} -> {0 b : Nat} -> Rec b -> (0 _ : LT r b) ->
                     PState r -> IO (PRes True r (RigCount, WithBounds PTerm, PTerm, PiInfo PTerm))
    parseBindInner icit rec' lt' s =
      andThen StepSame (parseMultiplicity env s) $ \le1, s, rig =>
      andThen le1 (withBounds env s (callSimple rec' env (ltLe (stepLte le1) lt') indents)) $ \lt1, s, pat => do
      t3 <- tapeTagIO env.tape (dsPos s)
      if t3 == TOK_SYM_COLON then
        andThen lt1 (stepToken env s) $ \lt2, s, _ =>
        andThen lt2 (callOp rec' env (ltLe (stepLte lt2) lt') pdef indents s) $ \lt3, s, ty =>
        pure (DOk lt3 s (rig, pat, ty, icit))
        else pure (DOk lt1 s (rig, pat, PInfer (boundToFC env.origin pat), icit))

    parseOne : {0 r : Nat} -> {0 b : Nat} -> Rec b -> (0 _ : LT r b) ->
               PState r -> IO (PRes True r (RigCount, WithBounds PTerm, PTerm, PiInfo PTerm))
    parseOne rec' lt' s =
      altIO s
        (parseBindInner Explicit rec' lt')
        (\s0 => curly env s0 (\ltP, sP => parseBindInner Implicit rec' (ltLe (lteSuccLeft ltP) lt') sP))

export
parsePiBindListName : IndentInfo -> PRead ->
                      {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem ->
                      IO (PRes True rem (RigCount, List1 (WithFC Name), PTerm))
parsePiBindListName indents env rec lt st =
  andThen StepSame (parseMultiplicity env st) $ \le1, st, rig =>
  andThen le1 (sepBy1IO rec.acc (transitive (stepLte le1) (lteSuccLeft lt)) st (expectSym SymComma env)
                 (\_, s => withFC env s parseBinderName)) $ \lt1, st, ns =>
  andThen lt1 (expectSym SymColon env st) $ \lt1, st, _ =>
  andThen lt1 (callType rec env (transitive (stepLt lt1) (lteSuccLeft lt)) pdef indents st) $ \lt1, st, ty =>
  andCheck (checkAtEnd indents env st) $ \st =>
  pure (DOk lt1 st (rig, ns, ty))
  where
    parseBinderName : {0 r : Nat} -> PState r -> IO (PRes True r Name)
    parseBinderName s = do
      t <- tapeTagIO env.tape (dsPos s)
      if t == TOK_SYM_UNDERSCORE then tokenAs (UN Underscore) env s
        else parseUserName env s

public export
data PiForm = ExplicitPi | AutoPi | DefaultPi | ImplicitPi

export
parsePiForm : PiForm -> IndentInfo -> PRead ->
              {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parsePiForm form indents env rec le st =
  located env st (\fc, (info, (rig, nms, ty), scope) =>
    NewPi (MkFCVal fc (MkPBinderScope (MkPBinder info (MkBasicMultiBinder rig nms ty)) scope))) $
    andThen StepSame (withBounds env st parseHead) $ \lt, st, bs =>
    andThen lt (mustWorkBecause bs.bounds (arrowErr form) env st (parseArrow form (fst bs.val))) $ \lt, st, info =>
    andThen lt (mustWorkIO (callType rec env (transitive (stepLt lt) le) pdef indents st)) $ \lt, st, scope =>
    pure (DOk lt st (info, snd bs.val, scope))
  where
    arrowErr : PiForm -> String
    arrowErr ExplicitPi = "Cannot return a named argument"
    arrowErr AutoPi     = "Cannot return an auto implicit argument"
    arrowErr DefaultPi  = "Cannot return a default implicit argument"
    arrowErr ImplicitPi = "Cannot return an implicit argument"

    parseArrow : {0 r : Nat} -> PiForm -> PiInfo PTerm -> PState r -> IO (PRes True r (PiInfo PTerm))
    parseArrow ExplicitPi _    s = parseBindSymbol env s
    parseArrow _          info s = mapRes (const info) (expectSym SymArrow env s)

    parseHead : PState rem -> IO (PRes True rem (PiInfo PTerm, (RigCount, List1 (WithFC Name), PTerm)))
    parseHead s0 = case form of
      ExplicitPi =>
        mapRes (MkPair Explicit) (parens env s0 (\ltP, sP => parsePiBindListName indents env rec (transitive ltP le) sP))
      ImplicitPi =>
        mapRes (MkPair Implicit) (curly env s0 (\ltP, sP => parsePiBindListName indents env rec (transitive ltP le) sP))
      AutoPi =>
        curly env s0 (\ltP, s1 =>
          andThen StepSame (expectKw KwAuto env s1) $ \ltA, s2, _ =>
          andThen ltA (parsePiBindListName indents env rec (ltLe (stepLte ltA) (transitive ltP le)) (dsCommit s2)) $ \ltB, s3, bs =>
          pure (DOk ltB s3 (AutoImplicit, bs)))
      DefaultPi =>
        curly env s0 (\ltP, s1 =>
          andThen StepSame (expectKw KwDefault env s1) $ \ltD, s2, _ =>
          andThen ltD (callSimple rec env (ltLe (stepLte ltD) (transitive ltP le)) indents (dsCommit s2)) $ \ltE, s3, tm =>
          andThen ltE (parsePiBindListName indents env rec (ltLe (stepLte ltE) (transitive ltP le)) s3) $ \ltB, s4, bs =>
          pure (DOk ltB s4 (DefImplicit tm, bs)))

export
parseForall : IndentInfo -> PRead ->
              {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseForall indents env rec le st =
  located env st (\fc, v => Forall (MkFCVal fc v)) $
    andThen StepSame (expectKw KwForall env st) $ \lt, st, _ =>
    andThen lt (sepBy1IO rec.acc (transitive (stepLte lt) le) st (expectSym SymComma env)
                  (\_, s' => withFC env s' (parseUserName env))) $ \lt, st, ns => do
      dotLoc <- tapeBoundsIO env.tape (dsPos st)
      andThen lt (mustWorkBecause dotLoc "Expected ',' or '.'" env st (parseExactSymbol KDot env)) $ \lt, st, _ =>
        andThen lt (mustWorkIO (callType rec env (transitive (stepLt lt) le) pdef indents st)) $ \lt, st, scope =>
          pure (DOk lt st (ns, scope))

-- --------------------------------------------------------------------------
-- Case alternatives, let, case, if, record updates, rewrite, do, lambdas
-- --------------------------------------------------------------------------

parseCaseAlt : IndentInfo -> PRead ->
               {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem PClause)
parseCaseAlt indents env rec lt st =
  let sPos = dsPos st in
  andThen StepSame (callOp rec env lt plhs indents st) $ \lt1, st, lhs => do
  t2 <- tapeTagIO env.tape (dsPos st)
  if t2 == TOK_SYM_FAT_ARROW then
    andThen lt1 (stepToken env st) $ \lt1, st, _ =>
    andCheck (mustContinue indents Nothing env st) $ \st =>
    andThen lt1 (callType rec env (ltLe (stepLte lt1) lt) pdef indents st) $ \lt1, st, rhs =>
    andCheck (checkAtEnd indents env st) $ \st => do
      fc <- spanFCIO env sPos (dsPos st)
      pure (DOk lt1 st (MkPatClause fc lhs rhs []))
    else if t2 == TOK_KW_IMPOSSIBLE then
      andThen lt1 (stepToken env st) $ \lt1, st, _ =>
      andCheck (checkAtEnd indents env st) $ \st => do
        fc <- spanFCIO env sPos (dsPos st)
        pure (DOk lt1 st (MkImpossible fc lhs))
    else fatalMsg "Expected '=>' or 'impossible'" env st

parsePatAlt : IndentInfo -> PRead ->
              {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem PClause)
parsePatAlt indents env rec lt st =
  andThen StepSame (expectSym SymBar env st) $ \lt1, st, _ =>
  andThen lt1 (parseCaseAlt indents env rec (transitive (stepLt lt1) (lteSuccLeft lt)) st) $ \lt2, st, c =>
  pure (DOk lt2 st c)

||| `(: ty)?`, the type a binder may give, with no `=` of its own.
parseOptType : IndentInfo -> PRead ->
               {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem ->
               IO (PRes False rem (Maybe PTerm))
parseOptType indents env rec lt st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t /= TOK_SYM_COLON then pure (DOk StepSame st Nothing)
    else
      andThen StepSame (stepToken env st) $ \lt1, st, _ =>
      andThen lt1 (callType rec env (transitive (stepLt lt1) (lteSuccLeft lt)) (pnoeq pdef) indents st) $ \lt2, st, ty =>
      pure (DOk (stepWeaken lt2) st (Just ty))

record LetBinder where
  constructor MkLetBinder
  letUsage     : RigCount
  letPattern   : PTerm
  letBoundType : PTerm
  letBoundTerm : PTerm
  letUnhappy   : List PClause

-- A block's items in order, neighbouring declarations as one item at the
-- bounds they cover, so that they may refer to each other.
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

parseLetBlock : IndentInfo -> PRead ->
                {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem ->
                IO (PRes True rem (WithBounds (Either LetBinder (List PDecl))))
parseLetBlock indents env rec lt st =
  withBounds env st (\s => altEitherIO s parseLetBinder parseLetDecl)
  where
    parseLetBinder : PState rem -> IO (PRes True rem LetBinder)
    parseLetBinder s =
      andThen StepSame (withBounds env s (\s0 =>
        andThen StepSame (parseMultiplicity env s0) $ \le1, s1, rig =>
        andThen le1 (callExpr rec env (ltLe (stepLte le1) lt) plhs indents s1) $ \lt2, s2, pat =>
        pure (DOk lt2 s2 (rig, pat)))) $ \lt1, st, sb =>
      let (rig, pat) = sb.val in
      andThen lt1 (parseOptType indents env rec (ltLe (stepLte lt1) lt) st) $ \lt1, st, mty =>
      andThen lt1 (altIO st (expectSym SymEquals env) (expectSym SymAssign env)) $ \lt1, st, _ =>
      andThen lt1 (callType rec env (ltLe (stepLte lt1) lt) pnowith indents st) $ \lt1, st, val =>
      andThen lt1 (parseBlock env rec.acc (transitive (stepLte lt1) (lteSuccLeft lt)) st
                     (\ind, leStep, s' => parsePatAlt ind env rec (ltLe leStep (ltLe (stepLte lt1) lt)) s')) $ \lt1, st, alts =>
      let ty = fromMaybe (PImplicit (virtualiseFC $ boundToFC env.origin sb)) mty in
      pure (DOk lt1 st (MkLetBinder rig pat ty val alts))

    parseLetDecl : PState rem -> IO (PRes True rem (List PDecl))
    parseLetDecl s =
      mapRes (\ds => collectDefs (forget ds))
        (parseNonEmptyBlock env rec.acc (lteSuccLeft lt) s (\ind, leStep, s' => tryRes <$> callDecl rec env (ltLe leStep lt) ind s'))

export
parseLet : IndentInfo -> PRead ->
           {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseLet indents env rec le st =
  andThen StepSame (expectKw KwLet env st) $ \lt, st, _ =>
  andThen lt (parseNonEmptyBlock env rec.acc (transitive (stepLte lt) le) st
                (\ind, leStep, s' => parseLetBlock ind env rec (ltLe leStep (transitive (stepLt lt) le)) s')) $ \lt, st, res =>
  andThen lt (commitKeyword indents KwIn env st) $ \lt, st, _ =>
  andThen lt (callType rec env (transitive (stepLt lt) le) pdef indents st) $ \lt, st, scope =>
  pure (DOk lt st (mkLets env.origin res scope))

export
parseCase : IndentInfo -> PRead ->
            {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseCase indents env rec le st =
  andThen StepSame (manyIO rec.acc le st (\leStep, s => parseFnDirectOpt env rec (transitive leStep le) s)) $ \le1, st, opts =>
  let sPos = dsPos st in
  andThen le1 (expectKw KwCase env st) $ \lt, st, _ =>
  andThen lt (callExpr rec env (transitive (stepLt lt) le) pdef indents st) $ \lt, st, scr =>
  andThen lt (mustWorkIO (commitKeyword indents KwOf env st)) $ \lt, st, _ =>
  andThen lt (parseBlock env rec.acc (transitive (stepLte lt) le) st
                (\ind, leStep, s' => parseCaseAlt ind env rec (ltLe leStep (transitive (stepLt lt) le)) s')) $ \lt, st, alts => do
    fc <- spanFCIO env sPos (dsPos st)
    pure (DOk lt st (PCase (virtualiseFC fc) opts scr alts))

export
parseIf : IndentInfo -> PRead ->
          {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseIf indents env rec le st =
  let sPos = dsPos st in
  andThen StepSame (expectKw KwIf env st) $ \lt, st, _ =>
  andThen lt (callExpr rec env (transitive (stepLt lt) le) pdef indents st) $ \lt, st, x =>
  andThen lt (commitKeyword indents KwThen env st) $ \lt, st, _ =>
  andThen lt (callType rec env (transitive (stepLt lt) le) pdef indents st) $ \lt, st, th =>
  andThen lt (commitKeyword indents KwElse env st) $ \lt, st, _ =>
  andThen lt (callType rec env (transitive (stepLt lt) le) pdef indents st) $ \lt, st, el =>
  case !(checkAtEnd indents env st) of
    DCErr st2 _ es => pure (DErr st2 Fatal es)
    DCOk st2 => do
      fc <- spanFCIO env sPos (dsPos st2)
      pure (DOk lt st2 (PIfThenElse fc x th el))

export
parseRecordUpdate : IndentInfo -> PRead ->
                    {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseRecordUpdate indents env rec le st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_KW_RECORD then
    withWarn OldRecordUpdate env st (\s =>
      located env s (\fc, us => PUpdate fc (forget us)) $
        andThen StepSame (stepToken env s) $ \lt, s, _ =>
        andThen lt (parseUpdBody True rec (lteSuccLeft (transitive (stepLt lt) le)) s) $ \lt, s, us =>
        pure (DOk lt s us))
    else located env st (\fc, us => PUpdate fc (forget us)) (parseUpdBody False rec le st)
  where
    fieldName : Name -> Maybe Ident
    fieldName (UN (Basic s)) = Just s
    fieldName (UN (Field s)) = Just s
    fieldName _              = Nothing

    parseFieldPart : {0 r : Nat} -> (PState r -> IO (PRes True r Name)) ->
                     PState r -> IO (PRes True r Ident)
    parseFieldPart rule s =
      andThen StepSame (rule s) $ \lt, s, nm =>
      case fieldName nm of
        Just i  => pure (DOk lt s i)
        Nothing => failMsg "Expected a record field name" env s

    parseRecFieldCompat : {0 r : Nat} -> PState r -> IO (PRes True r Name)
    parseRecFieldCompat s = do
      t <- tapeTagIO env.tape (dsPos s)
      if t == TOK_DOT_IDENT then parsePostfixProj env s
        else if t == TOK_SYM_ARROW then
          andThen StepSame (stepToken env s) $ \lt, s, _ =>
          andThen lt (parseName env s) $ \lt, s, nm =>
          pure (DOk lt s nm)
        else failExp ExpDotIdent env s

    parseUpdField : Bool -> {0 r : Nat} -> {0 b : Nat} -> Rec b -> (0 _ : LTE r b) -> PState r -> IO (PRes True r PFieldUpdate)
    parseUpdField kw rec' le' s =
      andThen StepSame (parseFieldPart (parseName env) s) $ \lt, s, hd =>
      andThen lt (manyIO rec'.acc (transitive (stepLte lt) le') s (\_, s' => parseFieldPart parseRecFieldCompat s')) $ \lt, s, tl =>
      let setSym = if kw then SymEquals else SymAssign in
      andThen lt (altIO s
                    (\s' => mapRes (const PSetField) (expectSym setSym env s'))
                    (\s' => mapRes (const PSetFieldApp) (expectSym SymUpdate env s'))) $ \lt, s, upd =>
      andThen lt (callType rec' env (transitive (stepLt lt) le') plhs indents s) $ \lt, s, val =>
      pure (DOk lt s (upd (hd :: tl) val))

    parseUpdBody : Bool -> {0 r : Nat} -> {0 b : Nat} -> Rec b -> (0 _ : LTE r b) -> PState r -> IO (PRes True r (List1 PFieldUpdate))
    parseUpdBody kw rec' le' s =
      curly env s (\ltP, s1 =>
        sepBy1IO rec'.acc (lteSuccLeft (transitive ltP le')) s1 (expectSym SymComma env)
          (\leStep2, s2 => parseUpdField kw rec' (lteSuccLeft (ltLe leStep2 (transitive ltP le'))) s2))

export
parseRewrite : IndentInfo -> PRead ->
               {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseRewrite indents env rec le st =
  located env st (\fc, (rule, tm) => PRewrite fc rule tm) $
    andThen StepSame (expectKw KwRewrite env st) $ \lt, st, _ =>
    andThen lt (callExpr rec env (transitive (stepLt lt) le) pdef indents st) $ \lt, st, rule =>
    andThen lt (commitKeyword indents KwIn env st) $ \lt, st, _ =>
    andThen lt (callType rec env (transitive (stepLt lt) le) pdef indents st) $ \lt, st, tm =>
    pure (DOk lt st (rule, tm))

parseDoAct : IndentInfo -> PRead ->
             {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem (List PDo))
parseDoAct indents env rec lt st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_KW_LET then
    andThen StepSame (stepToken env st) $ \lt1, st, _ =>
    andThen lt1 (parseNonEmptyBlock env rec.acc (transitive (stepLte lt1) (lteSuccLeft lt)) st
                   (\ind, leStep, s' => parseLetBlock ind env rec (ltLe leStep (ltLe (stepLte lt1) lt)) s')) $ \lt1, st, res => do
      let p3 = dsPos st
      t3 <- tapeTagIO env.tape p3
      if t3 == TOK_KW_IN then do
          b3 <- tapeBoundsIO env.tape p3
          fatalLocMsg b3 "Let-in not supported in do block. Did you mean (let ... in ...)?" env st
        else
          andCheck (checkAtEnd indents env st) $ \st =>
          pure (DOk lt1 st (mkDoLets env.origin res))
    else if t == TOK_KW_REWRITE then
      andThen StepSame (stepToken env st) $ \lt1, st, _ =>
      andThen lt1 (callExpr rec env (ltLe (stepLte lt1) lt) pdef indents st) $ \lt1, st, e =>
      andCheck (checkAtEnd indents env st) $ \st => do
        fc <- spanFCIO env pos (dsPos st)
        pure (DOk lt1 st [DoRewrite fc e])
    else do
      -- Try `rig? var (: ty)? <- val` only where two tokens of lookahead allow it
      canBind <-
        if t == TOK_IDENT || t == TOK_SYM_UNDERSCORE then do
            t1 <- tapeTagIO env.tape (pos + 1)
            pure (t1 == TOK_SYM_LEFT_ARROW || t1 == TOK_SYM_COLON)
          else if t == TOK_INT then do
            t2 <- tapeTagIO env.tape (pos + 2)
            pure (t2 == TOK_SYM_LEFT_ARROW || t2 == TOK_SYM_COLON)
          else pure False
      if canBind then altIO st parseDoBind (parseDoExpOrPat indents env rec lt)
        else parseDoExpOrPat indents env rec lt st
  where
    parseDoBind : PState rem -> IO (PRes True rem (List PDo))
    parseDoBind s =
      let sPos = dsPos s in
      andThen StepSame (parseMultiplicity env s) $ \le1, s, rig =>
      andThen le1 (withFC env s (\s' => do
        t' <- tapeTagIO env.tape (dsPos s')
        if t' == TOK_SYM_UNDERSCORE then tokenAs (UN Underscore) env s' else parseName env s')) $ \lt1, s, nm =>
      if not (isValidPatternVar nm.val) then failMsg "Not a pattern variable" env s
        else
          andThen lt1 (parseOptType indents env rec (ltLe (stepLte lt1) lt) s) $ \lt1, s, mty =>
          andThen lt1 (expectSym SymLeftArrow env s) $ \lt1, s, _ =>
          andThen lt1 (callExpr rec env (ltLe (stepLte lt1) lt) pdef indents s) $ \lt1, s, val =>
          andCheck (checkAtEnd indents env s) $ \s => do
            fc <- spanFCIO env sPos (dsPos s)
            pure (DOk lt1 s [DoBind fc nm.fc nm.val rig mty val])

    parseDoExpOrPat : IndentInfo -> PRead -> Rec bound -> (0 _ : LT rem bound) ->
                      PState rem -> IO (PRes True rem (List PDo))
    parseDoExpOrPat ind env' rec' lt' s =
      let sPos = dsPos s in
      andThen StepSame (callExpr rec' env' lt' plhs ind s) $ \lt1, s, e => do
      atEnd <- isAtEnd ind env' (dsPos s)
      if atEnd then do
          fc <- spanFCIO env' sPos (dsPos s)
          pure (DOk lt1 s [DoExp (virtualiseFC fc) e])
        else
          andThen lt1 (parseOptType ind env' rec' (ltLe (stepLte lt1) lt') s) $ \lt1, s, mty =>
          andThen lt1 (expectSym SymLeftArrow env' s) $ \lt1, s, _ =>
          andThen lt1 (callExpr rec' env' (ltLe (stepLte lt1) lt') pnowith ind s) $ \lt1, s, v =>
          andThen lt1 (parseBlock env' rec'.acc (transitive (stepLte lt1) (lteSuccLeft lt')) s
                         (\indB, leStep, s'' => parsePatAlt indB env' rec' (ltLe leStep (ltLe (stepLte lt1) lt')) s'')) $ \lt1, s, alts =>
          andCheck (checkAtEnd ind env' s) $ \s => do
            fc <- spanFCIO env' sPos (dsPos s)
            pure (DOk lt1 s [DoBindPat (virtualiseFC fc) e mty v alts])

export
parseDoBlock : IndentInfo -> PRead ->
               {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseDoBlock indents env rec le st =
  located env st (\fc, (mns, acts) => PDoBlock (virtualiseFC fc) mns (concat acts)) $
    andThen StepSame parseDoHead $ \lt, st, mns =>
    andThen lt (parseBlock env rec.acc (transitive (stepLte lt) le) st
                  (\ind, leStep, s' => parseDoAct ind env rec (ltLe leStep (transitive (stepLt lt) le)) s')) $ \lt, st, acts =>
    pure (DOk lt st (mns, acts))
  where
    parseDoHead : IO (PRes True rem (Maybe Namespace))
    parseDoHead = do
      t <- tapeTagIO env.tape (dsPos st)
      if t == TOK_KW_DO then tokenAs Nothing env st
        else
          andThen StepSame (parseNamespacedIdent env st) $ \lt, st, (mns, i) =>
          if i == known Kdo then pure (DOk lt st mns) else failMsg "Not a namespaced 'do'" env st

export
parseLam : IndentInfo -> PRead ->
           {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseLam indents env rec le st =
  andThen StepSame (expectSym SymBackslash env st) $ \lt1, st, _ => do
  t2 <- tapeTagIO env.tape (dsPos st)
  if t2 == TOK_KW_CASE then
    andThen lt1 (withFC env st (stepToken env)) $ \lt1, st, endCase =>
    andThen lt1 (withFC env st (\s =>
      mapRes forget (parseNonEmptyBlock env rec.acc (transitive (stepLte lt1) le) s
                       (\ind, leStep, s' => parseCaseAlt ind env rec (ltLe leStep (transitive (stepLt lt1) le)) s')))) $ \lt1, st, b =>
    pure (DOk lt1 st (mkLamCase (virtualiseFC endCase.fc) b.fc b.val))
    else
      andThen lt1 (altIO st
        -- `\lhs impossible`
        (\s =>
          let sPos = dsPos s in
          andThen StepSame (withFC env s (callOp rec env (transitive (stepLt lt1) le) plhs indents)) $ \ltL, s, lhs =>
          andThen ltL (expectKw KwImpossible env s) $ \ltI, s, _ => do
            fc <- spanFCIO env sPos (dsPos s)
            pure (DOk ltI s (mkLamCase lhs.fc fc [MkImpossible fc lhs.val])))
        -- `\binders => scope`
        (\s =>
          andThen StepSame (parseBindList indents env rec (transitive (stepLt lt1) le) s) $ \ltB, s, binders =>
          andThen ltB (commitSymbol SymFatArrow env s) $ \ltBA, s, _ =>
          andCheck (mustContinue indents Nothing env s) $ \s =>
          andThen ltBA (callType rec env (transitive (stepLt (stepAdd lt1 ltBA)) le) pdef indents s) $ \ltAll, s, scope =>
          let lam = foldr (\(rig, pat, ty, icit), sc =>
                      PLam (boundToFC env.origin pat) rig icit pat.val ty sc)
                      scope binders
          in pure (DOk ltAll s lam))) $ \lt2, st, tm =>
      pure (DOk lt2 st tm)
  where
    mkLamCase : FC -> FC -> List PClause -> PTerm
    mkLamCase fcCase fc alts =
      let var = PRef fcCase (MN (known Klcase) 0) in
      PLam fcCase top Explicit var (PInfer fcCase) (PCase (virtualiseFC fc) [] var alts)

-- --------------------------------------------------------------------------
-- Lists, ranges, snoc-lists, idioms, with-names, and autobind operators
-- --------------------------------------------------------------------------

parseListRange : WithBounds t -> IndentInfo -> List (WithBounds PTerm) -> PRead ->
                 {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseListRange s indents xs env rec lt st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_SYM_BRACKET_CLOSE then
    andThen StepSame (withBounds env st (stepToken env)) $ \lt1, st, b =>
    finishRange lt1 (boundToFC env.origin (mergeBounds s b)) (\fc, x0, mx1 => PRangeStream fc x0 mx1) st
    else
      andThen StepSame (withBounds env st (\s0 =>
        andThen StepSame (callExpr rec env lt pdef indents s0) $ \lt1, s1, y =>
        andThen lt1 (expectSym SymBracketClose env s1) $ \lt2, s2, _ =>
        pure (DOk lt2 s2 y))) $ \lt1, st, yB =>
      finishRange lt1 (boundToFC env.origin (mergeBounds s yB)) (\fc, x0, mx1 => PRange fc x0 mx1 yB.val) st
  where
    finishRange : {0 r : Nat} -> (0 _ : Step True r rem) -> FC -> (FC -> PTerm -> Maybe PTerm -> PTerm) ->
                  PState r -> IO (PRes True rem PTerm)
    finishRange lt1 fc mk s1 = case getInitRange xs of
      Left msg       => fatalMsg msg env s1
      Right (x0, mx1) => pure (DOk lt1 s1 (mk fc x0 mx1))

export
parseListExpr : WithBounds Int -> IndentInfo -> PRead ->
                {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseListExpr s indents env rec lt st = do
  t <- tapeTagIO env.tape (dsPos st)
  -- Empty list fast path `[]`
  if t == TOK_SYM_BRACKET_CLOSE then
    mapRes (\b => let fc = boundToFC env.origin (mergeBounds s b) in PList fc fc [])
      (withBounds env st (stepToken env))
    else do
      hasBar <- listHasCompBarIO env s.val
      if hasBar then
        altIO st
          -- List comprehension `[ ret | cond1, cond2 ]`
          (\s0 =>
            mapRes (\b => let (ret, conds) = b.val in PComprehension (boundToFC env.origin (mergeBounds s b)) ret (concat conds)) $
              withBounds env s0 (\s1 =>
                andThen StepSame (callExpr rec env lt pnowith indents s1) $ \lt1, s, ret =>
                andThen lt1 (expectSym SymBar env s) $ \lt1, s, _ =>
                andThen lt1 (sepBy1IO rec.acc (transitive (stepLte lt1) (lteSuccLeft lt)) s (expectSym SymComma env)
                               (\leStep, s' => parseDoAct indents env rec (ltLe leStep (ltLe (stepLte lt1) lt)) s')) $ \lt1, s, conds =>
                andThen lt1 (expectSym SymBracketClose env s) $ \lt1, s, _ =>
                pure (DOk lt1 s (ret, conds))))
          (parseRegularList s indents env rec lt)
        else parseRegularList s indents env rec lt st
  where
    parseRegularList : WithBounds Int -> IndentInfo -> PRead -> Rec bound -> (0 _ : LT rem bound) ->
                       PState rem -> IO (PRes True rem PTerm)
    parseRegularList sB ind env' rec' lt' s0 =
      andThen StepSame (optWithIO [] s0 (\s1 =>
        andThen StepSame (callExpr rec' env' lt' pdef ind s1) $ \lt1, s2, hd =>
        andThen lt1 (manyIO rec'.acc (transitive (stepLte lt1) (lteSuccLeft lt')) s2 (\leStep, s' =>
          andThen StepSame (withBounds env' s' (expectSym SymComma env')) $ \ltC, s3, b =>
          andThen ltC (mustWorkIO (callExpr rec' env' (ltLe (transitive (stepLte ltC) leStep) (ltLe (stepLte lt1) lt')) pdef ind s3)) $ \ltE, s4, x =>
          pure (DOk ltE s4 (x <$ b)))) $ \lt2, s3, tl =>
        pure (DOk lt2 s3 ((hd <$ sB) :: tl)))) $ \le1, s1, xs => do
      t2 <- tapeTagIO env'.tape (dsPos s1)
      if t2 == TOK_SYM_DOT_DOT then
        andThen le1 (stepToken env' s1) $ \ltD, s3, _ =>
        andThen ltD (parseListRange sB ind xs env' rec' (ltLe (stepLte ltD) lt') s3) $ \ltR, s4, r =>
        pure (DOk ltR s4 r)
        else
          andThen le1 (withBounds env' s1 (expectSym SymBracketClose env')) $ \ltC, s3, b =>
          let fc = boundToFC env'.origin (mergeBounds sB b)
              nilFC = if null xs then fc else boundToFC env'.origin b
              elems = map (\t => (boundToFC env'.origin t, t.val)) xs
          in pure (DOk ltC s3 (PList fc nilFC elems))

export
parseSnocListExpr : WithBounds t -> IndentInfo -> PRead ->
                    {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseSnocListExpr s indents env rec lt st =
  -- An element's place is the token after it: its comma, or the `]`.
  andThen StepSame (sepByIO rec.acc (lteSuccLeft lt) st (expectSym SymComma env) (\leStep, s' =>
    andThen StepSame (callExpr rec env (ltLe leStep lt) pdef indents s') $ \lt1, s1, x => do
      fc <- tokFCIO env (dsPos s1)
      pure (DOk lt1 s1 (fc, x)))) $ \le1, st, xs =>
  andThen le1 (withBounds env st (expectSym SymBracketClose env)) $ \lt2, st, b =>
  let fc = boundToFC env.origin (mergeBounds s b)
      nilFC = if null xs then fc else boundToFC env.origin s
  in pure (DOk lt2 st (PSnocList fc nilFC ([<] <>< xs)))

export
parseIdiomExpr : IndentInfo -> PRead ->
                 {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseIdiomExpr indents env rec le st =
  located env st (\fc, (tm, mns) => PIdiom fc mns tm) $
    andThen StepSame (parseNamespacedSymbol SymIdiom SymDotIdiom env st) $ \lt, st, mns =>
    andThen lt (callExpr rec env (transitive (stepLt lt) le) pdef indents st) $ \lt, st, tm =>
    andThen lt (expectSym SymIdiomClose env st) $ \lt, st, _ =>
    pure (DOk lt st (tm, mns))

export
parseWith : IndentInfo -> PRead ->
            {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseWith indents env rec le st =
  located env st (\fc, (ns, rhs) => PWithUnambigNames fc ns rhs) $
    andThen StepSame (expectKw KwWith env st) $ \lt, st, _ =>
    andThen lt (parseWithNS rec (lteSuccLeft (transitive (stepLt lt) le)) st) $ \lt, st, ns =>
    andThen lt (callExpr rec env (transitive (stepLt lt) le) pdef indents st) $ \lt, st, rhs =>
    pure (DOk lt st (ns, rhs))
  where
    parseWithNS : {0 r : Nat} -> {0 b : Nat} -> Rec b -> (0 _ : LTE r b) -> PState r -> IO (PRes True r (List (FC, Name)))
    parseWithNS rec1 le1 s = do
      t2 <- tapeTagIO env.tape (dsPos s)
      if t2 == TOK_SYM_BRACKET then
        brackets env s (\ltB, s =>
          mapRes (\ns => map (\nm => (nm.fc, nm.val)) (forget ns)) $
            sepBy1IO rec1.acc (transitive (lteSuccLeft ltB) le1) s (expectSym SymComma env)
              (\_, s' => withFC env s' (parseName env)))
        else mapRes (\nm => [(nm.fc, nm.val)]) (withFC env s (parseName env))

parseOpBinderTypes : IndentInfo -> WithBounds PTerm -> PRead ->
                     {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem (OperatorLHSInfo PTerm))
parseOpBinderTypes indents boundName env rec lt st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_SYM_COLON then
    andThen StepSame (stepToken env st) $ \lt1, st, _ =>
    andThen lt1 (callType rec env (ltLe (stepLte lt1) lt) pdef indents st) $ \lt1, st, ty => do
      t3 <- tapeTagIO env.tape (dsPos st)
      if t3 == TOK_SYM_LEFT_ARROW then
        andThen lt1 (stepToken env st) $ \lt1, st, _ =>
        andThen lt1 (callExpr rec env (ltLe (stepLte lt1) lt) pdef indents st) $ \lt1, st, e =>
        pure (DOk lt1 st (BindExplicitType boundName.val ty e))
        else pure (DOk lt1 st (BindType boundName.val ty))
    else if t == TOK_SYM_LEFT_ARROW then
      andThen StepSame (stepToken env st) $ \lt1, st, _ =>
      andThen lt1 (callExpr rec env (ltLe (stepLte lt1) lt) pdef indents st) $ \lt1, st, e =>
      pure (DOk lt1 st (BindExpr boundName.val e))
    else failExp (ExpSym SymColon) env st

export
parseAutobindOp : ParseOpts -> IndentInfo -> PRead ->
                  {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseAutobindOp q indents env rec le st =
  located env st (\fc, (binder, op, e) => POp fc binder op e) $
    andThen StepSame (withFC env st (\s0 =>
      parens env s0 (\ltP, s1 =>
        andThen StepSame (withBounds env s1 (callExpr rec env (transitive ltP le) plhs indents)) $ \ltB, s2, boundName =>
        andThen ltB (parseOpBinderTypes indents boundName env rec (ltLe (stepLte ltB) (transitive ltP le)) s2) $ \ltT, s3, lhs =>
        pure (DOk ltT s3 lhs)))) $ \lt, st, binder =>
    andCheck (checkContinue indents env st) $ \st =>
    andThen lt (withFC env st (parseIOperator env)) $ \lt, st, op =>
    andThen lt (callExpr rec env (transitive (stepLt lt) le) q indents (dsCommit st)) $ \lt, st, e =>
    pure (DOk lt st (binder, op, e))
