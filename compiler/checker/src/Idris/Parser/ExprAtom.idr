-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Non-recursive delimited/keyword expression parsers (strings, tuples,
||| brackets, lists, binders, pi-types, lam, let, case, if, do, record update).
module Idris.Parser.ExprAtom

import Idris.Parser.Common
import Idris.Parser.Let
import Parser.Rule.Source

%default total

%hide Core.Core.(>>)
%hide Core.Core.(>>=)
%hide Core.Core.pure
%hide Core.Core.(<*>)
%hide Core.Core.traverse
%hide Core.Core.map

export
parseInterpBlock : ParseOpts -> IndentInfo -> PRead ->
                   {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseInterpBlock q indents env rec le st =
  case !(parseInterpBegin env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 () =>
      case !(callExpr rec env (transitive (stepLt lt1) le) q indents st1) of
        DErr st2 _ es => pure (DErr st2 Fatal es)
        DOk lt2 st2 e =>
          case !(parseInterpEnd env st2) of
            DOk lt3 st3 () => pure (DOk (stepAdd (stepAdd lt1 lt2) lt3) st3 e)
            DErr st3 _ es => pure (DErr st3 Fatal es)


export
parseSinglelineStr : ParseOpts -> IndentInfo -> PRead ->
                     {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseSinglelineStr q indents env rec le st =
  case !(withBounds env st (\s =>
           case !(withBounds env s (parseStrBegin env)) of
             DErr s1 sev es => pure (DErr s1 sev es)
             DOk lt1 s1 begin =>
               case !(parseMany rec.acc (transitive (stepLte lt1) le) s1 (\leStep, s' =>
                        withBounds env s' (\s'' => altEither s'' (parseInterpBlock q indents env rec (lteSuccLeft (ltLe leStep (transitive (stepLt lt1) le)))) (parseStrLitLines env)))) of
                 DErr s2 sev es => pure (DErr s2 sev es)
                 DOk le2 s2 xs =>
                   case traverse toPStr xs of
                     Left err => fatalLocMsg begin.bounds err env s2
                     Right pstrs =>
                       case !(parseStrEnd env s2) of
                         DOk lt3 s3 () =>
                           pure (DOk (stepAdd (stepAdd lt1 le2) lt3)
                                     s3 (begin.val, pstrs))
                         DErr s3 sev es => pure (DErr s3 sev es))) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt st1 b =>
      let (hashtag, pstrs) = b.val in
      pure (DOk lt st1 (PString (boundToFC env.origin b) hashtag pstrs))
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
  case !(withBounds env st (\s =>
           case !(parseMultilineBegin env s) of
             DErr s1 sev es => pure (DErr s1 sev es)
             DOk lt1 s1 hashtag =>
               case !(parseMany rec.acc (transitive (stepLte lt1) le) s1 (\leStep, s' =>
                        withBounds env s' (\s'' => altEither s'' (parseInterpBlock q indents env rec (lteSuccLeft (ltLe leStep (transitive (stepLt lt1) le)))) (parseStrLitLines env)))) of
                 DErr s2 sev es => pure (DErr s2 sev es)
                 DOk le2 s2 xs => do
                   col <- tapeStartColIO env.tape (dsPos s2)
                   case !(parseStrEnd env s2) of
                     DOk lt3 s4 () =>
                       pure (DOk (stepAdd (stepAdd lt1 le2) lt3)
                                 s4 (hashtag, col, toLines xs [<] [<]))
                     DErr s4 sev es => pure (DErr s4 sev es))) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt st1 b =>
      let (hashtag, col, strLines) = b.val in
      pure (DOk lt st1 (PMultiline (boundToFC env.origin b) hashtag (fromInteger $ cast col) strLines))
  where
    toLines : List (WithBounds (Either PTerm (List1 String))) ->
              SnocList PStr -> SnocList (List PStr) -> List (List PStr)
    toLines [] line accL = accL <>> [line <>> []]
    toLines (x :: xs) line accL = case x.val of
      Left tm => toLines xs (line :< StrInterp (boundToFC env.origin x) tm) accL
      Right (str ::: []) => toLines xs (line :< StrLiteral (boundToFC env.origin x) str) accL
      Right (str ::: strs@(_ :: _)) =>
        let fc = boundToFC env.origin x in
        toLines xs [< StrLiteral fc (last strs)]
          (accL :< (line <>> [StrLiteral fc str]) <>< map (\s' => [StrLiteral fc s']) (init strs))

-- --------------------------------------------------------------------------
-- Function options, binders, clauses, where blocks
-- --------------------------------------------------------------------------


dpairTypeWith :
    {0 bound, rem : Nat} ->
    ({0 r : Nat} -> WithBounds () -> (0 _ : LT r rem) -> (0 _ : LT r bound) -> PState r -> IO (PRes True r PTerm)) ->
    WithBounds t -> IndentInfo -> PRead ->
    Rec bound -> (0 lt : LT rem bound) ->
    PState rem -> IO (PRes True rem PTerm)
dpairTypeWith parseRest start indents env rec lt st =
  case !(withBounds env st (\s =>
           case !(parseUserName env s) of
             DErr s1 sev es => pure (DErr s1 sev es)
             DOk lt1 s1 x =>
               case !(expectSym SymColon env s1) of
                 DErr s2 sev es => pure (DErr s2 sev es)
                 DOk lt2 s2 () =>
                   let 0 lt12 = stepAdd lt1 lt2 in
                   case !(callType rec env (ltLe (stepLte lt12) lt) pdef indents s2) of
                     DOk lt3 s3 ty => pure (DOk (stepAdd lt12 lt3) s3 (x, ty))
                     DErr s3 sev es => pure (DErr s3 sev es))) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 loc =>
      let (x, ty) = loc.val in
      case !(withBounds env st1 (expectSym SymStarStar env)) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk lt2 st2 op =>
          let 0 lt12 = stepAdd lt1 lt2 in
          case !(withBounds env st2 (\s =>
                   alt s (parseRest (ignore loc) (stepLt lt12) (ltLe (stepLte lt12) lt))
                         (callType rec env (ltLe (stepLte lt12) lt) pdef indents))) of
            DErr st3 sev es => pure (DErr st3 sev es)
            DOk lt3 st3 rest =>
              let varFC = boundToFC env.origin loc
                  fc = boundToFC env.origin (mergeBounds start rest)
              in pure (DOk (stepAdd lt12 lt3) st3
                           (PDPair fc (boundToFC env.origin op) (PRef varFC x) ty rest.val))

export
parseNestedDpair : WithBounds t -> IndentInfo -> PRead ->
                   {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) ->
                   PState rem -> IO (PRes True rem PTerm)
parseNestedDpair start indents env rec lt st = go (stepAcc rec.acc lt) (ignore start) lt st
  where
    go : {0 cur : Nat} -> (0 _ : Accessible LT cur) -> WithBounds () -> (0 ltC : LT cur bound) ->
         PState cur -> IO (PRes True cur PTerm)
    go (Access recG) stB ltC s =
      alt s
        (dpairTypeWith (\locB, ltStep, ltR, s' => go (recG _ ltStep) locB ltR s') stB indents env rec ltC)
        (\s0 =>
          case !(callExpr rec env ltC pdef indents s0) of
            DErr s1 sev es => pure (DErr s1 sev es)
            DOk lt1 s1 l =>
              case !(withBounds env s1 (expectSym SymStarStar env)) of
                DErr s2 sev es => pure (DErr s2 sev es)
                DOk lt2 s2 loc =>
                  let 0 lt12 = stepAdd lt1 lt2 in
                  case !(withBounds env s2 (\s' =>
                           alt s' (go (recG _ (stepLt lt12)) (ignore loc) (ltLe (stepLte lt12) ltC))
                                  (callExpr rec env (ltLe (stepLte lt12) ltC) pdef indents))) of
                    DErr s3 sev es => pure (DErr s3 sev es)
                    DOk lt3 s3 rest =>
                      let fc = boundToFC env.origin (mergeBounds stB rest) in
                      pure (DOk (stepAdd lt12 lt3) s3
                                (PDPair fc (boundToFC env.origin loc) l (PImplicit fc) rest.val)))

export
parseDpairType : WithBounds t -> IndentInfo -> PRead ->
                 {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) ->
                 PState rem -> IO (PRes True rem PTerm)
parseDpairType start indents env rec lt st =
  dpairTypeWith (\locB, _, ltR, s' => parseNestedDpair locB indents env rec ltR s') start indents env rec lt st

export
parseNonEmptyTuple : WithBounds t -> IndentInfo -> PTerm -> PRead ->
                     {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseNonEmptyTuple s indents e env rec lt st =
  case !(parseSome rec.acc (lteSuccLeft lt) st (\leStep, s0 =>
           case !(withBounds env s0 (expectSym SymComma env)) of
             DErr s1 sev es => pure (DErr s1 sev es)
             DOk lt1 s1 b =>
               case !(optMaybe s1 (callType rec env (transitive (stepLt lt1) (transitive leStep (lteSuccLeft lt))) pdef indents)) of
                 DOk le2 s2 mexp => pure (DOk (stepAdd lt1 le2) s2 (boundToFC env.origin b, mexp))
                 DErr s2 sev es => pure (DErr s2 sev es))) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 vals =>
      case !(continueWith indents SymParenClose env st1) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk lt2 st2 () =>
          let comps = map mkComp (numbered vals)
              terms = map (either id id . snd) comps
              lefts = e :: init terms
              fcs   = forget (map fst comps)
              pairs = foldr (\(fc, l), acc => PPair fc l acc) (last terms) (zip fcs lefts)
              vars  = mapMaybe (\(fc, c) => MkPair fc <$> getRight c) (forget comps)
              res   = foldr (\(fc, v), acc => let vfc = virtualiseFC fc in PLam vfc top Explicit v (PInfer vfc) acc) pairs vars
          in pure (DOk (stepAdd lt1 lt2) st2 res)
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


export
parseTuple : WithBounds t -> IndentInfo -> PTerm -> PRead ->
             {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseTuple s indents e env rec lt st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_SYM_COMMA then
    parseNonEmptyTuple s indents e env rec lt st
    else
      case !(withBounds env st (continueWith indents SymParenClose env)) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt1 st1 end => pure (DOk lt1 st1 (PBracketed (boundToFC env.origin (mergeBounds s end)) e))


export
parseBracketedExpr : WithBounds t -> IndentInfo -> PRead ->
                     {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseBracketedExpr s indents env rec lt st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_SYM_PAREN_CLOSE then
    case !(withBounds env st (continueWith indents SymParenClose env)) of
      DErr st1 sev es => pure (DErr st1 sev es)
      DOk lt1 st1 b => pure (DOk lt1 st1 (PUnit (boundToFC env.origin (mergeBounds s b))))
    else if t == TOK_SYM_COMMA then do
      -- Left tuple section `(, b)`
      lc <- tapeStartLCIO env.tape pos
      let here = unpackPos lc
          fc = MkFC env.origin here here
          var = PRef fc (MN (known K__leftTupleSection) 0)
      case !(withBounds env st (parseNonEmptyTuple s indents var env rec lt)) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk lt1 st2 ts => pure (DOk lt1 st2 (PLam fc top Explicit var (PInfer fc) ts.val))
    else if t == TOK_SYMBOL || t == TOK_SYM_BACKQUOTE then
      -- Direct first-token dispatch (eliminates 3 unconditional `saveMark`/`restoreMark`s on every `(`!)
      alt st
        -- Left section `(op e)`
        (\s0 =>
          case !(withBounds env s0 (\s1 =>
                   case !(withFC env s1 (parseIOperator env)) of
                     DErr s2 sev es => pure (DErr s2 sev es)
                     DOk lt1 s2 op =>
                       case !(callExpr rec env (transitive (stepLt lt1) (lteSuccLeft lt)) pdef indents s2) of
                         DErr s3 sev es => pure (DErr s3 sev es)
                         DOk lt2 s3 e =>
                           case !(continueWith indents SymParenClose env s3) of
                             DErr s4 sev es => pure (DErr s4 sev es)
                             DOk lt3 s4 () =>
                               pure (DOk (stepAdd (stepAdd lt1 lt2) lt3) s4 (op, e)))) of
            DErr s1 sev es => pure (DErr s1 sev es)
            DOk lt1 s1 b =>
              let (op, e) = b.val in
              pure (DOk lt1 s1 (PSectionL (boundToFC env.origin (mergeBounds s b)) op e)))
        (parseBracketedGeneral s indents env rec lt)
    else if t == TOK_DOT_IDENT then
      alt st
        -- `(.y.z)` postfix projection section
        (\s1 =>
          case !(withBounds env s1 (\s2 =>
                   case !(parseSome rec.acc (lteSuccLeft lt) s2 (\_, s' => withBounds env s' (parsePostfixProj env))) of
                     DOk lt1 s3 ps => pure (DOk lt1 s3 (forget ps))
                     DErr s3 sev es => pure (DErr s3 sev es))) of
            DErr s2 sev es => pure (DErr s2 sev es)
            DOk lt1 s2 b =>
              case !(expectSym SymParenClose env s2) of
                DErr s3 sev es => pure (DErr s3 sev es)
                DOk lt2 s3 () =>
                  let projs = map (\p => (boundToFC env.origin p, p.val)) b.val in
                  pure (DOk (stepAdd lt1 lt2) s3 (PPostfixAppPartial (boundToFC env.origin b) projs)))
        (parseBracketedGeneral s indents env rec lt)
    else if t == TOK_IDENT then do
      t1 <- tapeTagIO env.tape (pos + 1)
      if t1 == TOK_SYM_COLON then
        alt st
          -- Dependent pair with type annotation `(x : ty ** rest)`
          (\s2 =>
            case !(parseDpairType s indents env rec lt s2) of
              DErr s3 sev es => pure (DErr s3 sev es)
              DOk lt1 s3 dp =>
                case !(expectSym SymParenClose env s3) of
                  DOk lt2 s4 () => pure (DOk (stepAdd lt1 lt2) s4 dp)
                  DErr s4 sev es => pure (DErr s4 sev es))
          (parseBracketedGeneral s indents env rec lt)
        else parseBracketedGeneral s indents env rec lt st
    else
      parseBracketedGeneral s indents env rec lt st
  where
    parseBracketedGeneral : WithBounds t -> IndentInfo -> PRead ->
                            Rec bound -> (0 _ : LT rem bound) -> PState rem -> IO (PRes True rem PTerm)
    parseBracketedGeneral sB ind env' rec' lt' s2 =
      -- General `(e ** rest)` / `(e op)` / `(e, ...)` / `(e)`
      case !(callType rec' env' lt' pdef ind s2) of
        DErr s3 sev es => pure (DErr s3 sev es)
        DOk lt1 s3 e => do
          t2 <- tapeTagIO env'.tape (dsPos s3)
          if t2 == TOK_SYM_STAR_STAR then
            case !(stepTokenWithBounds env' s3) of
              DErr s5 sev es => pure (DErr s5 sev es)
              DOk lt2 s5 loc =>
                let 0 lt12 = stepAdd lt1 lt2 in
                case !(withBounds env' s5 (\s6 =>
                         case !(alt s6 (parseNestedDpair loc ind env' rec' (transitive (stepLt lt12) (lteSuccLeft lt')))
                                       (callExpr rec' env' (transitive (stepLt lt12) (lteSuccLeft lt')) pdef ind)) of
                           DErr s7 sev es => pure (DErr s7 sev es)
                           DOk lt3 s7 r =>
                             case !(expectSym SymParenClose env' s7) of
                               DOk lt4 s8 () => pure (DOk (stepAdd lt3 lt4) s8 r)
                               DErr s8 sev es => pure (DErr s8 sev es))) of
                  DErr s6 sev es => pure (DErr s6 sev es)
                  DOk lt34 s6 rest =>
                    let fc = boundToFC env'.origin (mergeBounds sB rest) in
                    pure (DOk (stepAdd lt12 lt34) s6
                              (PDPair fc (boundToFC env'.origin loc) e (PImplicit fc) rest.val))
            else if t2 == TOK_SYMBOL || t2 == TOK_SYM_BACKQUOTE then
              -- Right section `(e op)`
              case !(withBounds env' s3 (\s5 =>
                       case !(withFC env' s5 (parseIOperator env')) of
                         DErr s6 sev es => pure (DErr s6 sev es)
                         DOk ltOp s6 op =>
                           case !(expectSym SymParenClose env' s6) of
                             DOk ltCl s7 () => pure (DOk (stepAdd ltOp ltCl) s7 op)
                             DErr s7 sev es => pure (DErr s7 sev es))) of
                DErr s5 sev es => pure (DErr s5 sev es)
                DOk lt2 s5 opB =>
                  let fc = boundToFC env'.origin (mergeBounds sB opB) in
                  pure (DOk (stepAdd lt1 lt2) s5 (PSectionR fc e opB.val))
            else
              case !(parseTuple sB ind e env' rec' (transitive (stepLt lt1) (lteSuccLeft lt')) s3) of
                DOk lt2 s5 tup => pure (DOk (stepAdd lt1 lt2) s5 tup)
                DErr s5 sev es => pure (DErr s5 sev es)


export
parseBindList : IndentInfo -> PRead ->
                {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem ->
                IO (PRes True rem (List (RigCount, WithBounds PTerm, PTerm, PiInfo PTerm)))
parseBindList indents env rec lt st =
  case !(parseSepBy1 rec.acc (lteSuccLeft lt) st (expectSym SymComma env) (\leStep, sCb => parseOne rec (ltLe leStep lt) sCb)) of
    DOk lt1 st1 bs => pure (DOk lt1 st1 (forget bs))
    DErr st1 sev es => pure (DErr st1 sev es)
  where
    parseBindInner : PiInfo PTerm -> {0 r : Nat} -> {0 b : Nat} -> Rec b -> (0 _ : LT r b) ->
                     PState r -> IO (PRes True r (RigCount, WithBounds PTerm, PTerm, PiInfo PTerm))
    parseBindInner icit rec' lt' s =
      case !(parseMultiplicity env s) of
        DErr s1 sev es => pure (DErr s1 sev es)
        DOk le1 s1 rig =>
          case !(withBounds env s1 (callSimple rec' env (ltLe (stepLte le1) lt') indents)) of
            DErr s2 sev es => pure (DErr s2 sev es)
            DOk lt2 s2 pat =>
              let 0 lt12 = stepAdd le1 lt2 in do
                t3 <- tapeTagIO env.tape (dsPos s2)
                if t3 == TOK_SYM_COLON then
                  case !(stepToken env s2) of
                    DErr s4 sev es => pure (DErr s4 sev es)
                    DOk lt3 s4 _ =>
                      let 0 lt123 = stepAdd lt12 lt3 in
                      case !(callOp rec' env (ltLe (stepLte lt123) lt') pdef indents s4) of
                        DOk lt4 s5 ty => pure (DOk (stepAdd lt123 lt4) s5 (rig, pat, ty, icit))
                        DErr s5 sev es => pure (DErr s5 sev es)
                  else
                    pure (DOk lt12 s2 (rig, pat, PInfer (boundToFC env.origin pat), icit))

    parseOne : {0 r : Nat} -> {0 b : Nat} -> Rec b -> (0 _ : LT r b) ->
               PState r -> IO (PRes True r (RigCount, WithBounds PTerm, PTerm, PiInfo PTerm))
    parseOne rec' lt' s =
      alt s
        (parseBindInner Explicit rec' lt')
        (\s0 => curly env s0 (\ltP, sP => parseBindInner Implicit rec' (ltLe (lteSuccLeft ltP) lt') sP))


export
parsePiBindListName : IndentInfo -> PRead ->
                      {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem ->
                      IO (PRes True rem (RigCount, List1 (WithFC Name), PTerm))
parsePiBindListName indents env rec lt st =
  case !(parseMultiplicity env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk le1 st1 rig =>
      case !(parseSepBy1 rec.acc (transitive (stepLte le1) (lteSuccLeft lt)) st1 (expectSym SymComma env)
               (\_, s => withFC env s parseBinderName)) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk lt2 st2 ns =>
          case !(expectSym SymColon env st2) of
            DErr st3 sev es => pure (DErr st3 sev es)
            DOk lt3 st3 () =>
              let 0 lt123 = stepAdd (stepAdd le1 lt2) lt3 in
              case !(callType rec env (transitive (stepLt lt123) (lteSuccLeft lt)) pdef indents st3) of
                DErr st4 sev es => pure (DErr st4 sev es)
                DOk lt4 st4 ty =>
                  case !(checkAtEnd indents env st4) of
                    DCErr st5 sev es => pure (DErr st5 sev es)
                    DCOk st5 => pure (DOk (stepAdd lt123 lt4) st5 (rig, ns, ty))
  where
    parseBinderName : {0 r : Nat} -> PState r -> IO (PRes True r Name)
    parseBinderName s = do
      t <- tapeTagIO env.tape (dsPos s)
      if t == TOK_SYM_UNDERSCORE then
        case !(stepToken env s) of
          DOk lt1 s1 _ => pure (DOk lt1 s1 (UN Underscore))
          DErr s1 sev es => pure (DErr s1 sev es)
        else parseUserName env s


export
parseExplicitPi : IndentInfo -> PRead ->
                  {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseExplicitPi indents env rec le st =
  case !(withFC env st (\s =>
           case !(withBounds env s (\s0 => parens env s0 (\ltP, sP => parsePiBindListName indents env rec (transitive ltP le) sP))) of
             DErr s1 sev es => pure (DErr s1 sev es)
             DOk lt1 s1 bs =>
               case !(mustWorkBecause bs.bounds "Cannot return a named argument" env s1 (parseBindSymbol env)) of
                 DErr s2 sev es => pure (DErr s2 sev es)
                 DOk lt2 s2 exp =>
                   let 0 lt12 = stepAdd lt1 lt2 in
                   case !(mustWorkIO (callType rec env (transitive (stepLt lt12) le) pdef indents s2)) of
                     DOk lt3 s3 scope => pure (DOk (stepAdd lt12 lt3) s3 (exp, bs.val, scope))
                     DErr s3 sev es => pure (DErr s3 sev es))) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt st1 b =>
      let (exp, (rig, nms, ty), scope) = b.val in
      pure (DOk lt st1 (NewPi (MkFCVal b.fc (MkPBinderScope (MkPBinder exp (MkBasicMultiBinder rig nms ty)) scope))))


export
parseAutoImplicitPi : IndentInfo -> PRead ->
                      {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseAutoImplicitPi indents env rec le st =
  case !(withFC env st (\s =>
           case !(withBounds env s (\s0 =>
                    curly env s0 (\ltP, s1 =>
                      case !(expectKw KwAuto env s1) of
                        DErr s2 sev es => pure (DErr s2 sev es)
                        DOk ltA s2 () =>
                          let s2c = commitSt s2 in
                          case !(parsePiBindListName indents env rec (ltLe (lteSuccLeft (stepLt ltA)) (transitive ltP le)) s2c) of
                            DOk ltB s3 binders => pure (DOk (stepAdd ltA ltB) s3 binders)
                            DErr s3 sev es => pure (DErr s3 sev es)))) of
             DErr s1 sev es => pure (DErr s1 sev es)
             DOk lt1 s1 bs =>
               case !(mustWorkBecause bs.bounds "Cannot return an auto implicit argument" env s1 (expectSym SymArrow env)) of
                 DErr s2 sev es => pure (DErr s2 sev es)
                 DOk lt2 s2 () =>
                   let 0 lt12 = stepAdd lt1 lt2 in
                   case !(mustWorkIO (callType rec env (transitive (stepLt lt12) le) pdef indents s2)) of
                     DOk lt3 s3 scope => pure (DOk (stepAdd lt12 lt3) s3 (bs.val, scope))
                     DErr s3 sev es => pure (DErr s3 sev es))) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt st1 b =>
      let ((rig, nms, ty), scope) = b.val in
      pure (DOk lt st1 (NewPi (MkFCVal b.fc (MkPBinderScope (MkPBinder AutoImplicit (MkBasicMultiBinder rig nms ty)) scope))))


export
parseDefaultImplicitPi : IndentInfo -> PRead ->
                         {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseDefaultImplicitPi indents env rec le st =
  case !(withFC env st (\s =>
           case !(withBounds env s (\s0 =>
                    curly env s0 (\ltP, s1 =>
                      case !(expectKw KwDefault env s1) of
                        DErr s2 sev es => pure (DErr s2 sev es)
                        DOk ltD s2 () =>
                          let s2c = commitSt s2 in
                          case !(callSimple rec env (ltLe (lteSuccLeft (stepLt ltD)) (transitive ltP le)) indents s2c) of
                            DErr s3 sev es => pure (DErr s3 sev es)
                            DOk ltE s3 tm =>
                              let 0 ltDE = stepAdd ltD ltE in
                              case !(parsePiBindListName indents env rec (ltLe (lteSuccLeft (stepLt ltDE)) (transitive ltP le)) s3) of
                                DOk ltB s4 binders => pure (DOk (stepAdd ltDE ltB) s4 (tm, binders))
                                DErr s4 sev es => pure (DErr s4 sev es)))) of
             DErr s1 sev es => pure (DErr s1 sev es)
             DOk lt1 s1 bs =>
               case !(mustWorkBecause bs.bounds "Cannot return a default implicit argument" env s1 (expectSym SymArrow env)) of
                 DErr s2 sev es => pure (DErr s2 sev es)
                 DOk lt2 s2 () =>
                   let 0 lt12 = stepAdd lt1 lt2 in
                   case !(mustWorkIO (callType rec env (transitive (stepLt lt12) le) pdef indents s2)) of
                     DOk lt3 s3 scope => pure (DOk (stepAdd lt12 lt3) s3 (bs.val, scope))
                     DErr s3 sev es => pure (DErr s3 sev es))) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt st1 b =>
      let ((tm, (rig, nms, ty)), scope) = b.val in
      pure (DOk lt st1 (NewPi (MkFCVal b.fc (MkPBinderScope (MkPBinder (DefImplicit tm) (MkBasicMultiBinder rig nms ty)) scope))))


export
parseForall : IndentInfo -> PRead ->
              {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseForall indents env rec le st =
  case !(withFC env st (\s =>
           case !(withBounds env s (\s0 =>
                    case !(expectKw KwForall env s0) of
                      DErr s1 sev es => pure (DErr s1 sev es)
                      DOk lt1 s1 () =>
                        case !(parseSepBy1 rec.acc (transitive (stepLte lt1) le) s1 (expectSym SymComma env)
                                 (\_, s' => withFC env s' (parseUserName env))) of
                          DOk lt2 s2 ns => pure (DOk (stepAdd lt1 lt2) s2 ns)
                          DErr s2 sev es => pure (DErr s2 sev es))) of
             DErr s1 sev es => pure (DErr s1 sev es)
             DOk lt1 s1 bs => do
               dotLoc <- tapeBoundsIO env.tape (dsPos s1)
               case !(mustWorkBecause dotLoc "Expected ',' or '.'" env s1 (parseExactSymbol KDot env)) of
                 DErr s2 sev es => pure (DErr s2 sev es)
                 DOk lt2 s2 () =>
                   let 0 lt12 = stepAdd lt1 lt2 in
                   case !(mustWorkIO (callType rec env (transitive (stepLt lt12) le) pdef indents s2)) of
                     DOk lt3 s3 scope => pure (DOk (stepAdd lt12 lt3) s3 (bs.val, scope))
                     DErr s3 sev es => pure (DErr s3 sev es))) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt st1 b => pure (DOk lt st1 (Forall b))


export
parseImplicitPi : IndentInfo -> PRead ->
                  {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseImplicitPi indents env rec le st =
  case !(withFC env st (\s =>
           case !(withBounds env s (\s0 => curly env s0 (\ltP, sP => parsePiBindListName indents env rec (transitive ltP le) sP))) of
             DErr s1 sev es => pure (DErr s1 sev es)
             DOk lt1 s1 bs =>
               case !(mustWorkBecause bs.bounds "Cannot return an implicit argument" env s1 (expectSym SymArrow env)) of
                 DErr s2 sev es => pure (DErr s2 sev es)
                 DOk lt2 s2 () =>
                   let 0 lt12 = stepAdd lt1 lt2 in
                   case !(mustWorkIO (callType rec env (transitive (stepLt lt12) le) pdef indents s2)) of
                     DOk lt3 s3 scope => pure (DOk (stepAdd lt12 lt3) s3 (bs.val, scope))
                     DErr s3 sev es => pure (DErr s3 sev es))) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt st1 b =>
      let ((rig, nms, ty), scope) = b.val in
      pure (DOk lt st1 (NewPi (MkFCVal b.fc (MkPBinderScope (MkPBinder Implicit (MkBasicMultiBinder rig nms ty)) scope))))


export
parseCaseAlt : IndentInfo -> PRead ->
               {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem PClause)
parseCaseAlt indents env rec lt st =
  case !(withBounds env st (callOp rec env lt plhs indents)) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 lhs => do
      t2 <- tapeTagIO env.tape (dsPos st1)
      if t2 == TOK_SYM_FAT_ARROW then
        case !(withBounds env st1 (\s =>
                 case !(stepToken env s) of
                   DErr s1 sev es => pure (DErr s1 sev es)
                   DOk ltA s1 _ =>
                     case !(mustContinue indents Nothing env s1) of
                       DCErr s2 sev es => pure (DErr s2 sev es)
                       DCOk s2 =>
                         let 0 lt1A = stepAdd lt1 ltA in
                         case !(callType rec env (transitive (stepLt lt1A) (lteSuccLeft lt)) pdef indents s2) of
                           DOk ltR s3 r => pure (DOk (stepAdd ltA ltR) s3 r)
                           DErr s3 sev es => pure (DErr s3 sev es))) of
          DErr st3 sev es => pure (DErr st3 sev es)
          DOk lt2 st3 rhs =>
            case !(checkAtEnd indents env st3) of
              DCErr st4 sev es => pure (DErr st4 sev es)
              DCOk st4 =>
                let fc = boundToFC env.origin (mergeBounds lhs rhs) in
                pure (DOk (stepAdd lt1 lt2) st4 (MkPatClause fc lhs.val rhs.val []))
        else if t2 == TOK_KW_IMPOSSIBLE then
          case !(withBounds env st1 (stepToken env)) of
            DErr st3 sev es => pure (DErr st3 sev es)
            DOk lt2 st3 end =>
              case !(checkAtEnd indents env st3) of
                DCErr st4 sev es => pure (DErr st4 sev es)
                DCOk st4 =>
                  pure (DOk (stepAdd lt1 lt2) st4
                            (MkImpossible (boundToFC env.origin (mergeBounds lhs end)) lhs.val))
        else fatalMsg "Expected '=>' or 'impossible'" env st1


export
parsePatAlt : IndentInfo -> PRead ->
              {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem PClause)
parsePatAlt indents env rec lt st =
  case !(expectSym SymBar env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 () =>
      case !(parseCaseAlt indents env rec (transitive (stepLt lt1) (lteSuccLeft lt)) st1) of
        DOk lt2 st2 c => pure (DOk (stepAdd lt1 lt2) st2 c)
        DErr st2 sev es => pure (DErr st2 sev es)


export
parseLetBlock : IndentInfo -> PRead ->
                {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem ->
                IO (PRes True rem (WithBounds (Either LetBinder LetDecl)))
parseLetBlock indents env rec lt st =
  withBounds env st (\s => altEither s parseLetBinder parseLetDecl)
  where
    parseLetTy : {0 r : Nat} -> WithBounds (RigCount, PTerm) -> {0 b : Nat} -> Rec b -> (0 _ : LTE r b) ->
                 PState r -> IO (PRes False r PTerm)
    parseLetTy sb rec1 le1 s = do
      t2 <- tapeTagIO env.tape (dsPos s)
      if t2 == TOK_SYM_COLON then
        case !(stepToken env s) of
          DErr s3 sev es => pure (DErr s3 sev es)
          DOk ltC s3 _ =>
            case !(callType rec1 env (transitive (stepLt ltC) le1) (pnoeq pdef) indents s3) of
              DOk ltT s4 ty => pure (DOk (stepWeaken (stepAdd ltC ltT)) s4 ty)
              DErr s4 sev es => pure (DErr s4 sev es)
        else
          pure (DOk StepSame s (PImplicit (virtualiseFC $ boundToFC env.origin sb)))

    parseLetBinder : PState rem -> IO (PRes True rem LetBinder)
    parseLetBinder s =
      case !(withBounds env s (\s0 =>
               case !(parseMultiplicity env s0) of
                 DErr s1 sev es => pure (DErr s1 sev es)
                 DOk le1 s1 rig =>
                   case !(callExpr rec env (ltLe (stepLte le1) lt) plhs indents s1) of
                     DOk lt2 s2 pat => pure (DOk (stepAdd le1 lt2) s2 (rig, pat))
                     DErr s2 sev es => pure (DErr s2 sev es))) of
        DErr s1 sev es => pure (DErr s1 sev es)
        DOk lt1 s1 sb =>
          let (rig, pat) = sb.val in
          case !(parseLetTy sb rec (lteSuccLeft (transitive (stepLt lt1) (lteSuccLeft lt))) s1) of
            DErr s3 sev es => pure (DErr s3 sev es)
            DOk le2 s3 ty =>
              let 0 lt12 = stepAdd lt1 le2 in
              case !(alt s3 (expectSym SymEquals env) (expectSym SymAssign env)) of
                DErr s4 sev es => pure (DErr s4 sev es)
                DOk lt3 s4 () =>
                  let 0 lt123 = stepAdd lt12 lt3 in
                  case !(callType rec env (transitive (stepLt lt123) (lteSuccLeft lt)) pnowith indents s4) of
                    DErr s5 sev es => pure (DErr s5 sev es)
                    DOk lt4 s5 val =>
                      let 0 lt1234 = stepAdd lt123 lt4 in
                      case !(parseBlock env rec.acc (transitive (stepLte lt1234) (lteSuccLeft lt)) s5 (\ind, leStep, s' => parsePatAlt ind env rec (ltLe leStep (transitive (stepLt lt1234) (lteSuccLeft lt))) s')) of
                        DOk le5 s6 alts =>
                          pure (DOk (stepAdd lt1234 le5) s6 (MkLetBinder rig pat ty val alts))
                        DErr s6 sev es => pure (DErr s6 sev es)

    parseLetDecl : PState rem -> IO (PRes True rem LetDecl)
    parseLetDecl s =
      case !(parseNonEmptyBlock env rec.acc (lteSuccLeft lt) s (\ind, leStep, s' => tryIO (callDecl rec env (ltLe leStep lt) ind s'))) of
        DOk lt1 s1 ds => pure (DOk lt1 s1 (collectDefs (forget ds)))
        DErr s1 sev es => pure (DErr s1 sev es)


export
parseLet : IndentInfo -> PRead ->
           {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseLet indents env rec le st =
  case !(expectKw KwLet env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 () =>
      case !(parseNonEmptyBlock env rec.acc (transitive (stepLte lt1) le) st1 (\ind, leStep, s' => parseLetBlock ind env rec (ltLe leStep (transitive (stepLt lt1) le)) s')) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk lt2 st2 res =>
          case !(commitKeyword indents KwIn env st2) of
            DErr st3 sev es => pure (DErr st3 sev es)
            DOk lt3 st3 () =>
              let 0 lt123 = stepAdd (stepAdd lt1 lt2) lt3 in
              case !(callType rec env (transitive (stepLt lt123) le) pdef indents st3) of
                DErr st4 sev es => pure (DErr st4 sev es)
                DOk lt4 st4 scope =>
                  pure (DOk (stepAdd lt123 lt4) st4 (mkLets env.origin res scope))


export
parseCase : IndentInfo -> PRead ->
            {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseCase indents env rec le st =
  case !(parseMany rec.acc le st (\leStep, s => parseFnDirectOpt env rec (transitive leStep le) s)) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk le1 st1 opts =>
      case !(withBounds env st1 (\s =>
               case !(expectKw KwCase env s) of
                 DErr s1 sev es => pure (DErr s1 sev es)
                 DOk ltC s1 () =>
                   let 0 lt1C = stepAdd le1 ltC in
                   case !(callExpr rec env (transitive (stepLt lt1C) le) pdef indents s1) of
                     DErr s2 sev es => pure (DErr s2 sev es)
                     DOk ltS s2 scr =>
                       case !(mustWorkIO (commitKeyword indents KwOf env s2)) of
                         DErr s3 sev es => pure (DErr s3 sev es)
                         DOk ltO s3 () =>
                           let 0 ltCSO = stepAdd (stepAdd ltC ltS) ltO
                               0 ltAll = stepAdd le1 ltCSO
                           in case !(parseBlock env rec.acc (transitive (stepLte ltAll) le) s3 (\ind, leStep, s' => parseCaseAlt ind env rec (ltLe leStep (transitive (stepLt ltAll) le)) s')) of
                                DOk leA s4 alts => pure (DOk (stepAdd ltCSO leA) s4 (scr, alts))
                                DErr s4 sev es => pure (DErr s4 sev es))) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk lt2 st2 b =>
          let (scr, alts) = b.val in
          pure (DOk (stepAdd le1 lt2) st2 (PCase (virtualiseFC $ boundToFC env.origin b) opts scr alts))


export
parseIf : IndentInfo -> PRead ->
          {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseIf indents env rec le st =
  case !(withBounds env st (\s =>
           case !(expectKw KwIf env s) of
             DErr s1 sev es => pure (DErr s1 sev es)
             DOk lt1 s1 () =>
               case !(callExpr rec env (transitive (stepLt lt1) le) pdef indents s1) of
                 DErr s2 sev es => pure (DErr s2 sev es)
                 DOk lt2 s2 x =>
                   case !(commitKeyword indents KwThen env s2) of
                     DErr s3 sev es => pure (DErr s3 sev es)
                     DOk lt3 s3 () =>
                       let 0 lt123 = stepAdd (stepAdd lt1 lt2) lt3 in
                       case !(callType rec env (transitive (stepLt lt123) le) pdef indents s3) of
                         DErr s4 sev es => pure (DErr s4 sev es)
                         DOk lt4 s4 th =>
                           case !(commitKeyword indents KwElse env s4) of
                             DErr s5 sev es => pure (DErr s5 sev es)
                             DOk lt5 s5 () =>
                               let 0 lt12345 = stepAdd (stepAdd lt123 lt4) lt5 in
                               case !(callType rec env (transitive (stepLt lt12345) le) pdef indents s5) of
                                 DOk lt6 s6 el => pure (DOk (stepAdd lt12345 lt6) s6 (x, th, el))
                                 DErr s6 sev es => pure (DErr s6 sev es))) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt st1 b =>
      case !(checkAtEnd indents env st1) of
        DCErr st2 _ es => pure (DErr st2 Fatal es)
        DCOk st2 =>
          let (x, th, el) = b.val in
          pure (DOk lt st2 (PIfThenElse (boundToFC env.origin b) x th el))


export
parseRecordUpdate : IndentInfo -> PRead ->
                    {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseRecordUpdate indents env rec le st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_KW_RECORD then
    finishUpd $ withWarn OldRecordUpdate env st (\s =>
      withBounds env s (\s0 =>
        case !(stepToken env s0) of
          DErr s1 sev es => pure (DErr s1 sev es)
          DOk lt1 s1 _ =>
            case !(parseUpdBody True rec (lteSuccLeft (transitive (stepLt lt1) le)) s1) of
              DOk lt2 s2 us => pure (DOk (stepAdd lt1 lt2) s2 us)
              DErr s2 sev es => pure (DErr s2 sev es)))
    else
      finishUpd $ withBounds env st (parseUpdBody False rec le)
  where
    finishUpd : IO (PRes True rem (WithBounds (List1 PFieldUpdate))) -> IO (PRes True rem PTerm)
    finishUpd act =
      case !act of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt st1 b => pure (DOk lt st1 (PUpdate (boundToFC env.origin b) (forget b.val)))

    fieldName : Name -> Maybe Ident
    fieldName (UN (Basic s)) = Just s
    fieldName (UN (Field s)) = Just s
    fieldName _              = Nothing

    parseFieldPart : {0 r : Nat} -> (PState r -> IO (PRes True r Name)) ->
                     PState r -> IO (PRes True r Ident)
    parseFieldPart rule s =
      case !(rule s) of
        DErr s1 sev es => pure (DErr s1 sev es)
        DOk lt s1 nm =>
          case fieldName nm of
            Just i  => pure (DOk lt s1 i)
            Nothing => failMsg "Expected a record field name" env s1

    parseRecFieldCompat : {0 r : Nat} -> PState r -> IO (PRes True r Name)
    parseRecFieldCompat s = do
      t <- tapeTagIO env.tape (dsPos s)
      if t == TOK_DOT_IDENT then parsePostfixProj env s
        else if t == TOK_SYM_ARROW then
          case !(stepToken env s) of
            DErr s1 sev es => pure (DErr s1 sev es)
            DOk lt1 s1 _ =>
              case !(parseName env s1) of
                DOk lt2 s2 nm => pure (DOk (stepAdd lt1 lt2) s2 nm)
                DErr s2 sev es => pure (DErr s2 sev es)
        else failExp ExpDotIdent env s

    parseUpdField : Bool -> {0 r : Nat} -> {0 b : Nat} -> Rec b -> (0 _ : LTE r b) -> PState r -> IO (PRes True r PFieldUpdate)
    parseUpdField kw rec' le' s =
      case !(parseFieldPart (parseName env) s) of
        DErr s1 sev es => pure (DErr s1 sev es)
        DOk lt1 s1 hd =>
          case !(parseMany rec'.acc (transitive (stepLte lt1) le') s1 (\_, s' => parseFieldPart parseRecFieldCompat s')) of
            DErr s2 sev es => pure (DErr s2 sev es)
            DOk le2 s2 tl =>
              let 0 lt12 = stepAdd lt1 le2
                  path = hd :: tl
                  setSym = if kw then SymEquals else SymAssign
              in case !(alt s2
                          (\s' => case !(expectSym setSym env s') of
                                    DOk lt s'' () => pure (DOk lt s'' PSetField)
                                    DErr s'' sev es => pure (DErr s'' sev es))
                          (\s' => case !(expectSym SymUpdate env s') of
                                    DOk lt s'' () => pure (DOk lt s'' PSetFieldApp)
                                    DErr s'' sev es => pure (DErr s'' sev es))) of
                   DErr s3 sev es => pure (DErr s3 sev es)
                   DOk lt3 s3 upd =>
                     let 0 lt123 = stepAdd lt12 lt3 in
                     case !(callType rec' env (transitive (stepLt lt123) le') plhs indents s3) of
                       DErr s4 sev es => pure (DErr s4 sev es)
                       DOk lt4 s4 val => pure (DOk (stepAdd lt123 lt4) s4 (upd path val))

    parseUpdBody : Bool -> {0 r : Nat} -> {0 b : Nat} -> Rec b -> (0 _ : LTE r b) -> PState r -> IO (PRes True r (List1 PFieldUpdate))
    parseUpdBody kw rec' le' s =
      curly env s (\ltP, s1 =>
        parseSepBy1 rec'.acc (lteSuccLeft (transitive ltP le')) s1 (expectSym SymComma env) (\leStep2, s2 => parseUpdField kw rec' (lteSuccLeft (ltLe leStep2 (transitive ltP le'))) s2))


export
parseRewrite : IndentInfo -> PRead ->
               {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseRewrite indents env rec le st =
  case !(withBounds env st (\s =>
           case !(expectKw KwRewrite env s) of
             DErr s1 sev es => pure (DErr s1 sev es)
             DOk lt1 s1 () =>
               case !(callExpr rec env (transitive (stepLt lt1) le) pdef indents s1) of
                 DErr s2 sev es => pure (DErr s2 sev es)
                 DOk lt2 s2 rule =>
                   case !(commitKeyword indents KwIn env s2) of
                     DErr s3 sev es => pure (DErr s3 sev es)
                     DOk lt3 s3 () =>
                       let 0 lt123 = stepAdd (stepAdd lt1 lt2) lt3 in
                       case !(callType rec env (transitive (stepLt lt123) le) pdef indents s3) of
                         DOk lt4 s4 tm => pure (DOk (stepAdd lt123 lt4) s4 (rule, tm))
                         DErr s4 sev es => pure (DErr s4 sev es))) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt st1 b =>
      let (rule, tm) = b.val in
      pure (DOk lt st1 (PRewrite (boundToFC env.origin b) rule tm))


export
parseDoAct : IndentInfo -> PRead ->
             {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem (List PDo))
parseDoAct indents env rec lt st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_KW_LET then
    case !(stepToken env st) of
      DErr st1 sev es => pure (DErr st1 sev es)
      DOk lt1 st1 _ =>
        case !(parseNonEmptyBlock env rec.acc (transitive (stepLte lt1) (lteSuccLeft lt)) st1 (\ind, leStep, s' => parseLetBlock ind env rec (ltLe leStep (transitive (stepLt lt1) (lteSuccLeft lt))) s')) of
          DErr st2 sev es => pure (DErr st2 sev es)
          DOk lt2 st2 res =>
            let 0 lt12 = stepAdd lt1 lt2 in do
              let p3 = dsPos st2
              t3 <- tapeTagIO env.tape p3
              if t3 == TOK_KW_IN then do
                  b3 <- tapeBoundsIO env.tape p3
                  fatalLocMsg b3
                    "Let-in not supported in do block. Did you mean (let ... in ...)?" env st2
                else
                  case !(checkAtEnd indents env st2) of
                    DCErr st4 sev es => pure (DErr st4 sev es)
                    DCOk st4 => pure (DOk lt12 st4 (mkDoLets env.origin res))
    else if t == TOK_KW_REWRITE then
      case !(withBounds env st (\s =>
               case !(stepToken env s) of
                 DErr s1 sev es => pure (DErr s1 sev es)
                 DOk lt1 s1 _ =>
                   case !(callExpr rec env (transitive (stepLt lt1) (lteSuccLeft lt)) pdef indents s1) of
                     DOk lt2 s2 e => pure (DOk (stepAdd lt1 lt2) s2 e)
                     DErr s2 sev es => pure (DErr s2 sev es))) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt1 st1 b =>
          case !(checkAtEnd indents env st1) of
            DCErr st2 sev es => pure (DErr st2 sev es)
            DCOk st2 => pure (DOk lt1 st2 [DoRewrite (boundToFC env.origin b) b.val])
    else do
      -- Gate `rig? var (: ty)? <- val` on 2-token lookahead: eliminates `alt` + `saveMark` on all `DoExp` / `DoBindPat`!
      canBind <-
        if t == TOK_IDENT || t == TOK_SYM_UNDERSCORE then do
            t1 <- tapeTagIO env.tape (pos + 1)
            pure (t1 == TOK_SYM_LEFT_ARROW || t1 == TOK_SYM_COLON)
          else if t == TOK_SMALL_INT || t == TOK_BIG_INT then do
            t2 <- tapeTagIO env.tape (pos + 2)
            pure (t2 == TOK_SYM_LEFT_ARROW || t2 == TOK_SYM_COLON)
          else if t == TOK_SYM_PAREN then do
            t3 <- tapeTagIO env.tape (pos + 3)
            pure (t3 == TOK_SYM_LEFT_ARROW || t3 == TOK_SYM_COLON)
          else pure False
      if canBind then
        alt st
          -- `rig? var (: ty)? <- val`
          (\s =>
            case !(withBounds env s (\s0 =>
                     case !(parseMultiplicity env s0) of
                       DErr s1 sev es => pure (DErr s1 sev es)
                       DOk le1 s1 rig =>
                         case !(withBounds env s1 (\s' => do
                                  t' <- tapeTagIO env.tape (dsPos s')
                                  if t' == TOK_SYM_UNDERSCORE then
                                    case !(stepToken env s') of
                                      DOk lt1 s''' _ => pure (DOk lt1 s''' (UN Underscore))
                                      DErr s''' sev es => pure (DErr s''' sev es)
                                    else parseName env s')) of
                           DErr s2 sev es => pure (DErr s2 sev es)
                           DOk lt2 s2 nm =>
                             if not (isValidPatternVar nm.val) then failMsg "Not a pattern variable" env s2
                               else
                                 let 0 lt12 = stepAdd le1 lt2 in do
                                   tC <- tapeTagIO env.tape (dsPos s2)
                                   if tC == TOK_SYM_COLON then
                                     case !(stepToken env s2) of
                                       DErr s3 sev es => pure (DErr s3 sev es)
                                       DOk ltC s3 _ =>
                                         let 0 lt12C = stepAdd lt12 ltC in
                                         case !(callType rec env (transitive (stepLt lt12C) (lteSuccLeft lt)) (pnoeq pdef) indents s3) of
                                           DErr s4 sev es => pure (DErr s4 sev es)
                                           DOk ltT s4 ty =>
                                             let 0 lt123 = stepAdd lt12C ltT in
                                             case !(expectSym SymLeftArrow env s4) of
                                               DErr s5 sev es => pure (DErr s5 sev es)
                                               DOk lt4 s5 () =>
                                                 let 0 lt1234 = stepAdd lt123 lt4 in
                                                 case !(callExpr rec env (transitive (stepLt lt1234) (lteSuccLeft lt)) pdef indents s5) of
                                                   DOk lt5 s6 val => pure (DOk (stepAdd lt1234 lt5) s6 (nm, rig, Prelude.Just ty, val))
                                                   DErr s6 sev es => pure (DErr s6 sev es)
                                     else
                                       case !(expectSym SymLeftArrow env s2) of
                                         DErr s4 sev es => pure (DErr s4 sev es)
                                         DOk lt4 s4 () =>
                                           let 0 lt1234 = stepAdd lt12 lt4 in
                                           case !(callExpr rec env (transitive (stepLt lt1234) (lteSuccLeft lt)) pdef indents s4) of
                                             DOk lt5 s5 val => pure (DOk (stepAdd lt1234 lt5) s5 (nm, rig, Prelude.Nothing, val))
                                             DErr s5 sev es => pure (DErr s5 sev es))) of
              DErr s1 sev es => pure (DErr s1 sev es)
              DOk lt1 s1 b =>
                case !(checkAtEnd indents env s1) of
                  DCErr s2 sev es => pure (DErr s2 sev es)
                  DCOk s2 =>
                    let (nm, rig, mty, val) = b.val in
                    pure (DOk lt1 s2 [DoBind (boundToFC env.origin b) (boundToFC env.origin nm) nm.val rig mty val]))
          (parseDoExpOrPat indents env rec lt)
        else parseDoExpOrPat indents env rec lt st
  where
    parseDoExpOrPat : IndentInfo -> PRead -> Rec bound -> (0 _ : LT rem bound) ->
                      PState rem -> IO (PRes True rem (List PDo))
    parseDoExpOrPat ind env' rec' lt' s =
      case !(withBounds env' s (callExpr rec' env' lt' plhs ind)) of
        DErr s1 sev es => pure (DErr s1 sev es)
        DOk lt1 s1 e => do
          let p2 = dsPos s1
          atEnd <- isAtEnd ind env' p2
          if atEnd then
            pure (DOk lt1 s1 [DoExp (virtualiseFC $ boundToFC env'.origin e) e.val])
            else do
              t2 <- tapeTagIO env'.tape p2
              if t2 == TOK_SYM_COLON then
                case !(optMaybe s1 (\s' =>
                         case !(expectSym SymColon env' s') of
                           DErr s3 sev es => pure (DErr s3 sev es)
                           DOk ltC s3 () =>
                             let 0 lt1C = stepAdd lt1 ltC in
                             case !(callType rec' env' (transitive (stepLt lt1C) (lteSuccLeft lt')) (pnoeq pdef) ind s3) of
                               DOk ltT s4 ty => pure (DOk (stepAdd ltC ltT) s4 ty)
                               DErr s4 sev es => pure (DErr s4 sev es))) of
                  DErr s3 sev es => pure (DErr s3 sev es)
                  DOk le2 s3 mty => finishPatBind lt1 le2 e mty s3
                else
                  finishPatBind lt1 StepSame e Nothing s1
      where
        finishPatBind : {0 r1, r2 : Nat} -> (0 _ : Step True r1 rem) -> (0 _ : Step False r2 r1) ->
                        WithBounds PTerm -> Maybe PTerm -> PState r2 ->
                        IO (PRes True rem (List PDo))
        finishPatBind lt1 le2 e mty s3 =
          let 0 lt12 = stepAdd lt1 le2 in
          case !(withBounds env' s3 (\s' =>
                   case !(expectSym SymLeftArrow env' s') of
                     DErr s4 sev es => pure (DErr s4 sev es)
                     DOk ltA s4 () =>
                       let 0 lt12A = stepAdd lt12 ltA in
                       case !(callExpr rec' env' (transitive (stepLt lt12A) (lteSuccLeft lt')) pnowith ind s4) of
                         DErr s5 sev es => pure (DErr s5 sev es)
                         DOk ltV s5 v =>
                           let 0 lt12AV = stepAdd lt12A ltV in
                           case !(parseBlock env' rec'.acc (transitive (stepLte lt12AV) (lteSuccLeft lt')) s5 (\indB, leStep, s'' => parsePatAlt indB env' rec' (ltLe leStep (transitive (stepLt lt12AV) (lteSuccLeft lt'))) s'')) of
                             DOk leB s6 alts =>
                               pure (DOk (stepAdd (stepAdd ltA ltV) leB) s6 (v, alts))
                             DErr s6 sev es => pure (DErr s6 sev es))) of
            DErr s4 sev es => pure (DErr s4 sev es)
            DOk lt3 s4 b =>
              case !(checkAtEnd ind env' s4) of
                DCErr s5 sev es => pure (DErr s5 sev es)
                DCOk s5 =>
                  let (v, alts) = b.val
                      fc = virtualiseFC $ boundToFC env'.origin (mergeBounds e b)
                  in pure (DOk (stepAdd lt12 lt3) s5 [DoBindPat fc e.val mty v alts])


export
parseDoBlock : IndentInfo -> PRead ->
               {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseDoBlock indents env rec le st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_KW_DO then
    case !(withBounds env st (\s =>
             case !(stepToken env s) of
               DErr s1 sev es => pure (DErr s1 sev es)
               DOk lt1 s1 _ =>
                 case !(parseBlock env rec.acc (transitive (stepLte lt1) le) s1 (\ind, leStep, s' => parseDoAct ind env rec (ltLe leStep (transitive (stepLt lt1) le)) s')) of
                   DOk le2 s2 acts => pure (DOk (stepAdd lt1 le2) s2 acts)
                   DErr s2 sev es => pure (DErr s2 sev es))) of
      DErr st1 sev es => pure (DErr st1 sev es)
      DOk lt st1 b => pure (DOk lt st1 (PDoBlock (virtualiseFC $ boundToFC env.origin b) Nothing (concat b.val)))
    else
      case !(withBounds env st (parseNamespacedIdent env)) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt1 st1 nsdo =>
          let (mns, i) = nsdo.val in
          if i == known Kdo then
            case !(withBounds0 env st1 (\s => parseBlock env rec.acc (transitive (stepLte lt1) le) s (\ind, leStep, s' => parseDoAct ind env rec (ltLe leStep (transitive (stepLt lt1) le)) s'))) of
              DErr st2 sev es => pure (DErr st2 sev es)
              DOk le2 st2 acts =>
                let fc = virtualiseFC $ boundToFC env.origin (mergeBounds nsdo acts) in
                pure (DOk (stepAdd lt1 le2) st2 (PDoBlock fc mns (concat acts.val)))
            else failMsg "Not a namespaced 'do'" env st1


export
parseLam : IndentInfo -> PRead ->
           {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseLam indents env rec le st =
  case !(expectSym SymBackslash env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 () => do
      t2 <- tapeTagIO env.tape (dsPos st1)
      if t2 == TOK_KW_CASE then
        case !(withBounds env st1 (stepToken env)) of
          DErr st3 sev es => pure (DErr st3 sev es)
          DOk lt2 st3 endCase =>
            let 0 lt12 = stepAdd lt1 lt2 in
            case !(withBounds env st3 (\s =>
                     case !(parseNonEmptyBlock env rec.acc (transitive (stepLte lt12) le) s (\ind, leStep, s' => parseCaseAlt ind env rec (ltLe leStep (transitive (stepLt lt12) le)) s')) of
                       DOk lt3 s1 alts => pure (DOk lt3 s1 (forget alts))
                       DErr s1 sev es => pure (DErr s1 sev es))) of
              DErr st4 sev es => pure (DErr st4 sev es)
              DOk lt3 st4 b =>
                pure (DOk (stepAdd lt12 lt3) st4
                          (mkLamCase (virtualiseFC $ boundToFC env.origin endCase) (boundToFC env.origin b) b.val))
        else
          case !(alt st1
                   -- `\lhs impossible`
                   (\s =>
                     case !(withBounds env s (callOp rec env (transitive (stepLt lt1) le) plhs indents)) of
                       DErr s1 sev es => pure (DErr s1 sev es)
                       DOk ltL s1 lhs =>
                         case !(withBounds env s1 (expectKw KwImpossible env)) of
                           DErr s2 sev es => pure (DErr s2 sev es)
                           DOk ltI s2 end =>
                             let fc = boundToFC env.origin (mergeBounds lhs end) in
                             pure (DOk (stepAdd ltL ltI) s2
                                       (mkLamCase (boundToFC env.origin lhs) fc [MkImpossible fc lhs.val])))
                   -- `\binders => scope`
                   (\s =>
                     case !(parseBindList indents env rec (transitive (stepLt lt1) le) s) of
                       DErr s1 sev es => pure (DErr s1 sev es)
                       DOk ltB s1 binders =>
                         case !(commitSymbol SymFatArrow env s1) of
                           DErr s2 sev es => pure (DErr s2 sev es)
                           DOk ltA s2 () =>
                             case !(mustContinue indents Nothing env s2) of
                               DCErr s3 sev es => pure (DErr s3 sev es)
                               DCOk s3 =>
                                 let 0 ltBA = stepAdd ltB ltA
                                     0 ltAll = stepAdd lt1 ltBA
                                 in case !(callType rec env (transitive (stepLt ltAll) le) pdef indents s3) of
                                      DErr s4 sev es => pure (DErr s4 sev es)
                                      DOk ltS s4 scope =>
                                        let lam = foldr (\(rig, pat, ty, icit), sc =>
                                                    PLam (boundToFC env.origin pat) rig icit pat.val ty sc)
                                                    scope binders
                                        in pure (DOk (stepAdd ltBA ltS) s4 lam))) of
            DOk lt2 st3 tm => pure (DOk (stepAdd lt1 lt2) st3 tm)
            DErr st3 sev es => pure (DErr st3 sev es)
  where
    mkLamCase : FC -> FC -> List PClause -> PTerm
    mkLamCase fcCase fc alts =
      let var = PRef fcCase (MN (known Klcase) 0) in
      PLam fcCase top Explicit var (PInfer fcCase) (PCase (virtualiseFC fc) [] var alts)


export
parseListRange : WithBounds t -> IndentInfo -> List (WithBounds PTerm) -> PRead ->
                 {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseListRange s indents xs env rec lt st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_SYM_BRACKET_CLOSE then
    case !(withBounds env st (stepToken env)) of
      DErr st1 sev es => pure (DErr st1 sev es)
      DOk lt1 st1 b =>
        let fc = boundToFC env.origin (mergeBounds s b) in
        case getInitRange xs of
          Left msg => fatalMsg msg env st1
          Right (x0, mx1) => pure (DOk lt1 st1 (PRangeStream fc x0 mx1))
    else
      case !(withBounds env st (\s0 =>
               case !(callExpr rec env lt pdef indents s0) of
                 DErr s1 sev es => pure (DErr s1 sev es)
                 DOk lt1 s1 y =>
                   case !(expectSym SymBracketClose env s1) of
                     DOk lt2 s2 () => pure (DOk (stepAdd lt1 lt2) s2 y)
                     DErr s2 sev es => pure (DErr s2 sev es))) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt1 st1 yB =>
          let fc = boundToFC env.origin (mergeBounds s yB) in
          case getInitRange xs of
            Left msg => fatalMsg msg env st1
            Right (x0, mx1) => pure (DOk lt1 st1 (PRange fc x0 mx1 yB.val))


-- Zero-alloc lookahead: does `[ ... ]` starting at `pos` have a top-level `|` before `]`?
hasListCompBar : PRead -> Int -> IO Bool
hasListCompBar env pos =
  let fuel : Nat = if pos < env.tape.count then cast (env.tape.count - pos) else Z in
  go pos 0 fuel
  where
    go : Int -> Int -> Nat -> IO Bool
    go _ _ Z = pure False
    go i depth (S fuel) = do
      t <- tapeTagIO env.tape i
      if t == TOK_SYM_BRACKET_CLOSE then
        if depth == 0 then pure False
          else go (i + 1) (depth - 1) fuel
        else if t == TOK_SYM_BRACKET || t == TOK_SYM_LIST_BRACKET || t == TOK_SYM_SNOC_BRACKET
             || t == TOK_SYM_QUOTE_BRACKET || t == TOK_SYM_PAREN || t == TOK_SYM_DOT_PAREN
             || t == TOK_SYM_QUOTE_PAREN || t == TOK_SYM_BRACE || t == TOK_SYM_AT_BRACE
             || t == TOK_SYM_QUOTE_BRACE then
          go (i + 1) (depth + 1) fuel
        else if t == TOK_SYM_PAREN_CLOSE || t == TOK_SYM_BRACE_CLOSE then
          if depth == 0 then pure False
            else go (i + 1) (depth - 1) fuel
        else if t == TOK_SYM_BAR then
          if depth == 0 then pure True
            else go (i + 1) depth fuel
        else if t == TOK_END_INPUT then pure False
        else go (i + 1) depth fuel

export
parseListExpr : WithBounds t -> IndentInfo -> PRead ->
                {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseListExpr s indents env rec lt st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  -- Empty list fast path `[]`
  if t == TOK_SYM_BRACKET_CLOSE then
    case !(withBounds env st (stepToken env)) of
      DErr st1 sev es => pure (DErr st1 sev es)
      DOk lt1 st1 b =>
        let fc = boundToFC env.origin (mergeBounds s b) in
        pure (DOk lt1 st1 (PList fc fc []))
    else do
      hasBar <- hasListCompBar env pos
      if hasBar then
        alt st
          -- List comprehension `[ ret | cond1, cond2 ]`
          (\s0 =>
            case !(withBounds env s0 (\s1 =>
                     case !(callExpr rec env lt pnowith indents s1) of
                       DErr s2 sev es => pure (DErr s2 sev es)
                       DOk lt1 s2 ret =>
                         case !(expectSym SymBar env s2) of
                           DErr s3 sev es => pure (DErr s3 sev es)
                           DOk lt2 s3 () =>
                             let 0 lt12 = stepAdd lt1 lt2 in
                             case !(parseSepBy1 rec.acc (transitive (stepLte lt12) (lteSuccLeft lt)) s3 (expectSym SymComma env)
                                      (\leStep, s' => parseDoAct indents env rec (ltLe leStep (transitive (stepLt lt12) (lteSuccLeft lt))) s')) of
                               DErr s4 sev es => pure (DErr s4 sev es)
                               DOk lt3 s4 conds =>
                                 case !(expectSym SymBracketClose env s4) of
                                   DErr s5 sev es => pure (DErr s5 sev es)
                                   DOk lt4 s5 () =>
                                     let 0 lt123 = stepAdd lt12 lt3 in
                                     pure (DOk (stepAdd lt123 lt4) s5 (ret, conds)))) of
              DErr s1 sev es => pure (DErr s1 sev es)
              DOk lt1 s1 b =>
                let (ret, conds) = b.val in
                pure (DOk lt1 s1 (PComprehension (boundToFC env.origin (mergeBounds s b)) ret (concat conds))))
          (parseRegularList s indents env rec lt)
        else parseRegularList s indents env rec lt st
  where
    parseRegularList : WithBounds t -> IndentInfo -> PRead -> Rec bound -> (0 _ : LT rem bound) ->
                       PState rem -> IO (PRes True rem PTerm)
    parseRegularList sB ind env' rec' lt' s0 =
      case !(optWith [] s0 (\s1 =>
               case !(callExpr rec' env' lt' pdef ind s1) of
                 DErr s2 sev es => pure (DErr s2 sev es)
                 DOk lt1 s2 hd =>
                   case !(parseMany rec'.acc (transitive (stepLte lt1) (lteSuccLeft lt')) s2 (\leStep, s' =>
                            case !(withBounds env' s' (expectSym SymComma env')) of
                              DErr s3 sev es => pure (DErr s3 sev es)
                              DOk ltC s3 b =>
                                case !(mustWorkIO (callExpr rec' env' (ltLe (transitive (stepLte ltC) leStep) (transitive (stepLt lt1) (lteSuccLeft lt'))) pdef ind s3)) of
                                  DOk ltE s4 x => pure (DOk (stepAdd ltC ltE) s4 (x <$ b))
                                  DErr s4 sev es => pure (DErr s4 sev es))) of
                     DOk le2 s3 tl => pure (DOk (stepAdd lt1 le2) s3 ((hd <$ sB) :: tl))
                     DErr s3 sev es => pure (DErr s3 sev es))) of
        DErr s1 sev es => pure (DErr s1 sev es)
        DOk le1 s1 xs => do
          t2 <- tapeTagIO env'.tape (dsPos s1)
          if t2 == TOK_SYM_DOT_DOT then
            case !(stepToken env' s1) of
              DErr s3 sev es => pure (DErr s3 sev es)
              DOk ltD s3 _ =>
                let 0 ltAll = stepAdd le1 ltD in
                case !(parseListRange sB ind xs env' rec' (transitive (stepLt ltAll) (lteSuccLeft lt')) s3) of
                  DOk ltR s4 r => pure (DOk (stepAdd ltAll ltR) s4 r)
                  DErr s4 sev es => pure (DErr s4 sev es)
            else
              case !(withBounds env' s1 (expectSym SymBracketClose env')) of
                DErr s3 sev es => pure (DErr s3 sev es)
                DOk ltC s3 b =>
                  let fc = boundToFC env'.origin (mergeBounds sB b)
                      nilFC = if null xs then fc else boundToFC env'.origin b
                      elems = map (\t => (boundToFC env'.origin t, t.val)) xs
                  in pure (DOk (stepAdd le1 ltC) s3 (PList fc nilFC elems))


export
parseSnocListExpr : WithBounds t -> IndentInfo -> PRead ->
                    {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseSnocListExpr s indents env rec lt st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_SYM_BRACKET_CLOSE then
    case !(withBounds env st (stepToken env)) of
      DErr st1 sev es => pure (DErr st1 sev es)
      DOk lt1 st1 b =>
        let fc = boundToFC env.origin (mergeBounds s b) in
        pure (DOk lt1 st1 (PSnocList fc fc [<]))
    else
      case !(optMaybe st (\s0 =>
               case !(parseMany rec.acc (lteSuccLeft lt) s0 (\leStep, s' =>
                        case !(callExpr rec env (ltLe leStep lt) pdef indents s') of
                          DErr s1 sev es => pure (DErr s1 sev es)
                          DOk lt1 s1 x =>
                            case !(withBounds env s1 (expectSym SymComma env)) of
                              DOk lt2 s2 b => pure (DOk (stepAdd lt1 lt2) s2 (x <$ b))
                              DErr s2 sev es => pure (DErr s2 sev es))) of
                 DErr s1 sev es => pure (DErr s1 sev es)
                 DOk le1 s1 hd =>
                   case !(callExpr rec env (ltLe (stepLte le1) lt) pdef indents s1) of
                     DOk lt2 s2 tl => pure (DOk (stepAdd le1 lt2) s2 (hd, tl))
                     DErr s2 sev es => pure (DErr s2 sev es))) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk le1 st1 mHeadTail =>
          case !(withBounds env st1 (expectSym SymBracketClose env)) of
            DErr st2 sev es => pure (DErr st2 sev es)
            DOk lt2 st2 b =>
              let xs : SnocList (WithBounds PTerm)
                  xs = case mHeadTail of
                         Nothing       => [<]
                         Just (hd, tl) => ([<] <>< hd) :< (tl <$ b)
                  fc = boundToFC env.origin (mergeBounds s b)
                  nilFC = if null xs then fc else boundToFC env.origin s
                  elems = map (\t => (boundToFC env.origin t, t.val)) xs
              in pure (DOk (stepAdd le1 lt2) st2 (PSnocList fc nilFC elems))


export
parseIdiomExpr : IndentInfo -> PRead ->
                 {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseIdiomExpr indents env rec le st =
  case !(withBounds env st (\s =>
           case !(parseNamespacedSymbol SymIdiom SymDotIdiom env s) of
             DErr s1 sev es => pure (DErr s1 sev es)
             DOk lt1 s1 mns =>
               case !(callExpr rec env (transitive (stepLt lt1) le) pdef indents s1) of
                 DErr s2 sev es => pure (DErr s2 sev es)
                 DOk lt2 s2 tm =>
                   case !(expectSym SymIdiomClose env s2) of
                     DOk lt3 s3 () => pure (DOk (stepAdd (stepAdd lt1 lt2) lt3) s3 (tm, mns))
                     DErr s3 sev es => pure (DErr s3 sev es))) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt st1 b => pure (DOk lt st1 (PIdiom (boundToFC env.origin b) (snd b.val) (fst b.val)))

-- --------------------------------------------------------------------------
-- Binders, lambdas, let, case, if, record updates, rewrite, do, lazy, strings
-- --------------------------------------------------------------------------


export
parseWith : IndentInfo -> PRead ->
            {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseWith indents env rec le st =
  case !(withBounds env st (\s =>
           case !(expectKw KwWith env s) of
             DErr s1 sev es => pure (DErr s1 sev es)
             DOk lt1 s1 () =>
               case !(parseWithNS rec (lteSuccLeft (transitive (stepLt lt1) le)) s1) of
                 DErr s3 sev es => pure (DErr s3 sev es)
                 DOk lt2 s3 ns =>
                   let 0 lt12 = stepAdd lt1 lt2 in
                   case !(callExpr rec env (transitive (stepLt lt12) le) pdef indents s3) of
                     DErr s4 sev es => pure (DErr s4 sev es)
                     DOk lt3 s4 rhs => pure (DOk (stepAdd lt12 lt3) s4 (ns, rhs)))) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt st1 b =>
      let (ns, rhs) = b.val in
      pure (DOk lt st1 (PWithUnambigNames (boundToFC env.origin b) ns rhs))
  where
    parseWithNS : {0 r : Nat} -> {0 b : Nat} -> Rec b -> (0 _ : LTE r b) -> PState r -> IO (PRes True r (List (FC, Name)))
    parseWithNS rec1 le1 s = do
      t2 <- tapeTagIO env.tape (dsPos s)
      if t2 == TOK_SYM_BRACKET then
        case !(stepToken env s) of
          DErr s3 sev es => pure (DErr s3 sev es)
          DOk ltB s3 _ =>
            case !(parseSepBy1 rec1.acc (transitive (stepLte ltB) le1) s3 (expectSym SymComma env)
                     (\_, s' => withBounds env s' (parseName env))) of
              DErr s4 sev es => pure (DErr s4 sev es)
              DOk ltNs s4 ns =>
                case !(expectSym SymBracketClose env s4) of
                  DErr s5 sev es => pure (DErr s5 sev es)
                  DOk ltC s5 () =>
                    pure (DOk (stepAdd (stepAdd ltB ltNs) ltC)
                              s5 (map (\nm => (boundToFC env.origin nm, nm.val)) (forget ns)))
        else
          case !(withBounds env s (parseName env)) of
            DErr s3 sev es => pure (DErr s3 sev es)
            DOk ltN s3 nm => pure (DOk ltN s3 [(boundToFC env.origin nm, nm.val)])


export
parseOpBinderTypes : IndentInfo -> WithBounds PTerm -> PRead ->
                     {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) -> PState rem -> IO (PRes True rem (OperatorLHSInfo PTerm))
parseOpBinderTypes indents boundName env rec lt st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_SYM_COLON then
    case !(stepToken env st) of
      DErr st1 sev es => pure (DErr st1 sev es)
      DOk lt1 st1 _ =>
        case !(callType rec env (transitive (stepLt lt1) (lteSuccLeft lt)) pdef indents st1) of
          DErr st2 sev es => pure (DErr st2 sev es)
          DOk lt2 st2 ty =>
            let 0 lt12 = stepAdd lt1 lt2 in do
              t3 <- tapeTagIO env.tape (dsPos st2)
              if t3 == TOK_SYM_LEFT_ARROW then
                case !(alt0 {c1 = True} {c2 = False} st2
                         (\s =>
                           case !(stepToken env s) of
                             DErr s1 sev es => pure (DErr s1 sev es)
                             DOk lt3 s1 _ =>
                               let 0 lt123 = stepAdd lt12 lt3 in
                               case !(callExpr rec env (transitive (stepLt lt123) (lteSuccLeft lt)) pdef indents s1) of
                                 DOk lt4 s2 e => pure (DOk (stepAdd lt3 lt4) s2 (BindExplicitType boundName.val ty e))
                                 DErr s2 sev es => pure (DErr s2 sev es))
                         (\s => pure (DOk StepSame s (BindType boundName.val ty)))) of
                  DOk leS s v => pure (DOk (stepAdd lt12 leS) s v)
                  DErr s sev es => pure (DErr s sev es)
                else pure (DOk lt12 st2 (BindType boundName.val ty))
    else if t == TOK_SYM_LEFT_ARROW then
      case !(stepToken env st) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt1 st1 _ =>
          case !(callExpr rec env (transitive (stepLt lt1) (lteSuccLeft lt)) pdef indents st1) of
            DOk lt2 st2 e => pure (DOk (stepAdd lt1 lt2) st2 (BindExpr boundName.val e))
            DErr st2 sev es => pure (DErr st2 sev es)
    else failExp (ExpSym SymColon) env st


export
parseAutobindOp : ParseOpts -> IndentInfo -> PRead ->
                  {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PTerm)
parseAutobindOp q indents env rec le st =
  case !(withFC env st (\s =>
           case !(withFC env s (\s0 =>
                    parens env s0 (\ltP, s1 =>
                      case !(withBounds env s1 (callExpr rec env (transitive ltP le) plhs indents)) of
                        DErr s2 sev es => pure (DErr s2 sev es)
                        DOk ltB s2 boundName =>
                          case !(parseOpBinderTypes indents boundName env rec (ltLe (lteSuccLeft (stepLt ltB)) (transitive ltP le)) s2) of
                            DOk ltT s3 lhs => pure (DOk (stepAdd ltB ltT) s3 lhs)
                            DErr s3 sev es => pure (DErr s3 sev es)))) of
             DErr s1 sev es => pure (DErr s1 sev es)
             DOk lt1 s1 binder =>
               case !(checkContinue indents env s1) of
                 DCErr s2 sev es => pure (DErr s2 sev es)
                 DCOk s2 =>
                   case !(withFC env s2 (parseIOperator env)) of
                     DErr s3 sev es => pure (DErr s3 sev es)
                     DOk lt2 s3 op =>
                       let s3c = commitSt s3
                           0 lt12 = stepAdd lt1 lt2
                       in case !(callExpr rec env (transitive (stepLt lt12) le) q indents s3c) of
                            DErr s4 sev es => pure (DErr s4 sev es)
                            DOk lt3 s4 e => pure (DOk (stepAdd lt12 lt3) s4 (binder, op, e)))) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt st1 b =>
      let (binder, op, e) = b.val in
      pure (DOk lt st1 (POp b.fc binder op e))
