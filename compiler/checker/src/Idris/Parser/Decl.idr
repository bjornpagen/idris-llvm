-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Non-recursive top-level declaration and clause parsers for Idris 2.
module Idris.Parser.Decl

import Idris.Parser.Common
import Idris.Parser.ExprAtom
import Idris.Parser.Expr
import Parser.Rule.Source

%default total

%hide Core.Core.(>>)
%hide Core.Core.(>>=)
%hide Core.Core.pure
%hide Core.Core.(<*>)
%hide Core.Core.traverse
%hide Core.Core.map

||| The indented declarations that follow a header which began in column `col`.
declBlock : Int -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) ->
            PState rem -> IO (PRes False rem (List PDecl))
declBlock col env rec lt st =
  mapRes collectDefs (parseBlockAfter col env rec.acc (lteSuccLeft lt) st (\ind, leStep, s => callDecl rec env (ltLe leStep lt) ind s))

||| The same, where there must be one.
someDecls : Int -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 lt : LT rem bound) ->
            PState rem -> IO (PRes True rem (List PDecl))
someDecls col env rec lt st =
  mapRes (collectDefs . forget) (parseNonEmptyBlockAfter col env rec.acc (lteSuccLeft lt) st (\ind, leStep, s => callDecl rec env (ltLe leStep lt) ind s))

parseWhereBlock : Int -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                  PState rem -> IO (PRes True rem (List PDecl))
parseWhereBlock col env rec le st =
  andThen StepSame (expectKw KwWhere env st) $ \lt, st, _ =>
  andThen lt (declBlock col env rec (transitive (stepLt lt) le) st) $ \lt, st, ds =>
  pure (DOk lt st ds)

parsePlainBinder : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                   PState rem -> IO (PRes True rem PlainBinder)
parsePlainBinder indents env rec le st =
  andThen StepSame (withFC env st (parseUserName env)) $ \lt, st, nm =>
  andThen lt (expectSym SymColon env st) $ \lt, st, _ =>
  andThen lt (parseTypeExpr pdef indents env rec (transitive (stepLte lt) le) st) $ \lt, st, ty =>
  pure (DOk lt st (MkWithName nm ty))

parseBasicMultiBinder : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                        PState rem -> IO (PRes True rem BasicMultiBinder)
parseBasicMultiBinder indents env rec le st =
  andThen StepSame (parseMultiplicity env st) $ \lt, st, rig =>
  andThen lt (parseSepBy1 rec.acc (transitive (stepLte lt) le) st (expectSym SymComma env)
               (\_, s => withFC env s (parseUserName env))) $ \lt, st, nms =>
  andThen lt (expectSym SymColon env st) $ \lt, st, _ =>
  andThen lt (parseTypeExpr pdef indents env rec (transitive (stepLte lt) le) st) $ \lt, st, ty =>
  pure (DOk lt st (MkBasicMultiBinder rig nms ty))

parseTyDecls : ({0 r : Nat} -> PState r -> IO (PRes True r Name)) ->
               String -> IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
               PState rem -> IO (PRes True rem PTypeDecl)
parseTyDecls declName predoc indents env rec le st =
  let start = dsPos st in
  andThen StepSame (parseSepBy1 rec.acc le st (expectSym SymComma env) (\leStep, st =>
                      andThen StepSame (parseOptDocumentation env rec.acc (transitive leStep le) st) $ \lt, st, d =>
                      andThen lt (withFC env st declName) $ \lt, st, nm =>
                      pure (DOk lt st (d, nm)))) $ \lt, st, docns =>
  andThen lt (withBounds env st (expectSym SymColon env)) $ \lt, st, b =>
  andThen lt (mustWorkBecause b.bounds "Expected a type declaration" env st
               (parseTypeExpr pdef indents env rec (transitive (stepLte lt) le))) $ \lt, st, ty =>
  andCheck (checkAtEnd indents env st) $ \st => do
  fc <- spanFCIO env start (dsPos st)
  pure (DOk lt st (MkFCVal fc (MkPTy docns predoc ty)))

parseWithProblem : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                   PState rem -> IO (PRes True rem PWithProblem)
parseWithProblem indents env rec le st =
  andThen StepSame (parseMultiplicity env st) $ \lt, st, rig =>
  andThen lt (mustWorkIO (withBounds env st (expectSym SymParen env))) $ \lt, st, start =>
  andThen lt (parseBracketedExpr start indents env rec (transitive (stepLt lt) le) st) $ \lt, st, wval =>
  andThen lt (optMaybe st (\st =>
                andThen StepSame (expectKw KwProof env st) $ \lt, st, _ =>
                andThen lt (parseMultiplicity env st) $ \lt, st, prig =>
                andThen lt (parseUserName env st) $ \lt, st, pnm =>
                pure (DOk lt st (prig, pnm)))) $ \lt, st, prf =>
  pure (DOk lt st (MkPWithProblem rig wval prf))

||| What follows a clause's left-hand side, which began at the token `start`.
parseRHS : (withArgs : Nat) -> (start : Int) -> IndentInfo ->
           (PTerm, List (FC, PTerm)) -> PRead ->
           {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem PClause)
parseRHS withArgs start indents lhs env rec le st = do
  t <- tapeTagIO env.tape (dsPos st)
  col <- tapeStartColIO env.tape start
  if t == TOK_SYM_EQUALS then
    mustWorkIO $
      andThen StepSame (stepToken env st) $ \lt, st, _ =>
      andCheck (checkContinue indents env st) $ \st =>
      andThen lt (parseTypeExpr pdef indents env rec (transitive (stepLte lt) le) st) $ \lt, st, rhs =>
      andThen lt (optWith [] st (parseWhereBlock col env rec (transitive (stepLte lt) le))) $ \lt, st, ws =>
      case !(checkAtEnd indents env st) of
        DCErr st _ _ => do
          loc <- tapeBoundsIO env.tape (dsPos st)
          fatalLocMsg loc "Not the end of a block entry, check indentation" env st
        DCOk st => do
          fc <- spanFCIO env start (dsPos st)
          pure (DOk lt st (MkPatClause fc (applyWithArgs lhs) rhs ws))
    else if t == TOK_KW_WITH then
      andThen StepSame (stepToken env st) $ \lt, st, _ =>
      andThen lt (parseWithFlags env rec.acc (transitive (stepLte lt) le) st) $ \lt, st, flags =>
      andThen lt (parseSepBy1 rec.acc (transitive (stepLte lt) le) st (expectSym SymBar env)
                   (\leStep, s => parseWithProblem indents env rec (transitive leStep (transitive (stepLte lt) le)) s)) $ \lt, st, wps =>
      andThen lt (mustWorkIO (
                   parseNonEmptyBlockAfter col env rec.acc (transitive (stepLte lt) le) st
                     (\ind, leStep, s => callClause rec env (ltLe leStep (transitive (stepLt lt) le)) (S (length wps.tail) + withArgs) (Just lhs) ind s))) $ \lt, st, ws => do
      fc <- spanFCIO env start (dsPos st)
      pure (DOk lt st (MkWithClause fc (applyWithArgs lhs) wps flags (forget ws)))
    else if t == TOK_KW_IMPOSSIBLE then
      andThen StepSame (stepToken env st) $ \lt, st, _ =>
      andCheck (checkAtEnd indents env st) $ \st => do
      fc <- spanFCIO env start (dsPos st)
      pure (DOk lt st (MkImpossible fc (applyWithArgs lhs)))
    else failExp (ExpSym SymEquals) env st


export
parseClause : (withArgs : Nat) -> IMaybe (isSucc withArgs) (PTerm, List (FC, PTerm)) ->
              IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
              PState rem -> IO (PRes True rem PClause)
parseClause withArgs mlhs indents env rec le st =
  let start = dsPos st in
  andThen StepSame (mapRes (ownLHS mlhs) (parseOpExpr plhs indents env rec le st)) $ \lt, st, lhsws =>
  andThen lt (parseMany rec.acc (transitive (stepLte lt) le) st (\leStep, s =>
                andThen StepSame (expectSym SymBar env s) $ \ltB, s, _ =>
                andThen ltB (withFC env s (parseExpr plhs indents env rec (transitive (stepLte ltB) (transitive leStep (transitive (stepLte lt) le))))) $ \ltE, s, tm =>
                pure (DOk ltE s (tm.fc, tm.val)))) $ \lt, st, extra =>
  let lhs = mapSnd (++ extra) lhsws
      given = length (snd lhs)
  in if withArgs /= given then
       fatalMsg ("Wrong number of 'with' arguments: expected " ++ show withArgs
                 ++ " but got " ++ show given) env st
     else
       andThen lt (parseRHS withArgs start indents lhs env rec (transitive (stepLte lt) le) st) $ \lt, st, c =>
       pure (DOk lt st c)
  where
    -- `_` in a `with` clause stands for the parent's left-hand side
    ownLHS : {w : Nat} -> IMaybe (isSucc w) (PTerm, List (FC, PTerm)) -> PTerm -> (PTerm, List (FC, PTerm))
    ownLHS {w = S _} (Just parent) (PImplicit fc) = relocateLHS (virtualiseFC fc) parent
    ownLHS _ e = (e, [])

-- --------------------------------------------------------------------------
-- Data, record, interface, implementation, parameter, directive declarations
-- --------------------------------------------------------------------------


parseSimpleCon : PTerm -> IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                 PState rem -> IO (PRes True rem PTypeDecl)
parseSimpleCon ret indents env rec le st =
  let start = dsPos st in
  andThen StepSame (parseOptDocumentation env rec.acc le st) $ \lt, st, cdoc =>
  andThen lt (withFC env st (parseDataConName env)) $ \lt, st, cname =>
  andThen lt (parseMany rec.acc (transitive (stepLte lt) le) st
               (\leStep, s => withFC env s (parseArgExpr plhs indents env rec (transitive leStep (transitive (stepLte lt) le))))) $ \lt, st, params =>
  case traverse conArg (concat (map distribData params)) of
    Nothing => fatalMsg "Named arguments not allowed in ADT constructors" env st
    Just args =>
      andCheck (checkAtEnd indents env st) $ \st => do
      fc <- spanFCIO env start (dsPos st)
      pure (DOk lt st (MkFCVal fc (MkPTy (singleton ("", cname)) cdoc (mkDataConType ret args))))


parseDataDeclBody : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                    PState rem -> IO (PRes True rem PDataDecl)
parseDataDeclBody indents env rec le st =
  let start = dsPos st in
  andThen StepSame (expectKw KwData env st) $ \lt, st, _ =>
  andThen lt (mustWorkIO (withFC env st (parseDataTypeName env))) $ \lt, st, nm =>
  andThen lt (alt0 {c1 = True} {c2 = False} st
               (parseSimpleData start nm (transitive (stepLte lt) le))
               (parseGadtData start nm.val (transitive (stepLte lt) le))) $ \lt, st, dat =>
  pure (DOk lt st dat)
  where
    parseSimpleData : Int -> WithFC Name -> {0 r : Nat} -> (0 _ : LTE r bound) -> PState r -> IO (PRes True r PDataDecl)
    parseSimpleData start tyName le st =
      andThen StepSame (parseMany rec.acc le st (\_, s => withBounds env s (parseName env))) $ \lt, st, params =>
      andThen lt (expectSym SymEquals env st) $ \lt, st, _ => do
      tyfc <- spanFCIO env start (dsPos st)
      let args = map (\x => PRef (boundToFC env.origin x) x.val) params
          conRetTy = papply tyfc (PRef tyName.fc tyName.val) args
      andThen lt (mustWorkIO (
                   parseSepBy1 rec.acc (transitive (stepLte lt) le) st (expectSym SymBar env)
                     (\leStep, s => parseSimpleCon conRetTy indents env rec (transitive leStep (transitive (stepLte lt) le)) s))) $ \lt, st, cons => do
      fc <- spanFCIO env start (dsPos st)
      pure (DOk lt st (MkPData fc tyName.val (Just (mkTyConType env.origin tyfc params)) [] (forget cons)))

    parseDataBody : (start, headEnd : Int) -> Name -> Maybe PTerm -> {0 r : Nat} -> (0 _ : LTE r bound) ->
                    PState r -> IO (PRes False r PDataDecl)
    parseDataBody start headEnd tyname mty le st =
      alt0 {c1 = False} {c2 = True} st
        (\st =>
          case mty of
            Nothing => failMsg "Telescope is not optional in forward declaration" env st
            Just ty =>
              andCheck (checkAtEndIndent indents env st) $ \st => do
              fc <- spanFCIO env start headEnd
              pure (DOk StepSame st (MkPLater fc tyname ty)))
        (\st =>
          andThen StepSame (mustWorkIO (expectKw KwWhere env st)) $ \lt, st, _ =>
          andThen lt (parseDataOpts env rec.acc (transitive (stepLte lt) le) st) $ \lt, st, opts => do
          mincol <- tapeStartColIO env.tape start
          andThen lt (parseBlockAfter mincol env rec.acc (transitive (stepLte lt) le) st
                       (\ind, leStep, s => parseTyDecls (\s' => mustWorkIO (parseDataConName env s')) "" ind env rec (transitive leStep (transitive (stepLte lt) le)) s)) $ \lt, st, cs => do
          fc <- spanFCIO env start (dsPos st)
          pure (DOk lt st (MkPData fc tyname mty opts cs)))

    parseGadtData : Int -> Name -> {0 r : Nat} -> (0 _ : LTE r bound) -> PState r -> IO (PRes False r PDataDecl)
    parseGadtData start tyName le st =
      let headEnd = dsPos st in
      andThen StepSame (optMaybe st (\st =>
                          andThen StepSame (expectSym SymColon env st) $ \lt, st, _ =>
                          andThen lt (parseTypeExpr pdef indents env rec (transitive (stepLte lt) le) (commitSt st)) $ \lt, st, ty =>
                          pure (DOk lt st ty))) $ \lt, st, mty =>
      andThen lt (parseDataBody start headEnd tyName mty (transitive (stepLte lt) le) st) $ \lt, st, dat =>
      pure (DOk lt st dat)


parseDirective : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                 PState rem -> IO (PRes True rem Directive)
parseDirective indents env rec le st =
  case !(pragmaHere env st) of
    Just KwHide =>
      dir1 KwHide (\s => alt s (parseFixityNS env) (\s' => mapRes HideName (parseName env s'))) Hide
    Just KwUnhide => dir1 KwUnhide (parseName env) Unhide
    Just KwLogging => dir1 KwLogging (parseLogLevel env) Logging
    Just KwAutoLazy => dir1 KwAutoLazy (parseOnOff env) LazyOn
    Just KwUnboundImplicits => dir1 KwUnboundImplicits (parseOnOff env) UnboundImplicits
    Just KwPrefixRecordProjections => dir1 KwPrefixRecordProjections (parseOnOff env) PrefixRecordProjections
    Just KwNfMetavarThreshold => dir1 KwNfMetavarThreshold (parseIntLit env) (NFMetavarThreshold . fromInteger)
    Just KwPair =>
      andThen StepSame (parsePragma KwPair env st) $ \lt, st, _ =>
      andThen lt (parseName env st) $ \lt, st, ty =>
      andThen lt (parseName env st) $ \lt, st, f =>
      andThen lt (parseName env st) $ \lt, st, sc =>
      andCheck (checkAtEnd indents env st) $ \st =>
      pure (DOk lt st (PairNames ty f sc))
    Just KwRewrite =>
      andThen StepSame (parsePragma KwRewrite env st) $ \lt, st, _ =>
      andThen lt (parseName env st) $ \lt, st, eq =>
      andThen lt (parseName env st) $ \lt, st, rw =>
      andCheck (checkAtEnd indents env st) $ \st =>
      pure (DOk lt st (RewriteName eq rw))
    Just KwIntegerLit => dir1 KwIntegerLit (parseName env) PrimInteger
    Just KwStringLit => dir1 KwStringLit (parseName env) PrimString
    Just KwCharLit => dir1 KwCharLit (parseName env) PrimChar
    Just KwDoubleLit => dir1 KwDoubleLit (parseName env) PrimDouble
    Just KwTTImpLit => dir1 KwTTImpLit (parseName env) PrimTTImp
    Just KwNameLit => dir1 KwNameLit (parseName env) PrimName
    Just KwDeclsLit => dir1 KwDeclsLit (parseName env) PrimDecls
    Just KwName =>
      andThen StepSame (parsePragma KwName env st) $ \lt, st, _ =>
      andThen lt (parseName env st) $ \lt, st, nm =>
      andThen lt (parseSepBy1 rec.acc (transitive (stepLte lt) le) st (expectSym SymComma env) (\_, s => parseUserName env s)) $ \lt, st, ns =>
      andCheck (checkAtEnd indents env st) $ \st =>
      pure (DOk lt st (Names nm (forget (map nameRoot ns))))
    Just KwAllowOverloads => dir1 KwAllowOverloads (parseName env) Overloadable
    Just KwLanguage => dir1 KwLanguage (\s => mustWorkIO (parseExtension env s)) Extension
    Just KwDefault => dir1 KwDefault (parseTotalityOpt env) DefaultTotality
    _ => failExp (ExpPragma KwHide) env st
  where
    dir1 : KwPragma -> ({0 r : Nat} -> PState r -> IO (PRes True r a)) ->
           (a -> Directive) -> IO (PRes True rem Directive)
    dir1 kw p mk =
      andThen StepSame (parsePragma kw env st) $ \lt, st, _ =>
      andThen lt (p st) $ \lt, st, v =>
      andCheck (checkAtEnd indents env st) $ \st =>
      pure (DOk lt st (mk v))


parseDefImplicitField : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                        PState rem -> IO (PRes True rem (PiInfo PTerm))
parseDefImplicitField indents env rec le st =
  andThen StepSame (expectKw KwDefault env st) $ \lt, st, _ =>
  andThen lt (parseSimpleExpr indents env rec (transitive (stepLte lt) le) (commitSt st)) $ \lt, st, tm =>
  pure (DOk lt st (DefImplicit tm))

||| After the `{` of a binder: `auto`, `default e`, or nothing, a plain implicit.
parseBraceInfo : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                 PState rem -> IO (PRes False rem (PiInfo PTerm))
parseBraceInfo indents env rec le st =
  optWith Implicit (commitSt st) (\s => do
    t <- tapeTagIO env.tape (dsPos s)
    if t == TOK_KW_AUTO then tokenAs AutoImplicit env s
      else parseDefImplicitField indents env rec le s)


parseConstraints : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                   PState rem -> IO (PRes False rem (List (Maybe Name, PTerm)))
parseConstraints indents env rec le st =
  parseMany rec.acc le st (\leStep, s =>
    alt s
      (\st =>
        andThen StepSame (parseAppExpr pdef indents env rec (transitive leStep le) st) $ \lt, st, tm =>
        andThen lt (expectSym SymFatArrow env st) $ \lt, st, _ =>
        pure (DOk lt st (Nothing, tm)))
      (\st =>
        andThen StepSame (expectSym SymParen env st) $ \lt, st, _ =>
        andThen lt (parseName env st) $ \lt, st, nm =>
        andThen lt (expectSym SymColon env st) $ \lt, st, _ =>
        andThen lt (parseTypeExpr pdef indents env rec (transitive (stepLte lt) (transitive leStep le)) st) $ \lt, st, tm =>
        andThen lt (expectSym SymParenClose env st) $ \lt, st, _ =>
        andThen lt (expectSym SymFatArrow env st) $ \lt, st, _ =>
        pure (DOk lt st (Just nm, tm))))


parseImplBinds : IndentInfo -> (namedImpl : Bool) -> PRead ->
                 {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                 PState rem -> IO (PRes False rem (List (WithFCRigName (PiBindData PTerm))))
parseImplBinds indents namedImpl env rec le st =
  mapRes concat (parseMany rec.acc le st (\leStep, s => parseBinds (transitive leStep le) s))
  where
    isDefImp : PiInfo a -> Bool
    isDefImp (DefImplicit _) = True
    isDefImp _               = False

    parseBinds : {0 r : Nat} -> (0 _ : LTE r bound) -> PState r -> IO (PRes True r (List (WithFCRigName (PiBindData PTerm))))
    parseBinds le st =
      andThen StepSame (expectSym SymBrace env st) $ \lt, st, _ =>
      andThen lt (withBounds0 env st (\s =>
                   optWith Implicit s (parseDefImplicitField indents env rec (transitive (stepLte lt) le)))) $ \lt, st, piInfo =>
      if not namedImpl && isDefImp piInfo.val then
        fatalLocMsg piInfo.bounds "Default implicits are allowed only for named implementations" env st
      else
        andThen lt (parsePiBindListName indents env rec (transitive (stepLt lt) le) st) $ \lt, st, (rig, nms, ty) =>
        andThen lt (commitSymbol SymBraceClose env st) $ \lt, st, _ =>
        andThen lt (commitSymbol SymArrow env st) $ \lt, st, _ =>
        pure (DOk lt st (map (\nm => MkWithFCRigName (virtualiseFC nm.fc) rig nm (MkPiBindData piInfo.val ty)) (forget nms)))


parseFieldDecl : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                 PState rem -> IO (PRes True rem PField)
parseFieldDecl indents env rec le st =
  andThen StepSame (parseOptDocumentation env rec.acc le st) $ \lt, st, doc => do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_SYM_BRACE then
    andThen lt (stepToken env st) $ \lt, st, _ =>
    andThen lt (parseBraceInfo indents env rec (transitive (stepLte lt) le) st) $ \lt, st, impl =>
    andThen lt (parseFieldBody doc impl (transitive (stepLte lt) le) st) $ \lt, st, fs =>
    andThen lt (expectSym SymBraceClose env st) $ \lt, st, _ =>
    andCheck (checkAtEnd indents env st) $ \st =>
    pure (DOk lt st fs)
    else
      andThen lt (parseFieldBody doc Explicit (transitive (stepLte lt) le) st) $ \lt, st, fs =>
      andCheck (checkAtEnd indents env st) $ \st =>
      pure (DOk lt st fs)
  where
    parseFieldName : {0 r : Nat} -> PState r -> IO (PRes True r Name)
    parseFieldName st = do
      t <- tapeTagIO env.tape (dsPos st)
      if t == TOK_SYM_UNDERSCORE then do
        b <- tapeBoundsIO env.tape (dsPos st)
        fatalLocMsg b "Fields have to be named" env st
        else parseName env st

    parseFieldBody : String -> PiInfo PTerm -> {0 r : Nat} -> (0 _ : LTE r bound) ->
                     PState r -> IO (PRes True r PField)
    parseFieldBody doc pi le st =
      let start = dsPos st in
      andThen StepSame (parseMultiplicity env st) $ \lt, st, rig =>
      andThen lt (parseSepBy1 rec.acc (transitive (stepLte lt) le) st (expectSym SymComma env)
                   (\_, s => withFC env s parseFieldName)) $ \lt, st, nms =>
      andThen lt (expectSym SymColon env st) $ \lt, st, _ =>
      andThen lt (parseTypeExpr pdef indents env rec (transitive (stepLte lt) le) st) $ \lt, st, ty => do
      fc <- spanFCIO env start (dsPos st)
      pure (DOk lt st (MkWithFCDocRigNames fc doc rig (forget nms) (MkPiBindData pi ty)))


parseTypedArg : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                PState rem -> IO (PRes True rem PBinder)
parseTypedArg indents env rec le st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_SYM_PAREN then
    mapRes (binder Explicit) (parens env st (\ltP, s => parsePiBindListName indents env rec (transitive ltP le) s))
    else if t == TOK_SYM_BRACE then
      andThen StepSame (stepToken env st) $ \lt, st, _ =>
      andThen lt (parseBraceInfo indents env rec (transitive (stepLte lt) le) st) $ \lt, st, info =>
      andThen lt (parsePiBindListName indents env rec (transitive (stepLt lt) le) st) $ \lt, st, names =>
      andThen lt (expectSym SymBraceClose env st) $ \lt, st, _ =>
      pure (DOk lt st (binder info names))
    else failExp (ExpSym SymParen) env st
  where
    binder : PiInfo PTerm -> (RigCount, List1 (WithFC Name), PTerm) -> PBinder
    binder info (rig, nms, ty) = MkPBinder info (MkBasicMultiBinder rig nms ty)


parseRecordParam : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                   PState rem -> IO (PRes True rem PBinder)
parseRecordParam indents env rec le st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_SYM_PAREN || t == TOK_SYM_BRACE then
    parseTypedArg indents env rec le st
    else
      mapRes (\nm => MkFullBinder Explicit top nm (PInfer nm.fc)) (withFC env st (parseUserName env))


parseIfaceDeclBody : String -> WithDefault Visibility Private -> IndentInfo -> PRead ->
                     {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                     PState rem -> IO (PRes True rem PDeclNoFC)
parseIfaceDeclBody doc vis indents env rec le st = do
  col <- tapeStartColIO env.tape (dsPos st)
  andThen StepSame (expectKw KwInterface env st) $ \lt, st, _ =>
    andThen lt (parseConstraints indents env rec (transitive (stepLte lt) le) st) $ \lt, st, cons =>
    andThen lt (parseName env st) $ \lt, st, nm =>
    andThen lt (parseMany rec.acc (transitive (stepLte lt) le) st
                 (\leStep, s => parseIfaceParam (transitive leStep (transitive (stepLte lt) le)) s)) $ \lt, st, params =>
    andThen lt (optMaybe st (\st =>
                  andThen StepSame (withBounds env st (expectSym SymBar env)) $ \ltB, st, b =>
                  andThen ltB (mustWorkBecause b.bounds "Expected list of determining parameters" env st
                                (\s => parseSepBy1 rec.acc (transitive (stepLte ltB) (transitive (stepLte lt) le)) s (expectSym SymComma env) (\_, s' => parseName env s'))) $ \ltD, st, det =>
                  pure (DOk ltD st det))) $ \lt, st, det =>
    andThen lt (expectKw KwWhere env st) $ \lt, st, _ =>
    andThen lt (optMaybe st (parseRecordConstructor env rec.acc (transitive (stepLte lt) le))) $ \lt, st, dc =>
    andThen lt (declBlock col env rec (transitive (stepLt lt) le) st) $ \lt, st, body =>
    pure (DOk lt st (PInterface vis cons nm doc params det dc body))
  where
    parseIfaceParam : {0 r : Nat} -> (0 _ : LTE r bound) -> PState r -> IO (PRes True r BasicMultiBinder)
    parseIfaceParam le st =
      alt st
        (\s => parens env s (\ltP, s' => parseBasicMultiBinder indents env rec (lteSuccLeft (transitive ltP le)) s'))
        (\s => mapRes (\nm => MkBasicMultiBinder erased (singleton nm) (PInfer nm.fc)) (withFC env s (parseName env)))


parseImplDeclBody : Visibility -> List PFnOpt -> IndentInfo -> PRead ->
                    {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                    PState rem -> IO (PRes True rem PDeclNoFC)
parseImplDeclBody vis opts indents env rec le st = do
  col <- tapeStartColIO env.tape (dsPos st)
  andThen StepSame (optWith () st (expectKw KwImplementation env)) $ \lt, st, _ =>
    andThen lt (optMaybe st (\st =>
                  andThen StepSame (expectSym SymBracket env st) $ \lt, st, _ =>
                  andThen lt (parseName env st) $ \lt, st, nm =>
                  andThen lt (expectSym SymBracketClose env st) $ \lt, st, _ =>
                  pure (DOk lt st nm))) $ \lt, st, iname =>
    andThen lt (parseImplBinds indents (isJust iname) env rec (transitive (stepLte lt) le) st) $ \lt, st, impls =>
    andThen lt (parseConstraints indents env rec (transitive (stepLte lt) le) st) $ \lt, st, cons =>
    andThen lt (parseName env st) $ \lt, st, nm =>
    andThen lt (parseMany rec.acc (transitive (stepLte lt) le) st (\leStep, s =>
                  andCheck (checkContinue indents env s) $ \s =>
                  parseSimpleExpr indents env rec (transitive leStep (transitive (stepLte lt) le)) s)) $ \lt, st, params =>
    andThen lt (optWith [] st (\st =>
                  andThen StepSame (expectKw KwUsing env st) $ \ltU, st, _ =>
                  andThen ltU (parseSome rec.acc (transitive (stepLte ltU) (transitive (stepLte lt) le)) st (\_, s => parseName env s)) $ \ltNs, st, ns =>
                  pure (DOk ltNs st (forget ns)))) $ \lt, st, nusing =>
    andThen lt (optMaybe st (parseWhereBlock col env rec (transitive (stepLte lt) le))) $ \lt, st, body =>
    andCheck (checkAtEnd indents env st) $ \st =>
    pure (DOk lt st (PImplementation vis opts Single impls cons nm params iname nusing body))


parseRecordDeclBody : String -> WithDefault Visibility Private -> Maybe TotalReq -> IndentInfo ->
                      PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                      PState rem -> IO (PRes True rem PDeclNoFC)
parseRecordDeclBody doc vis mbtot indents env rec le st = do
  col <- tapeStartColIO env.tape (dsPos st)
  andThen StepSame (expectKw KwRecord env st) $ \lt, st, _ =>
    andThen lt (mustWorkIO (parseDataTypeName env st)) $ \lt, st, nm =>
    andThen lt (parseMany rec.acc (transitive (stepLte lt) le) st (\leStep, s =>
                  andCheck (checkContinue indents env s) $ \s =>
                  parseRecordParam indents env rec (transitive leStep (transitive (stepLte lt) le)) s)) $ \lt, st, params =>
    andThen lt (alt0 {c1 = False} {c2 = True} st
                  (\st =>
                    andCheck (checkAtEndIndent indents env st) $ \st =>
                    pure (DOk StepSame st (MkPRecordLater nm params)))
                  (\st =>
                    andThen StepSame (mustWorkIO (expectKw KwWhere env st)) $ \ltW, st, _ =>
                    andThen ltW (parseDataOpts env rec.acc (transitive (stepLte ltW) (transitive (stepLte lt) le)) st) $ \ltO, st, opts =>
                    andThen ltO (parseBlockWithOptHeaderAfter col env rec.acc (transitive (stepLte ltO) (transitive (stepLte lt) le)) st
                                  (\idt, leStep, st =>
                                    andThen StepSame (parseRecordConstructor env rec.acc (transitive leStep (transitive (stepLte ltO) (transitive (stepLte lt) le))) st) $ \ltR, st, rc =>
                                    andCheck (checkAtEnd idt env st) $ \st =>
                                    pure (DOk ltR st rc))
                                  (\idt, leStep, s => parseFieldDecl idt env rec (transitive leStep (transitive (stepLte ltO) (transitive (stepLte lt) le))) s)) $ \ltF, st, (dc, flds) =>
                    pure (DOk ltF st (MkPRecord nm params opts dc flds)))) $ \lt, st, decl =>
    pure (DOk lt st (PRecord doc vis mbtot decl))


parseNamespaceDeclBody : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                         PState rem -> IO (PRes True rem PDeclNoFC)
parseNamespaceDeclBody indents env rec le st = do
  col <- tapeStartColIO env.tape (dsPos st)
  andThen StepSame (expectKw KwNamespace env st) $ \lt, st, _ =>
    andThen lt (mustWorkIO (parseNamespaceId env st)) $ \lt, st, ns =>
    andThen lt (declBlock col env rec (transitive (stepLt lt) le) st) $ \lt, st, ds =>
    pure (DOk lt st (PNamespace ns ds))


parseFailDecls : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                 PState rem -> IO (PRes True rem PDeclNoFC)
parseFailDecls indents env rec le st = do
  col <- tapeStartColIO env.tape (dsPos st)
  andThen StepSame (expectKw KwFailing env st) $ \lt, st, _ =>
    andThen lt (optMaybe st (\s => alt s (parseSimpleMultiStr env) (parseSimpleStr env))) $ \lt, st, msg =>
    andThen lt (someDecls col env rec (transitive (stepLt lt) le) st) $ \lt, st, ds =>
    pure (DOk lt st (PFail msg ds))


parseMutualDecls : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                   PState rem -> IO (PRes True rem PDeclNoFC)
parseMutualDecls indents env rec le st = do
  col <- tapeStartColIO env.tape (dsPos st)
  andThen StepSame (expectKw KwMutual env st) $ \lt, st, _ =>
    andThen lt (someDecls col env rec (transitive (stepLt lt) le) st) $ \lt, st, ds =>
    pure (DOk lt st (PMutual ds))


parseUsingDecls : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                  PState rem -> IO (PRes True rem PDeclNoFC)
parseUsingDecls indents env rec le st = do
  col <- tapeStartColIO env.tape (dsPos st)
  andThen StepSame (expectKw KwUsing env st) $ \lt, st, _ =>
    andThen lt (expectSym SymParen env st) $ \lt, st, _ =>
    andThen lt (parseSepBy rec.acc (transitive (stepLte lt) le) st (expectSym SymComma env) (\leStep, st =>
                  andThen StepSame (optMaybe st (\st =>
                                      andThen StepSame (parseUserName env st) $ \lt, st, nm =>
                                      andThen lt (expectSym SymColon env st) $ \lt, st, _ =>
                                      pure (DOk lt st nm))) $ \ltN, st, mnm =>
                  andThen ltN (parseTypeExpr pdef indents env rec (transitive (stepLte ltN) (transitive leStep (transitive (stepLte lt) le))) st) $ \ltT, st, ty =>
                  pure (DOk ltT st (mnm, ty)))) $ \lt, st, us =>
    andThen lt (expectSym SymParenClose env st) $ \lt, st, _ =>
    andThen lt (someDecls col env rec (transitive (stepLt lt) le) st) $ \lt, st, ds =>
    pure (DOk lt st (PUsing us ds))


parseParamDecls : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                  PState rem -> IO (PRes True rem PDeclNoFC)
parseParamDecls indents env rec le st = do
  col <- tapeStartColIO env.tape (dsPos st)
  andThen StepSame (expectKw KwParameters env st) $ \lt, st, _ =>
    andThen lt (alt st
                 (\s => mapRes Right (parseSome rec.acc (transitive (stepLte lt) le) s
                                        (\leStep, s' => parseTypedArg indents env rec (transitive leStep (transitive (stepLte lt) le)) s')))
                 (\s => withWarn OldParameterSyntax env s (\s' =>
                          mapRes Left (parens env s' (\ltP, s =>
                            parseSepBy1 rec.acc (transitive (lteSuccLeft ltP) (transitive (stepLte lt) le)) s (expectSym SymComma env)
                              (\leStep, s' => parsePlainBinder indents env rec (transitive leStep (transitive (lteSuccLeft ltP) (transitive (stepLte lt) le))) s')))))) $ \lt, st, args =>
    andThen lt (someDecls col env rec (transitive (stepLt lt) le) st) $ \lt, st, ds =>
    pure (DOk lt st (PParameters args ds))


parseTransformDecl : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                     PState rem -> IO (PRes True rem PDeclNoFC)
parseTransformDecl indents env rec le st =
  andThen StepSame (parsePragma KwTransform env st) $ \lt, st, _ =>
  andThen lt (parseSimpleStr env st) $ \lt, st, nm =>
  andThen lt (parseExpr plhs indents env rec (transitive (stepLte lt) le) st) $ \lt, st, lhs =>
  andThen lt (expectSym SymEquals env st) $ \lt, st, _ =>
  andThen lt (parseExpr pnowith indents env rec (transitive (stepLte lt) le) st) $ \lt, st, rhs =>
  pure (DOk lt st (PTransform nm lhs rhs))


parseLocalClaimBody : String -> Visibility -> List PFnOpt -> IndentInfo ->
                      PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                      PState rem -> IO (PRes True rem PDeclNoFC)
parseLocalClaimBody doc vis opts indents env rec le st =
  andThen StepSame (parseMultiplicity env st) $ \lt, st, rig =>
  andThen lt (parseTyDecls (parseName env) doc indents env rec (transitive (stepLte lt) le) st) $ \lt, st, cls =>
  pure (DOk lt st (PClaim (MkPClaim rig vis opts cls)))

-- --------------------------------------------------------------------------
-- Prefix-factored, O(1)-dispatched top-level declaration parser
-- --------------------------------------------------------------------------


parsePrefixedDecl : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                    PState rem -> IO (PRes True rem PDecl)
parsePrefixedDecl indents env rec le st =
  let start = dsPos st in
  andThen StepSame (parseOptDocumentation env rec.acc le st) $ \lt, st, doc => do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_KW_NAMESPACE then
    declared start lt (parseNamespaceDeclBody indents env rec (transitive (stepLte lt) le) st)
    else
      andThen lt (parseMany rec.acc (transitive (stepLte lt) le) st
                   (\leStep, s => parseVisOpt env rec (transitive leStep (transitive (stepLte lt) le)) s)) $ \lt, st, visOpts => do
      t <- tapeTagIO env.tape (dsPos st)
      if t == TOK_KW_DATA then
        case extractDataVisOpt visOpts of
          Just (vis, mbTot) =>
            declared start lt (mapRes (PData doc vis mbTot) (parseDataDeclBody indents env rec (transitive (stepLte lt) le) st))
          Nothing => fatalMsg "Couldn't parse declaration" env st
        else if t == TOK_KW_RECORD then
          case extractDataVisOpt visOpts of
            Just (vis, mbTot) =>
              declared start lt (parseRecordDeclBody doc vis mbTot indents env rec (transitive (stepLte lt) le) st)
            Nothing => fatalMsg "Couldn't parse declaration" env st
        else if t == TOK_KW_INTERFACE then
          case onlyVisibility visOpts of
            Just vis => declared start lt (parseIfaceDeclBody doc vis indents env rec (transitive (stepLte lt) le) st)
            Nothing => fatalMsg "Couldn't parse declaration" env st
        else if t == TOK_KW_INFIXL || t == TOK_KW_INFIXR || t == TOK_KW_INFIX || t == TOK_KW_PREFIX
             || t == TOK_KW_AUTOBIND || t == TOK_KW_TYPEBIND then
          -- Fixity decl: no doc allowed, at most one visibility modifier; FC starts at `fix`!
          case (doc, onlyVisibility visOpts) of
            ("", Just vis) =>
              andThen lt (parseOpBindingKw env st) $ \lt, st, bind =>
              andThen lt (parseFixDeclBody vis bind env rec.acc (transitive (stepLte lt) le) st) $ \lt, st, d =>
              pure (DOk lt st d)
            _ => fatalMsg "Couldn't parse declaration" env st
        else
          -- Claim or implementation
          case getVisibilityFrom Nothing visOpts of
            Left msg => fatalMsg msg env st
            Right vis =>
              let opts = extractOpts visOpts in
              if t == TOK_KW_IMPLEMENTATION then
                declared start lt (parseImplDeclBody vis opts indents env rec (transitive (stepLte lt) le) st)
                else
                  declared start lt $
                    alt st
                      (parseLocalClaimBody doc vis opts indents env rec (transitive (stepLte lt) le))
                      (\s => alt s
                               (parseImplDeclBody vis opts indents env rec (transitive (stepLte lt) le))
                               (fatalMsg "Couldn't parse declaration" env))
  where
    -- The declaration after the prefix `seen`, which its location covers
    declared : Int -> {0 mid : Nat} -> (0 seen : Step False mid rem) -> IO (PRes True mid PDeclNoFC) -> IO (PRes True rem PDecl)
    declared start seen act =
      andThen seen act $ \lt, st, d => do
      fc <- spanFCIO env start (dsPos st)
      pure (DOk lt st (MkFCVal fc d))

    onlyVisibility : {0 d : Visibility} -> List VisOptItem -> Maybe (WithDefault Visibility d)
    onlyVisibility []          = Just defaulted
    onlyVisibility [VisItem v] = Just (specified v)
    onlyVisibility _           = Nothing

------------------------------------------------------------------------------
-- Top-level module entry points
------------------------------------------------------------------------------

-- Zero-alloc lookahead on an unprefixed declaration starting at `pos`:
-- returns `True` if a depth-0 `=`, `with`, or `impossible` appears before `where`
-- or end-of-block. Such a declaration cannot be an `implementation` header, so
-- skipping `parseImplDeclBody` avoids parsing every function clause LHS twice!
hasClauseMarkerBeforeWhere : IndentInfo -> PRead -> Int -> IO Bool
hasClauseMarkerBeforeWhere indents env pos = go (cast (env.tape.count - (pos + 1))) (pos + 1) 0
  where
    -- Contiguous open range covers `.(` `.[|` `@{` `[|` `(` `{` `[<` `[>` `[` `` `(` `` `` `{` `` `` `[` ``
    isGroupOpen : TokTag -> Bool
    isGroupOpen t = (t >= TOK_SYM_DOT_PAREN && t <= TOK_SYM_QUOTE_BRACKET) || t == TOK_INTERP_BEGIN

    -- Contiguous close range covers `)` `|]` `}` `]`
    isGroupClose : TokTag -> Bool
    isGroupClose t = (t >= TOK_SYM_PAREN_CLOSE && t <= TOK_SYM_BRACKET_CLOSE) || t == TOK_INTERP_END

    go : (left : Nat) -> (pos, depth : Int) -> IO Bool
    go Z _ _ = pure False
    go (S left) i depth = do
      t <- tapeTagIO env.tape i
      if t == TOK_END_INPUT then pure False
        else if depth == 0 then
          if t == TOK_KW_WHERE then pure False
            else do
              atEnd <- isAtEnd indents env i
              if atEnd then pure False
                else if t == TOK_SYM_EQUALS || t == TOK_KW_WITH || t == TOK_KW_IMPOSSIBLE then pure True
                else if isGroupOpen t then go left (i + 1) 1
                else go left (i + 1) 0
        else if isGroupOpen t then go left (i + 1) (depth + 1)
        else if isGroupClose t then go left (i + 1) (depth - 1)
        else go left (i + 1) depth

export
parseTopDecl : IndentInfo -> PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
               PState rem -> IO (PRes True rem PDecl)
parseTopDecl indents env rec le st = do
  let sPos = dsPos st
  t <- tapeTagIO env.tape sPos
  -- 1. Reserved identifier start check (`String : Type` -> fatal)
  if t == TOK_IDENT then do
      ax <- tapeAuxIO env.tape sPos
      if isReservedName (tapeIdent env ax) then do
          loc <- tapeBoundsIO env.tape sPos
          fatalLocMsg loc "Cannot begin a declaration with a reserved identifier" env st
        else parseUnprefixedDecl t
    -- 2. Direct keyword declarations (zero doc/vis/opts prefix!)
    else if t == TOK_KW_DATA then
      declared (mapRes (PData "" defaulted Nothing) (parseDataDeclBody indents env rec le st))
    else if t == TOK_KW_RECORD then declared (parseRecordDeclBody "" defaulted Nothing indents env rec le st)
    else if t == TOK_KW_INTERFACE then declared (parseIfaceDeclBody "" defaulted indents env rec le st)
    else if t == TOK_KW_NAMESPACE then declared (parseNamespaceDeclBody indents env rec le st)
    else if t == TOK_KW_FAILING then declared (parseFailDecls indents env rec le st)
    else if t == TOK_KW_MUTUAL then declared (parseMutualDecls indents env rec le st)
    else if t == TOK_KW_PARAMETERS then declared (parseParamDecls indents env rec le st)
    else if t == TOK_KW_USING then declared (parseUsingDecls indents env rec le st)
    else if t == TOK_KW_IMPLEMENTATION then declared (parseImplDeclBody Private [] indents env rec le st)
    else if t == TOK_KW_INFIXL || t == TOK_KW_INFIXR || t == TOK_KW_INFIX || t == TOK_KW_PREFIX then
      parseFixDeclBody defaulted NotBinding env rec.acc le st
    else if t == TOK_KW_AUTOBIND || t == TOK_KW_TYPEBIND then
      andThen StepSame (parseOpBindingKw env st) $ \lt, st, bind =>
      andThen lt (parseFixDeclBody defaulted bind env rec.acc (transitive (stepLte lt) le) st) $ \lt, st, d =>
      pure (DOk lt st d)
    else if t == TOK_CG_DIRECTIVE then declared (mapRes (const (PDirective CGAction)) (parseCGDirective env st))
    else if t == TOK_KW_IMPORT then do
        loc <- tapeBoundsIO env.tape sPos
        fatalLocMsg loc "Imports must go before any declarations or directives" env st
    else if t == TOK_PRAGMA then do
        ax <- tapeAuxIO env.tape sPos
        let pt = cast {to = Int} ax
        if pt == pragmaTag KwBuiltin then declared (parseBuiltinDecl env st)
          else if pt == pragmaTag KwTransform then declared (parseTransformDecl indents env rec le st)
          else if isFnDirectOptPragma pt then parsePrefixedDecl indents env rec le st
          else declared (mapRes PDirective (parseDirective indents env rec le st))
    -- 3. Prefixed declarations (`doc` and/or visibility/totality/fnDirectOpt)
    else if t == TOK_DOC_COMMENT then parsePrefixedDecl indents env rec le st
    else do
      visStart <- isVisOptStart env sPos
      if visStart then parsePrefixedDecl indents env rec le st
        -- 4. Any other keyword is invalid at declaration start
        else if isKeywordTag t then
          case keywordAt (t - tokKwBase) of
            Just kw => do
              loc <- tapeBoundsIO env.tape sPos
              fatalLocMsg loc "Keyword '\{keywordText kw}' is not a valid start to a declaration" env st
            Nothing => fatalMsg "Couldn't parse declaration" env st
        -- 5. Unprefixed claim (`foo : T`), unnamed/named impl (`Show Foo where`), or definition (`foo x = y`)
        else parseUnprefixedDecl t
  where
    declared : IO (PRes True rem PDeclNoFC) -> IO (PRes True rem PDecl)
    declared = located env st MkFCVal

    parseDefOrFail : PState rem -> IO (PRes True rem PDecl)
    parseDefOrFail st =
      alt st
        (\s => located env s (\fc, cl => MkFCVal fc (PDef (singleton cl))) (parseClause 0 Nothing indents env rec le s))
        (fatalMsg "Couldn't parse declaration" env)

    parseImplOrDef : PState rem -> IO (PRes True rem PDecl)
    parseImplOrDef st =
      alt st
        (\s => located env s MkFCVal (parseImplDeclBody Private [] indents env rec le s))
        parseDefOrFail

    parseUnprefixedDecl : TokTag -> IO (PRes True rem PDecl)
    parseUnprefixedDecl t = do
      t1 <- tapeTagIO env.tape (dsPos st + 1)
      if t == TOK_IDENT && t1 /= TOK_SYM_COLON && t1 /= TOK_SYM_COMMA && t1 /= TOK_SYM_DOT_PAREN then do
          hasMarker <- hasClauseMarkerBeforeWhere indents env (dsPos st)
          if hasMarker then parseDefOrFail st else parseImplOrDef st
        else alt st
               (\s => located env s MkFCVal (parseLocalClaimBody "" Private [] indents env rec le s))
               parseImplOrDef
