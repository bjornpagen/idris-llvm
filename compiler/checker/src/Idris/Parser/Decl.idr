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

declBlock : Int -> LtRule False (List PDecl)
declBlock col = gMap collectDefs (gBlockAfter col gDecl)

someDecls : Int -> LtRule True (List PDecl)
someDecls col = gMap (\ds => collectDefs (forget ds)) (gNonEmptyBlockAfter col gDecl)

parseWhereBlock : Int -> LeRule True (List PDecl)
parseWhereBlock col = P.do
  gKw KwWhere
  declBlock col

parseBasicMultiBinder : IndentInfo -> LeRule True BasicMultiBinder
parseBasicMultiBinder indents = P.do
  rig <- gLift parseMultiplicity
  nms <- gSepBy1 SymComma (gWithFC (gLift parseUserName))
  gSym SymColon
  ty <- gLe (parseTypeExpr pdef indents)
  P.pure (MkBasicMultiBinder rig nms ty)

parseTyDecls : AnyRule True Name -> String -> IndentInfo -> LeRule True PTypeDecl
parseTyDecls declName predoc indents = P.do
  start <- gPos
  docns <- gSepBy1 SymComma $ P.do
    d <- gAcc parseOptDocumentation
    nm <- gWithFC declName
    P.pure (d, nm)
  b <- gWithBounds (gSym SymColon)
  ty <- gMustWorkBecause b.bounds "Expected a type declaration" (gLe (parseTypeExpr pdef indents))
  gCheck (checkAtEnd indents)
  fc <- gSpanFC start
  P.pure (MkFCVal fc (MkPTy docns predoc ty))

parseWithProblem : IndentInfo -> LeRule True PWithProblem
parseWithProblem indents = P.do
  rig <- gLift parseMultiplicity
  start <- gMustWork (gWithBounds (gSym SymParen))
  wval <- parseBracketedExpr start indents
  prf <- gOptMaybe $ P.do
    gKw KwProof
    prig <- gLift parseMultiplicity
    pnm <- gLift parseUserName
    P.pure (prig, pnm)
  P.pure (MkPWithProblem rig wval prf)

parseRHS : (withArgs : Nat) -> (start : Int) -> IndentInfo ->
           (PTerm, List (FC, PTerm)) -> LeRule True PClause
parseRHS withArgs start indents lhs = P.do
  t <- gPeekTag
  col <- gStartCol start
  if t == TOK_SYM_EQUALS then
    gMustWork $ P.do
      gStep
      gCheck (checkContinue indents)
      rhs <- gLe (parseTypeExpr pdef indents)
      ws <- gOpt [] (gLe (parseWhereBlock col))
      gCheck (\env, st => Prelude.do
        result <- checkAtEnd indents env st
        case result of
          DCErr st' _ _ => Prelude.do
            loc <- tapeBoundsIO env.tape (dsPos st')
            Prelude.pure (DCErr st' Fatal (MkPError (ExpMsg "Not the end of a block entry, check indentation") loc ::: []))
          DCOk st' => Prelude.pure (DCOk st'))
      fc <- gSpanFC start
      P.pure (MkPatClause fc (applyWithArgs lhs) rhs ws)
    else if t == TOK_KW_WITH then P.do
      gStep
      flags <- gAcc parseWithFlags
      wps <- gSepBy1 SymBar (gLe (parseWithProblem indents))
      ws <- gMustWork (gNonEmptyBlockAfter col (\ind => gClause (S (length wps.tail) + withArgs) (Just lhs) ind))
      fc <- gSpanFC start
      P.pure (MkWithClause fc (applyWithArgs lhs) wps flags (forget ws))
    else if t == TOK_KW_IMPOSSIBLE then P.do
      gStep
      gCheck (checkAtEnd indents)
      fc <- gSpanFC start
      P.pure (MkImpossible fc (applyWithArgs lhs))
    else gFailExp (ExpSym SymEquals)

export
parseClause : (withArgs : Nat) -> IMaybe (isSucc withArgs) (PTerm, List (FC, PTerm)) ->
              IndentInfo -> LeRule True PClause
parseClause withArgs mlhs indents = P.do
  start <- gPos
  lhsws <- gMap (ownLHS mlhs) (gLe (parseOpExpr plhs indents))
  extra <- gMany $ P.do
    gSym SymBar
    tm <- gWithFC (gLe (parseExpr plhs indents))
    P.pure (tm.fc, tm.val)
  let lhs = mapSnd (++ extra) lhsws
      given = length (snd lhs)
  if withArgs /= given then
    gFatal ("Wrong number of 'with' arguments: expected " ++ show withArgs ++ " but got " ++ show given)
    else gLe (parseRHS withArgs start indents lhs)
  where
    ownLHS : {w : Nat} -> IMaybe (isSucc w) (PTerm, List (FC, PTerm)) -> PTerm -> (PTerm, List (FC, PTerm))
    ownLHS {w = S _} (Just parent) (PImplicit fc) = relocateLHS (virtualiseFC fc) parent
    ownLHS _ e = (e, [])

-- --------------------------------------------------------------------------
-- Data, record, interface, implementation, parameter, directive declarations
-- --------------------------------------------------------------------------

parseSimpleCon : PTerm -> IndentInfo -> LeRule True PTypeDecl
parseSimpleCon ret indents = P.do
  start <- gPos
  cdoc <- gAcc parseOptDocumentation
  cname <- gWithFC (gLift parseDataConName)
  params <- gMany (gWithFC (gLe (parseArgExpr plhs indents)))
  case mkDataConType ret params of
    Nothing => gFatal "Named arguments not allowed in ADT constructors"
    Just conType => P.do
      gCheck (checkAtEnd indents)
      fc <- gSpanFC start
      P.pure (MkFCVal fc (MkPTy (singleton ("", cname)) cdoc conType))

parseDataDeclBody : IndentInfo -> LeRule True PDataDecl
parseDataDeclBody indents = P.do
  start <- gPos
  gKw KwData
  nm <- gMustWork (gWithFC (gLift parseDataTypeName))
  gAlt0 (parseSimpleData start nm) (parseGadtData start nm.val)
  where
    parseSimpleData : Int -> WithFC Name -> LtRule True PDataDecl
    parseSimpleData start tyName = P.do
      params <- gMany (gWithBounds (gLift parseName))
      gSym SymEquals
      tyfc <- gSpanFC start
      orig <- gOrigin
      let args = map (\x => PRef (boundToFC orig x) x.val) params
          conRetTy = papply tyfc (PRef tyName.fc tyName.val) args
      cons <- gMustWork (gSepBy1 SymBar (gLe (parseSimpleCon conRetTy indents)))
      fc <- gSpanFC start
      P.pure (MkPData fc tyName.val (Just (mkTyConType orig tyfc params)) [] (forget cons))

    parseDataBody : (start, headEnd : Int) -> Name -> Maybe PTerm -> LtRule False PDataDecl
    parseDataBody start headEnd tyname mty =
      gAlt0
        (case mty of
          Nothing => gFail "Telescope is not optional in forward declaration"
          Just ty => P.do
            gCheck (checkAtEndIndent indents)
            fc <- gPeek (\env, _ => spanFCIO env start headEnd)
            P.pure (MkPLater fc tyname ty))
        (P.do
          gMustWork (gKw KwWhere)
          opts <- gAcc parseDataOpts
          mincol <- gStartCol start
          cs <- gBlockAfter mincol (\ind => gLe (parseTyDecls (gMustWork (gLift parseDataConName)) "" ind))
          fc <- gSpanFC start
          P.pure (MkPData fc tyname mty opts cs))

    parseGadtData : Int -> Name -> LtRule False PDataDecl
    parseGadtData start tyName = P.do
      headEnd <- gPos
      mty <- gOptMaybe $ P.do
        gSym SymColon
        gCommit
        gLe (parseTypeExpr pdef indents)
      parseDataBody start headEnd tyName mty

nameDirective : KwPragma -> Maybe (Name -> Directive)
nameDirective KwIntegerLit     = Just PrimInteger
nameDirective KwStringLit      = Just PrimString
nameDirective KwCharLit        = Just PrimChar
nameDirective KwDoubleLit      = Just PrimDouble
nameDirective KwTTImpLit       = Just PrimTTImp
nameDirective KwNameLit        = Just PrimName
nameDirective KwDeclsLit       = Just PrimDecls
nameDirective KwAllowOverloads = Just Overloadable
nameDirective KwUnhide         = Just Unhide
nameDirective _                = Nothing

boolDirective : KwPragma -> Maybe (Bool -> Directive)
boolDirective KwAutoLazy                = Just LazyOn
boolDirective KwUnboundImplicits        = Just UnboundImplicits
boolDirective KwPrefixRecordProjections = Just PrefixRecordProjections
boolDirective _                         = Nothing

parseDirective : IndentInfo -> LeRule True Directive
parseDirective indents = P.do
  mk <- gPragmaHere
  case mk of
    Just KwHide => dir1 KwHide (gAlt (gLift parseFixityNS) (gMap HideName (gLift parseName))) Hide
    Just KwLogging => dir1 KwLogging (gLift parseLogLevel) Logging
    Just KwNfMetavarThreshold => dir1 KwNfMetavarThreshold (gLift parseIntLit) (\n => NFMetavarThreshold (fromInteger n))
    Just KwLanguage => dir1 KwLanguage (gMustWork (gLift parseExtension)) Extension
    Just KwDefault => dir1 KwDefault (gLift parseTotalityOpt) DefaultTotality
    Just KwPair => P.do
      gPragma KwPair
      ty <- gLift parseName
      f <- gLift parseName
      sc <- gLift parseName
      gCheck (checkAtEnd indents)
      P.pure (PairNames ty f sc)
    Just KwRewrite => P.do
      gPragma KwRewrite
      eq <- gLift parseName
      rw <- gLift parseName
      gCheck (checkAtEnd indents)
      P.pure (RewriteName eq rw)
    Just KwName => P.do
      gPragma KwName
      nm <- gLift parseName
      ns <- gSepBy1 SymComma (gLift parseUserName)
      gCheck (checkAtEnd indents)
      P.pure (Names nm (forget (map nameRoot ns)))
    Just kw => case nameDirective kw of
      Just f => dir1 kw (gLift parseName) f
      Nothing => case boolDirective kw of
        Just f => dir1 kw (gLift parseOnOff) f
        Nothing => gFailExp (ExpPragma KwHide)
    Nothing => gFailExp (ExpPragma KwHide)
  where
    dir1 : KwPragma -> AnyRule True a -> (a -> Directive) -> AnyRule True Directive
    dir1 kw p mk = P.do
      gPragma kw
      v <- p
      gCheck (checkAtEnd indents)
      P.pure (mk v)

parseConstraints : IndentInfo -> LeRule False (List (Maybe Name, PTerm))
parseConstraints indents =
  gMany $ gAlt
    (P.do
      tm <- gLe (parseAppExpr pdef indents)
      gSym SymFatArrow
      P.pure (Nothing, tm))
    (P.do
      res <- gParens $ P.do
        nm <- gLift parseName
        gSym SymColon
        ty <- gLe (parseTypeExpr pdef indents)
        P.pure (Just nm, ty)
      gSym SymFatArrow
      P.pure res)

parseImplBinds : IndentInfo -> (namedImpl : Bool) -> LeRule False (List (WithFCRigName (PiBindData PTerm)))
parseImplBinds indents namedImpl = gMap concat (gMany parseBinds)
  where
    isDefImp : PiInfo a -> Bool
    isDefImp (DefImplicit _) = True
    isDefImp _               = False

    parseBinds : LeRule True (List (WithFCRigName (PiBindData PTerm)))
    parseBinds = P.do
      gSym SymBrace
      piInfo <- gWithBounds0 (gOpt Implicit (parseDefImplicitField indents))
      if not namedImpl && isDefImp piInfo.val then
        gFatalLoc piInfo.bounds "Default implicits are allowed only for named implementations"
       else P.do
        (rig, nms, ty) <- parsePiBindListName indents
        gCommitSym SymBraceClose
        gCommitSym SymArrow
        P.pure (map (\nm => MkWithFCRigName (virtualiseFC nm.fc) rig nm (MkPiBindData piInfo.val ty)) (forget nms))

parseFieldDecl : IndentInfo -> LeRule True PField
parseFieldDecl indents = P.do
  doc <- gAcc parseOptDocumentation
  t <- gPeekTag
  fs <- if t == TOK_SYM_BRACE then bracedWithInfo True indents (\pi => gLe (parseFieldBody doc pi))
          else parseFieldBody doc Explicit
  gCheck (checkAtEnd indents)
  P.pure fs
  where
    parseFieldName : AnyRule True Name
    parseFieldName = P.do
      t <- gPeekTag
      if t == TOK_SYM_UNDERSCORE then P.do
          b <- gPeekBounds
          gFatalLoc b "Fields have to be named"
        else gLift parseName

    parseFieldBody : String -> PiInfo PTerm -> LeRule True PField
    parseFieldBody doc pi = P.do
      start <- gPos
      rig <- gLift parseMultiplicity
      nms <- gSepBy1 SymComma (gWithFC parseFieldName)
      gSym SymColon
      ty <- gLe (parseTypeExpr pdef indents)
      fc <- gSpanFC start
      P.pure (MkWithFCDocRigNames fc doc rig (forget nms) (MkPiBindData pi ty))

parseTypedArg : IndentInfo -> LeRule True PBinder
parseTypedArg indents = P.do
  t <- gPeekTag
  if t == TOK_SYM_PAREN then gMap (binder Explicit) (gParens (parsePiBindListName indents))
    else if t == TOK_SYM_BRACE then bracedWithInfo True indents (\info => gMap (binder info) (parsePiBindListName indents))
    else gFailExp (ExpSym SymParen)
  where
    binder : PiInfo PTerm -> (RigCount, List1 (WithFC Name), PTerm) -> PBinder
    binder info (rig, nms, ty) = MkPBinder info (MkBasicMultiBinder rig nms ty)

parseRecordParam : IndentInfo -> LeRule True PBinder
parseRecordParam indents = P.do
  t <- gPeekTag
  if t == TOK_SYM_PAREN || t == TOK_SYM_BRACE then parseTypedArg indents
    else gMap (\nm => MkFullBinder Explicit top nm (PInfer nm.fc)) (gWithFC (gLift parseUserName))

parseIfaceDeclBody : String -> WithDefault Visibility Private -> IndentInfo -> LeRule True PDeclNoFC
parseIfaceDeclBody doc vis indents = P.do
  pos <- gPos
  col <- gStartCol pos
  gKw KwInterface
  cons <- gLe (parseConstraints indents)
  nm <- gLift parseName
  params <- gMany parseIfaceParam
  det <- gOptMaybe $ P.do
    b <- gWithBounds (gSym SymBar)
    gMustWorkBecause b.bounds "Expected list of determining parameters" (gSepBy1 SymComma (gLift parseName))
  gKw KwWhere
  dc <- gOptMaybe (gAcc parseRecordConstructor)
  body <- declBlock col
  P.pure (PInterface vis cons nm doc params det dc body)
  where
    parseIfaceParam : LtRule True BasicMultiBinder
    parseIfaceParam =
      gAlt (gParens (gLe (parseBasicMultiBinder indents)))
           (gMap (\nm => MkBasicMultiBinder erased (singleton nm) (PInfer nm.fc)) (gWithFC (gLift parseName)))

parseImplDeclBody : Visibility -> List PFnOpt -> IndentInfo -> LeRule True PDeclNoFC
parseImplDeclBody vis opts indents = P.do
  pos <- gPos
  col <- gStartCol pos
  gOpt () (gKw KwImplementation)
  iname <- gOptMaybe (gBrackets (gLift parseName))
  impls <- gLe (parseImplBinds indents (isJust iname))
  cons <- gLe (parseConstraints indents)
  nm <- gLift parseName
  params <- gMany $ P.do
    gCheck (checkContinue indents)
    gLe (parseSimpleExpr indents)
  nusing <- gOpt [] $ P.do
    gKw KwUsing
    gMap forget (gSome (gLift parseName))
  body <- gOptMaybe (gLe (parseWhereBlock col))
  gCheck (checkAtEnd indents)
  P.pure (PImplementation vis opts Single impls cons nm params iname nusing body)

parseRecordDeclBody : String -> WithDefault Visibility Private -> Maybe TotalReq -> IndentInfo -> LeRule True PDeclNoFC
parseRecordDeclBody doc vis mbtot indents = P.do
  pos <- gPos
  col <- gStartCol pos
  gKw KwRecord
  nm <- gMustWork (gLift parseDataTypeName)
  params <- gMany $ P.do
    gCheck (checkContinue indents)
    gLe (parseRecordParam indents)
  decl <- gAlt0
    (P.do
      gCheck (checkAtEndIndent indents)
      P.pure (MkPRecordLater nm params))
    (P.do
      gMustWork (gKw KwWhere)
      opts <- gAcc parseDataOpts
      (dc, flds) <- gBlockOptHeaderAfter col
        (\idt => P.do
          rc <- gAcc parseRecordConstructor
          gCheck (checkAtEnd idt)
          P.pure rc)
        (\idt => gLe (parseFieldDecl idt))
      P.pure (MkPRecord nm params opts dc flds))
  P.pure (PRecord doc vis mbtot decl)

parseNamespaceDeclBody : IndentInfo -> LeRule True PDeclNoFC
parseNamespaceDeclBody indents = P.do
  pos <- gPos
  col <- gStartCol pos
  gKw KwNamespace
  ns <- gMustWork (gLift parseNamespaceId)
  ds <- declBlock col
  P.pure (PNamespace ns ds)

parseFailDecls : IndentInfo -> LeRule True PDecl
parseFailDecls indents = P.do
  start <- gPos
  col <- gStartCol start
  gStep
  msg <- gOptMaybe (gAlt (gLift parseSimpleMultiStr) (gLift parseSimpleStr))
  ds <- someDecls col
  fc <- gSpanFC start
  gPushFailFC fc
  P.pure (MkFCVal fc (PFail msg ds))

parseMutualDecls : IndentInfo -> LeRule True PDeclNoFC
parseMutualDecls indents = P.do
  pos <- gPos
  col <- gStartCol pos
  gKw KwMutual
  gMap PMutual (someDecls col)

parseUsingDecls : IndentInfo -> LeRule True PDeclNoFC
parseUsingDecls indents = P.do
  pos <- gPos
  col <- gStartCol pos
  gKw KwUsing
  us <- gParens $ gSepBy SymComma $ P.do
    mnm <- gOptMaybe $ P.do
      nm <- gLift parseUserName
      gSym SymColon
      P.pure nm
    ty <- gLe (parseTypeExpr pdef indents)
    P.pure (mnm, ty)
  ds <- someDecls col
  P.pure (PUsing us ds)

parseParamDecls : IndentInfo -> LeRule True PDeclNoFC
parseParamDecls indents = P.do
  pos <- gPos
  col <- gStartCol pos
  gKw KwParameters
  args <- gAlt
    (gMap Right (gSome (gLe (parseTypedArg indents))))
    (gWarn OldParameterSyntax $ gMap Left $ gParens $ gSepBy1 SymComma $ P.do
      nm <- gWithFC (gLift parseUserName)
      gSym SymColon
      ty <- gLe (parseTypeExpr pdef indents)
      P.pure (MkWithName nm ty))
  ds <- someDecls col
  P.pure (PParameters args ds)

parseTransformDecl : IndentInfo -> LeRule True PDeclNoFC
parseTransformDecl indents = P.do
  gPragma KwTransform
  nm <- gLift parseSimpleStr
  lhs <- gLe (parseExpr plhs indents)
  gSym SymEquals
  rhs <- gLe (parseExpr pnowith indents)
  P.pure (PTransform nm lhs rhs)

parseLocalClaimBody : String -> Visibility -> List PFnOpt -> IndentInfo -> LeRule True PDeclNoFC
parseLocalClaimBody doc vis opts indents = P.do
  rig <- gLift parseMultiplicity
  cls <- gLe (parseTyDecls (gLift parseName) doc indents)
  P.pure (PClaim (MkPClaim rig vis opts cls))

-- --------------------------------------------------------------------------
-- Unified declaration parser (`parseDeclAfterPrefix` + O(1) dispatch)
-- --------------------------------------------------------------------------

-- Zero-alloc lookahead: `True` if a depth-0 `=`, `with`, or `impossible`
-- appears before `where` or end-of-block (rules out `implementation` headers).
hasClauseMarkerBeforeWhere : IndentInfo -> PRead -> Int -> IO Bool
hasClauseMarkerBeforeWhere indents env pos = go (cast (env.tape.count - (pos + 1))) (pos + 1) 0
  where
    isGroupOpen : TokTag -> Bool
    isGroupOpen t = (t >= TOK_SYM_DOT_PAREN && t <= TOK_SYM_QUOTE_BRACKET) || t == TOK_INTERP_BEGIN

    isGroupClose : TokTag -> Bool
    isGroupClose t = (t >= TOK_SYM_PAREN_CLOSE && t <= TOK_SYM_BRACKET_CLOSE) || t == TOK_INTERP_END

    go : (left : Nat) -> (pos, depth : Int) -> IO Bool
    go Z _ _ = Prelude.pure False
    go (S left) i depth = Prelude.do
      t <- tapeTagIO env.tape i
      if t == TOK_END_INPUT then Prelude.pure False
        else if depth == 0 then
          if t == TOK_KW_WHERE then Prelude.pure False
            else Prelude.do
              atEnd <- isAtEnd indents env i
              if atEnd then Prelude.pure False
                else if t == TOK_SYM_EQUALS || t == TOK_KW_WITH || t == TOK_KW_IMPOSSIBLE then Prelude.pure True
                else if isGroupOpen t then go left (i + 1) 1
                else go left (i + 1) 0
        else if isGroupOpen t then go left (i + 1) (depth + 1)
        else if isGroupClose t then go left (i + 1) (depth - 1)
        else go left (i + 1) depth

onlyVisibility : {0 d : Visibility} -> List VisOptItem -> Maybe (WithDefault Visibility d)
onlyVisibility []          = Just defaulted
onlyVisibility [VisItem v] = Just (specified v)
onlyVisibility _           = Nothing

isFixityTok : TokTag -> Bool
isFixityTok t =
     t == TOK_KW_INFIXL || t == TOK_KW_INFIXR || t == TOK_KW_INFIX
  || t == TOK_KW_PREFIX || t == TOK_KW_AUTOBIND || t == TOK_KW_TYPEBIND

parseDeclAfterPrefix : (hasPrefix : Bool) -> IndentInfo -> LeRule True PDecl
parseDeclAfterPrefix hasPrefix indents = P.do
  start <- gPos
  doc <- if hasPrefix then gAcc parseOptDocumentation else P.pure ""
  t0 <- gPeekTag
  if hasPrefix && t0 == TOK_KW_NAMESPACE then
    declared start (gLe (parseNamespaceDeclBody indents))
    else P.do
      visOpts <- if hasPrefix then gMany parseVisOpt else P.pure []
      t <- gPeekTag
      if t == TOK_KW_DATA then
        case extractDataVisOpt visOpts of
          Just (vis, mbTot) => declared start (gMap (PData doc vis mbTot) (gLe (parseDataDeclBody indents)))
          Nothing => gFatal "Couldn't parse declaration"
        else if t == TOK_KW_RECORD then
          case extractDataVisOpt visOpts of
            Just (vis, mbTot) => declared start (gLe (parseRecordDeclBody doc vis mbTot indents))
            Nothing => gFatal "Couldn't parse declaration"
        else if t == TOK_KW_INTERFACE then
          case onlyVisibility visOpts of
            Just vis => declared start (gLe (parseIfaceDeclBody doc vis indents))
            Nothing => gFatal "Couldn't parse declaration"
        else if isFixityTok t then
          case (doc, onlyVisibility visOpts) of
            ("", Just vis) => P.do
              bind <- gLift parseOpBindingKw
              gAcc (parseFixDeclBody vis bind)
            _ => gFatal "Couldn't parse declaration"
        else case getVisibilityFrom Nothing visOpts of
          Left msg => gFatal msg
          Right vis =>
            let opts = extractOpts visOpts in
            if t == TOK_KW_IMPLEMENTATION then declared start (gLe (parseImplDeclBody vis opts indents))
              else if hasPrefix then
                declared start $ gAlt
                  (gLe (parseLocalClaimBody doc vis opts indents))
                  (gAlt (gLe (parseImplDeclBody vis opts indents)) (gFatal "Couldn't parse declaration"))
              else parseUnprefixedDecl vis opts t
  where
    declared : Int -> LeRule True PDeclNoFC -> LeRule True PDecl
    declared start act = P.do
      d <- act
      fc <- gSpanFC start
      P.pure (MkFCVal fc d)

    parseDefOrFail : LeRule True PDecl
    parseDefOrFail = gAlt
      (gLocated (\fc, cl => MkFCVal fc (PDef (singleton cl))) (parseClause 0 Nothing indents))
      (gFatal "Couldn't parse declaration")

    parseImplOrDef : Visibility -> List PFnOpt -> LeRule True PDecl
    parseImplOrDef vis opts = gAlt
      (gLocated MkFCVal (parseImplDeclBody vis opts indents))
      parseDefOrFail

    parseUnprefixedDecl : Visibility -> List PFnOpt -> TokTag -> LeRule True PDecl
    parseUnprefixedDecl vis opts t = P.do
      pos <- gPos
      t1 <- gPeekTagAt (pos + 1)
      if t == TOK_IDENT && t1 /= TOK_SYM_COLON && t1 /= TOK_SYM_COMMA && t1 /= TOK_SYM_DOT_PAREN then P.do
          hasMarker <- gPeek (\env, p => hasClauseMarkerBeforeWhere indents env p)
          if hasMarker then parseDefOrFail else parseImplOrDef vis opts
        else gAlt
          (gLocated MkFCVal (parseLocalClaimBody "" vis opts indents))
          (parseImplOrDef vis opts)

export
parseTopDecl : IndentInfo -> LeRule True PDecl
parseTopDecl indents = P.do
  sPos <- gPos
  t <- gPeekTag
  if t == TOK_IDENT then P.do
      ident <- gPeek (\env, p => Prelude.do ax <- tapeAuxIO env.tape p; Prelude.pure (tapeIdent env ax))
      if isReservedName ident then P.do
          loc <- gPeekBounds
          gFatalLoc loc "Cannot begin a declaration with a reserved identifier"
        else parseDeclAfterPrefix False indents
    else if t == TOK_KW_NAMESPACE then gLocated MkFCVal (parseNamespaceDeclBody indents)
    else if t == TOK_KW_FAILING then parseFailDecls indents
    else if t == TOK_KW_MUTUAL then gLocated MkFCVal (parseMutualDecls indents)
    else if t == TOK_KW_PARAMETERS then gLocated MkFCVal (parseParamDecls indents)
    else if t == TOK_KW_USING then gLocated MkFCVal (parseUsingDecls indents)
    else if t == TOK_CG_DIRECTIVE then gLocated MkFCVal (gMap (const (PDirective CGAction)) (gLift parseCGDirective))
    else if t == TOK_KW_IMPORT then P.do
      loc <- gPeekBounds
      gFatalLoc loc "Imports must go before any declarations or directives"
    else if t == TOK_PRAGMA then P.do
      pt <- gPeek (\env, p => Prelude.do ax <- tapeAuxIO env.tape p; Prelude.pure (cast {to = Int} ax))
      if pt == pragmaTag KwBuiltin then gLocated MkFCVal (gLift parseBuiltinDecl)
        else if pt == pragmaTag KwTransform then gLocated MkFCVal (parseTransformDecl indents)
        else if isFnDirectOptPragma pt then parseDeclAfterPrefix True indents
        else gLocated MkFCVal (gMap PDirective (parseDirective indents))
    else if t == TOK_DOC_COMMENT then parseDeclAfterPrefix True indents
    else P.do
      visStart <- gPeek isVisOptStart
      if visStart then parseDeclAfterPrefix True indents
        else if isKeywordTag t && t /= TOK_KW_DATA && t /= TOK_KW_RECORD && t /= TOK_KW_INTERFACE
                && t /= TOK_KW_IMPLEMENTATION && not (isFixityTok t) then P.do
          kw <- gPeek (\env, p => tapeSliceIO env.tape p)
          loc <- gPeekBounds
          gFatalLoc loc "Keyword '\{kw}' is not a valid start to a declaration"
        else parseDeclAfterPrefix False indents
