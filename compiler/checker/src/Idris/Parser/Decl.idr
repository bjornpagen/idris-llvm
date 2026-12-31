-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Top-level declaration and clause parsers for Idris 2, the one recursive
||| function that ties the grammar's rules together, and the entry points.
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
  gTok KwWhere
  declBlock col

parseBasicMultiBinder : IndentInfo -> LeRule True BasicMultiBinder
parseBasicMultiBinder indents = P.do
  rig <- parseMultiplicity
  nms <- gSepBy1 SymComma (gWithFC (gLift parseUserName))
  gTok SymColon
  ty <- gLe (parseTypeExpr pdef indents)
  P.pure (MkBasicMultiBinder rig nms ty)

parseTyDecls : AnyRule True Name -> String -> IndentInfo -> LeRule True PTypeDecl
parseTyDecls declName predoc indents = gLocated MkFCVal $ P.do
  docns <- gSepBy1 SymComma $ P.do
    d <- parseOptDocumentation
    nm <- gWithFC declName
    P.pure (d, nm)
  b <- gWithBounds (gTok SymColon)
  ty <- gMustWorkBecause b.bounds "Expected a type declaration" (gLe (parseTypeExpr pdef indents))
  gCheck (checkAtEnd indents)
  P.pure (MkPTy docns predoc ty)

parseWithProblem : IndentInfo -> LeRule True PWithProblem
parseWithProblem indents = P.do
  rig <- parseMultiplicity
  start <- gPos
  gMustWork (gTok SymParen)
  wval <- parseBracketedExpr start indents
  prf <- gOptMaybe $ P.do
    gTok KwProof
    prig <- parseMultiplicity
    pnm <- gLift parseUserName
    P.pure (prig, pnm)
  P.pure (MkPWithProblem rig wval prf)

parseRHS : (withArgs : Nat) -> (start : Int) -> IndentInfo ->
           (PTerm, List (FC, PTerm)) -> LeRule True PClause
parseRHS withArgs start indents lhs = P.do
  t <- gPeekTag
  col <- gStartCol start
  if t == tagOf SymEquals then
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
    else if t == tagOf KwWith then P.do
      gStep
      flags <- gMany (gMap (const Syntactic) (gPragma KwSyntactic))
      wps <- gSepBy1 SymBar (gLe (parseWithProblem indents))
      ws <- gMustWork (gNonEmptyBlockAfter col (\ind => gClause (S (length wps.tail) + withArgs) (Just lhs) ind))
      fc <- gSpanFC start
      P.pure (MkWithClause fc (applyWithArgs lhs) wps flags (forget ws))
    else if t == tagOf KwImpossible then P.do
      gStep
      gCheck (checkAtEnd indents)
      fc <- gSpanFC start
      P.pure (MkImpossible fc (applyWithArgs lhs))
    else gFailExp (ExpTok SymEquals)

export
parseClause : (withArgs : Nat) -> IMaybe (isSucc withArgs) (PTerm, List (FC, PTerm)) ->
              IndentInfo -> LeRule True PClause
parseClause withArgs mlhs indents = P.do
  start <- gPos
  lhsws <- gMap (ownLHS mlhs) (gLe (parseOpExpr plhs indents))
  extra <- gMany $ P.do
    gTok SymBar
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
parseSimpleCon ret indents = gLocated MkFCVal $ P.do
  cdoc <- parseOptDocumentation
  cname <- gWithFC (gLift parseDataConName)
  params <- gMany (gWithFC (gLe (parseArgExpr plhs indents)))
  case mkDataConType ret params of
    Nothing => gFatal "Named arguments not allowed in ADT constructors"
    Just conType => P.do
      gCheck (checkAtEnd indents)
      P.pure (MkPTy (singleton ("", cname)) cdoc conType)

parseDataDeclBody : IndentInfo -> LeRule True PDataDecl
parseDataDeclBody indents = P.do
  start <- gPos
  gTok KwData
  nm <- gMustWork (gWithFC (gLift parseDataTypeName))
  gAlt0 (parseSimpleData start nm) (parseGadtData start nm.val)
  where
    parseSimpleData : Int -> WithFC Name -> LtRule True PDataDecl
    parseSimpleData start tyName = P.do
      params <- gMany (gWithFC (gLift parseName))
      gTok SymEquals
      tyfc <- gSpanFC start
      let conRetTy = papply tyfc (PRef tyName.fc tyName.val) (map (\x => PRef x.fc x.val) params)
      cons <- gMustWork (gSepBy1 SymBar (gLe (parseSimpleCon conRetTy indents)))
      fc <- gSpanFC start
      P.pure (MkPData fc tyName.val (Just (mkTyConType tyfc params)) [] (forget cons))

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
          gMustWork (gTok KwWhere)
          opts <- parseDataOpts
          mincol <- gStartCol start
          cs <- gBlockAfter mincol (\ind => gLe (parseTyDecls (gMustWork (gLift parseDataConName)) "" ind))
          fc <- gSpanFC start
          P.pure (MkPData fc tyname mty opts cs))

    parseGadtData : Int -> Name -> LtRule False PDataDecl
    parseGadtData start tyName = P.do
      headEnd <- gPos
      mty <- gOptMaybe $ P.do
        gTok SymColon
        gCommit
        gLe (parseTypeExpr pdef indents)
      parseDataBody start headEnd tyName mty

parseDirective : IndentInfo -> LeRule True Directive
parseDirective indents = P.do
    mk <- gPeek pragmaHere
    let Just kw = mk
      | Nothing => gFailExp (ExpPragma KwHide)
    let Just rule = arguments kw
      | Nothing => gFailExp (ExpPragma KwHide)
    gPragma kw
    d <- rule
    gCheck (checkAtEnd indents)
    P.pure d
  where
    ||| What follows the pragma of a directive.
    arguments : {0 bound : Nat} -> KwPragma -> Maybe (GRule bound True True Directive)
    arguments KwHide = Just (gMap Hide (gAlt (gLift parseFixityNS) (gMap HideName (gLift parseName))))
    arguments KwUnhide = Just (gMap Unhide (gLift parseName))
    arguments KwLogging = Just (gMap Logging parseLogLevel)
    arguments KwNfMetavarThreshold = Just (gMap (NFMetavarThreshold . fromInteger) (gLift parseIntLit))
    arguments KwLanguage = Just (gMap Extension (gMustWork parseExtension))
    arguments KwDefault = Just (gMap DefaultTotality parseTotalityOpt)
    arguments KwAllowOverloads = Just (gMap Overloadable (gLift parseName))
    arguments KwPair = Just $ P.do
      ty <- gLift parseName
      f <- gLift parseName
      gMap (PairNames ty f) (gLift parseName)
    arguments KwRewrite = Just $ P.do
      eq <- gLift parseName
      gMap (RewriteName eq) (gLift parseName)
    arguments KwName = Just $ P.do
      nm <- gLift parseName
      gMap (Names nm . forget . map nameRoot) (gSepBy1 SymComma (gLift parseUserName))
    arguments KwIntegerLit = Just (gMap PrimInteger (gLift parseName))
    arguments KwStringLit = Just (gMap PrimString (gLift parseName))
    arguments KwCharLit = Just (gMap PrimChar (gLift parseName))
    arguments KwDoubleLit = Just (gMap PrimDouble (gLift parseName))
    arguments KwTTImpLit = Just (gMap PrimTTImp (gLift parseName))
    arguments KwNameLit = Just (gMap PrimName (gLift parseName))
    arguments KwDeclsLit = Just (gMap PrimDecls (gLift parseName))
    arguments KwAutoLazy = Just (gMap LazyOn parseOnOff)
    arguments KwUnboundImplicits = Just (gMap UnboundImplicits parseOnOff)
    arguments KwPrefixRecordProjections = Just (gMap PrefixRecordProjections parseOnOff)
    arguments _ = Nothing

parseConstraints : IndentInfo -> LeRule False (List (Maybe Name, PTerm))
parseConstraints indents =
  gMany $ gAlt
    (P.do
      tm <- gLe (parseAppExpr pdef indents)
      gTok SymFatArrow
      P.pure (Nothing, tm))
    (P.do
      res <- gParens $ P.do
        nm <- gLift parseName
        gTok SymColon
        ty <- gLe (parseTypeExpr pdef indents)
        P.pure (Just nm, ty)
      gTok SymFatArrow
      P.pure res)

parseImplBinds : IndentInfo -> (namedImpl : Bool) -> LeRule False (List (WithFCRigName (PiBindData PTerm)))
parseImplBinds indents namedImpl = gMap concat (gMany parseBinds)
  where
    parseBinds : LeRule True (List (WithFCRigName (PiBindData PTerm)))
    parseBinds = P.do
      gTok SymBrace
      def <- gOptMaybe (gWithBounds (parseDefImplicitField indents))
      if not namedImpl && isJust def then
        gFatalLoc (def >>= (.bounds)) "Default implicits are allowed only for named implementations"
       else P.do
        MkBasicMultiBinder rig nms ty <- parsePiBindListName indents
        gCommitSym SymBraceClose
        gCommitSym SymArrow
        P.pure (map (\nm => MkWithFCRigName (virtualiseFC nm.fc) rig nm (MkPiBindData (maybe Implicit val def) ty)) (forget nms))

parseFieldDecl : IndentInfo -> LeRule True PField
parseFieldDecl indents = P.do
  doc <- parseOptDocumentation
  t <- gPeekTag
  fs <- if t == tagOf SymBrace then bracedWithInfo True indents (\pi => gLe (parseFieldBody doc pi))
          else parseFieldBody doc Explicit
  gCheck (checkAtEnd indents)
  P.pure fs
  where
    parseFieldName : AnyRule True Name
    parseFieldName = P.do
      t <- gPeekTag
      if t == tagOf SymUnderscore then gFatal "Fields have to be named" else gLift parseName

    parseFieldBody : String -> PiInfo PTerm -> LeRule True PField
    parseFieldBody doc pi = gSpanned $ P.do
      rig <- parseMultiplicity
      nms <- gSepBy1 SymComma (gWithFC parseFieldName)
      gTok SymColon
      ty <- gLe (parseTypeExpr pdef indents)
      P.pure (\fc => MkWithFCDocRigNames fc doc rig (forget nms) (MkPiBindData pi ty))

parseTypedArg : IndentInfo -> LeRule True PBinder
parseTypedArg indents = P.do
  t <- gPeekTag
  if t == tagOf SymParen then gMap (MkPBinder Explicit) (gParens (parsePiBindListName indents))
    else if t == tagOf SymBrace then bracedWithInfo True indents (\info => gMap (MkPBinder info) (parsePiBindListName indents))
    else gFailExp (ExpTok SymParen)

parseRecordParam : IndentInfo -> LeRule True PBinder
parseRecordParam indents = P.do
  t <- gPeekTag
  if t == tagOf SymParen || t == tagOf SymBrace then parseTypedArg indents
    else gMap (\nm => MkFullBinder Explicit top nm (PInfer nm.fc)) (gWithFC (gLift parseUserName))

parseIfaceDeclBody : String -> WithDefault Visibility Private -> IndentInfo -> LeRule True PDeclNoFC
parseIfaceDeclBody doc vis indents = P.do
  col <- gCol
  gTok KwInterface
  cons <- gLe (parseConstraints indents)
  nm <- gLift parseName
  params <- gMany parseIfaceParam
  det <- gOptMaybe $ P.do
    b <- gWithBounds (gTok SymBar)
    gMustWorkBecause b.bounds "Expected list of determining parameters" (gSepBy1 SymComma (gLift parseName))
  gTok KwWhere
  dc <- gOptMaybe parseRecordConstructor
  body <- declBlock col
  P.pure (PInterface vis cons nm doc params det dc body)
  where
    parseIfaceParam : LtRule True BasicMultiBinder
    parseIfaceParam =
      gAlt (gParens (gLe (parseBasicMultiBinder indents)))
           (gMap (\nm => MkBasicMultiBinder erased (singleton nm) (PInfer nm.fc)) (gWithFC (gLift parseName)))

parseImplDeclBody : Visibility -> List PFnOpt -> IndentInfo -> LeRule True PDeclNoFC
parseImplDeclBody vis opts indents = P.do
  col <- gCol
  gOpt () (gTok KwImplementation)
  iname <- gOptMaybe (gBrackets (gLift parseName))
  impls <- gLe (parseImplBinds indents (isJust iname))
  cons <- gLe (parseConstraints indents)
  nm <- gLift parseName
  params <- gMany $ P.do
    gCheck (checkContinue indents)
    gLe (parseSimpleExpr indents)
  nusing <- gOpt [] $ P.do
    gTok KwUsing
    gMap forget (gSome (gLift parseName))
  body <- gOptMaybe (gLe (parseWhereBlock col))
  gCheck (checkAtEnd indents)
  P.pure (PImplementation vis opts Single impls cons nm params iname nusing body)

parseRecordDeclBody : String -> WithDefault Visibility Private -> Maybe TotalReq -> IndentInfo -> LeRule True PDeclNoFC
parseRecordDeclBody doc vis mbtot indents = P.do
  col <- gCol
  gTok KwRecord
  nm <- gMustWork (gLift parseDataTypeName)
  params <- gMany $ P.do
    gCheck (checkContinue indents)
    gLe (parseRecordParam indents)
  decl <- gAlt0
    (P.do
      gCheck (checkAtEndIndent indents)
      P.pure (MkPRecordLater nm params))
    (P.do
      gMustWork (gTok KwWhere)
      opts <- parseDataOpts
      (dc, flds) <- gBlockOptHeaderAfter col
        (\idt => P.do
          rc <- parseRecordConstructor
          gCheck (checkAtEnd idt)
          P.pure rc)
        (\idt => gLe (parseFieldDecl idt))
      P.pure (MkPRecord nm params opts dc flds))
  P.pure (PRecord doc vis mbtot decl)

parseNamespaceDeclBody : IndentInfo -> LeRule True PDeclNoFC
parseNamespaceDeclBody indents = P.do
  col <- gCol
  gTok KwNamespace
  ns <- gMustWork (gLift parseNamespaceId)
  ds <- declBlock col
  P.pure (PNamespace ns ds)

parseFailDecls : IndentInfo -> LeRule True PDecl
parseFailDecls indents = P.do
  start <- gPos
  col <- gCol
  gStep
  msg <- gOptMaybe (gAlt (gLift parseSimpleMultiStr) (gLift parseSimpleStr))
  ds <- someDecls col
  fc <- gSpanFC start
  gPushFailFC fc
  P.pure (MkFCVal fc (PFail msg ds))

parseMutualDecls : IndentInfo -> LeRule True PDeclNoFC
parseMutualDecls indents = P.do
  col <- gCol
  gTok KwMutual
  gMap PMutual (someDecls col)

parseUsingDecls : IndentInfo -> LeRule True PDeclNoFC
parseUsingDecls indents = P.do
  col <- gCol
  gTok KwUsing
  us <- gParens $ gSepBy SymComma $ P.do
    mnm <- gOptMaybe $ P.do
      nm <- gLift parseUserName
      gTok SymColon
      P.pure nm
    ty <- gLe (parseTypeExpr pdef indents)
    P.pure (mnm, ty)
  ds <- someDecls col
  P.pure (PUsing us ds)

parseParamDecls : IndentInfo -> LeRule True PDeclNoFC
parseParamDecls indents = P.do
  col <- gCol
  gTok KwParameters
  args <- gAlt
    (gMap Right (gSome (gLe (parseTypedArg indents))))
    (gWarn OldParameterSyntax $ gMap Left $ gParens $ gSepBy1 SymComma $ P.do
      nm <- gWithFC (gLift parseUserName)
      gTok SymColon
      ty <- gLe (parseTypeExpr pdef indents)
      P.pure (MkWithName nm ty))
  ds <- someDecls col
  P.pure (PParameters args ds)

parseTransformDecl : IndentInfo -> LeRule True PDeclNoFC
parseTransformDecl indents = P.do
  gPragma KwTransform
  nm <- gLift parseSimpleStr
  lhs <- gLe (parseExpr plhs indents)
  gTok SymEquals
  rhs <- gLe (parseExpr pnowith indents)
  P.pure (PTransform nm lhs rhs)

parseLocalClaimBody : String -> Visibility -> List PFnOpt -> IndentInfo -> LeRule True PDeclNoFC
parseLocalClaimBody doc vis opts indents = P.do
  rig <- parseMultiplicity
  cls <- gLe (parseTyDecls (gLift parseName) doc indents)
  P.pure (PClaim (MkPClaim rig vis opts cls))

-- --------------------------------------------------------------------------
-- Unified declaration parser (`parseDeclAfterPrefix` + O(1) dispatch)
-- --------------------------------------------------------------------------

-- Whether `=`, `with` or `impossible` stands outside every bracket before a
-- `where` or the end of the block: an `implementation` header has none.
hasClauseMarkerBeforeWhere : IndentInfo -> PRead -> Int -> IO Bool
hasClauseMarkerBeforeWhere indents env pos =
  findFromIO env.tape (\t => isGroupOpen t || t == TOK_INTERP_BEGIN) look (pos + 1)
  where
    look : TokTag -> Int -> IO (Maybe Bool)
    look t i = Prelude.do
      ended <- isAtEnd indents env i
      Prelude.pure $ if ended || t == tagOf KwWhere then Just False
        else if t == tagOf SymEquals || t == tagOf KwWith || t == tagOf KwImpossible then Just True
        else Nothing

onlyVisibility : {0 d : Visibility} -> List VisOptItem -> Maybe (WithDefault Visibility d)
onlyVisibility []          = Just defaulted
onlyVisibility [VisItem v] = Just (specified v)
onlyVisibility _           = Nothing

isFixityTok : TokTag -> Bool
isFixityTok t = any ((t ==) . tagOf) [KwInfixl, KwInfixr, KwInfix, KwPrefix, KwAutobind, KwTypebind]

parseDeclAfterPrefix : (hasPrefix : Bool) -> IndentInfo -> LeRule True PDecl
parseDeclAfterPrefix hasPrefix indents = P.do
  start <- gPos
  doc <- if hasPrefix then parseOptDocumentation else P.pure ""
  t0 <- gPeekTag
  if hasPrefix && t0 == tagOf KwNamespace then
    declared start (gLe (parseNamespaceDeclBody indents))
    else P.do
      visOpts <- if hasPrefix then gMany parseVisOpt else P.pure []
      t <- gPeekTag
      if t == tagOf KwData then
        given (extractDataVisOpt visOpts) $ \(vis, mbTot) =>
          declared start (gMap (PData doc vis mbTot) (gLe (parseDataDeclBody indents)))
        else if t == tagOf KwRecord then
          given (extractDataVisOpt visOpts) $ \(vis, mbTot) =>
            declared start (gLe (parseRecordDeclBody doc vis mbTot indents))
        else if t == tagOf KwInterface then
          given (onlyVisibility visOpts) $ \vis => declared start (gLe (parseIfaceDeclBody doc vis indents))
        else if isFixityTok t then
          given (if doc == "" then onlyVisibility visOpts else Nothing) $ \vis => P.do
            bind <- parseOpBindingKw
            parseFixDeclBody vis bind
        else case getVisibilityFrom Nothing visOpts of
          Left msg => gFatal msg
          Right vis =>
            let opts = extractOpts visOpts in
            if t == tagOf KwImplementation then declared start (gLe (parseImplDeclBody vis opts indents))
              else if hasPrefix then
                declared start $ gAlt
                  (gLe (parseLocalClaimBody doc vis opts indents))
                  (gAlt (gLe (parseImplDeclBody vis opts indents)) refused)
              else parseUnprefixedDecl vis opts t
  where
    refused : {0 a : Type} -> AnyRule True a
    refused = gFatal "Couldn't parse declaration"

    ||| What the words before the keyword mean there, or the refusal.
    given : Maybe a -> (a -> LeRule True PDecl) -> LeRule True PDecl
    given (Just found) rule = rule found
    given Nothing _ = refused

    declared : Int -> LeRule True PDeclNoFC -> LeRule True PDecl
    declared start act = P.do
      d <- act
      fc <- gSpanFC start
      P.pure (MkFCVal fc d)

    parseDefOrFail : LeRule True PDecl
    parseDefOrFail = gAlt
      (gLocated (\fc, cl => MkFCVal fc (PDef (singleton cl))) (parseClause 0 Nothing indents))
      refused

    parseImplOrDef : Visibility -> List PFnOpt -> LeRule True PDecl
    parseImplOrDef vis opts = gAlt
      (gLocated MkFCVal (parseImplDeclBody vis opts indents))
      parseDefOrFail

    parseUnprefixedDecl : Visibility -> List PFnOpt -> TokTag -> LeRule True PDecl
    parseUnprefixedDecl vis opts t = P.do
      pos <- gPos
      t1 <- gPeekTagAt (pos + 1)
      if t == TOK_IDENT && t1 /= tagOf SymColon && t1 /= tagOf SymComma && t1 /= tagOf SymDotParen then P.do
          hasMarker <- gPeek (\env, p => hasClauseMarkerBeforeWhere indents env p)
          if hasMarker then parseDefOrFail else parseImplOrDef vis opts
        else gAlt
          (gLocated MkFCVal (parseLocalClaimBody "" vis opts indents))
          (parseImplOrDef vis opts)

export
parseTopDecl : IndentInfo -> LeRule True PDecl
parseTopDecl indents = P.do
  t <- gPeekTag
  if t == TOK_IDENT then P.do
      ident <- gPeek (\env, p => Prelude.do ax <- tapeAuxIO env.tape p; Prelude.pure (tapeIdent env ax))
      if isReservedName ident then gFatal "Cannot begin a declaration with a reserved identifier"
        else parseDeclAfterPrefix False indents
    else if t == tagOf KwNamespace then gLocated MkFCVal (parseNamespaceDeclBody indents)
    else if t == tagOf KwFailing then parseFailDecls indents
    else if t == tagOf KwMutual then gLocated MkFCVal (parseMutualDecls indents)
    else if t == tagOf KwParameters then gLocated MkFCVal (parseParamDecls indents)
    else if t == tagOf KwUsing then gLocated MkFCVal (parseUsingDecls indents)
    else if t == TOK_CG_DIRECTIVE then gLocated MkFCVal (gMap (const (PDirective CGAction)) (gTag TOK_CG_DIRECTIVE ExpCGDir))
    else if t == tagOf KwImport then gFatal "Imports must go before any declarations or directives"
    else if t == TOK_PRAGMA then P.do
      mk <- gPeek pragmaHere
      if mk == Just KwBuiltin then gLocated MkFCVal parseBuiltinDecl
        else if mk == Just KwTransform then gLocated MkFCVal (parseTransformDecl indents)
        else if maybe False isFnDirectOptPragma mk then parseDeclAfterPrefix True indents
        else gLocated MkFCVal (gMap PDirective (parseDirective indents))
    else if t == TOK_DOC_COMMENT then parseDeclAfterPrefix True indents
    else P.do
      visStart <- gPeek isVisOptStart
      if visStart then parseDeclAfterPrefix True indents
        else if isWordTag t && t /= tagOf KwData && t /= tagOf KwRecord && t /= tagOf KwInterface
                && t /= tagOf KwImplementation && not (isFixityTok t) then P.do
          kw <- gPeek (\env, p => tapeSliceIO env.tape p)
          gFatal "Keyword '\{kw}' is not a valid start to a declaration"
        else parseDeclAfterPrefix False indents

------------------------------------------------------------------------------
-- The single recursive function in the entire Idris 2 parser (1-function SCC)
------------------------------------------------------------------------------

runNT : {0 bound : Nat} -> (0 acc : Accessible LT bound) ->
        PRead -> NT a -> PState bound -> IO (PRes True bound a)
runNT (Access rec) env nt st =
  let r : Rec bound
      r = MkRec (Access rec) (\env', lt, nt', s' => fromPrim (\w => toPrim (runNT (rec _ lt) env' nt' s') w))
  in case nt of
       NTType q ind        => parseTypeExpr q ind env r StepSame st
       NTExpr q ind        => parseExpr q ind env r StepSame st
       NTOp q ind          => parseOpExpr q ind env r StepSame st
       NTOpBase q ind      => parseOpExprBase q ind env r StepSame st
       NTSimple ind        => parseSimpleExpr ind env r StepSame st
       NTDecl ind          => parseTopDecl ind env r StepSame st
       NTClause w mlhs ind => parseClause w mlhs ind env r StepSame st

mkRec : {0 bound : Nat} -> (0 acc : Accessible LT bound) -> Rec bound
mkRec (Access rec) = MkRec (Access rec) (\env', lt, nt', s' => fromPrim (\w => toPrim (runNT (rec _ lt) env' nt' s') w))

------------------------------------------------------------------------------
-- Top-level module entry points
------------------------------------------------------------------------------

||| Parse only a module's header (`doc`, `module ...`, `import ...`).
export
progHdr : {0 rem : Nat} -> PRead -> (0 acc : Accessible LT rem) -> PState rem -> IO (PRes False rem Module)
progHdr env acc st = fromPrim (\w => toPrim (parseModuleHead env (mkRec acc) StepSame st) w)

progImpl : {0 rem : Nat} -> PRead -> (0 acc : Accessible LT rem) -> PState rem -> IO (PRes False rem Module)
progImpl env acc st = parseModule env (mkRec acc) StepSame st
  where
    parseModule : LeRule False Module
    parseModule = P.do
      mod <- parseModuleHead
      ds <- gBlock (\ind => parseTopDecl ind)
      gCheck checkEOI
      P.pure ({ decls := collectDefs ds } mod)
||| Parse a complete Idris 2 module (`moduleHead`, `block topDecl`, `eoi`).
export
prog : {0 rem : Nat} -> PRead -> (0 acc : Accessible LT rem) -> PState rem -> IO (PRes False rem Module)
prog env acc st = fromPrim (\w => toPrim (progImpl env acc st) w)
