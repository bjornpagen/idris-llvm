-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Shared parser types, recursive non-terminal dispatch (`NT`/`Rec`), and
||| non-recursive leaf/header/pragma helpers for the direct-style Idris 2 parser.
module Idris.Parser.Common

import public Idris.Syntax
import public Idris.Syntax.Traversals
import public Parser.Rule.Source
import public TTImp.TTImp

import public Control.WellFounded
import public Core.FC
import public Core.Name
import public Core.WithData
import public Data.Either
import public Data.List
import public Data.List1
import public Data.Maybe
import public Data.Nat
import public Data.Nat.Order.Properties
import public Data.String
import public Libraries.Data.IMaybe
import public Libraries.Data.WithDefault
import public Libraries.Text.Bounded
import public Libraries.Utils.String

%default total

%hide Core.Core.(>>)
%hide Core.Core.(>>=)
%hide Core.Core.pure
%hide Core.Core.(<*>)
%hide Core.Core.traverse
%hide Core.Core.map

------------------------------------------------------------------------------
-- Parser options, AST node builders, and 1-SCC recursive dispatch (`NT`/`Rec`)
------------------------------------------------------------------------------

public export
record ParseOpts where
  constructor MkParseOpts
  eqOK   : Bool
  withOK : Bool

public export
pnoeq : ParseOpts -> ParseOpts
pnoeq = { eqOK := False }

public export
pdef : ParseOpts
pdef = MkParseOpts True True

public export
pnowith : ParseOpts
pnowith = MkParseOpts True False

public export
plhs : ParseOpts
plhs = MkParseOpts False False

public export
data ArgType
  = UnnamedExpArg PTerm
  | UnnamedAutoArg PTerm
  | NamedArg Name PTerm
  | WithArg PTerm

public export
data VisOptItem
  = VisItem Visibility
  | TotItem TotalReq
  | OptItem PFnOpt

||| The closed set of recursive grammar non-terminals. Every grammar production
||| in `ExprAtom`, `Expr`, and `Decl` is non-recursive and crosses recursive
||| edges through `Rec.call` after consuming at least one token (`LT r bound`),
||| collapsing the entire parser's termination SCC to one 10-line function.
public export
data NT : Type -> Type where
  NTType   : ParseOpts -> IndentInfo -> NT PTerm
  NTExpr   : ParseOpts -> IndentInfo -> NT PTerm
  NTOp     : ParseOpts -> IndentInfo -> NT PTerm
  NTOpBase : ParseOpts -> IndentInfo -> NT PTerm
  NTSimple : IndentInfo -> NT PTerm
  NTDecl   : IndentInfo -> NT PDecl
  NTClause : (w : Nat) -> IMaybe (isSucc w) (PTerm, List (FC, PTerm)) -> IndentInfo -> NT PClause

public export
record Rec (0 bound : Nat) where
  constructor MkRec
  0 acc : Accessible LT bound
  call  : {0 r : Nat} -> {0 a : Type} -> PRead -> (0 _ : LT r bound) -> NT a -> PState r -> IO (PRes True r a)

export %inline
callType : {0 bound, r : Nat} -> Rec bound -> PRead -> (0 _ : LT r bound) ->
           ParseOpts -> IndentInfo -> PState r -> IO (PRes True r PTerm)
callType rec env lt q ind s = rec.call env lt (NTType q ind) s

export %inline
callExpr : {0 bound, r : Nat} -> Rec bound -> PRead -> (0 _ : LT r bound) ->
           ParseOpts -> IndentInfo -> PState r -> IO (PRes True r PTerm)
callExpr rec env lt q ind s = rec.call env lt (NTExpr q ind) s

export %inline
callOp : {0 bound, r : Nat} -> Rec bound -> PRead -> (0 _ : LT r bound) ->
         ParseOpts -> IndentInfo -> PState r -> IO (PRes True r PTerm)
callOp rec env lt q ind s = rec.call env lt (NTOp q ind) s

export %inline
callOpBase : {0 bound, r : Nat} -> Rec bound -> PRead -> (0 _ : LT r bound) ->
             ParseOpts -> IndentInfo -> PState r -> IO (PRes True r PTerm)
callOpBase rec env lt q ind s = rec.call env lt (NTOpBase q ind) s

export %inline
callSimple : {0 bound, r : Nat} -> Rec bound -> PRead -> (0 _ : LT r bound) ->
             IndentInfo -> PState r -> IO (PRes True r PTerm)
callSimple rec env lt ind s = rec.call env lt (NTSimple ind) s

export %inline
callDecl : {0 bound, r : Nat} -> Rec bound -> PRead -> (0 _ : LT r bound) ->
           IndentInfo -> PState r -> IO (PRes True r PDecl)
callDecl rec env lt ind s = rec.call env lt (NTDecl ind) s

export %inline
callClause : {0 bound, r : Nat} -> Rec bound -> PRead -> (0 _ : LT r bound) ->
             (w : Nat) -> IMaybe (isSucc w) (PTerm, List (FC, PTerm)) -> IndentInfo ->
             PState r -> IO (PRes True r PClause)
callClause rec env lt w mlhs ind s = rec.call env lt (NTClause w mlhs ind) s

-- Wrap `p` in `(` ... `)`
export
parens : PRead -> PState rem ->
         ({0 r : Nat} -> (0 lt : LT r rem) -> PState r -> IO (PRes True r a)) ->
         IO (PRes True rem a)
parens env st p =
  case !(expectSym SymParen env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk sp1 st1 () =>
      case !(p (stepLt sp1) st1) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk sp2 st2 v =>
          case !(expectSym SymParenClose env st2) of
            DErr st3 sev es => pure (DErr st3 sev es)
            DOk sp3 st3 () => pure (DOk (stepAdd (stepAdd sp1 sp2) sp3) st3 v)

-- Wrap `p` in `{` ... `}`
export
curly : PRead -> PState rem ->
        ({0 r : Nat} -> (0 lt : LT r rem) -> PState r -> IO (PRes True r a)) ->
        IO (PRes True rem a)
curly env st p =
  case !(expectSym SymBrace env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk sp1 st1 () =>
      case !(p (stepLt sp1) st1) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk sp2 st2 v =>
          case !(expectSym SymBraceClose env st2) of
            DErr st3 sev es => pure (DErr st3 sev es)
            DOk sp3 st3 () => pure (DOk (stepAdd (stepAdd sp1 sp2) sp3) st3 v)

export
parseSimpleNamedArg : PRead -> PState rem -> IO (PRes True rem Ident)
parseSimpleNamedArg env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_SYM_PAREN
    then parens env st (\_, s => parseUnqualOpName env s)
    else parseUnqualifiedName env st

export
commitKeyword : IndentInfo -> Keyword -> PRead -> PState rem -> IO (PRes True rem ())
commitKeyword indents req env st =
  case !(mustContinue indents (Just (keywordText req)) env st) of
    DCErr st1 sev es => pure (DErr st1 sev es)
    DCOk st1 =>
      case !(expectKw req env st1) of
        DErr st2 _ _ => fatalExp (ExpKw req) env st2
        DOk lt st2 () =>
          case !(mustContinue indents Nothing env st2) of
            DCErr st3 sev es => pure (DErr st3 sev es)
            DCOk st3 => pure (DOk lt st3 ())

export
commitSymbol : Reserved -> PRead -> PState rem -> IO (PRes True rem ())
commitSymbol req env st =
  case !(expectSym req env st) of
    DOk lt st1 () => pure (DOk lt st1 ())
    DErr st1 _ _  => fatalExp (ExpSym req) env st1

export
continueWith : IndentInfo -> Reserved -> PRead -> PState rem -> IO (PRes True rem ())
continueWith indents req env st =
  case !(mustContinue indents (Just (reservedText req)) env st) of
    DCErr st1 sev es => pure (DErr st1 sev es)
    DCOk st1 => expectSym req env st1

export
parseIOperator : PRead -> PState rem -> IO (PRes True rem OpStr)
parseIOperator env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_SYMBOL then
    case !(parseOperator env st) of
      DOk lt st1 op => pure (DOk lt st1 (OpSymbols op))
      DErr st1 sev es => pure (DErr st1 sev es)
    else if t == TOK_SYM_BACKQUOTE then
      case !(stepToken env st) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt1 st1 _ =>
          case !(parseName env st1) of
            DErr st2 sev es => pure (DErr st2 sev es)
            DOk lt2 st2 nm =>
              case !(expectSym SymBackquote env st2) of
                DErr st3 sev es => pure (DErr st3 sev es)
                DOk lt3 st3 () =>
                  pure (DOk (stepAdd (stepAdd lt1 lt2) lt3)
                            st3 (Backticked nm))
    else failExp ExpOp env st

-- Build left-associated application nodes directly as typed `PTerm`
export
applyArgs : FC -> PTerm -> List ArgType -> PTerm
applyArgs _ f [] = f
applyArgs fc f (arg :: args) =
  case arg of
    UnnamedExpArg e  => applyArgs fc (PApp fc f e) args
    UnnamedAutoArg i => applyArgs fc (PAutoApp fc f i) args
    NamedArg nm i    => applyArgs fc (PNamedApp fc f nm i) args
    WithArg e        => applyArgs fc (PWithApp fc f e) args

export
applyWithArgs : (PTerm, List (FC, PTerm)) -> PTerm
applyWithArgs (f, args) = foldl (\g, (fc, a) => PWithApp fc g a) f args

export
relocateLHS : FC -> (PTerm, List (FC, PTerm)) -> (PTerm, List (FC, PTerm))
relocateLHS vfc (f, args) = (substFC vfc f, map (\(fc, a) => (fc, substFC vfc a)) args)

||| Merge adjacent single-clause `PDef` declarations within a block.
||| Every nested block (`PNamespace`, `PMutual`, `PWhere`, ...) calls `collectDefs`
||| on construction, so a single tail-recursive flat pass normalizes each block
||| in O(len) time and O(1) stack.
export
collectDefs : List PDecl -> List PDecl
collectDefs ds = go [<] ds
  where
    mutual
      flushDef : SnocList PDecl -> FC -> SnocList PClause -> List PDecl -> List PDecl
      flushDef acc fc cls [] = (acc :< MkFCVal fc (PDef (cls <>> []))) <>> []
      flushDef acc fc cls (MkFCVal fc' (PDef cs') :: rest) =
        flushDef acc (fromMaybe EmptyFC (mergeFC fc' fc)) (cls <>< cs') rest
      flushDef acc fc cls (d :: rest) =
        go (acc :< MkFCVal fc (PDef (cls <>> [])) :< d) rest

      go : SnocList PDecl -> List PDecl -> List PDecl
      go acc [] = acc <>> []
      go acc (MkFCVal fc (PDef cs) :: rest) = flushDef acc fc ([<] <>< cs) rest
      go acc (d :: rest) = go (acc :< d) rest

export
parseDebugString : PRead -> PState rem -> IO (PRes True rem PTerm)
parseDebugString env st =
  case !(parseDebugInfo env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt st1 (di, bnds) =>
      let str = case di of
                  DebugLoc =>
                    joinBy ", "
                      [ "File \{show env.origin}"
                      , "line \{show (startLine bnds)}"
                      , "characters \{show (startCol bnds)}\{
                          if startLine bnds == endLine bnds
                            then "-\{show (endCol bnds)}"
                            else ""
                        }"
                      ]
                  DebugFile => "\{show env.origin}"
                  DebugLine => "\{show (startLine bnds)}"
                  DebugCol  => "\{show (startCol bnds)}"
          fc = boundToFC' env.origin bnds
      in pure (DOk lt st1 (PPrimVal fc (Str str)))

export
parseTotalityOpt : PRead -> PState rem -> IO (PRes True rem TotalReq)
parseTotalityOpt env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_KW_PARTIAL then stepV PartialOK st
    else if t == TOK_KW_TOTAL then stepV Total st
    else if t == TOK_KW_COVERING then stepV CoveringOnly st
    else failExp (ExpKw KwPartial) env st
  where
    stepV : TotalReq -> PState rem -> IO (PRes True rem TotalReq)
    stepV v s = case !(stepToken env s) of
      DOk lt s1 _ => pure (DOk lt s1 v)
      DErr s1 sev es => pure (DErr s1 sev es)

export
parseMultiplicity : PRead -> PState rem -> IO (PRes False rem RigCount)
parseMultiplicity env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t /= TOK_SMALL_INT && t /= TOK_BIG_INT then pure (DOk StepSame st top)
    else
      case !(parseIntLit env st) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt st1 v =>
          if v == 0 then pure (DOk (stepWeaken lt) st1 erased)
            else if v == 1 then pure (DOk (stepWeaken lt) st1 linear)
            else failMsg "Invalid multiplicity (must be 0 or 1)" env st1

export
parseBindSymbol : PRead -> PState rem -> IO (PRes True rem (PiInfo PTerm))
parseBindSymbol env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_SYM_ARROW then
    case !(stepToken env st) of
      DOk lt st1 _ => pure (DOk lt st1 Explicit)
      DErr st1 sev es => pure (DErr st1 sev es)
    else if t == TOK_SYM_FAT_ARROW then
      case !(stepToken env st) of
        DOk lt st1 _ => pure (DOk lt st1 AutoImplicit)
        DErr st1 sev es => pure (DErr st1 sev es)
    else failExp (ExpSym SymArrow) env st

export
isValidPatternVar : Name -> Bool
isValidPatternVar (UN Underscore) = True
isValidPatternVar (UN (Basic i))  = identClass i == Lower
isValidPatternVar _               = False

export
parseVisOption : PRead -> PState rem -> IO (PRes True rem Visibility)
parseVisOption env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_KW_PUBLIC then
    case !(stepToken env st) of
      DErr st1 sev es => pure (DErr st1 sev es)
      DOk lt1 st1 pPub => do
        t2 <- tapeTagIO env.tape (pPub + 1)
        if t2 == TOK_KW_EXPORT then
          case !(stepToken env st1) of
            DOk lt2 st2 _ => pure (DOk (stepAdd lt1 lt2) st2 Public)
            DErr st2 sev es => pure (DErr st2 sev es)
          else do
            b <- tapeBoundsIO env.tape pPub
            fatalLocMsg b
              #""public" keyword by itself is not an export modifier, did you mean "public export"?"#
              env st1
    else if t == TOK_KW_EXPORT then
      case !(stepToken env st) of
        DOk lt st1 _ => pure (DOk lt st1 Export)
        DErr st1 sev es => pure (DErr st1 sev es)
    else if t == TOK_KW_PRIVATE then
      case !(stepToken env st) of
        DOk lt st1 _ => pure (DOk lt st1 Private)
        DErr st1 sev es => pure (DErr st1 sev es)
    else failExp (ExpKw KwPublic) env st

export
parseVisibility : PRead -> PState rem -> IO (PRes False rem (WithDefault Visibility Private))
parseVisibility env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_KW_PUBLIC || t == TOK_KW_EXPORT || t == TOK_KW_PRIVATE then
    case !(parseVisOption env st) of
      DOk lt st1 v => pure (DOk (stepWeaken lt) st1 (specified v))
      DErr st1 sev es => pure (DErr st1 sev es)
    else pure (DOk StepSame st defaulted)

export
parseExportVisibility : PRead -> PState rem -> IO (PRes False rem (WithDefault Visibility Export))
parseExportVisibility env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_KW_PUBLIC || t == TOK_KW_EXPORT || t == TOK_KW_PRIVATE then
    case !(parseVisOption env st) of
      DOk lt st1 v => pure (DOk (stepWeaken lt) st1 (specified v))
      DErr st1 sev es => pure (DErr st1 sev es)
    else pure (DOk StepSame st defaulted)

export
parseWithFlags : PRead -> {0 bound, rem : Nat} -> (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) -> PState rem -> IO (PRes False rem (List WithFlag))
parseWithFlags env acc@(Access rec) le st =
  parseMany acc le st (\_, s =>
    case !(parsePragma KwSyntactic env s) of
      DOk lt s1 () => pure (DOk lt s1 Syntactic)
      DErr s1 sev es => pure (DErr s1 sev es))

export
mkTyConType : OriginDesc -> FC -> List (WithBounds Name) -> PTerm
mkTyConType fname fc params =
  let ty = PType (virtualiseFC fc) in
  foldr (\x, acc => PPi (boundToFC fname x) top Explicit Nothing ty acc) ty params

export
conArg : WithFC ArgType -> Maybe (FC, PiInfo PTerm, PTerm)
conArg (MkFCVal fc (UnnamedExpArg x))  = Just (fc, Explicit, x)
conArg (MkFCVal fc (UnnamedAutoArg x)) = Just (fc, AutoImplicit, x)
conArg _                               = Nothing

export
mkDataConType : PTerm -> List (FC, PiInfo PTerm, PTerm) -> PTerm
mkDataConType ret args =
  foldr (\(fc, info, x), acc => PPi fc top info Nothing x acc) ret args

export
parseDataOpt : PRead -> {0 bound, rem : Nat} -> (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem DataOpt)
parseDataOpt env acc@(Access rec) le st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t /= TOK_IDENT then failExp (ExpKnown KnoHints) env st
    else do
      ax <- tapeAuxIO env.tape pos
      let i = tapeIdent env ax
      if i == known KnoHints then stepV NoHints st
        else if i == known KuniqueSearch then stepV UniqueSearch st
        else if i == known Kexternal then stepV External st
        else if i == known KnoNewtype then stepV NoNewtype st
        else if i == known Ksearch then
          case !(withBounds env st (stepToken env)) of
            DErr st1 sev es => pure (DErr st1 sev es)
            DOk lt1 st1 b =>
              case !(mustWorkBecause b.bounds "Expected list of determining parameters" env st1
                       (\s => parseSome acc (transitive (stepLte lt1) le) s (\_, s' => parseName env s'))) of
                DOk lt2 st2 det => pure (DOk (stepAdd lt1 lt2) st2 (SearchBy det))
                DErr st2 sev es => pure (DErr st2 sev es)
        else failExp (ExpKnown KnoHints) env st
  where
    stepV : DataOpt -> PState rem -> IO (PRes True rem DataOpt)
    stepV v s = case !(stepToken env s) of
      DOk lt s1 _ => pure (DOk lt s1 v)
      DErr s1 sev es => pure (DErr s1 sev es)

export
parseDataOpts : PRead -> {0 bound, rem : Nat} -> (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) -> PState rem -> IO (PRes False rem (List DataOpt))
parseDataOpts env acc@(Access rec) le st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t /= TOK_SYM_BRACKET then pure (DOk StepSame st [])
    else
      optWith [] st (\s =>
        case !(stepToken env s) of
          DErr s1 sev es => pure (DErr s1 sev es)
          DOk lt1 s1 _ =>
            case !(parseSepBy1 acc (transitive (stepLte lt1) le) s1 (expectSym SymComma env)
                     (\leStep, s' => parseDataOpt env (rec _ (ltLe leStep (transitive (stepLt lt1) le))) reflexive s')) of
              DErr s2 sev es => pure (DErr s2 sev es)
              DOk lt2 s2 opts =>
                case !(expectSym SymBracketClose env s2) of
                  DOk lt3 s3 () =>
                    pure (DOk (stepAdd (stepAdd lt1 lt2) lt3)
                              s3 (forget opts))
                  DErr s3 sev es => pure (DErr s3 sev es))

export
parseOnOff : PRead -> PState rem -> IO (PRes True rem Bool)
parseOnOff env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_IDENT then do
    ax <- tapeAuxIO env.tape pos
    let i = tapeIdent env ax
    if i == known Kon then
      case !(stepToken env st) of
        DOk lt st1 _ => pure (DOk lt st1 True)
        DErr st1 sev es => pure (DErr st1 sev es)
      else if i == known Koff then
        case !(stepToken env st) of
          DOk lt st1 _ => pure (DOk lt st1 False)
          DErr st1 sev es => pure (DErr st1 sev es)
      else failMsg "expected 'on' or 'off'" env st
    else failMsg "expected 'on' or 'off'" env st

export
parseExtension : PRead -> PState rem -> IO (PRes True rem LangExt)
parseExtension env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_IDENT then do
    ax <- tapeAuxIO env.tape pos
    if tapeIdent env ax == known KElabReflection then
      case !(stepToken env st) of
        DOk lt st1 _ => pure (DOk lt st1 ElabReflection)
        DErr st1 sev es => pure (DErr st1 sev es)
      else failMsg "expected 'ElabReflection'" env st
    else failMsg "expected 'ElabReflection'" env st

export
parseLogLevel : PRead -> PState rem -> IO (PRes True rem (Maybe LogLevel))
parseLogLevel env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_IDENT then do
    ax <- tapeAuxIO env.tape pos
    if tapeIdent env ax == known Koff then
      case !(stepToken env st) of
        DOk lt st1 _ => pure (DOk lt st1 Nothing)
        DErr st1 sev es => pure (DErr st1 sev es)
      else parseTopicAndInt
    else parseTopicAndInt
  where
    parseTopicAndInt : IO (PRes True rem (Maybe LogLevel))
    parseTopicAndInt =
      case !(optMaybe st (parseSimpleStr env)) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk le1 st1 mTopic =>
          case !(parseIntLit env st1) of
            DOk lt2 st2 lvl =>
              let topic = map (split ('.' ==)) mTopic in
              pure (DOk (stepAdd le1 lt2) st2 (Just (mkLogLevel' topic (fromInteger lvl))))
            DErr st2 sev es =>
              -- Match old fallback message if topic was absent and int failed
              if isNothing mTopic then failMsg "expected a log level" env st2 else pure (DErr st2 sev es)

export
parseFix : PRead -> PState rem -> IO (PRes True rem Fixity)
parseFix env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_KW_INFIXL then stepV InfixL st
    else if t == TOK_KW_INFIXR then stepV InfixR st
    else if t == TOK_KW_INFIX then stepV Infix st
    else if t == TOK_KW_PREFIX then stepV Prefix st
    else failExp (ExpKw KwInfixl) env st
  where
    stepV : Fixity -> PState rem -> IO (PRes True rem Fixity)
    stepV fx s = case !(stepToken env s) of
      DOk lt s1 _ => pure (DOk lt s1 fx)
      DErr s1 sev es => pure (DErr s1 sev es)

export
parseOpBindingKw : PRead -> PState rem -> IO (PRes False rem BindingModifier)
parseOpBindingKw env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_KW_AUTOBIND then
    case !(stepToken env st) of
      DOk lt st1 _ => pure (DOk (stepWeaken lt) st1 Autobind)
      DErr st1 sev es => pure (DErr st1 sev es)
    else if t == TOK_KW_TYPEBIND then
      case !(stepToken env st) of
        DOk lt st1 _ => pure (DOk (stepWeaken lt) st1 Typebind)
        DErr st1 sev es => pure (DErr st1 sev es)
    else pure (DOk StepSame st NotBinding)

export
parseRecordConstructor : PRead -> {0 bound, rem : Nat} -> (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem (WithDocFC Name))
parseRecordConstructor env acc@(Access rec) le st =
  case !(parseOptDocumentation env acc le st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk le1 st1 doc =>
      case !(parseExactIdent Kconstructor env st1) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk lt2 st2 () =>
          case !(mustWorkIO (withFC env st2 (parseDataConName env))) of
            DErr st3 sev es => pure (DErr st3 sev es)
            DOk lt3 st3 nm =>
              pure (DOk (stepAdd (stepAdd le1 lt2) lt3) st3 (doc :+ nm))

export
parseFixDeclBody : WithDefault Visibility Export -> BindingModifier ->
                   PRead -> {0 bound, rem : Nat} -> (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
                   PState rem -> IO (PRes True rem PDecl)
parseFixDeclBody vis binding env acc@(Access rec) le st =
  case !(withFC env st (\s =>
         case !(parseFix env s) of
           DErr s1 sev es => pure (DErr s1 sev es)
           DOk lt1 s1 fx =>
             let s1c = commitSt s1 in
             case !(parseIntLit env s1c) of
               DErr s2 sev es => pure (DErr s2 sev es)
               DOk lt2 s2 prec =>
                 let 0 lt12 = stepAdd lt1 lt2 in
                 case !(parseSepBy1 acc (transitive (stepLte lt12) le) s2 (expectSym SymComma env)
                          (\_, s' => parseIOperator env s')) of
                   DErr s3 sev es => pure (DErr s3 sev es)
                   DOk lt3 s3 ops =>
                     pure (DOk (stepAdd lt12 lt3) s3
                               (MkPFixityData vis binding fx (fromInteger prec) ops)))) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt st1 b => pure (DOk lt st1 (MkFCVal b.fc (PFixity b.val)))

export
parseImport : IndentInfo -> PRead -> PState rem -> IO (PRes True rem Import)
parseImport indents env st =
  case !(withBounds env st (\s =>
         case !(expectKw KwImport env s) of
           DErr s1 sev es => pure (DErr s1 sev es)
           DOk lt1 s1 () =>
             case !(optWith False s1 (\s' =>
                    case !(expectKw KwPublic env s') of
                      DOk lt s'' () => pure (DOk lt s'' True)
                      DErr s'' sev es => pure (DErr s'' sev es))) of
               DErr s2 sev es => pure (DErr s2 sev es)
               DOk le2 s2 reexp =>
                 case !(mustWorkIO (parseModuleIdent env s2)) of
                   DErr s3 sev es => pure (DErr s3 sev es)
                   DOk lt3 s3 ns =>
                     let 0 lt123 = stepAdd (stepAdd lt1 le2) lt3 in
                     case !(optWith (miAsNamespace ns) s3 (\s' =>
                            case !(parseExactIdent Kas env s') of
                              DErr s'' sev es => pure (DErr s'' sev es)
                              DOk lt4 s'' () =>
                                case !(mustWorkIO (parseNamespaceId env s'')) of
                                  DOk lt5 s''' nsAs => pure (DOk (stepAdd lt4 lt5) s''' nsAs)
                                  DErr s''' sev es => pure (DErr s''' sev es))) of
                       DOk le4 s4 nsAs =>
                         pure (DOk (stepAdd lt123 le4) s4 (reexp, ns, nsAs))
                       DErr s4 sev es => pure (DErr s4 sev es))) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt st1 b =>
      case !(checkAtEnd indents env st1) of
        DCErr st2 sev es => pure (DErr st2 sev es)
        DCOk st2 =>
          let (reexp, ns, nsAs) = b.val in
          pure (DOk lt st2 (MkImport (boundToFC env.origin b) reexp ns nsAs))

export
parseModuleHead : PRead -> {0 bound, rem : Nat} -> (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) -> PState rem -> IO (PRes False rem Module)
parseModuleHead env acc@(Access rec) le st =
  case !(withBounds0 env st (\s =>
         case !(parseOptDocumentation env acc le s) of
           DErr s1 sev es => pure (DErr s1 sev es)
           DOk le1 s1 doc =>
             case !(optWith (nsAsModuleIdent mainNS) s1 (\s' =>
                    case !(expectKw KwModule env s') of
                      DErr s'' sev es => pure (DErr s'' sev es)
                      DOk ltM s'' () =>
                        case !(mustWorkIO (parseModuleIdent env s'')) of
                          DOk ltId s''' mid => pure (DOk (stepAdd ltM ltId) s''' mid)
                          DErr s''' sev es => pure (DErr s''' sev es))) of
               DErr s2 sev es => pure (DErr s2 sev es)
               DOk le2 s2 nspace =>
                 let 0 le12 = stepAdd le1 le2 in
                 case !(parseBlock env acc (transitive (stepLte le12) le) s2 (\ind, _, s' => parseImport ind env s')) of
                   DOk le3 s3 imps =>
                     pure (DOk (stepAdd le12 le3) s3 (doc, nspace, imps))
                   DErr s3 sev es => pure (DErr s3 sev es))) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk le st1 b =>
      let (doc, nspace, imps) = b.val in
      pure (DOk le st1 (MkModule (boundToFC env.origin b) nspace imps doc []))

export
parseAtom : PRead -> PState rem -> IO (PRes True rem PTerm)
parseAtom env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_IDENT then do
    ax <- tapeAuxIO env.tape pos
    let i = tapeIdent env ax
    if i == known KType then
      case !(stepToken env st) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt st1 _ => do
          fc <- tokFCIO env pos
          pure (DOk lt st1 (PType fc))
      else do
        tNext <- tapeTagIO env.tape (pos + 1)
        if tNext == TOK_SYM_DOT_PAREN then
          -- Qualified operator `Foo.(+)`
          case !(parseName env st) of
            DOk lt s1 nm => do
              fc <- spanFCIO env pos (dsPos s1)
              pure (DOk lt s1 (PRef fc nm))
            DErr s1 sev es => pure (DErr s1 sev es)
          else if not (isReservedName i) then
            -- Fast path (98% of all atoms!): plain non-reserved identifier, zero `alt`/`saveMark`!
            case !(stepToken env st) of
              DErr st1 sev es => pure (DErr st1 sev es)
              DOk lt st1 _ => do
                fc <- tokFCIO env pos
                pure (DOk lt st1 (PRef fc (UN (Basic i))))
          else
            -- Reserved identifier: primitive type (`Int`, `String`, ...) or `Lazy`/`Inf`/`Force`/`Delay`
            case !(parseConstant env st) of
              DOk lt s1 c => do
                fc <- spanFCIO env pos (dsPos s1)
                pure (DOk lt s1 (PPrimVal fc c))
              DErr s1 sev es => do
                -- Match old error list when a non-constant reserved ident (`Lazy`, etc.) fails `atom`
                b <- tapeBoundsIO env.tape pos
                pure (DErr s1 sev (MkPError (ExpCantUseReservedName i) b ::: forget es))
    else if t == TOK_DOT_SEP || t == TOK_SYM_PAREN then
      case !(parseName env st) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt st1 nm => do
          fc <- spanFCIO env pos (dsPos st1)
          pure (DOk lt st1 (PRef fc nm))
    else if t == TOK_SMALL_INT || t == TOK_BIG_INT || t == TOK_DOUBLE || t == TOK_CHAR then
      case !(parseConstant env st) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt st1 c => do
          fc <- spanFCIO env pos (dsPos st1)
          pure (DOk lt st1 (PPrimVal fc c))
    else if t == TOK_SYM_UNDERSCORE then
      case !(stepToken env st) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt st1 _ => do
          fc <- tokFCIO env pos
          pure (DOk lt st1 (PImplicit fc))
    else if t == TOK_SYM_QUESTION then
      case !(stepToken env st) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt st1 _ => do
          fc <- tokFCIO env pos
          pure (DOk lt st1 (PInfer fc))
    else if t == TOK_HOLE then do
      ax <- tapeAuxIO env.tape pos
      let h = tapeIdent env ax
      case !(stepToken env st) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt st1 _ => do
          fc <- tokFCIO env pos
          pure (DOk lt st1 (PHole fc h))
    else if t == TOK_PRAGMA then do
      rawAx <- tapeAuxIO env.tape pos
      let ax = cast {to = Int} rawAx
      if ax == pragmaTag KwMkWorld then
        case !(parsePragma KwMkWorld env st) of
          DErr st1 sev es => pure (DErr st1 sev es)
          DOk lt st1 () => do
            fc <- tokFCIO env pos
            pure (DOk lt st1 (PPrimVal fc WorldVal))
        else if ax == pragmaTag KwWorld then
          case !(parsePragma KwWorld env st) of
            DErr st1 sev es => pure (DErr st1 sev es)
            DOk lt st1 () => do
              fc <- tokFCIO env pos
              pure (DOk lt st1 (PPrimVal fc (PrT WorldType)))
        else if ax == pragmaTag KwSearch then
          case !(parsePragma KwSearch env st) of
            DErr st1 sev es => pure (DErr st1 sev es)
            DOk lt st1 () => do
              fc <- tokFCIO env pos
              pure (DOk lt st1 (PSearch fc))
        else failExp ExpConstant env st
    else failExp ExpConstant env st

------------------------------------------------------------------------------
-- Mutually-recursive direct-style expression, clause, and declaration parsers
-- (100% total via erased `(0 acc : Accessible LT rem)`, zero Box/fixpoint!)
------------------------------------------------------------------------------

export
isFnDirectOptPragma : Int -> Bool
isFnDirectOptPragma tag =
     tag == pragmaTag KwHint
  || tag == pragmaTag KwGlobalHint
  || tag == pragmaTag KwDefaultHint
  || tag == pragmaTag KwInline
  || tag == pragmaTag KwUnsafe
  || tag == pragmaTag KwNoInline
  || tag == pragmaTag KwDeprecate
  || tag == pragmaTag KwTCInline
  || tag == pragmaTag KwExtern
  || tag == pragmaTag KwMacro
  || tag == pragmaTag KwSpec
  || tag == pragmaTag KwForeign

export
isVisOptStart : PRead -> Int -> IO Bool
isVisOptStart env pos = do
  t <- tapeTagIO env.tape pos
  if    t == TOK_KW_PUBLIC || t == TOK_KW_EXPORT || t == TOK_KW_PRIVATE
     || t == TOK_KW_PARTIAL || t == TOK_KW_TOTAL || t == TOK_KW_COVERING
    then pure True
    else if t == TOK_PRAGMA then do
      ax <- tapeAuxIO env.tape pos
      pure (isFnDirectOptPragma (cast ax))
    else pure False

export
getVisibilityFrom : Maybe Visibility -> List VisOptItem -> Either String Visibility
getVisibilityFrom Nothing  []                = Right Private
getVisibilityFrom (Just v) []                = Right v
getVisibilityFrom Nothing  (VisItem v :: xs) = getVisibilityFrom (Just v) xs
getVisibilityFrom (Just _) (VisItem _ :: _)  = Left "Multiple visibility modifiers"
getVisibilityFrom mv       (_ :: xs)         = getVisibilityFrom mv xs

export
extractOpts : List VisOptItem -> List PFnOpt
extractOpts [] = []
extractOpts (VisItem _ :: xs) = extractOpts xs
extractOpts (TotItem t :: xs) = IFnOpt (Totality t) :: extractOpts xs
extractOpts (OptItem o :: xs) = o :: extractOpts xs

-- Extract `(WithDefault Visibility Private, Maybe TotalReq)` if `visOpts` matches `dataVisOpt`.
export
extractDataVisOpt : List VisOptItem -> Maybe (WithDefault Visibility Private, Maybe TotalReq)
extractDataVisOpt [] = Just (defaulted, Nothing)
extractDataVisOpt [VisItem v] = Just (specified v, Nothing)
extractDataVisOpt [TotItem t] = Just (defaulted, Just t)
extractDataVisOpt [VisItem v, TotItem t] = Just (specified v, Just t)
extractDataVisOpt [TotItem t, VisItem v] = Just (specified v, Just t)
extractDataVisOpt _ = Nothing

-- Helper for `getInitRange`
export
getInitRange : List (WithBounds PTerm) -> Either String (PTerm, Maybe PTerm)
getInitRange [x]    = Right (x.val, Nothing)
getInitRange [x, y] = Right (x.val, Just y.val)
getInitRange _      = Left "Invalid list range syntax"

export
parseFnDirectOpt : PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
                   PState rem -> IO (PRes True rem PFnOpt)
parseFnDirectOpt env rec le st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t /= TOK_PRAGMA then failExp (ExpPragma KwHint) env st
    else do
      rawPt <- tapeAuxIO env.tape pos
      let pt = cast {to = Int} rawPt
      if pt == pragmaTag KwHint then emitOpt KwHint False (Hint True) st
        else if pt == pragmaTag KwGlobalHint then emitOpt KwGlobalHint False (GlobalHint False) st
        else if pt == pragmaTag KwDefaultHint then emitOpt KwDefaultHint False (GlobalHint True) st
        else if pt == pragmaTag KwInline then emitOpt KwInline True Inline st
        else if pt == pragmaTag KwUnsafe then emitOpt KwUnsafe True Unsafe st
        else if pt == pragmaTag KwNoInline then emitOpt KwNoInline True NoInline st
        else if pt == pragmaTag KwDeprecate then emitOpt KwDeprecate True Deprecate st
        else if pt == pragmaTag KwTCInline then emitOpt KwTCInline True TCInline st
        else if pt == pragmaTag KwExtern then emitOpt KwExtern False ExternFn st
        else if pt == pragmaTag KwMacro then emitOpt KwMacro False Macro st
        else if pt == pragmaTag KwSpec then
          case !(parsePragma KwSpec env st) of
            DErr st1 sev es => pure (DErr st1 sev es)
            DOk lt1 st1 () =>
              case !(parseSepBy rec.acc (transitive (stepLte lt1) le) st1 (expectSym SymComma env) (\_, s => parseName env s)) of
                DErr st2 sev es => pure (DErr st2 sev es)
                DOk le2 st2 ns => pure (DOk (stepAdd lt1 le2) st2 (IFnOpt (SpecArgs ns)))
        else if pt == pragmaTag KwForeign then
          case !(parsePragma KwForeign env st) of
            DErr st1 sev es => pure (DErr st1 sev es)
            DOk lt1 st1 () =>
              case !(parseBlock env rec.acc (transitive (stepLte lt1) le) st1 (\ind, leStep, s => callExpr rec env (ltLe leStep (transitive (stepLt lt1) le)) pdef ind s)) of
                DErr st2 sev es => pure (DErr st2 sev es)
                DOk le2 st2 cs => pure (DOk (stepAdd lt1 le2) st2 (PForeign cs))
        else failExp (ExpPragma KwHint) env st
  where
    emitOpt : KwPragma -> Bool -> FnOpt' Name -> PState rem -> IO (PRes True rem PFnOpt)
    emitOpt kw doCommit opt s =
      case !(parsePragma kw env s) of
        DErr s1 sev es => pure (DErr s1 sev es)
        DOk lt s1 () =>
          pure (DOk lt (case doCommit of { True => commitSt s1; False => s1 }) (IFnOpt opt))

export
parseVisOpt : PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
              PState rem -> IO (PRes True rem VisOptItem)
parseVisOpt env rec le st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_KW_PUBLIC || t == TOK_KW_EXPORT || t == TOK_KW_PRIVATE then
    case !(parseVisOption env st) of
      DOk lt st1 v => pure (DOk lt st1 (VisItem v))
      DErr st1 sev es => pure (DErr st1 sev es)
    else if t == TOK_KW_PARTIAL || t == TOK_KW_TOTAL || t == TOK_KW_COVERING then
      case !(parseTotalityOpt env st) of
        DErr st1 sev es => pure (DErr st1 sev es)
        DOk lt st1 tot => pure (DOk lt st1 (TotItem tot))
    else
      case !(parseFnDirectOpt env rec le st) of
        DOk lt st1 opt => pure (DOk lt st1 (OptItem opt))
        DErr st1 sev es => pure (DErr st1 sev es)


export
parseBuiltinDecl : PRead -> PState rem -> IO (PRes True rem PDeclNoFC)
parseBuiltinDecl env st =
  case !(parsePragma KwBuiltin env st) of
    DErr st1 sev es => pure (DErr st1 sev es)
    DOk lt1 st1 () =>
      case !(parseBuiltinType env st1) of
        DErr st2 sev es => pure (DErr st2 sev es)
        DOk lt2 st2 bt =>
          case !(parseName env st2) of
            DOk lt3 st3 nm => pure (DOk (stepAdd (stepAdd lt1 lt2) lt3) st3 (PBuiltin bt nm))
            DErr st3 sev es => pure (DErr st3 sev es)


export %inline
wrapDeclared : Int -> PRead -> PRes True rem PDeclNoFC -> IO (PRes True rem PDecl)
wrapDeclared sPos env (DErr st sev es) = pure (DErr st sev es)
wrapDeclared sPos env (DOk lt st d) = do
  fc <- spanFCIO env sPos (dsPos st)
  pure (DOk lt st (MkFCVal fc d))
