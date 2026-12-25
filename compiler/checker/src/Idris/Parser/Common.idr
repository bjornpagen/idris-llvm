-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Shared parser types, recursive non-terminal dispatch (`NT`/`Rec`), and
||| non-recursive leaf/header/pragma helpers for the direct-style Idris 2 parser.
module Idris.Parser.Common

import public Idris.Syntax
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

------------------------------------------------------------------------------
-- Sequencing: every production below is a chain of these
------------------------------------------------------------------------------

||| The next step of a production that has already made the progress `seen`.
||| The rest of the production gets the progress made in all; an error ends it.
||| A production names each new state `st`, so that no step can read an old one.
export %inline
andThen : {0 c0, c1 : Bool} -> {0 mid, rem : Nat} -> (0 seen : Step c0 mid rem) -> IO (PRes c1 mid a) ->
          ({0 r : Nat} -> (0 _ : Step (c0 || c1) r rem) -> PState r -> a -> IO (PRes c rem b)) ->
          IO (PRes c rem b)
andThen seen act rest = case !act of
  DOk step st v => rest (stepAdd seen step) st v
  DErr st sev es => pure (DErr st sev es)

||| A layout check between two steps: it moves nothing.
export %inline
andCheck : IO (PCheck mid) -> (PState mid -> IO (PRes c rem b)) -> IO (PRes c rem b)
andCheck act rest = case !act of
  DCOk st => rest st
  DCErr st sev es => pure (DErr st sev es)

export %inline
mapRes : (a -> b) -> IO (PRes c rem a) -> IO (PRes c rem b)
mapRes f act = case !act of
  DOk step st v => pure (DOk step st (f v))
  DErr st sev es => pure (DErr st sev es)

||| What `mk` makes of the value of a step from `st` and of the place it was read from.
export %inline
located : PRead -> PState rem -> (FC -> a -> b) -> IO (PRes c rem a) -> IO (PRes c rem b)
located env st mk act =
  let start = dsPos st in
  case !act of
    DOk step st1 v => do
      fc <- spanFCIO env start (dsPos st1)
      pure (DOk step st1 (mk fc v))
    DErr st1 sev es => pure (DErr st1 sev es)

||| Take one token, which stands for `v`.
export %inline
tokenAs : a -> PRead -> PState rem -> IO (PRes True rem a)
tokenAs v env st = mapRes (const v) (stepToken env st)

||| The known word the next token is, if it is one.
export
knownHere : PRead -> PState rem -> IO (Maybe Known)
knownHere env st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t /= TOK_IDENT then pure Nothing
    else do
      ax <- tapeAuxIO env.tape (dsPos st)
      pure (knownOf (tapeIdent env ax))

||| The pragma the next token is, if it is one.
export
pragmaHere : PRead -> PState rem -> IO (Maybe KwPragma)
pragmaHere env st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t /= TOK_PRAGMA then pure Nothing
    else do
      ax <- tapeAuxIO env.tape (dsPos st)
      pure (pragmaAt (cast ax))

%inline
enclosed : Reserved -> Reserved -> PRead -> PState rem ->
           ({0 r : Nat} -> (0 lt : LT r rem) -> PState r -> IO (PRes True r a)) ->
           IO (PRes True rem a)
enclosed opening closing env st p =
  andThen StepSame (expectSym opening env st) $ \lt, st, _ =>
  andThen lt (p (stepLt lt) st) $ \lt, st, v =>
  andThen lt (expectSym closing env st) $ \lt, st, _ =>
  pure (DOk lt st v)

-- Wrap `p` in `(` ... `)`
export
parens : PRead -> PState rem ->
         ({0 r : Nat} -> (0 lt : LT r rem) -> PState r -> IO (PRes True r a)) ->
         IO (PRes True rem a)
parens = enclosed SymParen SymParenClose

-- Wrap `p` in `{` ... `}`
export
curly : PRead -> PState rem ->
        ({0 r : Nat} -> (0 lt : LT r rem) -> PState r -> IO (PRes True r a)) ->
        IO (PRes True rem a)
curly = enclosed SymBrace SymBraceClose

export
parseSimpleNamedArg : PRead -> PState rem -> IO (PRes True rem Ident)
parseSimpleNamedArg env st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_SYM_PAREN
    then parens env st (\_, s => parseUnqualOpName env s)
    else parseUnqualifiedName env st

export
commitKeyword : IndentInfo -> Keyword -> PRead -> PState rem -> IO (PRes True rem ())
commitKeyword indents req env st =
  andCheck (mustContinue indents (Just (keywordText req)) env st) $ \st =>
  andThen StepSame (mustWorkIO (expectKw req env st)) $ \lt, st, _ =>
  andCheck (mustContinue indents Nothing env st) $ \st =>
  pure (DOk lt st ())

export
commitSymbol : Reserved -> PRead -> PState rem -> IO (PRes True rem ())
commitSymbol req env st = mustWorkIO (expectSym req env st)

export
continueWith : IndentInfo -> Reserved -> PRead -> PState rem -> IO (PRes True rem ())
continueWith indents req env st =
  andCheck (mustContinue indents (Just (reservedText req)) env st) (expectSym req env)

export
parseIOperator : PRead -> PState rem -> IO (PRes True rem OpStr)
parseIOperator env st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_SYMBOL then mapRes OpSymbols (parseOperator env st)
    else if t == TOK_SYM_BACKQUOTE then
      mapRes Backticked (enclosed SymBackquote SymBackquote env st (\_, s => parseName env s))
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
relocateLHS vfc (f, args) = (PRelocated vfc f, map (mapSnd (PRelocated vfc)) args)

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
parseDebugString env st = mapRes literal (parseDebugInfo env st)
  where
    literal : (DebugInfo, Bounds) -> PTerm
    literal (di, bnds) =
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
      in PPrimVal fc (Str str)

export
parseTotalityOpt : PRead -> PState rem -> IO (PRes True rem TotalReq)
parseTotalityOpt env st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_KW_PARTIAL then tokenAs PartialOK env st
    else if t == TOK_KW_TOTAL then tokenAs Total env st
    else if t == TOK_KW_COVERING then tokenAs CoveringOnly env st
    else failExp (ExpKw KwPartial) env st

export
parseMultiplicity : PRead -> PState rem -> IO (PRes False rem RigCount)
parseMultiplicity env st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t /= TOK_SMALL_INT && t /= TOK_BIG_INT then pure (DOk StepSame st top)
    else
      andThen StepSame (parseIntLit env st) $ \lt, st, v =>
      if v == 0 then pure (DOk (stepWeaken lt) st erased)
        else if v == 1 then pure (DOk (stepWeaken lt) st linear)
        else failMsg "Invalid multiplicity (must be 0 or 1)" env st

export
parseBindSymbol : PRead -> PState rem -> IO (PRes True rem (PiInfo PTerm))
parseBindSymbol env st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_SYM_ARROW then tokenAs Explicit env st
    else if t == TOK_SYM_FAT_ARROW then tokenAs AutoImplicit env st
    else failExp (ExpSym SymArrow) env st

export
isValidPatternVar : Name -> Bool
isValidPatternVar (UN Underscore) = True
isValidPatternVar (UN (Basic i))  = identClass i == Lower
isValidPatternVar _               = False

export
parseVisOption : PRead -> PState rem -> IO (PRes True rem Visibility)
parseVisOption env st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_KW_PUBLIC then
    andThen StepSame (stepToken env st) $ \lt, st, pPub => do
    t2 <- tapeTagIO env.tape (pPub + 1)
    if t2 == TOK_KW_EXPORT then
      andThen lt (stepToken env st) $ \lt, st, _ => pure (DOk lt st Public)
      else do
        b <- tapeBoundsIO env.tape pPub
        fatalLocMsg b
          #""public" keyword by itself is not an export modifier, did you mean "public export"?"#
          env st
    else if t == TOK_KW_EXPORT then tokenAs Export env st
    else if t == TOK_KW_PRIVATE then tokenAs Private env st
    else failExp (ExpKw KwPublic) env st

export
parseWithFlags : PRead -> {0 bound, rem : Nat} -> (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) -> PState rem -> IO (PRes False rem (List WithFlag))
parseWithFlags env acc le st =
  parseMany acc le st (\_, s => mapRes (const Syntactic) (parsePragma KwSyntactic env s))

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
parseDataOpt env acc le st =
  case !(knownHere env st) of
    Just KnoHints      => tokenAs NoHints env st
    Just KuniqueSearch => tokenAs UniqueSearch env st
    Just Kexternal     => tokenAs External env st
    Just KnoNewtype    => tokenAs NoNewtype env st
    Just Ksearch =>
      andThen StepSame (withBounds env st (stepToken env)) $ \lt, st, b =>
      andThen lt (mustWorkBecause b.bounds "Expected list of determining parameters" env st
                   (\s => parseSome acc (transitive (stepLte lt) le) s (\_, s' => parseName env s'))) $ \lt, st, det =>
      pure (DOk lt st (SearchBy det))
    _ => failExp (ExpKnown KnoHints) env st

export
parseDataOpts : PRead -> {0 bound, rem : Nat} -> (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) -> PState rem -> IO (PRes False rem (List DataOpt))
parseDataOpts env acc le st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t /= TOK_SYM_BRACKET then pure (DOk StepSame st [])
    else
      optWith [] st (\s =>
        mapRes forget $ enclosed SymBracket SymBracketClose env s $ \lt, s =>
          parseSepBy1 acc (transitive (lteSuccLeft lt) le) s (expectSym SymComma env)
            (\leStep, s' => parseDataOpt env acc (transitive leStep (transitive (lteSuccLeft lt) le)) s'))

export
parseOnOff : PRead -> PState rem -> IO (PRes True rem Bool)
parseOnOff env st =
  case !(knownHere env st) of
    Just Kon  => tokenAs True env st
    Just Koff => tokenAs False env st
    _         => failMsg "expected 'on' or 'off'" env st

export
parseExtension : PRead -> PState rem -> IO (PRes True rem LangExt)
parseExtension env st =
  case !(knownHere env st) of
    Just KElabReflection => tokenAs ElabReflection env st
    _                    => failMsg "expected 'ElabReflection'" env st

export
parseLogLevel : PRead -> PState rem -> IO (PRes True rem (Maybe LogLevel))
parseLogLevel env st =
  case !(knownHere env st) of
    Just Koff => tokenAs Nothing env st
    _ =>
      andThen StepSame (optMaybe st (parseSimpleStr env)) $ \le, st, mTopic =>
      case !(parseIntLit env st) of
        DOk lt st lvl =>
          let topic = map (split ('.' ==)) mTopic in
          pure (DOk (stepAdd le lt) st (Just (mkLogLevel' topic (fromInteger lvl))))
        DErr st sev es =>
          -- Match old fallback message if topic was absent and int failed
          if isNothing mTopic then failMsg "expected a log level" env st else pure (DErr st sev es)

export
parseFix : PRead -> PState rem -> IO (PRes True rem Fixity)
parseFix env st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_KW_INFIXL then tokenAs InfixL env st
    else if t == TOK_KW_INFIXR then tokenAs InfixR env st
    else if t == TOK_KW_INFIX then tokenAs Infix env st
    else if t == TOK_KW_PREFIX then tokenAs Prefix env st
    else failExp (ExpKw KwInfixl) env st

export
parseOpBindingKw : PRead -> PState rem -> IO (PRes False rem BindingModifier)
parseOpBindingKw env st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_KW_AUTOBIND then
    andThen StepSame (stepToken env st) $ \lt, st, _ => pure (DOk (stepWeaken lt) st Autobind)
    else if t == TOK_KW_TYPEBIND then
      andThen StepSame (stepToken env st) $ \lt, st, _ => pure (DOk (stepWeaken lt) st Typebind)
    else pure (DOk StepSame st NotBinding)

export
parseRecordConstructor : PRead -> {0 bound, rem : Nat} -> (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) -> PState rem -> IO (PRes True rem (WithDocFC Name))
parseRecordConstructor env acc le st =
  andThen StepSame (parseOptDocumentation env acc le st) $ \lt, st, doc =>
  andThen lt (parseExactIdent Kconstructor env st) $ \lt, st, _ =>
  andThen lt (mustWorkIO (withFC env st (parseDataConName env))) $ \lt, st, nm =>
  pure (DOk lt st (doc :+ nm))

export
parseFixDeclBody : WithDefault Visibility Export -> BindingModifier ->
                   PRead -> {0 bound, rem : Nat} -> (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
                   PState rem -> IO (PRes True rem PDecl)
parseFixDeclBody vis binding env acc le st =
  located env st (\fc, fixity => MkFCVal fc (PFixity fixity)) $
    andThen StepSame (parseFix env st) $ \lt, st, fx =>
    andThen lt (parseIntLit env (commitSt st)) $ \lt, st, prec =>
    andThen lt (parseSepBy1 acc (transitive (stepLte lt) le) st (expectSym SymComma env)
                 (\_, s => parseIOperator env s)) $ \lt, st, ops =>
    pure (DOk lt st (MkPFixityData vis binding fx (fromInteger prec) ops))

export
parseImport : IndentInfo -> PRead -> PState rem -> IO (PRes True rem Import)
parseImport indents env st =
  let start = dsPos st in
  andThen StepSame (expectKw KwImport env st) $ \lt, st, _ =>
  andThen lt (optWith False st (\s => mapRes (const True) (expectKw KwPublic env s))) $ \lt, st, reexp =>
  andThen lt (mustWorkIO (parseModuleIdent env st)) $ \lt, st, ns =>
  andThen lt (optWith (miAsNamespace ns) st (\st =>
                andThen StepSame (parseExactIdent Kas env st) $ \lt, st, _ =>
                andThen lt (mustWorkIO (parseNamespaceId env st)) $ \lt, st, nsAs =>
                pure (DOk lt st nsAs))) $ \lt, st, nsAs =>
  andCheck (checkAtEnd indents env st) $ \st => do
  fc <- spanFCIO env start (dsPos st)
  pure (DOk lt st (MkImport fc reexp ns nsAs))

export
parseModuleHead : PRead -> {0 bound, rem : Nat} -> (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) -> PState rem -> IO (PRes False rem Module)
parseModuleHead env acc le st =
  let start = dsPos st in
  andThen StepSame (parseOptDocumentation env acc le st) $ \lt, st, doc =>
  andThen lt (optWith (nsAsModuleIdent mainNS) st (\st =>
                andThen StepSame (expectKw KwModule env st) $ \lt, st, _ =>
                andThen lt (mustWorkIO (parseModuleIdent env st)) $ \lt, st, mid =>
                pure (DOk lt st mid))) $ \lt, st, nspace =>
  andThen lt (parseBlock env acc (transitive (stepLte lt) le) st (\ind, _, s => parseImport ind env s)) $ \lt, st, imps => do
  fc <- spanFCIO env start (dsPos st)
  pure (DOk lt st (MkModule fc nspace imps doc []))

export
parseAtom : PRead -> PState rem -> IO (PRes True rem PTerm)
parseAtom env st = do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_IDENT then do
      ax <- tapeAuxIO env.tape pos
      let i = tapeIdent env ax
      if i == known KType then token PType
        else do
          tNext <- tapeTagIO env.tape (pos + 1)
          if tNext == TOK_SYM_DOT_PAREN then
            -- Qualified operator `Foo.(+)`
            located env st PRef (parseName env st)
            else if not (isReservedName i) then
              -- Fast path (98% of all atoms!): plain non-reserved identifier, zero `alt`/`saveMark`!
              token (\fc => PRef fc (UN (Basic i)))
            else
              -- Reserved identifier: primitive type (`Int`, `String`, ...) or `Lazy`/`Inf`/`Force`/`Delay`
              case !(constant) of
                DErr s1 sev es => do
                  -- Match old error list when a non-constant reserved ident (`Lazy`, etc.) fails `atom`
                  b <- tapeBoundsIO env.tape pos
                  pure (DErr s1 sev (MkPError (ExpCantUseReservedName i) b ::: forget es))
                ok => pure ok
    else if t == TOK_DOT_SEP || t == TOK_SYM_PAREN then located env st PRef (parseName env st)
    else if t == TOK_SMALL_INT || t == TOK_BIG_INT || t == TOK_DOUBLE || t == TOK_CHAR then constant
    else if t == TOK_SYM_UNDERSCORE then token PImplicit
    else if t == TOK_SYM_QUESTION then token PInfer
    else if t == TOK_HOLE then do
      ax <- tapeAuxIO env.tape pos
      token (\fc => PHole fc (tapeIdent env ax))
    else case !(pragmaHere env st) of
      Just KwMkWorld => pragma KwMkWorld (\fc => PPrimVal fc WorldVal)
      Just KwWorld   => pragma KwWorld (\fc => PPrimVal fc (PrT WorldType))
      Just KwSearch  => pragma KwSearch PSearch
      _              => failExp ExpConstant env st
  where
    %inline
    token : (FC -> PTerm) -> IO (PRes True rem PTerm)
    token mk = located env st (\fc, _ => mk fc) (stepToken env st)

    constant : IO (PRes True rem PTerm)
    constant = located env st PPrimVal (parseConstant env st)

    pragma : KwPragma -> (FC -> PTerm) -> IO (PRes True rem PTerm)
    pragma kw mk = located env st (\fc, _ => mk fc) (parsePragma kw env st)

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
parseFnDirectOpt env rec le st =
  case !(pragmaHere env st) of
    Just KwHint        => opt KwHint (Hint True)
    Just KwGlobalHint  => opt KwGlobalHint (GlobalHint False)
    Just KwDefaultHint => opt KwDefaultHint (GlobalHint True)
    Just KwInline      => committed KwInline Inline
    Just KwUnsafe      => committed KwUnsafe Unsafe
    Just KwNoInline    => committed KwNoInline NoInline
    Just KwDeprecate   => committed KwDeprecate Deprecate
    Just KwTCInline    => committed KwTCInline TCInline
    Just KwExtern      => opt KwExtern ExternFn
    Just KwMacro       => opt KwMacro Macro
    Just KwSpec =>
      andThen StepSame (parsePragma KwSpec env st) $ \lt, st, _ =>
      andThen lt (parseSepBy rec.acc (transitive (stepLte lt) le) st (expectSym SymComma env) (\_, s => parseName env s)) $ \lt, st, ns =>
      pure (DOk lt st (IFnOpt (SpecArgs ns)))
    Just KwForeign =>
      andThen StepSame (parsePragma KwForeign env st) $ \lt, st, _ =>
      andThen lt (parseBlock env rec.acc (transitive (stepLte lt) le) st
                   (\ind, leStep, s => callExpr rec env (ltLe leStep (transitive (stepLt lt) le)) pdef ind s)) $ \lt, st, cs =>
      pure (DOk lt st (PForeign cs))
    _ => failExp (ExpPragma KwHint) env st
  where
    opt : KwPragma -> FnOpt' Name -> IO (PRes True rem PFnOpt)
    opt kw o = mapRes (const (IFnOpt o)) (parsePragma kw env st)

    committed : KwPragma -> FnOpt' Name -> IO (PRes True rem PFnOpt)
    committed kw o = andThen StepSame (opt kw o) $ \lt, st, o => pure (DOk lt (commitSt st) o)

export
parseVisOpt : PRead -> {0 bound, rem : Nat} -> Rec bound -> (0 le : LTE rem bound) ->
              PState rem -> IO (PRes True rem VisOptItem)
parseVisOpt env rec le st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_KW_PUBLIC || t == TOK_KW_EXPORT || t == TOK_KW_PRIVATE then
    mapRes VisItem (parseVisOption env st)
    else if t == TOK_KW_PARTIAL || t == TOK_KW_TOTAL || t == TOK_KW_COVERING then
      mapRes TotItem (parseTotalityOpt env st)
    else
      mapRes OptItem (parseFnDirectOpt env rec le st)


export
parseBuiltinDecl : PRead -> PState rem -> IO (PRes True rem PDeclNoFC)
parseBuiltinDecl env st =
  andThen StepSame (parsePragma KwBuiltin env st) $ \lt, st, _ =>
  andThen lt (parseBuiltinType env st) $ \lt, st, bt =>
  andThen lt (parseName env st) $ \lt, st, nm =>
  pure (DOk lt st (PBuiltin bt nm))
