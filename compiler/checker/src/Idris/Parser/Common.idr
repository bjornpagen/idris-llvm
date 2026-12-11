-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Shared parser types, recursive non-terminal dispatch (`NT`/`Rec`), and
||| non-recursive leaf/header/pragma helpers for the direct-style Idris 2 parser.
module Idris.Parser.Common

import public Idris.Syntax
import public Idris.Syntax.Tree
import public Parser.Source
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
import public Linear.Notation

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
  = UnnamedExpArg (Id FTerm)
  | UnnamedAutoArg (Id FTerm)
  | NamedArg Name (Id FTerm)
  | WithArg (Id FTerm)

public export
data VisOptItem
  = VisItem Visibility
  | TotItem TotalReq (Id FOpt)
  | OptItem (Id FOpt)

||| The closed set of recursive grammar non-terminals. Every grammar production
||| in `ExprAtom`, `Expr`, and `Decl` is non-recursive and crosses recursive
||| edges through `Rec.call` after consuming at least one token (`LT r bound`),
||| collapsing the entire parser's termination SCC to one 10-line function.
public export
data NT : Type -> Type where
  NTType   : ParseOpts -> IndentInfo -> NT (Id FTerm)
  NTExpr   : ParseOpts -> IndentInfo -> NT (Id FTerm)
  NTOp     : ParseOpts -> IndentInfo -> NT (Id FTerm)
  NTOpBase : ParseOpts -> IndentInfo -> NT (Id FTerm)
  NTSimple : IndentInfo -> NT (Id FTerm)
  NTDecl   : IndentInfo -> NT (Id FDecl)
  NTClause : (w : Nat) -> IMaybe (isSucc w) (Id FTerm, List (FC, Id FTerm)) -> IndentInfo -> NT (Id FClause)

public export
record Rec (n : Nat) (0 bound : Nat) where
  constructor MkRec
  0 acc : Accessible LT bound
  call  : {0 r : Nat} -> {0 a : Type} -> PRead n -> (0 _ : LT r bound) -> NT a -> (1 _ : PState n r) -> PRes n True r a

export %inline
callType : {n : Nat} -> {0 bound, r : Nat} -> Rec n bound -> PRead n -> (0 _ : LT r bound) ->
           ParseOpts -> IndentInfo -> (1 _ : PState n r) -> PRes n True r (Id FTerm)
callType rec env lt q ind s = rec.call env lt (NTType q ind) s

export %inline
callExpr : {n : Nat} -> {0 bound, r : Nat} -> Rec n bound -> PRead n -> (0 _ : LT r bound) ->
           ParseOpts -> IndentInfo -> (1 _ : PState n r) -> PRes n True r (Id FTerm)
callExpr rec env lt q ind s = rec.call env lt (NTExpr q ind) s

export %inline
callOp : {n : Nat} -> {0 bound, r : Nat} -> Rec n bound -> PRead n -> (0 _ : LT r bound) ->
         ParseOpts -> IndentInfo -> (1 _ : PState n r) -> PRes n True r (Id FTerm)
callOp rec env lt q ind s = rec.call env lt (NTOp q ind) s

export %inline
callOpBase : {n : Nat} -> {0 bound, r : Nat} -> Rec n bound -> PRead n -> (0 _ : LT r bound) ->
             ParseOpts -> IndentInfo -> (1 _ : PState n r) -> PRes n True r (Id FTerm)
callOpBase rec env lt q ind s = rec.call env lt (NTOpBase q ind) s

export %inline
callSimple : {n : Nat} -> {0 bound, r : Nat} -> Rec n bound -> PRead n -> (0 _ : LT r bound) ->
             IndentInfo -> (1 _ : PState n r) -> PRes n True r (Id FTerm)
callSimple rec env lt ind s = rec.call env lt (NTSimple ind) s

export %inline
callDecl : {n : Nat} -> {0 bound, r : Nat} -> Rec n bound -> PRead n -> (0 _ : LT r bound) ->
           IndentInfo -> (1 _ : PState n r) -> PRes n True r (Id FDecl)
callDecl rec env lt ind s = rec.call env lt (NTDecl ind) s

export %inline
callClause : {n : Nat} -> {0 bound, r : Nat} -> Rec n bound -> PRead n -> (0 _ : LT r bound) ->
             (w : Nat) -> IMaybe (isSucc w) (Id FTerm, List (FC, Id FTerm)) -> IndentInfo ->
             (1 _ : PState n r) -> PRes n True r (Id FClause)
callClause rec env lt w mlhs ind s = rec.call env lt (NTClause w mlhs ind) s

-- Wrap `p` in `(` ... `)`
export
parens : {n : Nat} -> PRead n -> (1 _ : PState n rem) ->
         ({0 r : Nat} -> (0 lt : LT r rem) -> (1 _ : PState n r) -> PRes n True r a) ->
         PRes n True rem a
parens env st p =
  case expectSym SymParen env st of
    PErr st1 sev es => PErr st1 sev es
    POk sp1 st1 () =>
      case p (stepLt sp1) st1 of
        PErr st2 sev es => PErr st2 sev es
        POk sp2 st2 v =>
          case expectSym SymParenClose env st2 of
            PErr st3 sev es => PErr st3 sev es
            POk sp3 st3 () => POk (stepAdd (stepAdd sp1 sp2) sp3) st3 v

-- Wrap `p` in `{` ... `}`
export
curly : {n : Nat} -> PRead n -> (1 _ : PState n rem) ->
        ({0 r : Nat} -> (0 lt : LT r rem) -> (1 _ : PState n r) -> PRes n True r a) ->
        PRes n True rem a
curly env st p =
  case expectSym SymBrace env st of
    PErr st1 sev es => PErr st1 sev es
    POk sp1 st1 () =>
      case p (stepLt sp1) st1 of
        PErr st2 sev es => PErr st2 sev es
        POk sp2 st2 v =>
          case expectSym SymBraceClose env st2 of
            PErr st3 sev es => PErr st3 sev es
            POk sp3 st3 () => POk (stepAdd (stepAdd sp1 sp2) sp3) st3 v

export
parseSimpleNamedArg : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Ident
parseSimpleNamedArg env st =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos == TOK_SYM_PAREN
        then parens env st0 (\_, s => parseUnqualOpName env s)
        else parseUnqualifiedName env st0

export
commitKeyword : IndentInfo -> Keyword -> {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem ()
commitKeyword indents req env st =
  case mustContinue indents (Just (keywordText req)) env st of
    CErr st1 sev es => PErr st1 sev es
    COk st1 =>
      case expectKw req env st1 of
        PErr st2 _ _ => fatalExp (ExpKw req) env st2
        POk lt st2 () =>
          case mustContinue indents Nothing env st2 of
            CErr st3 sev es => PErr st3 sev es
            COk st3 => POk lt st3 ()

export
commitSymbol : Reserved -> {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem ()
commitSymbol req env st =
  case expectSym req env st of
    POk lt st1 () => POk lt st1 ()
    PErr st1 _ _  => fatalExp (ExpSym req) env st1

export
continueWith : IndentInfo -> Reserved -> {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem ()
continueWith indents req env st =
  case mustContinue indents (Just (reservedText req)) env st of
    CErr st1 sev es => PErr st1 sev es
    COk st1 => expectSym req env st1

export
parseIOperator : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem OpStr
parseIOperator env st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_SYMBOL then
        case parseOperator env st0 of
          POk lt st1 op => POk lt st1 (OpSymbols op)
          PErr st1 sev es => PErr st1 sev es
      else if t == TOK_SYM_BACKQUOTE then
        case stepToken env st0 of
          PErr st1 sev es => PErr st1 sev es
          POk lt1 st1 _ =>
            case parseName env st1 of
              PErr st2 sev es => PErr st2 sev es
              POk lt2 st2 nm =>
                case expectSym SymBackquote env st2 of
                  PErr st3 sev es => PErr st3 sev es
                  POk lt3 st3 () =>
                    POk (stepAdd (stepAdd lt1 lt2) lt3)
                        st3 (Backticked nm)
      else failExp ExpOp env st0

-- Build left-associated application nodes directly in linear PState
export
pushApplied : FC -> Id FTerm -> List ArgType -> (1 _ : PState n rem) -> Res (Id FTerm) (const (PState n rem))
pushApplied _ f [] st = f # st
pushApplied fc f (arg :: args) st =
  case arg of
    UnnamedExpArg e  => case pushAstApp fc f e st of { g # st1 => pushApplied fc g args st1 }
    UnnamedAutoArg i => case pushAst (TmAutoApp fc f i) st of { g # st1 => pushApplied fc g args st1 }
    NamedArg nm i    => case pushAst (TmNamedApp fc f nm i) st of { g # st1 => pushApplied fc g args st1 }
    WithArg e        => case pushAst (TmWithApp fc f e) st of { g # st1 => pushApplied fc g args st1 }

export
pushWithApplied : (Id FTerm, List (FC, Id FTerm)) -> (1 _ : PState n rem) -> Res (Id FTerm) (const (PState n rem))
pushWithApplied (f, args) st = go f args st
  where
    go : Id FTerm -> List (FC, Id FTerm) -> (1 _ : PState n rem) -> Res (Id FTerm) (const (PState n rem))
    go g [] s = g # s
    go g ((fc, a) :: rest) s =
      case pushAst (TmWithApp fc g a) s of
        g' # s1 => go g' rest s1

export
pushRelocated : FC -> (Id FTerm, List (FC, Id FTerm)) ->
                (1 _ : PState n rem) -> Res (Id FTerm, List (FC, Id FTerm)) (const (PState n rem))
pushRelocated vfc (f, args) st =
  case pushAst (TmRelocated vfc f) st of
    f' # st1 =>
      case go args st1 of
        args' # st2 => (f', args') # st2
  where
    go : List (FC, Id FTerm) -> (1 _ : PState n rem) -> Res (List (FC, Id FTerm)) (const (PState n rem))
    go [] s = [] # s
    go ((fc, a) :: rest) s =
      case pushAst (TmRelocated vfc a) s of
        a' # s1 =>
          case go rest s1 of
            rs # s2 => ((fc, a') :: rs) # s2

export
parseDebugString : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem (Id FTerm)
parseDebugString env st =
  case parseDebugInfo env st of
    PErr st1 sev es => PErr st1 sev es
    POk lt st1 (di, bnds) =>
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
      in case pushAst (TmPrimVal fc (Str str)) st1 of
           nid # st2 => POk lt st2 nid

export
parseTotalityOpt : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem TotalReq
parseTotalityOpt env st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_KW_PARTIAL then stepV PartialOK st0
      else if t == TOK_KW_TOTAL then stepV Total st0
      else if t == TOK_KW_COVERING then stepV CoveringOnly st0
      else failExp (ExpKw KwPartial) env st0
  where
    stepV : TotalReq -> (1 _ : PState n rem) -> PRes n True rem TotalReq
    stepV v s = case stepToken env s of
      POk lt s1 _ => POk lt s1 v
      PErr s1 sev es => PErr s1 sev es

export
parseMultiplicity : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n False rem RigCount
parseMultiplicity env st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t /= TOK_SMALL_INT && t /= TOK_BIG_INT then POk StepSame st0 top
      else
        case parseIntLit env st0 of
          PErr st1 sev es => PErr st1 sev es
          POk lt st1 v =>
            if v == 0 then POk (stepWeaken lt) st1 erased
            else if v == 1 then POk (stepWeaken lt) st1 linear
            else failMsg "Invalid multiplicity (must be 0 or 1)" env st1

export
parseBindSymbol : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem (PiInfo (Id FTerm))
parseBindSymbol env st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_SYM_ARROW then
        case stepToken env st0 of
          POk lt st1 _ => POk lt st1 Explicit
          PErr st1 sev es => PErr st1 sev es
      else if t == TOK_SYM_FAT_ARROW then
        case stepToken env st0 of
          POk lt st1 _ => POk lt st1 AutoImplicit
          PErr st1 sev es => PErr st1 sev es
      else failExp (ExpSym SymArrow) env st0

export
isValidPatternVar : Name -> Bool
isValidPatternVar (UN Underscore) = True
isValidPatternVar (UN (Basic i))  = identClass i == Lower
isValidPatternVar _               = False

export
parseVisOption : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Visibility
parseVisOption env st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_KW_PUBLIC then
        case stepToken env st0 of
          PErr st1 sev es => PErr st1 sev es
          POk lt1 st1 pPub =>
            if tapeTag env.tape (S pPub) == TOK_KW_EXPORT then
              case stepToken env st1 of
                POk lt2 st2 _ => POk (stepAdd lt1 lt2) st2 Public
                PErr st2 sev es => PErr st2 sev es
            else
              fatalLocMsg (tapeBounds env.tape pPub)
                #""public" keyword by itself is not an export modifier, did you mean "public export"?"#
                env st1
      else if t == TOK_KW_EXPORT then
        case stepToken env st0 of
          POk lt st1 _ => POk lt st1 Export
          PErr st1 sev es => PErr st1 sev es
      else if t == TOK_KW_PRIVATE then
        case stepToken env st0 of
          POk lt st1 _ => POk lt st1 Private
          PErr st1 sev es => PErr st1 sev es
      else failExp (ExpKw KwPublic) env st0

export
parseVisibility : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n False rem (WithDefault Visibility Private)
parseVisibility env st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_KW_PUBLIC || t == TOK_KW_EXPORT || t == TOK_KW_PRIVATE then
        case parseVisOption env st0 of
          POk lt st1 v => POk (stepWeaken lt) st1 (specified v)
          PErr st1 sev es => PErr st1 sev es
      else POk StepSame st0 defaulted

export
parseExportVisibility : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n False rem (WithDefault Visibility Export)
parseExportVisibility env st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_KW_PUBLIC || t == TOK_KW_EXPORT || t == TOK_KW_PRIVATE then
        case parseVisOption env st0 of
          POk lt st1 v => POk (stepWeaken lt) st1 (specified v)
          PErr st1 sev es => PErr st1 sev es
      else POk StepSame st0 defaulted

export
parseWithFlags : {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) -> (1 _ : PState n rem) -> PRes n False rem (List WithFlag)
parseWithFlags env acc@(Access rec) le st =
  parseMany acc le st (\_, s =>
    case parsePragma KwSyntactic env s of
      POk lt s1 () => POk lt s1 Syntactic
      PErr s1 sev es => PErr s1 sev es)

export
pushTyConType : OriginDesc -> FC -> List (WithBounds Name) -> (1 _ : PState n rem) -> Res (Id FTerm) (const (PState n rem))
pushTyConType fname fc params st =
  case pushAstType (virtualiseFC fc) st of
    ty # st1 => go ty ty (reverse params) st1
  where
    go : Id FTerm -> Id FTerm -> List (WithBounds Name) -> (1 _ : PState n rem) -> Res (Id FTerm) (const (PState n rem))
    go _ acc [] s = acc # s
    go ty acc (x :: xs) s =
      case pushAst (TmPi (boundToFC fname x) top Explicit Nothing ty acc) s of
        acc' # s1 => go ty acc' xs s1

export
conArg : WithFC ArgType -> Maybe (FC, PiInfo (Id FTerm), Id FTerm)
conArg (MkFCVal fc (UnnamedExpArg x))  = Just (fc, Explicit, x)
conArg (MkFCVal fc (UnnamedAutoArg x)) = Just (fc, AutoImplicit, x)
conArg _                               = Nothing

export
pushDataConType : Id FTerm -> List (FC, PiInfo (Id FTerm), Id FTerm) ->
                  (1 _ : PState n rem) -> Res (Id FTerm) (const (PState n rem))
pushDataConType ret args st = go ret (reverse args) st
  where
    go : Id FTerm -> List (FC, PiInfo (Id FTerm), Id FTerm) -> (1 _ : PState n rem) -> Res (Id FTerm) (const (PState n rem))
    go acc [] s = acc # s
    go acc ((fc, info, x) :: xs) s =
      case pushAst (TmPi fc top info Nothing x acc) s of
        acc' # s1 => go acc' xs s1

export
parseDataOpt : {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) -> (1 _ : PState n rem) -> PRes n True rem DataOpt
parseDataOpt env acc@(Access rec) le st =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos /= TOK_IDENT then failExp (ExpKnown KnoHints) env st0
      else
        let i = tapeIdent env.tape (tapeAux env.tape pos) in
        if i == known KnoHints then stepV NoHints st0
        else if i == known KuniqueSearch then stepV UniqueSearch st0
        else if i == known Kexternal then stepV External st0
        else if i == known KnoNewtype then stepV NoNewtype st0
        else if i == known Ksearch then
          case withBounds env st0 (stepToken env) of
            PErr st1 sev es => PErr st1 sev es
            POk lt1 st1 b =>
              case mustWorkBecause b.bounds "Expected list of determining parameters" env st1
                     (\s => parseSome acc (transitive (stepLte lt1) le) s (\_, s' => parseName env s')) of
                POk lt2 st2 det => POk (stepAdd lt1 lt2) st2 (SearchBy det)
                PErr st2 sev es => PErr st2 sev es
        else failExp (ExpKnown KnoHints) env st0
  where
    stepV : DataOpt -> (1 _ : PState n rem) -> PRes n True rem DataOpt
    stepV v s = case stepToken env s of
      POk lt s1 _ => POk lt s1 v
      PErr s1 sev es => PErr s1 sev es

export
parseDataOpts : {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) -> (1 _ : PState n rem) -> PRes n False rem (List DataOpt)
parseDataOpts env acc@(Access rec) le st =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos /= TOK_SYM_BRACKET then POk StepSame st0 []
      else
        optWith [] st0 (\s =>
          case stepToken env s of
            PErr s1 sev es => PErr s1 sev es
            POk lt1 s1 _ =>
              case parseSepBy1 acc (transitive (stepLte lt1) le) s1 (expectSym SymComma env)
                     (\leStep, s' => parseDataOpt env (rec _ (ltLe leStep (transitive (stepLt lt1) le))) reflexive s') of
                PErr s2 sev es => PErr s2 sev es
                POk lt2 s2 opts =>
                  case expectSym SymBracketClose env s2 of
                    POk lt3 s3 () =>
                      POk (stepAdd (stepAdd lt1 lt2) lt3)
                          s3 (forget opts)
                    PErr s3 sev es => PErr s3 sev es)

export
parseOnOff : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Bool
parseOnOff env st =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos == TOK_IDENT then
        let i = tapeIdent env.tape (tapeAux env.tape pos) in
        if i == known Kon then
          case stepToken env st0 of
            POk lt st1 _ => POk lt st1 True
            PErr st1 sev es => PErr st1 sev es
        else if i == known Koff then
          case stepToken env st0 of
            POk lt st1 _ => POk lt st1 False
            PErr st1 sev es => PErr st1 sev es
        else failMsg "expected 'on' or 'off'" env st0
      else failMsg "expected 'on' or 'off'" env st0

export
parseExtension : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem LangExt
parseExtension env st =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos == TOK_IDENT && tapeIdent env.tape (tapeAux env.tape pos) == known KElabReflection then
        case stepToken env st0 of
          POk lt st1 _ => POk lt st1 ElabReflection
          PErr st1 sev es => PErr st1 sev es
      else failMsg "expected 'ElabReflection'" env st0

export
parseLogLevel : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem (Maybe LogLevel)
parseLogLevel env st =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos == TOK_IDENT && tapeIdent env.tape (tapeAux env.tape pos) == known Koff then
        case stepToken env st0 of
          POk lt st1 _ => POk lt st1 Nothing
          PErr st1 sev es => PErr st1 sev es
      else
        case optMaybe st0 (parseSimpleStr env) of
          PErr st1 sev es => PErr st1 sev es
          POk le1 st1 mTopic =>
            case parseIntLit env st1 of
              POk lt2 st2 lvl =>
                let topic = map (split ('.' ==)) mTopic in
                POk (stepAdd le1 lt2) st2 (Just (mkLogLevel' topic (fromInteger lvl)))
              PErr st2 sev es =>
                -- Match old fallback message if topic was absent and int failed
                if isNothing mTopic then failMsg "expected a log level" env st2 else PErr st2 sev es

export
parseFix : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Fixity
parseFix env st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_KW_INFIXL then stepV InfixL st0
      else if t == TOK_KW_INFIXR then stepV InfixR st0
      else if t == TOK_KW_INFIX then stepV Infix st0
      else if t == TOK_KW_PREFIX then stepV Prefix st0
      else failExp (ExpKw KwInfixl) env st0
  where
    stepV : Fixity -> (1 _ : PState n rem) -> PRes n True rem Fixity
    stepV fx s = case stepToken env s of
      POk lt s1 _ => POk lt s1 fx
      PErr s1 sev es => PErr s1 sev es

export
parseOpBindingKw : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n False rem BindingModifier
parseOpBindingKw env st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_KW_AUTOBIND then
        case stepToken env st0 of
          POk lt st1 _ => POk (stepWeaken lt) st1 Autobind
          PErr st1 sev es => PErr st1 sev es
      else if t == TOK_KW_TYPEBIND then
        case stepToken env st0 of
          POk lt st1 _ => POk (stepWeaken lt) st1 Typebind
          PErr st1 sev es => PErr st1 sev es
      else POk StepSame st0 NotBinding

export
parseRecordConstructor : {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) -> (1 _ : PState n rem) -> PRes n True rem (WithDocFC Name)
parseRecordConstructor env acc@(Access rec) le st =
  case parseOptDocumentation env acc le st of
    PErr st1 sev es => PErr st1 sev es
    POk le1 st1 doc =>
      case parseExactIdent Kconstructor env st1 of
        PErr st2 sev es => PErr st2 sev es
        POk lt2 st2 () =>
          case mustWorkRes (withFC env st2 (parseDataConName env)) of
            PErr st3 sev es => PErr st3 sev es
            POk lt3 st3 nm =>
              POk (stepAdd (stepAdd le1 lt2) lt3) st3 (doc :+ nm)

export
parseFixDeclBody : WithDefault Visibility Export -> BindingModifier ->
                   {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) ->
                   (1 _ : PState n rem) -> PRes n True rem (Id FDecl)
parseFixDeclBody vis binding env acc@(Access rec) le st =
  case withFC env st (\s =>
         case parseFix env s of
           PErr s1 sev es => PErr s1 sev es
           POk lt1 s1 fx =>
             let s1c = commitSt s1 in
             case parseIntLit env s1c of
               PErr s2 sev es => PErr s2 sev es
               POk lt2 s2 prec =>
                 let 0 lt12 = stepAdd lt1 lt2 in
                 case parseSepBy1 acc (transitive (stepLte lt12) le) s2 (expectSym SymComma env)
                        (\_, s' => parseIOperator env s') of
                   PErr s3 sev es => PErr s3 sev es
                   POk lt3 s3 ops =>
                     POk (stepAdd lt12 lt3) s3
                         (MkPFixityData vis binding fx (fromInteger prec) ops)) of
    PErr st1 sev es => PErr st1 sev es
    POk lt st1 b =>
      case pushAst (Declared b.fc (DcFixity b.val)) st1 of
        nid # st2 => POk lt st2 nid

export
parseImport : IndentInfo -> {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem Import
parseImport indents env st =
  case withBounds env st (\s =>
         case expectKw KwImport env s of
           PErr s1 sev es => PErr s1 sev es
           POk lt1 s1 () =>
             case optWith False s1 (\s' =>
                    case expectKw KwPublic env s' of
                      POk lt s'' () => POk lt s'' True
                      PErr s'' sev es => PErr s'' sev es) of
               PErr s2 sev es => PErr s2 sev es
               POk le2 s2 reexp =>
                 case mustWorkRes (parseModuleIdent env s2) of
                   PErr s3 sev es => PErr s3 sev es
                   POk lt3 s3 ns =>
                     let 0 lt123 = stepAdd (stepAdd lt1 le2) lt3 in
                     case optWith (miAsNamespace ns) s3 (\s' =>
                            case parseExactIdent Kas env s' of
                              PErr s'' sev es => PErr s'' sev es
                              POk lt4 s'' () =>
                                case mustWorkRes (parseNamespaceId env s'') of
                                  POk lt5 s''' nsAs => POk (stepAdd lt4 lt5) s''' nsAs
                                  PErr s''' sev es => PErr s''' sev es) of
                       POk le4 s4 nsAs =>
                         POk (stepAdd lt123 le4) s4 (reexp, ns, nsAs)
                       PErr s4 sev es => PErr s4 sev es) of
    PErr st1 sev es => PErr st1 sev es
    POk lt st1 b =>
      case checkAtEnd indents env st1 of
        CErr st2 sev es => PErr st2 sev es
        COk st2 =>
          let (reexp, ns, nsAs) = b.val in
          POk lt st2 (MkImport (boundToFC env.origin b) reexp ns nsAs)

export
parseModuleHead : {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) -> (1 _ : PState n rem) -> PRes n False rem Module
parseModuleHead env acc@(Access rec) le st =
  case withBounds0 env st (\s =>
         case parseOptDocumentation env acc le s of
           PErr s1 sev es => PErr s1 sev es
           POk le1 s1 doc =>
             case optWith (nsAsModuleIdent mainNS) s1 (\s' =>
                    case expectKw KwModule env s' of
                      PErr s'' sev es => PErr s'' sev es
                      POk ltM s'' () =>
                        case mustWorkRes (parseModuleIdent env s'') of
                          POk ltId s''' mid => POk (stepAdd ltM ltId) s''' mid
                          PErr s''' sev es => PErr s''' sev es) of
               PErr s2 sev es => PErr s2 sev es
               POk le2 s2 nspace =>
                 let 0 le12 = stepAdd le1 le2 in
                 case parseBlock env acc (transitive (stepLte le12) le) s2 (\ind, _, s' => parseImport ind env s') of
                   POk le3 s3 imps =>
                     POk (stepAdd le12 le3) s3 (doc, nspace, imps)
                   PErr s3 sev es => PErr s3 sev es) of
    PErr st1 sev es => PErr st1 sev es
    POk le st1 b =>
      let (doc, nspace, imps) = b.val in
      POk le st1 (MkModule (boundToFC env.origin b) nspace imps doc [])

export
parseAtom : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem (Id FTerm)
parseAtom env st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_IDENT then
        let i = tapeIdent env.tape (tapeAux env.tape pos) in
        if i == known KType then
          case stepToken env st0 of
            PErr st1 sev es => PErr st1 sev es
            POk lt st1 _ =>
              case pushAstType (tokFC env pos) st1 of
                nid # st2 => POk lt st2 nid
        else if tapeTag env.tape (S pos) == TOK_SYM_DOT_PAREN then
          -- Qualified operator `Foo.(+)`
          case withBounds env st0 (parseName env) of
            POk lt s1 wb =>
              case pushAst (TmRef (boundToFC env.origin wb) wb.val) s1 of
                nid # s2 => POk lt s2 nid
            PErr s1 sev es => PErr s1 sev es
        else if not (isReservedName i) then
          -- Fast path (98% of all atoms!): plain non-reserved identifier, zero `alt`/`saveMark`!
          case stepToken env st0 of
            PErr st1 sev es => PErr st1 sev es
            POk lt st1 _ =>
              case pushAst (TmRef (tokFC env pos) (UN (Basic i))) st1 of
                nid # st2 => POk lt st2 nid
        else
          -- Reserved identifier: primitive type (`Int`, `String`, ...) or `Lazy`/`Inf`/`Force`/`Delay`
          case withBounds env st0 (parseConstant env) of
            POk lt s1 wb =>
              case pushAst (TmPrimVal (boundToFC env.origin wb) wb.val) s1 of
                nid # s2 => POk lt s2 nid
            PErr s1 sev es =>
              -- Match old error list when a non-constant reserved ident (`Lazy`, etc.) fails `atom`
              PErr s1 sev (MkPError (ExpCantUseReservedName i) (tapeBounds env.tape pos) ::: forget es)
      else if t == TOK_DOT_SEP || t == TOK_SYM_PAREN then
        case withBounds env st0 (parseName env) of
          PErr st1 sev es => PErr st1 sev es
          POk lt st1 wb =>
            case pushAst (TmRef (boundToFC env.origin wb) wb.val) st1 of
              nid # st2 => POk lt st2 nid
      else if t == TOK_SMALL_INT || t == TOK_BIG_INT || t == TOK_DOUBLE || t == TOK_CHAR then
        case withBounds env st0 (parseConstant env) of
          PErr st1 sev es => PErr st1 sev es
          POk lt st1 wb =>
            case pushAst (TmPrimVal (boundToFC env.origin wb) wb.val) st1 of
              nid # st2 => POk lt st2 nid
      else if t == TOK_SYM_UNDERSCORE then
        case stepToken env st0 of
          PErr st1 sev es => PErr st1 sev es
          POk lt st1 _ =>
            case pushAstImplicit (tokFC env pos) st1 of
              nid # st2 => POk lt st2 nid
      else if t == TOK_SYM_QUESTION then
        case stepToken env st0 of
          PErr st1 sev es => PErr st1 sev es
          POk lt st1 _ =>
            case pushAstInfer (tokFC env pos) st1 of
              nid # st2 => POk lt st2 nid
      else if t == TOK_HOLE then
        let h = tapeIdent env.tape (tapeAux env.tape pos) in
        case stepToken env st0 of
          PErr st1 sev es => PErr st1 sev es
          POk lt st1 _ =>
            case pushAst (TmHole (tokFC env pos) h) st1 of
              nid # st2 => POk lt st2 nid
      else if t == TOK_PRAGMA then
        let ax = cast {to = Int} (tapeAux env.tape pos) in
        if ax == pragmaTag KwMkWorld then
          case parsePragma KwMkWorld env st0 of
            PErr st1 sev es => PErr st1 sev es
            POk lt st1 () =>
              case pushAst (TmPrimVal (tokFC env pos) WorldVal) st1 of
                nid # st2 => POk lt st2 nid
        else if ax == pragmaTag KwWorld then
          case parsePragma KwWorld env st0 of
            PErr st1 sev es => PErr st1 sev es
            POk lt st1 () =>
              case pushAst (TmPrimVal (tokFC env pos) (PrT WorldType)) st1 of
                nid # st2 => POk lt st2 nid
        else if ax == pragmaTag KwSearch then
          case parsePragma KwSearch env st0 of
            PErr st1 sev es => PErr st1 sev es
            POk lt st1 () =>
              case pushAst (TmSearch (tokFC env pos)) st1 of
                nid # st2 => POk lt st2 nid
        else failExp ExpConstant env st0
      else failExp ExpConstant env st0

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
  || tag == pragmaTag KwSpec
  || tag == pragmaTag KwForeign

export
isVisOptStart : {n : Nat} -> PRead n -> Nat -> Bool
isVisOptStart env pos =
  let t = tapeTag env.tape pos in
     t == TOK_KW_PUBLIC || t == TOK_KW_EXPORT || t == TOK_KW_PRIVATE
  || t == TOK_KW_PARTIAL || t == TOK_KW_TOTAL || t == TOK_KW_COVERING
  || (t == TOK_PRAGMA && isFnDirectOptPragma (cast (tapeAux env.tape pos)))

export
getVisibilityFrom : Maybe Visibility -> List VisOptItem -> Either String Visibility
getVisibilityFrom Nothing  []                = Right Private
getVisibilityFrom (Just v) []                = Right v
getVisibilityFrom Nothing  (VisItem v :: xs) = getVisibilityFrom (Just v) xs
getVisibilityFrom (Just _) (VisItem _ :: _)  = Left "Multiple visibility modifiers"
getVisibilityFrom mv       (_ :: xs)         = getVisibilityFrom mv xs

export
extractOpts : List VisOptItem -> List (Id FOpt)
extractOpts [] = []
extractOpts (VisItem _ :: xs) = extractOpts xs
extractOpts (TotItem _ o :: xs) = o :: extractOpts xs
extractOpts (OptItem o :: xs) = o :: extractOpts xs

-- Extract `(WithDefault Visibility Private, Maybe TotalReq)` if `visOpts` matches `dataVisOpt`.
export
extractDataVisOpt : List VisOptItem -> Maybe (WithDefault Visibility Private, Maybe TotalReq)
extractDataVisOpt [] = Just (defaulted, Nothing)
extractDataVisOpt [VisItem v] = Just (specified v, Nothing)
extractDataVisOpt [TotItem t _] = Just (defaulted, Just t)
extractDataVisOpt [VisItem v, TotItem t _] = Just (specified v, Just t)
extractDataVisOpt [TotItem t _, VisItem v] = Just (specified v, Just t)
extractDataVisOpt _ = Nothing

-- Quick 2-token check: can `(` at `pos` possibly start `pibindListName`?
export
canStartPiBind : {n : Nat} -> PRead n -> Nat -> Bool
canStartPiBind env pos =
  let t1 = tapeTag env.tape (S pos) in
  t1 == TOK_SMALL_INT || t1 == TOK_BIG_INT || t1 == TOK_IDENT || t1 == TOK_SYM_UNDERSCORE

-- Helper for `getInitRange`
export
getInitRange : List (WithBounds (Id FTerm)) -> Either String (Id FTerm, Maybe (Id FTerm))
getInitRange [x]    = Right (x.val, Nothing)
getInitRange [x, y] = Right (x.val, Just y.val)
getInitRange _      = Left "Invalid list range syntax"

-- Push list of `NodeOf Id` directly into linear `PState`
export
pushNodes : List (NodeOf Id) -> (1 _ : PState n rem) -> Res (List (Id x)) (const (PState n rem))
pushNodes [] st = [] # st
pushNodes (nd :: nds) st =
  case pushAst nd st of
    i # st1 =>
      case pushNodes nds st1 of
        is # st2 => (i :: is) # st2

export
pushNodeLines : List (List (NodeOf Id)) -> (1 _ : PState n rem) -> Res (List (List (Id x))) (const (PState n rem))
pushNodeLines [] st = [] # st
pushNodeLines (l :: ls) st =
  case pushNodes l st of
    is # st1 =>
      case pushNodeLines ls st1 of
        iss # st2 => (is :: iss) # st2

export
parseFnDirectOpt : {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
                   (1 _ : PState n rem) -> PRes n True rem (Id FOpt)
parseFnDirectOpt env rec le st =
  case getPos st of
    pos # st0 =>
      if tapeTag env.tape pos /= TOK_PRAGMA then failExp (ExpPragma KwHint) env st0
      else
        let pt = cast {to = Int} (tapeAux env.tape pos) in
        if pt == pragmaTag KwHint then emitOpt KwHint False (Hint True) st0
        else if pt == pragmaTag KwGlobalHint then emitOpt KwGlobalHint False (GlobalHint False) st0
        else if pt == pragmaTag KwDefaultHint then emitOpt KwDefaultHint False (GlobalHint True) st0
        else if pt == pragmaTag KwInline then emitOpt KwInline True Inline st0
        else if pt == pragmaTag KwUnsafe then emitOpt KwUnsafe True Unsafe st0
        else if pt == pragmaTag KwNoInline then emitOpt KwNoInline True NoInline st0
        else if pt == pragmaTag KwDeprecate then emitOpt KwDeprecate True Deprecate st0
        else if pt == pragmaTag KwTCInline then emitOpt KwTCInline True TCInline st0
        else if pt == pragmaTag KwExtern then emitOpt KwExtern False ExternFn st0
        else if pt == pragmaTag KwSpec then
          case parsePragma KwSpec env st0 of
            PErr st1 sev es => PErr st1 sev es
            POk lt1 st1 () =>
              case parseSepBy rec.acc (transitive (stepLte lt1) le) st1 (expectSym SymComma env) (\_, s => parseName env s) of
                PErr st2 sev es => PErr st2 sev es
                POk le2 st2 ns =>
                  case pushAst (OpFn (SpecArgs ns)) st2 of
                    nid # st3 => POk (stepAdd lt1 le2) st3 nid
        else if pt == pragmaTag KwForeign then
          case parsePragma KwForeign env st0 of
            PErr st1 sev es => PErr st1 sev es
            POk lt1 st1 () =>
              case parseBlock env rec.acc (transitive (stepLte lt1) le) st1 (\ind, leStep, s => callExpr rec env (ltLe leStep (transitive (stepLt lt1) le)) pdef ind s) of
                PErr st2 sev es => PErr st2 sev es
                POk le2 st2 cs =>
                  case pushAst (OpForeign cs) st2 of
                    nid # st3 => POk (stepAdd lt1 le2) st3 nid
        else failExp (ExpPragma KwHint) env st0
  where
    emitOpt : KwPragma -> Bool -> FnOpt' Name -> (1 _ : PState n rem) -> PRes n True rem (Id FOpt)
    emitOpt kw doCommit opt s =
      case parsePragma kw env s of
        PErr s1 sev es => PErr s1 sev es
        POk lt s1 () =>
          case pushAst (OpFn opt) s1 of
            nid # s2 => POk lt (case doCommit of { True => commitSt s2; False => s2 }) nid

export
parseVisOpt : {n : Nat} -> PRead n -> {0 bound, rem : Nat} -> Rec n bound -> (0 le : LTE rem bound) ->
              (1 _ : PState n rem) -> PRes n True rem VisOptItem
parseVisOpt env rec le st =
  case getPos st of
    pos # st0 =>
      let t = tapeTag env.tape pos in
      if t == TOK_KW_PUBLIC || t == TOK_KW_EXPORT || t == TOK_KW_PRIVATE then
        case parseVisOption env st0 of
          POk lt st1 v => POk lt st1 (VisItem v)
          PErr st1 sev es => PErr st1 sev es
      else if t == TOK_KW_PARTIAL || t == TOK_KW_TOTAL || t == TOK_KW_COVERING then
        case parseTotalityOpt env st0 of
          PErr st1 sev es => PErr st1 sev es
          POk lt st1 tot =>
            case pushAst (OpFn (Totality tot)) st1 of
              nid # st2 => POk lt st2 (TotItem tot nid)
      else
        case parseFnDirectOpt env rec le st0 of
          POk lt st1 oid => POk lt st1 (OptItem oid)
          PErr st1 sev es => PErr st1 sev es


export
parseBuiltinDecl : {n : Nat} -> PRead n -> (1 _ : PState n rem) -> PRes n True rem (DeclOf Id)
parseBuiltinDecl env st =
  case parsePragma KwBuiltin env st of
    PErr st1 sev es => PErr st1 sev es
    POk lt1 st1 () =>
      case parseBuiltinType env st1 of
        PErr st2 sev es => PErr st2 sev es
        POk lt2 st2 bt =>
          case parseName env st2 of
            POk lt3 st3 nm => POk (stepAdd (stepAdd lt1 lt2) lt3) st3 (DcBuiltin bt nm)
            PErr st3 sev es => PErr st3 sev es


export
wrapDeclared : Nat -> {n : Nat} -> PRead n -> (1 _ : PRes n True rem (DeclOf Id)) -> PRes n True rem (Id FDecl)
wrapDeclared sPos env (PErr st sev es) = PErr st sev es
wrapDeclared sPos env (POk lt st d) =
  case getPos st of
    ePos # st1 =>
      case pushAst (Declared (spanFC env sPos ePos) d) st1 of
        nid # st2 => POk lt st2 nid

