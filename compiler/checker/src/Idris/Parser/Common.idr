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

------------------------------------------------------------------------------
-- Indexed zero-cost GRule / P.do combinator layer (`%inline`, `%default total`)
------------------------------------------------------------------------------

public export
0 stepFromLTE : {0 lo, hi : Nat} -> LTE lo hi -> Step False lo hi
stepFromLTE {hi=Z} LTEZero = StepSame
stepFromLTE {hi=S _} LTEZero = StepLt (LTESucc LTEZero)
stepFromLTE (LTESucc p) with (stepFromLTE p)
  _ | StepSame = StepSame
  _ | StepLt lt = StepLt (LTESucc lt)

public export
0 stepRel : {0 s, c : Bool} -> {0 r, rem, bound : Nat} ->
            Step c r rem -> Step s rem bound -> Step (c || s) r bound
stepRel StepSame h = h
stepRel (StepLt lt) h = StepLt (transitive lt (stepLte h))

public export
0 stepRelLte : {0 s : Bool} -> {0 r, rem, bound : Nat} ->
               LTE r rem -> Step s rem bound -> Step s r bound
stepRelLte le h = stepRel (stepFromLTE le) h

public export
Rule : (0 c : Bool) -> Type -> Type
Rule c a = {0 rem : Nat} -> PRead -> PState rem -> IO (PRes c rem a)

public export
GRule : (0 bound : Nat) -> (0 s, c : Bool) -> Type -> Type
GRule bound s c a = {0 rem : Nat} -> PRead -> Rec bound -> (0 _ : Step s rem bound) ->
                    PState rem -> IO (PRes c rem a)

public export
AnyRule : (0 c : Bool) -> Type -> Type
AnyRule c a = {0 bound : Nat} -> {0 s : Bool} -> GRule bound s c a

public export
LeRule : (0 c : Bool) -> Type -> Type
LeRule c a = {0 bound : Nat} -> GRule bound False c a

public export
LtRule : (0 c : Bool) -> Type -> Type
LtRule c a = {0 bound : Nat} -> GRule bound True c a

export %inline
gRec : {0 bound : Nat} -> NT a -> GRule bound True True a
gRec nt env rec lt st = rec.call env (stepLt lt) nt st

export %inline gType   : {0 bound : Nat} -> ParseOpts -> IndentInfo -> GRule bound True True PTerm
gType q ind = gRec (NTType q ind)
export %inline gExpr   : {0 bound : Nat} -> ParseOpts -> IndentInfo -> GRule bound True True PTerm
gExpr q ind = gRec (NTExpr q ind)
export %inline gOp     : {0 bound : Nat} -> ParseOpts -> IndentInfo -> GRule bound True True PTerm
gOp q ind = gRec (NTOp q ind)
export %inline gOpBase : {0 bound : Nat} -> ParseOpts -> IndentInfo -> GRule bound True True PTerm
gOpBase q ind = gRec (NTOpBase q ind)
export %inline gSimple : {0 bound : Nat} -> IndentInfo -> GRule bound True True PTerm
gSimple ind = gRec (NTSimple ind)
export %inline gDecl   : {0 bound : Nat} -> IndentInfo -> GRule bound True True PDecl
gDecl ind = gRec (NTDecl ind)
export %inline gClause : {0 bound : Nat} -> (w : Nat) -> IMaybe (isSucc w) (PTerm, List (FC, PTerm)) ->
                         IndentInfo -> GRule bound True True PClause
gClause w mlhs ind = gRec (NTClause w mlhs ind)

export %inline
gLe : {0 bound : Nat} -> {0 s, c : Bool} -> GRule bound False c a -> GRule bound s c a
gLe f env rec h st = f env rec (stepWeaken h) st

export %inline
gLift : {0 bound : Nat} -> {0 s, c : Bool} -> Rule c a -> GRule bound s c a
gLift f env _ _ st = f env st

-- First-argument reduction of Prelude.(||) lets `c1 || s` reduce definitionally
-- to `True` as soon as `c1 = True`, and to `s` when `c1 = False`.
namespace P
  export %inline
  pure : {0 bound : Nat} -> {0 s : Bool} -> a -> GRule bound s False a
  pure v _ _ _ st = Prelude.pure (DOk StepSame st v)

  export %inline
  (>>=) : {0 bound : Nat} -> {0 s, c1, c2 : Bool} ->
          GRule bound s c1 a -> (a -> GRule bound (c1 || s) c2 b) -> GRule bound s (c1 || c2) b
  (>>=) f k env rec h st =
    andThen StepSame (f env rec h st) $ \step, st', v =>
      andThen step (k v env rec (stepRel step h) st') $ \both, end, x =>
        Prelude.pure (DOk both end x)

  export %inline
  (>>) : {0 bound : Nat} -> {0 s, c1, c2 : Bool} ->
         GRule bound s c1 a -> GRule bound (c1 || s) c2 b -> GRule bound s (c1 || c2) b
  (>>) f g = P.(>>=) {s} {c1} {c2} f (\_ => g)

export %inline
gCheck : {0 bound : Nat} -> {0 s : Bool} ->
         ({0 rem : Nat} -> PRead -> PState rem -> IO (PCheck rem)) -> GRule bound s False ()
gCheck chk env _ _ st = andCheck (chk env st) (\st' => Prelude.pure (DOk StepSame st' ()))

export %inline
gPeek : {0 bound : Nat} -> {0 s : Bool} -> (PRead -> Int -> IO a) -> GRule bound s False a
gPeek f env _ _ st = Prelude.do v <- f env (dsPos st); Prelude.pure (DOk StepSame st v)

export %inline
gPeekTag : {0 bound : Nat} -> {0 s : Bool} -> GRule bound s False TokTag
gPeekTag = gPeek (\env, p => tapeTagIO env.tape p)

export %inline
gPeekTagAt : {0 bound : Nat} -> {0 s : Bool} -> Int -> GRule bound s False TokTag
gPeekTagAt p = gPeek (\env, _ => tapeTagIO env.tape p)

export %inline
gPeekBounds : {0 bound : Nat} -> {0 s : Bool} -> GRule bound s False (Maybe Bounds)
gPeekBounds = gPeek (\env, p => tapeBoundsIO env.tape p)

export %inline
gStartCol : {0 bound : Nat} -> {0 s : Bool} -> Int -> GRule bound s False Int
gStartCol p = gPeek (\env, _ => tapeStartColIO env.tape p)

||| The column of the token here.
export %inline
gCol : {0 bound : Nat} -> {0 s : Bool} -> GRule bound s False Int
gCol = gPeek (\env, p => tapeStartColIO env.tape p)

export %inline
gPos : {0 bound : Nat} -> {0 s : Bool} -> GRule bound s False Int
gPos _ _ _ st = Prelude.pure (DOk StepSame st (dsPos st))

export %inline
gSpanFC : {0 bound : Nat} -> {0 s : Bool} -> Int -> GRule bound s False FC
gSpanFC start = gPeek (\env, end => spanFCIO env start end)

export %inline
gTokFC : {0 bound : Nat} -> {0 s : Bool} -> Int -> GRule bound s False FC
gTokFC p = gPeek (\env, _ => tokFCIO env p)

export %inline
gCommit : {0 bound : Nat} -> {0 s : Bool} -> GRule bound s False ()
gCommit _ _ _ st = Prelude.pure (DOk StepSame (dsCommit st) ())

export %inline
gPushFailFC : {0 bound : Nat} -> {0 s : Bool} -> FC -> GRule bound s False ()
gPushFailFC fc _ _ _ st = Prelude.pure (DOk StepSame (pushFailFC fc st) ())

export %inline
gMap : {0 bound : Nat} -> {0 s, c : Bool} -> (a -> b) -> GRule bound s c a -> GRule bound s c b
gMap f p env rec h st = mapRes f (p env rec h st)

export %inline
gWeaken : {0 bound : Nat} -> {0 s, c : Bool} -> GRule bound s c a -> GRule bound s False a
gWeaken p env rec h st = weakenRes <$> p env rec h st

export %inline
gLocated : {0 bound : Nat} -> {0 s, c : Bool} -> (FC -> a -> b) -> GRule bound s c a -> GRule bound s c b
gLocated mk p env rec h st = located env st mk (p env rec h st)

export %inline
gWithFC : {0 bound : Nat} -> {0 s : Bool} -> GRule bound s True a -> GRule bound s True (WithFC a)
gWithFC p env rec h st = withFC env st (\s => p env rec h s)

export %inline
gWithBounds : {0 bound : Nat} -> {0 s : Bool} -> GRule bound s True a -> GRule bound s True (WithBounds a)
gWithBounds p env rec h st = withBounds env st (\s => p env rec h s)

||| A rule whose value needs its own span.
export %inline
gSpanned : {0 bound : Nat} -> {0 s, c : Bool} -> GRule bound s c (FC -> a) -> GRule bound s c a
gSpanned = gLocated (\fc, mk => mk fc)

export %inline
gWarn : {0 bound : Nat} -> {0 s : Bool} -> ParseWarning -> GRule bound s True a -> GRule bound s True a
gWarn warn p env rec h st =
  andThen StepSame (p env rec h st) $ \step, end, v => Prelude.do
    mb <- spanBoundsIO env (dsPos st) (dsPos end)
    Prelude.pure (DOk step (pushWarn mb warn end) v)

export %inline
gTag : {0 bound : Nat} -> {0 s : Bool} -> TokTag -> Expected -> GRule bound s True ()
gTag tag missing = gLift (\env, st => mapRes (const ()) (expectTag tag missing env st))

export %inline
gMustWork : {0 bound : Nat} -> {0 s, c : Bool} -> GRule bound s c a -> GRule bound s c a
gMustWork p env rec h st = mustWorkIO (p env rec h st)

export %inline
gTry : {0 bound : Nat} -> {0 s, c : Bool} -> GRule bound s c a -> GRule bound s c a
gTry p env rec h st = tryRes <$> p env rec h st

export %inline
gFailExp : {0 bound : Nat} -> {0 s, c : Bool} -> Expected -> GRule bound s c a
gFailExp e env _ _ st = failExp e env st

export %inline
gFail : {0 bound : Nat} -> {0 s, c : Bool} -> String -> GRule bound s c a
gFail msg env _ _ st = failMsg msg env st

export %inline
gFatal : {0 bound : Nat} -> {0 s, c : Bool} -> String -> GRule bound s c a
gFatal msg env _ _ st = fatalLocMsg Nothing msg env st

export %inline
gFatalLoc : {0 bound : Nat} -> {0 s, c : Bool} -> Maybe Bounds -> String -> GRule bound s c a
gFatalLoc loc msg env _ _ st = fatalLocMsg loc msg env st

export %inline
gAlt0 : {0 bound : Nat} -> {0 s, c1, c2 : Bool} ->
        GRule bound s c1 a -> GRule bound s c2 a -> GRule bound s (c1 && c2) a
gAlt0 f g env rec h st = alt0IO {c1} {c2} st (\s => f env rec h s) (\s => g env rec h s)

export %inline
gAlt : {0 bound : Nat} -> {0 s : Bool} ->
       GRule bound s True a -> GRule bound s True a -> GRule bound s True a
gAlt f g env rec h st = altIO st (\s => f env rec h s) (\s => g env rec h s)

||| `p`, or the error `msg` at `loc`.
export %inline
gMustWorkBecause : {0 bound : Nat} -> {0 s : Bool} -> Maybe Bounds -> String ->
                   GRule bound s True a -> GRule bound s True a
gMustWorkBecause loc msg p = gAlt p (gFatalLoc loc msg)

export %inline
gMustFailBecause : {0 bound : Nat} -> {0 s : Bool} -> String ->
                   GRule bound s True a -> GRule bound s False ()
gMustFailBecause msg p =
  gAlt0 {c2 = False} (P.do found <- gWithBounds p; gFatalLoc {c = False} found.bounds msg) (P.pure ())

export %inline
gAltEither : {0 bound : Nat} -> {0 s : Bool} ->
             GRule bound s True a -> GRule bound s True b -> GRule bound s True (Either a b)
gAltEither f g env rec h st = altEitherIO st (\s => f env rec h s) (\s => g env rec h s)

export %inline
gOpt : {0 bound : Nat} -> {0 s : Bool} -> a -> GRule bound s True a -> GRule bound s False a
gOpt def f env rec h st = optWithIO def st (\s => f env rec h s)

export %inline
gOptMaybe : {0 bound : Nat} -> {0 s : Bool} -> GRule bound s True a -> GRule bound s False (Maybe a)
gOptMaybe f env rec h st = optMaybeIO st (\s => f env rec h s)

export %inline
gMany : {0 bound : Nat} -> {0 s : Bool} -> GRule bound s True a -> GRule bound s False (List a)
gMany f env rec h st = manyIO rec.acc (stepLte h) st (\leStep, s => f env rec (stepRelLte leStep h) s)

export %inline
gManyWhile : {0 bound : Nat} -> {0 s : Bool} -> (PRead -> Int -> IO Bool) ->
             GRule bound s True a -> GRule bound s False (List a)
gManyWhile pred f env rec h st = manyWhileIO rec.acc (stepLte h) st (pred env) (\leStep, s => f env rec (stepRelLte leStep h) s)

export %inline
gSome : {0 bound : Nat} -> {0 s : Bool} -> GRule bound s True a -> GRule bound s True (List1 a)
gSome f env rec h st = someIO rec.acc (stepLte h) st (\leStep, s => f env rec (stepRelLte leStep h) s)

export %inline
gSepBy1 : {0 bound : Nat} -> {0 s : Bool} -> Reserved -> GRule bound s True a -> GRule bound s True (List1 a)
gSepBy1 sep f env rec h st =
  sepBy1IO rec.acc (stepLte h) st (expectTok sep env) (\leStep, s => f env rec (stepRelLte leStep h) s)

export %inline
gSepBy : {0 bound : Nat} -> {0 s : Bool} -> Reserved -> GRule bound s True a -> GRule bound s False (List a)
gSepBy sep f env rec h st =
  sepByIO rec.acc (stepLte h) st (expectTok sep env) (\leStep, s => f env rec (stepRelLte leStep h) s)

export %inline
gBlock : {0 bound : Nat} -> {0 s : Bool} -> (IndentInfo -> GRule bound s True a) -> GRule bound s False (List a)
gBlock f env rec h st = parseBlockIO env.layoutCfg env.tape rec.acc (stepLte h) st (\ind, leStep, s => f ind env rec (stepRelLte leStep h) s)

export %inline
gNonEmptyBlock : {0 bound : Nat} -> {0 s : Bool} -> (IndentInfo -> GRule bound s True a) -> GRule bound s True (List1 a)
gNonEmptyBlock f env rec h st = parseNonEmptyBlockIO env.layoutCfg env.tape rec.acc (stepLte h) st (\ind, leStep, s => f ind env rec (stepRelLte leStep h) s)

export %inline
gBlockAfter : {0 bound : Nat} -> {0 s : Bool} -> Int -> (IndentInfo -> GRule bound s True a) -> GRule bound s False (List a)
gBlockAfter col f env rec h st = parseBlockAfterIO env.layoutCfg col env.tape rec.acc (stepLte h) st (\ind, leStep, s => f ind env rec (stepRelLte leStep h) s)

export %inline
gNonEmptyBlockAfter : {0 bound : Nat} -> {0 s : Bool} -> Int -> (IndentInfo -> GRule bound s True a) -> GRule bound s True (List1 a)
gNonEmptyBlockAfter col f env rec h st = parseNonEmptyBlockAfterIO env.layoutCfg col env.tape rec.acc (stepLte h) st (\ind, leStep, s => f ind env rec (stepRelLte leStep h) s)

export %inline
gBlockOptHeaderAfter : {0 bound : Nat} -> {0 s : Bool} -> Int ->
                       (IndentInfo -> GRule bound s True hd) -> (IndentInfo -> GRule bound s True a) ->
                       GRule bound s False (Maybe hd, List a)
gBlockOptHeaderAfter col hd f env rec h st =
  parseBlockWithOptHeaderAfterIO env.layoutCfg col env.tape rec.acc (stepLte h) st
    (\ind, leStep, s => hd ind env rec (stepRelLte leStep h) s)
    (\ind, leStep, s => f ind env rec (stepRelLte leStep h) s)

------------------------------------------------------------------------------
-- Delimiter & Lookahead Helpers (built on `Parser.Source` sequencing primitives)
------------------------------------------------------------------------------

||| The known word at a place, if one stands there.
export
knownAt : PRead -> Int -> IO (Maybe Known)
knownAt env pos = do
  t <- tapeTagIO env.tape pos
  if t /= TOK_IDENT then pure Nothing else knownOf . tapeIdent env <$> tapeAuxIO env.tape pos

||| The pragma at a place, if one stands there.
export
pragmaHere : PRead -> Int -> IO (Maybe KwPragma)
pragmaHere env pos = do
  t <- tapeTagIO env.tape pos
  if t /= TOK_PRAGMA then pure Nothing else pragmaAt . cast <$> tapeAuxIO env.tape pos

export %inline gStep   : {0 bound : Nat} -> {0 s : Bool} -> GRule bound s True Int
gStep = gLift stepToken
export %inline gTok    : {0 bound : Nat} -> {0 s : Bool} -> Reserved -> GRule bound s True ()
gTok r = gLift (expectTok r)
export %inline gPragma : {0 bound : Nat} -> {0 s : Bool} -> KwPragma -> GRule bound s True ()
gPragma kw = gLift (parsePragma kw)
export %inline gTokenAs : {0 bound : Nat} -> {0 s : Bool} -> a -> GRule bound s True a
gTokenAs v = gLift (tokenAs v)

||| What the token here stands for in this table, whose first token is the one
||| an error names.
export
gOneOf : List1 (Reserved, a) -> AnyRule True a
gOneOf table = P.do
  t <- gPeekTag
  case find ((t ==) . tagOf . fst) (forget table) of
    Just (_, v) => gTokenAs v
    Nothing     => gFailExp (ExpTok (fst (head table)))

export %inline
gEnclosed : {0 bound : Nat} -> {0 s, c : Bool} -> Reserved -> Reserved ->
            GRule bound True c a -> GRule bound s True a
gEnclosed opening closing p env rec h st =
  andThen StepSame (expectTok opening env st) $ \lt, st, _ =>
  andThen lt (p env rec (stepRel lt h) st) $ \lt, st, v =>
  andThen lt (expectTok closing env st) $ \lt, st, _ =>
  Prelude.pure (DOk lt st v)

export %inline gParens   : {0 bound : Nat} -> {0 s, c : Bool} -> GRule bound True c a -> GRule bound s True a
gParens = gEnclosed SymParen SymParenClose
export %inline gCurly    : {0 bound : Nat} -> {0 s, c : Bool} -> GRule bound True c a -> GRule bound s True a
gCurly = gEnclosed SymBrace SymBraceClose
export %inline gBrackets : {0 bound : Nat} -> {0 s, c : Bool} -> GRule bound True c a -> GRule bound s True a
gBrackets = gEnclosed SymBracket SymBracketClose

export
parseOptDocumentation : AnyRule False String
parseOptDocumentation = gMap unlines (gMany (gLift parseDocLine))

export
parseSimpleNamedArg : AnyRule True Ident
parseSimpleNamedArg = P.do
  t <- gPeekTag
  if t == tagOf SymParen then gParens (gLift parseUnqualOpName) else gLift parseUnqualifiedName

export
gCommitSym : Reserved -> AnyRule True ()
gCommitSym r = gMustWork (gTok r)

export
gContinueWith : IndentInfo -> Reserved -> AnyRule True ()
gContinueWith indents r = P.do
  gCheck (mustContinue indents (ExpTok r))
  gTok r

export
gCommitKw : IndentInfo -> Reserved -> AnyRule True ()
gCommitKw indents r = P.do
  gMustWork (gContinueWith indents r)
  gCheck (mustContinue indents ExpUnexpectedEOF)

export
parseIOperator : AnyRule True OpStr
parseIOperator = P.do
  t <- gPeekTag
  if t == TOK_SYMBOL then gMap OpSymbols (gLift parseOperator)
    else if t == tagOf SymBackquote then gMap Backticked (gEnclosed SymBackquote SymBackquote (gLift parseName))
    else gFailExp ExpOp

-- Build left-associated application nodes directly as typed `PTerm`, from the
-- arguments as they were read: one group for each place an argument stands.
export
applyArgs : FC -> PTerm -> List (List ArgType) -> PTerm
applyArgs fc f groups = foldl (foldl onto) f groups
  where
    onto : PTerm -> ArgType -> PTerm
    onto g (UnnamedExpArg e)  = PApp fc g e
    onto g (UnnamedAutoArg i) = PAutoApp fc g i
    onto g (NamedArg nm i)    = PNamedApp fc g nm i
    onto g (WithArg e)        = PWithApp fc g e

export
applyWithArgs : (PTerm, List (FC, PTerm)) -> PTerm
applyWithArgs (f, args) = foldl (\g, (fc, a) => PWithApp fc g a) f args

export
relocateLHS : FC -> (PTerm, List (FC, PTerm)) -> (PTerm, List (FC, PTerm))
relocateLHS vfc (f, args) = (PRelocated vfc f, map (mapSnd (PRelocated vfc)) args)

||| Merge adjacent `PDef` declarations within a block. Every nested block
||| (`PNamespace`, `PMutual`, `PWhere`, ...) calls `collectDefs` on construction,
||| so a flat pass normalizes each block. It goes from the last declaration to
||| the first: a clause is put before the clauses that follow it, in O(1) stack.
export
collectDefs : List PDecl -> List PDecl
collectDefs ds = foldl before [] (reverse ds)
  where
    before : List PDecl -> PDecl -> List PDecl
    before (MkFCVal fc' (PDef cs') :: rest) (MkFCVal fc (PDef cs)) =
      MkFCVal (fromMaybe EmptyFC (mergeFC fc fc')) (PDef (cs ++ cs')) :: rest
    before rest d = d :: rest

export
parseDebugString : PRead -> PState rem -> IO (PRes True rem PTerm)
parseDebugString env st = Prelude.do
  t <- tapeTagIO env.tape (dsPos st)
  bnds <- tapeBoundsAtIO env.tape (dsPos st)
  if t == TOK_DBG_LOC then literal bnds $
      joinBy ", "
        [ "File \{show env.origin}"
        , "line \{show (startLine bnds)}"
        , "characters \{show (startCol bnds)}\{
            if startLine bnds == endLine bnds
              then "-\{show (endCol bnds)}"
              else ""
          }"
        ]
    else if t == TOK_DBG_FILE then literal bnds (show env.origin)
    else if t == TOK_DBG_LINE then literal bnds (show (startLine bnds))
    else if t == TOK_DBG_COL then literal bnds (show (startCol bnds))
    else failExp ExpDebugInfo env st
  where
    literal : Bounds -> String -> IO (PRes True rem PTerm)
    literal bnds str = tokenAs (PPrimVal (boundToFC' env.origin bnds) (Str str)) env st

export
parseTotalityOpt : AnyRule True TotalReq
parseTotalityOpt = gOneOf ((KwPartial, PartialOK) ::: [(KwTotal, Total), (KwCovering, CoveringOnly)])

export
parseMultiplicity : AnyRule False RigCount
parseMultiplicity = P.do
  t <- gPeekTag
  if t /= TOK_INT then P.pure top else gWeaken $ P.do
    v <- gLift parseIntLit
    if v == 0 then P.pure erased
      else if v == 1 then P.pure linear
      else gFail "Invalid multiplicity (must be 0 or 1)"

export
parseBindSymbol : AnyRule True (PiInfo PTerm)
parseBindSymbol = gOneOf ((SymArrow, Explicit) ::: [(SymFatArrow, AutoImplicit)])

parseVisOption : AnyRule True Visibility
parseVisOption = P.do
  loc <- gPeekBounds
  t <- gPeekTag
  if t /= tagOf KwPublic then gOneOf ((KwExport, Export) ::: [(KwPrivate, Private)]) else P.do
    gStep
    gMustWorkBecause loc
      #""public" keyword by itself is not an export modifier, did you mean "public export"?"#
      (gMap (const Public) (gTok KwExport))

export
mkTyConType : FC -> List (WithFC Name) -> PTerm
mkTyConType fc params =
  let ty = PType (virtualiseFC fc) in
  foldr (\x, acc => PPi x.fc top Explicit Nothing ty acc) ty params

-- The type of a data constructor, if none of its arguments is named.
export
mkDataConType : PTerm -> List (WithFC (List ArgType)) -> Maybe PTerm
mkDataConType ret params = foldr fields (Just ret) params
  where
    field : FC -> ArgType -> Maybe PTerm -> Maybe PTerm
    field fc (UnnamedExpArg x)  rest = map (PPi fc top Explicit Nothing x) rest
    field fc (UnnamedAutoArg x) rest = map (PPi fc top AutoImplicit Nothing x) rest
    field _  _                  _    = Nothing

    fields : WithFC (List ArgType) -> Maybe PTerm -> Maybe PTerm
    fields param rest = foldr (field param.fc) rest param.val

parseDataOpt : AnyRule True DataOpt
parseDataOpt = P.do
  word <- gPeek knownAt
  case word of
    Just KnoHints      => gTokenAs NoHints
    Just KuniqueSearch => gTokenAs UniqueSearch
    Just Kexternal     => gTokenAs External
    Just KnoNewtype    => gTokenAs NoNewtype
    Just Ksearch => P.do
      loc <- gPeekBounds
      gStep
      gMap SearchBy (gMustWorkBecause loc "Expected list of determining parameters" (gSome (gLift parseName)))
    _ => gFailExp (ExpKnown KnoHints)

export
parseDataOpts : AnyRule False (List DataOpt)
parseDataOpts = gOpt [] (gBrackets (gMap forget (gSepBy1 SymComma parseDataOpt)))

export
parseOnOff : AnyRule True Bool
parseOnOff = P.do
  word <- gPeek knownAt
  case word of
    Just Kon  => gTokenAs True
    Just Koff => gTokenAs False
    _         => gFail "expected 'on' or 'off'"

export
parseExtension : AnyRule True LangExt
parseExtension = P.do
  word <- gPeek knownAt
  case word of
    Just KElabReflection => gTokenAs ElabReflection
    _                    => gFail "expected 'ElabReflection'"

export
parseLogLevel : AnyRule True (Maybe LogLevel)
parseLogLevel = P.do
  word <- gPeek knownAt
  case word of
    Just Koff => gTokenAs Nothing
    _ => P.do
      topic <- gOptMaybe (gLift parseSimpleStr)
      t <- gPeekTag
      if isNothing topic && t /= TOK_INT then gFail "expected a log level"
        else gMap (Just . mkLogLevel' (map (split ('.' ==)) topic) . fromInteger) (gLift parseIntLit)

export
parseOpBindingKw : AnyRule False BindingModifier
parseOpBindingKw = gOpt NotBinding (gOneOf ((KwAutobind, Autobind) ::: [(KwTypebind, Typebind)]))

export
parseRecordConstructor : AnyRule True (WithDocFC Name)
parseRecordConstructor = P.do
  doc <- parseOptDocumentation
  gLift (parseExactIdent Kconstructor)
  nm <- gMustWork (gWithFC (gLift parseDataConName))
  P.pure (doc :+ nm)

export
parseFixDeclBody : WithDefault Visibility Export -> BindingModifier -> AnyRule True PDecl
parseFixDeclBody vis binding = gLocated (\fc, fixity => MkFCVal fc (PFixity fixity)) $ P.do
  fx <- gOneOf ((KwInfixl, InfixL) ::: [(KwInfixr, InfixR), (KwInfix, Infix), (KwPrefix, Prefix)])
  gCommit
  prec <- gLift parseIntLit
  ops <- gSepBy1 SymComma parseIOperator
  P.pure (MkPFixityData vis binding fx (fromInteger prec) ops)

parseImport : IndentInfo -> AnyRule True Import
parseImport indents = gSpanned $ P.do
  gTok KwImport
  reexp <- gOpt False (gMap (const True) (gTok KwPublic))
  ns <- gMustWork (gLift parseModuleIdent)
  nsAs <- gOpt (miAsNamespace ns) $ P.do
    gLift (parseExactIdent Kas)
    gMustWork (gLift parseNamespaceId)
  gCheck (checkAtEnd indents)
  P.pure (\fc => MkImport fc reexp ns nsAs)

export
parseModuleHead : AnyRule False Module
parseModuleHead = gSpanned $ P.do
  doc <- parseOptDocumentation
  nspace <- gOpt (nsAsModuleIdent mainNS) $ P.do
    gTok KwModule
    gMustWork (gLift parseModuleIdent)
  imps <- gBlock (\i => parseImport i)
  P.pure (\fc => MkModule fc nspace imps doc [])

export
parseAtom : PRead -> PState rem -> IO (PRes True rem PTerm)
parseAtom env st = Prelude.do
  let pos = dsPos st
  t <- tapeTagIO env.tape pos
  if t == TOK_IDENT then Prelude.do
      ax <- tapeAuxIO env.tape pos
      let i = tapeIdent env ax
      if i == known KType then token PType
        else Prelude.do
          tNext <- tapeTagIO env.tape (pos + 1)
          if tNext == tagOf SymDotParen then
            -- Qualified operator `Foo.(+)`
            located env st PRef (parseName env st)
            else if not (isReservedName i) then
              -- Fast path (98% of all atoms!): plain non-reserved identifier, zero `alt`/`saveMark`!
              token (\fc => PRef fc (UN (Basic i)))
            else Prelude.do
              -- Reserved identifier: primitive type (`Int`, `String`, ...) or `Lazy`/`Inf`/`Force`/`Delay`
              read <- constant
              case read of
                DErr s1 sev es => Prelude.do
                  -- Match old error list when a non-constant reserved ident (`Lazy`, etc.) fails `atom`
                  b <- tapeBoundsIO env.tape pos
                  pure (DErr s1 sev (MkPError (ExpCantUseReservedName i) b ::: forget es))
                ok => pure ok
    else if t == TOK_DOT_SEP || t == tagOf SymParen then located env st PRef (parseName env st)
    else if t == TOK_INT || t == TOK_DOUBLE || t == TOK_CHAR then constant
    else if t == tagOf SymUnderscore then token PImplicit
    else if t == tagOf SymQuestion then token PInfer
    else if t == TOK_HOLE then Prelude.do
      ax <- tapeAuxIO env.tape pos
      token (\fc => PHole fc (tapeIdent env ax))
    else Prelude.do
     mk <- pragmaHere env pos
     case mk of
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

-- Single authority for direct function-option pragmas: `(shouldCommit, opt)`.
simpleFnOpt : KwPragma -> Maybe (Bool, FnOpt' Name)
simpleFnOpt KwHint        = Just (False, Hint True)
simpleFnOpt KwGlobalHint  = Just (False, GlobalHint False)
simpleFnOpt KwDefaultHint = Just (False, GlobalHint True)
simpleFnOpt KwInline      = Just (True,  Inline)
simpleFnOpt KwUnsafe      = Just (True,  Unsafe)
simpleFnOpt KwNoInline    = Just (True,  NoInline)
simpleFnOpt KwDeprecate   = Just (True,  Deprecate)
simpleFnOpt KwTCInline    = Just (True,  TCInline)
simpleFnOpt KwExtern      = Just (False, ExternFn)
simpleFnOpt KwMacro       = Just (False, Macro)
simpleFnOpt _             = Nothing

export
isFnDirectOptPragma : KwPragma -> Bool
isFnDirectOptPragma kw = isJust (simpleFnOpt kw) || kw == KwSpec || kw == KwForeign

isVisibilityTag, isTotalityTag : TokTag -> Bool
isVisibilityTag t = t == tagOf KwPublic || t == tagOf KwExport || t == tagOf KwPrivate
isTotalityTag t = t == tagOf KwPartial || t == tagOf KwTotal || t == tagOf KwCovering

export
isVisOptStart : PRead -> Int -> IO Bool
isVisOptStart env pos = do
  t <- tapeTagIO env.tape pos
  if isVisibilityTag t || isTotalityTag t then pure True
    else maybe False isFnDirectOptPragma <$> pragmaHere env pos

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

export
parseFnDirectOpt : AnyRule True PFnOpt
parseFnDirectOpt = P.do
  mk <- gPeek pragmaHere
  case mk of
    Just KwSpec => P.do
      gPragma KwSpec
      gMap (IFnOpt . SpecArgs) (gSepBy SymComma (gLift parseName))
    Just KwForeign => P.do
      gPragma KwForeign
      gMap PForeign (gBlock (gExpr pdef))
    Just kw => case simpleFnOpt kw of
      Just (doCommit, o) => P.do
        gPragma kw
        if doCommit then gCommit else P.pure ()
        P.pure (IFnOpt o)
      Nothing => gFailExp (ExpPragma KwHint)
    Nothing => gFailExp (ExpPragma KwHint)

export
parseVisOpt : AnyRule True VisOptItem
parseVisOpt = P.do
  t <- gPeekTag
  if isVisibilityTag t then gMap VisItem parseVisOption
    else if isTotalityTag t then gMap TotItem parseTotalityOpt
    else gMap OptItem parseFnDirectOpt

parseBuiltinType : AnyRule True BuiltinType
parseBuiltinType = P.do
  word <- gPeek knownAt
  case word of
    Just KNatural          => gTokenAs BuiltinNatural
    Just KNaturalToInteger => gTokenAs NaturalToInteger
    Just KIntegerToNatural => gTokenAs IntegerToNatural
    _                      => gFailExp (ExpKnown KNatural)

export
parseBuiltinDecl : AnyRule True PDeclNoFC
parseBuiltinDecl = P.do
  gPragma KwBuiltin
  builtin <- parseBuiltinType
  gMap (PBuiltin builtin) (gLift parseName)
