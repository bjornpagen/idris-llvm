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
BoundRel : Bool -> Nat -> Nat -> Type
BoundRel False rem bound = LTE rem bound
BoundRel True  rem bound = LT rem bound

public export
0 stepRel : {0 s, c : Bool} -> {0 r, rem, bound : Nat} ->
            (0 _ : Step c r rem) -> (0 _ : BoundRel s rem bound) -> BoundRel (c || s) r bound
stepRel {c = False} {s = False} StepSame    le = le
stepRel {c = False} {s = True}  StepSame    lt = lt
stepRel {c = False} {s = False} (StepLt lt) le = transitive (lteSuccLeft lt) le
stepRel {c = False} {s = True}  (StepLt lt) h  = ltLe (lteSuccLeft lt) h
stepRel {c = True}  {s = False} (StepLt lt) le = transitive lt le
stepRel {c = True}  {s = True}  (StepLt lt) h  = transitive lt (lteSuccLeft h)

public export
0 relToLte : {0 s : Bool} -> {0 rem, bound : Nat} -> (0 _ : BoundRel s rem bound) -> LTE rem bound
relToLte {s = False} le = le
relToLte {s = True}  lt = lteSuccLeft lt

public export
0 stepRelLte : {0 s : Bool} -> {0 r, rem, bound : Nat} ->
               (0 _ : LTE r rem) -> (0 _ : BoundRel s rem bound) -> BoundRel s r bound
stepRelLte {s = False} le1 le2 = transitive le1 le2
stepRelLte {s = True}  le1 lt2 = ltLe le1 lt2

public export
Rule : (0 c : Bool) -> Type -> Type
Rule c a = {0 rem : Nat} -> PRead -> PState rem -> IO (PRes c rem a)

public export
AccRule : (0 c : Bool) -> Type -> Type
AccRule c a = {0 bound, rem : Nat} -> PRead -> (0 _ : Accessible LT bound) -> (0 _ : LTE rem bound) ->
              PState rem -> IO (PRes c rem a)

public export
GRule : (0 bound : Nat) -> (0 s, c : Bool) -> Type -> Type
GRule bound s c a = {0 rem : Nat} -> PRead -> Rec bound -> (0 _ : BoundRel s rem bound) ->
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
      k v env rec (stepRel step h) st'

  export %inline
  (>>) : {0 bound : Nat} -> {0 s, c1, c2 : Bool} ->
         GRule bound s c1 () -> GRule bound (c1 || s) c2 b -> GRule bound s (c1 || c2) b
  (>>) f g env rec h st =
    andThen StepSame (f env rec h st) $ \step, st', () =>
      g env rec (stepRel step h) st'

export %inline
gRec : {0 bound : Nat} -> NT a -> GRule bound True True a
gRec nt env rec lt st = rec.call env lt nt st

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
gLe f env rec h st = f env rec (relToLte h) st

export %inline
gLift : {0 bound : Nat} -> {0 s, c : Bool} -> Rule c a -> GRule bound s c a
gLift f env _ _ st = f env st

export %inline
gAcc : {0 bound : Nat} -> {0 s, c : Bool} -> AccRule c a -> GRule bound s c a
gAcc f env rec h st = f env rec.acc (relToLte h) st

export %inline
gCheck : {0 bound : Nat} -> {0 s : Bool} ->
         ({0 rem : Nat} -> PRead -> PState rem -> IO (PCheck rem)) -> GRule bound s False ()
gCheck chk env _ _ st = andCheck (chk env st) (\st' => Prelude.pure (DOk StepSame st' ()))

export %inline
gPeek : {0 bound : Nat} -> {0 s : Bool} -> (PRead -> Int -> IO a) -> GRule bound s False a
gPeek f env _ _ st = do v <- f env (dsPos st); Prelude.pure (DOk StepSame st v)

export %inline
gPeekTag : {0 bound : Nat} -> {0 s : Bool} -> GRule bound s False TokTag
gPeekTag = gPeek (\env, p => tapeTagIO env.tape p)

export %inline
gPeekTagAt : {0 bound : Nat} -> {0 s : Bool} -> Int -> GRule bound s False TokTag
gPeekTagAt p env _ _ st = do t <- tapeTagIO env.tape p; Prelude.pure (DOk StepSame st t)

export %inline
gPeekBounds : {0 bound : Nat} -> {0 s : Bool} -> GRule bound s False (Maybe Bounds)
gPeekBounds = gPeek (\env, p => tapeBoundsIO env.tape p)

export %inline
gPeekBoundsAt : {0 bound : Nat} -> {0 s : Bool} -> Int -> GRule bound s False (Maybe Bounds)
gPeekBoundsAt p env _ _ st = do b <- tapeBoundsIO env.tape p; Prelude.pure (DOk StepSame st b)

export %inline
gStartCol : {0 bound : Nat} -> {0 s : Bool} -> Int -> GRule bound s False Int
gStartCol p env _ _ st = do c <- tapeStartColIO env.tape p; Prelude.pure (DOk StepSame st c)

export %inline
gPos : {0 bound : Nat} -> {0 s : Bool} -> GRule bound s False Int
gPos _ _ _ st = Prelude.pure (DOk StepSame st (dsPos st))

export %inline
gOrigin : {0 bound : Nat} -> {0 s : Bool} -> GRule bound s False OriginDesc
gOrigin env _ _ st = Prelude.pure (DOk StepSame st env.origin)

export %inline
gSpanFC : {0 bound : Nat} -> {0 s : Bool} -> Int -> GRule bound s False FC
gSpanFC start env _ _ st = do fc <- spanFCIO env start (dsPos st); Prelude.pure (DOk StepSame st fc)

export %inline
gTokFC : {0 bound : Nat} -> {0 s : Bool} -> GRule bound s False FC
gTokFC = gPeek (\env, p => tokFCIO env p)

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

export %inline
gWithBounds0 : {0 bound : Nat} -> {0 s, c : Bool} -> GRule bound s c a -> GRule bound s c (WithBounds a)
gWithBounds0 p env rec h st = withBounds0 env st (\s => p env rec h s)

export %inline
gWarn : {0 bound : Nat} -> {0 s : Bool} -> ParseWarning -> GRule bound s True a -> GRule bound s True a
gWarn w p env rec h st = withWarn w env st (\s => p env rec h s)

export %inline
gMustWork : {0 bound : Nat} -> {0 s, c : Bool} -> GRule bound s c a -> GRule bound s c a
gMustWork p env rec h st = mustWorkIO (p env rec h st)

export %inline
gTry : {0 bound : Nat} -> {0 s, c : Bool} -> GRule bound s c a -> GRule bound s c a
gTry p env rec h st = tryRes <$> p env rec h st

export %inline
gMustWorkBecause : {0 bound : Nat} -> {0 s : Bool} -> Maybe Bounds -> String ->
                   GRule bound s True a -> GRule bound s True a
gMustWorkBecause loc msg p env rec h st = mustWorkBecause loc msg env st (\s => p env rec h s)

export %inline
gMustFailBecause : {0 bound : Nat} -> {0 s : Bool} -> String ->
                   GRule bound s True a -> GRule bound s False ()
gMustFailBecause msg p env rec h st = mustFailBecause msg env st (\s => p env rec h s)

export %inline
gFailExp : {0 bound : Nat} -> {0 s, c : Bool} -> Expected -> GRule bound s c a
gFailExp e env _ _ st = failExp e env st

export %inline
gFail : {0 bound : Nat} -> {0 s, c : Bool} -> String -> GRule bound s c a
gFail msg env _ _ st = failMsg msg env st

export %inline
gFatal : {0 bound : Nat} -> {0 s, c : Bool} -> String -> GRule bound s c a
gFatal msg env _ _ st = fatalMsg msg env st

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
gMany f env rec h st = manyIO rec.acc (relToLte h) st (\leStep, s => f env rec (stepRelLte leStep h) s)

export %inline
gManyWhile : {0 bound : Nat} -> {0 s : Bool} -> (PRead -> Int -> IO Bool) ->
             GRule bound s True a -> GRule bound s False (List a)
gManyWhile pred f env rec h st = manyWhileIO rec.acc (relToLte h) st (pred env) (\leStep, s => f env rec (stepRelLte leStep h) s)

export %inline
gSome : {0 bound : Nat} -> {0 s : Bool} -> GRule bound s True a -> GRule bound s True (List1 a)
gSome f env rec h st = someIO rec.acc (relToLte h) st (\leStep, s => f env rec (stepRelLte leStep h) s)

export %inline
gSepBy1 : {0 bound : Nat} -> {0 s : Bool} -> Reserved -> GRule bound s True a -> GRule bound s True (List1 a)
gSepBy1 sep f env rec h st =
  sepBy1IO rec.acc (relToLte h) st (expectSym sep env) (\leStep, s => f env rec (stepRelLte leStep h) s)

export %inline
gSepBy : {0 bound : Nat} -> {0 s : Bool} -> Reserved -> GRule bound s True a -> GRule bound s False (List a)
gSepBy sep f env rec h st =
  sepByIO rec.acc (relToLte h) st (expectSym sep env) (\leStep, s => f env rec (stepRelLte leStep h) s)

export %inline
gBlock : {0 bound : Nat} -> {0 s : Bool} -> (IndentInfo -> GRule bound s True a) -> GRule bound s False (List a)
gBlock f env rec h st = parseBlock env rec.acc (relToLte h) st (\ind, leStep, s => f ind env rec (stepRelLte leStep h) s)

export %inline
gNonEmptyBlock : {0 bound : Nat} -> {0 s : Bool} -> (IndentInfo -> GRule bound s True a) -> GRule bound s True (List1 a)
gNonEmptyBlock f env rec h st = parseNonEmptyBlock env rec.acc (relToLte h) st (\ind, leStep, s => f ind env rec (stepRelLte leStep h) s)

export %inline
gBlockAfter : {0 bound : Nat} -> {0 s : Bool} -> Int -> (IndentInfo -> GRule bound s True a) -> GRule bound s False (List a)
gBlockAfter col f env rec h st = parseBlockAfter col env rec.acc (relToLte h) st (\ind, leStep, s => f ind env rec (stepRelLte leStep h) s)

export %inline
gNonEmptyBlockAfter : {0 bound : Nat} -> {0 s : Bool} -> Int -> (IndentInfo -> GRule bound s True a) -> GRule bound s True (List1 a)
gNonEmptyBlockAfter col f env rec h st = parseNonEmptyBlockAfter col env rec.acc (relToLte h) st (\ind, leStep, s => f ind env rec (stepRelLte leStep h) s)

export %inline
gBlockOptHeaderAfter : {0 bound : Nat} -> {0 s : Bool} -> Int ->
                       (IndentInfo -> GRule bound s True hd) -> (IndentInfo -> GRule bound s True a) ->
                       GRule bound s False (Maybe hd, List a)
gBlockOptHeaderAfter col hd f env rec h st =
  parseBlockWithOptHeaderAfter col env rec.acc (relToLte h) st
    (\ind, leStep, s => hd ind env rec (stepRelLte leStep h) s)
    (\ind, leStep, s => f ind env rec (stepRelLte leStep h) s)

------------------------------------------------------------------------------
-- Delimiter & Lookahead Helpers (built on `Parser.Source` sequencing primitives)
------------------------------------------------------------------------------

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

export %inline
gPragmaHere : {0 bound : Nat} -> {0 s : Bool} -> GRule bound s False (Maybe KwPragma)
gPragmaHere env _ _ st = do mk <- pragmaHere env st; Prelude.pure (DOk StepSame st mk)

%inline
enclosed : {0 consumes : Bool} -> Reserved -> Reserved -> PRead -> PState rem ->
           ({0 r : Nat} -> (0 lt : LT r rem) -> PState r -> IO (PRes consumes r a)) ->
           IO (PRes True rem a)
enclosed opening closing env st p =
  andThen StepSame (expectSym opening env st) $ \lt, st, _ =>
  andThen lt (p (stepLt lt) st) $ \lt, st, v =>
  andThen lt (expectSym closing env st) $ \lt, st, _ =>
  pure (DOk lt st v)

-- Wrap `p` in `(` ... `)`
export
parens : {0 consumes : Bool} -> PRead -> PState rem ->
         ({0 r : Nat} -> (0 lt : LT r rem) -> PState r -> IO (PRes consumes r a)) ->
         IO (PRes True rem a)
parens = enclosed SymParen SymParenClose

-- Wrap `p` in `{` ... `}`
export
curly : {0 consumes : Bool} -> PRead -> PState rem ->
        ({0 r : Nat} -> (0 lt : LT r rem) -> PState r -> IO (PRes consumes r a)) ->
        IO (PRes True rem a)
curly = enclosed SymBrace SymBraceClose

-- Wrap `p` in `[` ... `]`
export
brackets : {0 consumes : Bool} -> PRead -> PState rem ->
           ({0 r : Nat} -> (0 lt : LT r rem) -> PState r -> IO (PRes consumes r a)) ->
           IO (PRes True rem a)
brackets = enclosed SymBracket SymBracketClose

export %inline
gEnclosed : {0 bound : Nat} -> {0 s, c : Bool} -> Reserved -> Reserved ->
            GRule bound True c a -> GRule bound s True a
gEnclosed o cl f env rec h st = enclosed o cl env st (\lt, s => f env rec (transitive lt (relToLte h)) s)

export %inline gParens   : {0 bound : Nat} -> {0 s, c : Bool} -> GRule bound True c a -> GRule bound s True a
gParens = gEnclosed SymParen SymParenClose
export %inline gCurly    : {0 bound : Nat} -> {0 s, c : Bool} -> GRule bound True c a -> GRule bound s True a
gCurly = gEnclosed SymBrace SymBraceClose
export %inline gBrackets : {0 bound : Nat} -> {0 s, c : Bool} -> GRule bound True c a -> GRule bound s True a
gBrackets = gEnclosed SymBracket SymBracketClose

export %inline gStep       : {0 bound : Nat} -> {0 s : Bool} -> GRule bound s True Int
gStep = gLift stepToken
export %inline gStepBounds : {0 bound : Nat} -> {0 s : Bool} -> GRule bound s True (WithBounds Int)
gStepBounds = gLift stepTokenWithBounds
export %inline gSym        : {0 bound : Nat} -> {0 s : Bool} -> Reserved -> GRule bound s True ()
gSym r = gLift (expectSym r)
export %inline gKw         : {0 bound : Nat} -> {0 s : Bool} -> Keyword -> GRule bound s True ()
gKw k = gLift (expectKw k)
export %inline gPragma     : {0 bound : Nat} -> {0 s : Bool} -> KwPragma -> GRule bound s True ()
gPragma kw = gLift (parsePragma kw)
export %inline gCommitSym  : {0 bound : Nat} -> {0 s : Bool} -> Reserved -> GRule bound s True ()
gCommitSym r = gLift (commitSymbol r)
export %inline gCommitKw   : {0 bound : Nat} -> {0 s : Bool} -> IndentInfo -> Keyword -> GRule bound s True ()
gCommitKw ind k = gLift (commitKeyword ind k)
export %inline gContinueWith : {0 bound : Nat} -> {0 s : Bool} -> IndentInfo -> Reserved -> GRule bound s True ()
gContinueWith ind r = gLift (continueWith ind r)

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
parseDebugString env st = do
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
  if t /= TOK_INT then pure (DOk StepSame st top)
    else
      andThen StepSame (parseIntLit env st) $ \lt, st, v =>
      if v == 0 then pure (DOk (stepWeaken lt) st erased)
        else if v == 1 then pure (DOk (stepWeaken lt) st linear)
        else failMsg "Invalid multiplicity (must be 0 or 1)" env st

export
parseBindSymbol : Rule True (PiInfo PTerm)
parseBindSymbol env st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t == TOK_SYM_ARROW then tokenAs Explicit env st
    else if t == TOK_SYM_FAT_ARROW then tokenAs AutoImplicit env st
    else failExp (ExpSym SymArrow) env st

export
parseVisOption : Rule True Visibility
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
  manyIO acc le st (\_, s => mapRes (const Syntactic) (parsePragma KwSyntactic env s))

export
mkTyConType : OriginDesc -> FC -> List (WithBounds Name) -> PTerm
mkTyConType fname fc params =
  let ty = PType (virtualiseFC fc) in
  foldr (\x, acc => PPi (boundToFC fname x) top Explicit Nothing ty acc) ty params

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
                   (\s => someIO acc (transitive (stepLte lt) le) s (\_, s' => parseName env s'))) $ \lt, st, det =>
      pure (DOk lt st (SearchBy det))
    _ => failExp (ExpKnown KnoHints) env st

export
parseDataOpts : PRead -> {0 bound, rem : Nat} -> (0 acc : Accessible LT bound) -> (0 le : LTE rem bound) -> PState rem -> IO (PRes False rem (List DataOpt))
parseDataOpts env acc le st = do
  t <- tapeTagIO env.tape (dsPos st)
  if t /= TOK_SYM_BRACKET then pure (DOk StepSame st [])
    else
      optWithIO [] st (\s =>
        mapRes forget $ brackets env s $ \lt, s =>
          sepBy1IO acc (transitive (lteSuccLeft lt) le) s (expectSym SymComma env)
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
      andThen StepSame (optMaybeIO st (parseSimpleStr env)) $ \le, st, mTopic =>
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
    andThen lt (parseIntLit env (dsCommit st)) $ \lt, st, prec =>
    andThen lt (sepBy1IO acc (transitive (stepLte lt) le) st (expectSym SymComma env)
                 (\_, s => parseIOperator env s)) $ \lt, st, ops =>
    pure (DOk lt st (MkPFixityData vis binding fx (fromInteger prec) ops))

export
parseImport : IndentInfo -> PRead -> PState rem -> IO (PRes True rem Import)
parseImport indents env st =
  let start = dsPos st in
  andThen StepSame (expectKw KwImport env st) $ \lt, st, _ =>
  andThen lt (optWithIO False st (\s => mapRes (const True) (expectKw KwPublic env s))) $ \lt, st, reexp =>
  andThen lt (mustWorkIO (parseModuleIdent env st)) $ \lt, st, ns =>
  andThen lt (optWithIO (miAsNamespace ns) st (\st =>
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
  andThen lt (optWithIO (nsAsModuleIdent mainNS) st (\st =>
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
    else if t == TOK_INT || t == TOK_DOUBLE || t == TOK_CHAR then constant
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
isFnDirectOptPragma : Int -> Bool
isFnDirectOptPragma tag =
  case pragmaAt tag of
    Just kw => isJust (simpleFnOpt kw) || kw == KwSpec || kw == KwForeign
    Nothing => False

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
parseFnDirectOpt : AnyRule True PFnOpt
parseFnDirectOpt = P.do
  mk <- gPragmaHere
  case mk of
    Just KwSpec => P.do
      gPragma KwSpec
      ns <- gSepBy SymComma (gLift parseName)
      P.pure (IFnOpt (SpecArgs ns))
    Just KwForeign => P.do
      gPragma KwForeign
      cs <- gBlock (gExpr pdef)
      P.pure (PForeign cs)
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
  if t == TOK_KW_PUBLIC || t == TOK_KW_EXPORT || t == TOK_KW_PRIVATE
    then gMap VisItem (gLift parseVisOption)
    else if t == TOK_KW_PARTIAL || t == TOK_KW_TOTAL || t == TOK_KW_COVERING
      then gMap TotItem (gLift parseTotalityOpt)
      else gMap OptItem parseFnDirectOpt


export
parseBuiltinDecl : PRead -> PState rem -> IO (PRes True rem PDeclNoFC)
parseBuiltinDecl env st =
  andThen StepSame (parsePragma KwBuiltin env st) $ \lt, st, _ =>
  andThen lt (parseBuiltinType env st) $ \lt, st, bt =>
  andThen lt (parseName env st) $ \lt, st, nm =>
  pure (DOk lt st (PBuiltin bt nm))
