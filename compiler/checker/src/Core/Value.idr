-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Value

import Core.Context
import Core.Env
import public Core.Evaluation

import Array
import Data.List.HasLength
import Data.List.Quantifiers
import Libraries.Data.List.SizeOf

%default total

-- The evaluations the checker runs beside the four normalisers'
-- (`evaluationOf`).

export
defaultOpts : Evaluation
defaultOpts = evaluationOf OfNormalise

export
withHoles : Evaluation
withHoles = evaluationOf OfNormaliseHoles

export
withAll : Evaluation
withAll = evaluationOf OfNormaliseAll

||| The solutions of holes at a relevant quantity and definitions that
||| always reduce, a `let` and an as pattern kept.
export
withArgHoles : Evaluation
withArgHoles = MkEvaluation ByVisibility (RunsSome (ReducesOnly NothingBeside) SolvesRelevantHoles) KeepsAs

||| As `withArgHoles`, and the definitions marked to be inlined for the
||| totality check.
export
tcOnly : Evaluation
tcOnly = MkEvaluation ByVisibility (RunsSome InlinesForTotality SolvesRelevantHoles) KeepsAs

||| What a term evaluated under a local environment is scoped over beyond
||| the local environment's variables: the whole outer environment (`Whole`),
||| nothing (`Leaf`), or a defining tail scope of the outer environment
||| (`Tail`), whose free variables shift by `size shift` into `free` without
||| copying the term's AST by `weakenNs`.
public export
data Outer : (free, ext : Scope) -> Type where
  Whole : Outer free free
  Leaf : Outer free Scope.empty
  Tail : {0 pref : Scope} -> (shift : SizeOf pref) -> (0 same : pref ++ ext = free) ->
         Outer free ext

||| Whose evaluation answers a question a run stopped at: whichever run
||| reads the value again, or the evaluation a term the run read was made
||| at, which every reader evaluates that term at again.
public export
data AskedOf = OfTheRun | OfEvaluation Evaluation

||| A reference a run asked whether to run: a global name; a global name
||| applied to exactly one `Integer` constant, which is a closed natural's
||| literal wherever the name makes the naturals of integers, whatever the
||| evaluation; or an unknown, by its index.
public export
data Asked = AName Name | ALiteral Name Integer | AnUnknown Int

||| Which primitives an evaluation's table computes (`Run.primitiveTable`):
||| `believe_me` alone, those every backend computes alike, or every one.
public export
data TableKind = CoercionsOnly | SharedOnly | EveryPrimitive

||| A question a run stopped at, to which its source, its definitions or its
||| evaluation said no: whether a reference runs (one absent, hidden, not
||| run, not yet defined or an unsolved unknown); whether a `let`-bound
||| local unfolds; whether an as pattern is removed; whether the table
||| computes the primitive applied to constants.
public export
data Wait : Type where
  OnRef : Asked -> Wait
  OnLocalLet : Wait
  OnAsPattern : Wait
  OnPrimitives : TableKind -> Wait

||| What a defined name's run stopped at: what no source, definitions or
||| evaluation moves (`Rigid`); `S more` arguments missing; or a question
||| (`Wait`), with whose evaluation answers it.
public export
data Blocker : Type where
  Rigid : Blocker
  UnderApplied : (more : Nat) -> Blocker
  Waiting : AskedOf -> Wait -> Blocker

||| What heads a reference's value: a bound name, or a defined name's run
||| where it stopped, and why.
public export
data RefKind = BoundName | StuckOn Blocker

||| The name type a reference read back is written with.
public export
nameTypeOf : RefKind -> NameType
nameTypeOf BoundName = Bound
nameTypeOf (StuckOn _) = Func

mutual
  ||| A 2-tier chunked local environment: a flat `Vector` frame (`FrameL`) for
  ||| function arguments populated once from the call stack (O(1) `index1`
  ||| access), topped by a small linked prefix (`ConsL`) for pattern-match
  ||| fields, lambdas, and `let`s, or empty (`EmptyL`).
  public export
  data LocalEnv : Scope -> Scope -> Type where
    EmptyL : LocalEnv free []
    FrameL : (len : Nat) -> (0 _ : HasLength len args) ->
             Vector len (Closure free) -> LocalEnv free args
    ConsL  : Closure free -> LocalEnv free vs -> LocalEnv free (x :: vs)

  public export
  data Closure : Scoped where
       MkClosure : {vars : _} -> {0 ext : Scope} ->
                   (o : Outer free ext) ->
                   (opts : Evaluation) ->
                   LocalEnv free vars ->
                   Env Term free ->
                   Term (Scope.addInner ext vars) -> Closure free
       MkNFClosure : Evaluation -> Env Term free -> NF free -> Closure free
       ||| The predecessor of a closed natural of the Prelude's `Nat` held
       ||| as its count i >= 1, the natural that the maker, a function
       ||| flagged as making the natural of an `Integer`
       ||| (`Core.Name.Naturals`), makes of i: the field of the successor
       ||| that natural is (`Core.Normalise.Run.natValue`), which evaluates
       ||| to its own outermost constructor, held by the count one less,
       ||| built of the constructors the maker's flag names (`NaturalMaker`). What
       ||| the evaluator makes of a literal and of a function on naturals
       ||| it computes on counts, so that a natural costs its digits, never
       ||| its value, and reads back as the literal it was made of, the
       ||| maker applied to the count.
       MkNatClosure : NaturalMaker -> Integer -> Closure free
       ||| A closure a run read: what was applied, which a reader of what
       ||| was written reads, and the value it read, at the evaluation it
       ||| read it at, which the evaluator applies again as it applies
       ||| `MkNFClosure`'s. A walk that stops keeps what it read of its
       ||| arguments so, and a reader of the stopped application meets each
       ||| argument's value without running the argument again.
       MkReadClosure : (applied : Closure free) -> Evaluation -> Env Term free -> (value : NF free) -> Closure free
       ||| A `let`'s variable where the evaluation shares the `let`
       ||| (`Shares`): evaluated, the `let`'s value; read back, the variable
       ||| the read back binds the `let` to, so the value is read back once,
       ||| at its `let`, however often its variable is used.
       MkSharedClosure : (variable : Closure free) -> (value : Closure free) -> Closure free

  ||| A binder's scope, as data the evaluator applies to the argument the
  ||| binder binds (`Eval.applyScope`): the scope of a binder the evaluator
  ||| met in a term, the term evaluated with the argument bound where the
  ||| binder bound it, under the outer environment, the local one and the
  ||| arguments it was applied to (a binder the evaluator does not apply
  ||| floats them into its scope); or a scope applied to arguments where its
  ||| value was met, the value applied to them, under the definitions and
  ||| the evaluation of that application. Data, not a function into `Core`,
  ||| so a value is a strictly positive tree that a reader can take apart,
  ||| and what a scope does is the evaluator's, stated once.
  public export
  data ScopeClosure : Scoped where
       Evaluating : {x : Name} -> {vars : _} -> {0 ext : Scope} ->
                    (o : Outer free ext) ->
                    (opts : Evaluation) ->
                    Env Term free -> LocalEnv free vars ->
                    Term (x :: Scope.addInner ext vars) -> List (FC, Closure free) -> ScopeClosure free
       Applied : Defs -> (opts : Evaluation) -> Env Term free -> ScopeClosure free -> List (FC, Closure free) -> ScopeClosure free
       ||| The scope of a `let` the evaluation shares: the term evaluated with
       ||| the argument bound where the `let` bound it, shared with the
       ||| `let`'s value (`MkSharedClosure`).
       Sharing : {x : Name} -> {vars : _} -> {0 ext : Scope} ->
                 (o : Outer free ext) ->
                 (opts : Evaluation) ->
                 Env Term free -> LocalEnv free vars -> (value : Closure free) ->
                 Term (x :: Scope.addInner ext vars) -> List (FC, Closure free) -> ScopeClosure free

  -- The head of a value: things you can apply arguments to
  public export
  data NHead : Scoped where
       NLocal : Maybe Bool -> (idx : Nat) -> (0 p : IsVar nm idx vars) ->
                NHead vars
       NRef   : RefKind -> Name -> NHead vars
       NMeta  : Name -> Int -> List (Closure vars) -> NHead vars


  -- Values themselves. 'Closure' is an unevaluated thunk, which means
  -- we can wait until necessary to reduce constructor arguments
  public export
  data NF : Scoped where
       NBind    : FC -> (x : Name) -> Binder (Closure vars) -> ScopeClosure vars -> NF vars
       -- Each closure is associated with the file context of the App node that
       -- had it as an argument. It's necessary so as to not lose file context
       -- information when creating the normal form.
       NApp     : FC -> NHead vars -> List (FC, Closure vars) -> NF vars
       NDCon    : FC -> Name -> (tag : Int) -> (arity : Nat) ->
                  List (FC, Closure vars) -> NF vars
                  -- its arguments in the order they are applied, the first
                  -- first
       NTCon    : FC -> Name -> (arity : Nat) ->
                  List (FC, Closure vars) -> NF vars
       NAs      : FC -> UseSide -> NF vars -> NF vars -> NF vars
       NDelayed : FC -> LazyReason -> NF vars -> NF vars
       NDelay   : FC -> Delaying -> Closure vars -> Closure vars -> NF vars
       NForce   : FC -> LazyReason -> NF vars -> List (FC, Closure vars) -> NF vars
       NPrimVal : FC -> Constant -> NF vars
       NErased  : FC -> WhyErased (NF vars) -> NF vars
       NType    : FC -> Name -> NF vars

%name LocalEnv lenv
%name Closure cl
%name ScopeClosure sc
%name NHead hd
%name NF nf

public export
ClosedClosure : Type
ClosedClosure = Closure []

public export
ClosedNF : Type
ClosedNF = NF []

namespace LocalEnv
  public export
  empty : LocalEnv free Scope.empty
  empty = EmptyL

||| A constructor's field as a reader that takes values apart reads it
||| before evaluating it. The predecessor of a closed natural held as its
||| count (`MkNatClosure`) is a closed natural of the count one less, and
||| holds nothing else: no name, no variable, no metavariable, and no value
||| but the smaller naturals its count says. So a reader asking what a
||| value holds, or comparing two, answers a held field from its count at
||| once; taken apart, it would present a successor at a time, as many
||| steps as its count, which only a reader matching on the successor
||| needs. Any other field is evaluated and taken apart.
public export
data FieldView : Scoped where
  HeldField : (count : Integer) -> FieldView free
  OpenField : Closure free -> FieldView free

public export
fieldView : Closure free -> FieldView free
fieldView (MkNatClosure _ i) = HeldField (i - 1)
fieldView cl = OpenField cl

||| The fields a reader of what a value holds takes apart: all but a held
||| count, which holds nothing it asks about (`FieldView`).
public export
openFields : List (Closure free) -> List (Closure free)
openFields [] = []
openFields (cl :: cls) = case fieldView cl of
  HeldField _ => openFields cls
  OpenField o => o :: openFields cls

public export
ntCon : FC -> Name -> Nat -> List (FC, Closure vars) -> NF vars
-- Part of the machinery for matching on types - I believe this won't affect
-- universe checking so put a dummy name.
ntCon fc n Z [] = case knownRoot n of
  Just KType => NType fc (MN (known Ktop) 0)
  _ => case isConstantType n of
         Just c => NPrimVal fc $ PrT c
         Nothing => NTCon fc n Z []
ntCon fc n arity args = NTCon fc n arity args

export
getLoc : NF vars -> FC
getLoc (NBind fc _ _ _) = fc
getLoc (NApp fc _ _) = fc
getLoc (NDCon fc _ _ _ _) = fc
getLoc (NTCon fc _ _ _) = fc
getLoc (NAs fc _ _ _) = fc
getLoc (NDelayed fc _ _) = fc
getLoc (NDelay fc _ _ _) = fc
getLoc (NForce fc _ _ _) = fc
getLoc (NPrimVal fc _) = fc
getLoc (NErased fc i) = fc
getLoc (NType fc _) = fc

export
{free : _} -> Show (NHead free) where
  show (NLocal _ idx p) = show (nameAt p) ++ "[" ++ show idx ++ "]"
  show (NRef _ n) = show n
  show (NMeta n _ args) = "?" ++ show n ++ "_[" ++ show (length args) ++ " closures]"

Show (Closure free) where
  show _ = "[closure]"

export
HasNames (NHead free) where
  full defs (NRef k n) = NRef k <$> full defs n
  full defs hd = pure hd

  resolved defs (NRef k n) = NRef k <$> resolved defs n
  resolved defs hd = pure hd

export
HasNames (NF free) where
  full defs (NBind fc x bd f) = pure $ NBind fc x bd f
  full defs (NApp fc hd xs) = pure $ NApp fc !(full defs hd) xs
  full defs (NDCon fc n tag arity xs) = pure $ NDCon fc !(full defs n) tag arity xs
  full defs (NTCon fc n arity xs) = pure $ NTCon fc !(full defs n) arity xs
  full defs (NAs fc side nf nf1) = pure $ NAs fc side !(full defs nf) !(full defs nf1)
  full defs (NDelayed fc lz nf) = pure $ NDelayed fc lz !(full defs nf)
  full defs (NDelay fc lz cl cl1) = pure $ NDelay fc lz cl cl1
  full defs (NForce fc lz nf xs) = pure $ NForce fc lz !(full defs nf) xs
  full defs (NPrimVal fc cst) = pure $ NPrimVal fc cst
  full defs (NErased fc imp) = pure $ NErased fc imp
  full defs (NType fc n) = pure $ NType fc !(full defs n)

  resolved defs (NBind fc x bd f) = pure $ NBind fc x bd f
  resolved defs (NApp fc hd xs) = pure $ NApp fc !(resolved defs hd) xs
  resolved defs (NDCon fc n tag arity xs) = pure $ NDCon fc !(resolved defs n) tag arity xs
  resolved defs (NTCon fc n arity xs) = pure $ NTCon fc !(resolved defs n) arity xs
  resolved defs (NAs fc side nf nf1) = pure $ NAs fc side !(resolved defs nf) !(resolved defs nf1)
  resolved defs (NDelayed fc lz nf) = pure $ NDelayed fc lz !(resolved defs nf)
  resolved defs (NDelay fc lz cl cl1) = pure $ NDelay fc lz cl cl1
  resolved defs (NForce fc lz nf xs) = pure $ NForce fc lz !(resolved defs nf) xs
  resolved defs (NPrimVal fc cst) = pure $ NPrimVal fc cst
  resolved defs (NErased fc imp) = pure $ NErased fc imp
  resolved defs (NType fc n) = pure $ NType fc !(resolved defs n)

export
{free : _} -> Show (NF free) where
  show (NBind _ x (Lam _ c info ty) _)
    = "\\" ++ withPiInfo info (showCount c ++ show x ++ " : " ++ show ty) ++
      " => [closure]"
  show (NBind _ x (Let _ c val ty) _)
    = "let " ++ showCount c ++ show x ++ " : " ++ show ty ++
      " = " ++ show val ++ " in [closure]"
  show (NBind _ x (Pi _ c info ty) _)
    = withPiInfo info (showCount c ++ show x ++ " : " ++ show ty) ++
      " -> [closure]"
  show (NBind _ x (PVar _ c info ty) _)
    = withPiInfo info ("pat " ++ showCount c ++ show x ++ " : " ++ show ty) ++
      " => [closure]"
  show (NBind _ x (PLet _ c val ty) _)
    = "plet " ++ showCount c ++ show x ++ " : " ++ show ty ++
      " = " ++ show val ++ " in [closure]"
  show (NBind _ x (PVTy _ c ty) _)
    = "pty " ++ showCount c ++ show x ++ " : " ++ show ty ++
      " => [closure]"
  show (NApp _ hd args) = "%NApp " ++ show hd ++ " [" ++ show (length args) ++ " closures]"
  show (NDCon _ n _ _ args) = "%NDCon " ++ show n ++ " [" ++ show (length args) ++ " closures]"
  show (NTCon _ n _ args) = "%NTCon " ++ show n ++ " [" ++ show (length args) ++ " closures]"
  show (NAs _ _ n tm) = "%NAs " ++ show n ++ "@" ++ show tm
  show (NDelayed _ _ tm) = "%Delayed " ++ show tm
  show (NDelay {}) = "%Delay [closure]"
  show (NForce _ _ tm args) = "%Force " ++ show tm ++ " [" ++ show (length args) ++ " closures]"
  show (NPrimVal _ c) = show c
  show (NErased {}) = "[__]"
  show (NType {}) = "Type"
