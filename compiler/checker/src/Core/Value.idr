-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Value

import Core.Context
import Core.Env
import public Core.Evaluation
import Core.TT

import Libraries.Data.IntMap
import Libraries.Data.NatSet
import Libraries.Data.List.SizeOf

%default total

||| Every reduction the program's visibility allows.
export
defaultOpts : Evaluation
defaultOpts = MkEvaluation ByVisibility RunsAllPrimitives RemovesAs

||| Holes' solutions and definitions that always reduce, lambdas applied, a
||| `let` and an as pattern kept.
export
withHoles : Evaluation
withHoles = MkEvaluation ByVisibility ReducesOnlyEveryHole KeepsAs

||| Every definition, whatever its visibility.
export
withAll : Evaluation
withAll = MkEvaluation Unrestricted RunsAllPrimitives RemovesAs

||| The solutions of holes at a relevant quantity and definitions that
||| always reduce, a `let` and an as pattern kept.
export
withArgHoles : Evaluation
withArgHoles = MkEvaluation ByVisibility ReducesOnlyRelevantHoles KeepsAs

||| As `withArgHoles`, and the definitions marked to be inlined for the
||| totality check.
export
tcOnly : Evaluation
tcOnly = MkEvaluation ByVisibility InlinesForTotalityRelevantHoles KeepsAs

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
  ||| One immutable binding per name, nearest first. Closures can share
  ||| the tail when an application adds arguments or reads a local.
  public export
  data LocalEnv : Scope -> Scope -> Type where
    EmptyL : LocalEnv free []
    ConsL  : Closure free -> LocalEnv free vs -> LocalEnv free (x :: vs)

  public export
  data Closure : Scoped where
       MkClosure : {0 vars : Scope} -> {0 ext : Scope} ->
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
       ||| A closure the conversion check found to convert with the one other
       ||| closure of the same mark (`Convert.markOf`). To every other reader
       ||| it is the closure it holds, which has its own environment.
       MkMarkedClosure : (mark : Int) -> (value : Closure free) -> Closure free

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
       Evaluating : {0 x : Name} -> {0 vars : Scope} -> {0 ext : Scope} ->
                    (o : Outer free ext) ->
                    (opts : Evaluation) ->
                    Env Term free -> LocalEnv free vars ->
                    Term (x :: Scope.addInner ext vars) -> List (FC, Closure free) -> ScopeClosure free
       Applied : (opts : Evaluation) -> Env Term free -> ScopeClosure free -> List (FC, Closure free) -> ScopeClosure free
       ||| The scope of a `let` the evaluation shares: its argument is
       ||| shared with the `let`'s value (`MkSharedClosure`).
       Sharing : (value : Closure free) -> ScopeClosure free -> ScopeClosure free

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

  public export
  sizeOf : LocalEnv free vs -> SizeOf vs
  sizeOf EmptyL = zero
  sizeOf (ConsL _ locs) = suc (sizeOf locs)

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
HasNames (NHead free) where
  onNames to defs (NRef k n) = NRef k <$> onNames to defs n
  onNames _ _ hd = pure hd

export
HasNames (NF free) where
  onNames to defs (NApp fc hd xs) = pure $ NApp fc !(onNames to defs hd) xs
  onNames to defs (NDCon fc n tag arity xs) = pure $ NDCon fc !(onNames to defs n) tag arity xs
  onNames to defs (NTCon fc n arity xs) = pure $ NTCon fc !(onNames to defs n) arity xs
  onNames to defs (NAs fc side nf nf1) = pure $ NAs fc side !(onNames to defs nf) !(onNames to defs nf1)
  onNames to defs (NDelayed fc lz nf) = pure $ NDelayed fc lz !(onNames to defs nf)
  onNames to defs (NForce fc lz nf xs) = pure $ NForce fc lz !(onNames to defs nf) xs
  onNames to defs (NType fc n) = pure $ NType fc !(onNames to defs n)
  onNames _ _ nf = pure nf

-- Metavariable (and optionally stuck-reference) indices syntactically
-- reachable in a term, value, or closure, without evaluating or quoting.
-- Shared by `Convert.chkConvCaseBlock` (`Nothing`: metas only) and
-- `Unify.unknownsOfConstraints` (`Just gam`: metas + stuck `OnRef`).
export
termMetas : IntMap () -> Term vs -> IntMap ()
termMetas = foldMetas (\_, i => IntMap.insert i ())

askedMeta : Context -> IntMap () -> Asked -> IntMap ()
askedMeta _ acc (AnUnknown i) = IntMap.insert i () acc
askedMeta gam acc (AName n) = maybe acc (\i => IntMap.insert i () acc) (getNameID n gam)
askedMeta gam acc (ALiteral n _) = maybe acc (\i => IntMap.insert i () acc) (getNameID n gam)

mutual
  closListMetas : Maybe Context -> (IntMap (), IntMap ()) -> List (Closure vs) -> (IntMap (), IntMap ())
  closListMetas _ st [] = st
  closListMetas mg st (c :: cs) = closListMetas mg (closureMetasSeen mg st c) cs

  stackMetas : Maybe Context -> (IntMap (), IntMap ()) -> List (FC, Closure vs) -> (IntMap (), IntMap ())
  stackMetas _ st [] = st
  stackMetas mg st ((_, c) :: cs) = stackMetas mg (closureMetasSeen mg st c) cs

  piClosMetas : Maybe Context -> (IntMap (), IntMap ()) -> PiInfo (Closure vs) -> (IntMap (), IntMap ())
  piClosMetas mg st (DefImplicit c) = closureMetasSeen mg st c
  piClosMetas _ st _ = st

  binderClosMetas : Maybe Context -> (IntMap (), IntMap ()) -> Binder (Closure vs) -> (IntMap (), IntMap ())
  binderClosMetas mg st (Lam _ _ p ty) = closureMetasSeen mg (piClosMetas mg st p) ty
  binderClosMetas mg st (Let _ _ v ty) = closureMetasSeen mg (closureMetasSeen mg st v) ty
  binderClosMetas mg st (Pi _ _ p ty) = closureMetasSeen mg (piClosMetas mg st p) ty
  binderClosMetas mg st (PVar _ _ p ty) = closureMetasSeen mg (piClosMetas mg st p) ty
  binderClosMetas mg st (PLet _ _ v ty) = closureMetasSeen mg (closureMetasSeen mg st v) ty
  binderClosMetas mg st (PVTy _ _ ty) = closureMetasSeen mg st ty

  -- An application stores the entire immutable environment. Following
  -- unreferenced entries turns shared predecessors into a branching tree.
  localEnvMetas : Maybe Context -> (IntMap (), IntMap ()) -> LocalEnv free vs ->
                  Nat -> List Nat -> (IntMap (), IntMap ())
  localEnvMetas _ st EmptyL _ _ = st
  localEnvMetas _ st _ _ [] = st
  localEnvMetas mg st (ConsL c cs) i want@(k :: ks) =
    if i == k then localEnvMetas mg (closureMetasSeen mg st c) cs (S i) ks
              else localEnvMetas mg st cs (S i) want

  captured : Maybe Context -> (IntMap (), IntMap ()) -> LocalEnv free vs ->
             Nat -> Term scope -> (IntMap (), IntMap ())
  captured _ (seen, acc) EmptyL _ tm = (seen, termMetas acc tm)
  captured mg (seen, acc) locs depth tm =
    let (found, slots) = foldDependencies (\_, i => mapFst (IntMap.insert i ()))
                                         (\i => mapSnd (NatSet.insert i))
                                         depth (acc, NatSet.empty) tm
    in localEnvMetas mg (seen, found) locs 0 (NatSet.toList slots)

  headMetas : Maybe Context -> (IntMap (), IntMap ()) -> NHead vs -> (IntMap (), IntMap ())
  headMetas mg (seen, acc) (NMeta _ i args) = closListMetas mg (seen, IntMap.insert i () acc) args
  headMetas (Just gam) (seen, acc) (NRef (StuckOn (Waiting _ (OnRef a))) _) = (seen, askedMeta gam acc a)
  headMetas _ st _ = st

  scopeMetas : Maybe Context -> (IntMap (), IntMap ()) -> ScopeClosure vs -> (IntMap (), IntMap ())
  scopeMetas mg st (Evaluating _ _ _ locs sc stk) =
    stackMetas mg (captured mg st locs 1 sc) stk
  scopeMetas mg st (Applied _ _ sc stk) = stackMetas mg (scopeMetas mg st sc) stk
  scopeMetas mg st (Sharing val sc) = scopeMetas mg (closureMetasSeen mg st val) sc

  nfMetasSeen : Maybe Context -> (IntMap (), IntMap ()) -> NF vs -> (IntMap (), IntMap ())
  nfMetasSeen mg st (NBind _ _ b sc) = scopeMetas mg (binderClosMetas mg st b) sc
  nfMetasSeen mg st (NApp _ hd args) = stackMetas mg (headMetas mg st hd) args
  nfMetasSeen mg st (NDCon _ _ _ _ args) = stackMetas mg st args
  nfMetasSeen mg st (NTCon _ _ _ args) = stackMetas mg st args
  nfMetasSeen mg st (NAs _ _ a p) = nfMetasSeen mg (nfMetasSeen mg st a) p
  nfMetasSeen mg st (NDelayed _ _ t) = nfMetasSeen mg st t
  nfMetasSeen mg st (NDelay _ _ ty a) = closureMetasSeen mg (closureMetasSeen mg st ty) a
  nfMetasSeen mg st (NForce _ _ t args) = stackMetas mg (nfMetasSeen mg st t) args
  nfMetasSeen mg st (NErased _ (Dotted t)) = nfMetasSeen mg st t
  nfMetasSeen _ st _ = st

  closureMetasSeen : Maybe Context -> (IntMap (), IntMap ()) -> Closure vs -> (IntMap (), IntMap ())
  closureMetasSeen mg st (MkClosure _ _ locs _ tm) = captured mg st locs 0 tm
  closureMetasSeen mg st (MkNFClosure _ _ nf) = nfMetasSeen mg st nf
  closureMetasSeen _ st (MkNatClosure _ _) = st
  closureMetasSeen mg st (MkReadClosure applied _ _ nf) = nfMetasSeen mg (closureMetasSeen mg st applied) nf
  closureMetasSeen mg st (MkSharedClosure var val) = closureMetasSeen mg (closureMetasSeen mg st var) val
  closureMetasSeen mg (seen, acc) (MkMarkedClosure mark val) =
    if isJust (IntMap.lookup mark seen) then (seen, acc)
    else closureMetasSeen mg (IntMap.insert mark () seen, acc) val

export
closureMetas : Maybe Context -> IntMap () -> Closure vs -> IntMap ()
closureMetas mg acc cl = snd (closureMetasSeen mg (IntMap.empty, acc) cl)

export
nfMetas : Maybe Context -> IntMap () -> NF vs -> IntMap ()
nfMetas mg acc nf = snd (nfMetasSeen mg (IntMap.empty, acc) nf)
