-- SPDX-License-Identifier: BSD-3-Clause AND MIT
-- Adapted from elaboration-zoo (GluedEval.hs) and smalltt (CoreTypes.hs).
-- Copyright (c) 2016, 2020, 2021, 2026 András Kovács, Edwin Brady, Bjorn Pagen
module Core.Value

import Core.Env
import public Core.Evaluation
import Core.Name.Naturals
import Core.TT

import Data.IORef
import Data.Maybe
import Libraries.Data.IntMap
import Libraries.Data.List.SizeOf
import Libraries.Data.NatSet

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
  Leaf  : Outer free Scope.empty
  Tail  : {0 pref : Scope} -> (shift : SizeOf pref) -> (0 same : pref ++ ext = free) ->
          Outer free ext

||| Whose evaluation answers a question a run stopped at: whichever run
||| reads the value again, or the evaluation a term the run read was made
||| at, which every reader evaluates that term at again.
public export
data AskedOf = OfTheRun | OfEvaluation Evaluation

||| A reference a run asked whether to run: a global name; or a global name
||| applied to exactly one `Integer` constant, which is a closed natural's
||| literal wherever the name makes the naturals of integers, whatever the
||| evaluation.
public export
data Asked = AName Name | ALiteral Name Integer

||| Which primitives an evaluation's table computes (`Run.primitiveTable`):
||| `believe_me` alone, those every backend computes alike, or every one.
public export
data TableKind = CoercionsOnly | SharedOnly | EveryPrimitive

||| A question a run stopped at, to which its source, its definitions or its
||| evaluation said no: whether a reference runs (one absent, hidden, not
||| run or not yet defined); whether an unknown's solution is put in, by the
||| unknown's place in the store, which is no name's; whether a `let`-bound
||| local unfolds; whether an as pattern is removed; whether the table
||| computes the primitive applied to constants.
public export
data Wait : Type where
  OnRef        : Asked -> Wait
  OnUnknown    : Int -> Wait
  OnLocalLet   : Wait
  OnAsPattern  : Wait
  OnPrimitives : TableKind -> Wait

||| What a defined name's run stopped at: what no source, definitions or
||| evaluation moves (`Rigid`); `S more` arguments missing; or a question
||| (`Wait`), with whose evaluation answers it.
public export
data Blocker : Type where
  Rigid        : Blocker
  UnderApplied : (more : Nat) -> Blocker
  Waiting      : AskedOf -> Wait -> Blocker

||| What heads a reference's value: a bound name, or a defined name's run
||| where it stopped, and why.
public export
data RefKind = BoundName | StuckOn Blocker

||| The name type a reference read back is written with.
public export
nameTypeOf : RefKind -> NameType
nameTypeOf BoundName = Bound
nameTypeOf (StuckOn _) = Func

||| Erased `0` scope witness for an `NF` de Bruijn level:
||| `FreeLvl` originates from `vars` (`0 <= lvl < length vars`); `BoundLvl`
||| opens an `NBind` at `depth >= length vars` without allocating `MN` names.
public export
data LvlScope : Lvl -> Scope -> Type where
  FreeLvl  : LvlScope lvl vars
  BoundLvl : (0 binder : Name) -> LvlScope lvl vars

mutual
  ||| One immutable binding per name, nearest first. Closures can share
  ||| the tail when an application adds arguments or reads a local.
  public export
  data LocalEnv : Scope -> Scope -> Type where
    EmptyL : LocalEnv free []
    ConsL  : Closure free -> LocalEnv free vs -> LocalEnv free (x :: vs)

  public export
  data Closure : Scoped where
    MkClosure       : {0 vars : Scope} -> {0 ext : Scope} ->
                      (o : Outer free ext) ->
                      (opts : Evaluation) ->
                      LocalEnv free vars ->
                      Env Term free ->
                      Term (Scope.addInner ext vars) -> Closure free
    MkNFClosure     : Evaluation -> Env Term free -> NF free -> Closure free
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
    MkNatClosure    : NaturalMaker -> Integer -> Closure free
    ||| A closure a run read: what was applied, which a reader of what
    ||| was written reads, and the value it read, at the evaluation it
    ||| read it at, which the evaluator applies again as it applies
    ||| `MkNFClosure`'s. A walk that stops keeps what it read of its
    ||| arguments so, and a reader of the stopped application meets each
    ||| argument's value without running the argument again.
    MkReadClosure   : (applied : Closure free) -> Evaluation -> Env Term free -> (value : NF free) -> Closure free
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
    Applied    : (opts : Evaluation) -> Env Term free -> ScopeClosure free -> List (FC, Closure free) -> ScopeClosure free
    ||| The scope of a `let` the evaluation shares: its argument is
    ||| shared with the `let`'s value (`MkSharedClosure`).
    Sharing    : (value : Closure free) -> ScopeClosure free -> ScopeClosure free

  -- The head of a value: things you can apply arguments to
  public export
  data NHead : Scoped where
    NLocal : Maybe Bool -> (lvl : Lvl) -> (0 w : LvlScope lvl vars) -> NHead vars
    NRef   : RefKind -> Name -> NHead vars
    NMeta  : Name -> Int -> List (Closure vars) -> NHead vars

  ||| Delayable unfolding head (`VGlue`), unifying reducible top-level
  ||| definitions (`UHTopVar`) and solved metavariables (`UHSolved`),
  ||| after `smalltt`'s `UnfoldHead` and `elaboration-zoo/GluedEval.hs`.
  public export
  data UnfoldHead : Scoped where
    UHTopVar : Name -> UnfoldHead vars
    UHSolved : Name -> (mid : Int) -> (margs : List (Closure vars)) -> UnfoldHead vars

  ||| Strictly DAG-acyclic memoization cell for `VGlue`:
  ||| - `Unforced`: 2-field first-order data (0 heap lambda-closure alloc;
  |||   never points back to its own `IORef`, so 0 mutable cycles).
  ||| - `Forced`: cached single-step unfolded `NF`, stamped with all its step
  |||   depended on beside the cell itself: `(key : Int)` (`evalKey`), `(epoch
  |||   : Int)` (`MetaStore.epoch`) and the namespaces it was read from
  |||   (`current`, `nested`), which decide what private and export names unfold.
  public export
  data GlueCache : Scoped where
    Unforced : Evaluation -> Env Term vars -> GlueCache vars
    Forced   : (key : Int) -> (epoch : Int) -> (current : Namespace) -> (nested : List Namespace) ->
               Evaluation -> Env Term vars -> NF vars -> GlueCache vars

  -- Values themselves. 'Closure' is an unevaluated thunk, which means
  -- we can wait until necessary to reduce constructor arguments
  public export
  data NF : Scoped where
    NBind    : FC -> (x : Name) -> Binder (Closure vars) -> ScopeClosure vars -> NF vars
    -- Each closure is associated with the file context of the App node that
    -- had it as an argument. It's necessary so as to not lose file context
    -- information when creating the normal form.
    NApp     : FC -> NHead vars -> List (FC, Closure vars) -> NF vars
    VGlue    : FC -> UnfoldHead vars -> List (FC, Closure vars) ->
               IORef (GlueCache vars) -> NF vars
    -- Its arguments are in the order they are applied.
    NDCon    : FC -> Name -> (tag : Int) -> (arity : Nat) -> List (FC, Closure vars) -> NF vars
    NTCon    : FC -> Name -> (arity : Nat) -> List (FC, Closure vars) -> NF vars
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

public export %inline
freshLvlNF : {0 free : Scope} -> (0 binder : Name) -> FC -> Lvl -> NF free
freshLvlNF binder fc lvl = NApp fc (NLocal (Just False) lvl (BoundLvl binder)) []

public export %inline
freshLvlClosure : {0 free : Scope} -> (0 binder : Name) -> FC -> Env Term free -> Lvl -> Closure free
freshLvlClosure binder fc env lvl = MkNFClosure defaultOpts env (freshLvlNF binder fc lvl)

public export
origOfCache : GlueCache vars -> (Evaluation, Env Term vars)
origOfCache (Unforced ev env) = (ev, env)
origOfCache (Forced _ _ _ _ ev env _) = (ev, env)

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
         Just c  => NPrimVal fc (PrT c)
         Nothing => NTCon fc n Z []
ntCon fc n arity args = NTCon fc n arity args

export
getLoc : NF vars -> FC
getLoc (NBind fc _ _ _) = fc
getLoc (NApp fc _ _) = fc
getLoc (VGlue fc _ _ _) = fc
getLoc (NDCon fc _ _ _ _) = fc
getLoc (NTCon fc _ _ _) = fc
getLoc (NAs fc _ _ _) = fc
getLoc (NDelayed fc _ _) = fc
getLoc (NDelay fc _ _ _) = fc
getLoc (NForce fc _ _ _) = fc
getLoc (NPrimVal fc _) = fc
getLoc (NErased fc _) = fc
getLoc (NType fc _) = fc

||| The metavariables and the definitions a value names, by index. A glued
||| value is asked for its head and arguments, and is not forced.
public export
record NfSeeds where
  constructor MkNfSeeds
  metaIds : IntMap ()
  defIds  : IntMap ()

public export
emptyNfSeeds : NfSeeds
emptyNfSeeds = MkNfSeeds IntMap.empty IntMap.empty

-- Metavariable (and optionally stuck-reference) indices syntactically
-- reachable in a term, value, or closure, without evaluating or quoting.
export
termMetas : IntMap () -> Term vs -> IntMap ()
termMetas = foldMetas (\_, i => IntMap.insert i ())

askedSeed : Maybe (Name -> Maybe Int) -> NfSeeds -> Asked -> NfSeeds
askedSeed Nothing acc _ = acc
askedSeed (Just resolveDef) acc (AName n) =
  maybe acc (\i => { defIds $= IntMap.insert i () } acc) (resolveDef n)
askedSeed (Just resolveDef) acc (ALiteral n _) =
  maybe acc (\i => { defIds $= IntMap.insert i () } acc) (resolveDef n)

mutual
  closListMetas : Maybe (Name -> Maybe Int) -> (IntMap (), NfSeeds) -> List (Closure vs) -> (IntMap (), NfSeeds)
  closListMetas _ st [] = st
  closListMetas mres st (c :: cs) = closListMetas mres (closureMetasSeen mres st c) cs

  stackMetas : Maybe (Name -> Maybe Int) -> (IntMap (), NfSeeds) -> List (FC, Closure vs) -> (IntMap (), NfSeeds)
  stackMetas _ st [] = st
  stackMetas mres st ((_, c) :: cs) = stackMetas mres (closureMetasSeen mres st c) cs

  piClosMetas : Maybe (Name -> Maybe Int) -> (IntMap (), NfSeeds) -> PiInfo (Closure vs) -> (IntMap (), NfSeeds)
  piClosMetas mres st (DefImplicit c) = closureMetasSeen mres st c
  piClosMetas _ st _ = st

  binderClosMetas : Maybe (Name -> Maybe Int) -> (IntMap (), NfSeeds) -> Binder (Closure vs) -> (IntMap (), NfSeeds)
  binderClosMetas mres st (Lam _ _ p ty) = closureMetasSeen mres (piClosMetas mres st p) ty
  binderClosMetas mres st (Let _ _ v ty) = closureMetasSeen mres (closureMetasSeen mres st v) ty
  binderClosMetas mres st (Pi _ _ p ty) = closureMetasSeen mres (piClosMetas mres st p) ty
  binderClosMetas mres st (PVar _ _ p ty) = closureMetasSeen mres (piClosMetas mres st p) ty
  binderClosMetas mres st (PLet _ _ v ty) = closureMetasSeen mres (closureMetasSeen mres st v) ty
  binderClosMetas mres st (PVTy _ _ ty) = closureMetasSeen mres st ty

  -- An application stores the entire immutable environment. Following
  -- unreferenced entries turns shared predecessors into a branching tree.
  localEnvMetas : Maybe (Name -> Maybe Int) -> (IntMap (), NfSeeds) -> LocalEnv free vs ->
                  Nat -> List Nat -> (IntMap (), NfSeeds)
  localEnvMetas _ st EmptyL _ _ = st
  localEnvMetas _ st _ _ [] = st
  localEnvMetas mres st (ConsL c cs) i want@(k :: ks) =
    if i == k then localEnvMetas mres (closureMetasSeen mres st c) cs (S i) ks
              else localEnvMetas mres st cs (S i) want

  captured : Maybe (Name -> Maybe Int) -> (IntMap (), NfSeeds) -> LocalEnv free vs ->
             Int -> Term scope -> (IntMap (), NfSeeds)
  captured _ (seen, acc) EmptyL _ tm = (seen, { metaIds $= (`termMetas` tm) } acc)
  captured mres (seen, acc) locs depth tm =
    let (found, slots) = foldDependencies (\_, i => mapFst (IntMap.insert i ()))
                                          (\i => mapSnd (NatSet.insertInt i))
                                          depth (acc.metaIds, NatSet.empty) tm
    in localEnvMetas mres (seen, { metaIds := found } acc) locs 0 (NatSet.toList slots)

  headMetas : Maybe (Name -> Maybe Int) -> (IntMap (), NfSeeds) -> NHead vs -> (IntMap (), NfSeeds)
  headMetas mres (seen, acc) (NMeta _ i args) =
    closListMetas mres (seen, { metaIds $= IntMap.insert i () } acc) args
  headMetas mres (seen, acc) (NRef (StuckOn (Waiting _ (OnRef a))) _) =
    (seen, askedSeed mres acc a)
  headMetas _ (seen, acc) (NRef (StuckOn (Waiting _ (OnUnknown i))) _) =
    (seen, { metaIds $= IntMap.insert i () } acc)
  headMetas _ st _ = st

  unfoldHeadMetas : Maybe (Name -> Maybe Int) -> (IntMap (), NfSeeds) -> UnfoldHead vs -> (IntMap (), NfSeeds)
  unfoldHeadMetas mres (seen, acc) (UHTopVar n) = (seen, askedSeed mres acc (AName n))
  unfoldHeadMetas mres (seen, acc) (UHSolved _ mid margs) =
    closListMetas mres (seen, { metaIds $= IntMap.insert mid () } acc) margs

  scopeMetas : Maybe (Name -> Maybe Int) -> (IntMap (), NfSeeds) -> ScopeClosure vs -> (IntMap (), NfSeeds)
  scopeMetas mres st (Evaluating _ _ _ locs sc stk) =
    stackMetas mres (captured mres st locs 1 sc) stk
  scopeMetas mres st (Applied _ _ sc stk) = stackMetas mres (scopeMetas mres st sc) stk
  scopeMetas mres st (Sharing val sc) = scopeMetas mres (closureMetasSeen mres st val) sc

  nfMetasSeen : Maybe (Name -> Maybe Int) -> (IntMap (), NfSeeds) -> NF vs -> (IntMap (), NfSeeds)
  nfMetasSeen mres st (NBind _ _ b sc) = scopeMetas mres (binderClosMetas mres st b) sc
  nfMetasSeen mres st (NApp _ hd args) = stackMetas mres (headMetas mres st hd) args
  nfMetasSeen mres st (VGlue _ hd args _) = stackMetas mres (unfoldHeadMetas mres st hd) args
  nfMetasSeen mres st (NDCon _ _ _ _ args) = stackMetas mres st args
  nfMetasSeen mres st (NTCon _ _ _ args) = stackMetas mres st args
  nfMetasSeen mres st (NAs _ _ a p) = nfMetasSeen mres (nfMetasSeen mres st a) p
  nfMetasSeen mres st (NDelayed _ _ t) = nfMetasSeen mres st t
  nfMetasSeen mres st (NDelay _ _ ty a) = closureMetasSeen mres (closureMetasSeen mres st ty) a
  nfMetasSeen mres st (NForce _ _ t args) = stackMetas mres (nfMetasSeen mres st t) args
  nfMetasSeen mres st (NErased _ (Dotted t)) = nfMetasSeen mres st t
  nfMetasSeen _ st _ = st

  closureMetasSeen : Maybe (Name -> Maybe Int) -> (IntMap (), NfSeeds) -> Closure vs -> (IntMap (), NfSeeds)
  closureMetasSeen mres st (MkClosure _ _ locs _ tm) = captured mres st locs 0 tm
  closureMetasSeen mres st (MkNFClosure _ _ nf) = nfMetasSeen mres st nf
  closureMetasSeen _ st (MkNatClosure _ _) = st
  closureMetasSeen mres st (MkReadClosure applied _ _ nf) = nfMetasSeen mres (closureMetasSeen mres st applied) nf
  closureMetasSeen mres st (MkSharedClosure var val) = closureMetasSeen mres (closureMetasSeen mres st var) val
  closureMetasSeen mres (seen, acc) (MkMarkedClosure mark val) =
    if isJust (IntMap.lookup mark seen) then (seen, acc)
    else closureMetasSeen mres (IntMap.insert mark () seen, acc) val

export
nfSeeds : Maybe (Name -> Maybe Int) -> NfSeeds -> NF vs -> NfSeeds
nfSeeds mres acc nf = snd (nfMetasSeen mres (IntMap.empty, acc) nf)

export
closureSeeds : Maybe (Name -> Maybe Int) -> NfSeeds -> Closure vs -> NfSeeds
closureSeeds mres acc cl = snd (closureMetasSeen mres (IntMap.empty, acc) cl)

export
closureMetas : IntMap () -> Closure vs -> IntMap ()
closureMetas acc cl = (closureSeeds Nothing (MkNfSeeds acc IntMap.empty) cl).metaIds
