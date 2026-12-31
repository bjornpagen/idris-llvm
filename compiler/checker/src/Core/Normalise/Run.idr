-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| The evaluator's pure steps (`Core.Normalise.Eval`) and its read-back's
||| (`Core.Normalise.Quote`): what each decides, and what it makes of a
||| value where it runs nothing.
module Core.Normalise.Run

import Core.Case.CaseTree
import Core.Context
import Core.Env
import public Core.Evaluation
import Core.Meta.Store
import Core.Primitives
import Core.Value

import Array
import Data.Nat
import Data.Vect
import Libraries.Data.List.SizeOf
import Libraries.Data.WithDefault

%default total

||| The arguments a run applies, the first applied first, each with the
||| location of the application that gave it.
public export
Stack : Scoped
Stack vars = List (FC, Closure vars)

||| A closure of a term in a local environment: a local of the environment
||| is the closure the environment holds for it; any other term is closed
||| over the environment as it is.
public export
mkClosure : {0 free, vars, ext : Scope} ->
            (o : Outer free ext) -> Evaluation ->
            LocalEnv free vars -> Env Term free ->
            Term (vars ++ ext) -> Closure free
mkClosure o opts EmptyL env tm = MkClosure o opts EmptyL env tm
mkClosure o opts locs env tm@(Local _ _ ix) = lookupOrClose ix.unIx locs
  where
    lookupOrClose : {0 vs : Scope} -> Int -> LocalEnv free vs -> Closure free
    lookupOrClose _ EmptyL = MkClosure o opts locs env tm
    lookupOrClose i (ConsL x rest) = if i == 0 then x else lookupOrClose (i - 1) rest
mkClosure o opts locs env tm = MkClosure o opts locs env tm

||| A value as the function, over a binder, that applies it to its argument.
public export
etaExpanded : FC -> Name -> Binder (Closure free) -> Env Term free -> NF free -> NF free
etaExpanded fc x b env v =
  NBind fc x b (Evaluating {x} Leaf defaultOpts env (ConsL {x} (MkNFClosure defaultOpts env v) EmptyL)
                 (App fc (Local fc Nothing (MkIx 1)) (Local fc Nothing (MkIx 0))) [])

||| Close a binder's PiInfo over the local environment without allocating a
||| higher-order `map` closure.
public export
closePi : {0 free, vars, ext : Scope} ->
          (o : Outer free ext) -> Evaluation ->
          LocalEnv free vars -> Env Term free ->
          PiInfo (Term (vars ++ ext)) -> PiInfo (Closure free)
closePi _ _ _ _ Implicit = Implicit
closePi _ _ _ _ Explicit = Explicit
closePi _ _ _ _ AutoImplicit = AutoImplicit
closePi o opts locs env (DefImplicit t) = DefImplicit (mkClosure o opts locs env t)

||| Close a binder's subterms over the local environment without allocating a
||| higher-order `map` closure.
public export
closeBinder : {0 free, vars, ext : Scope} ->
              (o : Outer free ext) -> Evaluation ->
              LocalEnv free vars -> Env Term free ->
              Binder (Term (vars ++ ext)) -> Binder (Closure free)
closeBinder o opts locs env (Lam fc c p ty) = Lam fc c (closePi o opts locs env p) (mkClosure o opts locs env ty)
closeBinder o opts locs env (Let fc c val ty) = Let fc c (mkClosure o opts locs env val) (mkClosure o opts locs env ty)
closeBinder o opts locs env (Pi fc c p ty) = Pi fc c (closePi o opts locs env p) (mkClosure o opts locs env ty)
closeBinder o opts locs env (PVar fc c p ty) = PVar fc c (closePi o opts locs env p) (mkClosure o opts locs env ty)
closeBinder o opts locs env (PLet fc c val ty) = PLet fc c (mkClosure o opts locs env val) (mkClosure o opts locs env ty)
closeBinder o opts locs env (PVTy fc c ty) = PVTy fc c (mkClosure o opts locs env ty)

||| The level in a scope `f` deep of a variable past every local one. A leaf
||| binds none past its own, so an index there is a mistake, and its negative
||| level stands for no variable.
public export
outerLvl : (f : Int) -> Outer free ext -> Ix -> Lvl
outerLvl f Whole (MkIx i) = MkLvl (f - i - 1)
outerLvl _ Leaf (MkIx i) = MkLvl (-1 - i)
outerLvl f (Tail shift _) (MkIx i) = MkLvl (f - shift.sizeInt - i - 1)

||| What an evaluation does with a `let` it meets (`LetHandling`): one
||| that runs every definition puts the value in; one that only reduces
||| keeps the `let`; one that inlines for the totality check shares it.
public export
letHandling : Running -> LetHandling
letHandling RunsAllPrimitives = PutsIn
letHandling RunsSharedPrimitives = PutsIn
letHandling RunsSharingLets = Shares
letHandling InlinesForTotalityEveryHole = Shares
letHandling InlinesForTotalityRelevantHoles = Shares
letHandling ReducesOnlyEveryHole = Keeps
letHandling ReducesOnlyRelevantHoles = Keeps

||| Whether an applied function stays, as a `let` of its argument: where
||| totality is checked, so that an argument the function drops, run all the
||| same, is seen. Anywhere else the argument is put in.
public export
keepsApplied : Running -> Bool
keepsApplied InlinesForTotalityEveryHole = True
keepsApplied InlinesForTotalityRelevantHoles = True
keepsApplied _ = False

||| Whether an evaluation runs a pattern-matching definition it unfolds:
||| every one, or, running only some, one that always reduces or one it
||| inlines for the totality check.
public export
runsDefinition : Running -> (alwaysReduces : Bool) -> List DefFlag -> Bool
runsDefinition RunsAllPrimitives _ _ = True
runsDefinition RunsSharedPrimitives _ _ = True
runsDefinition RunsSharingLets _ _ = True
runsDefinition InlinesForTotalityEveryHole always flags = always || elem TCInline flags
runsDefinition InlinesForTotalityRelevantHoles always flags = always || elem TCInline flags
runsDefinition ReducesOnlyEveryHole always _ = always
runsDefinition ReducesOnlyRelevantHoles always _ = always

||| Whether an evaluation puts in an unknown's solution: every one, or, of
||| the evaluations for relevant holes, one that always reduces or whose
||| unknown is not erased.
public export
runsSolution : Running -> (transparent : Bool) -> RigCount -> Bool
runsSolution InlinesForTotalityRelevantHoles transparent rig = transparent || not (isErased rig)
runsSolution ReducesOnlyRelevantHoles transparent rig = transparent || not (isErased rig)
runsSolution _ _ _ = True

||| Whether the definitions of a namespace a definition is in are ones the
||| evaluation may unfold from the context's namespaces.
public export
visibleIn : Defs -> GlobalDef -> Bool
visibleIn defs d = reducibleInAny (currentNS defs :: nestedNS defs) (fullname d) (collapseDefault (visibility d))

||| What an environment holds for a variable of its scope.
public export
argumentAt : (idx : Nat) -> (0 _ : IsVar nm idx vars) -> LocalEnv free vars -> Closure free
argumentAt Z First (ConsL x _) = x
argumentAt (S idx) (Later p) (ConsL _ loc) = argumentAt idx p loc

||| An environment holding another closure for a variable of its scope.
public export
withArgument : (idx : Nat) -> (0 _ : IsVar nm idx vars) -> Closure free -> LocalEnv free vars -> LocalEnv free vars
withArgument Z First x (ConsL _ loc) = ConsL x loc
withArgument (S idx) (Later p) x (ConsL y loc) = ConsL y (withArgument idx p x loc)

||| What was applied where a run read a closure (`MkReadClosure`): what was
||| written, as a reader of what was written reads it.
public export
appliedOf : Closure free -> Closure free
appliedOf (MkReadClosure applied _ _ _) = appliedOf applied
appliedOf cl = cl

||| Whose evaluation answers what a walk met reading a local's closure, as
||| the evaluator reads one (`Eval.evalLocClosure`): a term's own, at which
||| every reader evaluates the term; a value's or a count's, the run's; a
||| read closure's, as what was applied there; a `let`'s shared variable's,
||| as its value's, which is what reading it evaluates.
public export
slotAsked : Closure free -> AskedOf
slotAsked (MkClosure _ opts _ _ _) = OfEvaluation opts
slotAsked (MkNFClosure {}) = OfTheRun
slotAsked (MkNatClosure {}) = OfTheRun
slotAsked (MkReadClosure applied _ _ _) = slotAsked applied
slotAsked (MkSharedClosure _ val) = slotAsked val
slotAsked (MkMarkedClosure _ val) = slotAsked val

||| Whose evaluation answers what reading a closure on its own met
||| (`Eval.evalClosureGlued`): each closure is read at its own evaluation; a
||| count at none, so at the run's; a `let`'s shared variable as its value.
public export
closureAsked : Closure free -> AskedOf
closureAsked (MkClosure _ opts _ _ _) = OfEvaluation opts
closureAsked (MkNFClosure opts _ _) = OfEvaluation opts
closureAsked (MkNatClosure {}) = OfTheRun
closureAsked (MkReadClosure _ opts _ _) = OfEvaluation opts
closureAsked (MkSharedClosure _ val) = closureAsked val
closureAsked (MkMarkedClosure _ val) = closureAsked val

||| The evaluation a run at `ev` asks a question of.
public export
askedEvaluation : Evaluation -> AskedOf -> Evaluation
askedEvaluation ev OfTheRun = ev
askedEvaluation _ (OfEvaluation e) = e

||| A blocker met in a value read at a slot (`slotAsked`, `closureAsked`),
||| as a question of the run that read it: one the value's own reader would
||| answer is asked of the evaluation the slot was read at.
public export
rebase : AskedOf -> Blocker -> Blocker
rebase (OfEvaluation e) (Waiting OfTheRun w) = Waiting (OfEvaluation e) w
rebase _ b = b

||| A closure a run read on its own (`Eval.evalClosureGlued`), with the value
||| it read, at the evaluation it read it at (`closureAsked`).
public export
readClosure : Evaluation -> Env Term free -> Closure free -> NF free -> Closure free
readClosure ev env cl v = MkReadClosure (appliedOf cl) (askedEvaluation ev (closureAsked cl)) env v

||| Whether a value is already a settled WHNF that `applyStack ... []`
||| and `exposed` leave unchanged.
public export
isSettledNF : NF free -> Bool
isSettledNF (NDCon {}) = True
isSettledNF (NTCon {}) = True
isSettledNF (NPrimVal {}) = True
isSettledNF (NType {}) = True
isSettledNF (NDelay {}) = True
isSettledNF (NErased _ Placeholder) = True
isSettledNF (NErased _ Impossible) = True
isSettledNF (NApp _ (NRef BoundName _) _) = True
isSettledNF _ = False

||| Whether a closure already holds a settled WHNF or closed natural count,
||| so a walk that reads it need not hold it again (`readArgument`).
public export
isSettledClosure : Closure free -> Bool
isSettledClosure (MkNFClosure _ _ nf) = isSettledNF nf
isSettledClosure (MkReadClosure _ _ _ nf) = isSettledNF nf
isSettledClosure (MkNatClosure _ _) = True
isSettledClosure _ = False

||| A local environment with a local read: held with what was applied there
||| (`x`) and the value the walk read, at the evaluation it read it at
||| (`slotAsked`), so that the walk reads it as that value from then on, and
||| so does whoever reads the application the walk stopped at. The
||| environment as it is where the local is already settled.
public export
readArgument : Evaluation -> Env Term free -> (idx : Nat) -> (0 _ : IsVar nm idx vars) ->
               (x : Closure free) -> NF free -> LocalEnv free vars -> LocalEnv free vars
readArgument ev env idx p x nf loc =
  if isSettledClosure x then loc
     else withArgument idx p (MkReadClosure (appliedOf x) (askedEvaluation ev (slotAsked x)) env nf) loc

||| A definition's arguments taken from a stack, as many as its tree's
||| scope binds, the first applied first, and the rest of the stack; or how
||| many short of them the stack is (`S more`).
public export
data ArgsTaken : (free, args : Scope) -> Type where
  AllGiven : LocalEnv free args -> (rest : Stack free) -> ArgsTaken free args
  ShortBy  : (more : Nat) -> ArgsTaken free args

||| Take the closures in application order. Their locations stay in the
||| stack, where `respine` finds them.
public export
argsFromStack : (args : List Name) -> Stack free -> ArgsTaken free args
argsFromStack [] stk = AllGiven EmptyL stk
argsFromStack (_ :: ns) [] = ShortBy (length ns)
argsFromStack (_ :: ns) ((_, cl) :: stk) = case argsFromStack ns stk of
  ShortBy more => ShortBy more
  AllGiven locs rest => AllGiven (ConsL cl locs) rest

||| The stack a definition's walk started from, its arguments as the walk
||| left them.
public export
respine : Stack free -> LocalEnv free args -> Stack free
respine ((fc, _) :: stk) (ConsL cl cls) = (fc, cl) :: respine stk cls
respine rest _ = rest

||| A stack's first arguments, as many as are taken, each with its
||| location, and the rest; or how many short of them the stack is
||| (`S more`).
public export
data Split : Nat -> Scoped where
  SplitAt : Vect n (FC, Closure free) -> (rest : Stack free) -> Split n free
  ShortOf : (more : Nat) -> Split n free

||| A stack's first arguments (`Split`).
public export
takeLocated : (n : Nat) -> Stack free -> Split n free
takeLocated Z stk = SplitAt [] stk
takeLocated (S k) [] = ShortOf k
takeLocated (S k) (arg :: stk) = case takeLocated k stk of
  SplitAt args rest => SplitAt (arg :: args) rest
  ShortOf more => ShortOf more

||| A value a default alternative matches: one whose head is fixed.
public export
concrete : NF free -> Bool
concrete (NDCon {}) = True
concrete (NTCon {}) = True
concrete (NPrimVal {}) = True
concrete (NBind {}) = True
concrete (NType {}) = True
concrete (NDelay {}) = True
concrete _ = False

||| What a walk of a case tree over the closures of its scope came to: a
||| leaf, as the tree holds it, with the local environment that binds the
||| variables of its scope; or a stop, what it stopped at (`Blocker`), with
||| the closures of its scope as it left them, each it read held with what
||| it read (`readArgument`).
public export
data Walked : (t : Scoped) -> (free, args : Scope) -> Type where
  AtLeaf    : {0 leafVars : Scope} -> LocalEnv free leafVars -> t leafVars -> Walked t free args
  StuckWith : Blocker -> LocalEnv free args -> Walked t free args

||| A walk under an alternative's bound names, as the walk of the
||| alternative's own scope: a stop leaves the closures the binding added,
||| which the scrutinee's value holds.
public export
outerWalked : (inner : Scope) -> Walked t free (inner ++ more) -> Walked t free more
outerWalked _ (AtLeaf locs leaf) = AtLeaf locs leaf
outerWalked inner (StuckWith b locs) = StuckWith b (dropInner inner locs)
  where
    dropInner : (ns : Scope) -> LocalEnv free (ns ++ more) -> LocalEnv free more
    dropInner [] l = l
    dropInner (_ :: ns) (ConsL _ l) = dropInner ns l
    dropInner (_ :: _) EmptyL impossible

||| The alternatives a walk tries on a function's result at an argument
||| nothing is known of: where the result may be of the argument, only those
||| before the first that binds a name, which would name a part of it.
export
triedOnResult : ScopeClosure free -> List (CaseAlt' t args) -> List (CaseAlt' t args)
triedOnResult (Applied _ _ sc _) alts = triedOnResult sc alts
triedOnResult (Sharing _ sc) alts = triedOnResult sc alts
triedOnResult (Evaluating _ _ _ _ sc _) alts =
  if isJust (shrink sc (Drop Refl)) then alts else takeWhile bindsNothing alts
  where
    bindsNothing : CaseAlt' t args -> Bool
    bindsNothing (ConCase _ _ names _) = null names
    bindsNothing (DelayCase {}) = False
    bindsNothing _ = True

||| Close a metavariable's arguments over the locals. A temporary index up
||| to the deepest local argument lets all arguments share one traversal.
||| A local beyond the environment stays a term of the outer one.
public export
metaArgs : {0 free, vars, ext : Scope} -> (o : Outer free ext) -> Evaluation ->
           LocalEnv free vars -> Env Term free -> List (Term (Scope.addInner ext vars)) -> List (Closure free)
metaArgs o opts locs env args = case nearest (reach 0 args) locs of
  [] => map (MkClosure o opts locs env) args
  near => closeArgs (length near) (fromList near) args
  where
    reach : Int -> List (Term (Scope.addInner ext vars)) -> Int
    reach deepest [] = deepest
    reach deepest (Local _ _ i :: ts) = reach (max (i.unIx + 1) deepest) ts
    reach deepest (_ :: ts) = reach deepest ts

    nearest : {0 vs : Scope} -> Int -> LocalEnv free vs -> List (Closure free)
    nearest _ EmptyL = []
    nearest k (ConsL c cs) = if k <= 0 then [] else c :: nearest (k - 1) cs

    closeArgs : (n : Nat) -> Vector n (Closure free) -> List (Term (Scope.addInner ext vars)) -> List (Closure free)
    closeArgs _ _ [] = []
    closeArgs n near (t@(Local _ _ i) :: ts) =
      (case (if i.unIx >= 0 then checkIndex n (cast i.unIx) else Nothing) of
         Just j => index1 near j
         Nothing => MkClosure o opts locs env t) :: closeArgs n near ts
    closeArgs n near (t :: ts) = MkClosure o opts locs env t :: closeArgs n near ts

||| Which primitives an evaluation computes (`TableKind`): one that runs
||| every definition, every primitive or only those every backend computes
||| alike, as it chose; one that runs only some, `believe_me` alone.
public export
tableOf : Evaluation -> TableKind
tableOf ev = case ev.running of
  RunsAllPrimitives => EveryPrimitive
  RunsSharedPrimitives => SharedOnly
  RunsSharingLets => EveryPrimitive
  _ => CoercionsOnly

||| Whether two tables compute the same primitives.
public export
sameTable : TableKind -> TableKind -> Bool
sameTable CoercionsOnly CoercionsOnly = True
sameTable SharedOnly SharedOnly = True
sameTable EveryPrimitive EveryPrimitive = True
sameTable _ _ = False

||| The table of primitives an evaluation computes by (`tableOf`).
public export
primitiveTable : Evaluation -> {0 arity : Nat} -> PrimFn arity -> {0 free : Scope} -> Vect arity (NF free) -> Maybe (NF free)
primitiveTable ev op = case tableOf ev of
  CoercionsOnly => coercionOp op
  SharedOnly => sharedOp op
  EveryPrimitive => getOp op

public export
asserts : GlobalDef -> Bool
asserts d =
  let n = fullname d
  in n == NS builtinNS (knownUN Kassert_total) || n == NS builtinNS (knownUN Kassert_smaller)

||| Whether an evaluation unfolds a definition, by its visibility and its
||| verdicts. A solution has neither (`metaUnfolds`); the names in it have theirs.
public export
unfolds : Defs -> Evaluation -> GlobalDef -> Bool
unfolds defs opts res = case opts.unfolding of
  Unrestricted => True
  ByVisibility => visibleIn defs res
  KeepsAssertions => visibleIn defs res && not (asserts res)
  TotalDefinitions => case res.definition of
    Builtin BelieveMe => False
    Builtin Crash => False
    Builtin _ => not res.isEscapeHatch && case res.totality.isCovering of IsCovering => True; _ => False
    PMDef (MkPMDefInfo _ True) _ _ => not res.isEscapeHatch
    _ => isTrustedTotal res && not (asserts res)

||| What a reader sees of a context: what it asked for, unless the context
||| itself shows only what always reduces.
public export
seenIn : Defs -> LookupScope -> LookupScope
seenIn defs ReturnsReducing = ReturnsReducing
seenIn defs ReturnsEvery = lookupReturns (gamma defs)

||| Whether an evaluation puts a solved unknown's solution in its place. The
||| solution has no visibility and no termination verdict of its own; the names
||| in it still need theirs (`unfolds`).
public export
metaUnfolds : Defs -> Evaluation -> LookupScope -> MetaEntry -> Bool
metaUnfolds defs opts scope entry = not (isUnsolvedMeta entry) &&
  case seenIn defs scope of
    ReturnsReducing => entry.transparent
    ReturnsEvery => runsSolution opts.running entry.transparent entry.rig

||| A closed natural of the Prelude's `Nat` held as its count, the natural
||| a function that makes the natural of an `Integer` makes of i, as a
||| value applied to a stack, built of the constructors the maker's flag
||| names (`NaturalMaker`): for i >= 1 `S`, its field the predecessor held by the
||| same count (`MkNatClosure`), and otherwise `Z`, the stack after the
||| constructor's fields, as `ADCon` applies a constructor.
public export
natValueOn : FC -> NaturalMaker -> Integer -> Stack free -> NF free
natValueOn fc m i stk =
  if i >= 1 then NDCon fc m.succ 1 1 ((fc, MkNatClosure m i) :: stk)
            else NDCon fc m.zero 0 0 stk

||| A closed natural held as its count, as a value.
public export
natValue : FC -> NaturalMaker -> Integer -> NF free
natValue fc m i = natValueOn fc m i []

||| A constructor's field as a match binds it. The predecessor of a closed
||| natural held as its count (`MkNatClosure`) is bound as the natural it
||| is, so that a held count is only ever the field of the successor the
||| evaluator built of it (`natValueOn`), which reads back as the literal
||| it stands for (`literalIn`): bound as itself, it would be the field of
||| whatever constructor the match's body applied to it.
public export
fieldOf : Evaluation -> Env Term free -> Closure free -> Closure free
fieldOf opts env (MkNatClosure m i) = MkNFClosure opts env (natValue EmptyFC m (i - 1))
fieldOf _ _ cl = cl

||| A constructor's arguments, the first applied first, bind an
||| alternative's names in order; a constructor applied to fewer or more
||| arguments than the alternative names leaves the match stuck.
public export
caseBound : Evaluation -> Env Term free -> Stack free -> (args : Scope) -> LocalEnv free more ->
            Maybe (LocalEnv free (Scope.addInner more args))
caseBound _ _ [] [] loc = Just loc
caseBound _ _ [] (_ :: _) _ = Nothing
caseBound _ _ (_ :: _) [] _ = Nothing
caseBound ev env ((_, arg) :: args) (_ :: ns) loc =
  ConsL (fieldOf ev env arg) <$> caseBound ev env args ns loc

||| What unfolding an outer local in `env` yields: the `Let`'s unweakened
||| value in its defining tail scope (`IsOuterLet` with `Outer.Tail`), or
||| `NoOuterLet`. Never calls `weakenNs`.
public export
data OuterLetRes : Scope -> Type where
  NoOuterLet : OuterLetRes free
  IsOuterLet : {0 tail : Scope} -> (o : Outer free tail) -> (val : Term tail) -> OuterLetRes free

||| Look up an outer local in `env` for `Eval.evalLocal`: returns the
||| unweakened `Let` value in its defining tail scope when `RunsAll` and the
||| local is a `Let`, avoiding any `weakenNs` AST copy on both `Let` and
||| non-`Let` binders.
public export
outerLetTail : Running -> Maybe Bool -> Ix -> Env Term free -> OuterLetRes free
outerLetTail r mrig ix env =
  if runsAll r && fromMaybe True mrig && ix.unIx >= 0
     then case getBinderTailAt ix env of
            Just (MkBinderTail same shift (Let _ _ val _) _) => IsOuterLet (Tail shift same) val
            _ => NoOuterLet
     else NoOuterLet

||| A delay's part as the read-back evaluates it: solving holes only.
public export
toHolesOnly : Closure vs -> Closure vs
toHolesOnly (MkClosure o opts locs env tm) = MkClosure o ({ running $= delayedRunning } opts) locs env tm
toHolesOnly c = c

sharingLets : Evaluation -> Evaluation
sharingLets opts = case opts.running of
  RunsAllPrimitives => { running := RunsSharingLets } opts
  _ => opts

mutual
  localEnvShareLets : LocalEnv vs ws -> LocalEnv vs ws
  localEnvShareLets EmptyL = EmptyL
  localEnvShareLets (ConsL c cs) = ConsL (toSharedLets c) (localEnvShareLets cs)

  closuresShareLets : List (Closure vs) -> List (Closure vs)
  closuresShareLets [] = []
  closuresShareLets (c :: cs) = toSharedLets c :: closuresShareLets cs

  stackShareLets : List (FC, Closure vs) -> List (FC, Closure vs)
  stackShareLets [] = []
  stackShareLets ((fc, c) :: cs) = (fc, toSharedLets c) :: stackShareLets cs

  piShareLets : PiInfo (Closure vs) -> PiInfo (Closure vs)
  piShareLets (DefImplicit c) = DefImplicit (toSharedLets c)
  piShareLets p = p

  binderShareLets : Binder (Closure vs) -> Binder (Closure vs)
  binderShareLets (Lam fc c p ty) = Lam fc c (piShareLets p) (toSharedLets ty)
  binderShareLets (Let fc c val ty) = Let fc c (toSharedLets val) (toSharedLets ty)
  binderShareLets (Pi fc c p ty) = Pi fc c (piShareLets p) (toSharedLets ty)
  binderShareLets (PVar fc c p ty) = PVar fc c (piShareLets p) (toSharedLets ty)
  binderShareLets (PLet fc c val ty) = PLet fc c (toSharedLets val) (toSharedLets ty)
  binderShareLets (PVTy fc c ty) = PVTy fc c (toSharedLets ty)

  headShareLets : NHead vs -> NHead vs
  headShareLets (NMeta n i args) = NMeta n i (closuresShareLets args)
  headShareLets hd = hd

  unfoldHeadShareLets : UnfoldHead vs -> UnfoldHead vs
  unfoldHeadShareLets (UHSolved n mid margs) = UHSolved n mid (closuresShareLets margs)
  unfoldHeadShareLets hd = hd

  scopeShareLets : ScopeClosure vs -> ScopeClosure vs
  scopeShareLets (Evaluating o opts env locs sc stk) =
    Evaluating o (sharingLets opts) env (localEnvShareLets locs) sc (stackShareLets stk)
  scopeShareLets (Applied opts env sc stk) =
    Applied (sharingLets opts) env (scopeShareLets sc) (stackShareLets stk)
  scopeShareLets (Sharing val sc) =
    Sharing (toSharedLets val) (scopeShareLets sc)

  ||| A closure that shares each `let` it would put in.
  export
  toSharedLets : Closure vs -> Closure vs
  toSharedLets (MkClosure o opts locs env tm) = MkClosure o (sharingLets opts) (localEnvShareLets locs) env tm
  toSharedLets (MkNFClosure opts env nf) = MkNFClosure (sharingLets opts) env (partsShareLets nf)
  toSharedLets (MkNatClosure m i) = MkNatClosure m i
  toSharedLets (MkReadClosure applied opts env nf) = MkReadClosure (toSharedLets applied) (sharingLets opts) env (partsShareLets nf)
  toSharedLets (MkSharedClosure var val) = MkSharedClosure var (toSharedLets val)
  toSharedLets (MkMarkedClosure mark val) = MkMarkedClosure mark (toSharedLets val)

  ||| A value, its head as it was evaluated, whose parts share their `let`s.
  export
  partsShareLets : NF vs -> NF vs
  partsShareLets (NBind fc x b sc) = NBind fc x (binderShareLets b) (scopeShareLets sc)
  partsShareLets (NApp fc f args) = NApp fc (headShareLets f) (stackShareLets args)
  partsShareLets (VGlue fc hd args ev env) = VGlue fc (unfoldHeadShareLets hd) (stackShareLets args) ev env
  partsShareLets (NDCon fc n t ar args) = NDCon fc n t ar (stackShareLets args)
  partsShareLets (NTCon fc n ar args) = NTCon fc n ar (stackShareLets args)
  partsShareLets (NAs fc s a p) = NAs fc s (partsShareLets a) (partsShareLets p)
  partsShareLets (NDelayed fc r v) = NDelayed fc r (partsShareLets v)
  partsShareLets (NDelay fc r ty tm) = NDelay fc r (toSharedLets ty) (toSharedLets tm)
  partsShareLets (NForce fc r tm args) = NForce fc r (partsShareLets tm) (stackShareLets args)
  partsShareLets (NErased fc (Dotted t)) = NErased fc (Dotted (partsShareLets t))
  partsShareLets v = v

------------------------------------------------------------------------------
-- Closed naturals, held by their counts
------------------------------------------------------------------------------

||| The maker of the ones a term's literals name that is the function
||| `n`, if one is: `n` is the very name the literal's term holds, which
||| the maker was read at.
public export
makerNamed : List NaturalMaker -> Name -> Maybe NaturalMaker
makerNamed [] _ = Nothing
makerNamed (m :: ms) n = if m.maker == n then Just m else makerNamed ms n

||| A term as a reader of its constructors reads it: a closed natural held
||| as its count i >= 1, a maker of `makers` applied to the count
||| (`natTerm`), as its outermost constructor over its predecessor, the
||| constructors the maker's flag names, one step in constant time; any
||| other term as itself.
public export
presentNatural : List NaturalMaker -> Term vars -> Term vars
presentNatural makers t@(App fc (Ref rfc Func n) (PrimVal pfc (BI i))) = case makerNamed makers n of
  Just m => if i >= 1
               then App fc (Ref rfc (DataCon succTag 1) m.succ)
                        (if i - 1 >= 1 then App fc (Ref rfc Func n) (PrimVal pfc (BI (i - 1)))
                                       else Ref rfc (DataCon zeroTag 0) m.zero)
               else t
  Nothing => t
presentNatural _ t = t

||| A term as a reader asking what it holds, or comparing two, reads it: a
||| closed natural held as its count, a maker of `makers` applied to the
||| count (`natTerm`), zero where a term applies it to less, holds no variable
||| and no value but the smaller naturals its count says, so it answers at once;
||| presented a successor at a time (`presentNatural`), as only a reader
||| matching on constructors needs it, it would cost its count. Any other
||| term holds no count.
public export
literalCount : List NaturalMaker -> Term vars -> Maybe Integer
literalCount makers (App _ (Ref _ Func n) (PrimVal _ (BI i))) = const (max 0 i) <$> makerNamed makers n
literalCount _ _ = Nothing

||| The count of a closed natural a term writes with a maker's constructors
||| over its literal (`literalCount`) or its zero, as a reader comparing it
||| with a held count reads it: a successor at a time, as many steps as the
||| term has successors, never the count's. Any other term, a variable
||| under the successors among them, holds no count.
public export
writtenCount : NaturalMaker -> Term vars -> Maybe Integer
writtenCount m (Ref _ (DataCon _ _) n) = if n == m.zero then Just 0 else Nothing
writtenCount m (App _ (Ref _ (DataCon _ _) n) a) = if n == m.succ then (+ 1) <$> writtenCount m a else Nothing
writtenCount m t = literalCount [m] t

||| The literal a read-back reads a constructor's fields back as
||| (`natTerm`): a successor's one field the predecessor of a closed
||| natural held as its count (`MkNatClosure`) is that natural.
public export
literalIn : Stack free -> Maybe (Name, Integer)
literalIn [(_, MkNatClosure m i)] = Just (m.maker, i)
literalIn _ = Nothing

||| What an operation reads of an operand's value, a closed natural of the
||| Prelude's `Nat`: its count, and the function that made it with its
||| constructors where a held count holds one (none for zero).
public export
record Counted where
  constructor MkCounted
  made : Maybe NaturalMaker
  count : Integer

||| An operand's value as a closed natural (`Counted`): the Prelude's `Z`
||| or `S`, its field the predecessor of a natural held as its count, or a
||| value that is a natural. The operand's type is the Prelude's `Nat`, so
||| its constructor is told by its tag. Any other value is none, a
||| successor of a computation not yet run among them, and the operation
||| runs its body.
public export
countedOf : NF free -> Maybe Counted
countedOf (NDCon _ _ 0 0 []) = Just (MkCounted Nothing 0)
countedOf (NDCon _ _ 1 1 [(_, MkNatClosure m i)]) = Just (MkCounted (Just m) i)
countedOf (NDCon _ _ 1 1 [(_, MkNFClosure _ _ v)]) = (\c => { count $= (+ 1) } c) <$> countedOf v
countedOf (NDCon _ _ 1 1 [(_, MkReadClosure _ _ _ v)]) = (\c => { count $= (+ 1) } c) <$> countedOf v
countedOf _ = Nothing

-- The Prelude's `Bool`, `False` tagged 0 and `True` 1.
boolValue : FC -> ValueConstructors ValuedTruth -> Bool -> NF free
boolValue fc (TruthOf false true) False = NDCon fc false 0 0 []
boolValue fc (TruthOf false true) True = NDCon fc true 1 0 []

-- The Prelude's `Ordering`, tagged in order.
orderingValue : FC -> ValueConstructors ValuedOrdering -> Ordering -> NF free
orderingValue fc (OrderingOf lt eq gt) LT = NDCon fc lt 0 0 []
orderingValue fc (OrderingOf lt eq gt) EQ = NDCon fc eq 1 0 []
orderingValue fc (OrderingOf lt eq gt) GT = NDCon fc gt 2 0 []

-- A closed natural of a count an operation computed: zero, or one held
-- by its count, made by the function that made an operand; where neither
-- was made by one, both being zero, the body runs.
madeFrom : FC -> ValueConstructors ValuedNatural -> Counted -> Counted -> Integer -> Maybe (NF free)
madeFrom fc (NaturalOf zero succ) a b r =
  if r >= 1 then (\m => natValue fc m r) <$> (a.made <|> b.made) else Just (NDCon fc zero 0 0 [])

-- The quotient or the remainder of two counts, the divisor nonzero: a
-- division by zero leaves the body, whose case for it is impossible, stuck.
dividing : (Integer -> Integer -> Integer) -> FC -> ValueConstructors ValuedNatural -> Counted -> Counted -> Maybe (NF free)
dividing f fc c a b = if b.count >= 1 then madeFrom fc c a b (f a.count b.count) else Nothing

||| An operand's value as an operation reads it, of the kind it reads
||| (`operandKind`): an `Integer` constant, or a closed natural.
public export
data OperandValue : OperandKind -> Type where
  AnInteger : Integer -> OperandValue IntegerOperand
  ANatural  : Counted -> OperandValue NaturalOperand

||| An operand's value read as an operation of the kind reads it, where it
||| is one: an `Integer` constant, or a closed natural (`countedOf`). Any
||| other value is none, and the operation runs its body.
public export
operandValue : (k : OperandKind) -> NF free -> Maybe (OperandValue k)
operandValue IntegerOperand (NPrimVal _ (BI i)) = Just (AnInteger i)
operandValue IntegerOperand _ = Nothing
operandValue NaturalOperand v = ANatural <$> countedOf v

||| What an operation on naturals computes of its operands, each read as it
||| reads them (`operandValue`): for `OfInteger` the natural the function
||| applied, `n`, makes of the constant, and for every other its value on
||| the counts; built of the constructors its flag names. A difference
||| below zero is zero, as `natValue` makes it. Nothing where the
||| operation's body is what decides: a division by zero, or a natural of
||| a count one at least whose operands were made by no function, which
||| only zeros are.
public export
naturalResult : FC -> Name -> (op : NaturalOperation) -> ValueConstructors (operationValued op) ->
                Vect (operands op) (OperandValue (operandKind op)) -> Maybe (NF free)
naturalResult fc n OfInteger (NaturalOf zero succ) [AnInteger i] = Just (natValue fc (MkNaturalMaker n zero succ) i)
naturalResult fc _ ToInteger _ [ANatural a] = Just (NPrimVal fc (BI a.count))
naturalResult fc _ Plus c [ANatural a, ANatural b] = madeFrom fc c a b (a.count + b.count)
naturalResult fc _ Mult c [ANatural a, ANatural b] = madeFrom fc c a b (a.count * b.count)
naturalResult fc _ Minus c [ANatural a, ANatural b] = madeFrom fc c a b (a.count - b.count)
naturalResult fc _ Power c [ANatural a, ANatural b] =
  madeFrom fc c a b (natToInteger (power (integerToNat a.count) (integerToNat b.count)))
naturalResult fc _ Equal c [ANatural a, ANatural b] = Just (boolValue fc c (a.count == b.count))
naturalResult fc _ Compare c [ANatural a, ANatural b] = Just (orderingValue fc c (compare a.count b.count))
naturalResult fc _ AtMost c [ANatural a, ANatural b] = Just (boolValue fc c (a.count <= b.count))
naturalResult fc _ AtLeast c [ANatural a, ANatural b] = Just (boolValue fc c (a.count >= b.count))
naturalResult fc _ Below c [ANatural a, ANatural b] = Just (boolValue fc c (a.count < b.count))
naturalResult fc _ Above c [ANatural a, ANatural b] = Just (boolValue fc c (a.count > b.count))
naturalResult fc _ Quotient c [ANatural a, ANatural b] = dividing div fc c a b
naturalResult fc _ Remainder c [ANatural a, ANatural b] = dividing mod fc c a b

||| The flag that makes a definition a function on naturals the evaluator
||| computes on counts, with the constructors it names, if it has one.
public export
naturalOf : List DefFlag -> Maybe Operating
naturalOf [] = Nothing
naturalOf (NaturalPrimitive o :: _) = Just o
naturalOf (_ :: fs) = naturalOf fs

||| The maker of the naturals of integers a function is, where its flag is
||| that one (`OfInteger`), built of the constructors the flag names.
public export
literalMaker : Name -> Maybe Operating -> Maybe NaturalMaker
literalMaker n (Just (OfInteger ** NaturalOf zero succ)) = Just (MkNaturalMaker n zero succ)
literalMaker _ _ = Nothing

||| The constant a function is applied to, where it is applied to exactly
||| one `Integer` constant, as a closed natural's literal is.
public export
literalConstant : Stack free -> Maybe Integer
literalConstant [(_, MkClosure _ _ _ _ (PrimVal _ (BI i)))] = Just i
literalConstant [(_, MkNFClosure _ _ (NPrimVal _ (BI i)))] = Just i
literalConstant [(_, MkReadClosure _ _ _ (NPrimVal _ (BI i)))] = Just i
literalConstant _ = Nothing

||| A closed natural's literal: a function whose flag makes the natural of
||| an `Integer`, defined by its case tree, applied to exactly an `Integer`
||| constant one at least (`ALiteral`), the literal a held count reads back
||| as, is the natural it makes, its maker and its count, a value whatever
||| the evaluation unfolds, as the constant is. A literal read back
||| (`natTerm`) so evaluates back to itself in every evaluation, as the
||| successors it stands for did. While the function is not yet defined,
||| its own clauses' left-hand sides apply it to constants, which are
||| patterns.
public export
literalMade : Asked -> List DefFlag -> Def -> Maybe (NaturalMaker, Integer)
literalMade (ALiteral n i) flags (PMDef _ _ _) =
  if i >= 1 then (\m => (m, i)) <$> literalMaker n (naturalOf flags) else Nothing
literalMade _ _ _ = Nothing

||| The operands an operation reads off a stack, each with its location,
||| and the arguments past them, where the stack holds exactly the
||| arguments the operation is applied to (`applied`); nothing for a stack
||| that holds fewer or more.
public export
operandsOf : (op : NaturalOperation) -> Stack free -> Maybe (Vect (operands op) (FC, Closure free), Stack free)
operandsOf op stk = case takeLocated (operands op) stk of
  SplitAt ops rest => if length rest == minus (applied op) (operands op) then Just (ops, rest) else Nothing
  ShortOf _ => Nothing

------------------------------------------------------------------------------
-- Where a run stops, and why
------------------------------------------------------------------------------

public export
askedTop : Name -> Stack free -> Asked
askedTop n stk = maybe (AName n) (ALiteral n) (literalConstant stk)

||| The name a question asks about.
public export
askedName : Asked -> Name
askedName (AName n) = n
askedName (ALiteral n _) = n

public export
stuckTop : FC -> Name -> Blocker -> Stack free -> NF free
stuckTop fc n b spine = NApp fc (NRef (StuckOn b) n) spine

||| Glue no reader's scope unfolds, as the stopped run it is: it waits for a
||| reader whose scope shows its definition or its solution.
public export
demoteGlueHead : NF free -> NF free
demoteGlueHead (VGlue fc (UHTopVar n) sp _ _) =
  stuckTop fc n (Waiting OfTheRun (OnRef (askedTop n sp))) sp
demoteGlueHead (VGlue fc (UHSolved n mid margs) sp _ _) =
  NApp fc (NMeta n mid margs) sp
demoteGlueHead v = v

||| What a run decides of a reference before it runs anything, as a reader
||| of a value stopped on the reference decides it again: it stays, and why
||| (`Blocker`); its literal makes a natural (`literalMade`); its case tree
||| is walked; or its primitive is computed.
public export
data Decided : Type where
  Withheld : Blocker -> Decided
  Literal  : NaturalMaker -> Integer -> Decided
  Walks    : List DefFlag -> (args : Scope) -> Body args -> Decided
  Computes : {arity : Nat} -> PrimFn arity -> Decided

||| A reference that waits for a reader whose source, definitions or
||| evaluation answers it.
public export
waits : Asked -> Decided
waits a = Withheld (Waiting OfTheRun (OnRef a))

||| What a run decides of a definition its evaluation unfolds: a
||| pattern-matching one is walked where the evaluation runs it, and waits
||| for one that does where it does not; a primitive is computed; one a
||| later context may yet define or solve waits for it; a constructor, a
||| foreign or external function, or a universe level, never runs.
public export
defDecision : Evaluation -> Asked -> GlobalDef -> Decided
defDecision ev a res = case definition res of
  PMDef info args body =>
    if (info.isSolution && runsSolution ev.running info.alwaysReduce res.multiplicity)
       || runsDefinition ev.running info.alwaysReduce (flags res)
       then Walks (flags res) args body
       else waits a
  Builtin op => Computes op
  DCon {} => Withheld Rigid
  TCon {} => Withheld Rigid
  ExternDef {} => Withheld Rigid
  ForeignDef {} => Withheld Rigid
  UniverseLevel {} => Withheld Rigid
  _ => waits a

||| What stops a local applied: a `let`'s variable, unless known to be no
||| `let`, waits for an evaluation that unfolds it; any other is rigid.
public export
localBlocker : Maybe Bool -> Lvl -> Env Term free -> Blocker
localBlocker (Just False) _ _ = Rigid
localBlocker _ lvl env = case getBinderTailAt (lvlToIx (lengthInt env) lvl) env of
  Just (MkBinderTail _ _ (Let {}) _) => Waiting OfTheRun OnLocalLet
  _ => Rigid

||| What a value a walk scrutinised and could not take apart stops on, as
||| the question its own reader asks: the blocker a name's run stopped on
||| where it waits; an unknown's own question; a local's `let`
||| (`localBlocker`); a forced value's; an as pattern kept. Anything else
||| (a bound name, a definition stopped on what nothing moves or applied to
||| fewer arguments than it takes, which the walk applies to no more, a
||| constructor no alternative takes) is rigid.
public export
blockerOf : Env Term free -> NF free -> Blocker
blockerOf _ (NApp _ (NRef (StuckOn (Waiting a w)) _) _) = Waiting a w
blockerOf _ (NApp _ (NMeta _ i _) _) = Waiting OfTheRun (OnUnknown i)
blockerOf _ (VGlue _ (UHTopVar n) sp _ _) = Waiting OfTheRun (OnRef (askedTop n sp))
blockerOf _ (VGlue _ (UHSolved _ i _) _ _ _) = Waiting OfTheRun (OnUnknown i)
blockerOf env (NApp _ (NLocal mrig lvl _) _) = localBlocker mrig lvl env
blockerOf env (NForce _ _ v _) = blockerOf env v
blockerOf _ (NAs {}) = Waiting OfTheRun OnAsPattern
blockerOf _ _ = Rigid

||| What a primitive applied to exactly its operands, which its table did
||| not compute, stops on: its own question, which each read asks again,
||| where an operand waits (`blockerOf`) for more than another table; no one
||| operand's question would do, as `believe_me` reads only its value. Every
||| read reads a held operand at the table it was read at (`readClosure`), so
||| one waiting for another never moves, and the operation waits for its own.
public export
operationBlocker : Evaluation -> Env Term free -> Asked -> Vect n (NF free) -> Blocker
operationBlocker ev _ _ [] = Waiting OfTheRun (OnPrimitives (tableOf ev))
operationBlocker ev env a (v :: vs) = case blockerOf env v of
  Waiting _ (OnPrimitives _) => operationBlocker ev env a vs
  Waiting _ _ => Waiting OfTheRun (OnRef a)
  _ => operationBlocker ev env a vs

||| A primitive's operands, each held with what its run read
||| (`readClosure`), where they were applied.
public export
readOperands : Evaluation -> Env Term free -> Vect n (FC, Closure free) -> Vect n (NF free) -> Stack free
readOperands _ _ [] [] = []
readOperands ev env ((fc, cl) :: ops) (v :: vs) =
  (fc, readClosure ev env cl v) :: readOperands ev env ops vs
