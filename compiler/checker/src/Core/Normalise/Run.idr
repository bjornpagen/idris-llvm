-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| What Idris's evaluator does, as a relation: one rule for each case of
||| the evaluator (`Core.Normalise.Eval`) and of its read-back
||| (`Core.Normalise.Quote`), so that each of their functions returns, at
||| quantity 0, the rule it took. It is the evaluator's own big-step
||| semantics, the graph of the functions, stated once: a reader that needs
||| to know what a normaliser gave inverts the run it returned, rule by
||| rule, and no second description of the evaluator stands beside this
||| one.
|||
||| Where the evaluator finds a definition it unfolds is a parameter of the
||| run (`Source`). The live context, which the elaborator writes as it
||| goes, tells a run nothing it states: its premises there are trivially
||| true. A fixed table (the frozen context a program over the compiler
||| reads, `Idris.Host`) tells it what it holds of each definition, and its
||| premises are that table's evidence. A rule's premises are otherwise the
||| evaluator's own decisions, each the value of the test it made, so that
||| a run is exactly as strong as the evaluator.
module Core.Normalise.Run

import Core.Case.CaseTree
import Core.Context
import Core.Env
import Core.Normalise.Decoded
import public Core.Evaluation
import Core.Primitives
import Core.Value

import Array

import Data.DPair
import Data.List.HasLength
import Data.List.Quantifiers
import Data.Nat
import Data.So
import Data.Vect

import Libraries.Data.List.SizeOf
import Libraries.Data.WithDefault
import Linear.Notation

%default total

------------------------------------------------------------------------------
-- Where a run finds definitions
------------------------------------------------------------------------------

||| Whether `evalDef` runs a definition at all: a pattern-matching one or a
||| primitive; any other stays applied.
public export
notRunnable : Def -> Bool
notRunnable (PMDef {}) = False
notRunnable (Builtin {}) = False
notRunnable _ = True

||| How the evaluator runs a definition, as it dispatches on it: by its
||| case tree, by its primitive, or not at all, with the fact that says so.
||| The constructors carry nothing at run time: a match on the view
||| refines the definition, which holds the fields.
public export
data DefView : Def -> Type where
  IsMatching : DefView (PMDef info args body)
  IsPrimitive : DefView (Builtin op)
  IsInert : (0 _ : notRunnable d = True) -> DefView d

||| A definition seen as the evaluator runs it (`DefView`).
public export
defView : (d : Def) -> DefView d
defView (PMDef {}) = IsMatching
defView (Builtin {}) = IsPrimitive
defView None = IsInert Refl
defView (ExternDef {}) = IsInert Refl
defView (ForeignDef {}) = IsInert Refl
defView (DCon {}) = IsInert Refl
defView (TCon {}) = IsInert Refl
defView (Hole {}) = IsInert Refl
defView (BySearch {}) = IsInert Refl
defView (Guess {}) = IsInert Refl
defView ImpBind = IsInert Refl
defView (UniverseLevel {}) = IsInert Refl
defView Delayed = IsInert Refl

||| A pattern-matching definition's case tree as a fixed table decoded it,
||| with what it was decoded from: what a run walks where it unfolds the
||| definition.
public export
record DefTree (def : Def) where
  constructor MkDefTree
  info : PMDefInfo
  args : Scope
  {0 body : Body args}
  0 isMatching : def = PMDef info args body
  tree : CaseTree args
  0 decodedFrom : TreeOf body tree

||| How a run runs a definition (`DefView`): a pattern-matching one by the
||| case tree a fixed table decoded; a primitive by its table; any other
||| not at all.
public export
data EntryDef : Def -> Type where
  WalksTree : DefTree d -> EntryDef d
  ComputesPrimitive : {arity : Nat} -> (op : PrimFn arity) -> (0 _ : d = Builtin op) -> EntryDef d
  LeavesApplied : (0 _ : notRunnable d = True) -> EntryDef d

||| How the evaluator runs a definition the reading decoded (`EntryDef`):
||| a pattern-matching one by the case tree the reading decoded, a
||| primitive by its table, any other not at all.
export
runOf : (d : Decoded) -> EntryDef (definition d.global)
runOf d = runFrom (definition d.global) d.body d.bodyRead
  where
    runFrom : (defn : Def) -> (m : Maybe Matched) -> (0 _ : BodyRead defn m) -> EntryDef defn
    runFrom defn m read with (defView defn)
      runFrom (PMDef info args body) (Just m) read | IsMatching
        = WalksTree (MkDefTree info m.args {body = fst (matchedTree read)} (fst (snd (matchedTree read)))
                              m.tree (snd (snd (matchedTree read))))
      runFrom (PMDef info args body) Nothing read | IsMatching = void (alwaysDecoded read)
      runFrom (Builtin op) m read | IsPrimitive = ComputesPrimitive op Refl
      runFrom defn m read | IsInert inert = LeavesApplied inert

||| A table of definitions a run reads in place of the live context: the
||| definitions a reading decoded (`Decoded`), each found by name with what
||| finding it tells (`Finds n d`, which the table's maker states). A run
||| reads an entry's definition, its tree (`runOf`), its type and the two
||| facts unfolding asks of it off the entry itself, as the reading decoded
||| them.
public export
record Table where
  constructor MkTable
  0 Finds : Name -> Decoded -> Type
  find : (n : Name) -> Maybe (Subset Decoded (Finds n))

||| Where a run finds the definitions it unfolds: the live context, by
||| Idris's lookup, or a fixed table.
public export
data Source : Type where
  Live : Source
  Fixed : Table -> Source


------------------------------------------------------------------------------
-- The evaluator's pure steps, which its code and its rules both use
------------------------------------------------------------------------------

||| The arguments a run applies, the first applied first, each with the
||| location of the application that gave it.
public export
Stack : Scoped
Stack vars = List (FC, Closure vars)

||| A closure of a term in a local environment: a local of the environment
||| is the closure the environment holds for it; any other term is closed
||| over the environment as it is.
public export
mkClosure : {vars : _} -> {0 ext : Scope} ->
            (o : Outer free ext) -> Evaluation ->
            LocalEnv free vars -> Env Term free ->
            Term (vars ++ ext) -> Closure free
mkClosure o opts locs env tm@(Local _ _ idx prf)
    = fromMaybe (MkClosure o opts locs env tm) (localAt idx prf locs)
  where
    localAt : {0 vs : Scope} ->
              (idx : Nat) -> (0 p : IsVar nm idx (vs ++ ext)) ->
              LocalEnv free vs -> Maybe (Closure free)
    localAt _ _ EmptyL = Nothing
    localAt idx _ (FrameL len _ vec) = case choose (idx < len) of
      Left lt => Just (index1 vec (natToFinLt idx @{lt}))
      Right _ => Nothing
    localAt Z First (ConsL x _) = Just x
    localAt (S idx) (Later p) (ConsL _ locs) = localAt idx p locs
mkClosure o opts locs env tm = MkClosure o opts locs env tm

||| The De Bruijn index in `free` of a variable at `idx` in `ext`.
public export
outerIdx : Outer free ext -> Nat -> Nat
outerIdx Whole idx = idx
outerIdx Leaf idx = idx
outerIdx (Tail shift _) idx = size shift + idx

||| A variable past every local one is the outer environment's: a leaf binds
||| none of its own past them, so in a leaf there is no such variable; a tail
||| shifts by its prefix size into `free`.
public export
0 outerVar : (o : Outer free ext) -> IsVar nm idx ext -> IsVar nm (outerIdx o idx) free
outerVar Whole p = p
outerVar Leaf First impossible
outerVar Leaf (Later _) impossible
outerVar (Tail shift same) p = rewrite sym same in weakenIsVar shift p

||| Every variable inside a scope of length `len` has index strictly below `len`.
public export
0 isVarLT : HasLength len vars -> IsVar nm idx vars -> LT idx len
isVarLT (S _) First = LTESucc LTEZero
isVarLT (S hl) (Later p) = LTESucc (isVarLT hl p)
isVarLT Z First impossible
isVarLT Z (Later _) impossible

||| A variable at or past a frame of length `len` sits in `ext` at `minus idx len`.
public export
0 dropFrameIsVar : {0 args, ext : Scope} -> {len, idx : Nat} ->
                   HasLength len args -> So (not (idx < len)) ->
                   IsVar nm idx (args ++ ext) ->
                   IsVar nm (minus idx len) ext
dropFrameIsVar {idx} Z _ p = rewrite minusZeroRight idx in p
dropFrameIsVar {idx = S k} (S hl) ge (Later p) = dropFrameIsVar hl ge p
dropFrameIsVar {idx = Z} (S _) ge _ = absurd ge

||| What an evaluation does with a `let` it meets (`LetHandling`): one
||| that runs every definition puts the value in; one that only reduces
||| keeps the `let`; one that inlines for the totality check shares it.
public export
letHandling : Running -> LetHandling
letHandling (RunsAll _) = PutsIn
letHandling (RunsSome (ReducesOnly _) _) = Keeps
letHandling (RunsSome InlinesForTotality _) = Shares

||| A `let` an evaluation keeps bound in a value: as it is, or shared.
public export
data KeptLet : LetHandling -> Type where
  KeptAsIs : KeptLet Keeps
  KeptShared : KeptLet Shares

||| Whether an evaluation shares the `let`s it meets.
public export
sharesLets : LetHandling -> Bool
sharesLets Shares = True
sharesLets _ = False

||| Whether a value is a `let` the evaluation shares (`Eval.opened`).
public export
sharedLet : Evaluation -> NF free -> Bool
sharedLet ev (NBind _ _ (Let {}) _) = sharesLets (letHandling ev.running)
sharedLet _ _ = False

||| A value as a reader taking it apart sees it first: a `let` the
||| evaluation shares, whose scope it reads with the `let`'s value; or
||| anything else.
public export
data SharedView : Evaluation -> NF free -> Type where
  SharedLet : (0 _ : letHandling ev.running = Shares) -> SharedView ev (NBind fc x (Let lfc r val ty) sc)
  NotShared : (0 _ : sharedLet ev v = False) -> SharedView ev v

||| A value seen as `Eval.opened` sees it (`SharedView`).
public export
sharedView : (ev : Evaluation) -> (v : NF free) -> SharedView ev v
sharedView ev (NBind fc x (Let lfc r val ty) sc) with (letHandling ev.running) proof h
  _ | Shares = SharedLet h
  _ | PutsIn = NotShared (rewrite h in Refl)
  _ | Keeps = NotShared (rewrite h in Refl)
sharedView ev (NBind fc x (Lam {}) sc) = NotShared Refl
sharedView ev (NBind fc x (Pi {}) sc) = NotShared Refl
sharedView ev (NBind fc x (PVar {}) sc) = NotShared Refl
sharedView ev (NBind fc x (PLet {}) sc) = NotShared Refl
sharedView ev (NBind fc x (PVTy {}) sc) = NotShared Refl
sharedView ev (NApp {}) = NotShared Refl
sharedView ev (NDCon {}) = NotShared Refl
sharedView ev (NTCon {}) = NotShared Refl
sharedView ev (NAs {}) = NotShared Refl
sharedView ev (NDelayed {}) = NotShared Refl
sharedView ev (NDelay {}) = NotShared Refl
sharedView ev (NForce {}) = NotShared Refl
sharedView ev (NPrimVal {}) = NotShared Refl
sharedView ev (NErased {}) = NotShared Refl
sharedView ev (NType {}) = NotShared Refl

||| Whether a closure is a `let`'s shared variable, which a read back reads
||| as the variable.
public export
isShared : Closure free -> Bool
isShared (MkSharedClosure _ _) = True
isShared _ = False

||| A closure as a read back sees it: a `let`'s shared variable, or not.
public export
data SharedClosure : Closure free -> Type where
  IsShared : (var, val : Closure free) -> SharedClosure (MkSharedClosure var val)
  NotSharedClosure : (0 _ : isShared a = False) -> SharedClosure a

||| A closure seen as a read back sees it (`SharedClosure`).
public export
sharedClosure : (a : Closure free) -> SharedClosure a
sharedClosure (MkSharedClosure var val) = IsShared var val
sharedClosure (MkClosure {}) = NotSharedClosure Refl
sharedClosure (MkNFClosure {}) = NotSharedClosure Refl
sharedClosure (MkNatClosure {}) = NotSharedClosure Refl
sharedClosure (MkReadClosure {}) = NotSharedClosure Refl

||| Whether an evaluation's hole solving runs the solution of what a run
||| asked about: an unknown's, every one, or one at a relevant quantity; a
||| name's, never.
public export
solvesHole : HoleSolving -> Asked -> RigCount -> Bool
solvesHole SolvesEveryHole (AnUnknown _) _ = True
solvesHole SolvesRelevantHoles (AnUnknown _) rigd = not (isErased rigd)
solvesHole _ (AName _) _ = False
solvesHole _ (ALiteral _ _) _ = False

||| Whether an evaluation runs a pattern-matching definition it unfolds:
||| every one, or, running only some, one that always reduces, a hole's
||| solution its hole solving admits, or one it inlines for the totality
||| check. Of a definition the live context holds no more: whether its type
||| computes a type is decided only of a fixed table's (`runsEntry`).
public export
runsDefinition : Running -> (alwaysReduces : Bool) -> Asked ->
                 RigCount -> List DefFlag -> Bool
runsDefinition (RunsAll _) _ _ _ _ = True
runsDefinition (RunsSome inlining holes) always a rigd flags
    = always
      || solvesHole holes a rigd
      || (case inlining of
               InlinesForTotality => elem TCInline flags
               ReducesOnly _ => False)

||| Whether an evaluation runs a pattern-matching entry of a fixed table it
||| unfolds: as `runsDefinition` decides of a definition, and, reducing
||| types beside (`TypesBeside`), every one whose type computes a type, as
||| the table decided (`Decoded.typeComputes`).
public export
runsEntry : Running -> TypeComputing -> (alwaysReduces : Bool) -> Asked ->
            RigCount -> List DefFlag -> Bool
runsEntry (RunsSome (ReducesOnly TypesBeside) _) ComputesAType _ _ _ _ = True
runsEntry running _ always a rigd flags = runsDefinition running always a rigd flags

||| Whether the definitions of a namespace a definition is in are ones the
||| evaluation may unfold from the context's namespaces.
public export
visibleIn : Defs -> GlobalDef -> Bool
visibleIn defs d = reducibleInAny (currentNS defs :: nestedNS defs) (fullname d) (collapseDefault (visibility d))

||| A constructor's arguments, the first applied first, bind an
||| alternative's names in order; a constructor applied to fewer or more
||| arguments than the alternative names leaves the match stuck.
public export
caseBound : List (Closure free) -> (args : Scope) -> LocalEnv free more ->
            Maybe (LocalEnv free (Scope.addInner more args))
caseBound []            []        loc = Just loc
caseBound []            (_ :: _)  loc = Nothing
caseBound (arg :: args) []        loc = Nothing
caseBound (arg :: args) (n :: ns) loc = ConsL arg <$> caseBound args ns loc

||| What was applied where a run read a closure (`MkReadClosure`): what was
||| written, as a reader of what was written reads it.
public export
appliedOf : Closure free -> Closure free
appliedOf (MkReadClosure applied _ _ _) = appliedOf applied
appliedOf cl = cl

||| Whose evaluation answers what a walk met reading a local's closure, as
||| it reads one (`LocClosureRuns`): a term's own, at which every reader
||| evaluates the term; a value's or a count's, the run's; a read closure's,
||| as what was applied there; a `let`'s shared variable's, as its value's,
||| which is what reading it evaluates.
public export
slotAsked : Closure free -> AskedOf
slotAsked (MkClosure _ opts _ _ _) = OfEvaluation opts
slotAsked (MkNFClosure {}) = OfTheRun
slotAsked (MkNatClosure {}) = OfTheRun
slotAsked (MkReadClosure applied _ _ _) = slotAsked applied
slotAsked (MkSharedClosure _ val) = slotAsked val

||| Whose evaluation answers what reading a closure on its own met
||| (`ClosureRuns`): each closure is read at its own evaluation; a count
||| at none, so at the run's; a `let`'s shared variable as its value.
public export
closureAsked : Closure free -> AskedOf
closureAsked (MkClosure _ opts _ _ _) = OfEvaluation opts
closureAsked (MkNFClosure opts _ _) = OfEvaluation opts
closureAsked (MkNatClosure {}) = OfTheRun
closureAsked (MkReadClosure _ opts _ _) = OfEvaluation opts
closureAsked (MkSharedClosure _ val) = closureAsked val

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

||| Whose evaluation answers what a walk met reading the local at an index
||| (`slotAsked`).
public export
localAsked : (idx : Nat) -> (0 _ : IsVar nm idx vars) -> LocalEnv free vars -> AskedOf
localAsked Z First (ConsL x _) = slotAsked x
localAsked (S idx) (Later p) (ConsL _ locs) = localAsked idx p locs
localAsked idx p (FrameL len hl vec) = slotAsked (index1 vec (natToFinLT idx {prf = isVarLT hl p}))
localAsked _ First EmptyL impossible
localAsked _ (Later _) EmptyL impossible

||| A closure a run read on its own (`ClosureRuns`), with the value it read,
||| at the evaluation it read it at (`closureAsked`).
public export
readClosure : Evaluation -> Env Term free -> Closure free -> NF free -> Closure free
readClosure ev env cl v = MkReadClosure (appliedOf cl) (askedEvaluation ev (closureAsked cl)) env v

||| Whether a value is already a settled WHNF that `applyToStack ... []`,
||| `opened`, and `unfolded` leave unchanged.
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

||| Whether a local slot already holds a settled WHNF or closed natural count,
||| so `updateLocal` need not allocate or rebuild `LocalEnv`.
public export
isSettledClosure : Closure free -> Bool
isSettledClosure (MkNFClosure _ _ nf) = isSettledNF nf
isSettledClosure (MkReadClosure _ _ _ nf) = isSettledNF nf
isSettledClosure (MkNatClosure _ _) = True
isSettledClosure _ = False

||| A local environment with the local at an index read: held with what was
||| applied there and the value the walk read, at the evaluation it read it
||| at (`slotAsked`), so that the walk reads it as that value from then on,
||| and so does whoever reads the application the walk stopped at.
||| Skips rebuilding when the slot already holds a settled WHNF or count.
public export
updateLocal : {0 ext : Scope} -> Evaluation -> Env Term free ->
              (idx : Nat) -> (0 p : IsVar nm idx (vars ++ ext)) ->
              LocalEnv free vars -> NF free -> LocalEnv free vars
updateLocal opts env idx p locs nf = fromMaybe locs (tryUpdate idx p locs)
  where
    tryUpdate : {0 vs : Scope} -> (i : Nat) -> (0 q : IsVar nm i (vs ++ ext)) ->
                LocalEnv free vs -> Maybe (LocalEnv free vs)
    tryUpdate _ _ EmptyL = Nothing
    tryUpdate i _ (FrameL len hl vec) = case choose (i < len) of
      Left lt =>
        let j = natToFinLt i @{lt}
            old = index1 vec j in
        if isSettledClosure old
           then Nothing
           else Just (FrameL len hl (Array.Core.update vec [<j]
                        (MkReadClosure (appliedOf old) (askedEvaluation opts (slotAsked old)) env nf)))
      Right _ => Nothing
    tryUpdate Z First (ConsL x locs) =
      if isSettledClosure x
         then Nothing
         else Just (ConsL (MkReadClosure (appliedOf x) (askedEvaluation opts (slotAsked x)) env nf) locs)
    tryUpdate (S i) (Later q) (ConsL x locs) = ConsL x <$> tryUpdate i q locs

||| A definition's arguments taken from a stack, as many as its tree's
||| scope binds, the first applied first: each with the location of its
||| application, and the rest of the stack; or how many short of them the
||| stack is (`S more`).
public export
data ArgsTaken : (free, args : Scope) -> Type where
  AllGiven : All (\_ => FC) args -> LocalEnv free args -> (rest : Stack free) -> ArgsTaken free args
  ShortBy : (more : Nat) -> ArgsTaken free args

takeFCs : (args : Scope) -> Stack free ->
          Either Nat (SizeOf args, All (\_ => FC) args, Stack free)
takeFCs [] stk = Right (zero, [], stk)
takeFCs (_ :: ns) [] = Left (length ns)
takeFCs (_ :: ns) ((fc, _) :: stk) = case takeFCs ns stk of
  Left more => Left more
  Right (sz, fcs, rest) => Right (suc sz, fc :: fcs, rest)

fillFrame : (1 _ : LArray [<totalLen] (Closure free)) ->
            (done, left : Nat) -> (0 _ : done + left = totalLen) ->
            Stack free -> LArray [<totalLen] (Closure free)
fillFrame arr done Z _ _ = arr
fillFrame arr done (S left) eq ((_, cl) :: stk) =
  let 0 next = trans (plusSuccRightSucc done left) eq
      j = natToFinLT done {prf = replace {p = LTE (S done)} next (lteAddRight (S done))} in
  fillFrame (LArray.write1 arr j cl) (S done) left next stk
fillFrame arr _ (S _) _ [] = arr

||| A definition's arguments taken from a stack (`ArgsTaken`): populates a
||| single flat `FrameL` via `LArray.withArray` + `LArray.write1` + `freeze`
||| for 2+ arguments, `ConsL` for 1 argument, and `EmptyL` for 0.
public export
argsFromStack : (args : List Name) -> Stack free -> ArgsTaken free args
argsFromStack [] stk = AllGiven [] EmptyL stk
argsFromStack (_ :: ns) [] = ShortBy (length ns)
argsFromStack [_] ((fc, cl) :: rest) = AllGiven [fc] (ConsL cl EmptyL) rest
argsFromStack (_ :: _ :: ns) [_] = ShortBy (length ns)
argsFromStack (_ :: _ :: ns) ((fc1, c1) :: (fc2, c2) :: stk) =
  case takeFCs ns stk of
    Left more => ShortBy more
    Right (MkSizeOf k hl, fcs, rest) =>
      let vec = unrestricted (LArray.withArray [<S (S k)] c1 (\arr =>
                  LArray.freeze (fillFrame (LArray.write1 arr (FS FZ) c2) 2 k Refl stk))) in
      AllGiven (fc1 :: fc2 :: fcs) (FrameL (S (S k)) (S (S hl)) vec) rest

respineFrame : {0 suf : Scope} -> Vector len (Closure free) ->
               (done, left : Nat) -> (0 _ : done + left = len) ->
               (0 _ : HasLength left suf) ->
               All (\_ => FC) suf -> Stack free -> Stack free
respineFrame vec done Z _ Z [] rest = rest
respineFrame vec done (S left) eq (S hl) (fc :: fcs) rest =
  let 0 next = trans (plusSuccRightSucc done left) eq
      j = natToFinLT done {prf = replace {p = LTE (S done)} next (lteAddRight (S done))} in
  (fc, index1 vec j) :: respineFrame vec (S done) left next hl fcs rest

||| A definition's arguments as its walk left them, put back where they
||| were applied, over the rest of the stack.
public export
respine : All (\_ => FC) args -> LocalEnv free args -> Stack free -> Stack free
respine [] EmptyL rest = rest
respine (fc :: fcs) (ConsL cl cls) rest = (fc, cl) :: respine fcs cls rest
respine fcs (FrameL len hl vec) rest = respineFrame vec Z len Refl hl fcs rest

||| A definition that computes a type, applied to fewer arguments than it
||| takes, as a type's normalisation reads it: its eta-expansion, a lambda
||| for each argument missing, typed as the definition's type types that
||| argument once the arguments given are put in, over the definition
||| applied to every argument, which then unfolds. A type family partially
||| applied (`All (Known s) xs`) is so the type function it stands for,
||| whose body shows where its arguments stand (`\q => Subset (Ix s q) p`),
||| as Idris's own type does, which no reader would see in the application
||| left as it is. Nothing where the type shows fewer arrows than the
||| arguments given and one more.
public export
etaExpansion : (ev : Evaluation) -> Env Term free -> FC -> Name -> ClosedTerm -> Stack free -> Maybe (NF free)
etaExpansion ev env fc hd ty stk = peel [] EmptyL ty stk
  where
    -- The definition applied to the variables of a scope, the outermost
    -- first.
    applied : (vs : Scope) -> Term vs
    applied [] = Ref fc Func hd
    applied (v :: vs) = App fc (weaken (applied vs)) (Local fc Nothing Z First)

    peel : (vs : Scope) -> LocalEnv free vs -> Term vs -> Stack free -> Maybe (NF free)
    peel vs locs (Bind _ x (Pi pfc rig _ dom) sc) ((_, arg) :: rest) = peel (x :: vs) (ConsL arg locs) sc rest
    peel vs locs (Bind _ x (Pi pfc rig _ dom) sc) [] =
      Just (NBind fc x (Lam pfc rig Explicit (MkClosure Leaf ev locs env (ownScope dom)))
                  (Evaluating {x} Leaf ev env locs (ownScope (App fc (weaken (applied vs)) (Local fc Nothing Z First))) []))
    peel _ _ _ _ = Nothing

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

||| The closures of a stack's located arguments, in order.
public export
closuresOf : Vect n (FC, Closure free) -> Vect n (Closure free)
closuresOf [] = []
closuresOf ((_, cl) :: cls) = cl :: closuresOf cls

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

||| The leaf a walk of a case tree reached, with the local environment that
||| binds the variables of its scope, the leaf as the tree holds it.
public export
record Reached (t : Scoped) (free : Scope) where
  constructor MkReached
  {leafVars : Scope}
  locEnv : LocalEnv free leafVars
  leaf : t leafVars

||| What a walk of a case tree over the closures of its scope came to: a
||| leaf; or a stop, what it stopped at (`Blocker`), with the closures of
||| its scope as it left them, each it read held with what it read
||| (`updateLocal`).
public export
data Walked : (t : Scoped) -> (free, args : Scope) -> Type where
  AtLeaf : Reached t free -> Walked t free args
  StuckWith : Blocker -> LocalEnv free args -> Walked t free args

||| What trying one alternative came to: it matched, and the walk under it
||| came to what it came to; or it missed, and the next one is tried.
public export
data AltOutcome : (t : Scoped) -> (free, args : Scope) -> Type where
  Matched : Walked t free args -> AltOutcome t free args
  Missed : AltOutcome t free args

0 hasLengthSplit : {0 ns, more : Scope} -> {len : Nat} ->
                   HasLength len (ns ++ more) ->
                   (LTE (length ns) len, HasLength (minus len (length ns)) more)
hasLengthSplit {ns = []} {len} hl = (LTEZero, rewrite minusZeroRight len in hl)
hasLengthSplit {ns = _ :: _} {len = S _} (S hl) =
  let (fits, rest) = hasLengthSplit hl in (LTESucc fits, rest)
hasLengthSplit {ns = _ :: _} {len = Z} Z impossible

||| A walk under an alternative's bound names, as the walk of the
||| alternative's own scope: a stop leaves the closures the binding added,
||| which the scrutinee's value holds.
public export
outerWalked : (inner : Scope) -> Walked t free (inner ++ more) -> Walked t free more
outerWalked inner (AtLeaf r) = AtLeaf r
outerWalked inner (StuckWith b locs) = StuckWith b (dropInner inner locs)
  where
    dropInner : (ns : Scope) -> LocalEnv free (ns ++ more) -> LocalEnv free more
    dropInner [] locs = locs
    dropInner (_ :: ns) (ConsL _ locs) = dropInner ns locs
    dropInner ns (FrameL len hl vec) =
      let 0 sp = hasLengthSplit {ns} hl in
      FrameL (minus len (length ns)) (snd sp) (Array.Core.drop (length ns) @{fst sp} vec)
    dropInner (_ :: _) EmptyL impossible

||| A metavariable's arguments put under a stack, as the stack its
||| solution is applied to: under no stack, the arguments alone.
public export
metaStack : List (Closure free) -> Stack free -> Stack free
metaStack args [] = map (EmptyFC,) args
metaStack args stk = map (EmptyFC,) args ++ stk

||| A metavariable's arguments closed over a local environment: each local
||| among them the environment's closure for it, read off the environment
||| once, as far as the deepest local argument, so closing k arguments costs
||| k; any other closed as it is, as is a local past the environment, which
||| stays a term of the outer one.
public export
metaArgs : {vars : _} -> {0 ext : Scope} -> (o : Outer free ext) -> Evaluation ->
           LocalEnv free vars -> Env Term free -> List (Term (Scope.addInner ext vars)) -> List (Closure free)
metaArgs o opts EmptyL env args = map (MkClosure o opts EmptyL env) args
metaArgs o opts locs@(FrameL len _ vec) env args = closeArgs len vec args
  where
    closeArgs : (n : Nat) -> Vector n (Closure free) -> List (Term (Scope.addInner ext vars)) -> List (Closure free)
    closeArgs n near [] = []
    closeArgs n near (t@(Local _ _ i _) :: ts)
        = (case checkIndex n i of
                Just j => index1 near j
                Nothing => MkClosure o opts locs env t)
            :: closeArgs n near ts
    closeArgs n near (t :: ts) = MkClosure o opts locs env t :: closeArgs n near ts
metaArgs o opts locs env args = let near = nearest (reach Z args) locs in closeArgs (length near) (fromList near) args
  where
    reach : Nat -> List (Term (Scope.addInner ext vars)) -> Nat
    reach deepest [] = deepest
    reach deepest (Local _ _ i _ :: ts) = reach (max (S i) deepest) ts
    reach deepest (_ :: ts) = reach deepest ts

    takeFrame : {len : Nat} -> Vector len (Closure free) -> (done, want : Nat) -> List (Closure free)
    takeFrame _ _ Z = []
    takeFrame vec done (S want) = case checkIndex len done of
      Just j => index1 vec j :: takeFrame vec (S done) want
      Nothing => []

    nearest : Nat -> LocalEnv free vs -> List (Closure free)
    nearest Z _ = []
    nearest _ EmptyL = []
    nearest n (FrameL _ _ vec) = takeFrame vec Z n
    nearest (S n) (ConsL c cs) = c :: nearest n cs

    closeArgs : (n : Nat) -> Vector n (Closure free) -> List (Term (Scope.addInner ext vars)) -> List (Closure free)
    closeArgs n near [] = []
    closeArgs n near (t@(Local _ _ i _) :: ts)
        = (case checkIndex n i of
                Just j => index1 near j
                Nothing => MkClosure o opts locs env t)
            :: closeArgs n near ts
    closeArgs n near (t :: ts) = MkClosure o opts locs env t :: closeArgs n near ts

||| Which primitives an evaluation computes (`TableKind`): one that runs
||| every definition, every primitive or only those every backend computes
||| alike, as it chose; one that runs only some, `believe_me` alone.
public export
tableOf : Evaluation -> TableKind
tableOf ev = case ev.running of
  RunsAll AllPrimitives => EveryPrimitive
  RunsAll SharedPrimitives => SharedOnly
  RunsSome _ _ => CoercionsOnly

||| Whether two tables compute the same primitives.
public export
sameTable : (a, b : TableKind) -> Dec (a = b)
sameTable CoercionsOnly CoercionsOnly = Yes Refl
sameTable SharedOnly SharedOnly = Yes Refl
sameTable EveryPrimitive EveryPrimitive = Yes Refl
sameTable CoercionsOnly SharedOnly = No (\case Refl impossible)
sameTable CoercionsOnly EveryPrimitive = No (\case Refl impossible)
sameTable SharedOnly CoercionsOnly = No (\case Refl impossible)
sameTable SharedOnly EveryPrimitive = No (\case Refl impossible)
sameTable EveryPrimitive CoercionsOnly = No (\case Refl impossible)
sameTable EveryPrimitive SharedOnly = No (\case Refl impossible)

||| The table of primitives an evaluation computes by (`tableOf`).
public export
primitiveTable : Evaluation -> {0 arity : Nat} -> PrimFn arity -> {free : Scope} -> Vect arity (NF free) -> Maybe (NF free)
primitiveTable ev op = case tableOf ev of
  CoercionsOnly => coercionOp op
  SharedOnly => sharedOp op
  EveryPrimitive => getOp op

||| Why a type's normalisation reads the body of a definition a fixed table
||| holds, wherever the program is read from: its module exports it with
||| its body (`public export`), which every module that imports it unfolds
||| too; or Idris proved it ends, so it unfolds finitely.
public export
data BodyOpen : Decoded -> Type where
  Exported : (0 _ : collapseDefault (visibility e.global) = Public) -> BodyOpen e
  EndsProved : (0 _ : e.ends = ProvedToEnd) -> BodyOpen e

||| A definition's body as a type's normalisation sees it: open, and why
||| (`BodyOpen`); or hidden, since its module keeps it and Idris did not
||| prove it ends. Which module holds `main` decides nothing, so a type the
||| program computes, and every key made of one, is the same type whichever
||| module is main.
public export
data BodyView : Decoded -> Type where
  Open : BodyOpen e -> BodyView e
  Hidden : (0 _ : Not (collapseDefault (visibility e.global) = Public)) -> (0 _ : e.ends = NotProvedToEnd) -> BodyView e

0 exportNotPublic : Export = Public -> Void
exportNotPublic Refl impossible

0 privateNotPublic : Private = Public -> Void
privateNotPublic Refl impossible

-- A body its module keeps, as its verdict leaves it: open where Idris
-- proved it ends, hidden otherwise.
endingView : (e : Decoded) -> (0 _ : Not (collapseDefault (visibility e.global) = Public)) -> BodyView e
endingView e kept with (e.ends) proof proved
  _ | ProvedToEnd = Open (EndsProved proved)
  _ | NotProvedToEnd = Hidden kept proved

||| A definition's body as a type's normalisation sees it (`BodyView`).
public export
bodyView : (e : Decoded) -> BodyView e
bodyView e with (collapseDefault (visibility e.global)) proof vis
  _ | Public = Open (Exported vis)
  _ | Export = endingView e (\same => exportNotPublic (trans (sym vis) same))
  _ | Private = endingView e (\same => privateNotPublic (trans (sym vis) same))

||| Whether a body is open, as the evaluator's decision of whether it
||| unfolds an entry reads it (`unfoldsEntry`).
public export
isOpen : BodyView e -> Bool
isOpen (Open _) = True
isOpen (Hidden _ _) = False

||| Whether the evaluation unfolds a definition the live context holds,
||| which it meets by name or as a hole's solution: every one, or those the
||| program's visibility shows. A type's normalisation unfolds by what the
||| frontend's reading decided of each definition it read (`Decoded`), which
||| only a fixed table holds (`unfoldsEntry`); the live context, which the
||| elaborator writes as it goes, holds no such decision, so a run over it
||| unfolds what the program's visibility shows.
public export
unfolds : Defs -> Evaluation -> GlobalDef -> Bool
unfolds defs opts res = case opts.unfolding of
  Unrestricted => True
  ByVisibility => visibleIn defs res
  ForTypes => visibleIn defs res

||| Whether an evaluation unfolds a definition a fixed table holds
||| (`unfolds`): every one; the program's visibility; or, normalising
||| a type, one whose type computes a type or whose body is open
||| (`bodyView`), but never an implementation.
public export
unfoldsEntry : Defs -> Evaluation -> Decoded -> Bool
unfoldsEntry defs ev e = case ev.unfolding of
  Unrestricted => True
  ByVisibility => visibleIn defs e.global
  ForTypes => case (e.anImplementation, e.typeComputes) of
    (Implementation, _) => False
    (NoImplementation, ComputesAType) => True
    (NoImplementation, ComputesNoType) => isOpen (bodyView e)

||| How an alternative meets the form a scrutinee shows, as the evaluator
||| tries it (`Eval.tryAlt`): through a dot, to what it stands for; a
||| constructor's or type constructor's fields bound to the alternative's
||| names, where it matches by tag or by name; the alternative's subtree,
||| where a primitive type, the type of types, a constant or a default
||| matches; the arrow's domain and codomain bound; a delay's type and value
||| bound; no match, so the next alternative is tried; or stuck, so none
||| is. The evaluator dispatches on `altView`, and every rule of a run names
||| its value, so no case of the evaluator is a fall-through.
public export
data AltView : (free : Scope) -> (t : Scoped) -> (more : Scope) -> Type where
  ThroughDot : NF free -> AltView free t more
  Fields : (args' : List (Closure free)) -> (args : List Name) -> CaseTree' t (Scope.addInner more args) -> AltView free t more
  Subtree : CaseTree' t more -> AltView free t more
  DelayParts : {tyn, argn : Name} -> (ty, arg : Closure free) -> CaseTree' t (tyn :: argn :: more) -> AltView free t more
  Misses : AltView free t more
  Stuck : AltView free t more

||| A closed natural of the Prelude's `Nat` held as its count, the natural
||| a function that makes the natural of an `Integer` makes of i, as a
||| value applied to a stack, built of the constructors the maker's flag
||| names (`NaturalMaker`): for i >= 1 `S`, its field the predecessor held by the
||| same count (`MkNatClosure`), and otherwise `Z`, the stack after the
||| constructor's fields, as `ADCon` applies a constructor.
public export
natValueOn : FC -> NaturalMaker -> Integer -> Stack free -> NF free
natValueOn fc m i stk = if i >= 1 then NDCon fc m.succ 1 1 ((fc, MkNatClosure m i) :: stk) else NDCon fc m.zero 0 0 stk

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
fieldOf opts env cl = cl

||| How an alternative meets a scrutinee's form (`AltView`), clause for
||| clause as the evaluator tries it.
public export
altView : Evaluation -> Env Term free -> NF free -> CaseAlt' t more -> AltView free t more
altView opts env (NErased _ (Dotted tm)) alt = ThroughDot tm
altView opts env (NDCon _ nm tag' arity args') (ConCase x tag args sc)
    = if tag == tag' then Fields (map (fieldOf opts env . snd) args') args sc else Misses
altView opts env (NTCon _ nm arity args') (ConCase nm' tag args sc)
    = if nm == nm' then Fields (map snd args') args sc else Misses
altView opts env (NPrimVal _ c) (ConCase nm tag [] sc)
    = if map PrT (isConstantType (dropNS nm)) == Just c then Subtree sc else Misses
altView opts env (NPrimVal _ c) (ConCase nm tag (_ :: _) sc) = Misses
altView opts env (NType {}) (ConCase nm tag [] sc)
    = case knownRoot nm of
        Just KType => Subtree sc
        _ => Misses
altView opts env (NType {}) (ConCase {}) = Misses
altView opts env (NBind pfc x (Pi fc' r e aty) scty) (ConCase nm tag [s, t] sc)
    = case knownRoot nm of
        Just KArrow => Fields [aty, MkNFClosure opts env (NBind pfc x (Lam fc' r e aty) scty)] [s, t] sc
        _ => Misses
altView opts env (NBind pfc x (Pi fc' r e aty) scty) (ConCase nm tag args sc) = Misses
altView opts env (NDelay _ _ ty arg) (DelayCase tyn argn sc) = DelayParts ty arg sc
altView opts env (NPrimVal _ c') (ConstCase c sc) = if c == c' then Subtree sc else Misses
altView opts env val (DefaultCase sc) = if concrete val then Subtree sc else Stuck
altView opts env _ _ = Stuck

||| Whether a value is a delay (`Eval`'s force reads one by its value).
public export
isDelay : NF free -> Bool
isDelay (NDelay {}) = True
isDelay _ = False

||| Whether a forced value is a delay, with what it is when it is one: what
||| `eval`'s force dispatches on, so the stuck case carries its fact.
public export
data Forced : NF free -> Type where
  IsADelay : (fc : FC) -> (d : Delaying) -> (ty, arg : Closure free) -> Forced (NDelay fc d ty arg)
  NotADelay : (0 _ : isDelay v = False) -> Forced v

||| A value seen as forced (`Forced`).
public export
forcedView : (v : NF free) -> Forced v
forcedView (NDelay fc d ty arg) = IsADelay fc d ty arg
forcedView (NBind {}) = NotADelay Refl
forcedView (NApp {}) = NotADelay Refl
forcedView (NDCon {}) = NotADelay Refl
forcedView (NTCon {}) = NotADelay Refl
forcedView (NAs {}) = NotADelay Refl
forcedView (NDelayed {}) = NotADelay Refl
forcedView (NForce {}) = NotADelay Refl
forcedView (NPrimVal {}) = NotADelay Refl
forcedView (NErased {}) = NotADelay Refl
forcedView (NType {}) = NotADelay Refl

||| A binder the evaluator does not apply to the stack it meets, which it
||| leaves bound with the stack floated into its scope: every binder but a
||| `let` (which has its own rules) and a lambda that has an argument to
||| take.
public export
data Floating : Binder a -> Stack free -> Type where
  FloatingLam : Floating (Lam fc c p ty) []
  FloatingPi : Floating (Pi fc c p ty) stk
  FloatingPVar : Floating (PVar fc c p ty) stk
  FloatingPLet : Floating (PLet fc c val ty) stk
  FloatingPVTy : Floating (PVTy fc c ty) stk

||| What unfolding an outer local in `env` yields: the `Let`'s unweakened
||| value in its defining tail scope (`IsOuterLet` with `Outer.Tail`), or
||| `NoOuterLet`. Never calls `weakenNs`.
public export
data OuterLetRes : Scope -> Type where
  NoOuterLet : OuterLetRes free
  IsOuterLet : {0 tail : Scope} -> (o : Outer free tail) -> (val : Term tail) ->
               OuterLetRes free

||| Look up an outer local in `env` for `Eval.evalLocal`: returns the
||| unweakened `Let` value in its defining tail scope when `RunsAll` and the
||| local is a `Let`, avoiding any `weakenNs` AST copy on both `Let` and
||| non-`Let` binders.
public export
outerLetTail : Running -> Maybe Bool -> {idx : Nat} -> (0 _ : IsVar nm idx free) ->
               Env Term free -> OuterLetRes free
outerLetTail (RunsAll _) mrig p env =
  if fromMaybe True mrig
     then case getBinderTail p env of
               MkBinderTail same shift (Let _ _ val _) _ =>
                 IsOuterLet (Tail shift same) val
               _ => NoOuterLet
     else NoOuterLet
outerLetTail _ _ _ _ = NoOuterLet

||| Whether an evaluation normalises a type.
public export
forTypes : Unfolding -> Bool
forTypes ForTypes = True
forTypes _ = False

||| Whether an evaluation may unfold the implementation a scrutinee is
||| applied as (`Eval.unfolded`): only a type's normalisation over a fixed
||| table, of a function applied. Over the live context, which the
||| elaborator writes as it goes and which holds no verdict yet for what it
||| checks, nothing is unfolded so.
public export
foldsImplementations : Source -> Evaluation -> NF free -> Bool
foldsImplementations Live _ _ = False
foldsImplementations (Fixed _) ev (NApp _ (NRef (StuckOn _) _) _) = forTypes ev.unfolding
foldsImplementations (Fixed _) _ _ = False

||| A scrutinee as `unfolded` dispatches on it: a function applied, where a
||| type's normalisation over a fixed table may unfold it; or kept as it
||| is.
public export
data FoldsView : Source -> Evaluation -> NF free -> Type where
  Unfoldable : (0 _ : ev.unfolding = ForTypes) -> FoldsView (Fixed tbl) ev (NApp fc (NRef (StuckOn b) n) args)
  Kept : (0 _ : foldsImplementations src ev val = False) -> FoldsView src ev val

||| A scrutinee seen as `unfolded` dispatches on it (`FoldsView`).
public export
foldsView : (src : Source) -> (ev : Evaluation) -> (val : NF free) -> FoldsView src ev val
foldsView Live ev val = Kept Refl
foldsView (Fixed tbl) ev (NApp fc (NRef (StuckOn b) n) args) with (ev.unfolding) proof u
  _ | ForTypes = Unfoldable u
  _ | ByVisibility = Kept (rewrite u in Refl)
  _ | Unrestricted = Kept (rewrite u in Refl)
foldsView (Fixed _) ev (NApp _ (NRef BoundName _) _) = Kept Refl
foldsView (Fixed _) ev (NApp _ (NLocal {}) _) = Kept Refl
foldsView (Fixed _) ev (NApp _ (NMeta {}) _) = Kept Refl
foldsView (Fixed _) ev (NBind {}) = Kept Refl
foldsView (Fixed _) ev (NDCon {}) = Kept Refl
foldsView (Fixed _) ev (NTCon {}) = Kept Refl
foldsView (Fixed _) ev (NAs {}) = Kept Refl
foldsView (Fixed _) ev (NDelayed {}) = Kept Refl
foldsView (Fixed _) ev (NDelay {}) = Kept Refl
foldsView (Fixed _) ev (NForce {}) = Kept Refl
foldsView (Fixed _) ev (NPrimVal {}) = Kept Refl
foldsView (Fixed _) ev (NErased {}) = Kept Refl
foldsView (Fixed _) ev (NType {}) = Kept Refl

||| The entry of an implementation a fixed table holds for a name, which a
||| type's normalisation unfolds where a match takes it apart, with why its
||| body is open (`BodyOpen`); none where its body is hidden or the entry
||| is no implementation.
public export
implementationIn : (tbl : Table) -> Name -> Maybe (e : Decoded ** BodyOpen e)
implementationIn tbl n = case tbl.find n of
  Just (Element e _) => case e.anImplementation of
    Implementation => case bodyView e of
      Open opened => Just (e ** opened)
      Hidden _ _ => Nothing
    NoImplementation => Nothing
  Nothing => Nothing

||| Whether a definition always reduces: what a context that shows only
||| such definitions shows (`Context.clearDefs`).
public export
reducesAlways : Decoded -> Bool
reducesAlways e = case runOf e of
  WalksTree tf => alwaysReduce tf.info
  _ => False

||| A fixed table that shows only the definitions that always reduce, as
||| `clearDefs` makes the live context show them.
public export
reducingTable : Table -> Table
reducingTable tbl = { find := shown } tbl
  where
    shown : (n : Name) -> Maybe (Subset Decoded (tbl.Finds n))
    shown n = case tbl.find n of
      Just found => if reducesAlways found.fst then Just found else Nothing
      Nothing => Nothing

||| Where a run finds the definitions that always reduce: the live context
||| through the definitions record `clearDefs` gives; a fixed table by the
||| entries it shows of them (`reducingTable`).
public export
reducingSource : Source -> Source
reducingSource Live = Live
reducingSource (Fixed tbl) = Fixed (reducingTable tbl)

||| The identifier of the read-back's binder names, made once: a nullary
||| definition is computed when the program loads.
public export
levelIdent : Ident
levelIdent = known Kqv

||| The name the read-back gives the variable a binder binds at a level:
||| the binders around it number the levels, so the binders a read-back is
||| under have distinct names, and no counter is kept.
public export
levelName : Int -> Name
levelName level = MN levelIdent level

||| Weaken an `IsVar` across `depth` binders, completely erased (quantity 0).
export
0 weakenIsVarHL : HasLength depth bound -> IsVar nm idx free ->
                  IsVar nm (depth + idx) (bound ++ free)
weakenIsVarHL Z p = p
weakenIsVarHL (S hl) p = Later (weakenIsVarHL hl p)

||| A free variable read back under `depth` binders in O(1) arithmetic.
public export
headLocalAt : (depth : Nat) -> (0 _ : HasLength depth bound) ->
              FC -> Maybe Bool -> {idx : Nat} -> (0 _ : IsVar nm idx free) ->
              Term (bound ++ free)
headLocalAt depth hl fc mrig {idx} p = Local fc mrig (depth + idx) (weakenIsVarHL hl p)

||| A free variable read back under the binders the read-back is under.
public export
headLocal : (bound : Scope) -> FC -> Maybe Bool -> {idx : Nat} -> (0 _ : IsVar nm idx free) -> Term (bound ++ free)
headLocal bound fc mrig p = headLocalAt (length bound) (hasLength bound) fc mrig p

||| A reference read back under the binders the read-back is under: under
||| none, the reference itself. A
||| bound reference is one of the read-back's binders only when it is that
||| binder's name, compared whole, as every other reader resolves a bound
||| name (`refsToLocals`). The conversion check, the unifier, the case
||| builder and the compiler's frontend make bound machine names of their
||| own, each numbering from zero as the read-back numbers its binders, so
||| a number alone took such a name for the binder of that number: the
||| conversion check's eta step equated `\x => \z => k (\y => y) z` with
||| `\x => k (\y => x)`. Identifiers are interned, so the whole comparison
||| is two comparisons of integers. The binders are machine names
||| (`levelName`), so a name of another form is none of them.
public export
headRef : {free : Scope} -> Bounds bound -> FC -> NameType -> Name -> Term (bound ++ free)
headRef None fc nt n = Ref fc nt n
headRef bounds fc Bound n@(MN {}) = refsToLocals bounds (Ref fc Bound n)
headRef bounds fc nt n = Ref fc nt n

0 boundNameAt : {0 bound : Scope} -> {depth : Nat} ->
                HasLength depth bound -> (idx : Nat) -> LT idx depth -> Name
boundNameAt {bound = x :: _} (S _) Z (LTESucc _) = x
boundNameAt {bound = _ :: _} (S hl) (S k) (LTESucc lt) = boundNameAt hl k lt
boundNameAt {bound = []} Z _ lt = absurd lt

0 boundIsVarAt : {0 bound, free : Scope} -> {depth : Nat} ->
                 (hl : HasLength depth bound) -> (idx : Nat) -> (lt : LT idx depth) ->
                 IsVar (boundNameAt hl idx lt) idx (bound ++ free)
boundIsVarAt {bound = x :: _} (S _) Z (LTESucc _) = First
boundIsVarAt {bound = _ :: _} (S hl) (S k) (LTESucc lt) = Later (boundIsVarAt hl k lt)
boundIsVarAt {bound = []} Z _ lt = absurd lt

0 minusSuccLT : (off, depth : Nat) -> LT off depth -> LT (minus depth (S off)) depth
minusSuccLT Z (S d) _ = rewrite minusZeroRight d in reflexive
minusSuccLT (S o) (S d) (LTESucc lt) = lteSuccRight (minusSuccLT o d lt)
minusSuccLT _ Z lt = absurd lt

0 soLT : {a, b : Nat} -> So (a < b) -> LT a b
soLT {a = Z} {b = S _} Oh = LTESucc LTEZero
soLT {a = S j} {b = S k} so = LTESucc (soLT {a = j} {b = k} so)
soLT {a = Z} {b = Z} Oh impossible
soLT {a = S _} {b = Z} Oh impossible

||| How the binders crossed by a read-back are held:
||| - `QLevels base depth hl`: binders were added sequentially as
|||   `levelName base .. levelName (base + depth - 1)`, resolving both
|||   `headLocalQB` and `headRefQB` in O(1) arithmetic with zero `Bounds` walk.
||| - `QGeneral depth hl bs`: arbitrary external `Bounds`, still resolving
|||   `headLocalQB` in O(1) and falling back to `headRef bs` for bound refs.
public export
data QuoteBounds : (nextLevel : Int) -> Scope -> Type where
  QLevels : (base : Int) -> (depth : Nat) -> (0 _ : HasLength depth bound) ->
            QuoteBounds nextLevel bound
  QGeneral : (depth : Nat) -> (0 _ : HasLength depth bound) ->
             Bounds bound -> QuoteBounds nextLevel bound

||| Empty `QuoteBounds` starting at `base`.
public export
emptyQuoteBounds : (base : Int) -> QuoteBounds base Scope.empty
emptyQuoteBounds base = QLevels base Z Z

||| Advance `QuoteBounds` across one more binder at `level`.
public export
pushBound : (x : Name) -> (level : Int) -> QuoteBounds level bound ->
            QuoteBounds (level + 1) (x :: bound)
pushBound _ _ (QLevels base depth hl) = QLevels base (S depth) (S hl)
pushBound x level (QGeneral depth hl bs) = QGeneral (S depth) (S hl) (Add x (levelName level) bs)

||| Parse an external `Bounds bound` at `level` into `QuoteBounds` once at the
||| boundary: empty `None` is immediately `QLevels level Z Z`, and sequential
||| `levelName (level - 1) .. levelName base` becomes `QLevels base depth hl`.
public export
parseBounds : (level : Int) -> (bounds : Bounds bound) -> QuoteBounds level bound
parseBounds level None = QLevels level Z Z
parseBounds level bs = case checkLevels level bs of
  Just (base, MkSizeOf depth hl) => QLevels base depth hl
  Nothing => let MkSizeOf depth hl = Bounds.sizeOf bs in QGeneral depth hl bs
  where
    checkLevels : Int -> Bounds b -> Maybe (Int, SizeOf b)
    checkLevels cur None = Just (cur, zero)
    checkLevels cur (Add _ nm rest) =
      let prev = cur - 1 in
      if nm == levelName prev
         then do (base, sz) <- checkLevels prev rest
                 pure (base, suc sz)
         else Nothing

||| A free variable read back under `QuoteBounds` in O(1).
public export
headLocalQB : QuoteBounds level bound -> FC -> Maybe Bool ->
              {idx : Nat} -> (0 _ : IsVar nm idx free) ->
              Term (bound ++ free)
headLocalQB (QLevels _ depth hl) fc mrig p = headLocalAt depth hl fc mrig p
headLocalQB (QGeneral depth hl _) fc mrig p = headLocalAt depth hl fc mrig p

||| A reference read back under `QuoteBounds` in O(1) for sequential level
||| binders (`QLevels`): checks `ident == levelIdent` (never colliding with
||| `Kconv`/`Kx`/`Ktmp`) and computes De Bruijn index `minus depth (S off)`
||| directly with an erased `IsVar` witness.
public export
headRefQB : {free : Scope} -> QuoteBounds level bound -> FC -> NameType -> Name ->
            Term (bound ++ free)
headRefQB (QLevels _ Z _) fc nt n = Ref fc nt n
headRefQB (QLevels base depth hl) fc Bound n@(MN ident lvl) =
  if ident == levelIdent && lvl >= base
     then let off : Nat = cast (lvl - base) in
          case choose (off < depth) of
            Left lt =>
              if base + cast off == lvl
                 then Local fc Nothing (minus depth (S off))
                        (boundIsVarAt hl (minus depth (S off)) (minusSuccLT off depth (soLT lt)))
                 else Ref fc Bound n
            Right _ => Ref fc Bound n
     else Ref fc Bound n
headRefQB (QLevels _ _ _) fc nt n = Ref fc nt n
headRefQB (QGeneral _ _ bs) fc nt n = headRef bs fc nt n

||| Whether a head is a reference.
public export
isRef : NHead vars -> Bool
isRef (NRef {}) = True
isRef _ = False

||| What a read-back reads a value back as: a term; or the patterns of a
||| left-hand side, at an application's top level or below it, where an
||| application's arguments under a reference are read as they were
||| written (`writtenStack`), seeing only the definitions that always
||| reduce (`argsUnreduced`), so that what a run read of them under every
||| definition is not read back in their place.
public export
data ReadMode : Type where
  ReadsTerms : ReadMode
  ReadsPatterns : (topLevel : Bool) -> ReadMode

||| Whether a read-back reads an application's arguments seeing only the
||| definitions that always reduce: reading patterns, under a reference,
||| below the top level.
public export
argsUnreduced : ReadMode -> NHead vars -> Bool
argsUnreduced ReadsTerms f = False
argsUnreduced (ReadsPatterns topLevel) f = not topLevel && isRef f

||| The mode a read-back reads an application's arguments in: below the
||| top level.
public export
argsMode : ReadMode -> ReadMode
argsMode ReadsTerms = ReadsTerms
argsMode (ReadsPatterns _) = ReadsPatterns False

||| A delay's part as the read-back evaluates it: solving holes only.
public export
toHolesOnly : Closure vs -> Closure vs
toHolesOnly (MkClosure o opts locs env tm) = MkClosure o ({ running $= delayedRunning } opts) locs env tm
toHolesOnly c = c

------------------------------------------------------------------------------
-- Closed naturals, held by their counts
------------------------------------------------------------------------------

||| The maker of the ones a term's literals name that is the function
||| `n`, if one is: `n` is the very name the literal's term holds, which
||| the maker was read at.
public export
makerNamed : List NaturalMaker -> Name -> Maybe NaturalMaker
makerNamed [] n = Nothing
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
                        (if i - 1 >= 1 then App fc (Ref rfc Func n) (PrimVal pfc (BI (i - 1))) else Ref rfc (DataCon zeroTag 0) m.zero)
               else t
  Nothing => t
presentNatural makers t = t

||| A term as a reader asking what it holds, or comparing two, reads it: a
||| closed natural held as its count, a maker of `makers` applied to the
||| count (`natTerm`), holds no variable and no value but the smaller
||| naturals its count says, so the reader answers from the count at once;
||| presented a successor at a time (`presentNatural`), as only a reader
||| matching on constructors needs it, it would cost its count. Any other
||| term holds no count.
public export
literalCount : List NaturalMaker -> Term vars -> Maybe Integer
literalCount makers (App _ (Ref _ Func n) (PrimVal _ (BI i))) = const i <$> makerNamed makers n
literalCount makers t = Nothing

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

||| The literal a read-back of terms reads a constructor's fields back as
||| (`natTerm`): a successor's one field the predecessor of a closed
||| natural held as its count (`MkNatClosure`) is that natural. A pattern
||| is read as the constructors a case tree matches on.
public export
literalIn : ReadMode -> List (FC, Closure free) -> Maybe (Name, Integer)
literalIn ReadsTerms [(_, MkNatClosure m i)] = Just (m.maker, i)
literalIn _ _ = Nothing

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
  ANatural : Counted -> OperandValue NaturalOperand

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
naturalResult fc n ToInteger _ [ANatural a] = Just (NPrimVal fc (BI a.count))
naturalResult fc n Plus c [ANatural a, ANatural b] = madeFrom fc c a b (a.count + b.count)
naturalResult fc n Mult c [ANatural a, ANatural b] = madeFrom fc c a b (a.count * b.count)
naturalResult fc n Minus c [ANatural a, ANatural b] = madeFrom fc c a b (a.count - b.count)
naturalResult fc n Power c [ANatural a, ANatural b] =
  madeFrom fc c a b (natToInteger (power (integerToNat a.count) (integerToNat b.count)))
naturalResult fc n Equal c [ANatural a, ANatural b] = Just (boolValue fc c (a.count == b.count))
naturalResult fc n Compare c [ANatural a, ANatural b] = Just (orderingValue fc c (compare a.count b.count))
naturalResult fc n AtMost c [ANatural a, ANatural b] = Just (boolValue fc c (a.count <= b.count))
naturalResult fc n AtLeast c [ANatural a, ANatural b] = Just (boolValue fc c (a.count >= b.count))
naturalResult fc n Below c [ANatural a, ANatural b] = Just (boolValue fc c (a.count < b.count))
naturalResult fc n Above c [ANatural a, ANatural b] = Just (boolValue fc c (a.count > b.count))
naturalResult fc n Quotient c [ANatural a, ANatural b] = dividing div fc c a b
naturalResult fc n Remainder c [ANatural a, ANatural b] = dividing mod fc c a b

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
literalMade (ALiteral n i) flags (PMDef _ _ _) = if i >= 1 then (\m => (m, i)) <$> literalMaker n (naturalOf flags) else Nothing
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

||| An operand of a function on naturals as its run left it: evaluated, to
||| the value the run read, or not evaluated. The run reads its operands in
||| order and stops at the first that is not what the operation reads
||| (`operandsRun`), so an operand past that one is never evaluated by it.
public export
data OperandState : Scoped where
  Evaluated : NF free -> OperandState free
  Unevaluated : OperandState free

||| An operation's operands as its run read them (`operandsRun`): every one
||| read as the operation reads it, each with its value (`AllRead`), or the
||| run stopped at the first that is not, the operands after it not
||| evaluated (`ReadTo`).
public export
data OperandsRead : OperandKind -> Nat -> Scoped where
  AllRead : Vect n (OperandValue k) -> Vect n (NF free) -> OperandsRead k n free
  ReadTo : Vect n (OperandState free) -> OperandsRead k n free

||| Operands the run evaluated, each to its value.
public export
evaluated : Vect n (NF free) -> Vect n (OperandState free)
evaluated [] = []
evaluated (v :: vs) = Evaluated v :: evaluated vs

||| Operands the run did not evaluate.
public export
unevaluated : Vect n (Closure free) -> Vect n (OperandState free)
unevaluated [] = []
unevaluated (_ :: cls) = Unevaluated :: unevaluated cls

||| An operand read as its operation reads it, before the operands read
||| after it.
public export
readFirst : OperandValue k -> NF free -> OperandsRead k n free -> OperandsRead k (S n) free
readFirst o v (AllRead os vs) = AllRead (o :: os) (v :: vs)
readFirst o v (ReadTo ss) = ReadTo (Evaluated v :: ss)

||| The stack a definition's walk starts from once its run read its
||| operands: each operand the run evaluated held with what it read
||| (`readClosure`), each other as it was applied, then the arguments past
||| them.
public export
operandsStack : Evaluation -> Env Term free -> Vect n (FC, Closure free) -> Vect n (OperandState free) -> Stack free -> Stack free
operandsStack ev env [] [] rest = rest
operandsStack ev env ((fc, cl) :: ops) (Evaluated v :: ss) rest = (fc, readClosure ev env cl v) :: operandsStack ev env ops ss rest
operandsStack ev env ((fc, cl) :: ops) (Unevaluated :: ss) rest = (fc, cl) :: operandsStack ev env ops ss rest

------------------------------------------------------------------------------
-- Where a run stops, and why
------------------------------------------------------------------------------

||| How a reference stays where its run goes no further: a defined name,
||| over the stack its run left; or an unknown, applied to its scope and to
||| the stack it was applied to, whose own index is the question a reader
||| asks again (`AMeta`), so that it holds no blocker.
public export
data Stays : Scoped where
  NameStays : FC -> Name -> Stays free
  UnknownStays : FC -> Name -> Int -> List (Closure free) -> Stack free -> Stays free

||| Where the reference is applied.
public export
staysFC : Stays free -> FC
staysFC (NameStays fc _) = fc
staysFC (UnknownStays fc _ _ _ _) = fc

||| The name a run finds the reference's definition by.
public export
staysName : Stays free -> Name
staysName (NameStays _ n) = n
staysName (UnknownStays _ _ i _ _) = Resolved i

||| The value a reference's run is where it stops (`Blocker`): the name
||| applied to the stack its run left, with why it stopped; the unknown
||| applied as it was.
public export
stuckValue : Stays free -> Blocker -> Stack free -> NF free
stuckValue (NameStays fc n) b spine = NApp fc (NRef (StuckOn b) n) spine
stuckValue (UnknownStays fc m i margs stk) _ _ = NApp fc (NMeta m i margs) stk

||| What a reference applied to a stack asks: a name applied to exactly one
||| `Integer` constant asks whether it makes a literal of it; any other
||| name, whether it runs; an unknown, whether its solution runs.
public export
askedOf : Stays free -> Stack free -> Asked
askedOf (NameStays _ n) stk = maybe (AName n) (ALiteral n) (literalConstant stk)
askedOf (UnknownStays _ _ i _ _) _ = AnUnknown i

||| The name a question asks about.
public export
askedName : Asked -> Name
askedName (AName n) = n
askedName (ALiteral n _) = n
askedName (AnUnknown i) = Resolved i

||| What a reference's definition does once a run decided to unfold it: its
||| literal makes a natural (`literalMade`); its case tree is walked, as
||| the live context holds it or as a fixed table decoded it; or its
||| primitive is computed.
public export
data Answer : Source -> Type where
  Literal : NaturalMaker -> Integer -> Answer src
  WalksLive : List DefFlag -> (args : Scope) -> Body args -> Answer Live
  WalksEntry : (e : Decoded) -> DefTree (definition e.global) -> Answer (Fixed tbl)
  Computes : {arity : Nat} -> PrimFn arity -> Answer src

||| What a run decides of a reference before it runs anything: it stays,
||| and why (`Blocker`); or it is answered (`Answer`). The run itself and a
||| reader of a value stopped on the reference decide alike.
public export
data Decided : Source -> Type where
  Withheld : Blocker -> Decided src
  Answered : Answer src -> Decided src

||| Why a run leaves a definition that runs neither by case tree nor by
||| primitive applied: one a later context may yet define or solve waits
||| for it; a constructor, a foreign or external function, or a universe
||| level, never runs.
public export
inertBlocker : (d : Def) -> (0 _ : notRunnable d = True) -> Asked -> Blocker
inertBlocker None _ a = Waiting OfTheRun (OnRef a)
inertBlocker (Hole {}) _ a = Waiting OfTheRun (OnRef a)
inertBlocker (BySearch {}) _ a = Waiting OfTheRun (OnRef a)
inertBlocker (Guess {}) _ a = Waiting OfTheRun (OnRef a)
inertBlocker Delayed _ a = Waiting OfTheRun (OnRef a)
inertBlocker ImpBind _ a = Waiting OfTheRun (OnRef a)
inertBlocker (DCon {}) _ _ = Rigid
inertBlocker (TCon {}) _ _ = Rigid
inertBlocker (ExternDef {}) _ _ = Rigid
inertBlocker (ForeignDef {}) _ _ = Rigid
inertBlocker (UniverseLevel {}) _ _ = Rigid
inertBlocker (PMDef {}) Refl _ impossible
inertBlocker (Builtin {}) Refl _ impossible

||| What stops a local applied: a `let`'s variable, unless known to be no
||| `let`, waits for an evaluation that unfolds it; any other is rigid.
public export
localBlocker : Maybe Bool -> {idx : Nat} -> (0 _ : IsVar nm idx free) -> Env Term free -> Blocker
localBlocker (Just False) _ _ = Rigid
localBlocker _ {idx = Z} First (Let {} :: _) = Waiting OfTheRun OnLocalLet
localBlocker _ {idx = Z} First (_ :: _) = Rigid
localBlocker mrig {idx = S k} (Later p) (_ :: env) = localBlocker mrig p env

||| What a value a walk scrutinised and could not take apart stops on, as
||| the question its own reader asks: the blocker a name's run stopped on
||| where it waits; an unknown's own question; a local's `let`
||| (`localBlocker`); a forced value's; an as pattern kept. Anything else
||| (a bound name, a definition stopped on what nothing moves or applied to
||| fewer arguments than it takes, which the walk applies to no more, a
||| constructor no alternative takes) is rigid.
public export
blockerOf : Env Term free -> NF free -> Blocker
blockerOf env (NApp _ (NRef (StuckOn (Waiting a w)) _) _) = Waiting a w
blockerOf env (NApp _ (NMeta _ i _) _) = Waiting OfTheRun (OnRef (AnUnknown i))
blockerOf env (NApp _ (NLocal mrig idx p) _) = localBlocker mrig {idx} p env
blockerOf env (NForce _ _ v _) = blockerOf env v
blockerOf env (NAs {}) = Waiting OfTheRun OnAsPattern
blockerOf env _ = Rigid

||| What a primitive applied to exactly its operands, which its table did
||| not compute, stops on: where every operand is rigid (`blockerOf`), its
||| table, which computes every one or waits for a reader whose table
||| computes others; otherwise its own question, which the reader asks
||| again (`Waiting OfTheRun (OnRef a)`), so that each read reads its held
||| operands again. No one operand's question would do: an operation may
||| read only some of its operands (`believe_me` reads only its value).
public export
operationBlocker : Evaluation -> Env Term free -> Asked -> Vect n (NF free) -> Blocker
operationBlocker ev env a [] = case tableOf ev of
  EveryPrimitive => Rigid
  k => Waiting OfTheRun (OnPrimitives k)
operationBlocker ev env a (v :: vs) = case blockerOf env v of
  Waiting _ _ => Waiting OfTheRun (OnRef a)
  _ => operationBlocker ev env a vs

||| A primitive's operands, each held with what its run read
||| (`readClosure`), where they were applied.
public export
readOperands : Evaluation -> Env Term free -> Vect n (FC, Closure free) -> Vect n (NF free) -> Stack free
readOperands ev env [] [] = []
readOperands ev env ((fc, cl) :: ops) (v :: vs) = (fc, readClosure ev env cl v) :: readOperands ev env ops vs

||| A definition's run applied to fewer arguments than it takes (`S more`
||| missing): where a type's normalisation meets a name whose definition
||| computes a type, its eta-expansion (`etaExpansion`); where another
||| evaluation meets one, it stays, a question of the reader's evaluation,
||| which a type's normalisation answers by expanding it; and otherwise it
||| stays, short of arguments.
public export
underApplied : (ev : Evaluation) -> TypeComputing -> Stays free -> ClosedTerm -> Env Term free -> (more : Nat) -> Stack free -> Either Blocker (NF free)
underApplied ev ComputesAType (NameStays fc n) ty env more stk = case ev.unfolding of
  ForTypes => maybe (Left (UnderApplied more)) Right (etaExpansion ev env fc n ty stk)
  ByVisibility => Left (Waiting OfTheRun (OnRef (askedOf (NameStays fc n) stk)))
  Unrestricted => Left (Waiting OfTheRun (OnRef (askedOf (NameStays fc n) stk)))
underApplied _ _ _ _ _ more _ = Left (UnderApplied more)

||| A stack as it was written: each argument a run read as what was applied
||| there (`appliedOf`).
public export
writtenStack : Stack free -> Stack free
writtenStack [] = []
writtenStack ((fc, cl) :: stk) = (fc, appliedOf cl) :: writtenStack stk

------------------------------------------------------------------------------
-- What a run decides of a reference, and what a reader of a stopped run asks
------------------------------------------------------------------------------

||| `defDecision`: what a run decides of a definition the live context
||| holds that the evaluation unfolds: a pattern-matching one is walked
||| where the evaluation runs it, and waits for one that does where it does
||| not; a primitive is computed; any other stays (`inertBlocker`).
public export
data DefDecides : Evaluation -> Asked -> RigCount -> Def -> List DefFlag -> Decided Live -> Type where
  DWalks : (0 _ : runsDefinition ev.running (alwaysReduce info) a rigd flags = True) ->
           DefDecides ev a rigd (PMDef info args body) flags (Answered (WalksLive flags args body))
  DNotRun : (0 _ : runsDefinition ev.running (alwaysReduce info) a rigd flags = False) ->
            DefDecides ev a rigd (PMDef info args body) flags (Withheld (Waiting OfTheRun (OnRef a)))
  DComputes : DefDecides ev a rigd (Builtin op) flags (Answered (Computes op))
  DInert : (0 inert : notRunnable d = True) -> DefDecides ev a rigd d flags (Withheld (inertBlocker d inert a))

||| `entryDecision`: what a run decides of an entry of a fixed table it
||| unfolds, as `defDecision` does of the live context's definition: walked
||| by the tree the table decoded where the evaluation runs it, waiting
||| where it does not; computed; or staying.
public export
data EntryDecides : (tbl : Table) -> Evaluation -> Asked -> Decoded -> Decided (Fixed tbl) -> Type where
  DEntryWalks : (0 _ : runOf e = WalksTree tf) ->
                (0 _ : runsEntry ev.running e.typeComputes (alwaysReduce tf.info) a (multiplicity e.global) (flags e.global) = True) ->
                EntryDecides tbl ev a e (Answered (WalksEntry e tf))
  DEntryNotRun : (0 _ : runOf e = WalksTree tf) ->
                 (0 _ : runsEntry ev.running e.typeComputes (alwaysReduce tf.info) a (multiplicity e.global) (flags e.global) = False) ->
                 EntryDecides tbl ev a e (Withheld (Waiting OfTheRun (OnRef a)))
  DEntryComputes : (0 _ : runOf e = ComputesPrimitive op eq) -> EntryDecides tbl ev a e (Answered (Computes op))
  DEntryInert : (0 _ : runOf e = LeavesApplied inert) -> EntryDecides tbl ev a e (Withheld (inertBlocker (definition e.global) inert a))

||| `refDecision`: what a run decides of a reference it asks about
||| (`Asked`) before it runs anything, which a reader of a run stopped on
||| the reference decides again, alike. A name the source shows nothing
||| for, or whose definition the evaluation does not unfold, waits for a
||| reader that does; a closed natural's literal is a value in every
||| evaluation; a definition it unfolds is decided by what it is.
public export
data RefDecides : (src : Source) -> Defs -> Evaluation -> Asked -> Decided src -> Type where
  ||| The live context, which tells a run nothing of what it found.
  DAbsent : RefDecides Live defs ev a (Withheld (Waiting OfTheRun (OnRef a)))
  DLiveLiteral : {0 res : GlobalDef} -> (0 _ : literalMade a (flags res) (definition res) = Just (m, i)) ->
                 RefDecides Live defs ev a (Answered (Literal m i))
  DHidden : {0 res : GlobalDef} -> (0 _ : unfolds defs ev res = False) ->
            RefDecides Live defs ev a (Withheld (Waiting OfTheRun (OnRef a)))
  DUnfolds : {0 res : GlobalDef} -> (0 _ : unfolds defs ev res = True) ->
             DefDecides ev a (multiplicity res) (definition res) (flags res) d ->
             RefDecides Live defs ev a d
  ||| A fixed table: a name it holds nothing for waits for a reader whose
  ||| table holds it.
  DMissing : (0 _ : tbl.find (askedName a) = Nothing) -> RefDecides (Fixed tbl) defs ev a (Withheld (Waiting OfTheRun (OnRef a)))
  DLiteral : (0 _ : tbl.find (askedName a) = Just (Element e f)) ->
             (0 _ : literalMade a (flags e.global) (definition e.global) = Just (m, i)) ->
             RefDecides (Fixed tbl) defs ev a (Answered (Literal m i))
  DFolded : (0 _ : tbl.find (askedName a) = Just (Element e f)) -> (0 _ : unfoldsEntry defs ev e = False) ->
            RefDecides (Fixed tbl) defs ev a (Withheld (Waiting OfTheRun (OnRef a)))
  DEntry : (0 _ : tbl.find (askedName a) = Just (Element e f)) -> (0 _ : unfoldsEntry defs ev e = True) ->
           EntryDecides tbl ev a e d -> RefDecides (Fixed tbl) defs ev a d

||| Whether a stack gives the `S k` arguments a run stopped short of: as
||| many or more, or fewer.
public export
data Supplied : (k, n : Nat) -> Type where
  Enough : (0 _ : LTE (S k) n) -> Supplied k n
  Fewer : (0 _ : LT n (S k)) -> Supplied k n

||| Whether a stack gives the arguments a run stopped short of
||| (`Supplied`).
public export
supplied : (k, n : Nat) -> Supplied k n
supplied k Z = Fewer (LTESucc LTEZero)
supplied Z (S n) = Enough (LTESucc LTEZero)
supplied (S k) (S n) = case supplied k n of
  Enough p => Enough (LTESucc p)
  Fewer p => Fewer (LTESucc p)

||| A blocker a reader of a stopped run finds still stops it, given the new
||| arguments, asked as the reader's run would ask it: what nothing moves;
||| too few arguments still; a reference the reader's own source,
||| definitions and the evaluation the question belongs to withhold, why
||| as the reader finds it; a `let` or an as pattern kept; a table that
||| computes no other primitives.
public export
data Holds : Source -> Defs -> Evaluation -> {free : Scope} -> Blocker -> Stack free -> Blocker -> Type where
  HRigid : Holds src defs ev Rigid stk Rigid
  HShort : (0 _ : LT (length stk) (S k)) -> Holds src defs ev (UnderApplied k) stk (UnderApplied (minus k (length stk)))
  HWithheld : RefDecides src defs (askedEvaluation ev a) w (Withheld b) ->
              Holds src defs ev (Waiting a (OnRef w)) stk (rebase a b)
  HLetKept : (0 _ : (askedEvaluation ev a).running = RunsSome i h) ->
             Holds src defs ev (Waiting a OnLocalLet) stk (Waiting a OnLocalLet)
  HAsKept : (0 _ : (askedEvaluation ev a).asPatterns = KeepsAs) ->
            Holds src defs ev (Waiting a OnAsPattern) stk (Waiting a OnAsPattern)
  HTableKept : (0 _ : tableOf (askedEvaluation ev a) = k) ->
               Holds src defs ev (Waiting a (OnPrimitives k)) stk (Waiting a (OnPrimitives k))

||| A blocker a reader of a stopped run finds lifted, so the run runs
||| again: the arguments it was short of given; a reference answered; a
||| `let` unfolded; an as pattern removed; another table. What nothing
||| moves is never lifted.
public export
data Lifts : Source -> Defs -> Evaluation -> {free : Scope} -> Blocker -> Stack free -> Type where
  LGiven : (0 _ : LTE (S k) (length stk)) -> Lifts src defs ev (UnderApplied k) stk
  LAnswered : RefDecides src defs (askedEvaluation ev a) w (Answered x) -> Lifts src defs ev (Waiting a (OnRef w)) stk
  LLetUnfolds : (0 _ : (askedEvaluation ev a).running = RunsAll p) -> Lifts src defs ev (Waiting a OnLocalLet) stk
  LAsRemoved : (0 _ : (askedEvaluation ev a).asPatterns = RemovesAs) -> Lifts src defs ev (Waiting a OnAsPattern) stk
  LTableOther : (0 _ : Not (tableOf (askedEvaluation ev a) = k)) -> Lifts src defs ev (Waiting a (OnPrimitives k)) stk

||| What a reader of a stopped run finds of its blocker: still holding,
||| and why as the reader asks it (`Holds`); or lifted (`Lifts`).
public export
data Reading : Source -> Defs -> Evaluation -> {free : Scope} -> Blocker -> Stack free -> Type where
  StillHeld : (b' : Blocker) -> (0 _ : Holds src defs ev b stk b') -> Reading src defs ev b stk
  Released : (0 _ : Lifts src defs ev b stk) -> Reading src defs ev b stk

------------------------------------------------------------------------------
-- The runs
------------------------------------------------------------------------------

mutual
  ||| `eval`: a term in a local environment, applied to a stack, evaluated to
  ||| a value.
  public export
  data Evaluates : Source -> Defs -> Evaluation -> {free, vars : Scope} -> {0 ext : Scope} ->
                   (o : Outer free ext) -> Env Term free -> LocalEnv free vars ->
                   Term (vars ++ ext) -> Stack free -> NF free -> Type where
    ELocal : LocalRuns src defs ev o env fc mrig idx p stk locs v ->
             Evaluates src defs ev o env locs (Local fc mrig idx p) stk v
    ERef : RefRuns src defs ev env fc nt n stk v ->
           Evaluates src defs ev o env locs (Ref fc nt n) stk v
    EMeta : MetaRuns src defs ev env fc m i (metaArgs o ev locs env args) stk v ->
            Evaluates src defs ev o env locs (Meta fc m i args) stk v
    ELam : Evaluates src defs ev o env (ConsL (snd thunk) locs) sc stk v ->
           Evaluates src defs ev o env locs (Bind fc x (Lam lfc r p ty) sc) (thunk :: stk) v
    ELetKept : (0 _ : letHandling ev.running = Keeps) ->
               Evaluates src defs ev o env locs (Bind fc x (Let lfc r val ty) sc) stk
                 (NBind fc x (map (mkClosure o ev locs env) (Let lfc r val ty)) (Evaluating o ev env locs sc stk))
    ELetShared : (0 _ : letHandling ev.running = Shares) ->
                 Evaluates src defs ev o env locs (Bind fc x (Let lfc r val ty) sc) stk
                   (NBind fc x (map (mkClosure o ev locs env) (Let lfc r val ty))
                      (Sharing o ev env locs (mkClosure o ev locs env val) sc stk))
    ELetPutIn : (0 _ : letHandling ev.running = PutsIn) ->
                Evaluates src defs ev o env (ConsL (mkClosure o ev locs env val) locs) sc stk v ->
                Evaluates src defs ev o env locs (Bind fc x (Let lfc r val ty) sc) stk v
    EBinder : Floating b stk ->
              Evaluates src defs ev o env locs (Bind fc x b sc) stk
                (NBind fc x (map (mkClosure o ev locs env) b) (Evaluating o ev env locs sc stk))
    EApp : Evaluates src defs ev o env locs f ((fc, mkClosure o ev locs env a) :: stk) v ->
           Evaluates src defs ev o env locs (App fc f a) stk v
    EAsRemoved : (0 _ : ev.asPatterns = RemovesAs) -> Evaluates src defs ev o env locs t stk v ->
                 Evaluates src defs ev o env locs (As fc s n t) stk v
    EAsKept : (0 _ : ev.asPatterns = KeepsAs) ->
              Evaluates src defs ev o env locs n stk n' -> Evaluates src defs ev o env locs t stk t' ->
              Evaluates src defs ev o env locs (As fc s n t) stk (NAs fc s n' t')
    EDelayed : Evaluates src defs ev o env locs ty stk ty' ->
               Evaluates src defs ev o env locs (TDelayed fc r ty) stk (NDelayed fc r ty')
    EDelay : Evaluates src defs ev o env locs (TDelay fc r ty t) stk
               (NDelay fc r (mkClosure o ev locs env ty) (mkClosure o ev locs env t))
    EForced : Evaluates src defs ev o env locs t [] t0 -> OpenedRuns src defs ev t0 (NDelay dfc dr dty arg) ->
              Evaluates src defs ev o env (ConsL arg locs) (Local {name = knownUN Kfvar} fc Nothing Z First) stk v ->
              Evaluates src defs ev o env locs (TForce fc r t) stk v
    EForceStuck : Evaluates src defs ev o env locs t [] t0 -> OpenedRuns src defs ev t0 t' -> (0 _ : isDelay t' = False) ->
                  Evaluates src defs ev o env locs (TForce fc r t) stk (NForce fc r t' stk)
    EPrimVal : Evaluates src defs ev o env locs (PrimVal fc c) stk (NPrimVal fc c)
    EPlaceholder : Evaluates src defs ev o env locs (Erased fc Placeholder) stk (NErased fc Placeholder)
    EImpossible : Evaluates src defs ev o env locs (Erased fc Impossible) stk (NErased fc Impossible)
    EDotted : Evaluates src defs ev o env locs t stk t' ->
              Evaluates src defs ev o env locs (Erased fc (Dotted t)) stk (NErased fc (Dotted t'))
    EType : Evaluates src defs ev o env locs (TType fc u) stk (NType fc u)

  ||| `applyToStack`: a value applied to a stack.
  public export
  data Applies : Source -> Defs -> Evaluation -> {free : Scope} -> Env Term free -> NF free -> Stack free -> NF free -> Type where
    ALam : ScopeRuns src defs sc (snd arg) v' -> Applies src defs ev env v' stk v ->
           Applies src defs ev env (NBind fc x (Lam lfc r p ty) sc) (arg :: stk) v
    ALetKept : (0 _ : KeptLet (letHandling ev.running)) ->
               Applies src defs ev env (NBind fc x (Let lfc r val ty) sc) stk
                 (NBind fc x (Let lfc r val ty) (Applied defs ev env sc stk))
    ALetPutIn : (0 _ : letHandling ev.running = PutsIn) -> ScopeRuns src defs sc val v' -> Applies src defs ev env v' stk v ->
                Applies src defs ev env (NBind fc x (Let lfc r val ty) sc) stk v
    ABinder : Floating b stk ->
              Applies src defs ev env (NBind fc x b sc) stk (NBind fc x b (Applied defs ev env sc stk))
    ABound : Applies src defs ev env (NApp fc (NRef BoundName n) args) stk (NApp fc (NRef BoundName n) (args ++ stk))
    ||| A defined name's run that stopped, applied where what stopped it
    ||| still holds as the reader asks it: the new arguments put after its
    ||| spine, the blocker as the reader found it, nothing run again.
    AStays : Holds src defs ev b stk b' ->
             Applies src defs ev env (NApp fc (NRef (StuckOn b) n) args) stk (NApp fc (NRef (StuckOn b') n) (args ++ stk))
    ||| One applied where what stopped it is lifted: run again, over the
    ||| spine its run left and the new arguments.
    ARuns : Lifts src defs ev b stk -> FuncRuns src defs ev env (NameStays fc n) (args ++ stk) v ->
            Applies src defs ev env (NApp fc (NRef (StuckOn b) n) args) stk v
    ALocal : LocalRuns src defs ev Whole env fc mrig idx p (args ++ stk) LocalEnv.empty v ->
             Applies src defs ev env (NApp fc (NLocal mrig idx p) args) stk v
    AMeta : MetaRuns src defs ev env fc m i margs (args ++ stk) v ->
            Applies src defs ev env (NApp fc (NMeta m i margs) args) stk v
    ADCon : Applies src defs ev env (NDCon fc n t a args) stk (NDCon fc n t a (args ++ stk))
    ATCon : Applies src defs ev env (NTCon fc n a args) stk (NTCon fc n a (args ++ stk))
    AAsRemoved : (0 _ : ev.asPatterns = RemovesAs) -> Applies src defs ev env t stk v ->
                 Applies src defs ev env (NAs fc s p t) stk v
    AAsKept : (0 _ : ev.asPatterns = KeepsAs) -> Applies src defs ev env p [] p' -> Applies src defs ev env t stk t' ->
              Applies src defs ev env (NAs fc s p t) stk (NAs fc s p' t')
    ADelayed : Applies src defs ev env tm stk tm' -> Applies src defs ev env (NDelayed fc r tm) stk (NDelayed fc r tm')
    ADelay : Applies src defs ev env (NDelay fc r ty tm) stk (NDelay fc r ty tm)
    AForced : Applies src defs ev env tm [] tm0 -> OpenedRuns src defs ev tm0 (NDelay dfc dr dty arg) ->
              Evaluates src defs ev Whole env (ConsL arg EmptyL) (Local {name = knownUN Kfvar} fc Nothing Z First) stk v ->
              Applies src defs ev env (NForce fc r tm args) stk v
    AForceStuck : Applies src defs ev env tm [] tm0 -> OpenedRuns src defs ev tm0 tm' -> (0 _ : isDelay tm' = False) ->
                  Applies src defs ev env (NForce fc r tm args) stk (NForce fc r tm' (args ++ stk))
    APrimVal : Applies src defs ev env (NPrimVal fc c) stk (NPrimVal fc c)
    APlaceholder : Applies src defs ev env (NErased fc Placeholder) stk (NErased fc Placeholder)
    AImpossible : Applies src defs ev env (NErased fc Impossible) stk (NErased fc Impossible)
    ADotted : Applies src defs ev env t stk t' -> Applies src defs ev env (NErased fc (Dotted t)) stk (NErased fc (Dotted t'))
    AType : Applies src defs ev env (NType fc u) stk (NType fc u)

  ||| `applyScope`: a binder's scope applied to the argument it binds.
  public export
  data ScopeRuns : Source -> Defs -> {free : Scope} -> ScopeClosure free -> Closure free -> NF free -> Type where
    SEvaluating : Evaluates src defs opts o env (ConsL arg locs) sc stk v ->
                  ScopeRuns src defs (Evaluating o opts env locs sc stk) arg v
    SApplied : ScopeRuns src defs sc arg v' -> Applies src defs' opts env v' stk v ->
               ScopeRuns src defs (Applied defs' opts env sc stk) arg v
    SSharing : Evaluates src defs opts o env (ConsL (MkSharedClosure arg val) locs) sc stk v ->
               ScopeRuns src defs (Sharing o opts env locs val sc stk) arg v

  ||| `evalClosure`: a closure evaluated, applied to nothing.
  public export
  data ClosureRuns : Source -> Defs -> {free : Scope} -> Closure free -> NF free -> Type where
    CTerm : Evaluates src defs opts o env locs tm [] v -> ClosureRuns src defs (MkClosure o opts locs env tm) v
    CValue : Applies src defs opts env nf [] v -> ClosureRuns src defs (MkNFClosure opts env nf) v
    CNatural : ClosureRuns src defs (MkNatClosure m i) (natValue EmptyFC m (i - 1))
    CRead : Applies src defs opts env nf [] v -> ClosureRuns src defs (MkReadClosure cl opts env nf) v
    CShared : ClosureRuns src defs val v -> ClosureRuns src defs (MkSharedClosure var val) v

  ||| `evalLocClosure`: a local's closure applied to a stack, a term at its
  ||| own evaluation, a value at the run's; what a run read, as what was
  ||| applied there would be (`slotAsked`).
  public export
  data LocClosureRuns : Source -> Defs -> Evaluation -> {free : Scope} -> Stack free -> Closure free -> NF free -> Type where
    LCTerm : Evaluates src defs opts o env' locs' tm stk v -> LocClosureRuns src defs ev stk (MkClosure o opts locs' env' tm) v
    LCValue : Applies src defs ev env' nf stk v -> LocClosureRuns src defs ev stk (MkNFClosure opts env' nf) v
    LCNatural : LocClosureRuns src defs ev stk (MkNatClosure m i) (natValueOn EmptyFC m (i - 1) stk)
    LCRead : Applies src defs (askedEvaluation ev (slotAsked cl)) env' nf stk v ->
             LocClosureRuns src defs ev stk (MkReadClosure cl opts env' nf) v
    LCShared : LocClosureRuns src defs ev stk val v -> LocClosureRuns src defs ev stk (MkSharedClosure var val) v

  ||| `evalLocal`: a local applied to a stack.
  public export
  data LocalRuns : Source -> Defs -> Evaluation -> {free, vars : Scope} -> {0 ext : Scope} ->
                   (o : Outer free ext) -> Env Term free -> FC -> Maybe Bool ->
                   (idx : Nat) -> (0 _ : IsVar nm idx (vars ++ ext)) -> Stack free -> LocalEnv free vars -> NF free -> Type where
    LOuterLet : (0 _ : outerLetTail ev.running mrig (outerVar o p) env = IsOuterLet o' val) ->
                Evaluates src defs ev o' env LocalEnv.empty val stk v ->
                LocalRuns src defs ev o env fc mrig idx p stk EmptyL v
    LOuter : (0 _ : outerLetTail ev.running mrig (outerVar o p) env = NoOuterLet) ->
             LocalRuns src defs ev o env fc mrig idx p stk EmptyL (NApp fc (NLocal mrig (outerIdx o idx) (outerVar o p)) stk)
    LFrame : (0 inFrame : choose (idx < len) = Left lt) ->
             LocClosureRuns src defs ev stk (index1 vec (natToFinLt idx @{lt})) v ->
             LocalRuns src defs ev o env fc mrig idx p stk (FrameL len hl vec) v
    LPastFrame : (0 outFrame : choose (idx < len) = Right ge) ->
                 LocalRuns src defs ev o env fc mrig (minus idx len) (dropFrameIsVar hl ge p) stk EmptyL v ->
                 LocalRuns src defs ev o env fc mrig idx p stk (FrameL len hl vec) v
    LHere : LocClosureRuns src defs ev stk x v -> LocalRuns src defs ev o env fc mrig Z First stk (ConsL x locs) v
    LThere : LocalRuns src defs ev o env fc mrig idx p stk locs v ->
             LocalRuns src defs ev o env fc mrig (S idx) (Later p) stk (ConsL y locs) v

  ||| `evalMeta`: a metavariable applied to its scope and to a stack, run as
  ||| the reference to its entry its solution is at.
  public export
  data MetaRuns : Source -> Defs -> Evaluation -> {free : Scope} -> Env Term free -> FC -> Name -> Int ->
                  List (Closure free) -> Stack free -> NF free -> Type where
    MRef : FuncRuns src defs ev env (UnknownStays fc m i margs stk) (metaStack margs stk) v ->
           MetaRuns src defs ev env fc m i margs stk v

  ||| `evalRef`: a reference applied to a stack, by its name type: a
  ||| constructor's or a type constructor's is its value; a bound name stays
  ||| applied; a function's runs as it decides (`FuncRuns`).
  public export
  data RefRuns : Source -> Defs -> Evaluation -> {free : Scope} -> Env Term free -> FC ->
                 NameType -> Name -> Stack free -> NF free -> Type where
    RCon : RefRuns src defs ev env fc (DataCon tag arity) n stk (NDCon fc n tag arity stk)
    RFamily : RefRuns src defs ev env fc (TyCon arity) n stk (ntCon fc n arity stk)
    RBound : RefRuns src defs ev env fc Bound n stk (NApp fc (NRef BoundName n) stk)
    RFunc : FuncRuns src defs ev env (NameStays fc n) stk v -> RefRuns src defs ev env fc Func n stk v

  ||| `funcRefRun`: a reference to a definition, a name's or an unknown's,
  ||| applied to a stack: what the run decides of it (`RefDecides`), then
  ||| what it does by that.
  public export
  data FuncRuns : Source -> Defs -> Evaluation -> {free : Scope} -> Env Term free -> Stays free -> Stack free -> NF free -> Type where
    FDecided : RefDecides src defs ev (askedOf s stk) d -> DecisionRuns src defs ev env s stk d v ->
               FuncRuns src defs ev env s stk v

  ||| What a run does by what it decided of a reference: stays where it is
  ||| withheld, and why; is the natural a literal makes; walks the
  ||| definition, as the live context holds it or as a fixed table decoded
  ||| it; or computes the primitive.
  public export
  data DecisionRuns : (src : Source) -> Defs -> Evaluation -> {free : Scope} -> Env Term free -> Stays free -> Stack free ->
                      Decided src -> NF free -> Type where
    RWithheld : DecisionRuns src defs ev env s stk (Withheld b) (stuckValue s b stk)
    RLiteral : DecisionRuns src defs ev env s stk (Answered (Literal m i)) (natValue (staysFC s) m i)
    RWalks : DefRuns defs ev env s flags args body stk v ->
             DecisionRuns Live defs ev env s stk (Answered (WalksLive flags args body)) v
    REntry : EntryRuns tbl defs ev env s e tf stk v ->
             DecisionRuns (Fixed tbl) defs ev env s stk (Answered (WalksEntry e tf)) v
    RComputes : OpRuns src defs ev env s (primitiveTable ev op) stk v ->
                DecisionRuns src defs ev env s stk (Answered (Computes op)) v

  ||| `defRun`: a definition the live context holds, which the run walks,
  ||| applied to a stack: the value a function on naturals computes of its
  ||| operands' counts; or, from the stack its run left (`NaturalTry`),
  ||| short of arguments, or its case tree walked as the live context's
  ||| body gives it, to a leaf, which is evaluated, or to a stop, where it
  ||| stays over its arguments as the walk left them (`respine`).
  public export
  data DefRuns : Defs -> Evaluation -> {free : Scope} -> Env Term free -> Stays free ->
                 List DefFlag -> (args : Scope) -> Body args -> Stack free -> NF free -> Type where
    DNatural : NaturalTry Live defs ev env (staysFC s) (staysName s) flags stk (Left v) ->
               DefRuns defs ev env s flags args body stk v
    DUnderApplied : NaturalTry Live defs ev env (staysFC s) (staysName s) flags stk (Right begun) ->
                    (0 _ : argsFromStack args begun = ShortBy more) ->
                    DefRuns defs ev env s flags args body stk (stuckValue s (UnderApplied more) begun)
    DLeaf : {0 t : Scoped} -> {0 tree : CaseTree' t args} -> {0 leaf : t leafVars} ->
            NaturalTry Live defs ev env (staysFC s) (staysName s) flags stk (Right begun) ->
            (0 _ : argsFromStack args begun = AllGiven fcs locs rest) ->
            TreeRuns Live defs ev env locs ev (staysFC s) rest tree (AtLeaf (MkReached newLoc leaf)) ->
            Evaluates Live defs ev Leaf env newLoc tm rest v ->
            DefRuns defs ev env s flags args body stk v
    DStuckTree : {0 t : Scoped} -> {0 tree : CaseTree' t args} ->
                 NaturalTry Live defs ev env (staysFC s) (staysName s) flags stk (Right begun) ->
                 (0 _ : argsFromStack args begun = AllGiven fcs locs rest) ->
                 TreeRuns Live defs ev env locs ev (staysFC s) rest tree (StuckWith b locs') ->
                 DefRuns defs ev env s flags args body stk (stuckValue s b (respine fcs locs' rest))

  ||| `entryRun`: an entry of a fixed table the run walks, applied to a
  ||| stack, as `defRun` walks the live context's: its case tree the one
  ||| the table decoded, its leaves terms; short of arguments, its
  ||| eta-expansion where a type's normalisation reads it so
  ||| (`underApplied`).
  public export
  data EntryRuns : (tbl : Table) -> Defs -> Evaluation -> {free : Scope} -> Env Term free -> Stays free ->
                   (e : Decoded) -> DefTree (definition e.global) -> Stack free -> NF free -> Type where
    ENatural : NaturalTry (Fixed tbl) defs ev env (staysFC s) (staysName s) (flags e.global) stk (Left v) ->
               EntryRuns tbl defs ev env s e tf stk v
    EUnderApplied : NaturalTry (Fixed tbl) defs ev env (staysFC s) (staysName s) (flags e.global) stk (Right begun) ->
                    (0 _ : argsFromStack tf.args begun = ShortBy more) ->
                    (0 _ : underApplied ev e.typeComputes s e.global.type env more begun = Left b) ->
                    EntryRuns tbl defs ev env s e tf stk (stuckValue s b begun)
    EEtaExpands : NaturalTry (Fixed tbl) defs ev env (staysFC s) (staysName s) (flags e.global) stk (Right begun) ->
                  (0 _ : argsFromStack tf.args begun = ShortBy more) ->
                  (0 _ : underApplied ev e.typeComputes s e.global.type env more begun = Right v) ->
                  EntryRuns tbl defs ev env s e tf stk v
    ELeaf : NaturalTry (Fixed tbl) defs ev env (staysFC s) (staysName s) (flags e.global) stk (Right begun) ->
            (0 _ : argsFromStack tf.args begun = AllGiven fcs locs rest) ->
            TreeRuns (Fixed tbl) defs ev env locs ev (staysFC s) rest tf.tree (AtLeaf (MkReached newLoc leaf)) ->
            Evaluates (Fixed tbl) defs ev Leaf env newLoc (ownScope leaf) rest v ->
            EntryRuns tbl defs ev env s e tf stk v
    EStuckTree : NaturalTry (Fixed tbl) defs ev env (staysFC s) (staysName s) (flags e.global) stk (Right begun) ->
                 (0 _ : argsFromStack tf.args begun = AllGiven fcs locs rest) ->
                 TreeRuns (Fixed tbl) defs ev env locs ev (staysFC s) rest tf.tree (StuckWith b locs') ->
                 EntryRuns tbl defs ev env s e tf stk (stuckValue s b (respine fcs locs' rest))

  ||| `evalTree`: a case tree walked over the closures of its scope, each it
  ||| scrutinises held with what it read (`updateLocal`), to a leaf or to a
  ||| stop.
  public export
  data TreeRuns : Source -> Defs -> Evaluation -> {free, args : Scope} -> {t : Scoped} -> Env Term free ->
                  LocalEnv free args -> Evaluation -> FC -> Stack free -> CaseTree' t args -> Walked t free args -> Type where
    TCase : {0 t : Scoped} -> {0 name : Name} -> {0 idx : Nat} -> {0 x : IsVar name idx args} -> {0 ty : t args} ->
            {0 alts : List (CaseAlt' t args)} -> {0 res : Walked t free args} ->
            LocalRuns src defs ev Leaf env fc Nothing idx (embedIsVar x) [] loc xval0 ->
            OpenedRuns src defs ev xval0 xval1 ->
            UnfoldedRuns src defs ev env xval1 xval ->
            AltsRun src defs ev env (localAsked idx x loc) (updateLocal {ext = Scope.empty} opts env idx (embedIsVar x) loc xval)
                    opts fc stk xval alts res ->
            TreeRuns src defs ev env loc opts fc stk (Case {name} idx x ty alts) res
    TLeaf : TreeRuns src defs ev env loc opts fc stk (STerm i tm) (AtLeaf (MkReached loc tm))
    TUnmatched : TreeRuns src defs ev env loc opts fc stk Unmatched (StuckWith Rigid loc)
    TImpossible : TreeRuns src defs ev env loc opts fc stk Impossible (StuckWith Rigid loc)

  ||| `findAlt`: the first alternative that matches, as the evaluator tries
  ||| them in order; where none does, the value's form is one no
  ||| alternative takes, and the walk stops on what nothing moves.
  public export
  data AltsRun : Source -> Defs -> Evaluation -> {free, more : Scope} -> {t : Scoped} -> Env Term free -> AskedOf ->
                 LocalEnv free more -> Evaluation -> FC -> Stack free -> NF free -> List (CaseAlt' t more) ->
                 Walked t free more -> Type where
    NoneLeft : AltsRun src defs ev env asked loc opts fc stk val [] (StuckWith Rigid loc)
    Taken : AltRuns src defs ev env asked loc opts fc stk val x (Matched w) ->
            AltsRun src defs ev env asked loc opts fc stk val (x :: xs) w
    Next : AltRuns src defs ev env asked loc opts fc stk val x Missed -> AltsRun src defs ev env asked loc opts fc stk val xs w ->
           AltsRun src defs ev env asked loc opts fc stk val (x :: xs) w

  ||| `tryAlt`: an alternative tried against a scrutinee's form, by how it
  ||| meets it (`altView`). A form it cannot take apart stops the walk on
  ||| what stops the value (`blockerOf`), asked of the evaluation the
  ||| scrutinee was read at (`asked`); fields of another arity stop it on
  ||| what nothing moves.
  public export
  data AltRuns : Source -> Defs -> Evaluation -> {free, more : Scope} -> {t : Scoped} -> Env Term free -> AskedOf ->
                 LocalEnv free more -> Evaluation -> FC -> Stack free -> NF free -> CaseAlt' t more ->
                 AltOutcome t free more -> Type where
    ViaDot : (0 _ : altView opts env val alt = ThroughDot tm) -> OpenedRuns src defs ev tm tm' ->
             AltRuns src defs ev env asked loc opts fc stk tm' alt res ->
             AltRuns src defs ev env asked loc opts fc stk val alt res
    ViaFields : (0 _ : altView opts env val alt = Fields args' args sc) ->
                (0 _ : caseBound args' args loc = Nothing) ->
                AltRuns src defs ev env asked loc opts fc stk val alt (Matched (StuckWith Rigid loc))
    ViaBound : (0 _ : altView opts env val alt = Fields args' args sc) ->
               (0 _ : caseBound args' args loc = Just bound) ->
               TreeRuns src defs ev env bound opts fc stk sc w ->
               AltRuns src defs ev env asked loc opts fc stk val alt (Matched (outerWalked args w))
    ViaSubtree : (0 _ : altView opts env val alt = Subtree sc) -> TreeRuns src defs ev env loc opts fc stk sc w ->
                 AltRuns src defs ev env asked loc opts fc stk val alt (Matched w)
    ViaDelay : (0 _ : altView opts env val alt = DelayParts ty arg sc) ->
               TreeRuns src defs ev env (ConsL ty (ConsL arg loc)) opts fc stk sc w ->
               AltRuns src defs ev env asked loc opts fc stk val alt (Matched (outerWalked [_, _] w))
    ViaMiss : (0 _ : altView opts env val alt = Misses) -> AltRuns src defs ev env asked loc opts fc stk val alt Missed
    ViaStuck : (0 _ : altView opts env val alt = Stuck) ->
               AltRuns src defs ev env asked loc opts fc stk val alt (Matched (StuckWith (rebase asked (blockerOf env val)) loc))

  ||| `opened`: a value a reader takes apart, a `let` the evaluation shares
  ||| opened to its scope, read with the `let`'s value, as the value put in
  ||| would have been read.
  public export
  data OpenedRuns : Source -> Defs -> Evaluation -> {free : Scope} -> NF free -> NF free -> Type where
    OAsItIs : (0 _ : sharedLet ev val = False) -> OpenedRuns src defs ev val val
    OShared : (0 _ : letHandling ev.running = Shares) -> ScopeRuns src defs sc val v' -> OpenedRuns src defs ev v' v ->
              OpenedRuns src defs ev (NBind fc x (Let lfc r val ty) sc) v

  ||| `unfolded`: a scrutinee that is an implementation applied, which a
  ||| type's normalisation over a fixed table keeps folded, unfolded where a
  ||| match takes it apart, as the table holds it.
  public export
  data UnfoldedRuns : Source -> Defs -> Evaluation -> {free : Scope} -> Env Term free -> NF free -> NF free -> Type where
    UAsItIs : (0 _ : foldsImplementations src ev val = False) -> UnfoldedRuns src defs ev env val val
    UFixedStays : (0 _ : ev.unfolding = ForTypes) -> (0 _ : implementationIn tbl n = Nothing) ->
                  UnfoldedRuns (Fixed tbl) defs ev env (NApp fc (NRef (StuckOn b) n) args) (NApp fc (NRef (StuckOn b) n) args)
    UFixed : {0 opened : BodyOpen e} -> (0 _ : ev.unfolding = ForTypes) -> (0 _ : implementationIn tbl n = Just (e ** opened)) ->
             EntryDecides tbl ev (askedOf (NameStays fc n) args) e d ->
             DecisionRuns (Fixed tbl) defs ev env (NameStays fc n) args d v ->
             UnfoldedRuns (Fixed tbl) defs ev env (NApp fc (NRef (StuckOn b) n) args) v

  ||| `evalOp`: a primitive applied to a stack. Short of its operands, it
  ||| waits for them; applied to more, it stays; applied to exactly them,
  ||| they are evaluated and computed by the evaluation's table where the
  ||| table computes it, and otherwise it stays over them as read
  ||| (`operationBlocker`).
  public export
  data OpRuns : Source -> Defs -> Evaluation -> {free : Scope} -> Env Term free -> Stays free -> {arity : Nat} ->
                (Vect arity (NF free) -> Maybe (NF free)) -> Stack free -> NF free -> Type where
    OShort : (0 _ : takeLocated arity stk = ShortOf more) ->
             OpRuns src defs ev env s fn stk (stuckValue s (UnderApplied more) stk)
    OOver : (0 _ : takeLocated arity stk = SplitAt ops (r :: rs)) ->
            OpRuns src defs ev env s fn stk (stuckValue s Rigid stk)
    OComputed : (0 _ : takeLocated arity stk = SplitAt ops []) -> ArgsRun src defs ev (closuresOf ops) vs ->
                (0 _ : fn vs = Just v) ->
                OpRuns src defs ev env s fn stk v
    OUncomputed : (0 _ : takeLocated arity stk = SplitAt ops []) -> ArgsRun src defs ev (closuresOf ops) vs ->
                  (0 _ : fn vs = Nothing) ->
                  OpRuns src defs ev env s fn stk
                    (stuckValue s (operationBlocker ev env (askedOf s stk) vs) (readOperands ev env ops vs))

  ||| `naturalTry`: what a definition the evaluator runs makes of the stack
  ||| it is applied to before its walk. A function on naturals the
  ||| evaluator computes on counts (`naturalOf`), applied exactly
  ||| (`operandsOf`), has its operands read in order, as far as the first
  ||| that is not what it reads (`operandsRun`): an operand past that one
  ||| cannot make it computable, so only its body reads it. Where every
  ||| operand is read, it is the value it computes of them
  ||| (`naturalResult`); otherwise its walk starts from them as the run
  ||| left them (`operandsStack`). Any other definition's walk starts from
  ||| the stack as it is.
  public export
  data NaturalTry : Source -> Defs -> Evaluation -> {free : Scope} -> Env Term free -> FC -> Name -> List DefFlag ->
                    Stack free -> Either (NF free) (Stack free) -> Type where
    NoOperation : (0 _ : naturalOf flags = Nothing) -> NaturalTry src defs ev env fc n flags stk (Right stk)
    NotExactly : (0 _ : naturalOf flags = Just (op ** c)) -> (0 _ : operandsOf op stk = Nothing) ->
                 NaturalTry src defs ev env fc n flags stk (Right stk)
    Computed : {0 rest : Stack free} ->
               (0 _ : naturalOf flags = Just (op ** c)) -> (0 _ : operandsOf op stk = Just (ops, rest)) ->
               OperandsRun src defs ev (operandKind op) (closuresOf ops) (AllRead os vs) -> (0 _ : naturalResult fc n op c os = Just v) ->
               NaturalTry src defs ev env fc n flags stk (Left v)
    Uncomputed : (0 _ : naturalOf flags = Just (op ** c)) -> (0 _ : operandsOf op stk = Just (ops, rest)) ->
                 OperandsRun src defs ev (operandKind op) (closuresOf ops) (AllRead os vs) -> (0 _ : naturalResult fc n op c os = Nothing) ->
                 NaturalTry src defs ev env fc n flags stk (Right (operandsStack ev env ops (evaluated vs) rest))
    Unread : (0 _ : naturalOf flags = Just (op ** c)) -> (0 _ : operandsOf op stk = Just (ops, rest)) ->
             OperandsRun src defs ev (operandKind op) (closuresOf ops) (ReadTo ss) ->
             NaturalTry src defs ev env fc n flags stk (Right (operandsStack ev env ops ss rest))

  ||| `operandsRun`: an operation's operands evaluated in order, each once,
  ||| as far as the first whose value is not what it reads
  ||| (`operandValue`), the operands after that one not evaluated.
  public export
  data OperandsRun : Source -> Defs -> Evaluation -> (k : OperandKind) -> {free : Scope} -> Vect n (Closure free) -> OperandsRead k n free -> Type where
    ReadDone : OperandsRun src defs ev k [] (AllRead [] [])
    ReadNext : ClosureRuns src defs c v0 -> OpenedRuns src defs ev v0 v -> (0 _ : operandValue k v = Just o) ->
               OperandsRun src defs ev k cs r ->
               OperandsRun src defs ev k (c :: cs) (readFirst o v r)
    ReadStops : ClosureRuns src defs c v0 -> OpenedRuns src defs ev v0 v -> (0 _ : operandValue k v = Nothing) ->
                OperandsRun src defs ev k (c :: cs) (ReadTo (Evaluated v :: unevaluated cs))

  ||| Each closure of a vector evaluated, in order.
  public export
  data ArgsRun : Source -> Defs -> Evaluation -> {free : Scope} -> Vect n (Closure free) -> Vect n (NF free) -> Type where
    ArgsDone : ArgsRun src defs ev [] []
    ArgsNext : ClosureRuns src defs c v0 -> OpenedRuns src defs ev v0 v -> ArgsRun src defs ev cs vs ->
               ArgsRun src defs ev (c :: cs) (v :: vs)


------------------------------------------------------------------------------
-- The read-backs
------------------------------------------------------------------------------

mutual
  ||| `quoteGenNF`: a value read back to a term, in a mode (`ReadMode`),
  ||| under the binders the read-back has crossed (`Bounds`), the next of
  ||| which binds at `level`.
  public export
  data ReadsBack : Source -> Defs -> (mode : ReadMode) -> (level : Int) -> {bound, free : Scope} ->
                   Bounds bound -> Env Term free -> NF free -> Term (bound ++ free) -> Type where
    QBind : ScopeRuns src defs sc (MkClosure Whole defaultOpts LocalEnv.empty env (Ref fc Bound (levelName level))) scNF ->
            ReadsBack src defs mode (level + 1) (Add n (levelName level) bounds) env scNF sc' ->
            BinderReadsBack src defs mode level bounds env b b' ->
            ReadsBack src defs mode level bounds env (NBind fc n b sc) (Bind fc n b' sc')
    QApp : HeadReadsBack src defs mode level bounds env fc f f' ->
           (0 _ : argsUnreduced mode f = False) ->
           ArgsReadBackFC src defs (argsMode mode) level bounds env args args' ->
           ReadsBack src defs mode level bounds env (NApp fc f args) (applyStackWithFC f' args')
    QAppUnreduced : HeadReadsBack src defs mode level bounds env fc f f' ->
                    (0 _ : argsUnreduced mode f = True) ->
                    ArgsReadBackFC (reducingSource src) (clearDefs defs) (argsMode mode) level bounds env (writtenStack args) args' ->
                    ReadsBack src defs mode level bounds env (NApp fc f args) (applyStackWithFC f' args')
    QDCon : (0 _ : literalIn mode args = Nothing) -> ArgsReadBackFC src defs mode level bounds env args args' ->
            ReadsBack src defs mode level bounds env (NDCon fc n t ar args) (applyStackWithFC (Ref fc (DataCon t ar) n) args')
    QNatural : (0 _ : literalIn mode args = Just (m, i)) -> ReadsBack src defs mode level bounds env (NDCon fc n t ar args) (natTerm fc m i)
    QTCon : ArgsReadBackFC src defs mode level bounds env args args' ->
            ReadsBack src defs mode level bounds env (NTCon fc n ar args) (applyStackWithFC (Ref fc (TyCon ar) n) args')
    QAs : ReadsBack src defs mode level bounds env n n' -> ReadsBack src defs mode level bounds env p p' ->
          ReadsBack src defs mode level bounds env (NAs fc s n p) (As fc s n' p')
    QDelayed : ReadsBack src defs mode level bounds env a a' ->
               ReadsBack src defs mode level bounds env (NDelayed fc r a) (TDelayed fc r a')
    QDelay : ArgReadsBack src defs mode level bounds env (toHolesOnly a) a' ->
             ArgReadsBack src defs mode level bounds env (toHolesOnly ty) ty' ->
             ReadsBack src defs mode level bounds env (NDelay fc r ty a) (TDelay fc r ty' a')
    QForced : ArgsReadBackFC src defs mode level bounds env args args' ->
              ArgReadsBack src defs mode level bounds env a a' ->
              ReadsBack src defs mode level bounds env (NForce fc r (NDelay dfc dr dty a) args) (applyStackWithFC a' args')
    QForceStuck : ArgsReadBackFC src defs mode level bounds env args args' ->
                  (0 _ : isDelay a = False) -> ReadsBack src defs mode level bounds env a a' ->
                  ReadsBack src defs mode level bounds env (NForce fc r a args) (applyStackWithFC (TForce fc r a') args')
    QPrimVal : ReadsBack src defs mode level bounds env (NPrimVal fc c) (PrimVal fc c)
    QPlaceholder : ReadsBack src defs mode level bounds env (NErased fc Placeholder) (Erased fc Placeholder)
    QImpossible : ReadsBack src defs mode level bounds env (NErased fc Impossible) (Erased fc Impossible)
    QDotted : ReadsBack src defs mode level bounds env t t' ->
              ReadsBack src defs mode level bounds env (NErased fc (Dotted t)) (Erased fc (Dotted t'))
    QType : ReadsBack src defs mode level bounds env (NType fc u) (TType fc u)

  ||| `quoteHead`: an application's head read back.
  public export
  data HeadReadsBack : Source -> Defs -> (mode : ReadMode) -> (level : Int) -> {bound, free : Scope} ->
                       Bounds bound -> Env Term free -> FC -> NHead free -> Term (bound ++ free) -> Type where
    HLocal : {0 qb : QuoteBounds level bound} ->
             HeadReadsBack src defs mode level bounds env fc (NLocal mrig idx p) (headLocalQB qb fc mrig p)
    HRef : {0 qb : QuoteBounds level bound} ->
           HeadReadsBack src defs mode level bounds env fc (NRef k n) (headRefQB qb fc (nameTypeOf k) n)
    HMeta : ArgsReadBack src defs mode level bounds env args args' ->
            HeadReadsBack src defs mode level bounds env fc (NMeta n i args) (Meta fc n i args')

  ||| `quoteArg`: a closure evaluated and its value read back.
  public export
  data ArgReadsBack : Source -> Defs -> (mode : ReadMode) -> (level : Int) -> {bound, free : Scope} ->
                      Bounds bound -> Env Term free -> Closure free -> Term (bound ++ free) -> Type where
    QArg : (0 _ : isShared a = False) -> ClosureRuns src defs a v -> ReadsBack src defs mode level bounds env v t ->
           ArgReadsBack src defs mode level bounds env a t
    QShared : ArgReadsBack src defs mode level bounds env var t ->
              ArgReadsBack src defs mode level bounds env (MkSharedClosure var val) t

  ||| `quoteArgs`: closures read back, in order.
  public export
  data ArgsReadBack : Source -> Defs -> (mode : ReadMode) -> (level : Int) -> {bound, free : Scope} ->
                      Bounds bound -> Env Term free -> List (Closure free) -> List (Term (bound ++ free)) -> Type where
    QArgsNil : ArgsReadBack src defs mode level bounds env [] []
    QArgsCons : ArgReadsBack src defs mode level bounds env a t -> ArgsReadBack src defs mode level bounds env as ts ->
                ArgsReadBack src defs mode level bounds env (a :: as) (t :: ts)

  ||| `quoteArgsWithFC`: an application's arguments read back, in order,
  ||| each with the location of its application.
  public export
  data ArgsReadBackFC : Source -> Defs -> (mode : ReadMode) -> (level : Int) -> {bound, free : Scope} ->
                        Bounds bound -> Env Term free -> List (FC, Closure free) -> List (FC, Term (bound ++ free)) -> Type where
    QArgsFCNil : ArgsReadBackFC src defs mode level bounds env [] []
    QArgsFCCons : ArgReadsBack src defs mode level bounds env a t -> ArgsReadBackFC src defs mode level bounds env as ts ->
                  ArgsReadBackFC src defs mode level bounds env ((fc, a) :: as) ((fc, t) :: ts)

  ||| `quotePi`: how a binder's argument is given, read back.
  public export
  data PiReadsBack : Source -> Defs -> (mode : ReadMode) -> (level : Int) -> {bound, free : Scope} ->
                     Bounds bound -> Env Term free -> PiInfo (Closure free) -> PiInfo (Term (bound ++ free)) -> Type where
    QExplicit : PiReadsBack src defs mode level bounds env Explicit Explicit
    QImplicit : PiReadsBack src defs mode level bounds env Implicit Implicit
    QAutoImplicit : PiReadsBack src defs mode level bounds env AutoImplicit AutoImplicit
    QDefImplicit : ArgReadsBack src defs mode level bounds env t t' ->
                   PiReadsBack src defs mode level bounds env (DefImplicit t) (DefImplicit t')

  ||| `quoteBinder`: a binder's parts read back.
  public export
  data BinderReadsBack : Source -> Defs -> (mode : ReadMode) -> (level : Int) -> {bound, free : Scope} ->
                         Bounds bound -> Env Term free -> Binder (Closure free) -> Binder (Term (bound ++ free)) -> Type where
    QLam : ArgReadsBack src defs mode level bounds env ty ty' -> PiReadsBack src defs mode level bounds env p p' ->
           BinderReadsBack src defs mode level bounds env (Lam fc r p ty) (Lam fc r p' ty')
    QLet : ArgReadsBack src defs mode level bounds env val val' -> ArgReadsBack src defs mode level bounds env ty ty' ->
           BinderReadsBack src defs mode level bounds env (Let fc r val ty) (Let fc r val' ty')
    QPi : ArgReadsBack src defs mode level bounds env ty ty' -> PiReadsBack src defs mode level bounds env p p' ->
          BinderReadsBack src defs mode level bounds env (Pi fc r p ty) (Pi fc r p' ty')
    QPVar : ArgReadsBack src defs mode level bounds env ty ty' -> PiReadsBack src defs mode level bounds env p p' ->
            BinderReadsBack src defs mode level bounds env (PVar fc r p ty) (PVar fc r p' ty')
    QPLet : ArgReadsBack src defs mode level bounds env val val' -> ArgReadsBack src defs mode level bounds env ty ty' ->
            BinderReadsBack src defs mode level bounds env (PLet fc r val ty) (PLet fc r val' ty')
    QPVTy : ArgReadsBack src defs mode level bounds env ty ty' ->
            BinderReadsBack src defs mode level bounds env (PVTy fc r ty) (PVTy fc r ty')
