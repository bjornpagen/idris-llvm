-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| What a program written over Idris's compiler asks of it and the
||| program's totality checker cannot follow, stated once, here.
|||
||| The frontend of idris-llvm is such a program, and total: every
||| recursion of its own is structural or well founded, and Idris checks
||| it. It also runs this compiler, which is covering: an operation whose
||| own recursion the checker cannot follow (decoding a definition from its
||| TTC, a traversal through a higher-order map, the elaborator) would make
||| every function of the program that reaches it partial. So each such
||| operation is one field of one record (`Host`), which such a program is
||| given, as a parameter, and runs only through what it is given: it is
||| total over the operations, as a function is total over the functions
||| it takes, and only the one value that holds them (`host`) is covering,
||| as is the driver that hands it over. The evaluator and the elaborator
||| are here for good, since Idris's theory is not strongly normalizing and
||| the elaborator runs what types compute, and so is the termination check
||| that normalises as it goes; every other field is here until the
||| function it names is total, and then it is deleted and its callers call
||| the function. An operation the checker can follow is called directly
||| and is never here. A field is one operation at one type, so that each
||| goes on its own.
|||
||| The same module states what the evaluator gives, as the evaluator's own
||| run, and nothing is trusted of it. Everything is said of one context,
||| frozen once the program is read (`Frozen`): an immutable value of every
||| definition the program's reading read, by the entry its name resolves
||| to, so that two readings of a name read one definition. The evaluator
||| reads that context as a table in place of the live one (`frozenTable`),
||| and a normaliser gives a term's normal form with the run that gave it
||| (`Normalised`): the evaluator's derivation from the term to a value and
||| the read-back's from the value to the term (`Core.Normalise.Run`), each
||| function of the evaluator returning, at quantity 0, the rule it took.
||| A reader that needs to know what a normaliser gave inverts that run.
||| Every name the context defines has a place, an entry at a non-negative
||| index, which the read that finds its definition decides
||| (`definedPlaced`). The evaluator reaches the hosts' partial primitives
||| through `Core.Primitives.Host`, which asserts nothing of them.
module Idris.Host

import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.Coverage
import Core.Env
import public Core.Evaluation
import Core.Normalise
import Core.Normalise.Decoded
import Core.Normalise.Run
import Core.Primitives
import Core.Primitives.Host
import Core.Termination
import Core.TT
import Core.TT.Stored
import Core.Value
import Idris.CommandLine
import Idris.Form
import Idris.Error
import Idris.ModTree
import Idris.Package
import Idris.REPL.Common
import Idris.REPL.Opts
import Idris.SetOptions
import Idris.Syntax

import Data.DPair
import Data.List.HasLength
import Data.List.Quantifiers
import Data.Nat
import Data.So
import Data.Vect
import Decidable.Equality

import Libraries.Data.IntMap
import Libraries.Data.List.SizeOf
import Libraries.Data.LowBits
import Libraries.Data.WithDefault

import Array

%default total
%prefix_record_projections off

------------------------------------------------------------------------------
-- The frozen context
------------------------------------------------------------------------------

||| `Just` is injective.
export
0 justSame : Just x = Just y -> x = y
justSame Refl = Refl

0 nothingIsJust : Nothing = Just x -> Void
nothingIsJust Refl impossible

||| What a frozen context holds at one entry of its definitions record, with
||| the evidence that it is what the reading decoded there (`decodedOf`):
||| the entry, the map's lookup at it, and the entry's address, the low 64
||| bits of its number (`lowBits`), each made once, where the context is
||| frozen (`frozenFrom`), so that no reader of an entry reads its bits
||| again (`entryAddress`).
record Slot (read : IntMap Decoded) where
  constructor MkSlot
  entry : Int
  held : Maybe Decoded
  0 heldThere : IntMap.lookup entry read = held
  address : Fin (capacity 64)
  0 addressed : address = lowBits 64 (cast entry)

||| The context the evaluator reads, frozen once the program is read: every
||| definition the frontend's reading met from the program's entry, each
||| decoded once, where the reading read it (`Decoded`), in an immutable
||| map by entry, beside the definitions record the normalisers run on.
||| Every statement below speaks of one such value, so it speaks of one
||| context. Only `frozenFrom` makes one, from the map of what the reading
||| decoded, so the map holds the very definitions the reading holds, and a
||| definition no reading reaches is never decoded. Its entries are read by
||| number: the context numbers every name it holds, each below the next
||| entry it would give (`extent`), and a slot per number holds what the
||| map holds there (`Slot`), so a read is one read of an array, where the
||| map's lookup descends a tree (`heldAt`); the map stays what every
||| statement of the table is stated over.
|||
||| The normalisers run on this value alone, so a program that holds it
||| never holds the live context. Idris's evaluator unfolds what the record
||| it is given defines, through Idris's lookup, which decodes an entry
||| where it is first read, and reads only its session's options (what it
||| logs) through a reference to a context; that reference is made here,
||| once, holding the record, and nothing the normalisers run writes it.
export
record Frozen where
  constructor MkFrozen
  defs : Defs
  entries : IntMap Decoded
  extent : Nat
  slots : Vector extent (Slot entries)
  reference : Ref Ctxt Defs

||| The definitions record a frozen context was made from, which the
||| normalisers run on.
export
defsOf : Frozen -> Defs
defsOf ctx = ctx.defs

||| A frozen context's definitions as the reading decoded them, by entry.
export
decodedOf : Frozen -> IntMap Decoded
decodedOf ctx = ctx.entries

||| A name resolves to an entry: the one Idris's lookup turns it into
||| (`getNameID`), a resolved name its own.
export
data Resolves : Frozen -> Name -> Int -> Type where
  ResolvedAs : (0 _ : getNameID n (gamma (defsOf ctx)) = Just i) -> Resolves ctx n i

||| A name resolves to one entry.
export
0 resolvesOnce : Resolves ctx n i -> Resolves ctx n j -> i = j
resolvesOnce (ResolvedAs found) (ResolvedAs found') = justSame (trans (sym found) found')

||| A resolved name resolves to its own entry.
export
0 resolvedItself : Resolves ctx (Resolved i) i
resolvedItself = ResolvedAs Refl

||| A name resolving to an entry is Idris's lookup turning it into that
||| entry: what a reader that keys by the lookup's entry reads.
export
0 resolvesAs : Resolves ctx n i -> getNameID n (gamma (defsOf ctx)) = Just i
resolvesAs (ResolvedAs found) = found

||| The entry a name resolves to, or the evidence that it resolves to none.
public export
data Resolution : Frozen -> Name -> Type where
  ResolvedTo : (i : Int) -> (0 _ : Resolves ctx n i) -> Resolution ctx n
  NotInContext : (0 _ : (i : Int) -> Not (Resolves ctx n i)) -> Resolution ctx n

0 unresolvable : getNameID n (gamma (defsOf ctx)) = Nothing ->
                 (i : Int) -> Not (Resolves ctx n i)
unresolvable none i (ResolvedAs found) = nothingIsJust (trans (sym none) found)

||| The entry a name resolves to, as the evaluator's lookup finds it.
export
resolveIn : (ctx : Frozen) -> (n : Name) -> Resolution ctx n
resolveIn ctx n with (getNameID n (gamma (defsOf ctx))) proof found
  _ | Just i = ResolvedTo i (ResolvedAs found)
  _ | Nothing = NotInContext (unresolvable found)

||| That a frozen context defines a name as a global definition: the one
||| decoded at the entry the name resolves to, a place, at a non-negative
||| index. Only this module makes one, by reading the context
||| (`definitionIn`), which decides the entry's sign where it reads it, so
||| a step that unfolds a name unfolds the definition a reader of the same
||| context finds, and a reader that keys definitions by their places has
||| one for every definition.
export
data Defines : Frozen -> Name -> GlobalDef -> Type where
  AtEntry : (0 _ : Resolves ctx n i) ->
            (0 _ : (i < 0) = False) ->
            (0 _ : IntMap.lookup i (decodedOf ctx) = Just e) ->
            (0 _ : e.global = d) ->
            Defines ctx n d

-- What one entry holds, read through another name of the entry.
0 atEntry : Resolves ctx n i -> Resolves ctx n j ->
            IntMap.lookup j (decodedOf ctx) = Just e ->
            IntMap.lookup i (decodedOf ctx) = Just e
atEntry r r' held = trans (cong (\k => IntMap.lookup k (decodedOf ctx)) (resolvesOnce r r')) held

||| A frozen context defines a name as one definition.
export
0 definesOnce : Defines ctx n d -> Defines ctx n d' -> d = d'
definesOnce (AtEntry r _ held same) (AtEntry r' _ held' same') =
  trans (sym same) (trans (cong (.global) (justSame (trans (sym held) (atEntry r r' held')))) same')

||| What a frozen context defines a name as, at the entry the name resolves
||| to, as the reading decoded it there, so that a reader that also needs
||| the entry resolves the name once and decodes nothing; or the evidence
||| that it defines it as nothing: a name it does not resolve, or an entry
||| the reading did not read.
public export
data Definition : Frozen -> Name -> Type where
  DefinedAs : (i : Int) -> (0 _ : Resolves ctx n i) ->
              (d : Decoded) -> (0 _ : Defines ctx n d.global) -> Definition ctx n
  NotDefined : (0 _ : (d : GlobalDef) -> Not (Defines ctx n d)) -> Definition ctx n

0 undefinedWhere : ((i : Int) -> Not (Resolves ctx n i)) ->
                   (d : GlobalDef) -> Not (Defines ctx n d)
undefinedWhere none d (AtEntry r _ _ _) = none _ r

0 emptyEntry : Resolves ctx n i -> IntMap.lookup i (decodedOf ctx) = Nothing ->
               (d : GlobalDef) -> Not (Defines ctx n d)
emptyEntry r none d (AtEntry r' _ held _) = nothingIsJust (trans (sym none) (atEntry r r' held))

0 unplaced : Resolves ctx n i -> (i < 0) = True -> (d : GlobalDef) -> Not (Defines ctx n d)
unplaced r negative d (AtEntry r' placed _ _) =
  absurd (trans (sym negative) (replace {p = \k => (k < 0) = False} (resolvesOnce r' r) placed))

-- What the reading decoded at an entry, with the evidence that it is the
-- map's (`decodedOf`), read off the entry's slot: one read of an array, in
-- place of the map's descent of its tree. Essential, the comparison: an
-- array's read says nothing of which slot it read, so each slot holds the
-- entry it was made at, and the read compares that with the entry asked,
-- one comparison of two machine integers. The slots are made in order, so
-- the two are always one; an entry no slot is at (a negative one, or one
-- the context never gave) is read through the map.
heldAt : (ctx : Frozen) -> (i : Int) -> Subset (Maybe Decoded) (\m => IntMap.lookup i (decodedOf ctx) = m)
heldAt ctx i with (cast {to = Nat} i < ctx.extent) proof below
  _ | True = let s = ctx.slots !! [<natToFinLt (cast i) @{eqToSo below}] in case decEq s.entry i of
    Yes same => Element s.held (replace {p = \k => IntMap.lookup k ctx.entries = s.held} same s.heldThere)
    No _ => Element (IntMap.lookup i ctx.entries) Refl
  _ | False = Element (IntMap.lookup i ctx.entries) Refl

||| The address of an entry, the low 64 bits of its number (`lowBits`): the
||| one its slot holds, made once, when the context was frozen. Essential,
||| as `heldAt`'s, the comparison of the slot's entry with the one asked;
||| and an entry no slot is at (a negative one, or one past the extent)
||| has its bits read here.
export
entryAddress : (ctx : Frozen) -> (i : Int) -> Subset (Fin (capacity 64)) (\a => a = lowBits 64 (cast i))
entryAddress ctx i with (cast {to = Nat} i < ctx.extent) proof below
  _ | True = let s = ctx.slots !! [<natToFinLt (cast i) @{eqToSo below}] in case decEq s.entry i of
    Yes same => Element s.address (replace {p = \k => s.address = lowBits 64 (cast k)} same s.addressed)
    No _ => Element (lowBits 64 (cast i)) Refl
  _ | False = Element (lowBits 64 (cast i)) Refl

-- The definition at the entry a name resolves to, read where the entry is
-- placed: Idris's terms carry an entry as a bare `Int`, which no type keeps
-- from being negative, and a negative one is no place, which defines
-- nothing. So the read decides the sign, once, here, where the table meets
-- the `Int`, and every definition it finds carries its place.
definedAt : (ctx : Frozen) -> (i : Int) -> (0 _ : Resolves ctx n i) -> Definition ctx n
definedAt ctx i r with (i < 0) proof sign
  _ | True = NotDefined (unplaced r sign)
  _ | False = case heldAt ctx i of
    Element (Just d) held => DefinedAs i r d (AtEntry r sign held Refl)
    Element Nothing held => NotDefined (emptyEntry r held)

||| The definition a frozen context gives a name, with the entry it is at:
||| one resolution of the name and one pure read of an immutable value.
export
definitionIn : (ctx : Frozen) -> (n : Name) -> Definition ctx n
definitionIn ctx n = case resolveIn ctx n of
  ResolvedTo i r => definedAt ctx i r
  NotInContext none => NotDefined (undefinedWhere none)

||| What a frozen context defines a name as is what the reading decoded at
||| the entry the name resolves to: a reader that keeps a table by the same
||| entries finds its own entry there.
export
0 decodedHeld : Resolves ctx n i -> Defines ctx n d -> (e : Decoded ** (IntMap.lookup i (decodedOf ctx) = Just e, e.global = d))
decodedHeld r (AtEntry r' _ held same) = (_ ** (atEntry r r' held, same))

||| Two names resolve to one entry: they name one definition, whichever
||| spelling each has (a full name, a resolved one).
public export
data SameEntry : Frozen -> Name -> Name -> Type where
  OneEntry : (0 _ : Resolves ctx m i) -> (0 _ : Resolves ctx n i) -> SameEntry ctx m n

||| Whether two names name one entry, with the evidence either way.
public export
data Compared : Frozen -> Name -> Name -> Type where
  BothAt : (0 _ : SameEntry ctx m n) -> Compared ctx m n
  Apart : (0 _ : Not (SameEntry ctx m n)) -> Compared ctx m n

0 apart : Resolves ctx m i -> Resolves ctx n j -> Not (i = j) -> Not (SameEntry ctx m n)
apart r r' differ (OneEntry s s') = differ (trans (resolvesOnce r s) (sym (resolvesOnce r' s')))

0 unresolvedLeft : ((i : Int) -> Not (Resolves ctx m i)) -> Not (SameEntry ctx m n)
unresolvedLeft none (OneEntry s _) = none _ s

0 unresolvedRight : ((i : Int) -> Not (Resolves ctx n i)) -> Not (SameEntry ctx m n)
unresolvedRight none (OneEntry _ s) = none _ s

||| Whether two names name one entry of a frozen context.
export
compareEntries : (ctx : Frozen) -> (m, n : Name) -> Compared ctx m n
compareEntries ctx m n = case resolveIn ctx m of
  NotInContext none => Apart (unresolvedLeft none)
  ResolvedTo i r => case resolveIn ctx n of
    NotInContext none => Apart (unresolvedRight none)
    ResolvedTo j r' => case decEq i j of
      Yes same => BothAt (OneEntry r (rewrite same in r'))
      No differ => Apart (apart r r' differ)

------------------------------------------------------------------------------
-- The frozen context as the evaluator's table
------------------------------------------------------------------------------

||| The frozen context as the table the evaluator reads in place of the
||| live context (`Core.Normalise.Run.Source`): a name finds the definition
||| the reading decoded at the entry it resolves to, with the frozen
||| context's evidence that it defines the name so (`Defines`).
||| The entry the frozen context's table finds a name at: the definition the
||| context defines it as, if any.
public export
foundIn : Definition ctx n -> Maybe (Subset Decoded (\d => Defines ctx n d.global))
foundIn (DefinedAs _ _ d defines) = Just (Element d defines)
foundIn (NotDefined _) = Nothing

public export
frozenTable : Frozen -> Table
frozenTable ctx = MkTable (\n, d => Defines ctx n d.global) (\n => foundIn (definitionIn ctx n))

||| A name the frozen context defines is one its table finds.
export
0 definedFound : Defines ctx n d -> (frozenTable ctx).find n = Nothing -> Void
definedFound defines missing = found (definitionIn ctx n) missing
  where
    found : (dn : Definition ctx n) -> foundIn dn = Nothing -> Void
    found (DefinedAs _ _ _ _) eq = absurd eq
    found (NotDefined undefined) _ = undefined _ defines

------------------------------------------------------------------------------
-- What each normaliser evaluates
------------------------------------------------------------------------------

-- What each normaliser evaluates is the evaluation the evaluator runs for
-- it (`Core.Evaluation.evaluationOf`), each of its choices a type.

||| The evaluation of a part a form reads as written (`writtenRunning`):
||| its holes run, and what always reduces or computes a type, every value
||| left as written.
public export
writtenEvaluation : Evaluation -> Evaluation
writtenEvaluation (MkEvaluation u r a) = MkEvaluation u (writtenRunning r) a

||| A type's head that computes a type: a universe, or a definition of no
||| arguments, in the frozen context, whose one leaf computes one. Each
||| alias is followed once; an alias that leads back to itself computes no
||| type, and no derivation goes round it.
public export
data ComputesType : Frozen -> ResultHead -> Type where
  IsUniverse : ComputesType ctx HeadUniverse
  ThroughAlias : (0 _ : Defines ctx n a) ->
                 (0 _ : definition a = PMDef info [] body) ->
                 (0 _ : TreeOf body (STerm i leaf)) ->
                 ComputesType ctx (resultHead leaf) ->
                 ComputesType ctx (HeadAlias n)

------------------------------------------------------------------------------
-- The forms the evaluator reads
------------------------------------------------------------------------------

||| A term as a head applied to arguments, the first argument first,
||| whatever the locations of its applications.
public export
data Spine : Term vars -> (head : Term vars) -> List (Term vars) -> Type where
  Head : Spine h h []
  Applied : Spine f h args -> Spine (App fc f a) h (args ++ [a])

||| What a dotted term stands for, through every dot, which the evaluator
||| matches through.
public export
data Shows : Term vars -> Term vars -> Type where
  Itself : Shows t t
  ThroughDot : Shows t u -> Shows (Erased fc (Dotted t)) u

||| A head the evaluator applies to nothing: the arguments it is given are
||| dropped.
public export
data DropsArguments : Term vars -> Type where
  DropsAtPlaceholder : DropsArguments (Erased fc Placeholder)
  DropsAtImpossible : DropsArguments (Erased fc Impossible)
  DropsAtConstant : DropsArguments (PrimVal fc c)
  DropsAtUniverse : DropsArguments (TType fc u)
  DropsAtDelay : DropsArguments (TDelay fc d ty a)

namespace Abstract
  ||| An environment whose binders hold no value: lambdas, function types,
  ||| pattern variables and their types. The evaluator reads a local of
  ||| such an environment as itself, stuck (`evalLocal` unfolds a `let`'s
  ||| value alone, `Run.outerLetTail`), so a normal form under one is open in
  ||| the environment's variables. A `let` and a pattern `let` have no
  ||| constructor: a `let`'s variable enters as a `PVar`, and the value
  ||| keyed to it is put in where it is bound.
  public export
  data Abstract : Env Term vars -> Type where
    NoBinders : Abstract []
    ALam : Abstract env -> Abstract (Lam fc c p ty :: env)
    APi : Abstract env -> Abstract (Pi fc c p ty :: env)
    APVar : Abstract env -> Abstract (PVar fc c p ty :: env)
    APVTy : Abstract env -> Abstract (PVTy fc c ty :: env)

||| What heads a term's normal form, which is all a reader of its head
||| reads: a `Pi` binder; a reference heading its spine, by the name it
||| is applied by and what kind of name that is, its arguments unread; a
||| local of the abstract environment heading its spine, which no step
||| unfolds; or anything else (a universe, a literal, a delay, a stuck
||| unknown, an erasure). It is the head of a type's normal form
||| (`OfNormaliseTypes`), read off the value that normaliser evaluates to
||| before it is quoted, so no argument of the spine and nothing under a binder is
||| quoted to read it.
public export
data HeadForm = HeadPi | HeadRef NameType Name | HeadLocal | HeadOther

-- The head of a value (`HeadForm`), as quoting it and reading the quoted
-- term's head gives: a type or data constructor value quotes to a
-- reference to it, as a stuck reference does, and a stuck local to the
-- local.
headOfValue : NF vars -> HeadForm
headOfValue (NBind _ _ (Pi {}) _) = HeadPi
headOfValue (NTCon _ n arity _) = HeadRef (TyCon arity) n
headOfValue (NDCon _ n tag arity _) = HeadRef (DataCon tag arity) n
headOfValue (NApp _ (NRef k n) _) = HeadRef (nameTypeOf k) n
headOfValue (NApp _ (NLocal _ _ _) _) = HeadLocal
headOfValue _ = HeadOther

------------------------------------------------------------------------------
-- Normalising in the frozen context
------------------------------------------------------------------------------

||| What a normaliser of a form does to a term under an environment, in a
||| frozen context: the evaluator's run, at the form's evaluation, reading
||| the frozen context's definitions (`frozenTable`), from the term to a
||| value, and the read-back of that value to the term it gives
||| (`Core.Normalise.Run`).
public export
data Normalises : NormalForm -> (ctx : Frozen) -> {vars : Scope} -> Env Term vars -> Term vars -> Term vars -> Type where
  RunsTo : Evaluates (Fixed (frozenTable ctx)) (defsOf ctx) (evaluationOf form) Whole env LocalEnv.empty t [] v ->
           ReadsBack (Fixed (frozenTable ctx)) (defsOf ctx) ReadsTerms 0 None env v u ->
           Normalises form ctx env t u

||| A term's normal form under an environment, as a normaliser of a form
||| gave it in a frozen context, with the run that gave it (`Normalises`),
||| which no reader pays for.
public export
record Normalised (form : NormalForm) (ctx : Frozen) {vars : Scope} (env : Env Term vars) (t : Term vars) where
  constructor MkNormalised
  value : Term vars
  0 run : Normalises form ctx env t value

-- A normaliser's normal form of a term under an environment whose binders
-- hold no value, on the frozen context alone: the evaluator run at the
-- form's evaluation over the frozen context's definitions, and its value
-- read back, each with the run it took, open in the environment's
-- variables (`Abstract`), which a reader of the run inverts at a local.
-- The context's own reference is the one the evaluator reads its options
-- through.
covering
normalisedIn : (form : NormalForm) -> (ctx : Frozen) -> {vars : Scope} -> (env : Env Term vars) -> (0 _ : Abstract env) ->
               (t : Term vars) -> Core (Normalised form ctx env t)
normalisedIn form ctx env _ t
    = do Element v rv <- normalRun {c = ctx.reference} (defsOf ctx) (evaluationOf form) (Fixed (frozenTable ctx)) env t
         Element u ru <- readBackRun {c = ctx.reference} (defsOf ctx) (Fixed (frozenTable ctx)) 0 None env v
         pure (MkNormalised u (RunsTo rv ru))

------------------------------------------------------------------------------
-- Strengthening
------------------------------------------------------------------------------

-- The one map of terms a reader of a term's variables reads: a term read
-- over its scope without a variable the term does not mention, as eta
-- contraction reads a lambda's body without the lambda's variable. It
-- rebuilds every node from its parts but a local, and keeps every
-- reference and every unknown.

||| Index i of a scope, once the variable after its first o is dropped, is
||| index j: past the dropped one, one less; below it, the same. The
||| dropped one itself has no index there.
public export
data Dropped : (o, i, j : Nat) -> Type where
  DropPast : Dropped Z (S i) i
  DropBefore : Dropped (S o) Z Z
  DropUnder : Dropped o i j -> Dropped (S o) (S i) (S j)

mutual
  ||| A term read over its scope without the variable at index o, which it
  ||| does not mention: the same term, each index past that variable one
  ||| lower (`Dropped`), under each binder o one deeper. A reference is
  ||| kept, and an unknown over its arguments so read: neither is a
  ||| variable.
  public export
  data Strengthened : Nat -> Term xs -> Term ys -> Type where
    SnLocal : {0 p : IsVar n i xs} -> {0 q : IsVar m j ys} -> (0 _ : Dropped o i j) ->
              Strengthened o (Local fc l i p) (Local fc l j q)
    SnRef : Strengthened o (Ref fc nt nm) (Ref fc nt nm)
    SnMeta : AllStrengthened o ts us -> Strengthened o (Meta fc nm k ts) (Meta fc nm k us)
    SnBind : BinderStrengthened o b b' -> Strengthened (S o) sc sc' ->
             Strengthened o (Bind fc y b sc) (Bind fc y b' sc')
    SnApp : Strengthened o f f' -> Strengthened o a a' ->
            Strengthened o (App fc f a) (App fc f' a')
    SnAs : Strengthened o a a' -> Strengthened o t t' ->
           Strengthened o (As fc s a t) (As fc s a' t')
    SnDelayed : Strengthened o t t' -> Strengthened o (TDelayed fc r t) (TDelayed fc r t')
    SnDelay : Strengthened o ty ty' -> Strengthened o a a' ->
              Strengthened o (TDelay fc e ty a) (TDelay fc e ty' a')
    SnForce : Strengthened o t t' -> Strengthened o (TForce fc r t) (TForce fc r t')
    SnPrim : Strengthened o (PrimVal fc k) (PrimVal fc k)
    SnPlaceholder : Strengthened o (Erased fc Placeholder) (Erased fc Placeholder)
    SnImpossible : Strengthened o (Erased fc Impossible) (Erased fc Impossible)
    SnDotted : Strengthened o t t' -> Strengthened o (Erased fc (Dotted t)) (Erased fc (Dotted t'))
    SnType : Strengthened o (TType fc u) (TType fc u)

  public export
  data AllStrengthened : Nat -> List (Term xs) -> List (Term ys) -> Type where
    SnNone : AllStrengthened o [] []
    SnEach : Strengthened o t u -> AllStrengthened o ts us ->
             AllStrengthened o (t :: ts) (u :: us)

  public export
  data BinderStrengthened : Nat -> Binder (Term xs) -> Binder (Term ys) -> Type where
    SnLam : PiStrengthened o p p' -> Strengthened o ty ty' ->
            BinderStrengthened o (Lam fc r p ty) (Lam fc r p' ty')
    SnLet : Strengthened o v v' -> Strengthened o ty ty' ->
            BinderStrengthened o (Let fc r v ty) (Let fc r v' ty')
    SnPi : PiStrengthened o p p' -> Strengthened o ty ty' ->
           BinderStrengthened o (Pi fc r p ty) (Pi fc r p' ty')
    SnPVar : PiStrengthened o p p' -> Strengthened o ty ty' ->
             BinderStrengthened o (PVar fc r p ty) (PVar fc r p' ty')
    SnPLet : Strengthened o v v' -> Strengthened o ty ty' ->
             BinderStrengthened o (PLet fc r v ty) (PLet fc r v' ty')
    SnPVTy : Strengthened o ty ty' -> BinderStrengthened o (PVTy fc r ty) (PVTy fc r ty')

  public export
  data PiStrengthened : Nat -> PiInfo (Term xs) -> PiInfo (Term ys) -> Type where
    SnImplicit : PiStrengthened o Implicit Implicit
    SnExplicit : PiStrengthened o Explicit Explicit
    SnAutoImplicit : PiStrengthened o AutoImplicit AutoImplicit
    SnDefault : Strengthened o t u -> PiStrengthened o (DefImplicit t) (DefImplicit u)

------------------------------------------------------------------------------
-- Running a normaliser
------------------------------------------------------------------------------

-- The head of the value a type's normalisation (`OfNormaliseTypes`) gives
-- a term under an environment (`HeadForm`), on the frozen context alone, as
-- `normalisedIn` runs it.
covering
headOfTypeIn : (ctx : Frozen) -> {vars : Scope} -> (env : Env Term vars) -> (0 _ : Abstract env) ->
               (t : Term vars) -> Core HeadForm
headOfTypeIn ctx env _ t
    = (\v => headOfValue v.fst) <$>
        normalRun {c = ctx.reference} (defsOf ctx) (evaluationOf OfNormaliseTypes) (Fixed (frozenTable ctx)) env t

-- What a constructor's type says of building a value of a type under an
-- environment (`Coverage.fitting`), on the frozen context alone: the type
-- evaluated as a type's normalisation evaluates it (`headOfTypeIn`), the
-- constructor's fresh names numbered from the first.
covering
constructorFitIn : (ctx : Frozen) -> {vars : Scope} -> (env : Env Term vars) -> (0 _ : Abstract env) ->
                   (t : Term vars) -> (con : Name) -> Core (Fit vars)
constructorFitIn ctx env _ t con
    = do Element v _ <- normalRun {c = ctx.reference} (defsOf ctx) (evaluationOf OfNormaliseTypes) (Fixed (frozenTable ctx)) env t
         fitting {c = ctx.reference} (defsOf ctx) env 0 v con

||| What a form reads of a constructor's argument: the argument in that
||| form (`ArgumentInForm`); the argument in head form (`ArgumentInHead`):
||| its value taken to its head, under every binder, that head's arguments
||| as written, so two spellings of one head are one form and nothing past
||| a head is evaluated; the argument as written, its holes and what
||| computes a type alone run (`ArgumentAsWritten`), the same value less
||| evaluated, so a form that reads it so loses nothing; or nothing
||| (`ArgumentUnread`), written as the placeholder and never evaluated,
||| which only a form never substituted reads, of an argument nothing past
||| it names.
public export
data ArgumentRead = ArgumentInForm | ArgumentInHead | ArgumentAsWritten | ArgumentUnread

||| What a form reads of a constructor applied: of a natural-like type's
||| zero none of its arguments and of its successor its predecessor alone,
||| an index of either being its number; of any other each argument as its
||| read says (`ArgumentRead`), any past the reads in the form; or every
||| argument in the form.
public export
data ConstructorReading = ReadsZero | ReadsSuccessor | ReadsArguments (List ArgumentRead) | ReadsEveryArgument

||| Whether a type constructor heading a binder's domain as written shows
||| the kind of what the binder binds, its head answering every question a
||| reader of the binder asks of it (`KindShown`), with how the domain's
||| arguments are read past it: in the form where a reader of the domain
||| reads them, the parameters that choose something at run time, which
||| its instance is keyed by, and as written where none does; or not
||| (`KindHidden`).
public export
data KindShowing = KindShown ConstructorReading | KindHidden

||| How a form reads a binder's domain, every other part of the binder being
||| read in the form and none read whole: in the form (`DomainInForm`); as
||| the type constructor applied where one that shows its kind, as the
||| function says (`KindShowing`), heads it as written, each argument as
||| its kind's reading says, one as written with its holes and what
||| computes a type alone run, and in the form where none does
||| (`DomainShownAsWritten`); or not at all (`DomainUnread`), written as the
||| placeholder and never evaluated, as `ArgumentUnread` leaves an argument:
||| the index form's reading of an erased binder, whose domain holds no
||| index place and keys nothing.
public export
data BinderRead = DomainInForm | DomainShownAsWritten (Name -> KindShowing) | DomainUnread

||| What a form reads of a function applied that the evaluator left stuck,
||| by the kind of form it makes (`FormKind`). A keying form reads an
||| argument that names a run-time variable as written, its holes and what
||| computes a type alone run and no value unfolded, and any other in the
||| form, and builds the
||| head applied to them (`RuntimeHeld`): a type names a run-time value and
||| never computes it, so the term written for one loses nothing, where its
||| form would write out, without sharing, every unfolding of the
||| definitions applied to it (a chain of local definitions each doubling
||| the last, `length s18`, 2^18 appends). An index form reads every
||| argument in the form and holds the application as one of its own
||| (`InFormOnce`): an argument met as a term not yet run is kept by the
||| number `keyOf` gives how it is written, so one its scope names twice is
||| evaluated and read once and is one form wherever it stands, and the
||| application's leaf is what `leafOf` makes of its spine where a reader
||| first demands it. Both are functions of any scope, so nothing the walk
||| holds has a type made of the scope it walks in.
public export
data StuckRead : FormKind -> Type where
  RuntimeHeld : StuckRead Keying
  InFormOnce : (keyOf : {0 s : Scope} -> Term s -> Core Int) ->
               (leafOf : {0 s : Scope} -> Spine Indexing s -> Core (StuckLeaf s)) -> StuckRead Indexing

||| A form's decisions (`formIn`), each asked where the walk meets what it
||| decides: how it reads a binder of a quantity (`binderOf`), what it
||| reads of a data constructor's arguments (`dataConstructorOf`) and of a
||| type constructor's (`typeConstructorOf`), what it reads of each argument
||| of a global function applied that is stuck, by the definition it is
||| (`functionOf`: each as its read says, any past the reads as `stuckOf`
||| reads one, a local applied reading every one so), and how it holds a
||| stuck application (`stuckOf`), which fixes the kind of form it makes.
public export
record FormReading (k : FormKind) where
  constructor MkFormReading
  binderOf : RigCount -> BinderRead
  dataConstructorOf : Name -> ConstructorReading
  typeConstructorOf : Name -> ConstructorReading
  functionOf : Name -> List ArgumentRead
  stuckOf : StuckRead k

-- The quantities of the binders a walk has crossed, the innermost first.
data Crossed : Scope -> Type where
  NoneCrossed : Crossed []
  Crossing : RigCount -> Crossed bound -> Crossed (x :: bound)

-- Where a walk is: the level the next binder it crosses binds at, the
-- binders it has crossed (`Bounds` + O(1) `QuoteBounds`), and each one's
-- quantity (`Crossed`), so that a variable it meets is known run-time or not.
record At (bound : Scope) where
  constructor MkAt
  level : Int
  bounds : Bounds bound
  qb : QuoteBounds level bound
  crossed : Crossed bound

-- The walk past one more binder, of a quantity.
past : (x : Name) -> RigCount -> At bound -> At (x :: bound)
past x rig (MkAt level bounds qb crossed)
  = MkAt (level + 1) (Add x (levelName level) bounds) (pushBound x level qb) (Crossing rig crossed)

-- Whether a variable of a walk's scope is run-time: one the walk crossed
-- by its binder's quantity there, one of the scope the walk reads in by
-- its binder's in the environment.
runtimeVar : {vars : Scope} -> Crossed bound -> Env Term vars -> (idx : Nat) -> (0 _ : IsVar n idx (bound ++ vars)) -> Bool
runtimeVar NoneCrossed env idx p = not (isErased (multiplicityAt p env))
runtimeVar (Crossing rig _) env Z _ = not (isErased rig)
runtimeVar (Crossing _ crossed) env (S k) p = runtimeVar crossed env k (dropLater p)

-- Whether a term under `inner` binders of its own names a run-time
-- variable of the walk's scope (`runtimeVar`).
mutual
  namesRuntime : {vars : Scope} -> Crossed bound -> Env Term vars -> SizeOf inner -> Term (inner ++ (bound ++ vars)) -> Bool
  namesRuntime crossed env sz (Local _ _ idx p) = case locateNVar sz (MkNVar p) of
    Left _ => False
    Right (MkNVar {nvarIdx = i} q) => runtimeVar crossed env i q
  namesRuntime crossed env sz (Meta _ _ _ args) = namesRuntimeAll crossed env sz args
  namesRuntime crossed env sz (Bind _ _ b sc) = binderNamesRuntime crossed env sz b || namesRuntime crossed env (suc sz) sc
  namesRuntime crossed env sz (App _ f a) = namesRuntime crossed env sz f || namesRuntime crossed env sz a
  namesRuntime crossed env sz (As _ _ a pat) = namesRuntime crossed env sz a || namesRuntime crossed env sz pat
  namesRuntime crossed env sz (TDelayed _ _ t) = namesRuntime crossed env sz t
  namesRuntime crossed env sz (TDelay _ _ ty t) = namesRuntime crossed env sz ty || namesRuntime crossed env sz t
  namesRuntime crossed env sz (TForce _ _ t) = namesRuntime crossed env sz t
  namesRuntime crossed env sz (Erased _ (Dotted t)) = namesRuntime crossed env sz t
  namesRuntime crossed env sz _ = False

  namesRuntimeAll : {vars : Scope} -> Crossed bound -> Env Term vars -> SizeOf inner -> List (Term (inner ++ (bound ++ vars))) -> Bool
  namesRuntimeAll crossed env sz [] = False
  namesRuntimeAll crossed env sz (t :: ts) = namesRuntime crossed env sz t || namesRuntimeAll crossed env sz ts

  binderNamesRuntime : {vars : Scope} -> Crossed bound -> Env Term vars -> SizeOf inner -> Binder (Term (inner ++ (bound ++ vars))) -> Bool
  binderNamesRuntime crossed env sz (Lam _ _ _ ty) = namesRuntime crossed env sz ty
  binderNamesRuntime crossed env sz (Let _ _ val ty) = namesRuntime crossed env sz val || namesRuntime crossed env sz ty
  binderNamesRuntime crossed env sz (Pi _ _ _ ty) = namesRuntime crossed env sz ty
  binderNamesRuntime crossed env sz (PVar _ _ _ ty) = namesRuntime crossed env sz ty
  binderNamesRuntime crossed env sz (PLet _ _ val ty) = namesRuntime crossed env sz val || namesRuntime crossed env sz ty
  binderNamesRuntime crossed env sz (PVTy _ _ ty) = namesRuntime crossed env sz ty

-- A local written under the binders of the term it stands in and those
-- that term is written under (`around`) is under both, the term's first.
0 underBoth : (inner, around, free : Scope) -> (inner ++ around) ++ free = inner ++ (around ++ free)
underBoth [] around free = Refl
underBoth (x :: inner) around free = cong (x ::) (underBoth inner around free)

mutual
  -- A closure's term (`Value.Closure`), under `inner` binders of its own,
  -- written where it stands, under `around` binders of the term it is
  -- written into: each local its environment binds that the term names
  -- written there (`localWritten`), under the term's own binders and
  -- those, and every other variable its outer scope's, which a leaf has
  -- none of (`Run.outerVar`), put under both by its index: the term the
  -- closure stands for, nothing run. A local is written only where the
  -- term names it, and in place, so no local the term never names is
  -- written and no written term is copied to move it under binders; a
  -- local the evaluator already ran is a value, read back by `value`.
  covering
  writtenOver : {0 inner, around, free : Scope} -> {0 ext : Scope} -> (o : Outer free ext) ->
                (value : Closure free -> Core (Term free)) -> SizeOf around -> SizeOf inner -> SizeOf vs -> LocalEnv free vs ->
                Term (inner ++ (vs ++ ext)) -> Core (Term (inner ++ (around ++ free)))
  writtenOver {inner} {around} {free} o value sh inn vsz locs (Local fc r idx p) = case locateNVar inn (MkNVar p) of
    Left (MkNVar {nvarIdx} q) => pure (Local fc r nvarIdx (embedIsVar q))
    Right (MkNVar q) => case locateNVar vsz (MkNVar q) of
      Left (MkNVar q') =>
        (\t => Builtin.replace {p = \s => Term s} (underBoth inner around free) t) <$> localWritten value (inn + sh) q' locs
      Right (MkNVar {nvarIdx} q'') =>
        pure (Local fc r (size inn + (size sh + outerIdx o nvarIdx)) (weakenIsVar inn (weakenIsVar sh (outerVar o q''))))
  writtenOver o value sh inn vsz locs (Ref fc nt n) = pure (Ref fc nt n)
  writtenOver o value sh inn vsz locs (Meta fc n i args) = Meta fc n i <$> writtenAll o value sh inn vsz locs args
  writtenOver o value sh inn vsz locs (Bind fc x b sc) =
    Bind fc x <$> writtenBinder o value sh inn vsz locs b <*> writtenOver o value sh (suc inn) vsz locs sc
  writtenOver o value sh inn vsz locs (App fc f a) = App fc <$> writtenOver o value sh inn vsz locs f <*> writtenOver o value sh inn vsz locs a
  writtenOver o value sh inn vsz locs (As fc side a p) = As fc side <$> writtenOver o value sh inn vsz locs a <*> writtenOver o value sh inn vsz locs p
  writtenOver o value sh inn vsz locs (TDelayed fc r t) = TDelayed fc r <$> writtenOver o value sh inn vsz locs t
  writtenOver o value sh inn vsz locs (TDelay fc r t x) = TDelay fc r <$> writtenOver o value sh inn vsz locs t <*> writtenOver o value sh inn vsz locs x
  writtenOver o value sh inn vsz locs (TForce fc r t) = TForce fc r <$> writtenOver o value sh inn vsz locs t
  writtenOver o value sh inn vsz locs (PrimVal fc c) = pure (PrimVal fc c)
  writtenOver o value sh inn vsz locs (Erased fc (Dotted t)) = Erased fc . Dotted <$> writtenOver o value sh inn vsz locs t
  writtenOver o value sh inn vsz locs (Erased fc Impossible) = pure (Erased fc Impossible)
  writtenOver o value sh inn vsz locs (Erased fc Placeholder) = pure (Erased fc Placeholder)
  writtenOver o value sh inn vsz locs (TType fc u) = pure (TType fc u)

  -- The local a closure's term names, its closure written where it
  -- stands, under `around` binders.
  covering
  localWritten : {i : Nat} -> (value : Closure free -> Core (Term free)) -> SizeOf around -> (0 _ : IsVar n i vs) ->
                 LocalEnv free vs -> Core (Term (around ++ free))
  localWritten {i = Z} value sh First (ConsL cl _) = closureUnder value sh cl
  localWritten {i = S k} value sh (Later q) (ConsL _ cls) = localWritten value sh q cls
  localWritten {i} value sh p (FrameL len hl vec) = closureUnder value sh (index1 vec (natToFinLT i {prf = isVarLT hl p}))
  localWritten value sh First EmptyL impossible
  localWritten value sh (Later _) EmptyL impossible

  -- A closure written under `around` binders: a term not yet run, as
  -- written (`writtenOver`); a value, read back by `value`, then under them.
  covering
  closureUnder : (value : Closure free -> Core (Term free)) -> SizeOf around -> Closure free -> Core (Term (around ++ free))
  closureUnder value sh (MkClosure {vars = vs} o _ locs _ tm) = writtenOver o value sh zero (mkSizeOf vs) locs tm
  closureUnder value sh cl = weakenNs sh <$> value cl

  covering
  writtenAll : {0 ext : Scope} -> (o : Outer free ext) -> (value : Closure free -> Core (Term free)) -> SizeOf around ->
               SizeOf inner -> SizeOf vs -> LocalEnv free vs -> List (Term (inner ++ (vs ++ ext))) ->
               Core (List (Term (inner ++ (around ++ free))))
  writtenAll o value sh inn vsz locs [] = pure []
  writtenAll o value sh inn vsz locs (t :: ts) = (::) <$> writtenOver o value sh inn vsz locs t <*> writtenAll o value sh inn vsz locs ts

  covering
  writtenPi : {0 ext : Scope} -> (o : Outer free ext) -> (value : Closure free -> Core (Term free)) -> SizeOf around ->
              SizeOf inner -> SizeOf vs -> LocalEnv free vs -> PiInfo (Term (inner ++ (vs ++ ext))) ->
              Core (PiInfo (Term (inner ++ (around ++ free))))
  writtenPi o value sh inn vsz locs Implicit = pure Implicit
  writtenPi o value sh inn vsz locs Explicit = pure Explicit
  writtenPi o value sh inn vsz locs AutoImplicit = pure AutoImplicit
  writtenPi o value sh inn vsz locs (DefImplicit t) = DefImplicit <$> writtenOver o value sh inn vsz locs t

  covering
  writtenBinder : {0 ext : Scope} -> (o : Outer free ext) -> (value : Closure free -> Core (Term free)) -> SizeOf around ->
                  SizeOf inner -> SizeOf vs -> LocalEnv free vs -> Binder (Term (inner ++ (vs ++ ext))) ->
                  Core (Binder (Term (inner ++ (around ++ free))))
  writtenBinder o value sh inn vsz locs (Lam fc r p ty) = Lam fc r <$> writtenPi o value sh inn vsz locs p <*> writtenOver o value sh inn vsz locs ty
  writtenBinder o value sh inn vsz locs (Let fc r v ty) = Let fc r <$> writtenOver o value sh inn vsz locs v <*> writtenOver o value sh inn vsz locs ty
  writtenBinder o value sh inn vsz locs (Pi fc r p ty) = Pi fc r <$> writtenPi o value sh inn vsz locs p <*> writtenOver o value sh inn vsz locs ty
  writtenBinder o value sh inn vsz locs (PVar fc r p ty) = PVar fc r <$> writtenPi o value sh inn vsz locs p <*> writtenOver o value sh inn vsz locs ty
  writtenBinder o value sh inn vsz locs (PLet fc r v ty) = PLet fc r <$> writtenOver o value sh inn vsz locs v <*> writtenOver o value sh inn vsz locs ty
  writtenBinder o value sh inn vsz locs (PVTy fc r ty) = PVTy fc r <$> writtenOver o value sh inn vsz locs ty

mutual
  ||| A closure every part of which the evaluator has not run, its own term
  ||| and every local it holds at every depth, runs only holes and what
  ||| always reduces or computes a type (`writtenEvaluation`, whose running
  ||| is never `RunsAll`), and
  ||| every part it already ran a value, held as it is, a local a walk read
  ||| among them: the one closure a read as written runs (`formOf`'s
  ||| `writtenArg`), so a written read is never handed a part that would
  ||| run as the evaluation that made it would, every definition unfolded,
  ||| again at each use.
  public export
  data HeldOnly : Closure free -> Type where
    TermHeldOnly : {0 vs : Scope} -> {0 ext : Scope} -> {0 o : Outer free ext} -> {0 opts : Evaluation} ->
               {0 locs : LocalEnv free vs} -> {0 env : Env Term free} -> {0 tm : Term (Scope.addInner ext vs)} ->
               LocalsHeldOnly locs -> HeldOnly (MkClosure o (writtenEvaluation opts) locs env tm)
    ValueHeldOnly : HeldOnly (MkNFClosure ev env v)
    CountHeldOnly : HeldOnly (MkNatClosure m i)
    ReadHeldOnly : HeldOnly (MkReadClosure cl ev env v)
    SharedHeldOnly : HeldOnly var -> HeldOnly val -> HeldOnly (MkSharedClosure var val)

  ||| Every local of an environment held only (`HeldOnly`).
  public export
  data LocalsHeldOnly : LocalEnv free vs -> Type where
    NoLocalsHeld : LocalsHeldOnly EmptyL
    LocalHeldOnly : HeldOnly cl -> LocalsHeldOnly cls -> LocalsHeldOnly (ConsL cl cls)

mutual
  ||| A closure held only (`HeldOnly`): its own term and every local it
  ||| holds that the evaluator has not run, at every depth, given the
  ||| written running (`writtenEvaluation`); a local already run held as it
  ||| is.
  export covering
  heldOnly : Closure free -> Subset (Closure free) HeldOnly
  heldOnly (MkClosure o opts locs env tm) =
    let Element locs' held = localsHeldOnly locs in Element (MkClosure o (writtenEvaluation opts) locs' env tm) (TermHeldOnly held)
  heldOnly (MkNFClosure ev env v) = Element (MkNFClosure ev env v) ValueHeldOnly
  heldOnly (MkNatClosure m i) = Element (MkNatClosure m i) CountHeldOnly
  heldOnly (MkReadClosure cl ev env v) = Element (MkReadClosure cl ev env v) ReadHeldOnly
  heldOnly (MkSharedClosure var val) =
    let Element var' hvar = heldOnly var
        Element val' hval = heldOnly val in
        Element (MkSharedClosure var' val') (SharedHeldOnly hvar hval)

  covering
  frameHeldOnly : {0 suf : Scope} -> Vector len (Closure free) ->
                  (done, left : Nat) -> (0 _ : done + left = len) ->
                  (0 _ : HasLength left suf) ->
                  Subset (LocalEnv free suf) LocalsHeldOnly
  frameHeldOnly _ _ Z _ Z = Element EmptyL NoLocalsHeld
  frameHeldOnly vec done (S left) eq (S hl) =
    let 0 next = trans (plusSuccRightSucc done left) eq
        j = natToFinLT done {prf = replace {p = LTE (S done)} next (lteAddRight (S done))}
        Element cl' h = heldOnly (index1 vec j)
        Element cls' hs = frameHeldOnly vec (S done) left next hl in
    Element (ConsL cl' cls') (LocalHeldOnly h hs)

  covering
  localsHeldOnly : LocalEnv free vs -> Subset (LocalEnv free vs) LocalsHeldOnly
  localsHeldOnly EmptyL = Element EmptyL NoLocalsHeld
  localsHeldOnly (FrameL len hl vec) = frameHeldOnly vec Z len Refl hl
  localsHeldOnly (ConsL cl cls) =
    let Element cl' h = heldOnly cl
        Element cls' hs = localsHeldOnly cls in
    Element (ConsL cl' cls') (LocalHeldOnly h hs)

-- What a walk keeps of one scope it walks in, by the kind of form it makes
-- (`FormKind`): nothing, for a keying form (`KeepsNothing`); for an index
-- form, the reading's two functions (`InFormOnce`), the count of stuck
-- applications the whole walk met, and the arguments this scope's walk
-- read where it met them as terms not yet run, by the number their term
-- as written has, each the form it read (`KeepsRead`). Each is a family
-- indexed by the scope, made where the walk enters the scope and read only
-- by its walk.
data ScopeKept : FormKind -> Scope -> Type where
  KeepsNothing : ScopeKept Keying s
  KeepsRead : (keyOf : {0 t : Scope} -> Term t -> Core Int) -> (leafOf : {0 t : Scope} -> Spine Indexing t -> Core (StuckLeaf t)) ->
              (walkMet : IORef Nat) -> (read : IORef (IntMap (Form Indexing s))) -> ScopeKept Indexing s

-- What a walk keeps of the scope it starts in.
started : StuckRead k -> Core (ScopeKept k s)
started RuntimeHeld = pure KeepsNothing
started (InFormOnce keyOf leafOf) = KeepsRead keyOf leafOf <$> coreLift (newIORef 0) <*> coreLift (newIORef empty)

-- What a walk keeps of a scope it enters from one it walks in: the same
-- count of the walk, and none of what that scope read.
entered : ScopeKept k s -> Core (ScopeKept k s')
entered KeepsNothing = pure KeepsNothing
entered (KeepsRead keyOf leafOf met _) = KeepsRead keyOf leafOf met <$> coreLift (newIORef empty)

-- A successor's frame: its constructor applied to the arguments before its
-- predecessor, none of them read (where each stands), and the place of
-- its predecessor.
record SuccessorFrame where
  constructor MkSuccessorFrame
  fc : FC
  con : Name
  tag : Int
  arity : Nat
  before : List FC
  predecessorAt : FC

-- A successor's frame around its predecessor's form.
framed : SuccessorFrame -> Form k s -> Form k s
framed f p = AppliedPart (spineFrom (Ref f.fc (DataCon f.tag f.arity) f.con)
                                    (map (\afc => (afc, WholePart (Erased afc Placeholder))) f.before ++ [(f.predecessorAt, p)]))

-- A value's form under a reading's decisions (`FormReading`), the one tree
-- the walk builds (`Form`): the value read back as the decisions say, each
-- part's value evaluated only where it is read back.
-- A binder is read by its parts under a fresh variable, as the normaliser
-- reads a binder back, its domain in the form, as the type constructor that
-- heads it applied to its arguments each as its reading says, or not at
-- all. A
-- constructor's argument the reading leaves unread is written `Erased`,
-- never evaluated, however large its value (the implicit arguments of
-- `There {xs} p`). One it reads as written is read back with its holes
-- alone run and no definition unfolded but one that always reduces or
-- computes a type: the same value less evaluated, so nothing of it is
-- lost, a type in it named as a type's normalisation names it (`List
-- Addr` where `Addr = Nat` as `List Nat`, as the form reads it) and every
-- value folded (a predicate only an erased field's type names, `\x =>
-- Elem x values` over 2^64 values, keeps `values` folded). A stuck application's arguments are read as the
-- reading says (`StuckRead`), what each scope keeps kept by that scope's
-- walk (`ScopeKept`); a suspension's type in the form. A closed natural
-- held as its count reads back as its literal, as the normaliser reads it,
-- and anything else (a constant, a delay, a universe) exactly as the
-- normaliser reads it back. The walk is the normaliser's read-back with
-- the decisions put in, so a keying form that reads every part in the form
-- is, as its term, the normal form. A run of successors is read back by a
-- loop: each successor's predecessor is evaluated after the one before,
-- its frame kept, and the run put back around the first value no
-- successor heads, so no read-back recursion is as deep as the run is
-- long.
||| How a form reads the value at its root: in the form (`RootInForm`), or
||| in head form (`RootInHead`, as `ArgumentInHead` reads an argument).
public export
data RootRead = RootInForm | RootInHead

covering
formOf : {0 kind : FormKind} -> (ctx : Frozen) -> (reading : FormReading kind) -> RootRead ->
         {vars : Scope} -> (env : Env Term vars) -> NF vars -> Core (Form kind vars)
formOf ctx reading root env v = formQuote root (MkAt 0 None (emptyQuoteBounds 0) NoneCrossed) !(started reading.stuckOf) v
  where
    -- A value read as its `RootRead` says: in the form, or in head form
    -- (`ArgumentInHead`), where a binder's scope is read in head form, a
    -- constructor, a type constructor and a stuck function applied are the
    -- head applied to its arguments each as written (`readsAt`,
    -- `constructorAt`), a numeral is its number, and any other value is
    -- read as in the form; so the evaluator takes the value to its head and
    -- no further.
    covering
    formQuote : RootRead -> {bound : Scope} -> At bound -> ScopeKept k (bound ++ vars) -> NF vars -> Core (Form k (bound ++ vars))

    covering
    run : Closure vars -> Core (NF vars)
    run cl = (.fst) <$> closureRun {c = ctx.reference} (defsOf ctx) (Fixed (frozenTable ctx)) cl

    -- A global applied to fewer arguments than it takes, eta-long: a lambda
    -- over its next argument whose scope applies the application to it, so
    -- the definition runs again there (`Eval.applyToStack` releases the
    -- blocker) and the function reads as its expansion reads: `dec` as
    -- `\y => dec y` does, `\y => A` where `dec _ = A`. Idris's conversion is
    -- up to eta, so a function and its expansion are one term and one
    -- index, and read eta-long, in the form or in head form, both are one.
    -- One lambda is added: where more arguments are missing, the scope's
    -- application is again under-applied and its read-back adds the next,
    -- so the count the blocker carries is not read. The scope runs at the
    -- evaluation an index form is read at (`formIn`); the lambda's
    -- argument and the application it applies are locals of it.
    etaLong : FC -> NF vars -> NF vars
    etaLong fc v =
      NBind fc (knownUN Kx) (Lam fc top Explicit (MkNFClosure ev env (NErased fc Placeholder)))
            (Evaluating {x = knownUN Kx} Leaf ev env (the (LocalEnv vars [knownUN Karg]) (ConsL (MkNFClosure ev env v) EmptyL))
                        (App fc (Local fc Nothing 1 (Later First)) (Local fc Nothing 0 First)) [])
      where
        ev : Evaluation
        ev = evaluationOf OfNormaliseTypes

    covering
    whole : {bound : Scope} -> At bound -> NF vars -> Core (Term (bound ++ vars))
    whole at v = (.fst) <$> readBackRun {c = ctx.reference} (defsOf ctx) (Fixed (frozenTable ctx)) at.level at.bounds env v

    -- An argument read as its `RootRead` says: in the form, or in head
    -- form (`ArgumentInHead`).
    covering
    argIn : RootRead -> {bound : Scope} -> At bound -> ScopeKept k (bound ++ vars) -> (FC, Closure vars) -> Core (FC, Form k (bound ++ vars))
    argIn rootRead at kept (afc, cl) = (\a => (afc, a)) <$> formQuote rootRead at kept !(run cl)

    covering
    argsIn : {bound : Scope} -> At bound -> ScopeKept k (bound ++ vars) -> List (FC, Closure vars) ->
             Core (List (FC, Form k (bound ++ vars)))
    argsIn at kept = traverse (argIn RootInForm at kept)

    -- An argument as written, its holes and what computes a type alone
    -- run: a closure held only (`HeldOnly`), run and read back.
    covering
    writtenArg : {bound : Scope} -> At bound -> Subset (Closure vars) HeldOnly -> Core (Term (bound ++ vars))
    writtenArg at held = whole at !(run held.fst)

    -- A stuck function's argument in a keying form (`RuntimeHeld`): as
    -- written (`appliedOf`, whatever the stuck run read of it) where it
    -- names a run-time variable, in the form otherwise.
    covering
    heldArg : {bound : Scope} -> At bound -> ScopeKept k (bound ++ vars) -> (FC, Closure vars) ->
              Core (FC, Form k (bound ++ vars))
    heldArg at kept (afc, cl) = do
      written <- writtenArg at (heldOnly (appliedOf cl))
      if namesRuntime at.crossed env zero written then pure (afc, WholePart written) else argIn RootInForm at kept (afc, cl)

    -- A closure as written, in the walk's scope before the binders it
    -- crossed: a term the evaluator has not run, each local it names
    -- written where it stands (`closureUnder`), nothing run; a value it
    -- ran, read back as the normaliser reads it.
    covering
    closureWritten : Int -> Closure vars -> Core (Term vars)
    closureWritten level =
      closureUnder (\cl => do v <- run cl
                              (.fst) <$> readBackRun {c = ctx.reference} (defsOf ctx) (Fixed (frozenTable ctx)) level None env v)
                   zero

    -- A stuck function's argument in an index form (`InFormOnce`), with its
    -- term: one applied as a term not yet run, whatever the stuck run read
    -- of it (`appliedOf`), is kept by the number its term as written has
    -- (`keyOf`), so one its scope read before is what that one was read
    -- as, and any other is read now and kept; a value is read where it is
    -- met, its term its form's.
    covering
    sharedArg : {bound : Scope} -> At bound -> ScopeKept k (bound ++ vars) -> (keyOf : {0 s : Scope} -> Term s -> Core Int) ->
                IORef (IntMap (Form k (bound ++ vars))) -> (FC, Closure vars) -> Core (FC, Form k (bound ++ vars), Term (bound ++ vars))
    sharedArg at kept keyOf read (afc, cl) = case appliedOf cl of
      written@(MkClosure {}) => do
        w <- refsToLocals at.bounds <$> closureWritten at.level written
        key <- keyOf w
        Nothing <- lookup key <$> coreLift (readIORef read)
          | Just f => pure (afc, f, w)
        (_, f) <- argIn RootInForm at kept (afc, cl)
        coreLift (modifyIORef read (insert key f))
        pure (afc, f, w)
      _ => do
        (_, f) <- argIn RootInForm at kept (afc, cl)
        pure (afc, f, formTerm f)

    -- A head's arguments, each as its read says (`ArgumentRead`), any past
    -- the reads in the form: one unread written `Erased` and never
    -- evaluated, one as written made by `written` of its term, its holes
    -- and what computes a type alone run, one in head form as `inHead`
    -- reads it, one in the form as `inForm` reads it. The one rule every
    -- head's arguments are read by, a constructor's and a stuck
    -- function's alike.
    covering
    readBy : {0 a : Type} -> {bound : Scope} -> At bound -> (written : FC -> Term (bound ++ vars) -> a) -> (inForm : (FC, Closure vars) -> Core a) ->
             (inHead : (FC, Closure vars) -> Core a) -> List ArgumentRead -> List (FC, Closure vars) -> Core (List a)
    readBy at written inForm inHead (ArgumentUnread :: left) ((afc, _) :: as)
        = (written afc (Erased afc Placeholder) ::) <$> readBy at written inForm inHead left as
    readBy at written inForm inHead (ArgumentAsWritten :: left) ((afc, cl) :: as)
        = (\w, rest => written afc w :: rest) <$> writtenArg at (heldOnly (appliedOf cl)) <*> readBy at written inForm inHead left as
    readBy at written inForm inHead (ArgumentInHead :: left) (a :: as) = (::) <$> inHead a <*> readBy at written inForm inHead left as
    readBy at written inForm inHead (ArgumentInForm :: left) (a :: as) = (::) <$> inForm a <*> readBy at written inForm inHead left as
    readBy at written inForm inHead [] as = traverse inForm as
    readBy at written inForm inHead _ [] = pure []

    -- A stuck function applied, its head `head` (a global's or a local's),
    -- each argument as `reads` says (`readBy`), as the form's kind holds
    -- one: in a keying form, the head applied to its arguments, each read
    -- in the form held (`heldArg`); in an index form, a stuck application
    -- of its own (`StuckPart`), each argument read in the form read once
    -- per scope (`sharedArg`), numbered among the walk's, its leaf made
    -- where a reader first demands it. A head applied to nothing (a
    -- variable, a constant) is itself.
    covering
    stuckApplied : {bound : Scope} -> At bound -> ScopeKept k (bound ++ vars) -> FC -> Term (bound ++ vars) ->
                   List ArgumentRead -> List (FC, Closure vars) -> Core (Form k (bound ++ vars))
    stuckApplied at kept fc head _ [] = pure (WholePart head)
    stuckApplied at KeepsNothing fc head reads args
        = AppliedPart . spineFrom head <$> readBy at (\afc, w => (afc, WholePart w)) (heldArg at KeepsNothing) (argIn RootInHead at KeepsNothing) reads args
    stuckApplied at kept@(KeepsRead keyOf leafOf met read) fc head reads args = do
      parts <- readBy at (\afc, w => (afc, WholePart w, w)) (sharedArg at kept keyOf read) (\a => (\(afc, f) => (afc, f, formTerm f)) <$> argIn RootInHead at kept a)
                      reads args
      n <- coreLift (readIORef met)
      coreLift (writeIORef met (S n))
      let sp = spineFrom head (map (\(afc, f, _) => (afc, f)) parts)
      leaf <- cellOf (leafOf sp)
      pure (StuckPart (MkStuckApplication sp (map (\(afc, _, w) => (afc, w)) parts) n leaf))

    -- Arguments no reading reads, each written `Erased`.
    unread : {0 s : Scope} -> List (FC, Closure vars) -> List (FC, Form k s)
    unread = map (\(afc, _) => (afc, WholePart (Erased afc Placeholder)))

    -- A spine's arguments before its last, and its last.
    lastOf : List a -> Maybe (List a, a)
    lastOf [] = Nothing
    lastOf [x] = Just ([], x)
    lastOf (x :: xs) = (\(before, l) => (x :: before, l)) <$> lastOf xs

    -- A successor's frame and its predecessor: of a value a natural-like
    -- type's successor heads, other than a closed natural held as its
    -- count, which reads back as its literal.
    successorOf : NF vars -> Maybe (SuccessorFrame, Closure vars)
    successorOf (NDCon _ _ _ _ [(_, MkNatClosure _ _)]) = Nothing
    successorOf (NDCon fc n tag ar args) = case reading.dataConstructorOf n of
      ReadsSuccessor => (\(before, (pfc, p)) => (MkSuccessorFrame fc n tag ar (map fst before) pfc, p)) <$> lastOf args
      _ => Nothing
    successorOf _ = Nothing

    -- The run of successors from a successor parsed (`successorOf`), its
    -- frame and its predecessor, the frames before it the innermost first:
    -- each predecessor evaluated after the one before, and the run put back
    -- around the first that is no successor parsed, read back as
    -- `formQuote` reads it.
    covering
    successors : {bound : Scope} -> At bound -> ScopeKept k (bound ++ vars) -> List SuccessorFrame ->
                 (SuccessorFrame, Closure vars) -> Core (Form k (bound ++ vars))
    successors at kept frames (frame, p) = do
      pv <- run p
      case successorOf pv of
        Just parsed => successors at kept (frame :: frames) parsed
        Nothing => (\t => foldl (\t', f => framed f t') t (frame :: frames)) <$> formQuote RootInForm at kept pv

    -- A constructor's arguments as the reading reads the constructor.
    covering
    constructorArgs : {bound : Scope} -> At bound -> ScopeKept k (bound ++ vars) -> ConstructorReading -> List (FC, Closure vars) ->
                      Core (List (FC, Form k (bound ++ vars)))
    constructorArgs at kept ReadsZero args = pure (unread args)
    constructorArgs at kept ReadsSuccessor args = case lastOf args of
      Just (before, p) => (\p' => unread before ++ [p']) <$> argIn RootInForm at kept p
      Nothing => pure []
    constructorArgs at kept (ReadsArguments reads) args = readBy at (\afc, w => (afc, WholePart w)) (argIn RootInForm at kept) (argIn RootInHead at kept) reads args
    constructorArgs at kept ReadsEveryArgument args = argsIn at kept args

    -- A domain a type constructor that shows its kind heads, run in full:
    -- that constructor applied, each argument as the kind's reading says
    -- (`KindShowing`), one it reads in the form read in the form of its
    -- full run; a type constructor applied runs to itself, so any other
    -- value is read in the form.
    covering
    shownIn : {bound : Scope} -> At bound -> ScopeKept k (bound ++ vars) -> ConstructorReading -> NF vars ->
              Core (Form k (bound ++ vars))
    shownIn at kept reads (NTCon fc n ar args) = AppliedPart . spineFrom (Ref fc (TyCon ar) n) <$> constructorArgs at kept reads args
    shownIn at kept _ v = formQuote RootInForm at kept v

    -- A binder's domain, as the reading reads a binder of its quantity: in
    -- the form; where a type constructor that shows its kind heads it as
    -- written, as that constructor applied (`shownIn`), and in the form
    -- otherwise; or not at all, the placeholder at the binder's place.
    covering
    domainIn : {bound : Scope} -> At bound -> ScopeKept k (bound ++ vars) -> FC -> BinderRead -> Closure vars ->
               Core (Form k (bound ++ vars))
    domainIn at kept _ DomainInForm ty = formQuote RootInForm at kept !(run ty)
    domainIn at kept _ (DomainShownAsWritten kindOf) ty = case !(run (heldOnly ty).fst) of
      NTCon _ n _ _ => case kindOf n of
        KindShown reads => shownIn at kept reads !(run ty)
        KindHidden => formQuote RootInForm at kept !(run ty)
      _ => formQuote RootInForm at kept !(run ty)
    domainIn at kept fc DomainUnread _ = pure (WholePart (Erased fc Placeholder))

    covering
    piInfoIn : {bound : Scope} -> At bound -> ScopeKept k (bound ++ vars) -> PiInfo (Closure vars) ->
               Core (PiInfo (Form k (bound ++ vars)))
    piInfoIn at kept Explicit = pure Explicit
    piInfoIn at kept Implicit = pure Implicit
    piInfoIn at kept AutoImplicit = pure AutoImplicit
    piInfoIn at kept (DefImplicit t) = DefImplicit <$> formQuote RootInForm at kept !(run t)

    -- A binder's parts, each in the form, its domain as `domainIn` reads it.
    covering
    binderIn : {bound : Scope} -> At bound -> ScopeKept k (bound ++ vars) -> BinderRead -> Binder (Closure vars) ->
               Core (Binder (Form k (bound ++ vars)))
    binderIn at kept br (Lam fc r p ty) = Lam fc r <$> piInfoIn at kept p <*> domainIn at kept fc br ty
    binderIn at kept br (Let fc r val ty) = Let fc r <$> formQuote RootInForm at kept !(run val) <*> domainIn at kept fc br ty
    binderIn at kept br (Pi fc r p ty) = Pi fc r <$> piInfoIn at kept p <*> domainIn at kept fc br ty
    binderIn at kept br (PVar fc r p ty) = PVar fc r <$> piInfoIn at kept p <*> domainIn at kept fc br ty
    binderIn at kept br (PLet fc r val ty) = PLet fc r <$> formQuote RootInForm at kept !(run val) <*> domainIn at kept fc br ty
    binderIn at kept br (PVTy fc r ty) = PVTy fc r <$> domainIn at kept fc br ty

    -- A head's reading of its arguments in head form: each it reads as
    -- written, one it leaves unread unread, and every one past its reads
    -- as written too.
    headReads : List ArgumentRead -> List b -> List ArgumentRead
    headReads (ArgumentUnread :: rs) (_ :: as) = ArgumentUnread :: headReads rs as
    headReads (_ :: rs) (_ :: as) = ArgumentAsWritten :: headReads rs as
    headReads [] as = map (const ArgumentAsWritten) as
    headReads _ [] = []

    -- A head's reading of its arguments as its `RootRead` says: the
    -- reading's own in the form, `headReads`' in head form.
    readsAt : RootRead -> List ArgumentRead -> List b -> List ArgumentRead
    readsAt RootInForm reads _ = reads
    readsAt RootInHead reads args = headReads reads args

    -- A constructor's reading as its `RootRead` says: the reading's own in
    -- the form; in head form, a numeral's as it is, its number
    -- (`successors`), and any other's arguments each as `headReads` says.
    constructorAt : RootRead -> ConstructorReading -> List b -> ConstructorReading
    constructorAt RootInForm r _ = r
    constructorAt RootInHead ReadsZero _ = ReadsZero
    constructorAt RootInHead ReadsSuccessor _ = ReadsSuccessor
    constructorAt RootInHead (ReadsArguments reads) args = ReadsArguments (headReads reads args)
    constructorAt RootInHead ReadsEveryArgument args = ReadsArguments (headReads [] args)

    -- A binder's scope is read with what the walk keeps of the scope it
    -- opens, made where the walk enters it, as the binder is read.
    formQuote rootRead {bound} at kept (NBind fc x bnd sc) = do
      Element scv _ <- scopeRun {c = ctx.reference} (defsOf ctx) (Fixed (frozenTable ctx)) sc
                         (toClosure defaultOpts env (Ref fc Bound (levelName at.level)))
      sc' <- formQuote rootRead (past x (multiplicity bnd) at) !(entered kept) scv
      bnd' <- binderIn at kept (reading.binderOf (multiplicity bnd)) bnd
      pure (BinderPart fc x bnd' sc')
    formQuote _ at kept v@(NDCon fc n tag ar [(_, MkNatClosure _ _)]) = WholePart <$> whole at v
    -- A constructor applied: a successor parsed with its predecessor
    -- (`successorOf`) starts a run of successors; any other, an unapplied
    -- successor among them, is read back as its reading reads it.
    formQuote rootRead at kept v@(NDCon fc n tag ar args) = case successorOf v of
      Just parsed => successors at kept [] parsed
      Nothing => AppliedPart . spineFrom (Ref fc (DataCon tag ar) n) <$>
                   constructorArgs at kept (constructorAt rootRead (reading.dataConstructorOf n) args) args
    formQuote rootRead at kept (NTCon fc n ar args)
        = AppliedPart . spineFrom (Ref fc (TyCon ar) n) <$> constructorArgs at kept (constructorAt rootRead (reading.typeConstructorOf n) args) args
    -- A global applied to fewer arguments than it takes (`UnderApplied`),
    -- in an index form: the function it is, eta-long (`etaLong`). A
    -- keying form reads the application as it stands: it keeps a stuck
    -- application's argument that names a run-time value as written,
    -- every value in it folded, and the expansion's scope would run the
    -- definition over it.
    formQuote rootRead at kept@(KeepsRead _ _ _ _) (NApp fc v@(NRef (StuckOn (UnderApplied _)) n) args) =
      formQuote rootRead at kept (etaLong fc (NApp fc v args))
    formQuote rootRead at kept (NApp fc (NRef rk n) args) = stuckApplied at kept fc (headRefQB at.qb fc (nameTypeOf rk) n) (readsAt rootRead (reading.functionOf n) args) args
    formQuote rootRead at kept (NApp fc (NLocal r idx p) args) = stuckApplied at kept fc (headLocalQB at.qb fc r p) (readsAt rootRead [] args) args
    formQuote rootRead at kept (NDelayed fc r arg) = DelayedPart fc r <$> formQuote rootRead at kept arg
    formQuote _ at kept v = WholePart <$> whole at v

-- A term's form under a reading's decisions (`formOf`), its root read as
-- its `RootRead` says: the type normaliser's evaluation of it
-- (`normalisedIn`'s) read back so, in head form taken to its head under
-- every binder, that head's arguments as written.
covering
formIn : RootRead -> {0 k : FormKind} -> (ctx : Frozen) -> (reading : FormReading k) ->
         {vars : Scope} -> (env : Env Term vars) -> (0 _ : Abstract env) ->
         (t : Term vars) -> Core (Form k vars)
formIn rootRead ctx reading env _ t
    = do Element v _ <- normalRun {c = ctx.reference} (defsOf ctx) (evaluationOf OfNormaliseTypes) (Fixed (frozenTable ctx)) env t
         formOf ctx reading rootRead env v

------------------------------------------------------------------------------
-- Full names
------------------------------------------------------------------------------

||| A name as `toFullNames` makes it full: a resolved name is the full name
||| of the definition at its entry, where there is one; any other name
||| stays. Over the frozen context it is a function, so the statement that
||| making names full only renames is this definition.
public export
fullNameIn : Frozen -> Name -> Name
fullNameIn ctx (Resolved i) = maybe (Resolved i) (\d => fullname d.global) (heldAt ctx i).fst
fullNameIn ctx n = n

||| An unknown's name as `toFullNames` makes it full: the full name of the
||| definition at its index, where there is one.
public export
metaNameIn : Frozen -> Name -> Int -> Name
metaNameIn ctx m i = maybe m (\d => fullname d.global) (heldAt ctx i).fst

mutual
  ||| A term with every name full, as `toFullNames` makes it: each name a
  ||| reference, an unknown or a universe holds renamed, nothing else
  ||| changed.
  public export
  fullNamesIn : Frozen -> Term vars -> Term vars
  fullNamesIn ctx (Local fc l idx p) = Local fc l idx p
  fullNamesIn ctx (Ref fc nt n) = Ref fc nt (fullNameIn ctx n)
  fullNamesIn ctx (Meta fc m i args) = Meta fc (metaNameIn ctx m i) i (fullNamesAllIn ctx args)
  fullNamesIn ctx (Bind fc x b sc) = Bind fc x (fullNamesBinderIn ctx b) (fullNamesIn ctx sc)
  fullNamesIn ctx (App fc f a) = App fc (fullNamesIn ctx f) (fullNamesIn ctx a)
  fullNamesIn ctx (As fc s n t) = As fc s (fullNamesIn ctx n) (fullNamesIn ctx t)
  fullNamesIn ctx (TDelayed fc r t) = TDelayed fc r (fullNamesIn ctx t)
  fullNamesIn ctx (TDelay fc d ty a) = TDelay fc d (fullNamesIn ctx ty) (fullNamesIn ctx a)
  fullNamesIn ctx (TForce fc r t) = TForce fc r (fullNamesIn ctx t)
  fullNamesIn ctx (PrimVal fc c) = PrimVal fc c
  fullNamesIn ctx (Erased fc Placeholder) = Erased fc Placeholder
  fullNamesIn ctx (Erased fc Impossible) = Erased fc Impossible
  fullNamesIn ctx (Erased fc (Dotted t)) = Erased fc (Dotted (fullNamesIn ctx t))
  fullNamesIn ctx (TType fc u) = TType fc (fullNameIn ctx u)

  public export
  fullNamesAllIn : Frozen -> List (Term vars) -> List (Term vars)
  fullNamesAllIn ctx [] = []
  fullNamesAllIn ctx (t :: ts) = fullNamesIn ctx t :: fullNamesAllIn ctx ts

  public export
  fullNamesBinderIn : Frozen -> Binder (Term vars) -> Binder (Term vars)
  fullNamesBinderIn ctx (Lam fc c p ty) = Lam fc c (fullNamesPiIn ctx p) (fullNamesIn ctx ty)
  fullNamesBinderIn ctx (Let fc c val ty) = Let fc c (fullNamesIn ctx val) (fullNamesIn ctx ty)
  fullNamesBinderIn ctx (Pi fc c p ty) = Pi fc c (fullNamesPiIn ctx p) (fullNamesIn ctx ty)
  fullNamesBinderIn ctx (PVar fc c p ty) = PVar fc c (fullNamesPiIn ctx p) (fullNamesIn ctx ty)
  fullNamesBinderIn ctx (PLet fc c val ty) = PLet fc c (fullNamesIn ctx val) (fullNamesIn ctx ty)
  fullNamesBinderIn ctx (PVTy fc c ty) = PVTy fc c (fullNamesIn ctx ty)

  public export
  fullNamesPiIn : Frozen -> PiInfo (Term vars) -> PiInfo (Term vars)
  fullNamesPiIn ctx Implicit = Implicit
  fullNamesPiIn ctx Explicit = Explicit
  fullNamesPiIn ctx AutoImplicit = AutoImplicit
  fullNamesPiIn ctx (DefImplicit t) = DefImplicit (fullNamesIn ctx t)

------------------------------------------------------------------------------
-- Entries are placed
------------------------------------------------------------------------------

||| A name a frozen context defines resolves to an entry at a non-negative
||| index, which is what a reader keying definitions by their entry's place
||| needs: every definition has one, which the read that found it decided
||| (`definedAt`).
export
0 definedPlaced : Defines ctx n d -> (i : Int ** (getNameID n (gamma (defsOf ctx)) = Just i, (i < 0) = False))
definedPlaced (AtEntry {i} (ResolvedAs found) placed _ _) = (i ** (found, placed))

||| The entry a name resolved to, where the context defines it, is at a
||| non-negative index: the definition is at the one entry the name
||| resolves to. A reader that holds the entry `definitionIn` found places
||| it with no second resolution.
export
0 resolvedPlaced : Resolves ctx n i -> Defines ctx n d -> (i < 0) = False
resolvedPlaced r (AtEntry r' placed _ _) = replace {p = \k => (k < 0) = False} (resolvesOnce r' r) placed

------------------------------------------------------------------------------
-- The operations
------------------------------------------------------------------------------

||| The context frozen once the program is read, from the definitions the
||| frontend's reading decoded (`read`), each by the entry Idris's lookup
||| gave it, with the definitions record the normalisers run on and the
||| reference they read their options through, made here once; and the
||| evidence that the map is `read`, so that a reader holding what it read
||| at an entry finds it there (`definitionIn`). Nothing is decoded here: the reading decoded what it read, and the
||| context decodes an entry nothing has read only where the evaluator
||| first unfolds it.
export
frozenFrom : {auto c : Ref Ctxt Defs} -> (read : IntMap Decoded) -> Core (Subset Frozen (\ctx => decodedOf ctx = read))
frozenFrom read
    = do defs <- get Ctxt
         ref <- newRef Ctxt defs
         let extent = cast (nextEntry (gamma defs))
         pure (Element (MkFrozen defs read extent (tabulate [<extent] (slotAt read)) ref) Refl)
  where
    -- The slot at a number: the entry it is, and what the map holds there.
    slotAt : (read : IntMap Decoded) -> Index [<n] -> Slot read
    slotAt read [<j] = let k = cast (finToNat j) in MkSlot k (IntMap.lookup k read) Refl (lowBits 64 (cast k)) Refl

||| The operations of Idris's compiler that a program over it runs and the
||| checker cannot follow, each named as this compiler names it: what such a
||| program is given, and runs, so that it stays total over them.
public export
record Host where
  constructor MkHost

  -- The evaluator: Idris's theory is not strongly normalizing, so a
  -- normal form need not exist, and a normaliser need not return; every
  -- caller first proves that each definition its term refers to ends.
  -- Each gives the normal form of a term open in an abstract environment
  -- (`Abstract`) in the frozen context, and runs on it alone, with the
  -- steps that reach it and the evidence that it is normal; a local of the
  -- environment stays itself, stuck.

  ||| `Core.Normalise`'s normaliser of a form (`normalise`,
  ||| `normaliseHoles`, every definition's, or a type's, `OfNormaliseTypes`),
  ||| run over the frozen context's definitions, with the run it took
  ||| (`Normalised`).
  normalised : (form : NormalForm) -> (ctx : Frozen) -> {vars : Scope} -> (env : Env Term vars) -> (0 _ : Abstract env) ->
               (t : Term vars) -> Core (Normalised form ctx env t)
  ||| What heads a type's normal form (`OfNormaliseTypes`, `HeadForm`): the
  ||| value of that normaliser's evaluation, read at its head and never
  ||| quoted.
  headOfType : (ctx : Frozen) -> {vars : Scope} -> (env : Env Term vars) -> (0 _ : Abstract env) ->
               (t : Term vars) -> Core HeadForm
  ||| A term's form under a reading's decisions (`formIn`, `FormReading`):
  ||| the type normaliser's evaluation of it read back as the decisions
  ||| say, so no part a form leaves unread is ever evaluated, as the one
  ||| tree the walk builds (`Form`). The frontend reads an index (its index
  ||| form) and a type as a type (its keying form's term) so, each by the
  ||| decisions it states.
  form : {0 k : FormKind} -> (ctx : Frozen) -> (reading : FormReading k) ->
         {vars : Scope} -> (env : Env Term vars) -> (0 _ : Abstract env) ->
         (t : Term vars) -> Core (Form k vars)
  ||| The same in head form (`formIn` at `RootInHead`): the term's value
  ||| taken to its head, under every binder, that head's arguments as
  ||| written, so two spellings of one head are one form and nothing past it
  ||| is evaluated.
  headForm : {0 k : FormKind} -> (ctx : Frozen) -> (reading : FormReading k) ->
             {vars : Scope} -> (env : Env Term vars) -> (0 _ : Abstract env) ->
             (t : Term vars) -> Core (Form k vars)
  ||| `Core.Normalise.Eval.computesTypeOf`: whether a definition's type, past
  ||| its arguments, computes a type, through the aliases it is written with,
  ||| which a type's normalisation asks of a definition it meets; read where
  ||| the reading reads the definition (`Decoded.typeComputes`).
  typeComputesOf : {auto c : Ref Ctxt Defs} -> GlobalDef -> Core TypeComputing
  ||| `Core.Normalise.Eval.implementationOf`: whether a definition is an
  ||| implementation, which a type's normalisation keeps folded; read where
  ||| the reading reads the definition (`Decoded.anImplementation`).
  anImplementationOf : {auto c : Ref Ctxt Defs} -> GlobalDef -> Core Implementing
  ||| `Core.Coverage.fitting`: what a constructor's type says of building a
  ||| value of a type open in an abstract environment: it cannot
  ||| (`Conflicts`), its return type and the type headed by two
  ||| constructors no value shares, or its return type putting at one of
  ||| its arguments two parts the type holds apart; or it may (`Fits`).
  ||| Coverage's one answer, so every reader of whether a constructor can
  ||| build a value of a type reads it.
  constructorFit : (ctx : Frozen) -> {vars : Scope} -> (env : Env Term vars) -> (0 _ : Abstract env) ->
                   (t : Term vars) -> (con : Name) -> Core (Fit vars)

  -- Termination.

  ||| `Core.Termination.checkTerminating`.
  checkTerminating : {auto c : Ref Ctxt Defs} -> FC -> Name -> Core Terminating
  ||| `Core.Termination.checkPositive`.
  checkPositive : {auto c : Ref Ctxt Defs} -> FC -> Name -> Core Terminating

  -- The driver.

  ||| `Idris.ModTree.buildMain`: the elaborator, on a main file and what it
  ||| imports, from a fresh context and fresh elaboration states; the
  ||| errors it reports, or the main module as it reloads it. The main
  ||| module is the one the file's path names, which the caller names once
  ||| and gives with the path.
  buildMain : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
              {auto o : Ref ROpts REPLOpts} -> ModuleIdent -> String -> Core Built
  ||| `Idris.Package.processPackage`: the elaborator, on a package, for one
  ||| package command on one package file.
  processPackage : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                   {auto o : Ref ROpts REPLOpts} -> PkgCommand -> String -> Core ()

  -- The error printer, Idris's one renderer of an error (`Idris.Error.perror`).

  ||| `Idris.REPL.Common.emitError`: the evaluator again, since an error is
  ||| printed with the holes of its terms normalised (`normaliseHoles`).
  emitError : {auto c : Ref Ctxt Defs} -> {auto o : Ref ROpts REPLOpts} ->
              {auto s : Ref Syn SyntaxInfo} -> Error -> Core ()
  ||| `Idris.Error.errorText`: the error's text, as a `failing` block matches
  ||| it, which the frontend writes as the message of Idris's own error.
  errorText : {auto c : Ref Ctxt Defs} -> {auto o : Ref ROpts REPLOpts} ->
              {auto s : Ref Syn SyntaxInfo} -> Error -> Core String

||| Idris's compiler, as a program over it runs it where the checker cannot
||| follow it: covering, as its operations are, and handed to the program by
||| its driver, the one place the program is covering.
export covering
host : Host
host = MkHost
  { normalised = normalisedIn
  , headOfType = headOfTypeIn
  , form = formIn RootInForm
  , headForm = formIn RootInHead
  , typeComputesOf = \def => computesTypeOf !(get Ctxt) def
  , anImplementationOf = \def => implementationOf !(get Ctxt) def
  , constructorFit = constructorFitIn
  , checkTerminating
  , checkPositive
  , buildMain
  , processPackage
  , emitError
  , errorText
  }
