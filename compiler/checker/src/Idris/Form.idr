-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| A value's form (`Host.formOf`): the one tree the host's walk builds of
||| a value read back under a reading's decisions, node for node, in either
||| kind of form a reading makes (`FormKind`): a keying form, whose term the
||| frontend keys a type by (`formTerm`), and an index form, which numbers
||| each function the evaluator left stuck as one leaf and which the
||| frontend reads as an index. It is a family of its own indexed by the
||| scope its nodes stand in, never a type a program chooses applied to a
||| scope, so a walk under binders holds values whose types differ only in
||| that index, as the normaliser's read-back holds terms.
module Idris.Form

import Core.Core
import Core.TT
import Core.TT.Var

import Data.IORef

%default total

||| The kinds of form a reading makes: a keying form (`Keying`), which reads
||| a function the evaluator left stuck as its head applied to its
||| arguments as read, and an index form (`Indexing`), which holds each one
||| as a stuck application of its own (`StuckPart`), its arguments also as
||| written, numbered and given a leaf.
public export
data FormKind = Keying | Indexing

||| Whether a stuck application holds the frontend's cut anywhere in it
||| (`HoldsTheCut`): itself, or a part of it, a binder's or a suspension's
||| among them. A reading reads such an application as the cut reads: as
||| none where it reads the cut as no term, so no symbol it makes is one a
||| cut shares.
public export
data CutWithin = HoldsTheCut | HoldsNoCut

||| A stuck application as one symbol: the number its symbol has among the
||| frontend's stuck symbols (`number`); the locals of its scope it names,
||| each once, in the order it first names them, which its symbol is
||| applied to in that order (`frees`); and whether it holds the cut
||| (`cutHeld`).
public export
record StuckLeaf (vars : Scope) where
  constructor MkStuckLeaf
  number : Nat
  frees : List (Var vars)
  cutHeld : CutWithin

-- What a cell holds: its computation still to run, or what it gave.
data Need : Type -> Type where
  Pending : Core a -> Need a
  Given : a -> Need a

||| A value computed where it is first demanded, at most once: a cell
||| holding its computation until its first demand (`demandCell`) runs it
||| and keeps what it gave, so every later demand reads that. The
||| computation numbers what it makes as it first makes it, so when it runs
||| does not change what it gives.
export
data Cell : Type -> Type where
  MkCell : IORef (Need a) -> Cell a

||| A cell for a computation, run where it is first demanded.
export
cellOf : Core a -> Core (Cell a)
cellOf act = MkCell <$> coreLift (newIORef (Pending act))

||| A cell's value: what its computation gave, run now if this is the first
||| demand.
export
demandCell : Cell a -> Core a
demandCell (MkCell ref) = case !(coreLift (readIORef ref)) of
  Given x => pure x
  Pending act => do
    x <- act
    coreLift (writeIORef ref (Given x))
    pure x

mutual
  ||| A value's form: a part read back whole, a variable, a constant, a
  ||| closed natural held as its count, a universe or the placeholder
  ||| (`WholePart`); a head applied, read part by part (`AppliedPart`): a
  ||| constructor of data or of a type, or, in a keying form, a function the
  ||| evaluator left stuck; a binder over its scope (`BinderPart`); a
  ||| suspension's type (`DelayedPart`); and, in an index form, a function
  ||| the evaluator left stuck, applied (`StuckPart`), which one scope holds
  ||| once however often its terms name it. It is no term, so no
  ||| substitution puts one in for a variable, where its placeholders would
  ||| be read as Idris's own.
  public export
  data Form : FormKind -> Scope -> Type where
    WholePart : Term vars -> Form k vars
    AppliedPart : Spine k vars -> Form k vars
    BinderPart : FC -> (x : Name) -> Binder (Form k vars) -> Form k (x :: vars) -> Form k vars
    DelayedPart : FC -> LazyReason -> Form k vars -> Form k vars
    StuckPart : StuckApplication vars -> Form Indexing vars

  ||| A head applied to its arguments in form, one at a time, as a term's
  ||| spine is, so the part of an argument a path reaches, and an
  ||| application of the head to the arguments before one, is a part of it.
  public export
  data Spine : FormKind -> Scope -> Type where
    AtHead : Term vars -> Spine k vars
    AppliedTo : FC -> Spine k vars -> Form k vars -> Spine k vars

  ||| A function the evaluator left stuck, applied, as an index form holds
  ||| it: its head, a global or a local, applied to its arguments in form
  ||| (`spine`); its arguments as terms, each as small as the program text
  ||| that makes it, as written where the walk met a term not yet run and
  ||| its form's term (`formTerm`) where it met a value (`written`); its
  ||| number among the stuck applications its walk met, one number for all
  ||| the places its scope names it (`met`); and its leaf, the one symbol it
  ||| is wherever it stands, made where a reader first demands it (`leaf`).
  public export
  record StuckApplication (vars : Scope) where
    constructor MkStuckApplication
    spine : Spine Indexing vars
    written : List (FC, Term vars)
    met : Nat
    leaf : Cell (StuckLeaf vars)

||| The head of a spine.
export
headOfSpine : Spine k vars -> Term vars
headOfSpine (AtHead h) = h
headOfSpine (AppliedTo _ sp _) = headOfSpine sp

||| How many arguments a spine applies its head to.
export
spineArity : Spine k vars -> Nat
spineArity (AppliedTo _ sp _) = S (spineArity sp)
spineArity (AtHead _) = 0

||| A spine's arguments, the first first.
export
argumentsOfSpine : Spine k vars -> List (Form k vars)
argumentsOfSpine sp = go sp []
  where
    go : Spine k vars -> List (Form k vars) -> List (Form k vars)
    go (AtHead _) acc = acc
    go (AppliedTo _ s a) acc = go s (a :: acc)

||| A head applied to its arguments in form, as a spine.
export
spineFrom : Term vars -> List (FC, Form k vars) -> Spine k vars
spineFrom h = foldl (\sp, (afc, a) => AppliedTo afc sp a) (AtHead h)

mutual
  ||| A form as a term: each node its own term, a stuck application as
  ||| written (`StuckApplication.written`), so nothing below one is read and
  ||| the term is as large as the form's nodes outside its stuck
  ||| applications however those share. A keying form holds none, so its
  ||| term is the term its walk read back: the keying form. Its
  ||| placeholders stay, so an index form's term is never put in for a
  ||| variable either.
  export
  formTerm : Form k vars -> Term vars
  formTerm (WholePart t) = t
  formTerm (AppliedPart sp) = spineTerm sp
  formTerm (BinderPart fc x b sc) = Bind fc x (binderTerm b) (formTerm sc)
  formTerm (DelayedPart fc r t) = TDelayed fc r (formTerm t)
  formTerm (StuckPart st) = applyStackWithFC (headOfSpine st.spine) st.written

  ||| A spine as the term of its head applied to its arguments' terms.
  spineTerm : Spine k vars -> Term vars
  spineTerm (AtHead h) = h
  spineTerm (AppliedTo fc sp a) = App fc (spineTerm sp) (formTerm a)

  binderTerm : Binder (Form k vars) -> Binder (Term vars)
  binderTerm (Lam fc r p ty) = Lam fc r (piTerm p) (formTerm ty)
  binderTerm (Let fc r v ty) = Let fc r (formTerm v) (formTerm ty)
  binderTerm (Pi fc r p ty) = Pi fc r (piTerm p) (formTerm ty)
  binderTerm (PVar fc r p ty) = PVar fc r (piTerm p) (formTerm ty)
  binderTerm (PLet fc r v ty) = PLet fc r (formTerm v) (formTerm ty)
  binderTerm (PVTy fc r ty) = PVTy fc r (formTerm ty)

  piTerm : PiInfo (Form k vars) -> PiInfo (Term vars)
  piTerm Implicit = Implicit
  piTerm Explicit = Explicit
  piTerm AutoImplicit = AutoImplicit
  piTerm (DefImplicit t) = DefImplicit (formTerm t)
