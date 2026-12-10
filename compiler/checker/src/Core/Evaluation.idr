-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| What one evaluation does: three choices, each a type, read by the
||| evaluator where it decides and by the statement of what each normaliser
||| reduces (`Idris.Host`), so that a step states the choice it needs and a
||| normal form the steps it has none of.
module Core.Evaluation

%default total
%prefix_record_projections off

||| Which definitions an evaluation unfolds by name or as a hole's
||| solution: those the program's visibility lets it see; for a type, over
||| the whole program's definitions (a fixed table), every one whose type
||| is a type and every one whose body every module sees or that Idris
||| proved ends, whichever module is main, an implementation kept folded
||| but where a match takes it apart, and over the live context what its
||| visibility shows; or every one.
public export
data Unfolding = ByVisibility | ForTypes | Unrestricted

||| Which definitions an evaluation that only reduces runs beside those
||| that always reduce: no other; or, over a fixed table, which decided it
||| of each definition it holds (`Decoded.typeComputes`), every one whose
||| type computes a type, so a type it reads names what a type's
||| normalisation names and every value stays folded.
public export
data Reducing = NothingBeside | TypesBeside

||| Which definitions an evaluation that does not run every one runs beside
||| those that always reduce: those marked to be inlined for the totality
||| check, or, only reducing, what its reducing admits (`Reducing`).
public export
data Inlining = InlinesForTotality | ReducesOnly Reducing

||| Which holes' solutions an evaluation that does not run every definition
||| unfolds: every hole's, or only those of holes at a relevant quantity.
public export
data HoleSolving = SolvesEveryHole | SolvesRelevantHoles

||| Which primitives an evaluation that runs every definition computes:
||| every one, or only those every backend computes alike, so that a
||| literal's conversion means the same on every backend.
public export
data Primitives = AllPrimitives | SharedPrimitives

||| Whether an evaluation runs every definition it unfolds, computing the
||| primitives its choice names, or only those its inlining and its holes
||| admit. Running only some, it unfolds no local's `let` and computes no
||| primitive but `believe_me`. The totality check runs one over a
||| definition's right-hand side, a term the program runs, to find the
||| calls in it: a primitive's value is no call, and computed there it
||| would be the host's that runs the checker, not the runtime's (Chez's
||| `ash` shifts by any count, and one of 2^62 places exhausts its memory).
public export
data Running = RunsAll Primitives | RunsSome Inlining HoleSolving

||| What an evaluation does with a `let` it meets (`Run.letHandling`): puts
||| its value in, at every use of its variable, running every definition;
||| keeps it, its variable standing for itself, only reducing; or, inlining
||| for the totality check, shares it: its variable is its value wherever it
||| is evaluated, so every reduction is the value's, and the `let` is kept
||| for a read back, which reads the variable. Put in there, its value was
||| read back at every use, and a chain of lets each used twice by the next
||| read back as a term doubling with each.
public export
data LetHandling = PutsIn | Keeps | Shares

||| Whether an evaluation removes an as pattern or keeps it.
public export
data AsPatterns = RemovesAs | KeepsAs

||| What one evaluation does.
public export
record Evaluation where
  constructor MkEvaluation
  unfolding : Unfolding
  running : Running
  asPatterns : AsPatterns

||| How a delay's parts are run, which a quote runs as holes only: every
||| hole's solution, and beside those only what the evaluation's inlining
||| admits.
public export
delayedRunning : Running -> Running
delayedRunning (RunsAll _) = RunsSome (ReducesOnly NothingBeside) SolvesEveryHole
delayedRunning (RunsSome i _) = RunsSome i SolvesEveryHole

||| How a part read as written runs (`Idris.Host`'s written reads): as a
||| delay's parts do (`delayedRunning`), and, where the evaluation runs
||| every definition, every one whose type computes a type beside, so a
||| type read as written is the type its normalisation names (`List Addr`
||| where `Addr = Nat` as `List Nat`) and every value in it stays as
||| written.
public export
writtenRunning : Running -> Running
writtenRunning (RunsAll _) = RunsSome (ReducesOnly TypesBeside) SolvesEveryHole
writtenRunning (RunsSome i h) = delayedRunning (RunsSome i h)

||| The four normalisers, by what each one's result is a normal form of.
||| None is a head normal form: each quotes under every binder and
||| argument, and under a delay runs only holes.
public export
data NormalForm
  = ||| `normalise`: every reduction the program's visibility allows.
    OfNormalise
  | ||| A type's normal form over the whole program's definitions: every
    ||| definition whose type is a type, and every one exported with its
    ||| body or proved to end, an implementation kept folded but where a
    ||| match takes it apart.
    OfNormaliseTypes
  | ||| `normaliseHoles`: holes' solutions and definitions that always
    ||| reduce, lambdas applied, a `let` and an as pattern kept.
    OfNormaliseHoles
  | ||| Every definition, whatever its visibility.
    OfNormaliseAll

||| The evaluation a normaliser runs: the evaluator runs these values, and
||| what a normaliser is stated to reduce is stated of them.
public export
evaluationOf : NormalForm -> Evaluation
evaluationOf OfNormalise = MkEvaluation ByVisibility (RunsAll AllPrimitives) RemovesAs
evaluationOf OfNormaliseTypes = MkEvaluation ForTypes (RunsAll AllPrimitives) RemovesAs
evaluationOf OfNormaliseHoles = MkEvaluation ByVisibility (RunsSome (ReducesOnly NothingBeside) SolvesEveryHole) KeepsAs
evaluationOf OfNormaliseAll = MkEvaluation Unrestricted (RunsAll AllPrimitives) RemovesAs
