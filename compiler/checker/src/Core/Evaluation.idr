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
||| visibility shows; or every one. The positivity check trusts what
||| `assert_total` is given, so it unfolds what is visible but keeps that.
public export
data Unfolding = ByVisibility | ForTypes | Unrestricted | KeepsAssertions

||| Whether an evaluation runs every definition it unfolds (computing every
||| primitive, or only those every backend computes alike), or only those its
||| inlining and hole solving admit. Running only some, it unfolds no local's
||| `let` and computes no primitive but `believe_me`. The totality check runs
||| one over a definition's right-hand side, a term the program runs, to find
||| the calls in it: a primitive's value is no call, and computed there it
||| would be the host's that runs the checker, not the runtime's (Chez's
||| `ash` shifts by any count, and one of 2^62 places exhausts its memory).
|||
||| `RunsSharingLets` runs as `RunsAllPrimitives` and shares each `let`.
|||
||| Flattened into a pure enum so `Evaluation` is an unmanaged
||| inline product with zero heap allocation and zero RC traffic.
public export
data Running
  = RunsAllPrimitives
  | RunsSharedPrimitives
  | RunsSharingLets
  | InlinesForTotalityEveryHole
  | InlinesForTotalityRelevantHoles
  | ReducesOnlyEveryHole
  | ReducesOnlyRelevantHoles
  | ReducesTypesEveryHole
  | ReducesTypesRelevantHoles

||| Whether an evaluation runs every definition it unfolds (and unfolds local
||| `let` bindings).
public export
runsAll : Running -> Bool
runsAll RunsAllPrimitives = True
runsAll RunsSharedPrimitives = True
runsAll RunsSharingLets = True
runsAll _ = False

||| What an evaluation does with a `let` it meets (`Run.letHandling`): puts
||| its value in, at every use of its variable, running every definition;
||| keeps it, its variable standing for itself, only reducing; or, inlining
||| for the totality check or reading a type back, shares it: its variable
||| is its value wherever it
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
delayedRunning RunsAllPrimitives = ReducesOnlyEveryHole
delayedRunning RunsSharedPrimitives = ReducesOnlyEveryHole
delayedRunning RunsSharingLets = ReducesOnlyEveryHole
delayedRunning InlinesForTotalityEveryHole = InlinesForTotalityEveryHole
delayedRunning InlinesForTotalityRelevantHoles = InlinesForTotalityEveryHole
delayedRunning ReducesOnlyEveryHole = ReducesOnlyEveryHole
delayedRunning ReducesOnlyRelevantHoles = ReducesOnlyEveryHole
delayedRunning ReducesTypesEveryHole = ReducesTypesEveryHole
delayedRunning ReducesTypesRelevantHoles = ReducesTypesEveryHole

||| How a part read as written runs (`Idris.Host`'s written reads): as a
||| delay's parts do (`delayedRunning`), and, where the evaluation runs
||| every definition, every one whose type computes a type beside, so a
||| type read as written is the type its normalisation names (`List Addr`
||| where `Addr = Nat` as `List Nat`) and every value in it stays as
||| written.
public export
writtenRunning : Running -> Running
writtenRunning RunsAllPrimitives = ReducesTypesEveryHole
writtenRunning RunsSharedPrimitives = ReducesTypesEveryHole
writtenRunning RunsSharingLets = ReducesTypesEveryHole
writtenRunning r = delayedRunning r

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
evaluationOf OfNormalise = MkEvaluation ByVisibility RunsAllPrimitives RemovesAs
evaluationOf OfNormaliseTypes = MkEvaluation ForTypes RunsAllPrimitives RemovesAs
evaluationOf OfNormaliseHoles = MkEvaluation ByVisibility ReducesOnlyEveryHole KeepsAs
evaluationOf OfNormaliseAll = MkEvaluation Unrestricted RunsAllPrimitives RemovesAs
