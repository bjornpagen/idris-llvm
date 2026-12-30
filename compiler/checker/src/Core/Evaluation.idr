-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| What one evaluation does: three choices, each a type, read by the
||| evaluator where it decides, plus a packed 7-bit mode key for `VGlue`.
module Core.Evaluation

%default total
%prefix_record_projections off

||| Which definitions an evaluation unfolds by name or as a hole's
||| solution. Positivity keeps assertions. Inspecting a representation
||| index must leave computations without a termination verdict stuck.
public export
data Unfolding = ByVisibility | Unrestricted | KeepsAssertions | TotalDefinitions

||| Whether an evaluation runs every definition it unfolds (computing every
||| primitive, or only those every backend computes alike), or only those its
||| inlining and hole solving admit.
public export
data Running
  = RunsAllPrimitives
  | RunsSharedPrimitives
  | RunsSharingLets
  | InlinesForTotalityEveryHole
  | InlinesForTotalityRelevantHoles
  | ReducesOnlyEveryHole
  | ReducesOnlyRelevantHoles

||| Whether an evaluation runs every definition it unfolds (and unfolds local
||| `let` bindings).
public export
runsAll : Running -> Bool
runsAll RunsAllPrimitives = True
runsAll RunsSharedPrimitives = True
runsAll RunsSharingLets = True
runsAll _ = False

||| What an evaluation does with a `let` it meets (`Run.letHandling`).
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

||| How a delay's parts are run, which a quote runs as holes only.
public export
delayedRunning : Running -> Running
delayedRunning InlinesForTotalityEveryHole = InlinesForTotalityEveryHole
delayedRunning InlinesForTotalityRelevantHoles = InlinesForTotalityEveryHole
delayedRunning _ = ReducesOnlyEveryHole

unfoldingBits : Unfolding -> Int
unfoldingBits ByVisibility = 0
unfoldingBits Unrestricted = 1
unfoldingBits KeepsAssertions = 2
unfoldingBits TotalDefinitions = 3

runningBits : Running -> Int
runningBits RunsAllPrimitives = 0
runningBits RunsSharedPrimitives = 1
runningBits RunsSharingLets = 2
runningBits InlinesForTotalityEveryHole = 3
runningBits InlinesForTotalityRelevantHoles = 4
runningBits ReducesOnlyEveryHole = 5
runningBits ReducesOnlyRelevantHoles = 6

asBits : AsPatterns -> Int
asBits RemovesAs = 0
asBits KeepsAs = 1

||| Packed 7-bit mode key (`0 .. 127`) guarding `VGlue` `GlueCache.Forced`
||| entries so cached WHNFs never leak across distinct `Evaluation` or
||| `LookupScope` (`reducingOnly = True` for `ReturnsReducing`) queries.
public export %inline
evalKey : Evaluation -> (reducingOnly : Bool) -> Int
evalKey ev red
    = unfoldingBits ev.unfolding
    + (runningBits ev.running * 4)
    + (asBits ev.asPatterns * 32)
    + (if red then 64 else 0)
