<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# [Idris] A partial application's arguments are evaluated at every call of the closure

At Idris 2 main 89ba32eb (third_party/Idris2's gitlink) with this
repository's patches 96 and 104 to 128, and on upstream main as of
2026-10-31 (*read*: `src/Compiler/CompileExpr.idr`'s `etaExpand` and
`expandToArity` unchanged), an under-applied call compiles to a closure
that evaluates the call's arguments every time it is called, and never if
it is not called. Idris evaluates eagerly: an argument is evaluated once,
where the application is made, before the call. `Partial.idr`, built and
run by the toolchain's stock Idris on Chez 10.4.1 (`idris2 --exec main`,
*measured*, 2026-10-31), prints

    evaluated: add's argument
    evaluated: add's argument
    evaluated: add's argument
    [3, 4, 5]
    evaluated: MkPair's argument
    evaluated: MkPair's argument
    evaluated: MkPair's argument
    [(2, 1), (2, 2), (2, 3)]

where eager evaluation prints each `evaluated:` line once
(`Partial.out`). The cost grows with the number of calls: this
repository's frontend maps `natureFrom facts (ranksRead r facts) called`
over every definition a program reads (`TypeConstructors.readWhole`), so
`ranksRead`, which walks every definition, ran once per definition: on
the frontend's own sources (about 25,000 definitions) the reading did not
end (a profile window of 90 s of CPU in it: `rankSource` called 8.6
million times, all from `ranksRead`).

It is a correctness bug, not only a cost. An argument that crashes or
does not terminate must do so where the partial application is made; the
closure instead crashes or loops at its first call, or never, when nothing
calls it. An argument with an effect performed through `unsafePerformIO`
(here `trace`) performs it once per call instead of once.

## Cause

`toCExp` compiles an application through `expandToArity`, which, for a
call given fewer arguments than its definition's arity, saturates it with
lambdas: `etaExpand` weakens the whole application, its argument
expressions included, into the innermost lambda's body (*read*,
`src/Compiler/CompileExpr.idr`). An argument is then an expression under a
lambda, evaluated when the lambda is applied. The Chez backend compiles
`readWhole`'s application as

    (lambda (eta-0) (natureFrom e-5 (ranksRead arg-1 e-5) arg-0 eta-0))

The same expansion serves constructors (`CCon`) and external primitives
(`CExtPrim`) given too few arguments.

## Patch

`idris.patch`, against 89ba32eb with 96 and 104 to 128 (it touches only
`src/Compiler/CompileExpr.idr`, which none of them touches): an
under-applied call, constructor or external primitive is saturated with
lambdas only after each argument it was given that is not a variable, a
name, a constant or an erased value is bound once, in order, by a `let`
the inliner never inlines (`NotInline`, as 127 binds a shared value), and
the lambdas apply the call to those variables. Each argument is then
evaluated once, where the partial application is made, as eager
evaluation evaluates it: a crashing or divergent argument crashes or
diverges there, and the closure holds the value. An argument that is a
variable, a name or a constant is held as written: evaluating it again
evaluates nothing. `applyNewType` and `eraseConArgs`, which read the
expansion's lambdas, read through the lets.

## Testing

`tests/upstream-idris-eta-expansion-repeats-arguments` builds and runs
`Partial.idr` with the stock Idris and requires its output to be
`Partial.out`: each argument evaluated once, before the closure is mapped.

Upstream's own tests in the groups that compile and run programs, run as
upstream's runner runs them by the stock Idris built with every other
patch and by the one built with this patch as well (*measured*,
2026-11-01; the runner's racket instance skipped, racket not being
installed):
- allschemes, base, prelude, codegen and typedd-book: 91 of 91 pass on
  both builds.
- chez: 57 of 61 pass without the patch and 56 of 61 with it. Four fail
  on both builds, alike: `chez/chez010`, `chez/chez013` and
  `chez/chez022` build a C library from the source tree's `config.mk`,
  which the runner's copy of the tests lacks (as 96's README reports),
  and `chez/case001`'s expected Scheme re-evaluates a shared scrutinee
  that 127 binds once (`share-3`, `share-4`).
- The one the patch changes is `chez/futures001`, whose expected output
  holds only through the delay this patch removes. contrib's
  `performFutureIO` is `primIO . prim__io_pure . map unsafePerformIO`,
  and `map` on a `Future` forks a thread at once. Without the patch the
  eta expansion puts `map unsafePerformIO` under the lambda that takes
  the world, so a `forkIO` action that is never run forks nothing; with
  it, `map unsafePerformIO` is evaluated where `performFutureIO` is
  applied, as eager evaluation evaluates it, so making the action
  `nonbind` (bound by a `let`, never run) forks the thread that prints
  `This shouldn't print`. That output is the language's meaning under
  eager evaluation; none of this repository's Idris uses
  `System.Future`.

## When it goes

When the Idris pin carries an upstream change that evaluates a partial
application's arguments once (the check then passes without the patch).
Until then the bootstrap applies the patch.

## Upstreaming plan

Nothing is sent: Idris takes no contribution written with generative AI
or a coding agent (upstream/README.md, **Idris**). Whether Bjorn reports
it, in their own words, is their call: the report is this file's first two
sections with `Partial.idr`. The patch is kept as this submission and goes
when the pin moves past an upstream change that makes it unneeded.
