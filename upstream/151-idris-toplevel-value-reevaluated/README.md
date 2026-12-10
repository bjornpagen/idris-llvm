<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# [Idris] A top-level value that can reach a crash is evaluated again at every use

At Idris 2 main 708075dc52 (third_party/Idris2's gitlink) with this
repository's patches 96 and 104 to 136, and on upstream main as of
2026-11-05 (*read*: `src/Compiler/Opts/ToplevelConstants.idr`'s
`checkCrash` and `sortDefs`, and `src/Compiler/Scheme/Common.idr`'s
`schDef`, unchanged), the Chez backend compiles a top-level definition of
no arguments as a constant, evaluated once where it is defined, only when
nothing it refers to, through any chain of references, has a body that is
a crash; every other it compiles as a procedure of no arguments, which each
use calls, so the value is evaluated again at every use. Idris evaluates
eagerly: a top-level value is evaluated once. `Value.idr`, built and run by
the toolchain's stock Idris on Chez 10.4.1 (`idris2 --exec main`,
*measured*, 2026-11-05), prints

    evaluated: doubled
    13
    evaluated: doubled
    14
    evaluated: doubled
    15

where eager evaluation prints `evaluated: doubled` once (`Value.out`).

Prelude's `void` has such a body, and `absurd`, and every function that
answers an impossible case with either, refers to it. mlir-array's `!!`
answers its `Empty` case with `void`, so in a program that reads arrays
nearly every top-level value is a procedure evaluated at each use. The
cost is the value's whole construction at each use: this repository's
type checker's grammars are top-level values (each a closed grammar,
made once), and each grammar reaches a token read; each rule named during
a parse built its grammar's whole graph again, and the parser read about
3 ms of CPU per token (ParseBench over the frontend's sources, *measured*,
2026-11-05) where the same program with its values kept reads about 3 us
per token (the program's generated Scheme with each such definition
rewritten by hand into the form this patch emits, *measured*).

It is a correctness bug, not only a cost: an effect a top-level value
performs through `unsafePerformIO` (here `trace`) is performed at every
use instead of once.

## Cause

`sortDefs` makes a definition of no arguments a constant when it is in no
recursive group and `checkCrash` has not marked it: `checkCrash` marks an
error definition, a definition whose body is a crash, and every
definition that refers to a marked one, the references taken from the
whole body, under lambdas too (`getCalls`, `calls`). The marking is sound
for a constant, which Chez evaluates where it is defined, at load: a value
that could crash there would crash a program that never uses it. But
`schDef` compiles every unmarked-constant alternative as
`(define N (lambda () B))`, and each use as `(N)`, which evaluates `B`
again (*read*, `src/Compiler/Scheme/Common.idr`).

## Patch

`idris.patch`, against 708075dc52 with 96 and 104 to 136 (it touches only
`src/Compiler/Scheme/Common.idr`, which none of them touches): a
definition of no arguments that is no constant (one that can reach a
crash, or one that refers to itself) is compiled as a promise,
`(define N (let ((toplevel-value (delay B))) (lambda () (force toplevel-value))))`,
and its uses still call it, `(N)`. The value is evaluated where it is
first used and kept, as Idris already compiles a top-level `Lazy`
definition (the clause before it). A value that crashes crashes where it
is first demanded, never at load, and again at a later use (a promise
whose computation raised stays unforced); a value that refers to itself
under a lambda is built once and reads itself through its procedure, as
before; one that demands itself while it is being evaluated loops, as
before. The Gambit and Racket backends share `schDef`; `delay` and `force`
are standard Scheme.

## Testing

`tests/upstream-idris-toplevel-value-reevaluated` builds and runs
`Value.idr` with the stock Idris and requires its output to be
`Value.out`: the value evaluated once, however many times it is read.

The form the patch emits was checked by hand before the toolchain was
rebuilt with it: the type checker's parser benchmark's generated Scheme,
each `(define N (lambda () B))` rewritten into the promise form above and
compiled by the pinned Chez, parses the benchmark's corpus (the
frontend's sources, 106 files, 1,817,661 tokens over three rounds) with no
failure in 6.1 s of parse CPU, 3 us per token, where the unrewritten
program reads 3 ms per token (*measured*, 2026-11-05, one core of a loaded
machine); `Value.idr`'s generated Scheme rewritten so prints `Value.out`.

Upstream's own tests in the groups that compile and run programs run in
the toolchain job that builds the stock Idris with this patch.

## When it goes

When the Idris pin evaluates a top-level value once (the check then passes
without the patch). Until then the bootstrap applies the patch.

## Upstreaming plan

Nothing is sent: Idris takes no contribution written with generative AI
or a coding agent (upstream/README.md, **Idris**). Whether Bjorn reports
it, in their own words, is their call: the report is this file's first two
sections with `Value.idr`. The patch is kept as this submission and goes
when the pin moves past an upstream change that makes it unneeded.
