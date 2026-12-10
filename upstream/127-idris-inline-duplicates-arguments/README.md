<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# [Idris] The inliner copies an argument to every use, so a nested implementation grows geometrically

At Idris 2 main 89ba32eb (third_party/Idris2's gitlink) with this
repository's patches 96 and 104 to 120, and on upstream main as of
2026-10-29 (*read*: `src/Compiler/Inline.idr` unchanged since 2025-11-25),
compiling a use of an interface at a type that nests an implementation in
another costs time and memory geometric in the depth. `compare` at
`Maybe (Maybe ... Bool)`, base only, `--check` (*measured*, the
toolchain's stock Idris on Chez 10.4.1, an 8-core Apple M2 Max virtual
machine shared with other jobs, 2026-10-29):

| depth | wall | max RSS | `cmp`'s compiled size (`:di`) |
| --- | --- | --- | --- |
| 2 | 0.8 s | 217 MB | 6,241 bytes |
| 3 | 0.9 s | 217 MB | 43,743 |
| 4 | 1.7 s | 217 MB | 307,593 |
| 5 | 5.8 s | 337 MB | |
| 6 | 16.6 to 34 s | 977 MB | |

`Either.idr`, the shape that showed it (an `Either` nested five deep
holding pairs), passes 7 GiB of footprint in about 20 seconds. It first
showed as this repository's `Proof/Forms.idr`, whose `Ord` instance
compared through such a sum (`compiler/src/IdrisMLIR/Proof/Forms.idr`
orders by numbers now, a better representation in its own right).

## Cause

Not the interface search: `%logging "auto" 5` shows depth + 1 searches,
and `--timing` puts the whole cost in "Compile defs", the inliner
(*measured*). An implementation is `%inline`
(`src/Idris/Elab/Implementation.idr:174`), and `Compiler.Inline.tryApply`
binds each argument to the body's parameter by substitution
(`takeFromStack`), so the argument is copied to, and evaluated at, every
use (*read*). `Ord (Maybe a)`'s implementation is a record of eight
closures (`compare`, `<`, `>`, `<=`, `>=`, `max`, `min` and the `Eq`
superclass's own), each holding its argument, the inner implementation;
that argument is itself the inner implementation's record, inlined over
its own argument. Each level multiplies the term by the number of uses,
about seven here (the sizes above).

## Patch

`idris.patch`, against 89ba32eb with 96 and 104 to 120: one rule for how
a value bound to a variable reaches the body, wherever the inliner binds
one (a call's parameters in `tryApply`, an applied lambda's variable, an
unused inlinable `let`, a known constructor's fields under a match:
`bindValue`, `bindValues`, `bindLets`, in place of 96's `ignored` and
`keep`):

- a value the body refers to at one place, or that is a name or a
  constant, is substituted, as before. The places are counted as
  substitution copies (`occurrences`): a use under a `let` the inliner
  never inlines is one place. The inliner's own `used` counts such a use
  as many, so that it never inlines that `let`, which is another question;
- any other value the body refers to is shared: bound once by a `let` the
  inliner never inlines, under a fresh name substituted in its place. It
  is evaluated once, as eager evaluation evaluates an argument once, and
  copying the name copies nothing of the term;
- a shared constructor (an implementation's record is one) is known by
  its name (`share`, `known`): a match on the name picks its alternative
  as a match on the constructor does, so a method projected from a shared
  implementation is the method. Its fields that are computations are
  shared first under names of their own, so that what a match copies out
  of it is a name, a constant, a lambda, a lazy value, a partial
  application or a constructor of such (`workFree`), and nothing is
  computed twice; a `let` its value opens is floated out before it, in
  the order eager evaluation runs them;
- a value the body never refers to that is a computation is bound so that
  it runs, as 96 did; a shared value nothing refers to once the body is
  inlined, every match on it having picked its alternative, is dropped
  when evaluating it can neither fail nor have an effect (`droppable`).

It is the rule GHC's inliner keeps: substitute a binder that occurs once,
or a trivial value, and bind the rest (Peyton Jones and Marlow, JFP 2002,
§2.3, §5.2 and §6; `sources/papers/secrets-ghc-inliner`); GHC's
simplifier likewise sees through a variable bound to a constructor
application when it simplifies a match on it.

96's README records two earlier attempts that bound every argument that
was no name or value, used or not; the projections of an implementation
passed to a method then no longer reduced, and base's build stalled.

This patch's first form (2026-10-30) counted a use under a never-inlined
`let` as many and shared a constructor as an opaque name. A method
projected from a shared implementation then stayed a match on it, and an
IO action's continuation, used once under the `let` that inlining
`io_bind` makes, was shared and never applied in place. Upstream's own
`evaluator/spec001`, which pins the node output of an IO `do` block,
failed with it (*measured*: it passes on the bare pin and with 96 alone,
and fails with 96 and that form, with the output the whole series
gives), and the stock host compiled our own Idris to that slower code.

What it leaves: a value used once inside a lambda the body calls many
times is still substituted there (the inliner's rule before this patch);
and a known constructor's fields that a match ignores are kept when they
are computations, as 96 keeps them.

## Testing

On builds of 89ba32eb with the whole series (96, 104 to 120, this patch
and 128), built as tools/bootstrap.sh's idris step builds the stock
Idris (`make bootstrap` and `make install` on the toolchain's Chez), on a
machine other jobs shared (load average 14 to 17), so user time is the
fairer measure of time (*measured*, 2026-10-31):

- `Nested.idr`, `cmp`'s compiled size at depths 2, 3 and 4: 2,249, 3,099
  and 3,950 bytes (steps of 850 and 851). The first form gave 2,310, 3,267
  and 4,226, the stock inliner 6,241, 43,743 and 307,593. `Either.idr`
  checks in 1.3 s with either form.
- Upstream's own tests in the groups basic, casetree, coverage, error,
  evaluator, failing, interface, linear, perf, reg, termination, total and
  with: 391 of 392 pass, the one failing `casetree/heuristics001` (105's).
  `evaluator/spec001` passes, as on the bare pin; it failed with the
  first form.
- `tests/upstream-idris-inline-duplicates-arguments` requires `Nested`'s
  second step to be at most twice its first, and `Projected.idr`'s `main`
  to compile to no match: none with this form, four matches on the shared
  `HasIO IO` implementation with the first.
- This repository at main fea438bc1 built from nothing, back to back, by
  the series with the first form and with this one: the packages of
  `libs/`, the checker, the specification, the frontend package
  (typechecked) and the frontend executable, each step's compiler process
  under `/usr/bin/time -l` (user time; peak physical footprint):

| step | first form | this form |
| --- | --- | --- |
| the checker package | 406.1 s, 581 MB | 397.4 s, 674 MB |
| the specification package | 94.8 s, 305 MB | 92.0 s, 328 MB |
| the frontend package | 414.5 s, 2,187 MB | 388.7 s, 2,376 MB |
| the frontend executable | 60.1 s, 1,913 MB | 50.8 s, 1,825 MB |

- Those two frontend executables on X-PERF's d32 fixture (an `Either`
  nested 32 deep, `compare` and `==`), alternating, three runs each:
  15.85, 16.03 and 16.20 s user with the first form, 14.99, 15.01 and
  16.18 s with this one, 981 to 984 MB peak footprint each, and the same module
  byte for byte.

Against the stock inliner, the first form built the frontend package in
4% less user time at 29% less peak RSS (2026-10-30, the build before
128).

## When it goes

When the Idris pin carries an upstream change that keeps an inlined
argument from being copied to every use (the check then passes without
the patch). Until then the bootstrap applies the patch.

## Upstreaming plan

Nothing is sent: Idris takes no contribution written with generative AI
or a coding agent (upstream/README.md, **Idris**). Whether Bjorn reports
it, in their own words, is their call: the report is this file's first two
sections with `Either.idr`. The patch is kept as this submission and goes
when the pin moves past an upstream change that makes it unneeded.
