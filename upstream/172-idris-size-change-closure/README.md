<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# [Idris] The size-change closure keeps every graph where the weakest decide

At Idris 2 main 708075dc5 (third_party/Idris2's gitlink), with the
toolchain's series (128's closure over components among it), the stock
Idris's termination check closes the size-change graphs of the calls
inside one strongly connected component under composition
(`transitiveClosure`, `src/Core/Termination/SizeChange.idr`), and keeps,
between two functions, every distinct graph a path between them has. A
graph at least as strong as another between the same two functions
decides nothing the weaker one does not, yet each is kept and composed
with every graph at both of its ends. Where calls pass many arguments on,
some decreased and some whole, the graphs a path makes are as many as the
sets of arguments it decreases: K arguments make 2^K - 1 graphs from a
function to itself, of which the K single decreases decide.

*measured*: the frontend's `Translate/Terms.idr`, whose 31-function mutual
block threads its context through every call and decreases an
accessibility proof, checked alone over its imports' TTCs: the totality
check takes 207.3 s unpatched and 17.9 s patched, and `applyDefined`,
its costliest function, 162.0 s and 12.0 s (the builds, the command and
the rest under **Testing**).

## Cause

*read* at 708075dc5 with the series:

- `insertGraph` adds every new graph to the set between its two
  functions; `preCompose`, `postCompose` and `addGraph` skip a graph only
  where the set holds that very graph (`contains`).
- `findLoops` reads each graph from a function to itself that is
  idempotent (stable under self-composition) and asks whether it has a
  decreasing arc. Every idempotent graph of the closure is read.

The size-change principle asks only that every idempotent graph of the
closure have a decreasing arc. Composition is monotone in the information
order of an entry (unknown, below the same size, below smaller), so every
path through a graph that another between the same functions is weaker
than has a path through the weaker one whose graph is weaker still.

## Patch

`idris.patch`, against 708075dc5 with the series:

- `weaker a b`: each entry of `a` is at most `b`'s in the information
  order, an entry the sparse matrix leaves out being unknown.
- `insertGraph` keeps an antichain: the graph added, and every graph
  between the two functions that is not stronger than it.
- `preCompose`, `postCompose` and `addGraph` skip a graph that a graph
  already there is weaker than (`subsumed`).
- `findLoops` checks, for every graph from a function to itself that the
  closure keeps, its idempotent power (`idempotentPower`, the first power
  stable under self-composition, which exists since the powers of one
  graph are finitely many and cycle through exactly one idempotent) for a
  decreasing arc.

The verdict is the full closure's. Every graph of the full closure has a
kept graph weaker than it, by monotonicity, so each idempotent `E` of the
full closure has below it the idempotent power of a kept graph, whose
decreasing arc is one of `E`'s; and the idempotent power of a kept graph
is itself in the full closure, so a kept loop with no decreasing arc is
one the full closure holds. This is the subsumption Agda's termination
checker keeps its call matrices by, and the one our own checker
(compiler/checker) uses.

## Testing

*measured* on arm64 macOS at load average about 50, CPU time and peak
physical footprint of the Chez process (`/usr/bin/time -l`, the program
run directly, as its launcher runs it). Unpatched is the toolchain's
Idris (`tools/bootstrap.sh`, the series); patched is the same source with
the series and this patch, built in a scratch tree (its baseline
footprint at `--version` is 250 MB against the toolchain build's 216 MB,
and its elaboration elsewhere ran slower by a build or load difference,
which no size-change step explains: see State, Graph and Boundary below).

- `Sets.idr` (one total function of K Nats, each call decreasing one
  argument and passing every other on whole), the totality check:
  K = 8 0.317 s unpatched, 0.000 s patched; K = 10 6.357 s and 0.001 s;
  K = 12 still checking at 120 s of CPU unpatched (killed by the limit),
  0.001 s patched; K = 14 the same, 0.003 s patched. The committed file
  is K = 12.
- The frontend's five largest mutual modules, each checked alone over its
  imports' TTCs (`--check`, `--timing 3`), every one accepted with no
  error by both:
  - `Translate/Terms`: totality 207.3 s to 17.9 s; elaboration 230.4 s to
    47.2 s; `applyDefined` 162.0 to 12.0 s, `applyHead` 15.9 to 1.3,
    `applyOver` 9.9 to 1.1, `applySaturated` 6.3 to 0.86,
    `applyVariable` 6.2 to 0.71; peak footprint 1818 to 1663 MB.
  - `Growth/Template`: totality 3.97 s to 1.72 s; footprint 837 to 741 MB.
  - `Translate/State`, `Growth/Graph`, `Translate/Boundary`: totality
    unchanged (0.08 to 0.16 s); elaboration 5.5 to 6.7 s, 13.5 to 19.5 s
    and 4.0 to 6.9 s; footprint 578 to 608, 1080 to 1047 and 722 to
    690 MB.
- Upstream's own tests in the groups termination, total and coverage, as
  upstream's runner runs them: the same results unpatched and patched
  (termination 1 of 1, total 36 of 36, coverage 36 of 36).
- `tests/upstream-size-change-closure` checks `Sets.idr` within 20 s: the
  patched build in about a second, while the unpatched one is still
  checking when the limit stops it.

## When it goes

When the Idris pin carries upstream's own fix: the check then passes
without the patch. Our type checker does not need it.

## Upstreaming plan

Nothing is sent: Idris takes no contribution written with generative AI
or a coding agent (upstream/README.md, **Idris**). Whether Bjorn reports
the bug, in their own words, is their call. The patch goes when the pin
moves past upstream's fix, which `tests/upstream-size-change-closure`
shows by passing on an unpatched pin.
